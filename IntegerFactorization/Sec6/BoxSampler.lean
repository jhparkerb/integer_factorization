module

public import IntegerFactorization.Sec6.DescentTreeValues
public import IntegerFactorization.Sec3.Lemma362

@[expose] public section

/-!
# Definition 4.5's capped draw `a ∼ Unif(Λ_{q,r_q} ∩ B_q)` (PDF p. 38)

Definition 4.5 (PDF p. 38) runs the exact rejection sampler of Lemma 3.6(2) "capped at
`⌈10⁴(L̂₁+1)³⌉` proposals; output `FAIL` if exceeded" (`DescCtx.boxDrawC`,
`Sec6/DescentTreeComp.lean`). Its law follows from Lemma 3.6(2) (`lemma_3_6_2`,
`Sec3/Lemma362.lean`):

* `boxPropC_reject_le`: the per-proposal acceptance `≥ 1/825` of Lemma 3.6(2) gives rejection
  probability `≤ 824/825`;
* `boxDrawC_none_le`: the capped draw times out with probability
  `≤ T_box · 2 · 2^{−T_el} + (824/825)^{T_box}`;
* `boxDrawC_some`: given success the draw is uniform on `Λ_{q,r_q} ∩ B_q` (Lemma 3.6(2): every
  point is accepted with the same probability).
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Comp

variable {α : Type}

/-- Three exclusive events have total probability `≤ 1`. -/
theorem outProb_add_add_le_one {c : Comp α} (hc : c.Meas) (E₁ E₂ E₃ : α → Prop)
    (h₁₂ : ∀ o, E₁ o → ¬ E₂ o) (h₁₃ : ∀ o, E₁ o → ¬ E₃ o) (h₂₃ : ∀ o, E₂ o → ¬ E₃ o) :
    c.outProb E₁ + c.outProb E₂ + c.outProb E₃ ≤ 1 := by
  unfold outProb
  have hd : ∀ {E E' : α → Prop}, (∀ o, E o → ¬ E' o) →
      Disjoint {ω | ∃ v, c.out ω = some v ∧ E v} {ω | ∃ v, c.out ω = some v ∧ E' v} := by
    intro E E' h
    rw [Set.disjoint_left]
    rintro ω ⟨v, hv, h1⟩ ⟨w, hw, h2⟩
    rw [hv] at hw; cases hw
    exact h v h1 h2
  rw [← measure_union (hd h₁₂) (hc.measurableSet_out E₂),
    ← measure_union (Set.disjoint_union_left.2 ⟨hd h₁₃, hd h₂₃⟩) (hc.measurableSet_out E₃)]
  exact prob_le_one

end Comp

namespace DescCtx

variable (X : DescCtx) (prim : Primitives)

/-- **Rejection `≤ 824/825` from Lemma 3.6(2)'s acceptance `≥ 1/825`.** If
`1 − Pr[timeout] ≤ 825 Pr[accept]`, then `825 Pr[reject] + (1 − Pr[timeout]) ≤
825 (Pr[reject] + Pr[accept]) ≤ 825 (1 − Pr[timeout])`, so
`Pr[reject] ≤ (824/825)(1 − Pr[timeout]) ≤ 824/825`. -/
theorem boxPropC_reject_le {β : Type} {c : Comp (Option (Option β))} (hc : c.Meas)
    (hacc : 1 - c.outProb (· = none) ≤ 825 * c.outProb (fun o => ∃ w, o = some (some w))) :
    c.outProb (· = some none) ≤ 824 / 825 := by
  set t := c.outProb (· = none)
  set r := c.outProb (· = some none)
  set a := c.outProb (fun o => ∃ w, o = some (some w))
  have hsum : r + a + t ≤ 1 := Comp.outProb_add_add_le_one hc _ _ _
    (fun o h1 ⟨w, h2⟩ => by rw [h1] at h2; cases h2) (fun o h1 h2 => by rw [h1] at h2; cases h2)
    (fun o ⟨w, h1⟩ h2 => by rw [h1] at h2; cases h2)
  have ht : t ≠ ⊤ := Comp.outProb_ne_top _ _
  set s := 1 - t
  have hs : s ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
  have hra : r + a ≤ s := ENNReal.le_sub_of_add_le_right ht hsum
  have h1 : 825 * r + s ≤ 825 * s + 0 := by
    calc 825 * r + s ≤ 825 * r + 825 * a := add_le_add le_rfl hacc
      _ = 825 * (r + a) := (mul_add _ _ _).symm
      _ ≤ 825 * s := mul_le_mul' le_rfl hra
      _ = 825 * s + 0 := (add_zero _).symm
  have h2 : 825 * r ≤ 824 * s := by
    have e : (825 : ℝ≥0∞) * s = 824 * s + s := by ring
    rw [add_zero, e] at h1
    exact (ENNReal.add_le_add_iff_right hs).1 h1
  have hs1 : s ≤ 1 := tsub_le_self
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm]
  calc 825 * r ≤ 824 * s := h2
    _ ≤ 824 * 1 := mul_le_mul' le_rfl hs1
    _ = 824 := mul_one _

open Classical in
/-- **The capped proposal's acceptance, from the paper's** (Definition 4.5 runs the proposal of
Lemma 3.6(2) with capped coordinate draws): if the paper's proposal accepts with probability
`≥ 1/825`, the capped one accepts with probability `≥ 1/825` of the runs that do not time out,
since a capped draw that does not time out is uniform (§2.1, PDF p. 8; `outProb_boxPropAt_eq`). -/
theorem boxPropAt_accept_ge [StatedStepCosts prim.C] (hT : 1 ≤ X.C.P.Tel) (E : ℤ) (bd : BoxData)
    (hacc : 1 / 825 ≤ (boxPropU prim E bd).outProb (fun o => ∃ w, o = some (some w))) :
    1 - (X.boxPropAt prim E bd).outProb (· = none) ≤
      825 * (X.boxPropAt prim E bd).outProb (fun o => ∃ w, o = some (some w)) := by
  set f₁ := fU prim bd.2.1.toNat X.C.P.Tel hT
  set f₂ := fU prim bd.2.2.toNat X.C.P.Tel hT
  have hf₁ : f₁ ≤ 1 := (fU_le prim _ _ hT).trans (pow_le_one₀ (by simp) (by simp))
  have hf₂ : f₂ ≤ 1 := (fU_le prim _ _ hT).trans (pow_le_one₀ (by simp) (by simp))
  rw [X.boxPropC_timeout_eq prim hT, X.outProb_boxPropAt_eq prim hT E bd _ (by simp)]
  have h1 : 1 - (f₁ + f₂ * (1 - f₁)) ≤ (1 - f₁) * (1 - f₂) := by
    rw [tsub_le_iff_right]
    calc (1 : ℝ≥0∞) = f₁ + (1 - f₁) * (f₂ + (1 - f₂)) := by
          rw [add_tsub_cancel_of_le hf₂, mul_one, add_tsub_cancel_of_le hf₁]
      _ = (1 - f₁) * (1 - f₂) + (f₁ + f₂ * (1 - f₁)) := by ring
      _ ≤ _ := le_rfl
  refine h1.trans ?_
  calc (1 - f₁) * (1 - f₂) = (1 - f₁) * (1 - f₂) * (825 * (1 / 825)) := by
        rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num), mul_one]
    _ ≤ (1 - f₁) * (1 - f₂) * (825 * (boxPropU prim E bd).outProb
          (fun o => ∃ w, o = some (some w))) := by gcongr
    _ = _ := by ring

/-- **The capped draw `a ∼ Unif(Λ_{q,r_q} ∩ B_q)` times out with probability
`≤ T_box · 2 · 2^{−T_el} + (824/825)^{T_box}`** ("capped at `⌈10⁴(L̂₁+1)³⌉` proposals; output
`FAIL` if exceeded", Definition 4.5, PDF p. 38; `Comp.capLoop_none_le`), given the per-proposal
acceptance of Lemma 3.6(2) (`lemma_3_6_2`, part 1, through `boxPropAt_accept_ge`). -/
theorem boxDrawC_none_le [StatedStepCosts prim.C] (hT : 1 ≤ X.C.P.Tel) (E : ℤ) (bd : BoxData)
    (hacc : 1 / 825 ≤ (boxPropU prim E bd).outProb (fun o => ∃ w, o = some (some w))) :
    (X.boxDrawC prim E bd).outProb (· = none) ≤
      X.C.P.Tbox * (2 * 2⁻¹ ^ X.C.P.Tel) + (824 / 825) ^ X.C.P.Tbox := by
  rw [outProb_boxDrawC]
  refine (Comp.capLoop_none_le _ (X.ok_boxPropC prim _ _ _ _).1).trans (add_le_add ?_ ?_)
  · exact _root_.mul_le_mul_right (X.boxPropC_timeout prim hT _ _) _
  · exact pow_le_pow_left₀ (by simp)
      (boxPropC_reject_le (X.ok_boxPropC prim _ _ _ _).1
        (X.boxPropAt_accept_ge prim hT E bd hacc)) _

open Classical in
/-- **The capped draw is uniform on `Λ_{q,r_q} ∩ B_q` given success** (`Comp.capLoop_some`):
every point of `Λ_{q,r_q} ∩ B_q` is returned with the same probability, nothing else is, since
the paper's proposal accepts every point with the same probability (`lemma_3_6_2`, part 3) and
the capped proposal is that law thinned by the timeouts (`outProb_boxPropAt_eq`). -/
theorem boxDrawC_some [StatedStepCosts prim.C] (hT : 1 ≤ X.C.P.Tel) {q rq : ℕ} (hq : 0 < q) {E : ℤ}
    (hE : E = (X.C.P.Efun q : ℤ)) {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂) :
    ∃ c : ℝ≥0∞, ∀ w : ℤ × ℤ,
      (X.boxDrawC prim E ((v₁, v₂), (kVal E v₁, kVal E v₂))).outProb (· = some w) =
        (if w ∈ X.C.P.latBox q rq then 1 else 0) *
          (c * ∑ k ∈ Finset.range X.C.P.Tbox,
            (X.boxPropAt prim E ((v₁, v₂), (kVal E v₁, kVal E v₂))).outProb
              (· = some none) ^ k) := by
  subst hE
  obtain ⟨-, c, hc⟩ := lemma_3_6_2.2.2.1 X prim q rq v₁ v₂ hq hb
  refine ⟨(1 - fU prim (kVal (X.C.P.Efun q : ℤ) v₁).toNat X.C.P.Tel hT) *
    (1 - fU prim (kVal (X.C.P.Efun q : ℤ) v₂).toNat X.C.P.Tel hT) * c, fun w => ?_⟩
  rw [outProb_boxDrawC, Comp.capLoop_some _ (X.ok_boxPropC prim _ _ _ _).1,
    X.outProb_boxPropAt_eq prim hT _ _ _ (by simp), hc w]
  split_ifs <;> simp [mul_assoc]

end DescCtx

end IntegerFactorization
