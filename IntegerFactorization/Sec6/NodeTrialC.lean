module

public import IntegerFactorization.Sec6.DescentTreeChecks
public import IntegerFactorization.Sec6.TrialCompare
public import IntegerFactorization.Sec6.TreeCancel
public import IntegerFactorization.Sec6.TunedValue

@[expose] public section

/-!
# One trial of the capped `AlgNode` against the exact trial (Lemma 4.6(2), PDF p. 40)

The proof of Lemma 4.6(2) (PDF p. 40): "Because `|Λ_{q,r_q} ∩ B_q| ≤ ⌈E_q²/(31q)⌉`
(Lemma 3.6(2)) and every range guard holds automatically for `N ≥ N₀`, the pairs passing the
deterministic filter of `AlgNode` coincide identically with `A_alg` of Lemma 3.6(4)." and
"Exhausting `T_try(q)` trials or hitting any internal proposal/coin cap has probability at most
`e^{−4(ln N)²}`."

`nodeTrialC_trialLE`: one trial of the capped `AlgNode` (`nodeTrialC`, Definition 4.5(2), PDF
pp. 38–39; the draw capped at `⌈10⁴(L̂₁+1)³⌉` proposals, the Bernoulli coin capped at
`⌈10(L̂₁+1)²⌉` attempts) against the exact trial `nodeTrial` (uniform draw on `Λ_{q,r_q} ∩ B_q`,
exact coin): each accept and the skip are at most as likely, each accept keeps the fraction
`(1 − Pr[draw times out]) (1 − 2^{−T_el})`, and `FAIL` (a cap hit) has probability
`≤ Pr[draw times out] + 2^{−T_el}`. The deterministic filter is read through
`out_allC_ancCheckC` (the second bullet is `A_alg`'s conditions, `ancOK_iff`), the values of
`f_ι`, the tuned parameters and `w̃` (whose product lies in `[0, 1]`: `wt_le_one`, `u ≥ 10`).
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

/-- The tuned `u` is at least `10` (Definition 2.7(3); the default `(10, 0)` out of range). -/
theorem Params.ten_le_tuned_fst (P : Params) (X : ℚ) (k : ℕ) : 10 ≤ (P.tuned X k).1 := by
  unfold Params.tuned
  split_ifs with h
  · have := h.2.2.2.2.2.1; omega
  · exact le_rfl

/-- A rational in `[0, 1]` as the pair `(P, Q)` the capped coin takes. -/
theorem rat_frac {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x.num.toNat ≤ x.den ∧ 1 ≤ x.den ∧ ((x.num.toNat : ℕ) : ℝ) / (x.den : ℝ) = (x : ℝ) := by
  have hn : 0 ≤ x.num := Rat.num_nonneg.2 h0
  have hd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have hx : (x.num : ℚ) / x.den = x := Rat.num_div_den x
  refine ⟨?_, x.den_pos, ?_⟩
  · have : (x.num : ℚ) ≤ x.den := by
      rw [← hx, div_le_one hd] at h1; exact h1
    have : x.num ≤ (x.den : ℤ) := by exact_mod_cast this
    omega
  · have e : ((x.num.toNat : ℕ) : ℝ) = (x.num : ℝ) := by
      rw [show ((x.num.toNat : ℕ) : ℝ) = ((x.num.toNat : ℤ) : ℝ) by push_cast; rfl,
        Int.toNat_of_nonneg hn]
    rw [e]
    have := congrArg (fun r : ℚ => (r : ℝ)) hx
    push_cast at this
    exact this

/-- The product of two rationals in `[0, 1]` as the pair the capped coin takes. -/
theorem rat_frac_mul {x y : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (((x.num.toNat : ℤ) * (y.num.toNat : ℤ)).toNat ≤ ((x.den : ℤ) * (y.den : ℤ)).toNat ∧
      1 ≤ ((x.den : ℤ) * (y.den : ℤ)).toNat) ∧
    ((((x.num.toNat : ℤ) * (y.num.toNat : ℤ)).toNat : ℕ) : ℝ) /
        ((((x.den : ℤ) * (y.den : ℤ)).toNat : ℕ) : ℝ) = (x : ℝ) * (y : ℝ) := by
  obtain ⟨hx1', hx2, hx3⟩ := rat_frac hx0 hx1
  obtain ⟨hy1', hy2, hy3⟩ := rat_frac hy0 hy1
  have e1 : ((x.num.toNat : ℤ) * (y.num.toNat : ℤ)).toNat = x.num.toNat * y.num.toNat := by
    rw [← Nat.cast_mul, Int.toNat_natCast]
  have e2 : ((x.den : ℤ) * (y.den : ℤ)).toNat = x.den * y.den := by
    rw [← Nat.cast_mul, Int.toNat_natCast]
  rw [e1, e2]
  refine ⟨⟨Nat.mul_le_mul hx1' hy1', Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega)
    (by omega))⟩, ?_⟩
  push_cast
  rw [← hx3, ← hy3]
  field_simp

namespace DescCtx

variable (X : DescCtx) (prim : Primitives)

open Primitives

/-- The second bullet of Definition 4.5(2) is the filter `A_alg` (Lemma 3.6(4)), given the
first bullet (`a ∈ Λ_{q,r_q} ∩ B_q` primitive, `gcd(ag₁ − bg₀, N) = 1`) and positive ancestor
values. -/
theorem ancOK_iff {q rq : ℕ} (H : List HEntry) (hH : ∀ e ∈ H, 0 < e.2.1 ∧ 0 < e.2.2)
    {w : ℤ × ℤ} (hw : w ∈ X.C.P.latBox q rq) (h1 : Int.gcd w.1 w.2 = 1)
    (h2 : Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) X.C.P.N = 1) :
    ((∀ t, 1 ≤ (ancData q rq H).Δ t w ∧ (ancData q rq H).Δ t w ≤ X.C.P.sqrtHalf) ∧
        w ∈ X.C.P.Aalg X.C.g₀ X.C.g₁ (ancData q rq H)) ↔
      ∀ e ∈ H, X.ancOK q X.C.P.sqrtHalf (X.C.P.Efun q) H w e := by
  classical
  have hwp : w ∈ X.C.P.latBoxPrim q rq := Finset.mem_filter.2 ⟨hw, h1⟩
  have hy : ∀ t : Fin H.length,
      ((H[t]).2.1 * (H[t]).2.2).toNat = ((H[t]).2.1 * (H[t]).2.2).natAbs :=
    fun t => by
      obtain ⟨a, b⟩ := hH _ (List.getElem_mem t.2)
      have : 0 < (H[t]).2.1 * (H[t]).2.2 := mul_pos a b
      omega
  rw [List.forall_mem_iff_getElem]
  unfold Params.Aalg ancOK
  simp only [Finset.mem_filter, h2, true_and]
  constructor
  · rintro ⟨hr, -, ha⟩ i hi
    obtain ⟨r1, r2⟩ := hr ⟨i, hi⟩
    obtain ⟨a1, a2, a3, a4⟩ := ha ⟨i, hi⟩
    have := hy ⟨i, hi⟩
    simp only [AncestorData.Δ', AncestorData.Δ, ancData, Fin.getElem_fin] at r1 r2 a1 a2 a3 a4 this
    rw [this] at a2
    exact ⟨r1, by exact_mod_cast r2, a1, a2, a3, a4⟩
  · intro h
    refine ⟨fun t => ?_, hwp, fun t => ?_⟩
    · obtain ⟨r1, r2, -⟩ := h t t.2
      simp only [AncestorData.Δ, ancData, Fin.getElem_fin]
      exact ⟨r1, by exact_mod_cast r2⟩
    · obtain ⟨-, -, a1, a2, a3, a4⟩ := h t t.2
      have hyt := hy t
      simp only [AncestorData.Δ', AncestorData.Δ, ancData, Fin.getElem_fin]
      refine ⟨a1, ?_, a3, a4⟩
      convert a2 using 2

/-- `c.Ok` for the computations of `Sec6/DescentTreeComp.lean` (structural). -/
macro "ok_tac" : tactic => `(tactic| (try dsimp only) <;> repeat' first
  | exact Comp.ok_pure _
  | exact DetCost.ok_run _
  | exact Comp.ok_charge _ _ _
  | exact Primitives.ok_gcdC _ _ _
  | exact Primitives.ok_subC _ _ _
  | exact Primitives.ok_divC _ _ _
  | exact Primitives.ok_powC _ _ _
  | exact Primitives.ok_drawB _ _ _ _
  | exact DescCtx.ok_tunedC _ _ _ _ _
  | exact Primitives.ok_wtC _ _ _ _
  | exact DescCtx.ok_fC _ _ _ _
  | exact DescCtx.ok_rangeC _ _
  | exact DescCtx.ok_factorPosC _ ‹_› _
  | exact Comp.ok_allC (fun _ => DescCtx.ok_ancCheckC _ _ ‹_› _ _ _ _ _ _) _
  | (apply Comp.ok_gateC)
  | (apply Comp.ok_bind)
  | (intro _)
  | split)

variable {X prim}

open Classical in
/-- **One trial of the capped `AlgNode` against the exact trial** (see the module docstring).
`q` prime, `(v₁, v₂)` the reduced basis of `Λ_{q,r_q}` (Proposition 2.3(1)), `Λ_{q,r_q} ∩ B_q`
nonempty, the ancestor values positive, `Factor` correct below `N` and returning a value. -/
theorem nodeTrialC_trialLE [StatedStepCosts prim.C] {fac : ℕ → Comp (List (ℕ × ℕ))}
    (hP : X.C.P.Spec) (hL : LargeN X.C.P.N) (hfac : FacSpec fac X.C.N)
    (hfacOk : ∀ m, (fac m).Ok) (hT : 1 ≤ X.C.P.Tel) (hN : 1 < X.C.P.N)
    (hsN : (X.C.P.sqrtHalf : ℤ) < X.C.N) (ι : Side) (j : ℕ) {q rq : ℕ} (hq : q.Prime)
    (hqN : q ≤ X.C.N) (H : List HEntry) (hH : ∀ e ∈ H, 0 < e.2.1 ∧ 0 < e.2.2)
    {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂) (hne : (X.C.P.latBox q rq).Nonempty) :
    TrialLE (X.nodeTrialC prim fac X.C.P.sqrtHalf ι j q (X.C.P.Efun q)
        ((v₁, v₂), (kVal (X.C.P.Efun q) v₁, kVal (X.C.P.Efun q) v₂)) H)
      (fun a => a.1.1) (X.nodeTrial ι j q rq H)
      ((1 - (X.boxDrawC prim (X.C.P.Efun q)
          ((v₁, v₂), (kVal (X.C.P.Efun q) v₁, kVal (X.C.P.Efun q) v₂))).outProb (· = none)) *
        (1 - 2⁻¹ ^ X.C.P.Tel))
      ((X.boxDrawC prim (X.C.P.Efun q)
          ((v₁, v₂), (kVal (X.C.P.Efun q) v₁, kVal (X.C.P.Efun q) v₂))).outProb (· = none) +
        2⁻¹ ^ X.C.P.Tel) := by
  have hq0 : 0 < q := hq.pos
  obtain ⟨cacc, hcacc⟩ := X.boxDrawC_some prim hT hq0 rfl hb
  have hY : ∀ e ∈ H, e.2.1 * e.2.2 ≠ 0 := fun e he => (mul_pos (hH e he).1 (hH e he).2).ne'
  rw [X.nodeTrial_eq, if_neg (not_not.2 hne)]
  unfold nodeTrialC
  dsimp only
  refine TrialLE.box hne (X.ok_boxDrawC prim _ _).1 (X.ok_boxDrawC prim _ _).2
    (u := cacc *
      ∑ k ∈ Finset.range X.C.P.Tbox, (X.boxPropAt prim (X.C.P.Efun q)
        ((v₁, v₂), (kVal (X.C.P.Efun q) v₁, kVal (X.C.P.Efun q) v₂))).outProb
          (· = some none) ^ k)
    (fun w => by rw [hcacc w]; split_ifs <;> simp) le_rfl rfl
    (fun o => Comp.Ok.meas (by rcases o with _ | w <;> dsimp only <;> ok_tac))
    (fun w => X.valid_nodeF _ _ _ _ _ w) (fun w hw => ?_)
  dsimp only
  set s : ℤ := (X.C.P.sqrtHalf : ℤ) with hs
  unfold nodeF
  -- `gcd(a, b) = 1`
  refine TrialLE.det_bind_v (Comp.Ok.meas (prim.ok_gcdC _ _)) (prim.out_gcdC _ _) ?_
  try dsimp only
  by_cases h1 : Int.gcd w.1 w.2 = 1
  swap
  · rw [if_neg h1, if_pos h1]; exact TrialLE.pure_skip _ _ _
  rw [if_pos h1, if_neg (not_not.2 h1)]
  -- `g* = gcd(a g₁ − b g₀, N)` and its gate
  refine TrialLE.det_bind_v (Comp.Ok.meas (DetCost.ok_run _)) (DetCost.out_run _) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (DetCost.ok_run _)) (DetCost.out_run _) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (prim.ok_subC _ _)) (prim.out_subC _ _) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (prim.ok_gcdC _ _)) (prim.out_gcdC _ _) ?_
  try dsimp only
  unfold Comp.gateC
  set g := Int.gcd (w.1 * (X.C.g₁ : ℤ) - w.2 * (X.C.g₀ : ℤ)) (X.C.P.N : ℤ) with hg
  by_cases h2 : 1 < g ∧ g < X.C.P.N
  · rw [if_pos h2, if_pos h2]; exact TrialLE.pure_split _ _ _ _
  rw [if_neg h2, if_neg h2]
  by_cases h3 : g = X.C.P.N
  · rw [if_pos h3, if_pos h3]; exact TrialLE.pure_skip _ _ _
  rw [if_neg h3, if_neg h3]
  have hg1 : g = 1 := by
    have : g ≠ 0 := by
      rw [hg]; intro h0
      have := (Int.gcd_eq_zero_iff.1 h0).2
      omega
    have hle : g ≤ X.C.P.N := Nat.le_of_dvd (by omega)
      (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right _ _))
    omega
  -- the second bullet: `A_alg`
  refine TrialLE.det_bind_v
    (Comp.Ok.meas (Comp.ok_allC (fun _ => X.ok_ancCheckC prim hfacOk _ _ _ _ _ _) _))
    (X.out_allC_ancCheckC prim hfac hq hsN _ H w hY) ?_
  try dsimp only
  have hiff := X.ancOK_iff H hH hw h1 hg1
  by_cases h4 : ∀ e ∈ H, X.ancOK q s (X.C.P.Efun q) H w e
  swap
  · rw [decide_eq_false h4, if_neg Bool.false_ne_true, if_pos (fun h => h4 (hiff.1 h))]
    exact TrialLE.pure_skip _ _ _
  rw [decide_eq_true h4, if_pos rfl, if_neg (not_not.2 (hiff.2 h4))]
  -- `C_ι = f_ι(a)/q`
  refine TrialLE.det_bind_v (Comp.Ok.meas (X.ok_fC prim _ _)) (X.out_fC prim _ _) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (prim.ok_divC _ _)) (prim.out_divC _ _) ?_
  try dsimp only
  by_cases h5 : (q : ℤ) ∣ X.fs ι w
  swap
  · rw [if_neg (fun h => h5 (Int.dvd_of_emod_eq_zero h)), if_pos h5]
    exact TrialLE.pure_skip _ _ _
  rw [if_pos (Int.emod_eq_zero_of_dvd h5), if_neg (not_not.2 h5)]
  -- `C_{ι′}` and the range checks
  refine TrialLE.det_bind_v (Comp.Ok.meas (X.ok_fC prim _ _)) (X.out_fC prim _ _) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (ok_rangeC _ _)) (out_rangeC _ _) ?_
  try dsimp only
  by_cases h6 : 1 ≤ X.fs ι w / q ∧ X.fs ι w / q ≤ s
  swap
  · rw [decide_eq_false h6, if_neg Bool.false_ne_true,
      if_pos (fun h => h6 ⟨h.1, h.2.1⟩)]
    exact TrialLE.pure_skip _ _ _
  rw [decide_eq_true h6, if_pos rfl]
  refine TrialLE.det_bind_v (Comp.Ok.meas (ok_rangeC _ _)) (out_rangeC _ _) ?_
  try dsimp only
  by_cases h6' : 1 ≤ X.fs ι.other w ∧ X.fs ι.other w ≤ s
  swap
  · rw [decide_eq_false h6', if_neg Bool.false_ne_true,
      if_pos (fun h => h6' ⟨h.2.2.1, h.2.2.2⟩)]
    exact TrialLE.pure_skip _ _ _
  rw [decide_eq_true h6', if_pos rfl, if_neg (not_not.2 ⟨h6.1, h6.2, h6'.1, h6'.2⟩)]
  -- the tuned parameters
  refine TrialLE.det_bind_v (Comp.Ok.meas (prim.ok_powC _ _)) (prim.out_powC _ _) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (DetCost.ok_run _)) (DetCost.out_run _) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (X.ok_tunedC prim _ _ _)) (v := (X.tunedNode j q w).1)
    (fun ω => by
    rw [X.out_tunedC prim hP hL _ _ _ (by exact_mod_cast hq0) (by exact_mod_cast hqN)]
    simp only [tunedNode]
    congr 2 <;> first | rfl | (push_cast; ring) | (split_ifs <;> omega)) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (X.ok_tunedC prim _ _ _)) (v := (X.tunedNode j q w).2)
    (fun ω => by
    rw [X.out_tunedC prim hP hL _ _ _ one_pos (by exact_mod_cast hN.le)]
    simp only [tunedNode]
    congr 2 <;> first | rfl | (push_cast; ring) | (split_ifs <;> omega)) ?_
  try dsimp only
  by_cases h7 : (2 : ℤ) ^ 100 ≤ ((X.tunedNode j q w).1.2 : ℤ) ∧
      (2 : ℤ) ^ 100 ≤ ((X.tunedNode j q w).2.2 : ℤ)
  swap
  · rw [if_neg h7, if_pos (by
      by_contra hc; push Not at hc; exact h7 ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2⟩)]
    exact TrialLE.pure_skip _ _ _
  rw [if_pos h7, if_neg (by
    push Not; exact ⟨by exact_mod_cast h7.1, by exact_mod_cast h7.2⟩)]
  -- `FactorPos(C_ι)`, `FactorPos(C_{ι′})`, `p_acc`
  refine TrialLE.det_bind_v (Comp.Ok.meas (ok_factorPosC fac hfacOk _))
    (out_factorPosC hfac h6.1 (by linarith [h6.2])) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (ok_factorPosC fac hfacOk _))
    (out_factorPosC hfac h6'.1 (by linarith [h6'.2])) ?_
  have hy1 : 2 ^ 100 ≤ (X.tunedNode j q w).1.2 := by exact_mod_cast h7.1
  have hy2 : 2 ^ 100 ≤ (X.tunedNode j q w).2.2 := by exact_mod_cast h7.2
  refine TrialLE.det_bind_v (Comp.Ok.meas (prim.ok_wtC _ _ _))
    (prim.out_wtC_facList hy1 (X.C.P.ten_le_tuned_fst _ _) h6.1) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (prim.ok_wtC _ _ _))
    (prim.out_wtC_facList hy2 (X.C.P.ten_le_tuned_fst _ _) h6'.1) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (DetCost.ok_run _)) (DetCost.out_run _) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (DetCost.ok_run _)) (DetCost.out_run _) ?_
  try dsimp only
  obtain ⟨⟨hPQ, hQ⟩, hr⟩ := rat_frac_mul
    (wt_nonneg (X.tunedNode j q w).1.2 (X.tunedNode j q w).1.1 (X.fs ι w / q))
    (wt_le_one hy1 (X.C.P.ten_le_tuned_fst _ _) _)
    (wt_nonneg (X.tunedNode j q w).2.2 (X.tunedNode j q w).2.1 (X.fs ι.other w))
    (wt_le_one hy2 (X.C.P.ten_le_tuned_fst _ _) _)
  refine TrialLE.drawB (α := NodeAccTuple) (proj := fun a => a.1.1) prim hPQ hQ hT
    ((w, X.fs ι w, X.fs ι.other w, X.fs ι w / q), facList (X.fs ι w / q).toNat,
      facList (X.fs ι.other w).toNat) ?_ ?_ ?_ hr.symm <;> rfl

end DescCtx

end IntegerFactorization
