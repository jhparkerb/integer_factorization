module

public import IntegerFactorization.Sec6.PhaseStep1C
public import IntegerFactorization.Sec6.CharCert

@[expose] public section

/-!
# Step 3 of the proof of Theorem 1.1: Step 2 of the Comp phase finishes well with probability
`≥ 98/100` (PDF p. 47)

Proof of Theorem 1.1, Step 3 (PDF p. 47): "Condition on such a tuple. By Lemma 5.1(3), Step 2
finishes without timeout and yields `dim_{𝔽₂}(E₁ × E₂) ≤ 2` with probability `≥ 98/100`;
condition on this event as well."

`step2C_ge`: from every tuple in `G₁` (`Good1`), Step 2 returns stored data in `G₂` (`Good2`: the
tuple's `G₁` facts, characters in `I_ch(ι)`, `dim(E₁ × E₂) ≤ 2` (`CertOK`), the enumerated primes
and factor bases, `R_tot`, `M_cap`) with probability `≥ 98/100`. The character law is
`chDraw_jointKernel_card_le_four_ge` (Sec6/CharCert.lean).
-/

namespace IntegerFactorization

open MeasureTheory Real
open scoped ENNReal _root_.IntegerFactorization.Comp
open Phase

namespace PhaseC

variable (prim : Primitives) (P : Params) (fac : ℕ → Comp (List (ℕ × ℕ)))

/-- `capsC` computes `R_tot = 3 + π(B) + |F₁| + |F₂| + 2L_ch + 3` and `M_cap = R_tot · M_cf`. -/
theorem out_capsC (np n₁ n₂ : ℕ) (ω : ℕ → Bool) :
    (capsC prim P np n₁ n₂).out ω =
      some (3 + np + n₁ + n₂ + 2 * Lch P + 3, (3 + np + n₁ + n₂ + 2 * Lch P + 3) * P.Mcf) := by
  simp only [capsC, Comp.out_bind, DetCost.out_run, Option.bind_some]
  show some (_, _) = _
  congr 2 <;> omega

/-- A deterministic first step: if `c` returns `v` on every coin sequence, `(c >>= f)` satisfies
`Q` as `f v` does. -/
theorem outProb_det_bind {α β : Type} [Sized α] {c : Comp α} {v : α} (hc : c.Meas)
    (hv : ∀ ω, c.out ω = some v) {f : α → Comp β} (hf : ∀ x, (f x).Meas) (Q : β → Prop) :
    (c >>=ᶜ f).outProb Q = (f v).outProb Q := by
  rw [Comp.outProb_bind_out hc hf]
  simp [hv, lintegral_const]

/-- The good event of Step 2 (`G₂`) on the stored data. -/
def Good2 [StatedStepCosts prim.C] (D : SetupData P) : Prop :=
  (D.1.C.g₀, D.1.C.g₁) ∈ P.Gbox ∧ D.1.C.Hyp ∧ D.1.c₁ ∈ D.1.C.LNBt ∧ D.1.c₂ ∈ D.1.C.LNBt ∧
    D.1.C.DescentReadyC prim fac D.1.c₁ D.1.c₂ ∧
    (∀ j, D.1.ch₁ j ∈ IchV D.1.C D.1.c₁) ∧ (∀ j, D.1.ch₂ j ∈ IchV D.1.C D.1.c₂) ∧
    D.1.CertOK ∧ D.2.2 = (primesB (P := P), factorBase D.1 .one, factorBase D.1 .two) ∧
    D.2.1 = (Rtot D.1, Mcap D.1)

/-- The event "Step 2 returned data in `G₂`". -/
def Ev2 [StatedStepCosts prim.C]
    (o : DOut (SetupData P)) : Prop := ∃ D, o = .ok D ∧ Good2 prim P fac D

open Classical in
/-- **Step 2's two character tuples** (Comp part): from a tuple in `G₁` with form fields `F₁, F₂`
of `c̃⁽¹⁾, c̃⁽²⁾` whose `I_ch` is `IchV`, Step 2 lands in `G₂` with probability at least the double
sum over the two `L_ch`-tuples of `Pr[t] Pr[u] 1_{|E₁||E₂| ≤ 4}`. -/
theorem step2C_ge_sum [StatedStepCosts prim.C] (s : S1 P) (hs : Good1 prim P fac s)
    (F₁ F₂ : FormField)
    (h₁ : F₁.Hyp) (h₂ : F₂.Hyp)
    (hM₁ : Matches (ctxOf P s.1.1 s.1.2) s.2.1 F₁) (hM₂ : Matches (ctxOf P s.1.1 s.1.2) s.2.2 F₂) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin (Lch P) => IchV (ctxOf P s.1.1 s.1.2) s.2.1),
      ∑ u ∈ Fintype.piFinset (fun _ : Fin (Lch P) => IchV (ctxOf P s.1.1 s.1.2) s.2.2),
        (charsC prim P ((ctxOf P s.1.1 s.1.2).ftil s.2.1)).outProb (· = some t) *
        (charsC prim P ((ctxOf P s.1.1 s.1.2).ftil s.2.2)).outProb (· = some u) *
        (if Nat.card (F₁.jointKernel h₁ t) * Nat.card (F₂.jointKernel h₂ u) ≤ 4 then 1 else 0) ≤
      (step2C prim P s).outProb (Ev2 prim P fac) := by
  obtain ⟨⟨g, h⟩, c₁, c₂⟩ := s
  set C := ctxOf P g h
  obtain ⟨hg, hH, hc₁, hc₂, hr⟩ := hs
  set en₀ : List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) := (primesB (P := C.P), fbV C c₁, fbV C c₂)
  unfold step2C
  dsimp only
  rw [outProb_det_bind (ok_enumC prim C c₁ c₂).1 (out_enumC prim C c₁ c₂)]
  swap
  · intro en
    refine Comp.meas_bind (ok_charsC prim P _).1 fun o₁ => ?_
    rcases o₁ with _ | ch₁
    · exact Comp.meas_pure _
    · refine Comp.meas_bind (ok_charsC prim P _).1 fun o₂ => ?_
      rcases o₂ with _ | ch₂
      · exact Comp.meas_pure _
      · exact Comp.meas_bind (ok_capsC prim P _ _ _).1 fun _ => Comp.meas_pure _
  refine le_trans ?_ (outProb_bind_ge_sum (ok_charsC prim P _).1 (fun o => ?_) _
    ((Fintype.piFinset fun _ : Fin (Lch P) => IchV C c₁).map ⟨some, Option.some_injective _⟩))
  swap
  · rcases o with _ | ch₁
    · exact Comp.meas_pure _
    · refine Comp.meas_bind (ok_charsC prim P _).1 fun o₂ => ?_
      rcases o₂ with _ | ch₂
      · exact Comp.meas_pure _
      · exact Comp.meas_bind (ok_capsC prim P _ _ _).1 fun _ => Comp.meas_pure _
  rw [Finset.sum_map]
  refine Finset.sum_le_sum fun t ht => ?_
  simp only [Function.Embedding.coeFn_mk, mul_assoc]
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  refine le_trans ?_ (outProb_bind_ge_sum (ok_charsC prim P _).1 (fun o => ?_) _
    ((Fintype.piFinset fun _ : Fin (Lch P) => IchV C c₂).map ⟨some, Option.some_injective _⟩))
  swap
  · rcases o with _ | ch₂
    · exact Comp.meas_pure _
    · exact Comp.meas_bind (ok_capsC prim P _ _ _).1 fun _ => Comp.meas_pure _
  rw [Finset.sum_map]
  refine Finset.sum_le_sum fun u hu => ?_
  simp only [Function.Embedding.coeFn_mk]
  refine mul_le_mul_right ?_ _
  split_ifs with hcert
  swap
  · exact zero_le
  set σ : Setup P := ⟨C, rfl, c₁, c₂, t, u⟩
  have hfb₁ : fbV C c₁ = factorBase σ .one := fbV_eq P σ .one
  have hfb₂ : fbV C c₂ = factorBase σ .two := fbV_eq P σ .two
  refine (outProb_eq_one_of_out (v := DOut.ok (σ, ((Rtot σ, Mcap σ), en₀)))
    (fun ω => ?_) ?_).symm.le
  · rw [Comp.out_bind_pure_of (out_capsC prim P _ _ _)]
    unfold Mcap Rtot Drow
    rw [← hfb₁, ← hfb₂]
    rfl
  · refine ⟨_, rfl, hg, hH, hc₁, hc₂, hr, fun j => ?_, fun j => ?_,
      ⟨F₁, F₂, h₁, h₂, hM₁, hM₂, hcert⟩, ?_, rfl⟩
    · exact Fintype.mem_piFinset.1 ht j
    · exact Fintype.mem_piFinset.1 hu j
    · show (primesB (P := C.P), fbV C c₁, fbV C c₂) = _
      rw [hfb₁, hfb₂]
      rfl

open Classical in
/-- **Step 2 of the outer phase lands in `G₂` with probability `≥ 98/100`** from every tuple in
`G₁` (proof of Theorem 1.1, Step 3, PDF p. 47: "By Lemma 5.1(3), Step 2 finishes without timeout
and yields `dim_{𝔽₂}(E₁ × E₂) ≤ 2` with probability `≥ 98/100`"):
`chDraw_jointKernel_card_le_four_ge`
(Sec6/CharStep2.lean) on the form fields of `c̃⁽¹⁾, c̃⁽²⁾` (`formStmt_of_B_lt`). -/
theorem step2C_ge (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) → ∀ (prim : Primitives) [StatedStepCosts prim.C]
      (fac : ℕ → Comp (List (ℕ × ℕ)))
      (s : S1 P), Good1 prim P fac s →
      (98 / 100 : ℝ≥0∞) ≤ (step2C prim P s).outProb (Ev2 prim P fac) := by
  refine ((formStmt_of_B_lt hC).and (chDraw_jointKernel_card_le_four_ge hC)).mono
    fun P hP hall hB prim _ fac s hs => ?_
  obtain ⟨hform, hchar⟩ := hall
  obtain ⟨⟨g, h⟩, c₁, c₂⟩ := s
  have hs' := hs
  obtain ⟨hg, hH, hc₁, hc₂, hr⟩ := hs
  set C := ctxOf P g h
  obtain ⟨F₁, h₁, hM₁, hCH₁, hI₁, -⟩ := hform hB C rfl hH c₁ hc₁ (gcd_left_of_mul hr.1)
  obtain ⟨F₂, h₂, hM₂, hCH₂, hI₂, -⟩ := hform hB C rfl hH c₂ hc₂ (gcd_right_of_mul hr.1)
  have hreal := hchar F₁ F₂ h₁ h₂ hCH₁ hCH₂ prim
  rw [← hI₁, ← hI₂, hM₁.ftil_eq, hM₂.ftil_eq] at hreal
  refine le_trans ?_ (step2C_ge_sum prim P fac ((g, h), (c₁, c₂)) hs' F₁ F₂ h₁ h₂ hM₁ hM₂)
  have hne : ∀ f (t : Fin (Lch P) → ℕ × ℕ), (charsC prim P f).outProb (· = some t) ≠ ⊤ :=
    fun f t => ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  rw [show (98 / 100 : ℝ≥0∞) = ENNReal.ofReal (98 / 100) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
  refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun t _ => Finset.sum_nonneg fun u _ => by positivity]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun u _ => by positivity]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal ((charsC prim P (C.ftil c₁)).outProb (· = some t)).toReal *
    ENNReal.ofReal ((charsC prim P (C.ftil c₂)).outProb (· = some u)).toReal * _ = _
  rw [ENNReal.ofReal_toReal (hne _ t), ENNReal.ofReal_toReal (hne _ u)]
  split_ifs <;> simp <;> rfl

/-- **One outer phase splits `N` with probability `> 1/3`, modulo Steps 3–5** (proof of Theorem
1.1, Step 3, PDF pp. 47–48): Step 1 (`step1C_ge`, `≥ 3/4`) and Step 2 (`step2C_ge`, `≥ 98/100`)
are proved; the bound of Steps 3–5 from `G₂` (`99/100 · 1/2 − ε`) is the hypothesis `h₃`. -/
theorem phaseC_one_third_of_restC
    (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) → ∀ (prim : Primitives) [StatedStepCosts prim.C]
      (fac : ℕ → Comp (List (ℕ × ℕ))),
      FacSpec fac P.N → (∀ m, (fac m).Ok) → ∀ ε : ℝ, ε ≤ 1 / 100 →
      (∀ D, Good2 prim P fac D → ENNReal.ofReal (99 / 100 * (1 / 2) - ε) ≤
        (restC prim P fac D).outProb fun o => ∃ d, o = .split d) →
      1 / 3 < (phaseC prim P fac).outProb fun o => ∃ d, o = some d ∧ Proper P.N d :=
  ((step1C_ge hC).and (step2C_ge hC)).mono fun P _ ⟨h1, h2⟩ hB prim _ fac hfac hfacOk ε hε h₃ =>
    phaseC_one_third_of_parts prim P fac hfacOk (Good1 prim P fac) (Good2 prim P fac) ε hε
      (h1 hB prim fac hfac hfacOk) (fun s hs => h2 hB prim fac s hs) h₃

end PhaseC

end IntegerFactorization
