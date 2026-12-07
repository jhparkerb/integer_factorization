module

public import IntegerFactorization.Sec6.CharStep2
public import IntegerFactorization.Sec6.CharCostL

@[expose] public section

/-!
# Lemma 5.1(3) in the paper's form (PDF p. 41)

`lemma_5_1_3`: the Adleman characters `χ̄_{ℓ,s}` are homomorphisms `H′ → {±1}` computed by
Legendre symbols on products of `γ(a_ν, b_ν)^{±1}`; the `L_ch` i.i.d. draws from `I_ch(ι)` take
expected time `≤ L_N(1/3, 7)` (both sides) and space `≤ L_N(1/3, 4)`, the capped draw times out
with probability `≤ L_N(1/3, −1)`; and for `(ℓ_{ι,j}, s_{ι,j})` i.i.d. uniform on `I_ch(ι)`, the
joint kernel has `dim_{𝔽₂}(E₁ × E₂) ≤ 2` (that is, `|E₁| |E₂| ≤ 4`) with probability
`≥ 99/100`. Step 2's `98/100` (`chDraw_jointKernel_card_le_four_ge`) is derived from it.
-/

namespace IntegerFactorization

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The sample space of Lemma 5.1(3)'s certification: `L_ch`-tuples from `I_ch(1)` and from
`I_ch(2)`. -/
noncomputable def chTuples (P : Params) (F₁ F₂ : FormField) :
    Finset ((Fin (Lch P) → ℕ × ℕ) × (Fin (Lch P) → ℕ × ℕ)) :=
  (Fintype.piFinset fun _ : Fin (Lch P) => F₁.Ich P.N P.xch) ×ˢ
    (Fintype.piFinset fun _ : Fin (Lch P) => F₂.Ich P.N P.xch)

/-- **Lemma 5.1(3)** (PDF p. 41), Adleman character columns and 3-vector certification.
(i) For `(ℓ, s) ∈ I_ch` (with `Q₀ < ℓ` and `c_d < ℓ`, which `ℓ > x_ch/2` gives for the paper's
parameters), `χ̄_{ℓ,s}` is a homomorphism `V′_A → {±1}` trivial on squares, and on a product
`x = ∏ γ(a_ν, b_ν)^{σ_ν}` of primitive pairs whose `|f(a_ν, b_ν)|` has its prime factors in
`[1, Q₀] ∪ {p ∣ c_d}`, `χ̄_{ℓ,s}(x) = ∏ ((c_d a_ν − b_ν s)/ℓ)`. (ii) For every `Primitives`, from
some `N` on, the `L_ch` i.i.d. capped draws for one side take expected time `≤ L_N(1/3, 7)/2` and
space `≤ L_N(1/3, 4)`. (iii) From some `N` on, for the two form fields of Lemma 5.1, each capped
draw times out with probability `≤ L_N(1/3, −1)`, and for `L_ch` i.i.d. uniform elements of
`I_ch(1)` and of `I_ch(2)`, `|E₁| |E₂| ≤ 4` (`dim_{𝔽₂}(E₁ × E₂) ≤ 2`) with probability
`≥ 99/100`. -/
theorem lemma_5_1_3 (hC : ClassicalInputs) :
    (∀ (F : FormField) (hF : F.Hyp) (N xch Q₀ ℓ s : ℕ), (ℓ, s) ∈ F.Ich N xch → Q₀ < ℓ →
      F.cd < ℓ →
      (∀ x y : F.VA' hF, F.charVal ℓ s (((x * y : F.VA' hF) : F.Kˣ) : F.K) =
        F.charVal ℓ s ((x : F.Kˣ) : F.K) * F.charVal ℓ s ((y : F.Kˣ) : F.K)) ∧
      (∀ x : F.VA' hF, F.charVal ℓ s ((x : F.Kˣ) : F.K) = 1 ∨
        F.charVal ℓ s ((x : F.Kˣ) : F.K) = -1) ∧
      (∀ x : F.Kˣ, x ∈ sqSub F.Kˣ → F.charVal ℓ s (x : F.K) = 1) ∧
      ∀ (m : ℕ) (ab : Fin m → ℤ × ℤ) (σ : Fin m → ℤ), (∀ ν, σ ν = 1 ∨ σ ν = -1) →
        (∀ ν, Int.gcd (ab ν).1 (ab ν).2 = 1) →
        (∀ ν, ∀ p ∈ (F.fab (ab ν).1 (ab ν).2).natAbs.primeFactors, p ≤ Q₀ ∨ (p : ℤ) ∣ F.cd) →
        F.charVal ℓ s (∏ ν, F.γK (ab ν).1 (ab ν).2 ^ σ ν) =
          ∏ ν, jacobiSym (F.cd * (ab ν).1 - (ab ν).2 * s) ℓ) ∧
    (∀ prim : Primitives, EvParams fun P => ∀ (F : FormField) (_ : F.Hyp), CertHyp P F →
      2 * (Comp.iidDraw (prim.chDraw P F.ftil) (Lch P)).expTime ≤ ENNReal.ofReal (L13 P.N 7) ∧
      ∀ ω, (Comp.iidDraw (prim.chDraw P F.ftil) (Lch P)).space ω ≤ (⌊L13 P.N 4⌋₊ : ℕ∞)) ∧
    EvParams fun P => ∀ (F₁ F₂ : FormField) (h₁ : F₁.Hyp) (h₂ : F₂.Hyp), CertHyp P F₁ →
      CertHyp P F₂ →
      (∀ prim : Primitives, ((prim.chDraw P F₁.ftil).outProb (· = none)).toReal ≤ L13 P.N (-1) ∧
        ((prim.chDraw P F₂.ftil).outProb (· = none)).toReal ≤ L13 P.N (-1)) ∧
      ENNReal.ofReal (99 / 100) ≤
        uniformOn (chTuples P F₁ F₂ : Set ((Fin (Lch P) → ℕ × ℕ) × (Fin (Lch P) → ℕ × ℕ)))
          {ls | Nat.card (F₁.jointKernel h₁ ls.1) * Nat.card (F₂.jointKernel h₂ ls.2) ≤ 4} := by
  refine ⟨fun F hF N xch Q₀ ℓ s hls hℓ hcd =>
      charVal_hom_eq_prod_jacobiSym hC F hF N xch Q₀ ℓ s hls hℓ hcd,
    fun prim => (chDraw_cost_le hC prim).mono fun P _ h F hF hH =>
      ⟨(h F hF hH).2.2.1, (h F hF hH).2.2.2⟩, ?_⟩
  refine (((jointKernel_card_le_four_frac_ge hC).and (chDraw_timeout_le hC)).and
    ((xch_div_four_log_le_card_Ich hC).and char_field_facts)).mono
    fun P _ h F₁ F₂ h₁ h₂ hH₁ hH₂ =>
      ⟨fun prim => ⟨h.1.2 F₁ h₁ hH₁ prim, h.1.2 F₂ h₂ hH₂ prim⟩, ?_⟩
  classical
  obtain ⟨⟨hcnt, -⟩, hI, hfacts⟩ := h
  -- `I_ch(ι) ≠ ∅`
  have hne : ∀ (F : FormField) (hF : F.Hyp), CertHyp P F → 0 < (F.Ich P.N P.xch).card := by
    intro F hF hH
    obtain ⟨-, -, -, -, -, -, hx20⟩ := hfacts F hF hH
    have hx : (20 : ℝ) ≤ P.xch := by exact_mod_cast hx20
    have hpos : (0 : ℝ) < (P.xch : ℝ) / (4 * Real.log P.xch) :=
      div_pos (by linarith) (by have := Real.log_pos (by linarith : (1 : ℝ) < P.xch); positivity)
    exact_mod_cast lt_of_lt_of_le hpos (hI F hF hH)
  have hc := hcnt F₁ F₂ h₁ h₂ hH₁.1 hH₂.1 (fun i hi => ⟨hH₁.2.1 i hi, hH₂.2.1 i hi⟩)
    hH₁.2.2 hH₂.2.2
  have hcard : (chTuples P F₁ F₂).card =
      (F₁.Ich P.N P.xch).card ^ Lch P * (F₂.Ich P.N P.xch).card ^ Lch P := by
    simp [chTuples, Finset.card_product, Fintype.card_piFinset]
  have h0 : ((chTuples P F₁ F₂).card : ℝ≥0∞) ≠ 0 := by
    rw [hcard]; push_cast
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (hne F₁ h₁ hH₁).ne'))
      (pow_ne_zero _ (by exact_mod_cast (hne F₂ h₂ hH₂).ne'))
  rw [← uniformOn_inter_self (Finset.finite_toSet _)]
  have hset : (chTuples P F₁ F₂ : Set _) ∩
      {ls : (Fin (Lch P) → ℕ × ℕ) × (Fin (Lch P) → ℕ × ℕ) |
        Nat.card (F₁.jointKernel h₁ ls.1) * Nat.card (F₂.jointKernel h₂ ls.2) ≤ 4} =
      (((chTuples P F₁ F₂).filter fun ls =>
        Nat.card (F₁.jointKernel h₁ ls.1) * Nat.card (F₂.jointKernel h₂ ls.2) ≤ 4 :
          Finset _) : Set _) := by
    ext ls
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_coe]
  rw [hset, uniformOn_apply_finset, Finset.inter_eq_right.2 (Finset.filter_subset _ _),
    ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl (by simp)),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hcard]; push_cast
  exact hc

/-- **Step 2's `98/100`** (Proof of Theorem 1.1, Step 3, PDF p. 47: "By Lemma 5.1(3), Step 2
finishes without timeout and yields `dim_{𝔽₂}(E₁ × E₂) ≤ 2` with probability `≥ 98/100`"): for
the `L_ch` i.i.d. capped draws from `I_ch(1)` and `I_ch(2)` (`Comp.iidDraw (chDraw P f̃_ι) L_ch`,
Definition 6.1 Step 2, PDF p. 45), the probability that both finish without timeout with
`|E₁| |E₂| ≤ 4` (`dim_{𝔽₂}(E₁ × E₂) ≤ 2`) is `≥ 98/100`. From `iid_pair_cert_ge` with
Lemma 5.1(3) (`lemma_5_1_3`: the `99/100` and the timeout `≤ L_N(1/3, −1)`), the law of one
capped draw (`chDraw_real`) and `2 L_ch L_N(1/3, −1) ≤ 1/100` (`Lch_timeout_le`). -/
theorem chDraw_jointKernel_card_le_four_ge (hC : ClassicalInputs) : EvParams fun P =>
    ∀ (F₁ F₂ : FormField) (h₁ : F₁.Hyp) (h₂ : F₂.Hyp), CertHyp P F₁ → CertHyp P F₂ →
      ∀ prim : Primitives,
      (98 / 100 : ℝ) ≤ ∑ t ∈ Fintype.piFinset (fun _ : Fin (Lch P) => F₁.Ich P.N P.xch),
        ∑ u ∈ Fintype.piFinset (fun _ : Fin (Lch P) => F₂.Ich P.N P.xch),
          ((Comp.iidDraw (prim.chDraw P F₁.ftil) (Lch P)).outProb (· = some t)).toReal *
          ((Comp.iidDraw (prim.chDraw P F₂.ftil) (Lch P)).outProb (· = some u)).toReal *
          (if Nat.card (F₁.jointKernel h₁ t) * Nat.card (F₂.jointKernel h₂ u) ≤ 4 then 1
            else 0) := by
  refine ((((lemma_5_1_3 hC).2.2).and Lch_timeout_le).and
    ((xch_div_four_log_le_card_Ich hC).and char_field_facts)).mono
    fun P hP hall F₁ F₂ h₁ h₂ hH₁ hH₂ prim => ?_
  obtain ⟨⟨h513, hLch⟩, hI, hfacts⟩ := hall
  classical
  obtain ⟨htime, hprob⟩ := h513 F₁ F₂ h₁ h₂ hH₁ hH₂
  -- one field: the law of the capped draw and `I_ch ≠ ∅`
  have law : ∀ (F : FormField) (hF : F.Hyp), CertHyp P F →
      (F.Ich P.N P.xch).Nonempty ∧
      (∀ x ∈ F.Ich P.N P.xch, ((prim.chDraw P F.ftil).outProb (· = some x)).toReal ≤
        1 / (F.Ich P.N P.xch).card) ∧
      ((prim.chDraw P F.ftil).outProb (· = none)).toReal +
        ∑ x ∈ F.Ich P.N P.xch, ((prim.chDraw P F.ftil).outProb (· = some x)).toReal = 1 := by
    intro F hF hH
    obtain ⟨hf, hdeg, hdd, hK, hd, h1, hx20⟩ := hfacts F hF hH
    have hr := prim.chDraw_real P F.ftil hf hdeg hdd hK hd h1
    rw [← Ich_eq_IchF F hF] at hr
    refine ⟨?_, hr.1, hr.2⟩
    have hx : (20 : ℝ) ≤ P.xch := by exact_mod_cast hx20
    have hpos : (0 : ℝ) < (P.xch : ℝ) / (4 * Real.log P.xch) :=
      div_pos (by linarith) (by have := Real.log_pos (by linarith : (1 : ℝ) < P.xch); positivity)
    have hc := lt_of_lt_of_le hpos (hI F hF hH)
    exact Finset.card_pos.1 (by exact_mod_cast hc)
  obtain ⟨ne₁, hu₁, hm₁⟩ := law F₁ h₁ hH₁
  obtain ⟨ne₂, hu₂, hm₂⟩ := law F₂ h₂ hH₂
  have hsmall : (Lch P : ℝ) * (((prim.chDraw P F₁.ftil).outProb (· = none)).toReal +
      ((prim.chDraw P F₂.ftil).outProb (· = none)).toReal) ≤ 1 / 100 := by
    have t₁ := (htime prim).1
    have t₂ := (htime prim).2
    have hL0 : (0 : ℝ) ≤ Lch P := Nat.cast_nonneg _
    nlinarith
  -- Lemma 5.1(3)'s probability under the uniform law, in counts
  have hc : (99 / 100 : ℝ) * ((F₁.Ich P.N P.xch).card ^ Lch P * (F₂.Ich P.N P.xch).card ^ Lch P) ≤
      ((chTuples P F₁ F₂).filter fun ls =>
        Nat.card (F₁.jointKernel h₁ ls.1) * Nat.card (F₂.jointKernel h₂ ls.2) ≤ 4).card := by
    have hcard : (chTuples P F₁ F₂).card =
        (F₁.Ich P.N P.xch).card ^ Lch P * (F₂.Ich P.N P.xch).card ^ Lch P := by
      simp [chTuples, Finset.card_product, Fintype.card_piFinset]
    have hne : ((chTuples P F₁ F₂).card : ℝ≥0∞) ≠ 0 := by
      rw [hcard]; push_cast
      exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Finset.card_pos.2 ne₁).ne'))
        (pow_ne_zero _ (by exact_mod_cast (Finset.card_pos.2 ne₂).ne'))
    have hset : (chTuples P F₁ F₂ : Set _) ∩
        {ls : (Fin (Lch P) → ℕ × ℕ) × (Fin (Lch P) → ℕ × ℕ) |
          Nat.card (F₁.jointKernel h₁ ls.1) * Nat.card (F₂.jointKernel h₂ ls.2) ≤ 4} =
        (((chTuples P F₁ F₂).filter fun ls =>
          Nat.card (F₁.jointKernel h₁ ls.1) * Nat.card (F₂.jointKernel h₂ ls.2) ≤ 4 :
            Finset _) : Set _) := by
      ext ls
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_coe]
    rw [← uniformOn_inter_self (Finset.finite_toSet _), hset, uniformOn_apply_finset,
      Finset.inter_eq_right.2 (Finset.filter_subset _ _),
      ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl (by simp)), hcard] at hprob
    have := ENNReal.toReal_mono (by simp) hprob
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at this
    push_cast at this
    simpa using this
  have h := (iid_pair_cert_ge (F₁.Ich P.N P.xch) (F₂.Ich P.N P.xch) ne₁ ne₂
    (fun x => ((prim.chDraw P F₁.ftil).outProb (· = some x)).toReal)
    (fun x => ((prim.chDraw P F₂.ftil).outProb (· = some x)).toReal)
    ((prim.chDraw P F₁.ftil).outProb (· = none)).toReal
    ((prim.chDraw P F₂.ftil).outProb (· = none)).toReal
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) hu₁ hu₂
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hm₁ hm₂ (Lch P)
    (fun ls => Nat.card (F₁.jointKernel h₁ ls.1) * Nat.card (F₂.jointKernel h₂ ls.2) ≤ 4)
    hc).2 hsmall
  refine h.trans_eq (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_)
  rw [Comp.iidDraw_law (prim.meas_chDraw P _), Comp.iidDraw_law (prim.meas_chDraw P _),
    ENNReal.toReal_prod, ENNReal.toReal_prod]

end IntegerFactorization
