import IntegerFactorization.Sec6.Budget

/-!
# Theorem 1.1 from the classical inputs — item T6.5

`theorem_1_1_of_classical` combines the program-level theorem (`factoring_program_exists`) with
the compilation theorem (`Model.compile`) and the TM2 → KTM simulation (`Model.tm2_to_ktm`). The
only analytic ingredient is `LeL13_transfer` (T0.1): a constant factor and the input length cost
one unit of exponent.

Open: this reduction still depends on `sorry`s, among them `Model.compile`, `Model.tm2_to_ktm`
and the program-level budget lemmas (`scripts/status.sh` lists them).
-/

namespace IntegerFactorization

open Model MeasureTheory Real
open scoped ENNReal

/-- **T6.5** Theorem 1.1, assuming the classical inputs (including AKS, C8). -/
theorem theorem_1_1_of_classical (hC : ClassicalInputs) : Theorem_1_1 := by
  obtain ⟨p, hcorr, htime, hspace⟩ := factoring_program_exists hC
  obtain ⟨M, C, hC0, hM⟩ := compile hC.aks p
  obtain ⟨K, D, hK⟩ := tm2_to_ktm M
  -- the factoring program halts on every coin sequence
  have hH : ∀ N : ℕ, 2 ≤ N → ∀ ω, (p.run [(N : ℤ)] ω).isSome := by
    intro N hN ω
    obtain ⟨r, hr, -⟩ := hcorr N hN ω
    rw [hr]; rfl
  -- the two constant overheads combine into `D (C + 1)`
  have key : ∀ a e s : ℝ≥0∞, a ≤ ENNReal.ofReal C * (e + s + 1) →
      (D : ℝ≥0∞) * (a + s + 1) ≤ ENNReal.ofReal (D * (C + 1)) * (e + s + 1) := by
    intro a e s ha
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg D), ENNReal.ofReal_natCast,
      ENNReal.ofReal_add hC0.le zero_le_one, ENNReal.ofReal_one, mul_assoc, add_mul, one_mul,
      add_assoc a]
    gcongr
    exact le_add_self
  have : IsProbabilityMeasure coinMeasure := by unfold coinMeasure; infer_instance
  refine ⟨K, fun N hN => ?_, fun N hN ω t ht => ?_, ?_, ?_⟩
  · -- halting on every coin sequence, in particular with probability one
    have hempty : {ω | K.time N ω = ⊤} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => (hM N hN (hH N hN)).1 ω ((hK N ω).1.mp h)
    rw [hempty, measure_empty]
  · -- zero error
    obtain ⟨s, hs, hout⟩ := (hK N ω).2.1 t ht
    obtain ⟨ω', r, hr, hout'⟩ := (hM N hN (hH N hN)).2.1 ω s hs
    obtain ⟨r', hr', he⟩ := hcorr N hN ω'
    rw [hr] at hr'
    cases hr'
    rwa [hout', he] at hout
  · -- expected time
    have h := LeL13_transfer _ 104 (D * (C + 1)) (by norm_num) htime
    intro ε hε
    filter_upwards [h ε hε, Filter.eventually_ge_atTop 2] with N hN h2
    calc ∫⁻ ω, (K.time N ω : ℝ≥0∞) ∂coinMeasure
        ≤ ∫⁻ ω, (D : ℝ≥0∞) * ((M.time N ω : ℝ≥0∞) + Nat.size N + 1) ∂coinMeasure := by
          refine lintegral_mono fun ω => ?_
          have := ENat.toENNReal_le.mpr (hK N ω).2.2.1
          push_cast at this
          exact this
      _ = (D : ℝ≥0∞) * (∫⁻ ω, (M.time N ω : ℝ≥0∞) ∂coinMeasure + Nat.size N + 1) := by
          rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top D),
            lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
            lintegral_const, lintegral_const, measure_univ, mul_one, mul_one]
      _ ≤ _ := key _ _ _ (hM N h2 (hH N h2)).2.2.1
      _ ≤ _ := hN
      _ = _ := by norm_num
  · -- worst-case space
    have h := LeL13_transfer _ 38 (D * (C + 1)) (by norm_num) hspace
    intro ε hε
    filter_upwards [h ε hε, Filter.eventually_ge_atTop 16] with N hN h16
    have h2 : 2 ≤ N := by omega
    have hKM : K.worstSpace N ≤ D * (M.worstSpace N + 1) :=
      iSup_le fun ω => (hK N ω).2.2.2.trans (by gcongr; exact le_iSup (M.space N ·) ω)
    calc (K.worstSpace N : ℝ≥0∞)
        ≤ (D : ℝ≥0∞) * ((M.worstSpace N : ℝ≥0∞) + Nat.size N + 1) := by
          have := ENat.toENNReal_le.mpr hKM
          push_cast at this
          refine this.trans ?_
          gcongr
          exact le_add_right le_rfl
      _ ≤ _ := key _ _ _ (hM N h2 (hH N h2)).2.2.2
      _ ≤ _ := hN
      _ ≤ ENNReal.ofReal (exp ((40 + ε) * Lambda13 N)) := by
        apply ENNReal.ofReal_le_ofReal
        apply exp_le_exp.2
        apply mul_le_mul_of_nonneg_right (by linarith)
        have hN1 : (1 : ℝ) ≤ log N := by
          rw [le_log_iff_exp_le (by positivity)]
          have : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
          have : (16 : ℝ) ≤ N := by exact_mod_cast h16
          linarith
        unfold Lambda13
        exact mul_nonneg (rpow_nonneg (by linarith) _) (rpow_nonneg (log_nonneg hN1) _)

end IntegerFactorization
