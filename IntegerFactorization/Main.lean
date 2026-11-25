import IntegerFactorization.Sec6.Machine

/-!
# Theorem 1.1 from the classical inputs — item T6.5

`theorem_1_1_of_classical` combines the program-level theorem (`factoring_program_exists`) with
the compilation theorem (`Model.compile`). The only analytic ingredient is `LeL13_transfer`
(T0.1): a constant factor and the input length cost one unit of exponent.
-/

namespace IntegerFactorization

open Model MeasureTheory Real
open scoped ENNReal

/-- **T0.1** `f ≤ L_N[1/3, c]` implies `K (f + size N + 1) ≤ L_N[1/3, c + 1]`. -/
theorem LeL13_transfer (f : ℕ → ℝ≥0∞) (c K : ℝ) (hc : 0 ≤ c) (hf : LeL13 f c) :
    LeL13 (fun N => ENNReal.ofReal K * (f N + (Nat.size N : ℝ≥0∞) + 1)) (c + 1) := by
  sorry

/-- **T6.5** Theorem 1.1, assuming the classical inputs (including AKS, C8). -/
theorem theorem_1_1_of_classical (hC : ClassicalInputs) : Theorem_1_1 := by
  obtain ⟨p, hcorr, htime, hspace⟩ := factoring_program_exists hC
  obtain ⟨M, C, -, hM⟩ := compile p
  refine ⟨M, fun N hN => ?_, fun N hN ω t ht => ?_, ?_, ?_⟩
  · -- halting with probability one
    have hempty : {ω | p.run [(N : ℤ)] ω = none} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      obtain ⟨r, hr, -⟩ := hcorr N hN ω
      rw [hr]; exact Option.some_ne_none r
    rw [(hM N hN).1, hempty, measure_empty]
  · -- zero error
    obtain ⟨ω', r, hr, hout⟩ := (hM N hN).2.1 ω t ht
    obtain ⟨r', hr', he⟩ := hcorr N hN ω'
    rw [hr] at hr'
    cases hr'
    rw [hout, he]
  · -- expected time
    have h := LeL13_transfer _ 104 C (by norm_num) htime
    intro ε hε
    filter_upwards [h ε hε, Filter.eventually_ge_atTop 2] with N hN h2
    calc _ ≤ _ := (hM N h2).2.2.1
      _ ≤ _ := hN
      _ = _ := by norm_num
  · -- worst-case space
    have h := LeL13_transfer _ 38 C (by norm_num) hspace
    intro ε hε
    have hε' : 0 < ε + 1 := by linarith
    filter_upwards [h ε hε, Filter.eventually_ge_atTop 16] with N hN h16
    have h2 : 2 ≤ N := by omega
    calc _ ≤ _ := (hM N h2).2.2.2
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
