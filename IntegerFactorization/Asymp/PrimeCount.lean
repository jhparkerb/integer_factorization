import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import IntegerFactorization.ClassicalInputs
import IntegerFactorization.Asymp.Numeric

/-!
# Primes in dyadic intervals from the prime number theorem (C1)

`primeCounting_half_ge`: `π(x) − π(x/2) ≥ x/(3 ln x)` for large `x`, from `PNTWithError`;
`card_Ioc_filter_prime`: the primes of `(a, b]` are counted by `π(b) − π(a)`.
-/

namespace IntegerFactorization

open Real Filter

theorem intervalIntegrable_inv_log {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t => 1 / log t) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div continuousOn_const
  · exact continuousOn_log.mono fun t ht => by
      simp only [Set.mem_uIcc] at ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      rcases ht with h | h <;> linarith [h.1]
  · intro t ht
    simp only [Set.mem_uIcc] at ht
    have : 2 ≤ t := by rcases ht with h | h <;> linarith [h.1]
    exact (log_pos (by linarith)).ne'

/-- `Li(x) − Li(x/2) ≥ x / (2 ln x)` for `x ≥ 4`. -/
theorem Li_sub_half_ge {x : ℝ} (hx : 4 ≤ x) : x / (2 * log x) ≤ Li x - Li (x / 2) := by
  unfold Li
  rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_inv_log le_rfl (by linarith))
    (intervalIntegrable_inv_log le_rfl (by linarith))]
  have hlx : 0 < log x := log_pos (by linarith)
  have hmono : ∫ _t in (x / 2)..x, 1 / log x ≤ ∫ t in (x / 2)..x, 1 / log t := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (intervalIntegrable_inv_log (by linarith) (by linarith))
    intro t ht
    have ht2 : 2 ≤ t := by linarith [ht.1]
    exact one_div_le_one_div_of_le (log_pos (by linarith)) (log_le_log (by linarith) ht.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  calc x / (2 * log x) = (x - x / 2) * (1 / log x) := by field_simp; ring
    _ ≤ _ := hmono


/-- From C1: `π(x) − π(x/2) ≥ x / (3 ln x)` for large `x`. -/
theorem primeCounting_half_ge (hPNT : PNTWithError) :
    ∀ᶠ x : ℝ in atTop, x / (3 * log x) ≤
        (Nat.primeCounting ⌊x⌋₊ : ℝ) - Nat.primeCounting ⌊x / 2⌋₊ := by
  obtain ⟨c, hc, C, hC1, h⟩ := hPNT
  have hb := (isLittleO_pow_exp_pos_mul_atTop 2 hc).bound (show (0 : ℝ) <
      1 / (24 * C) by positivity)
  have hs : Tendsto (fun x : ℝ => sqrt (log (x / 2))) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by norm_num)))
  filter_upwards [hs.eventually hb, hs.eventually_ge_atTop 1, eventually_ge_atTop (4 : ℝ)]
    with x hx hs1 hx4
  simp only [norm_pow, norm_eq_abs, abs_exp, sq_abs] at hx
  set s := sqrt (log (x / 2))
  have hl2 : 0 < log (x / 2) := log_pos (by linarith)
  have hss : s ^ 2 = log (x / 2) := sq_sqrt hl2.le
  have hlx : log x = s ^ 2 + log 2 := by
    rw [hss, log_div (by linarith) (by norm_num)]; ring
  have hlog2 : log 2 < 1 := by linarith [log_two_lt_d9]
  have hlx2 : log x ≤ 2 * s ^ 2 := by nlinarith [log_two_gt_d9]
  have hlx0 : 0 < log x := log_pos (by linarith)
  -- errors
  have e1 := abs_le.1 (h x (by linarith))
  have e2 := abs_le.1 (h (x / 2) (by linarith))
  have hsx : sqrt (log (x / 2)) ≤ sqrt (log x) :=
      sqrt_le_sqrt (log_le_log (by linarith) (by linarith))
  have hexp1 : exp (-c * sqrt (log x)) ≤ exp (-c * s) :=
    exp_le_exp.2 (by nlinarith)
  have hE : exp (c * s) * exp (-c * s) = 1 := by rw [← exp_add]; simp
  have hErr : C * exp (-c * s) ≤ 1 / (12 * log x) := by
    have h1 : 24 * C * s ^ 2 ≤ exp (c * s) := by
      have := hx; rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at this; linarith
    rw [le_div_iff₀ (by positivity)]
    have hC0 : 0 < C := by linarith
    have hpos : 0 < exp (-c * s) := exp_pos _
    nlinarith [mul_le_mul_of_nonneg_right h1 hpos.le]
  have hLi := Li_sub_half_ge hx4
  have hx0 : 0 < x := by linarith
  have : (Nat.primeCounting ⌊x⌋₊ : ℝ) - Nat.primeCounting ⌊x / 2⌋₊ ≥
      Li x - Li (x / 2) - C * x * exp (-c * s) - C * (x / 2) * exp (-c * s) := by
    have := mul_le_mul_of_nonneg_left hexp1 (show 0 ≤ C * x by positivity)
    have h2s : exp (-c * sqrt (log (x / 2))) = exp (-c * s) := rfl
    nlinarith
  have h3 : C * x * exp (-c * s) + C * (x / 2) * exp (-c * s) ≤ x / (6 * log x) := by
    have : C * x * exp (-c * s) + C * (x / 2) * exp (-c * s) =
        (3 / 2) * x * (C * exp (-c * s)) := by
      ring
    rw [this]
    calc (3 / 2) * x * (C * exp (-c * s)) ≤ (3 / 2) * x * (1 / (12 * log x)) :=
          mul_le_mul_of_nonneg_left hErr (by positivity)
      _ ≤ x / (6 * log x) := by
          rw [show (3 / 2) * x * (1 / (12 * log x)) = x / (8 * log x) by field_simp; ring]
          exact div_le_div_of_nonneg_left hx0.le (by positivity) (by linarith)
  have h4 : x / (3 * log x) = x / (2 * log x) - x / (6 * log x) := by field_simp; ring
  linarith

/-- The primes of `(a, b]` are counted by `π(b) − π(a)`. -/
theorem card_Ioc_filter_prime {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting a := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  have hsub : Nat.primesLE a ⊆ Nat.primesLE b := by
    intro p hp
    rw [Nat.primesLE_eq_filter_range, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  rw [← Finset.card_sdiff_of_subset hsub]
  congr 1
  ext p
  simp only [Nat.primesLE_eq_filter_range, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h3⟩, fun h => by omega⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    exact ⟨⟨by by_contra h; exact h2 ⟨by omega, h3⟩, by omega⟩, h3⟩

end IntegerFactorization
