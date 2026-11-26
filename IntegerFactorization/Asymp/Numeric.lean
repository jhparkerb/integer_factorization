import IntegerFactorization.Asymp.Growth

/-!
# Eventual numerical comparisons (T0.1)

Toolkit for the `*_numeric` skeleton steps: comparisons between constants, polylogarithmic
factors, `exp(c (ln ln N)²)` and `L_N(1/3, c)`, all eventually in `N : ℕ`.
-/

namespace IntegerFactorization

open Real Filter

/-- Eventually `K ≤ L_N(1/3, δ)` for `δ > 0`. -/
theorem eventually_const_le_L13 (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, K ≤ L13 N δ := by
  filter_upwards [polylog_le_L13 K 0 hδ] with N h
  simpa [L13] using h

/-- Eventually `exp(k (ln ln N)²) ≤ L_N(1/3, δ)` for every `k` and `δ > 0`. -/
theorem eventually_exp_loglog_sq_le_L13 (k : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, exp (k * log (log (N : ℝ)) ^ 2) ≤ L13 N δ := by
  have hk : 0 < |k| + 1 := by positivity
  filter_upwards [exp_loglog_sq_le_L13 (show 0 < δ / (|k| + 1) by positivity)] with N h
  unfold L13
  rw [exp_le_exp] at h ⊢
  have h0 : 0 ≤ log (log (N : ℝ)) ^ 2 := sq_nonneg _
  calc k * log (log (N : ℝ)) ^ 2 ≤ (|k| + 1) * log (log (N : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self k]) h0
    _ ≤ (|k| + 1) * (δ / (|k| + 1) * Lambda13 N) := mul_le_mul_of_nonneg_left h hk.le
    _ = δ * Lambda13 N := by field_simp

/-- Eventually `K e^{−a (ln ln N)²} ≤ e^{−b (ln ln N)²}` for `b < a`. -/
theorem eventually_const_mul_exp_loglog_le (K : ℝ) {a b : ℝ} (hab : b < a) :
    ∀ᶠ N : ℕ in atTop,
      K * exp (-a * log (log (N : ℝ)) ^ 2) ≤ exp (-b * log (log (N : ℝ)) ^ 2) := by
  filter_upwards [eventually_loglog_ge (|K| / (a - b) + 1)] with N h
  set x := log (log (N : ℝ))
  have hab' : 0 < a - b := by linarith
  have hx1 : 1 ≤ x := by
    have : 0 ≤ |K| / (a - b) := by positivity
    linarith
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have hK : |K| ≤ (a - b) * x ^ 2 := by
    have : |K| / (a - b) ≤ x ^ 2 := by linarith
    rwa [div_le_iff₀ hab', mul_comm] at this
  have he : K ≤ exp ((a - b) * x ^ 2) := by
    linarith [le_abs_self K, add_one_le_exp ((a - b) * x ^ 2)]
  calc K * exp (-a * x ^ 2) ≤ exp ((a - b) * x ^ 2) * exp (-a * x ^ 2) :=
        mul_le_mul_of_nonneg_right he (exp_pos _).le
    _ = exp (-b * x ^ 2) := by rw [← exp_add]; ring_nf

/-- Eventually `e^{−a (ln ln N)²} ≤ η` for `a > 0`, `η > 0`. -/
theorem eventually_exp_loglog_le {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, exp (-a * log (log (N : ℝ)) ^ 2) ≤ η := by
  filter_upwards [eventually_loglog_ge (1 / (a * η) + 1)] with N h
  set x := log (log (N : ℝ))
  have h0 : 0 < 1 / (a * η) := by positivity
  have hx1 : 1 ≤ x := by linarith
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have hax : 1 / η ≤ a * x ^ 2 := by
    have : 1 / (a * η) ≤ x ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ hη]; nlinarith
  rw [neg_mul, exp_neg, inv_le_comm₀ (exp_pos _) hη]
  calc η⁻¹ = 1 / η := by ring
    _ ≤ a * x ^ 2 := hax
    _ ≤ a * x ^ 2 + 1 := by linarith
    _ ≤ exp (a * x ^ 2) := add_one_le_exp _

/-- Eventually `K (ln N + 1)^k L_N(1/3, −ε) ≤ e^{−c (ln ln N)²}` for `ε > 0`. -/
theorem eventually_polylog_L13_le_exp_loglog (K : ℝ) (k : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      K * (log (N : ℝ) + 1) ^ k * L13 N (-ε) ≤ exp (-c * log (log (N : ℝ)) ^ 2) := by
  filter_upwards [polylog_le_L13 K k (show 0 < ε / 2 by positivity),
    eventually_exp_loglog_sq_le_L13 c (show 0 < ε / 2 by positivity)] with N h1 h2
  unfold L13 at h2 ⊢
  calc K * (log (N : ℝ) + 1) ^ k * exp (-ε * Lambda13 N)
        ≤ exp (ε / 2 * Lambda13 N) * exp (-ε * Lambda13 N) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = (exp (c * log (log (N : ℝ)) ^ 2))⁻¹ * (exp (c * log (log (N : ℝ)) ^ 2) *
          exp (-(ε / 2) * Lambda13 N)) := by
        rw [← mul_assoc, inv_mul_cancel₀ (exp_pos _).ne', one_mul, ← exp_add]; ring_nf
    _ ≤ (exp (c * log (log (N : ℝ)) ^ 2))⁻¹ * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← exp_add, exp_le_one_iff]
        have : c * log (log (N : ℝ)) ^ 2 ≤ ε / 2 * Lambda13 N := (exp_le_exp.1 h2)
        linarith
    _ = exp (-c * log (log (N : ℝ)) ^ 2) := by rw [mul_one, ← exp_neg]; ring_nf

/-- Eventually `K (ln N + 1)^k L_N(1/3, −ε) ≤ η` for `ε > 0`, `η > 0`. -/
theorem eventually_polylog_L13_le (K : ℝ) (k : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, K * (log (N : ℝ) + 1) ^ k * L13 N (-ε) ≤ η := by
  filter_upwards [eventually_polylog_L13_le_exp_loglog K k 1 hε,
    eventually_exp_loglog_le one_pos hη] with N h1 h2
  exact h1.trans h2

/-- `L13` is monotone in the exponent once `Λ_{1/3}(N) ≥ 0`. -/
theorem L13_mono_of_nonneg {x a b : ℝ} (hx : 0 ≤ Lambda13 x) (hab : a ≤ b) : L13 x a ≤ L13 x b :=
  exp_le_exp.2 (mul_le_mul_of_nonneg_right hab hx)

/-- Eventually `L_N(1/3, a) ≤ L_N(1/3, b)` for `a ≤ b`. -/
theorem eventually_L13_mono {a b : ℝ} (hab : a ≤ b) : ∀ᶠ N : ℕ in atTop, L13 N a ≤ L13 N b := by
  filter_upwards [eventually_Lambda13_nonneg] with N h
  exact L13_mono_of_nonneg h hab

/-- Eventually `K L_N(1/3, a) ≤ L_N(1/3, b)` for `a < b`. -/
theorem eventually_const_mul_L13_le (K : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ N : ℕ in atTop, K * L13 N a ≤ L13 N b := by
  filter_upwards [eventually_const_le_L13 K (show 0 < b - a by linarith)] with N h
  calc K * L13 N a ≤ L13 N (b - a) * L13 N a := mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = L13 N b := by rw [L13_mul]; ring_nf

/-- Eventually `K (ln N + 1)^k L_N(1/3, a) ≤ L_N(1/3, b)` for `a < b`. -/
theorem eventually_polylog_mul_L13_le (K : ℝ) (k : ℕ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ N : ℕ in atTop, K * (log (N : ℝ) + 1) ^ k * L13 N a ≤ L13 N b := by
  filter_upwards [polylog_le_L13 K k (show 0 < b - a by linarith)] with N h
  calc K * (log (N : ℝ) + 1) ^ k * L13 N a ≤ L13 N (b - a) * L13 N a :=
        mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = L13 N b := by rw [L13_mul]; ring_nf

end IntegerFactorization
