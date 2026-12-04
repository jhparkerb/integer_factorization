module

public import IntegerFactorization.Asymp.Growth

@[expose] public section

/-!
# Eventual numerical comparisons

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

namespace IntegerFactorization

open Real Filter

/-- Eventually `C (ln ln N + 2)³ ((ln N + 1)^{1/4} + 1) ≤ Λ_{1/3}(N)`. -/
theorem eventually_loglog_cube_mul_log_quarter_le (C : ℝ) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, C * (log (log (N : ℝ)) + 2) ^ 3 * ((log (N : ℝ) + 1) ^ ((1 : ℝ) / 4) + 1)
      ≤ Lambda13 N := by
  have hb := (isLittleO_pow_exp_atTop (n := 3)).bound
    (show (0 : ℝ) < 1 / (24 * 1728 * C) by positivity)
  have hy : Tendsto (fun N : ℕ => log (log (N : ℝ)) / 12) atTop atTop :=
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).atTop_div_const
      (by norm_num)
  filter_upwards [hy.eventually hb, eventually_exp_one_le_log, eventually_loglog_ge 2]
    with N hN he hy2
  simp only [norm_pow, norm_eq_abs, abs_exp] at hN
  set t := log (N : ℝ)
  set y := log t
  have ht : 0 < t := lt_of_lt_of_le (exp_pos 1) he
  have ht1 : 1 ≤ t := le_trans (by linarith [add_one_le_exp (1 : ℝ)]) he
  have hy0 : 0 ≤ y := by linarith
  rw [abs_of_nonneg (by positivity)] at hN
  -- `24 C y³ ≤ t^{1/12}`
  have hexp : exp (y / 12) = t ^ ((1 : ℝ) / 12) := by
    rw [rpow_def_of_pos ht]; ring_nf; rfl
  have h1 : 24 * C * y ^ 3 ≤ t ^ ((1 : ℝ) / 12) := by
    rw [← hexp]
    have : y ^ 3 = 1728 * (y / 12) ^ 3 := by ring
    rw [this]
    have h2 := hN
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h2
    nlinarith
  -- `(t+1)^{1/4} ≤ 2 t^{1/4}`
  have hq : (t + 1) ^ ((1 : ℝ) / 4) ≤ 2 * t ^ ((1 : ℝ) / 4) := by
    calc (t + 1) ^ ((1 : ℝ) / 4) ≤ (2 * t) ^ ((1 : ℝ) / 4) :=
          rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = 2 ^ ((1 : ℝ) / 4) * t ^ ((1 : ℝ) / 4) := mul_rpow (by norm_num) ht.le
      _ ≤ 2 * t ^ ((1 : ℝ) / 4) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 ^ (1 : ℝ) :=
                rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := rpow_one 2
  have hq1 : 1 ≤ t ^ ((1 : ℝ) / 4) := one_le_rpow ht1 (by norm_num)
  have hy2' : (y + 2) ^ 3 ≤ 8 * y ^ 3 := by
    have : y + 2 ≤ 2 * y := by linarith
    calc (y + 2) ^ 3 ≤ (2 * y) ^ 3 := pow_le_pow_left₀ (by linarith) this 3
      _ = 8 * y ^ 3 := by ring
  have hsplit : t ^ ((1 : ℝ) / 4) * t ^ ((1 : ℝ) / 12) = t ^ ((1 : ℝ) / 3) := by
    rw [← rpow_add ht]; norm_num
  have hpos : 0 ≤ C * (y + 2) ^ 3 := by positivity
  calc C * (y + 2) ^ 3 * ((t + 1) ^ ((1 : ℝ) / 4) + 1)
      ≤ C * (y + 2) ^ 3 * (3 * t ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos
    _ ≤ C * (8 * y ^ 3) * (3 * t ^ ((1 : ℝ) / 4)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hy2' hC.le
    _ = (24 * C * y ^ 3) * t ^ ((1 : ℝ) / 4) := by ring
    _ ≤ t ^ ((1 : ℝ) / 12) * t ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = t ^ ((1 : ℝ) / 3) := by rw [mul_comm, hsplit]
    _ ≤ Lambda13 N := rpow_third_le_Lambda13 he

end IntegerFactorization

namespace IntegerFactorization

open Real Filter

/-- Eventually `L_N(1/3, a) ≤ e^{−c (ln ln N)²} L_N(1/3, b)` for `a < b`. -/
theorem eventually_L13_le_exp_loglog_mul (c : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ N : ℕ in atTop, L13 N a ≤ exp (-c * log (log (N : ℝ)) ^ 2) * L13 N b := by
  filter_upwards [eventually_exp_loglog_sq_le_L13 c (show 0 < b - a by linarith)] with N h
  have : L13 N a * exp (c * log (log (N : ℝ)) ^ 2) ≤ L13 N b := by
    calc L13 N a * exp (c * log (log (N : ℝ)) ^ 2) ≤ L13 N a * L13 N (b - a) :=
          mul_le_mul_of_nonneg_left h (exp_pos _).le
      _ = L13 N b := by rw [L13_mul]; ring_nf
  calc L13 N a = (L13 N a * exp (c * log (log (N : ℝ)) ^ 2)) *
        exp (-c * log (log (N : ℝ)) ^ 2) := by
        rw [mul_assoc, ← exp_add]; ring_nf; simp
    _ ≤ L13 N b * exp (-c * log (log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right this (exp_pos _).le
    _ = _ := mul_comm _ _

theorem three_le_exp_two : (3 : ℝ) ≤ exp 2 := by linarith [add_one_le_exp (2 : ℝ)]

/-- `2e^x + 1 ≤ e^{x+2}` for `x ≥ 0`. -/
theorem two_exp_add_one_le {x : ℝ} (hx : 0 ≤ x) : 2 * exp x + 1 ≤ exp (x + 2) := by
  have h1 : 1 ≤ exp x := one_le_exp hx
  rw [exp_add]; nlinarith [three_le_exp_two]

/-- `ω(N) ≤ log₂ N`, as `ω(N) log 2 ≤ log N`. -/
theorem card_primeFactors_mul_log_two_le (N : ℕ) :
    (N.primeFactors.card : ℝ) * log 2 ≤ log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h1 : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p := by
    simpa using Finset.pow_card_le_prod N.primeFactors id 2
      fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : ∏ p ∈ N.primeFactors, p ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  have h3 : ((2 : ℕ) ^ N.primeFactors.card : ℝ) ≤ N := by exact_mod_cast h1.trans h2
  have := log_le_log (by positivity) h3
  rwa [Nat.cast_ofNat, log_pow] at this

/-- `|ln x − ln y| ≤ |x − y| / m` for `x, y ≥ m > 0`. -/
theorem abs_log_sub_le {x y m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / m := by
  have hx0 : 0 < x := lt_of_lt_of_le hm hx
  have hy0 : 0 < y := lt_of_lt_of_le hm hy
  have key : ∀ a b : ℝ, m ≤ b → 0 < a → Real.log a - Real.log b ≤ |a - b| / m := by
    intro a b hb ha0
    have hb0 : 0 < b := lt_of_lt_of_le hm hb
    have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [Real.log_div ha0.ne' hb0.ne'] at h1
    have h2 : a / b - 1 = (a - b) / b := by field_simp
    rw [h2] at h1
    refine h1.trans ?_
    rw [div_le_div_iff₀ hb0 hm]
    have e1 := mul_le_mul_of_nonneg_left hb (abs_nonneg (a - b))
    have e2 := mul_le_mul_of_nonneg_right (le_abs_self (a - b)) hm.le
    linarith
  rw [abs_le]
  constructor
  · have := key y x hx hy0
    rw [abs_sub_comm] at this
    linarith
  · exact key x y hy hx0

end IntegerFactorization
