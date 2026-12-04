module

public import IntegerFactorization.Asymp.LNotation

@[expose] public section

/-!
# Growth of the scales `ln N`, `ln ln N`, `Υ`, `Λ_{1/3}`, `Λ_{2/3}`

Write `a = (ln x)^{1/3}` and `b = (ln ln x)^{1/3}`. Then
`ln x = a³`, `ln ln x = b³`, `Υ(x) = a/b`, `Λ_{1/3}(x) = a b²`, `Λ_{2/3}(x) = a² b`
(`scales_eq`). Every parameter inequality of Lemma 2.8 is then a polynomial inequality in
`a, b` plus the facts that `b` and `Υ = a/b` are eventually as large as we like
(`eventually_loglog_ge`, `eventually_Ups_ge`).
-/

namespace IntegerFactorization

open Real Filter

/-- `a = (ln x)^{1/3}`. -/
noncomputable def sA (x : ℝ) : ℝ := log x ^ ((1 : ℝ) / 3)
/-- `b = (ln ln x)^{1/3}`. -/
noncomputable def sB (x : ℝ) : ℝ := log (log x) ^ ((1 : ℝ) / 3)

theorem rpow_third_cube {y : ℝ} (hy : 0 ≤ y) : (y ^ ((1 : ℝ) / 3)) ^ 3 = y := by
  rw [← rpow_natCast, ← rpow_mul hy]; norm_num

theorem rpow_two_thirds {y : ℝ} (hy : 0 ≤ y) : y ^ ((2 : ℝ) / 3) = (y ^ ((1 : ℝ) / 3)) ^ 2 := by
  rw [← rpow_natCast, ← rpow_mul hy]; norm_num

/-- The scales in terms of `a` and `b` (valid once `ln ln x ≥ 0`, i.e. `ln x ≥ 1`). -/
theorem scales_eq {x : ℝ} (hx : 1 ≤ log x) :
    log x = sA x ^ 3 ∧ log (log x) = sB x ^ 3 ∧ Ups x = sA x / sB x ∧
      Lambda13 x = sA x * sB x ^ 2 ∧ Lambda23 x = sA x ^ 2 * sB x := by
  have h1 : 0 ≤ log x := by linarith
  have h2 : 0 ≤ log (log x) := log_nonneg hx
  refine ⟨(rpow_third_cube h1).symm, (rpow_third_cube h2).symm, ?_, ?_, ?_⟩
  · unfold Ups sA sB; rw [div_rpow h1 h2]
  · unfold Lambda13 sA sB; rw [rpow_two_thirds h2]
  · unfold Lambda23 sA sB; rw [rpow_two_thirds h1]

theorem sA_pos {x : ℝ} (hx : 0 < log x) : 0 < sA x := rpow_pos_of_pos hx _

theorem sB_pos {x : ℝ} (hx : 1 < log x) : 0 < sB x := rpow_pos_of_pos (log_pos hx) _

/-- `ln x → ∞` along `ℕ`. -/
theorem tendsto_log_nat : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem eventually_log_ge (A : ℝ) : ∀ᶠ N : ℕ in atTop, A ≤ log (N : ℝ) :=
  tendsto_log_nat.eventually_ge_atTop A

theorem eventually_loglog_ge (A : ℝ) : ∀ᶠ N : ℕ in atTop, A ≤ log (log (N : ℝ)) :=
  (tendsto_log_atTop.comp tendsto_log_nat).eventually_ge_atTop A

/-- `Υ³ = ln x / ln ln x ≥ √(ln x)/2`. -/
theorem Ups_cube_ge {x : ℝ} (hx : 1 < log x) : sqrt (log x) / 2 ≤ Ups x ^ 3 := by
  have h1 : 0 < log (log x) := log_pos hx
  have hcube : Ups x ^ 3 = log x / log (log x) := by
    unfold Ups; exact rpow_third_cube (div_nonneg (by linarith) h1.le)
  rw [hcube, le_div_iff₀ h1]
  have hl : log (log x) ≤ 2 * sqrt (log x) := by
    have := log_le_rpow_div (x := log x) (by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← sqrt_eq_rpow] at this; linarith
  have hs : sqrt (log x) * sqrt (log x) = log x := mul_self_sqrt (by linarith)
  nlinarith [sqrt_nonneg (log x)]

theorem Ups_pos {x : ℝ} (hx : 1 < log x) : 0 < Ups x := by
  unfold Ups; exact rpow_pos_of_pos (div_pos (by linarith) (log_pos hx)) _

/-- `Υ(N) → ∞`. -/
theorem eventually_Ups_ge (A : ℝ) : ∀ᶠ N : ℕ in atTop, A ≤ Ups (N : ℝ) := by
  have hA : 0 ≤ max A 0 := le_max_right _ _
  filter_upwards [eventually_log_ge (max 2 ((2 * max A 0 ^ 3) ^ 2))] with N hN
  have h2 : 2 ≤ log (N : ℝ) := le_trans (le_max_left _ _) hN
  have hc := Ups_cube_ge (x := (N : ℝ)) (by linarith)
  have hs : 2 * max A 0 ^ 3 ≤ sqrt (log (N : ℝ)) :=
    le_sqrt_of_sq_le (le_trans (le_max_right _ _) hN)
  have : max A 0 ^ 3 ≤ Ups (N : ℝ) ^ 3 := by linarith
  exact le_trans (le_max_left _ _)
    ((pow_le_pow_iff_left₀ hA (Ups_pos (by linarith)).le (by norm_num)).1 this)

/-- `Υ ≤ ln x` once `ln x ≥ e`. -/
theorem Ups_le_log {x : ℝ} (hx : exp 1 ≤ log x) : Ups x ≤ log x := by
  have he : (2 : ℝ) < exp 1 := by linarith [add_one_le_exp (1 : ℝ), exp_one_gt_d9]
  have hl : 1 < log x := by linarith
  have hll : 1 ≤ log (log x) := by rw [le_log_iff_exp_le (by linarith)]; exact hx
  obtain ⟨e1, e2, e3, -, -⟩ := scales_eq hl.le
  have ha0 := sA_pos (x := x) (by linarith)
  have hb0 := sB_pos hl
  have hb : 1 ≤ sB x := by
    by_contra h; push Not at h
    have := pow_lt_one₀ hb0.le h (show 3 ≠ 0 by norm_num)
    linarith
  have ha : 1 ≤ sA x := by
    by_contra h; push Not at h
    have := pow_lt_one₀ ha0.le h (show 3 ≠ 0 by norm_num)
    linarith
  rw [e3, e1, div_le_iff₀ hb0]
  have h1 : sA x ≤ sA x ^ 3 := by
    calc sA x = sA x * 1 * 1 := by ring
      _ ≤ sA x * sA x * sA x := by gcongr
      _ = sA x ^ 3 := by ring
  nlinarith

/-- `Υ³ ≤ ln x` once `ln ln x ≥ 1`. -/
theorem Ups_cube_le {x : ℝ} (hx : exp 1 ≤ log x) : Ups x ^ 3 ≤ log x := by
  have he : (2 : ℝ) < exp 1 := by linarith [add_one_le_exp (1 : ℝ), exp_one_gt_d9]
  have hl : 1 < log x := by linarith
  have hll : 1 ≤ log (log x) := by rw [le_log_iff_exp_le (by linarith)]; exact hx
  have hcube : Ups x ^ 3 = log x / log (log x) := by
    unfold Ups; exact rpow_third_cube (div_nonneg (by linarith) (by linarith))
  rw [hcube]; exact div_le_self (by linarith) hll

/-- `4 (8Υ)^{4Υ} ≤ N` eventually (used to show `Q₀ ≥ 4 r₀`). -/
theorem eventually_Ups_pow_le :
    ∀ᶠ N : ℕ in atTop, 4 * (8 * Ups N) ^ (4 * Ups N) ≤ (N : ℝ) := by
  filter_upwards [eventually_log_ge (max (exp 1) (26 ^ 2)), eventually_Ups_ge 1,
    eventually_gt_atTop 0] with N hN hU hN0
  set ℓ := log (N : ℝ)
  set U := Ups (N : ℝ)
  have hl1 : exp 1 ≤ ℓ := le_trans (le_max_left _ _) hN
  have hl2 : 26 ^ 2 ≤ ℓ := le_trans (le_max_right _ _) hN
  have hc := Ups_cube_le hl1
  have hU0 : 0 < U := by linarith
  have hlog : log (8 * U) ≤ 2 * sqrt (8 * U) := by
    have := log_le_rpow_div (x := 8 * U) (by positivity) (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← sqrt_eq_rpow] at this; linarith
  have hsq : U * sqrt (8 * U) ≤ 3 * sqrt ℓ := by
    have h8 : sqrt (8 * U) ^ 2 = 8 * U := sq_sqrt (by positivity)
    have hl : sqrt ℓ ^ 2 = ℓ := sq_sqrt (by linarith)
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)).1 ?_
    rw [mul_pow, mul_pow, h8, hl]; nlinarith
  have hs : 26 ≤ sqrt ℓ := le_sqrt_of_sq_le hl2
  have hss : sqrt ℓ * sqrt ℓ = ℓ := mul_self_sqrt (by linarith)
  have hkey : log 4 + 4 * U * log (8 * U) ≤ ℓ := by
    have h4 : log 4 ≤ 2 := by
      rw [log_le_iff_le_exp (by norm_num)]
      have := add_one_le_exp (1 : ℝ)
      have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      nlinarith
    nlinarith [sqrt_nonneg (8 * U)]
  calc 4 * (8 * U) ^ (4 * U) = exp (log 4 + 4 * U * log (8 * U)) := by
        rw [exp_add, exp_log (by norm_num), rpow_def_of_pos (by positivity)]; ring_nf
    _ ≤ exp ℓ := exp_le_exp.2 hkey
    _ = N := exp_log (by exact_mod_cast hN0)


theorem exp_half_le_two : exp (1 / 2 : ℝ) ≤ 2 := by
  have h : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
  have := exp_one_lt_d9
  nlinarith [exp_pos (1 / 2 : ℝ)]

/-- `(Q + 1)^n ≤ 2 Q^n` when `2n ≤ Q`. -/
theorem succ_pow_le_two_mul {Q : ℝ} {n : ℕ} (hQ : 0 < Q) (hn : 2 * (n : ℝ) ≤ Q) :
    (Q + 1) ^ n ≤ 2 * Q ^ n := by
  have h1 : Q + 1 = Q * (1 + 1 / Q) := by field_simp
  have h2 : (1 + 1 / Q) ^ n ≤ exp (n / Q) := by
    calc (1 + 1 / Q) ^ n ≤ exp (1 / Q) ^ n := by
          gcongr; linarith [add_one_le_exp (1 / Q)]
      _ = exp (n / Q) := by rw [← exp_nat_mul]; ring_nf
  have h3 : exp (n / Q) ≤ 2 := by
    refine le_trans (exp_le_exp.2 ?_) exp_half_le_two
    rw [div_le_iff₀ hQ]; linarith
  rw [h1, mul_pow, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)

theorem Lambda23_eq_div {x : ℝ} (hx : 1 < log x) : Lambda23 x = log x / Ups x := by
  obtain ⟨e1, -, e3, -, e5⟩ := scales_eq hx.le
  have ha := sA_pos (x := x) (by linarith)
  have hb := sB_pos hx
  rw [e5, e3, e1]; field_simp

theorem Lambda13_eq_div {x : ℝ} (hx : 1 < log x) : Lambda13 x = log x / Ups x ^ 2 := by
  obtain ⟨e1, -, e3, e4, -⟩ := scales_eq hx.le
  have ha := sA_pos (x := x) (by linarith)
  have hb := sB_pos hx
  rw [e4, e3, e1]; field_simp

/-- `Υ · ln ln x = Λ_{1/3}(x)`. -/
theorem Ups_mul_loglog {x : ℝ} (hx : 1 < log x) : Ups x * log (log x) = Lambda13 x := by
  obtain ⟨-, e2, e3, e4, -⟩ := scales_eq hx.le
  have hb := sB_pos hx
  rw [e3, e2, e4]; field_simp

end IntegerFactorization
