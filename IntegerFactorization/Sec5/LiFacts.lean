module

public import IntegerFactorization.Asymp.PrimeCount

@[expose] public section

/-!
# Elementary facts on the logarithmic integral `Li` (used in L5.1(3))

`Li x = ∫_2^x dt / ln t`. We prove `Li x ∼ x / ln x` (`Li_asymp`) and the consequence
`Li x − Li (x/2) = (½ + o(1)) Li x` (`Li_diff_half`).
-/

namespace IntegerFactorization

open Real Filter

theorem Li_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ Li x := by
  unfold Li
  apply intervalIntegral.integral_nonneg hx
  intro t ht
  exact div_nonneg zero_le_one (log_pos (by linarith [ht.1])).le

/-- `Li b − Li a ≥ (b − a)/ln b` for `2 ≤ a ≤ b`. -/
theorem Li_seg_ge {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : (b - a) / log b ≤ Li b - Li a := by
  unfold Li
  rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_inv_log le_rfl (by linarith))
    (intervalIntegrable_inv_log le_rfl ha)]
  have hmono : ∫ _t in a..b, 1 / log b ≤ ∫ t in a..b, 1 / log t := by
    apply intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (intervalIntegrable_inv_log (by linarith) (by linarith))
    intro t ht
    exact one_div_le_one_div_of_le (log_pos (by linarith [ht.1])) (log_le_log (by linarith [ht.1])
      ht.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  calc (b - a) / log b = (b - a) * (1 / log b) := by ring
    _ ≤ _ := hmono

/-- `Li b − Li a ≤ (b − a)/ln a` for `2 ≤ a ≤ b`. -/
theorem Li_seg_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : Li b - Li a ≤ (b - a) / log a := by
  unfold Li
  rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_inv_log le_rfl (by linarith))
    (intervalIntegrable_inv_log le_rfl ha)]
  have hmono : ∫ t in a..b, 1 / log t ≤ ∫ _t in a..b, 1 / log a := by
    apply intervalIntegral.integral_mono_on hab
      (intervalIntegrable_inv_log (by linarith) (by linarith)) intervalIntegrable_const
    intro t ht
    exact one_div_le_one_div_of_le (log_pos (by linarith)) (log_le_log (by linarith) ht.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  calc _ ≤ _ := hmono
    _ = (b - a) / log a := by ring

theorem Li_two : Li 2 = 0 := by simp [Li]

theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : log x ≤ 2 * √x := by
  have := Real.log_le_rpow_div hx.le (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Real.sqrt_eq_rpow]
  have h' : log x ≤ x ^ (1 / 2 : ℝ) / (1 / 2) := this
  linarith [h']

theorem log_sq_le {x : ℝ} (hx : 1024 ≤ x) : 2 * log x ^ 2 ≤ x := by
  have hx0 : 0 < x := by linarith
  have h4 : log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
    have := Real.log_le_rpow_div hx0.le (show (0 : ℝ) < 1 / 4 by norm_num)
    have h' : log x ≤ x ^ (1 / 4 : ℝ) / (1 / 4) := this
    linarith [h']
  have h5 : (x ^ (1 / 4 : ℝ)) ^ 2 = √x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h6 : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx0.le _
  have hl0 : 0 ≤ log x := log_nonneg (by linarith)
  have h7 : log x ^ 2 ≤ 16 * √x := by nlinarith
  have h8 : 32 ≤ √x := by
    rw [show (32 : ℝ) = √1024 by
      rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have h1 : √x * √x = x := Real.mul_self_sqrt hx0.le
  nlinarith [Real.sqrt_nonneg x]

theorem sqrt_le_mul {x δ : ℝ} (hδ : 0 < δ) (hx : 16 ≤ x) (hL : 4 / δ ≤ log x) :
    √x ≤ δ * x := by
  have hx0 : 0 < x := by linarith
  have h1 : √x * √x = x := Real.mul_self_sqrt hx0.le
  have h2 : 1 / δ ≤ √x := by
    have hlogsq := log_le_two_sqrt hx0
    have e1 : (4 : ℝ) / δ = 4 * (1 / δ) := by ring
    have : 0 < 1 / δ := by positivity
    linarith
  have : √x * (1 / δ) ≤ √x * √x := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  rw [h1] at this
  have h3 : √x * (1 / δ) = √x / δ := by ring
  rw [h3, div_le_iff₀ hδ] at this
  linarith

theorem Li_ge_aux {x δ : ℝ} (_hδ : 0 < δ) (hx : 16 ≤ x) (hs : √x ≤ δ * x) :
    (1 - δ) * (x / log x) ≤ Li x := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < log x := log_pos (by linarith)
  have hsq : 2 ≤ √x := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqx : √x ≤ x := by
    calc √x ≤ √x * √x := by nlinarith
      _ = x := Real.mul_self_sqrt hx0.le
  have h1 := Li_seg_ge hsq hsqx
  have h0 := Li_nonneg hsq
  have h2 : (1 - δ) * x ≤ x - √x := by linarith
  have h3 : (1 - δ) * x / log x ≤ (x - √x) / log x := div_le_div_of_nonneg_right h2 hL.le
  rw [mul_div_assoc] at h3
  linarith

theorem Li_le_aux {x δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hx : 1024 ≤ x)
    (h2 : 2 / (δ * log 2) ≤ log x) (h1 : log (log x) ≤ δ / 4 * log x) :
    Li x ≤ (1 + 3 * δ) * (x / log x) := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < log x := log_pos (by linarith)
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hLL : 1 ≤ log x := by
    have := Real.log_two_lt_d9
    by_contra hc
    push Not at hc
    have : log x < 1 := hc
    have h3 := Real.exp_one_lt_d9
    have : x < exp 1 := by rwa [← Real.log_lt_log_iff hx0 (exp_pos 1), Real.log_exp]
    linarith
  set L := log x with hLdef
  set y := x / L ^ 2 with hy
  have hsq := log_sq_le hx
  have hy0 : 0 < y := by positivity
  have hyx : y ≤ x := by
    rw [hy, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ L ^ 2 by nlinarith) hx0.le]
  have hy2 : 2 ≤ y := by
    rw [hy, le_div_iff₀ (by positivity)]
    linarith
  have hup := Li_seg_le hy2 hyx
  have hLy : Li y ≤ y / log 2 := by
    have := Li_seg_le (a := 2) (b := y) le_rfl hy2
    rw [Li_two] at this
    have h2 : (y - 2) / log 2 ≤ y / log 2 := div_le_div_of_nonneg_right (by linarith) hlog2.le
    linarith
  have hlogy : log y = L - 2 * log L := by
    rw [hy, log_div hx0.ne' (by positivity), log_pow]; push_cast; ring
  have hlogy_pos : (1 - δ) * L ≤ log y := by
    rw [hlogy]; nlinarith
  have hB1 : y / log 2 ≤ δ * (x / L) := by
    rw [hy, div_div, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h2
    have e : δ * (x / L) * (L ^ 2 * log 2) = x * (δ * log 2 * L) := by field_simp
    rw [e]
    have hk : 1 ≤ δ * log 2 * L := by nlinarith
    nlinarith
  have hB2 : (x - y) / log y ≤ (1 + 2 * δ) * (x / L) := by
    have h1 : (x - y) / log y ≤ x / ((1 - δ) * L) :=
      div_le_div₀ hx0.le (by linarith) (mul_pos (by linarith) hL) hlogy_pos
    have h2 : x / ((1 - δ) * L) ≤ (1 + 2 * δ) * (x / L) := by
      have e : x / ((1 - δ) * L) = (x / L) / (1 - δ) := by field_simp
      rw [e, div_le_iff₀ (by linarith : (0 : ℝ) < 1 - δ)]
      have : 0 ≤ x / L := by positivity
      nlinarith [mul_nonneg this (mul_nonneg hδ.le (by linarith : 0 ≤ 1 - 2 * δ))]
    linarith
  have h1' : Li x ≤ Li y + (x - y) / log y := by linarith [hup]
  nlinarith

/-- `Li x ∼ x / ln x`. -/
theorem Li_asymp {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x : ℝ in atTop,
    (1 - ε) * (x / log x) ≤ Li x ∧ Li x ≤ (1 + ε) * (x / log x) := by
  have hll : ∀ c : ℝ, 0 < c → ∀ᶠ x : ℝ in atTop, log (log x) ≤ c * log x := by
    intro c hc
    have h := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_log_atTop).bound hc
    filter_upwards [h, tendsto_log_atTop.eventually_ge_atTop 1] with x hx h1
    simp only [Function.comp, id, Real.norm_eq_abs] at hx
    have : 0 ≤ log (log x) := log_nonneg h1
    rw [abs_of_nonneg this, abs_of_nonneg (by linarith)] at hx
    exact hx
  set δ : ℝ := min (ε / 4) (1 / 4) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  filter_upwards [hll (δ / 4) (by positivity), tendsto_log_atTop.eventually_ge_atTop
      (2 / (δ * log 2)), eventually_ge_atTop (1024 : ℝ),
      tendsto_log_atTop.eventually_ge_atTop (4 / δ)]
    with x hx1 hx2 hx16 hx3
  have hlow : (1 - δ) * (x / log x) ≤ Li x :=
    Li_ge_aux hδ0 (by linarith) (sqrt_le_mul hδ0 (by linarith) hx3)
  have hup := Li_le_aux hδ0 hδ4 hx16 hx2 hx1
  have hpos : 0 ≤ x / log x := div_nonneg (by linarith) (log_pos (by linarith)).le
  constructor
  · nlinarith
  · nlinarith

/-- `Li x − Li (x/2) = (½ + o(1)) Li x`. -/
theorem Li_diff_half {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x : ℝ in atTop,
    |(Li x - Li (x / 2)) - Li x / 2| ≤ ε * Li x := by
  set δ : ℝ := min (ε / 2) (1 / 4) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  filter_upwards [Li_asymp hδ0, tendsto_log_atTop.eventually_ge_atTop ((1 + δ) * log 2 / δ),
    eventually_ge_atTop (16 : ℝ)] with x ⟨hA, hB⟩ hx2 hx16
  have hx0 : 0 < x := by linarith
  have hL : 0 < log x := log_pos (by linarith)
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  set L := log x with hLdef
  have hlo : (x - x / 2) / L ≤ Li x - Li (x / 2) := Li_seg_ge (by linarith) (by linarith)
  have hhi : Li x - Li (x / 2) ≤ (x - x / 2) / log (x / 2) :=
    Li_seg_le (by linarith) (by linarith)
  have hlx2 : log (x / 2) = L - log 2 := by rw [log_div hx0.ne' (by norm_num)]
  have hD : (x - x / 2) / log (x / 2) ≤ (1 + δ) * (x / L / 2) := by
    rw [hlx2]
    have hpos : 0 < L - log 2 := by
      have : (1 + δ) * log 2 / δ ≥ log 2 := by
        rw [ge_iff_le, le_div_iff₀ hδ0]; nlinarith
      have : log 2 < L := by
        have : L ≥ (1 + δ) * log 2 / δ := hx2
        have h4 : (1 + δ) * log 2 / δ ≥ 5 * log 2 := by
          rw [ge_iff_le, le_div_iff₀ hδ0]; nlinarith
        linarith
      linarith
    rw [div_le_iff₀ hpos]
    have h5 : (1 + δ) * log 2 ≤ δ * L := by
      have := hx2; rw [div_le_iff₀ hδ0] at this; linarith
    have e : (1 + δ) * (x / L / 2) * (L - log 2) = (1 + δ) * (x / 2) * (1 - log 2 / L) := by
      field_simp
    rw [e]
    have h6 : (1 - log 2 / L) * (1 + δ) ≥ 1 := by
      have : log 2 / L ≤ δ / (1 + δ) := by
        rw [div_le_div_iff₀ hL (by linarith)]; nlinarith
      have h7 : 1 - δ / (1 + δ) = 1 / (1 + δ) := by field_simp; ring
      have h8 : (1 - log 2 / L) ≥ 1 / (1 + δ) := by linarith
      calc (1 - log 2 / L) * (1 + δ) ≥ 1 / (1 + δ) * (1 + δ) :=
            mul_le_mul_of_nonneg_right h8 (by linarith)
        _ = 1 := by field_simp
    have : x - x / 2 = x / 2 := by ring
    rw [this]
    nlinarith
  have hu : 0 < x / L := by positivity
  have hu2 : x / L / 2 ≤ Li x - Li (x / 2) := by
    have : (x - x / 2) / L = x / L / 2 := by ring
    linarith
  rw [abs_le]
  constructor
  · -- a - Li/2 ≥ -ε Li
    have : Li x ≤ (1 + δ) * (x / L) := hB
    have hLi : (1 - δ) * (x / L) ≤ Li x := hA
    have h1 : Li x - Li (x / 2) - Li x / 2 ≥ x / L / 2 - (1 + δ) * (x / L) / 2 := by linarith
    have h2 : x / L / 2 - (1 + δ) * (x / L) / 2 = -(δ / 2) * (x / L) := by ring
    have h3 : -(ε) * Li x ≤ -(δ / 2) * (x / L) := by
      have : (δ / 2) * (x / L) ≤ ε * Li x := by
        have : (δ / 2) * (x / L) ≤ ε * ((1 - δ) * (x / L)) := by
          have : δ / 2 ≤ ε * (1 - δ) := by nlinarith
          nlinarith
        nlinarith
      linarith
    linarith
  · have hLi : (1 - δ) * (x / L) ≤ Li x := hA
    have : Li x - Li (x / 2) - Li x / 2 ≤ (1 + δ) * (x / L / 2) - (1 - δ) * (x / L) / 2 := by
      linarith
    have h2 : (1 + δ) * (x / L / 2) - (1 - δ) * (x / L) / 2 = δ * (x / L) := by ring
    have : δ * (x / L) ≤ ε * Li x := by
      have : δ * (x / L) ≤ ε * ((1 - δ) * (x / L)) := by
        have : δ ≤ ε * (1 - δ) := by nlinarith
        nlinarith
      nlinarith
    linarith

end IntegerFactorization
