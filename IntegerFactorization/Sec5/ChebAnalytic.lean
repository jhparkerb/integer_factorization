module

public import IntegerFactorization.Sec5.LiFacts
public import IntegerFactorization.ClassicalInputs

@[expose] public section

/-!
# Analytic lemmas for the two Chebotarev applications of L5.1(3) (PDF pp. 42–43)

Pure real-variable statements about `Li`: monotonicity, the size of `Li (x e^{-20})` and
`Li (x^β)` relative to `Li x`, the smallness of the Lagarias–Odlyzko error term
`C x exp(-c m^{-1/2} √ln x)` when `m ≤ (ln x)^{1/8}`, and a bound on `exceptionalTerm`.
-/

namespace IntegerFactorization

open Real Filter

theorem Li_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : Li a ≤ Li b := by
  have h := Li_seg_ge ha hab
  have : 0 ≤ (b - a) / log b := div_nonneg (by linarith) (log_pos (by linarith)).le
  linarith

/-- `Li z ≤ 4 (z/y) Li y` for `√y ≤ z ≤ y`, `y` large. -/
theorem Li_le_four : ∃ Y₀ : ℝ, ∀ y z : ℝ, Y₀ ≤ y → √y ≤ z → z ≤ y →
    Li z ≤ 4 * (z / y) * Li y := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (Li_asymp (ε := 1 / 4) (by norm_num))
  set M : ℝ := max X₀ 4 with hM
  have hM4 : 4 ≤ M := le_max_right _ _
  have hMX : X₀ ≤ M := le_max_left _ _
  refine ⟨M ^ 2, fun y z hy hz hzy => ?_⟩
  have hy4 : 4 ≤ y := by nlinarith
  have hX0y : X₀ ≤ √y := hMX.trans (Real.le_sqrt_of_sq_le hy)
  have hs0 : 0 < √y := Real.sqrt_pos.2 (by linarith)
  have hzX : X₀ ≤ z := hX0y.trans hz
  have hX0y' : X₀ ≤ y := by nlinarith
  have hz0 : 0 < z := lt_of_lt_of_le hs0 hz
  have hly : 0 < log y := log_pos (by linarith)
  obtain ⟨-, hzu⟩ := hX₀ z hzX
  obtain ⟨hyl, -⟩ := hX₀ y hX0y'
  have hlz : log y / 2 ≤ log z := by
    have := Real.log_le_log hs0 hz
    rw [Real.log_sqrt (by linarith)] at this
    linarith
  have hlzpos : 0 < log z := by linarith
  have h1 : z / log z ≤ 2 * z / log y := by
    rw [div_le_div_iff₀ hlzpos hly]
    nlinarith
  have h2 : Li y ≥ 3 / 4 * (y / log y) := by linarith
  have hLiy : 0 ≤ Li y := by
    have : 0 ≤ y / log y := div_nonneg (by linarith) hly.le
    linarith
  have hy0 : 0 < y := by linarith
  have h3 : 1 / log y ≤ 4 / 3 * Li y / y := by
    rw [div_le_div_iff₀ hly hy0]
    have : 0 ≤ y := hy0.le
    have e : 3 / 4 * (y / log y) * log y = 3 / 4 * y := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h2 hly.le]
  calc Li z ≤ 5 / 4 * (z / log z) := by linarith
    _ ≤ 5 / 4 * (2 * z / log y) := by linarith
    _ = 5 / 2 * z * (1 / log y) := by ring
    _ ≤ 5 / 2 * z * (4 / 3 * Li y / y) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 10 / 3 * (z / y) * Li y := by ring
    _ ≤ 4 * (z / y) * Li y := by
        have : 0 ≤ (z / y) * Li y := mul_nonneg (div_nonneg hz0.le hy0.le) hLiy
        nlinarith

/-- `Li (y e^{-20}) ≤ (e^{-20} + δ) Li y` for large `y`. -/
theorem Li_exp20 {δ : ℝ} (hδ : 0 < δ) : ∃ Y₀ : ℝ, ∀ y : ℝ, Y₀ ≤ y →
    Li (y * exp (-20)) ≤ (exp (-20) + δ) * Li y := by
  set e20 : ℝ := exp (-20) with he20
  have he0 : 0 < e20 := exp_pos _
  set ε : ℝ := min (1 / 4) (δ / (8 * e20)) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  have hεδ : ε ≤ δ / (8 * e20) := min_le_right _ _
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (Li_asymp hε0)
  refine ⟨max (max (|X₀| * exp 20) 4) (exp (20 / ε + 20)), fun y hy => ?_⟩
  have hyX : |X₀| * exp 20 ≤ y := (le_max_left _ _).trans ((le_max_left _ _).trans hy)
  have hy4 : 4 ≤ y := (le_max_right _ _).trans ((le_max_left _ _).trans hy)
  have hye : exp (20 / ε + 20) ≤ y := (le_max_right _ _).trans hy
  have hy0 : 0 < y := by linarith
  have hly : 20 / ε + 20 ≤ log y := by
    rw [Real.le_log_iff_exp_le hy0]; exact hye
  have hlypos : 0 < log y := by
    have : 0 < 20 / ε := by positivity
    linarith
  have hz : y * e20 = exp (log y - 20) := by
    rw [he20, Real.exp_sub, Real.exp_log hy0, div_eq_mul_inv, Real.exp_neg]
  have hlz : log (y * e20) = log y - 20 := by
    rw [hz, Real.log_exp]
  have hz0 : 0 < y * e20 := by positivity
  have h20ε : 20 ≤ ε * log y := by
    have : 20 / ε ≤ log y := by linarith
    rw [div_le_iff₀ hε0] at this; linarith
  have hlzpos : (1 - ε) * log y ≤ log (y * e20) := by rw [hlz]; linarith
  have hzX : X₀ ≤ y * e20 := by
    have h1 : |X₀| * exp 20 * e20 ≤ y * e20 := mul_le_mul_of_nonneg_right hyX he0.le
    have h2 : exp 20 * e20 = 1 := by rw [he20, ← exp_add]; simp
    calc X₀ ≤ |X₀| := le_abs_self _
      _ = |X₀| * (exp 20 * e20) := by rw [h2, mul_one]
      _ = |X₀| * exp 20 * e20 := by ring
      _ ≤ _ := h1
  obtain ⟨-, hzu⟩ := hX₀ _ hzX
  have hyX' : X₀ ≤ y := by
    have : 1 ≤ exp 20 := one_le_exp (by norm_num)
    calc X₀ ≤ |X₀| := le_abs_self _
      _ = |X₀| * 1 := (mul_one _).symm
      _ ≤ |X₀| * exp 20 := mul_le_mul_of_nonneg_left this (abs_nonneg X₀)
      _ ≤ y := hyX
  obtain ⟨hyl, -⟩ := hX₀ y hyX'
  have hlzp : 0 < log (y * e20) := lt_of_lt_of_le (by nlinarith) hlzpos
  have hu : 0 < y / log y := div_pos hy0 hlypos
  have h1 : (y * e20) / log (y * e20) ≤ (y * e20) / ((1 - ε) * log y) :=
    div_le_div_of_nonneg_left hz0.le (by nlinarith) hlzpos
  have h2 : (y * e20) / ((1 - ε) * log y) = e20 / (1 - ε) * (y / log y) := by
    field_simp
  have h3 : (1 - ε) * (y / log y) ≤ Li y := by linarith
  have h4 : (1 + ε) / (1 - ε) ^ 2 ≤ 1 + 8 * ε := by
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith [sq_nonneg ε, mul_pos hε0 hε0]
  have h5 : y / log y ≤ Li y / (1 - ε) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have h6 : Li (y * e20) ≤ (1 + ε) * (e20 / (1 - ε) * (y / log y)) := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 + ε)
    rw [h2] at this; linarith
  have hLiy : 0 ≤ Li y := by linarith [mul_pos (by linarith : (0:ℝ) < 1 - ε) hu]
  have h7 : (1 + ε) * (e20 / (1 - ε) * (y / log y)) ≤ (1 + ε) / (1 - ε) ^ 2 * e20 * Li y := by
    have : e20 / (1 - ε) * (y / log y) ≤ e20 / (1 - ε) * (Li y / (1 - ε)) :=
      mul_le_mul_of_nonneg_left h5 (div_nonneg he0.le (by linarith))
    calc _ ≤ (1 + ε) * (e20 / (1 - ε) * (Li y / (1 - ε))) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = _ := by field_simp
  have h8 : (1 + ε) / (1 - ε) ^ 2 * e20 * Li y ≤ (1 + 8 * ε) * e20 * Li y := by
    have : 0 ≤ e20 * Li y := mul_nonneg he0.le hLiy
    nlinarith
  have h9 : 8 * ε * e20 ≤ δ := by
    have := mul_le_mul_of_nonneg_right hεδ (by positivity : (0 : ℝ) ≤ 8 * e20)
    have e : δ / (8 * e20) * (8 * e20) = δ := by field_simp
    nlinarith
  have h10 : (1 + 8 * ε) * e20 * Li y ≤ (e20 + δ) * Li y := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1 + 8 * ε) * e20 ≤ e20 + δ) hLiy
    exact this
  linarith

/-- `T exp(-c T^{7/16}) → 0`. -/
theorem tendsto_T_exp (c : ℝ) (hc : 0 < c) :
    Tendsto (fun T : ℝ => T * exp (-c * T ^ ((7 : ℝ) / 16))) atTop (nhds 0) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((16 : ℝ) / 7) c hc).comp
    (tendsto_rpow_atTop (show (0 : ℝ) < 7 / 16 by norm_num))
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  simp only [Function.comp]
  rw [← Real.rpow_mul hT]; norm_num

/-- The Lagarias–Odlyzko error term is small when the degree `m ≤ (ln y)^{1/8}`. -/
theorem err_small (C c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) : ∃ T₀ : ℝ, ∀ y m : ℝ, 0 < y → 1 ≤ m →
    T₀ ≤ log y → m ≤ (log y) ^ ((1 : ℝ) / 8) →
    C * y * exp (-c * m ^ (-(1 : ℝ) / 2) * √(log y)) ≤ ε * Li y := by
  have h0 := (tendsto_T_exp c hc).eventually (gt_mem_nhds (show (0 : ℝ) < ε / (2 * |C| + 1) by
    positivity))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 h0
  refine ⟨max T₁ 2, fun y m hy0 hm hT hmT => ?_⟩
  set T := log y with hTdef
  have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hy4 : 4 ≤ y := by
    have : exp 2 ≤ exp T := exp_le_exp.2 hT2
    rw [hTdef, exp_log hy0] at this
    have e2 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    nlinarith [Real.exp_one_gt_d9]
  have hLi : y / (2 * T) ≤ Li y := by
    have h1 := Li_seg_ge (le_refl (2 : ℝ)) (show (2 : ℝ) ≤ y by linarith)
    rw [Li_two] at h1
    have : y / (2 * T) ≤ (y - 2) / T := by
      rw [div_le_div_iff₀ (by positivity) hT0]; nlinarith
    linarith
  -- `m^{-1/2} √T ≥ T^{7/16}`
  have hm0 : 0 < m := by linarith
  have hexp : T ^ ((7 : ℝ) / 16) ≤ m ^ (-(1 : ℝ) / 2) * √T := by
    have h1 : m ^ ((1 : ℝ) / 2) ≤ T ^ ((1 : ℝ) / 16) := by
      calc m ^ ((1 : ℝ) / 2) ≤ ((T ^ ((1 : ℝ) / 8))) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow hm0.le hmT (by norm_num)
        _ = T ^ ((1 : ℝ) / 16) := by rw [← Real.rpow_mul hT0.le]; norm_num
    have h2 : m ^ (-(1 : ℝ) / 2) = (m ^ ((1 : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_neg hm0.le]; norm_num
    have h3 : √T = T ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow T
    have h4 : T ^ ((7 : ℝ) / 16) = T ^ ((1 : ℝ) / 2) / T ^ ((1 : ℝ) / 16) := by
      rw [← Real.rpow_sub hT0]; norm_num
    rw [h2, h3, h4, inv_mul_eq_div]
    have hp : 0 < m ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hm0 _
    exact div_le_div_of_nonneg_left (by positivity) hp h1
  have hg := hT₁ T hT1
  have hexp2 : exp (-c * m ^ (-(1 : ℝ) / 2) * √T) ≤ exp (-c * T ^ ((7 : ℝ) / 16)) := by
    apply exp_le_exp.2
    nlinarith
  have hC : C ≤ |C| := le_abs_self C
  have hy' : 0 ≤ y := hy0.le
  calc C * y * exp (-c * m ^ (-(1 : ℝ) / 2) * √T)
      ≤ |C| * y * exp (-c * T ^ ((7 : ℝ) / 16)) := by
        have h5 : C * y ≤ |C| * y := mul_le_mul_of_nonneg_right hC hy'
        calc C * y * exp (-c * m ^ (-(1 : ℝ) / 2) * √T)
            ≤ |C| * y * exp (-c * m ^ (-(1 : ℝ) / 2) * √T) :=
              mul_le_mul_of_nonneg_right h5 (exp_pos _).le
          _ ≤ _ := mul_le_mul_of_nonneg_left hexp2 (by positivity)
    _ = (|C| * y / T) * (T * exp (-c * T ^ ((7 : ℝ) / 16))) := by field_simp
    _ ≤ (|C| * y / T) * (ε / (2 * |C| + 1)) :=
        mul_le_mul_of_nonneg_left hg.le (by positivity)
    _ ≤ ε * (y / (2 * T)) := by
        have : |C| / (2 * |C| + 1) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [abs_nonneg C]
        have e : (|C| * y / T) * (ε / (2 * |C| + 1)) = ε * y / T * (|C| / (2 * |C| + 1)) := by
          field_simp
        rw [e]
        calc ε * y / T * (|C| / (2 * |C| + 1)) ≤ ε * y / T * (1 / 2) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = ε * (y / (2 * T)) := by field_simp
    _ ≤ ε * Li y := mul_le_mul_of_nonneg_left hLi hε.le

/-- `exceptionalTerm E y ≤ B` if every real zero `β < 1` in Stark's box has `Li (y^β) ≤ B`. -/
theorem exceptionalTerm_le (E : Type) [Field E] [NumberField E] {y B : ℝ} (hB : 0 ≤ B)
    (h : ∀ β : ℝ, (β : ℂ) ∈ starkBox E → β < 1 → dzeta E β = 0 → Li (y ^ β) ≤ B) :
    exceptionalTerm E y ≤ B := by
  unfold exceptionalTerm
  apply csSup_le ⟨0, Or.inl rfl⟩
  rintro z (hz | ⟨β, h1, h2, h3, rfl⟩)
  · rw [Set.mem_singleton_iff.1 hz]; exact hB
  · exact h β h1 h2 h3

/-- `Li (y^β) ≤ ε Li y` for `β ≥ 1/2` with `(1 − β) ln y ≥ ln (4/ε)`, `y` large. -/
theorem Li_rpow_small {ε : ℝ} (hε : 0 < ε) : ∃ Y₀ : ℝ, ∀ y β : ℝ, Y₀ ≤ y → 1 / 2 ≤ β → β ≤ 1 →
    log (4 / ε) ≤ (1 - β) * log y → Li (y ^ β) ≤ ε * Li y := by
  obtain ⟨Y₁, hY₁⟩ := Li_le_four
  refine ⟨max Y₁ 4, fun y β hy hβ hβ1 hl => ?_⟩
  have hy4 : 4 ≤ y := (le_max_right _ _).trans hy
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < y ^ β := Real.rpow_pos_of_pos hy0 _
  have h1 : √y ≤ y ^ β := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hβ
  have h2 : y ^ β ≤ y := by
    calc y ^ β ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hβ1
      _ = y := Real.rpow_one y
  have h3 := hY₁ y (y ^ β) ((le_max_left _ _).trans hy) h1 h2
  have hLi : 0 ≤ Li y := Li_nonneg (by linarith)
  have h4 : y ^ β / y ≤ ε / 4 := by
    have e : y ^ β / y = exp (-((1 - β) * log y)) := by
      rw [Real.rpow_def_of_pos hy0, ← Real.exp_log hy0, ← Real.exp_sub]
      rw [Real.log_exp]
      congr 1; ring
    rw [e]
    calc exp (-((1 - β) * log y)) ≤ exp (-log (4 / ε)) := exp_le_exp.2 (by linarith)
      _ = ε / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  calc Li (y ^ β) ≤ 4 * (y ^ β / y) * Li y := h3
    _ ≤ 4 * (ε / 4) * Li y := by gcongr
    _ = ε * Li y := by ring

end IntegerFactorization
