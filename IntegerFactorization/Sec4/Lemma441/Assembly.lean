module

public import IntegerFactorization.Sec4.Lemma441.Esk

@[expose] public section

/-!
# Lemma 4.4(1), part 8: numerics of the depth-2 assemblies and final assembly.
-/

namespace IntegerFactorization

open Real

/-! #### Numerics of the depth-2 assemblies -/

theorem exp_neg27_llN_sq_le_inv72 : EvParams fun P => exp (-27 * P.llN ^ 2) ≤ 1 / 72 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_exp_loglog_le (a := 27) (η := 1 / 72) (by norm_num) (by norm_num)]
    with N h P hPN _
  subst hPN; unfold Params.llN; exact h

theorem fu_alg {x E ε L3 nn : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hε0 : 0 ≤ ε) (hεL : ε ≤ L3)
    (hεn : ε ≤ L3 * nn) (hnn : 0 ≤ nn) (hE : 24 * x + 165 * L3 ≤ E) :
    (1 + 6 * ε) * (1 + 4 * x) ^ 2 * nn + 15 * ε ≤ (1 + E) * nn := by
  have hxx : x * x ≤ x := mul_le_of_le_one_left hx0 hx1
  have hεx : ε * x ≤ ε := mul_le_of_le_one_right hε0 hx1
  have hεxx : ε * (x * x) ≤ ε := (mul_le_mul_of_nonneg_left hxx hε0).trans hεx
  have h1 : (1 + 6 * ε) * (1 + 4 * x) ^ 2 ≤ 1 + 24 * x + 150 * ε := by
    have : (1 + 6 * ε) * (1 + 4 * x) ^ 2 =
        1 + 8 * x + 16 * (x * x) + 6 * ε + 48 * (ε * x) + 96 * (ε * (x * x)) := by ring
    rw [this]; linarith
  have h2 := mul_le_mul_of_nonneg_right h1 hnn
  have s1 : ε * nn ≤ L3 * nn := mul_le_mul_of_nonneg_right hεL hnn
  have s2 := mul_le_mul_of_nonneg_right hE hnn
  nlinarith [h2, s1, s2, hεn]

/-- First moment, upper: the constants of `(1 + 6ε)(1 + 4x)²νν + 15ε ≤ (1 + e^{−26(ln ln N)²})νν`
for `νν ≥ L_N(1/3,−1.94)`. -/
theorem E2_Xa_le_numeric : EvParams fun P => ∀ nn : ℝ, L13 P.N (-1.94) ≤ nn →
    (1 + 6 * L13 P.N (-5)) * (1 + 4 * exp (-27 * P.llN ^ 2)) ^ 2 * nn + 15 * L13 P.N (-5) ≤
      (1 + exp (-26 * P.llN ^ 2)) * nn := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_const_mul_exp_loglog_le 48 (a := 27) (b := 26) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 330 0 26 (ε := 3.06) (by norm_num),
    eventually_L13_mono (a := -5) (b := -3.06) (by norm_num),
    eventually_exp_loglog_le (a := 27) (η := 1) (by norm_num) (by norm_num)]
    with N h1 h2 h3 h4 P hPN _
  subst hPN; unfold Params.llN
  intro nn hnn
  simp only [pow_zero, mul_one] at h2
  have hL3 : 0 < L13 (P.N : ℝ) (-3.06) := exp_pos _
  have hn0 : 0 < L13 (P.N : ℝ) (-1.94) := exp_pos _
  have hε : L13 (P.N : ℝ) (-5) = L13 (P.N : ℝ) (-3.06) * L13 (P.N : ℝ) (-1.94) := by
    rw [L13_mul]; norm_num
  refine fu_alg (exp_pos _).le h4 (exp_pos _).le h3 ?_ (hn0.le.trans hnn) ?_
  · rw [hε]; exact mul_le_mul_of_nonneg_left hnn hL3.le
  · linarith

theorem polylog10_mul_exp_le : ∀ᶠ N : ℕ in Filter.atTop,
    12 * ((log (N : ℝ)) ^ 10 * exp (-34 * log (log (N : ℝ)) ^ 2)) ≤
      exp (-27 * log (log (N : ℝ)) ^ 2) := by
  filter_upwards [eventually_loglog_ge 3, eventually_log_ge 1] with N h3 h1
  have hpos : 0 < log (N : ℝ) := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = log (log (N : ℝ)) := ⟨_, rfl⟩
  rw [← ht] at h3 ⊢
  have hexp : log (N : ℝ) = exp t := by rw [ht, exp_log hpos]
  have h10 : (log (N : ℝ)) ^ 10 = exp (10 * t) := by
    rw [hexp, ← exp_nat_mul]; norm_num
  have hk : 12 ≤ exp (7 * t ^ 2 - 10 * t) := by
    have := add_one_le_exp (7 * t ^ 2 - 10 * t)
    nlinarith [sq_nonneg (t - 3)]
  rw [h10]
  calc 12 * (exp (10 * t) * exp (-34 * t ^ 2))
      ≤ exp (7 * t ^ 2 - 10 * t) * (exp (10 * t) * exp (-34 * t ^ 2)) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
    _ = exp (-27 * t ^ 2) := by
        rw [← exp_add, ← exp_add]; congr 1; ring

/-- First moment, lower: `6ε + δ + 15L_N(1/3,−3.06) ≤ 6e^{−27(ln ln N)²}` with
`δ = (ln N)^{10}(e^{−34(ln ln N)²} + L_N(1/3,−3.99))`. -/
theorem E2_Zclean_ge_numeric : EvParams fun P =>
    6 * L13 P.N (-5) + ((log (P.N : ℝ)) ^ 10 * exp (-34 * P.llN ^ 2) +
      (log (P.N : ℝ)) ^ 10 * L13 P.N (-3.99)) + 15 * L13 P.N (-3.06) ≤
        6 * exp (-27 * P.llN ^ 2) := by
  refine EvParams.of_eventually ?_
  filter_upwards [polylog10_mul_exp_le,
    eventually_polylog_L13_le_exp_loglog 24 10 27 (ε := 3.99) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 90 0 27 (ε := 3.06) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 24 0 27 (ε := 5) (by norm_num),
    eventually_log_ge 0] with N h1 h2 h3 h4 h5 P hPN _
  subst hPN; unfold Params.llN
  simp only [pow_zero, mul_one] at h3 h4
  have hp : log (P.N : ℝ) ^ 10 ≤ (log (P.N : ℝ) + 1) ^ 10 := pow_le_pow_left₀ h5 (by linarith) 10
  have hL : 0 ≤ L13 (P.N : ℝ) (-3.99) := (exp_pos _).le
  have hK := mul_le_mul_of_nonneg_right hp hL
  have hx : 0 ≤ exp (-27 * log (log (P.N : ℝ)) ^ 2) := (exp_pos _).le
  linarith

theorem fl_alg {ε x δ L μ Sν cE E : ℝ} (hε0 : 0 ≤ ε) (hx0 : 0 ≤ x) (hxs : x ≤ 1 / 72)
    (hδ0 : 0 ≤ δ) (hL0 : 0 ≤ L) (hsm : 6 * ε + δ + 15 * L ≤ 6 * x) (hμ : 0 ≤ μ)
    (hSν : μ * (1 - δ) ≤ Sν) (hC : cE ≤ 15 * L * μ)
    (hE : (1 - 6 * ε) * (1 - 6 * x) * Sν - cE ≤ E) : (1 - 12 * x) * μ ≤ E := by
  have hεx : ε ≤ x := by linarith
  have ha0 : 0 ≤ 1 - 6 * ε := by linarith
  have hb0 : 0 ≤ 1 - 6 * x := by linarith
  have hab0 : 0 ≤ (1 - 6 * ε) * (1 - 6 * x) := mul_nonneg ha0 hb0
  have hab1 : (1 - 6 * ε) * (1 - 6 * x) ≤ 1 := by
    nlinarith [mul_nonneg hε0 (sub_nonneg.2 hxs), mul_nonneg hε0 hx0]
  have h_ab : 1 - 6 * ε - 6 * x ≤ (1 - 6 * ε) * (1 - 6 * x) := by
    nlinarith [mul_nonneg hε0 hx0]
  have P_a := mul_le_mul_of_nonneg_left hSν hab0
  have P_b : 0 ≤ μ * δ * (1 - (1 - 6 * ε) * (1 - 6 * x)) :=
    mul_nonneg (mul_nonneg hμ hδ0) (by linarith)
  have P_c := mul_le_mul_of_nonneg_left h_ab hμ
  have P_d := mul_le_mul_of_nonneg_left hsm hμ
  nlinarith [P_a, P_b, P_c, P_d, hC, hE]

theorem adm_alg {x ε lam s₁ s₂ o₁ o₂ s₁₂ o₁₂ n₁₁ n₂₁ n₁₂ n₂₂ l₁ l₂ l₁₂ : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 72) (hε0 : 0 ≤ ε) (hεq : ε ≤ x / 1000)
    (hε2 : ε ≤ x / 1000 * lam ^ 2) (hε4 : ε ≤ x / 1000 * lam ^ 4) (hlam : 0 < lam)
    (hs1 : 0 ≤ s₁) (hs2 : 0 ≤ s₂) (ho1 : 0 ≤ o₁) (ho2 : 0 ≤ o₂) (hs12 : 0 ≤ s₁₂)
    (ho12 : 0 ≤ o₁₂)
    (m11 : lam ≤ n₁₁) (m21 : lam ≤ n₂₁) (m12 : lam ≤ n₁₂) (m22 : lam ≤ n₂₂)
    (l11 : (1 - 3 * x) * n₁₁ ≤ s₁) (l21 : (1 - 3 * x) * n₂₁ ≤ o₁)
    (l12 : (1 - 3 * x) * n₁₂ ≤ s₂) (l22 : (1 - 3 * x) * n₂₂ ≤ o₂)
    (hS : s₁₂ ≤ (1 + 4 * x) * n₁₁ * s₂ + 2 * ε) (hO : o₁₂ ≤ (1 + 4 * x) * n₂₁ * o₂ + 2 * ε)
    (h12 : l₁₂ ≤ (1 + 6 * ε) * (s₁₂ * o₁₂) + 15 * ε)
    (h1 : (1 - 6 * ε) * (s₁ * o₁) - 15 * ε ≤ l₁)
    (h2 : (1 - 6 * ε) * (s₂ * o₂) - 15 * ε ≤ l₂) :
    l₁₂ ≤ (1 + 25 * x) * l₁ * l₂ := by
  have hq0 : 0 ≤ x / 1000 := by linarith
  have hb0 : 0 ≤ 1 - 3 * x := by linarith
  have hb95 : (19 : ℝ) / 20 ≤ 1 - 3 * x := by linarith
  have lowb : ∀ n s : ℝ, lam ≤ n → (1 - 3 * x) * n ≤ s → 19 / 20 * lam ≤ s := by
    intro n s hn hs
    nlinarith only [hs, mul_le_mul_of_nonneg_left hn hb0, mul_nonneg (sub_nonneg.2 hb95) hlam.le]
  have hs1' := lowb _ _ m11 l11
  have ho1' := lowb _ _ m21 l21
  have hs2' := lowb _ _ m12 l12
  have ho2' := lowb _ _ m22 l22
  have prod : ∀ s t : ℝ, 19 / 20 * lam ≤ s → 19 / 20 * lam ≤ t → lam ^ 2 ≤ 2 * (s * t) := by
    intro s t hs ht
    nlinarith only [mul_le_mul hs ht (by linarith only [hlam]) (by linarith only [hs, hlam]),
        sq_nonneg lam]
  have hSS := prod _ _ hs1' hs2'
  have hOO := prod _ _ ho1' ho2'
  have hP1 := prod _ _ hs1' ho1'
  have hP2 := prod _ _ hs2' ho2'
  have side : ∀ a1 a2 n s : ℝ, 0 ≤ a2 → lam ^ 2 ≤ 2 * (a1 * a2) → (1 - 3 * x) * n ≤ a1 →
      s ≤ (1 + 4 * x) * n * a2 + 2 * ε → (1 - 3 * x) * s ≤ (1 + 4 * x + x / 250) * (a1 * a2) := by
    intro a1 a2 n s ha2 hl hn hs
    have e1 := mul_le_mul_of_nonneg_left hs hb0
    have e2 := mul_le_mul_of_nonneg_left hn (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 4 * x) ha2)
    have e3 := mul_le_mul_of_nonneg_left hl hq0
    have e4 := mul_nonneg hε0 hx0
    nlinarith only [e1, e2, e3, e4, hl, hn, hs, hε2, hx0, hq0, mul_le_mul_of_nonneg_left hε2 hb0,
        mul_nonneg hq0 hb0]
  have bS := side _ _ _ _ hs2 hSS l11 hS
  have bO := side _ _ _ _ ho2 hOO l21 hO
  have hAn : 0 ≤ 1 + 4 * x + x / 250 := by linarith
  have b2 : (1 - 3 * x) ^ 2 * (s₁₂ * o₁₂) ≤
      (1 + 4 * x + x / 250) ^ 2 * ((s₁ * o₁) * (s₂ * o₂)) := by
    have := mul_le_mul bS bO (mul_nonneg hb0 ho12) (mul_nonneg hAn (mul_nonneg hs1 hs2))
    nlinarith only [this]
  have lowl : ∀ s o l : ℝ, 0 ≤ s → 0 ≤ o → lam ^ 2 ≤ 2 * (s * o) →
      (1 - 6 * ε) * (s * o) - 15 * ε ≤ l → (1 - 36 * (x / 1000)) * (s * o) ≤ l := by
    intro s o l hs ho hso h
    have t1 : ε * (s * o) ≤ (x / 1000) * (s * o) :=
        mul_le_mul_of_nonneg_right hεq (mul_nonneg hs ho)
    have t2 := mul_le_mul_of_nonneg_left hso hq0
    nlinarith only [h, t1, t2, hε2]
  have hl1 := lowl _ _ _ hs1 ho1 hP1 h1
  have hl2 := lowl _ _ _ hs2 ho2 hP2 h2
  have hc0 : 0 ≤ 1 - 36 * (x / 1000) := by linarith
  have hP1nn : 0 ≤ s₁ * o₁ := mul_nonneg hs1 ho1
  have hP2nn : 0 ≤ s₂ * o₂ := mul_nonneg hs2 ho2
  have hll : (1 - 36 * (x / 1000)) ^ 2 * ((s₁ * o₁) * (s₂ * o₂)) ≤ l₁ * l₂ := by
    have := mul_le_mul hl1 hl2 (mul_nonneg hc0 hP2nn)
      (le_trans (mul_nonneg hc0 hP1nn) hl1)
    nlinarith only [this]
  have hP12 : lam ^ 4 ≤ 4 * ((s₁ * o₁) * (s₂ * o₂)) := by
    have := mul_le_mul hP1 hP2 (sq_nonneg lam)
        (by linarith [mul_nonneg hs1 ho1] : (0 : ℝ) ≤ 2 * (s₁ * o₁))
    nlinarith only [this]
  have e : 15 * ε ≤ 60 * (x / 1000) * ((s₁ * o₁) * (s₂ * o₂)) := by
    nlinarith only [mul_le_mul_of_nonneg_left hP12 hq0, hε4]
  have hb1 : (1 - 3 * x) ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg hx0 (sub_nonneg.2 hx1), hx0]
  have h12' : (1 - 3 * x) ^ 2 * l₁₂ ≤
      ((1 + 6 * (x / 1000)) * (1 + 4 * x + x / 250) ^ 2 + 60 * (x / 1000)) *
        ((s₁ * o₁) * (s₂ * o₂)) := by
    have t1 := mul_le_mul_of_nonneg_left h12 (sq_nonneg (1 - 3 * x))
    have t2 : (1 + 6 * ε) * ((1 - 3 * x) ^ 2 * (s₁₂ * o₁₂)) ≤
        (1 + 6 * (x / 1000)) * ((1 + 4 * x + x / 250) ^ 2 * ((s₁ * o₁) * (s₂ * o₂))) :=
      mul_le_mul (by linarith) b2 (mul_nonneg (sq_nonneg _) (mul_nonneg hs12 ho12)) (by linarith)
    have t3 : (1 - 3 * x) ^ 2 * (15 * ε) ≤ 15 * ε :=
      mul_le_of_le_one_left (by linarith) hb1
    nlinarith only [t1, t2, t3, e]
  have hx2 : x ^ 2 ≤ x / 72 := by nlinarith only [mul_nonneg hx0 (sub_nonneg.2 hx1)]
  have hx4 : x ^ 4 ≤ x ^ 3 / 72 := by
    nlinarith only [mul_le_mul_of_nonneg_left hx1 (pow_nonneg hx0 3)]
  have hK : (1 + 6 * (x / 1000)) * (1 + 4 * x + x / 250) ^ 2 + 60 * (x / 1000) ≤
      (1 + 25 * x) * (1 - 3 * x) ^ 2 * (1 - 36 * (x / 1000)) ^ 2 := by
    nlinarith only [hx2, hx4, pow_nonneg hx0 3, pow_nonneg hx0 5, hx0, hx1]
  have hPP : 0 ≤ (s₁ * o₁) * (s₂ * o₂) := mul_nonneg hP1nn hP2nn
  have hbpos : 0 < (1 - 3 * x) ^ 2 := pow_pos (by linarith) 2
  refine le_of_mul_le_mul_left ?_ hbpos
  calc (1 - 3 * x) ^ 2 * l₁₂ ≤ _ := h12'
    _ ≤ ((1 + 25 * x) * (1 - 3 * x) ^ 2 * (1 - 36 * (x / 1000)) ^ 2) *
          ((s₁ * o₁) * (s₂ * o₂)) := mul_le_mul_of_nonneg_right hK hPP
    _ = ((1 + 25 * x) * (1 - 3 * x) ^ 2) *
          ((1 - 36 * (x / 1000)) ^ 2 * ((s₁ * o₁) * (s₂ * o₂))) := by ring
    _ ≤ ((1 + 25 * x) * (1 - 3 * x) ^ 2) * (l₁ * l₂) :=
          mul_le_mul_of_nonneg_left hll (mul_nonneg (by linarith) (sq_nonneg _))
    _ = (1 - 3 * x) ^ 2 * ((1 + 25 * x) * l₁ * l₂) := by ring

/-- Adjacent pairs: the real-number core of `exists_E2_Xa_mul_le_of_APAdmissible`
(`(1+4x)²/(1−3x)² ≤ 1 + 25x`, and the
additive errors `2ε`, `6ε`, `15ε` are absorbed since all `ν ≥ L_N(1/3,−0.97)`). -/
theorem E2_Xa_mul_APAdmissible_numeric : EvParams fun P =>
    ∀ s₁ s₂ o₁ o₂ s₁₂ o₁₂ n₁₁ n₂₁ n₁₂ n₂₂ l₁ l₂ l₁₂ : ℝ,
    0 ≤ s₁ → 0 ≤ s₂ → 0 ≤ o₁ → 0 ≤ o₂ → 0 ≤ s₁₂ → 0 ≤ o₁₂ →
    L13 P.N (-0.97) ≤ n₁₁ → L13 P.N (-0.97) ≤ n₂₁ →
    L13 P.N (-0.97) ≤ n₁₂ → L13 P.N (-0.97) ≤ n₂₂ →
    (1 - 3 * exp (-27 * P.llN ^ 2)) * n₁₁ ≤ s₁ → (1 - 3 * exp (-27 * P.llN ^ 2)) * n₂₁ ≤ o₁ →
    (1 - 3 * exp (-27 * P.llN ^ 2)) * n₁₂ ≤ s₂ → (1 - 3 * exp (-27 * P.llN ^ 2)) * n₂₂ ≤ o₂ →
    s₁₂ ≤ (1 + 4 * exp (-27 * P.llN ^ 2)) * n₁₁ * s₂ + 3 * L13 P.N (-5) →
    o₁₂ ≤ (1 + 4 * exp (-27 * P.llN ^ 2)) * n₂₁ * o₂ + 3 * L13 P.N (-5) →
    l₁₂ ≤ (1 + 6 * L13 P.N (-5)) * (s₁₂ * o₁₂) + 15 * L13 P.N (-5) →
    (1 - 6 * L13 P.N (-5)) * (s₁ * o₁) - 15 * L13 P.N (-5) ≤ l₁ →
    (1 - 6 * L13 P.N (-5)) * (s₂ * o₂) - 15 * L13 P.N (-5) ≤ l₂ →
    l₁₂ ≤ (1 + 25 * exp (-27 * P.llN ^ 2)) * l₁ * l₂ := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_polylog_L13_le_exp_loglog 2000 0 27 (ε := 1.12) (by norm_num),
    eventually_L13_mono (a := -5) (b := -1.12) (by norm_num),
    eventually_L13_mono (a := -3.06) (b := -1.12) (by norm_num),
    eventually_exp_loglog_le (a := 27) (η := 1 / 72) (by norm_num) (by norm_num)]
    with N h1 h2 h3 h4 P hPN _
  subst hPN; unfold Params.llN
  intro s₁ s₂ o₁ o₂ s₁₂ o₁₂ n₁₁ n₂₁ n₁₂ n₂₂ l₁ l₂ l₁₂ hs1 hs2 ho1 ho2 hs12 ho12 m11 m21 m12 m22 l11
      l21 l12 l22 hS hO h12 hl1 hl2
  simp only [pow_zero, mul_one] at h1
  have hq : L13 (P.N : ℝ) (-1.12) ≤ exp (-27 * log (log (P.N : ℝ)) ^ 2) / 2000 := by linarith
  have hlam : 0 < L13 (P.N : ℝ) (-0.97) := exp_pos _
  have e2 : L13 (P.N : ℝ) (-0.97) ^ 2 = L13 (P.N : ℝ) (-1.94) := by
    rw [sq, L13_mul]; norm_num
  have e4 : L13 (P.N : ℝ) (-0.97) ^ 4 = L13 (P.N : ℝ) (-3.88) := by
    have : L13 (P.N : ℝ) (-0.97) ^ 4 = L13 (P.N : ℝ) (-0.97) ^ 2 * L13 (P.N : ℝ) (-0.97) ^ 2 := by
      ring
    rw [this, e2, L13_mul]; norm_num
  have f2 : L13 (P.N : ℝ) (-5) = L13 (P.N : ℝ) (-3.06) * L13 (P.N : ℝ) (-1.94) := by
    rw [L13_mul]; norm_num
  have f4 : L13 (P.N : ℝ) (-5) = L13 (P.N : ℝ) (-1.12) * L13 (P.N : ℝ) (-3.88) := by
    rw [L13_mul]; norm_num
  have hε0 : 0 ≤ L13 (P.N : ℝ) (-5) := (exp_pos _).le
  have hx0 : 0 ≤ exp (-27 * log (log (P.N : ℝ)) ^ 2) := (exp_pos _).le
  have hε' : L13 (P.N : ℝ) (-5) ≤ exp (-27 * log (log (P.N : ℝ)) ^ 2) / 2000 := (h2).trans hq
  have hxs := h4
  -- apply `adm_alg` with `ε := (3/2) L_N(1/3,-5)`
  have hsq := (exp_pos (-27 * log (log (P.N : ℝ)) ^ 2)).le
  have hL194 : 0 ≤ L13 (P.N : ℝ) (-1.94) := (exp_pos _).le
  have hL388 : 0 ≤ L13 (P.N : ℝ) (-3.88) := (exp_pos _).le
  refine adm_alg (ε := 3 / 2 * L13 (P.N : ℝ) (-5)) hx0 (by linarith only [hxs])
    (by linarith only [hε0]) (by linarith only [hε', hx0])
    ?_ ?_ hlam hs1 hs2 ho1 ho2 hs12 ho12 m11 m21 m12 m22 l11 l21 l12 l22
    (by linarith only [hS]) (by linarith only [hO]) ?_ ?_ ?_
  · rw [e2, f2]
    have := mul_le_mul_of_nonneg_right (h3.trans hq) hL194
    nlinarith only [this, mul_nonneg hsq hL194]
  · rw [e4, f4]
    have := mul_le_mul_of_nonneg_right hq hL388
    nlinarith only [this, mul_nonneg hsq hL388]
  · nlinarith only [h12, mul_nonneg hε0 (mul_nonneg hs12 ho12), hε0]
  · nlinarith only [hl1, mul_nonneg hε0 (mul_nonneg hs1 ho1), hε0]
  · nlinarith only [hl2, mul_nonneg hε0 (mul_nonneg hs2 ho2), hε0]

/-- **L4.4(1) step (first moment, upper)** (PDF pp. 35–36): shift parametrization by
`P_anc`, Proposition 2.4, Lemma 3.5(4)(a),(3) and Lemma 4.2(3)(a),(4) give
`E_{U_S}[U_a] ≤ (1 + 4e^{−27(ln ln N)²})ν₁(a)` and the same for `V_a` on `U_O`; the product law
and the transfer give `E[X_a] ≤ (1 + e^{−26(ln ln N)²})ν₁(a)ν₂(a)`. -/
theorem E2_Xa_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ lap, ∀ w ∈ A,
      C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w) ≤ (1 + exp (-26 * P.llN ^ 2)) * C.νν D w := by
  classical
  have H := (((E0_sliceS_gU_le hC).and (E0_sliceO_gV_le hC)).and
    (abs_E2_lap_sub_P0_le.and (latBoxPrim_card_ν_tn_bounds hC))).and
    (gU_gV_mem_Icc.and E2_Xa_le_numeric)
  refine H.mono fun P _ ⟨⟨⟨hS, hO⟩, htr, hnu⟩, hg, hnum⟩ => ?_
  intro C hCP D A hset lap w hw
  subst hCP
  have hA : C.P.CleanSet C.g₀ C.g₁ D.anc A := hset.2.2.2.2.2
  obtain ⟨hgU, hgV⟩ := hg C rfl D A hset w hw
  obtain ⟨-, hν, -⟩ := hnu C rfl D A hset
  obtain ⟨hν1, hν2⟩ := hν w (C.A_subset_latBoxPrim hA hw)
  have hS' := hS C rfl D A hset w hw
  have hO' := hO C rfl D A hset w hw
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have hε0 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have a0 : 0 ≤ C.E0 (C.sliceS D) (fun c => C.gU D w (C.f c w.1 w.2)) :=
    C.E0_nonneg fun c _ => (hgU _).1
  have b0 : 0 ≤ C.E0 (C.sliceO D) (fun c => C.gV D w (C.f c w.1 w.2)) :=
    C.E0_nonneg fun c _ => (hgV _).1
  have n1 := C.ν1_nonneg D w
  have n2 := C.ν2_nonneg D w
  have hP0 : C.E2 (C.US D false) (C.UO D false) (C.Xa D w) ≤
      (1 + 4 * exp (-27 * C.P.llN ^ 2)) ^ 2 * C.νν D w := by
    rw [C.US_false, C.UO_false, C.E2_Xa]
    calc _ ≤ ((1 + 4 * exp (-27 * C.P.llN ^ 2)) * C.ν1 D w) *
            ((1 + 4 * exp (-27 * C.P.llN ^ 2)) * C.ν2 D w) :=
          mul_le_mul hS' hO' b0 (mul_nonneg (by linarith only [hx0]) n1)
      _ = (1 + 4 * exp (-27 * C.P.llN ^ 2)) ^ 2 * C.νν D w := by unfold PolyCtx.νν; ring
  have hnn : L13 C.P.N (-1.94) ≤ C.νν D w := by
    have e : L13 C.P.N (-1.94) = L13 C.P.N (-0.97) * L13 C.P.N (-0.97) := by
      rw [L13_mul]; norm_num
    rw [e]
    unfold PolyCtx.νν
    exact mul_le_mul hν1 hν2 (exp_pos _).le n1
  have hN := hnum _ hnn
  have h6 : 0 ≤ L13 C.P.N (-5) * ((1 + 4 * exp (-27 * C.P.llN ^ 2)) ^ 2 * C.νν D w) :=
    mul_nonneg hε0 (mul_nonneg (sq_nonneg _) (C.νν_nonneg D w))
  cases lap
  · exact hP0.trans (by linarith [hN, h6, hε0])
  · have ht := htr C rfl D A hset w hw w hw (fun m₁ _ n₁ _ => C.gU D w m₁ * C.gV D w n₁)
      (fun m₁ _ n₁ _ => Icc01_mul (hgU m₁) (hgV n₁))
    have hX : C.evalFn w w (fun m₁ _ n₁ _ => C.gU D w m₁ * C.gV D w n₁) = C.Xa D w := rfl
    rw [hX] at ht
    have hb := (C.E2_lap_bounds true _ hε0 (fun cS cO => C.Xa_nonneg D w cS cO) ht).1
    calc _ ≤ (1 + 6 * L13 C.P.N (-5)) * C.E2 (C.US D false) (C.UO D false) (C.Xa D w) +
          15 * L13 C.P.N (-5) := hb
      _ ≤ (1 + 6 * L13 C.P.N (-5)) * ((1 + 4 * exp (-27 * C.P.llN ^ 2)) ^ 2 * C.νν D w) +
          15 * L13 C.P.N (-5) := by
        have h7 := mul_le_mul_of_nonneg_left hP0
          (by linarith only [hε0] : (0 : ℝ) ≤ 1 + 6 * L13 C.P.N (-5))
        linarith only [h7]
      _ ≤ _ := by linarith only [hN]

/-- **L4.4(1) step (first moment, lower)** (PDF pp. 36–37): control of
`P₀(q² ∣ f(a₁) | U_S)` and `P₀(q ∣ f(a₁) | U_O)` by the shift `3q^{1−s}P_anc w₀ Y^{d−r}` gives
`E[X_{a₁}] = (1 + O(e^{−27(ln ln N)²}))ν₁ν₂` outside `E_q`; with
`|A⁰ \ A_clean| ≤ e^{−34(ln ln N)²}|A⁰|` and `(ln N)^{10}` comparability,
`E[Z̃_clean] ≥ (1 − 12e^{−27(ln ln N)²})μ_node(q)`. -/
theorem E2_Zclean_ge (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ lap,
      (1 - 12 * exp (-27 * P.llN ^ 2)) * C.μnode D ≤
        C.E2 (C.US D lap) (C.UO D lap) (C.Zclean D A) := by
  classical
  have H := (((exists_E0_gU_gV_ge hC).and abs_E2_lap_sub_P0_le).and
    ((latBoxPrim_card_ν_tn_bounds hC).and (L13_le_μnode_and_νν_comparable hC))).and
    ((gU_gV_mem_Icc.and E2_Zclean_ge_numeric).and exp_neg27_llN_sq_le_inv72)
  refine H.mono fun P _ ⟨⟨⟨hlow, htr⟩, hnu, hmu⟩, ⟨hg, hsm⟩, hxs⟩ => ?_
  intro C hCP D A hset lap
  subst hCP
  have hA : C.P.CleanSet C.g₀ C.g₁ D.anc A := hset.2.2.2.2.2
  obtain ⟨Eq, hEqA, hEqc, hlow'⟩ := hlow C rfl D A hset
  obtain ⟨hμ, hcmp⟩ := hmu C rfl D A hset
  obtain ⟨hcard, hν, -⟩ := hnu C rfl D A hset
  have hAA0 : A ⊆ C.P.latBoxPrim D.q D.rq := C.A_subset_latBoxPrim hA
  have hε0 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have hK0 : 0 ≤ (log (C.P.N : ℝ)) ^ 10 := by positivity
  have hεx : L13 C.P.N (-5) ≤ exp (-27 * C.P.llN ^ 2) := by
    have h1 : 0 ≤ (log (C.P.N : ℝ)) ^ 10 * exp (-34 * C.P.llN ^ 2) :=
      mul_nonneg hK0 (exp_pos _).le
    have h2 : 0 ≤ (log (C.P.N : ℝ)) ^ 10 * L13 C.P.N (-3.99) := mul_nonneg hK0 (exp_pos _).le
    have h3 : 0 ≤ L13 C.P.N (-3.06) := (exp_pos _).le
    linarith
  -- the per-point lower bound, for `w ∈ A \ E_q`
  have hper : ∀ w ∈ A \ Eq,
      (1 - 6 * L13 C.P.N (-5)) * (1 - 6 * exp (-27 * C.P.llN ^ 2)) * C.νν D w -
          15 * L13 C.P.N (-5) ≤ C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w) := by
    intro w hw
    have hwA := (Finset.mem_sdiff.1 hw).1
    obtain ⟨hgU, hgV⟩ := hg C rfl D A hset w hwA
    obtain ⟨hν1, hν2⟩ := hν w (hAA0 hwA)
    obtain ⟨l1, l2⟩ := hlow' w hw
    have n1 := C.ν1_nonneg D w
    have n2 := C.ν2_nonneg D w
    have a0 : 0 ≤ C.E0 (C.sliceS D) (fun c => C.gU D w (C.f c w.1 w.2)) :=
      C.E0_nonneg fun c _ => (hgU _).1
    have hp : (1 - 6 * exp (-27 * C.P.llN ^ 2)) * C.νν D w ≤
        C.E2 (C.US D false) (C.UO D false) (C.Xa D w) := by
      rw [C.US_false, C.UO_false, C.E2_Xa]
      have c2 : 0 ≤ (1 - 3 * exp (-27 * C.P.llN ^ 2)) * C.ν2 D w :=
        mul_nonneg (by linarith) n2
      have e1 : ((1 - 3 * exp (-27 * C.P.llN ^ 2)) * C.ν1 D w) *
          ((1 - 3 * exp (-27 * C.P.llN ^ 2)) * C.ν2 D w) =
          (1 - 6 * exp (-27 * C.P.llN ^ 2)) * C.νν D w +
            9 * (exp (-27 * C.P.llN ^ 2) ^ 2 * C.νν D w) := by unfold PolyCtx.νν; ring
      have e2 : 0 ≤ exp (-27 * C.P.llN ^ 2) ^ 2 * C.νν D w :=
        mul_nonneg (sq_nonneg _) (C.νν_nonneg D w)
      have := mul_le_mul l1 l2 c2 a0
      linarith
    have ht := htr C rfl D A hset w hwA w hwA (fun m₁ _ n₁ _ => C.gU D w m₁ * C.gV D w n₁)
      (fun m₁ _ n₁ _ => Icc01_mul (hgU m₁) (hgV n₁))
    have hX : C.evalFn w w (fun m₁ _ n₁ _ => C.gU D w m₁ * C.gV D w n₁) = C.Xa D w := rfl
    rw [hX] at ht
    have hb := (C.E2_lap_bounds lap _ hε0 (fun cS cO => C.Xa_nonneg D w cS cO) ht).2
    have h1 : 0 ≤ 1 - 6 * L13 C.P.N (-5) := by linarith
    have := mul_le_mul_of_nonneg_left hp h1
    linarith
  -- summing over `A \ E_q`
  have he0 : ∀ w, 0 ≤ C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w) := fun w =>
    C.E2_nonneg fun _ _ _ _ => C.Xa_nonneg D w _ _
  have hm_eq : C.E2 (C.US D lap) (C.UO D lap) (C.Zclean D A) =
      ∑ w ∈ A, C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w) := by
    unfold PolyCtx.Zclean; exact C.E2_sum A (C.US D lap) (C.UO D lap) (fun w => C.Xa D w)
  have hZ : ∑ w ∈ A \ Eq, ((1 - 6 * L13 C.P.N (-5)) * (1 - 6 * exp (-27 * C.P.llN ^ 2)) *
      C.νν D w - 15 * L13 C.P.N (-5)) ≤ C.E2 (C.US D lap) (C.UO D lap) (C.Zclean D A) := by
    rw [hm_eq]
    calc _ ≤ ∑ w ∈ A \ Eq, C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w) :=
          Finset.sum_le_sum hper
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun w _ _ => he0 w
  have hsum_eq : ∑ w ∈ A \ Eq, ((1 - 6 * L13 C.P.N (-5)) * (1 - 6 * exp (-27 * C.P.llN ^ 2)) *
      C.νν D w - 15 * L13 C.P.N (-5)) =
      (1 - 6 * L13 C.P.N (-5)) * (1 - 6 * exp (-27 * C.P.llN ^ 2)) *
        ∑ w ∈ A \ Eq, C.νν D w - ((A \ Eq).card : ℝ) * (15 * L13 C.P.N (-5)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  -- `∑_{A \ E_q} νν ≥ μ(1 − δ)`
  set A0 := C.P.latBoxPrim D.q D.rq with hA0
  set μ := C.μnode D with hμdef
  have hμsum : μ = ∑ w ∈ A0, C.νν D w := rfl
  have hμ0 : 0 < μ := lt_of_lt_of_le (exp_pos _) hμ
  have hn0 : (0 : ℝ) < A0.card := lt_of_lt_of_le (exp_pos _) hcard
  have hνmax : ∀ w ∈ A0, C.νν D w ≤ (log (C.P.N : ℝ)) ^ 10 * μ / A0.card := by
    intro w hw
    rw [le_div_iff₀ hn0]
    have h := Finset.sum_le_sum fun w' (hw' : w' ∈ A0) => hcmp w hw w' hw'
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
    rw [hμsum]; linarith
  have hsub : A \ Eq ⊆ A0 := (Finset.sdiff_subset (s := A) (t := Eq)).trans hAA0
  have hsd := Finset.sum_sdiff (f := fun w => C.νν D w) hsub
  have hloss : ∑ w ∈ A0 \ (A \ Eq), C.νν D w ≤
      ((A0 \ (A \ Eq)).card : ℝ) * ((log (C.P.N : ℝ)) ^ 10 * μ / A0.card) := by
    calc _ ≤ ∑ _w ∈ A0 \ (A \ Eq), (log (C.P.N : ℝ)) ^ 10 * μ / A0.card :=
          Finset.sum_le_sum fun w hw => hνmax w (Finset.sdiff_subset hw)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcardloss : ((A0 \ (A \ Eq)).card : ℝ) ≤ exp (-34 * C.P.llN ^ 2) * A0.card + 1 := by
    have h1 : A0 \ (A \ Eq) ⊆ (A0 \ A) ∪ Eq := by
      intro w hw
      rw [Finset.mem_sdiff] at hw
      rw [Finset.mem_union, Finset.mem_sdiff]
      by_cases hwA : w ∈ A
      · right; by_contra hE; exact hw.2 (Finset.mem_sdiff.2 ⟨hwA, hE⟩)
      · left; exact ⟨hw.1, hwA⟩
    have h2 : (A0 \ (A \ Eq)).card ≤ (A0 \ A).card + Eq.card :=
      (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 : (A0 \ A).card + A.card = A0.card := Finset.card_sdiff_add_card_eq_card hAA0
    have h4 : (1 - exp (-34 * C.P.llN ^ 2)) * (A0.card : ℝ) ≤ A.card := hA.2.1
    have h5 : ((A0 \ A).card : ℝ) + A.card = A0.card := by exact_mod_cast h3
    have h6 : (Eq.card : ℝ) ≤ 1 := by exact_mod_cast hEqc
    have h2' : ((A0 \ (A \ Eq)).card : ℝ) ≤ (A0 \ A).card + Eq.card := by exact_mod_cast h2
    linarith
  have hq : (log (C.P.N : ℝ)) ^ 10 * μ / A0.card * A0.card = (log (C.P.N : ℝ)) ^ 10 * μ :=
    div_mul_cancel₀ _ hn0.ne'
  have hqle : (log (C.P.N : ℝ)) ^ 10 * μ / A0.card ≤
      (log (C.P.N : ℝ)) ^ 10 * L13 C.P.N (-3.99) * μ := by
    rw [div_le_iff₀ hn0]
    have h1 : L13 C.P.N (-3.99) * L13 C.P.N 3.99 = 1 := by
      rw [L13_mul]; unfold L13; norm_num
    have h2 : 1 ≤ L13 C.P.N (-3.99) * A0.card :=
      calc (1 : ℝ) = L13 C.P.N (-3.99) * L13 C.P.N 3.99 := h1.symm
        _ ≤ L13 C.P.N (-3.99) * A0.card := mul_le_mul_of_nonneg_left hcard (exp_pos _).le
    have h3 : 0 ≤ (log (C.P.N : ℝ)) ^ 10 * μ := mul_nonneg hK0 hμ0.le
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  have hSν : μ * (1 - ((log (C.P.N : ℝ)) ^ 10 * exp (-34 * C.P.llN ^ 2) +
      (log (C.P.N : ℝ)) ^ 10 * L13 C.P.N (-3.99))) ≤ ∑ w ∈ A \ Eq, C.νν D w := by
    have hc0 : 0 ≤ (log (C.P.N : ℝ)) ^ 10 * μ / A0.card :=
      div_nonneg (mul_nonneg hK0 hμ0.le) hn0.le
    have h1 := mul_le_mul_of_nonneg_right hcardloss hc0
    have e1 : (exp (-34 * C.P.llN ^ 2) * A0.card + 1) * ((log (C.P.N : ℝ)) ^ 10 * μ / A0.card) =
        exp (-34 * C.P.llN ^ 2) * ((log (C.P.N : ℝ)) ^ 10 * μ) +
          (log (C.P.N : ℝ)) ^ 10 * μ / A0.card := by
      linear_combination exp (-34 * C.P.llN ^ 2) * hq
    linarith [hsd, hloss, h1, e1, hqle, hμsum]
  -- the additive loss `|A \ E_q| · 15ε ≤ 15 L_N(1/3,−3.06) μ`
  have hcA0 : A0.card * L13 C.P.N (-1.94) ≤ μ := by
    have : ∑ _w ∈ A0, L13 C.P.N (-1.94) ≤ μ := by
      rw [hμsum]
      refine Finset.sum_le_sum fun w hw => ?_
      obtain ⟨h1, h2⟩ := hν w hw
      have e : L13 C.P.N (-1.94) = L13 C.P.N (-0.97) * L13 C.P.N (-0.97) := by
        rw [L13_mul]; norm_num
      rw [e]
      unfold PolyCtx.νν
      exact mul_le_mul h1 h2 (exp_pos _).le (C.ν1_nonneg D w)
    rwa [Finset.sum_const, nsmul_eq_mul] at this
  have hcardA : ((A \ Eq).card : ℝ) ≤ A0.card := by exact_mod_cast Finset.card_le_card hsub
  have hCbound : ((A \ Eq).card : ℝ) * (15 * L13 C.P.N (-5)) ≤ 15 * L13 C.P.N (-3.06) * μ := by
    have h1 : L13 C.P.N (-1.94) * L13 C.P.N 1.94 = 1 := by
      rw [L13_mul]; unfold L13; norm_num
    have h2 : (A0.card : ℝ) ≤ μ * L13 C.P.N 1.94 := by
      calc (A0.card : ℝ) = (A0.card * L13 C.P.N (-1.94)) * L13 C.P.N 1.94 := by
            rw [mul_assoc, h1, mul_one]
        _ ≤ μ * L13 C.P.N 1.94 := mul_le_mul_of_nonneg_right hcA0 (exp_pos _).le
    have h3 : L13 C.P.N (-5) * L13 C.P.N 1.94 = L13 C.P.N (-3.06) := by
      rw [L13_mul]; norm_num
    have h4 : 0 ≤ 15 * L13 C.P.N (-5) := by linarith
    calc ((A \ Eq).card : ℝ) * (15 * L13 C.P.N (-5)) ≤ A0.card * (15 * L13 C.P.N (-5)) :=
          mul_le_mul_of_nonneg_right hcardA h4
      _ ≤ (μ * L13 C.P.N 1.94) * (15 * L13 C.P.N (-5)) := mul_le_mul_of_nonneg_right h2 h4
      _ = 15 * (L13 C.P.N (-5) * L13 C.P.N 1.94) * μ := by ring
      _ = 15 * L13 C.P.N (-3.06) * μ := by rw [h3]
  exact fl_alg hε0 hx0 hxs
    (add_nonneg (mul_nonneg hK0 (exp_pos _).le) (mul_nonneg hK0 (exp_pos _).le))
    (exp_pos _).le hsm hμ0.le hSν hCbound (hsum_eq.symm.le.trans hZ)

/-- **L4.4(1) step (AP-admissible pairs)** (PDF pp. 36–37): there is `E_q ⊆ A_clean`,
`|E_q| ≤ 1` (the `a₁` with `q² ∣ Δ_{t₀}(a₁)`), such that every AP-admissible pair
`(a₁, a₂) ∈ (A_clean \ E_q)²` obeys `E[X_{a₁}X_{a₂}] ≤ (1 + 25e^{−27(ln ln N)²})E[X_{a₁}]E[X_{a₂}]`
(upper moment bound `E[U_{a₁}U_{a₂}] ≤ (1+4e^{−27(ln ln N)²})ν₁(a₁)E[U_{a₂}] + 3L_N(1/3,−5)` plus
the matching lower bounds). -/
theorem exists_E2_Xa_mul_le_of_APAdmissible
    (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∃ Eq ⊆ A, Eq.card ≤ 1 ∧ ∀ lap,
      ∀ w₁ ∈ A \ Eq, ∀ w₂ ∈ A \ Eq, P.APAdmissible D.anc w₁ w₂ →
        C.E2 (C.US D lap) (C.UO D lap) (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) ≤
          (1 + 25 * exp (-27 * P.llN ^ 2)) * C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w₁) *
            C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w₂) := by
  classical
  have H := (((exists_E0_gU_gV_ge hC).and (E0_gU_gV_mul_le_of_APAdmissible hC)).and
    (abs_E2_lap_sub_P0_le.and (latBoxPrim_card_ν_tn_bounds hC))).and
    (gU_gV_mem_Icc.and E2_Xa_mul_APAdmissible_numeric)
  refine H.mono fun P _ ⟨⟨⟨hlow, hpair⟩, htr, hnu⟩, hg, hnum⟩ => ?_
  intro C hCP D A hset
  subst hCP
  have hA : C.P.CleanSet C.g₀ C.g₁ D.anc A := hset.2.2.2.2.2
  obtain ⟨Eq, hEqA, hEqc, hlow'⟩ := hlow C rfl D A hset
  refine ⟨Eq, hEqA, hEqc, fun lap w₁ h₁ w₂ h₂ hadm => ?_⟩
  have h₁A := (Finset.mem_sdiff.1 h₁).1
  have h₂A := (Finset.mem_sdiff.1 h₂).1
  obtain ⟨hgU1, hgV1⟩ := hg C rfl D A hset w₁ h₁A
  obtain ⟨hgU2, hgV2⟩ := hg C rfl D A hset w₂ h₂A
  obtain ⟨-, hν, -⟩ := hnu C rfl D A hset
  obtain ⟨n11, n21⟩ := hν w₁ (C.A_subset_latBoxPrim hA h₁A)
  obtain ⟨n12, n22⟩ := hν w₂ (C.A_subset_latBoxPrim hA h₂A)
  obtain ⟨l11, l21⟩ := hlow' w₁ h₁
  obtain ⟨l12, l22⟩ := hlow' w₂ h₂
  obtain ⟨hpS, hpO⟩ := hpair C rfl D A hset w₁ h₁A w₂ h₂A hadm
  have hε0 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  -- the three transfers (`X₁X₂`, `X₁`, `X₂`)
  have t12 := htr C rfl D A hset w₁ h₁A w₂ h₂A
    (fun m₁ m₂ n₁ n₂ => (C.gU D w₁ m₁ * C.gV D w₁ n₁) * (C.gU D w₂ m₂ * C.gV D w₂ n₂))
    (fun m₁ m₂ n₁ n₂ =>
      Icc01_mul (Icc01_mul (hgU1 m₁) (hgV1 n₁)) (Icc01_mul (hgU2 m₂) (hgV2 n₂)))
  have t1 := htr C rfl D A hset w₁ h₁A w₂ h₂A (fun m₁ _ n₁ _ => C.gU D w₁ m₁ * C.gV D w₁ n₁)
    (fun m₁ _ n₁ _ => Icc01_mul (hgU1 m₁) (hgV1 n₁))
  have t2 := htr C rfl D A hset w₁ h₁A w₂ h₂A (fun _ m₂ _ n₂ => C.gU D w₂ m₂ * C.gV D w₂ n₂)
    (fun _ m₂ _ n₂ => Icc01_mul (hgU2 m₂) (hgV2 n₂))
  have hX12 : C.evalFn w₁ w₂ (fun m₁ m₂ n₁ n₂ =>
      (C.gU D w₁ m₁ * C.gV D w₁ n₁) * (C.gU D w₂ m₂ * C.gV D w₂ n₂)) =
      fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO := rfl
  have hX1 : C.evalFn w₁ w₂ (fun m₁ _ n₁ _ => C.gU D w₁ m₁ * C.gV D w₁ n₁) = C.Xa D w₁ := rfl
  have hX2 : C.evalFn w₁ w₂ (fun _ m₂ _ n₂ => C.gU D w₂ m₂ * C.gV D w₂ n₂) = C.Xa D w₂ := rfl
  rw [hX12] at t12
  rw [hX1] at t1
  rw [hX2] at t2
  have b12 := (C.E2_lap_bounds lap _ hε0
    (fun cS cO => mul_nonneg (C.Xa_nonneg D w₁ cS cO) (C.Xa_nonneg D w₂ cS cO)) t12).1
  have b1 := (C.E2_lap_bounds lap _ hε0 (fun cS cO => C.Xa_nonneg D w₁ cS cO) t1).2
  have b2 := (C.E2_lap_bounds lap _ hε0 (fun cS cO => C.Xa_nonneg D w₂ cS cO) t2).2
  have e12 : C.E2 (C.sliceS D) (C.sliceO D) (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) =
      C.E0 (C.sliceS D) (fun c => C.gU D w₁ (C.f c w₁.1 w₁.2) * C.gU D w₂ (C.f c w₂.1 w₂.2)) *
      C.E0 (C.sliceO D) (fun c => C.gV D w₁ (C.f c w₁.1 w₁.2) * C.gV D w₂ (C.f c w₂.1 w₂.2)) :=
    C.E2_Xa_mul _ _ D w₁ w₂
  have e1 := C.E2_Xa (C.sliceS D) (C.sliceO D) D w₁
  have e2 := C.E2_Xa (C.sliceS D) (C.sliceO D) D w₂
  rw [C.US_false D, C.UO_false D, e12] at b12
  rw [C.US_false D, C.UO_false D, e1] at b1
  rw [C.US_false D, C.UO_false D, e2] at b2
  have s1nn : 0 ≤ C.E0 (C.sliceS D) (fun c => C.gU D w₁ (C.f c w₁.1 w₁.2)) :=
    C.E0_nonneg fun c _ => (hgU1 _).1
  have s2nn : 0 ≤ C.E0 (C.sliceS D) (fun c => C.gU D w₂ (C.f c w₂.1 w₂.2)) :=
    C.E0_nonneg fun c _ => (hgU2 _).1
  have o1nn : 0 ≤ C.E0 (C.sliceO D) (fun c => C.gV D w₁ (C.f c w₁.1 w₁.2)) :=
    C.E0_nonneg fun c _ => (hgV1 _).1
  have o2nn : 0 ≤ C.E0 (C.sliceO D) (fun c => C.gV D w₂ (C.f c w₂.1 w₂.2)) :=
    C.E0_nonneg fun c _ => (hgV2 _).1
  have s12nn : 0 ≤ C.E0 (C.sliceS D)
      (fun c => C.gU D w₁ (C.f c w₁.1 w₁.2) * C.gU D w₂ (C.f c w₂.1 w₂.2)) :=
    C.E0_nonneg fun c _ => mul_nonneg (hgU1 _).1 (hgU2 _).1
  have o12nn : 0 ≤ C.E0 (C.sliceO D)
      (fun c => C.gV D w₁ (C.f c w₁.1 w₁.2) * C.gV D w₂ (C.f c w₂.1 w₂.2)) :=
    C.E0_nonneg fun c _ => mul_nonneg (hgV1 _).1 (hgV2 _).1
  exact hnum _ _ _ _ _ _ _ _ _ _ _ _ _ s1nn s2nn o1nn o2nn s12nn o12nn
    n11 n21 n12 n22 l11 l21 l12 l22 hpS hpO b12 b1 b2

/-- **L4.4(1) step (close pairs, class (iii))** (PDF p. 37): for
`0 < |b₂a₁ − a₂b₁| < E_q²/M_pair`, Lemma 3.5(4)(b) with `u′ = ⌈0.52Λ_{2/3}(N)/ln(y_{s,a₁}/2)⌉ + 3`
gives `E[X_{a₁}X_{a₂}] ≤ L_N(1/3,0.08) ν₁(a₁)ν₂(a₁) E[X_{a₂}] + 100 L_N(1/3,−5)`.

As in the paper: the moment is proved under `P₀` and carried to `P_Lap` by one additive
application of Lemma 4.2(3)(c) at the end of the proof (PDF p. 38, "preserving every stated
inequality"; the transfer error there is additive). A purely multiplicative form would be a
strengthening beyond the paper, not a return to it. (Here the additive term comes from the box
shift on `P₀` (`15ε`) and from the transfer `P₀ → P_Lap` (`(1 + 6ε)/(1 − 6ε)` and `15ε`,
`close_lap_alg`); it is summed over the `≤ |A_clean|² ≤ μ²L_N(1/3,1.94)²` pairs in
`lemma_4_4_1`.) -/
theorem E2_Xa_mul_le_of_classB (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ lap, ∀ w₂ ∈ A, ∀ w₁ ∈ P.classB D.anc A w₂,
      C.E2 (C.US D lap) (C.UO D lap) (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) ≤
        L13 P.N 0.08 * C.νν D w₁ * C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w₂) +
          100 * L13 P.N (-5) := by
  have H := ((E2_Xa_mul_le_of_classB_P0 hC).and (abs_E2_lap_sub_P0_le.and
    L13_neg_five_le_hundredth)).and gU_gV_mem_Icc
  refine H.mono fun P _ ⟨⟨h0, htr, hε⟩, hg⟩ => ?_
  intro C hCP D A hset lap w₂ hw₂ w₁ hw₁
  subst hCP
  have hw₁A : w₁ ∈ A :=
    (Finset.mem_erase.1 (Finset.mem_filter.1 (show w₁ ∈ (A.erase w₂).filter _ from hw₁)).1).2
  obtain ⟨hgU1, hgV1⟩ := hg C rfl D A hset w₁ hw₁A
  obtain ⟨hgU2, hgV2⟩ := hg C rfl D A hset w₂ hw₂
  have hε0 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have h := h0 C rfl D A hset w₂ hw₂ w₁ hw₁
  rw [← C.US_false D, ← C.UO_false D] at h
  have hX1 : ∀ cS cO, 0 ≤ C.Xa D w₁ cS cO * C.Xa D w₂ cS cO := fun cS cO =>
    mul_nonneg (C.Xa_nonneg D w₁ cS cO) (C.Xa_nonneg D w₂ cS cO)
  cases lap
  · linarith only [h, hε0]
  · have ht1 := htr C rfl D A hset w₁ hw₁A w₂ hw₂
      (fun m₁ m₂ n₁ n₂ => (C.gU D w₁ m₁ * C.gV D w₁ n₁) * (C.gU D w₂ m₂ * C.gV D w₂ n₂))
      (fun m₁ m₂ n₁ n₂ => Icc01_mul (Icc01_mul (hgU1 m₁) (hgV1 n₁)) (Icc01_mul (hgU2 m₂) (hgV2 n₂)))
    have ht2 := htr C rfl D A hset w₁ hw₁A w₂ hw₂
      (fun _ m₂ _ n₂ => C.gU D w₂ m₂ * C.gV D w₂ n₂)
      (fun _ m₂ _ n₂ => Icc01_mul (hgU2 m₂) (hgV2 n₂))
    have e1 : C.evalFn w₁ w₂ (fun m₁ m₂ n₁ n₂ =>
        (C.gU D w₁ m₁ * C.gV D w₁ n₁) * (C.gU D w₂ m₂ * C.gV D w₂ n₂)) =
        fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO := rfl
    have e2 : C.evalFn w₁ w₂ (fun _ m₂ _ n₂ => C.gU D w₂ m₂ * C.gV D w₂ n₂) = C.Xa D w₂ := rfl
    rw [e1] at ht1
    rw [e2] at ht2
    have b1 := (C.E2_lap_bounds true _ hε0 hX1 ht1).1
    have b2 := (C.E2_lap_bounds true _ hε0 (fun cS cO => C.Xa_nonneg D w₂ cS cO) ht2).2
    have hXi : ∀ cS cO, C.Xa D w₂ cS cO ∈ Set.Icc (0 : ℝ) 1 := fun cS cO =>
      Icc01_mul (hgU2 _) (hgV2 _)
    have hL := (C.E2_mem_Icc01 (U := C.US D true) (U' := C.UO D true) hXi)
    have h0nn : 0 ≤ C.E2 (C.US D false) (C.UO D false) (C.Xa D w₂) :=
      C.E2_nonneg fun _ _ _ _ => C.Xa_nonneg D w₂ _ _
    have hPe : C.E2 (C.US D true) (C.UO D true) (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) ≤
        C.E2 (C.US D true) (C.UO D true) (C.Xa D w₂) :=
      C.E2_mono fun cS _ cO _ => mul_le_of_le_one_left (C.Xa_nonneg D w₂ cS cO)
        (Icc01_mul (hgU1 _) (hgV1 _)).2
    refine close_lap_alg (K := L13 C.P.N 0.08 * C.νν D w₁) ?_ hε0 hε h0nn hL.1 hL.2 hPe ?_ ?_
    · exact mul_nonneg (exp_pos _).le (C.νν_nonneg D w₁)
    · have := mul_le_mul_of_nonneg_left h (by linarith only [hε0] :
        (0 : ℝ) ≤ 1 + 6 * L13 C.P.N (-5))
      linarith only [b1, this]
    · linarith only [b2]

open Classical in
/-- The `E_sk` weight as a function of the two values `f_{c̃_S}(a), f_{c̃_O}(a)`. -/
noncomputable def PolyCtx.eskFn (C : PolyCtx) (D : NodeData) (w : ℤ × ℤ) (m n : ℤ) : ℝ :=
  @ite ℝ ((∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2, (p : ℤ) ∣ m / D.q) ∨
    (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned2 D w).2, (p : ℤ) ∣ n) ∨
    ∃ p : ℕ, p.Prime ∧ C.P.B < p ∧ p ≤ C.P.ycap D.j ∧ (p : ℤ) ∣ m ∧ (p : ℤ) ∣ n)
    (Classical.propDecidable _) (C.gU D w m * C.gV D w n) 0

theorem PolyCtx.eskFn_mem (C : PolyCtx) (D : NodeData) (w : ℤ × ℤ)
    (hU : ∀ m, C.gU D w m ∈ Set.Icc (0 : ℝ) 1) (hV : ∀ n, C.gV D w n ∈ Set.Icc (0 : ℝ) 1)
    (m n : ℤ) : C.eskFn D w m n ∈ Set.Icc (0 : ℝ) 1 := by
  unfold PolyCtx.eskFn
  split_ifs
  · exact Icc01_mul (hU m) (hV n)
  · exact ⟨le_rfl, zero_le_one⟩

open Classical in
/-- **L4.4(1) step (`E_sk`)** (PDF p. 37): `a₁ ≥ (3/4)E_q > √y(j)`,
`Y_forb(a₁)Y_cross ≤ N^{J²+2J}`, and Lemma 3.6(3) along the shift of an AP-admissible partner
bound `E[X_{a₁} 1_{E_sk(a₁)}] ≤ L_N(1/3,−0.80) ν₁(a₁)ν₂(a₁) + 30 L_N(1/3,−5)`.

As in the paper: the moment is proved under `P₀` and carried to `P_Lap` by one additive
application of Lemma 4.2(3)(c) at the end of the proof (PDF p. 38, "preserving every stated
inequality"; the transfer error there is additive). A purely multiplicative form would be a
strengthening beyond the paper, not a return to it. (The additive term is the transfer
`P₀ → P_Lap` loss, `esk_lap_alg_add`; the `P₀` bound `E2_Esk_Xa_le_P0` has no additive term.
It is summed over `≤ |A_clean| ≤ μ L_N(1/3,1.94)` points in `lemma_4_4_1`.) -/
theorem E2_Esk_Xa_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ lap, ∀ w ∈ A,
      C.E2 (C.US D lap) (C.UO D lap)
          (fun cS cO => if C.Esk D w cS cO then C.Xa D w cS cO else 0) ≤
        L13 P.N (-0.80) * C.νν D w + 30 * L13 P.N (-5) := by
  have H := ((E2_Esk_Xa_le_P0 hC).and (abs_E2_lap_sub_P0_le.and
    L13_neg_five_le_hundredth)).and gU_gV_mem_Icc
  refine H.mono fun P _ ⟨⟨h0, htr, hε⟩, hg⟩ => ?_
  intro C hCP D A hset lap w hw
  subst hCP
  obtain ⟨hgU, hgV⟩ := hg C rfl D A hset w hw
  have hε0 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have h := h0 C rfl D A hset w hw
  rw [← C.US_false D, ← C.UO_false D] at h
  cases lap
  · linarith only [h, hε0]
  · have hG : ∀ m₁ m₂ n₁ n₂ : ℤ, (fun (m : ℤ) (_ : ℤ) (n : ℤ) (_ : ℤ) => C.eskFn D w m n)
        m₁ m₂ n₁ n₂ ∈ Set.Icc (0 : ℝ) 1 := fun m₁ m₂ n₁ n₂ => C.eskFn_mem D w hgU hgV m₁ n₁
    have ht := htr C rfl D A hset w hw w hw (fun m _ n _ => C.eskFn D w m n) hG
    have e : C.evalFn w w (fun m _ n _ => C.eskFn D w m n) =
        fun cS cO => if C.Esk D w cS cO then C.Xa D w cS cO else 0 := rfl
    rw [e] at ht
    have hnn : ∀ cS cO, 0 ≤ (fun cS cO => if C.Esk D w cS cO then C.Xa D w cS cO else 0) cS cO :=
      fun cS cO => by
        try dsimp only
        split_ifs
        · exact C.Xa_nonneg D w cS cO
        · exact le_rfl
    have b1 := (C.E2_lap_bounds true _ hε0 hnn ht).1
    have hmem := C.E2_mem_Icc01 (U := C.US D true) (U' := C.UO D true)
      (Φ := fun cS cO => if C.Esk D w cS cO then C.Xa D w cS cO else 0) (fun cS cO => by
        try dsimp only
        split_ifs
        · exact Icc01_mul (hgU _) (hgV _)
        · exact ⟨le_rfl, zero_le_one⟩)
    exact esk_lap_alg_add (mul_nonneg (exp_pos _).le (C.νν_nonneg D w)) hε0 hε hmem.2 b1
      (by linarith only [h, hε0])

/-- **L4.4(1) step (numerics)** (PDF p. 37): the constants of the variance bound
`Var(Z̃_clean) ≤ 30e^{−27(ln ln N)²}μ_node²` and of Chebyshev's inequality close. In the assembly:
`Pr[Z̃ < μ/2] ≤ 900e^{−27(ln ln N)²} + 18(3 + L_N(1/3,1.50))/μ + 18L_N(1/3,−0.06)(ln N)^{10}`. -/
theorem node_concentration_numeric : EvParams fun P =>
    12 * exp (-27 * P.llN ^ 2) ≤ 1 / 6 ∧
    900 * exp (-27 * P.llN ^ 2) + 18 * ((3 + L13 P.N 1.50) * L13 P.N (-2.04) +
      L13 P.N (-0.06) * (log P.N) ^ 10) ≤ exp (-25 * P.llN ^ 2) ∧
    L13 P.N (-0.80) ≤ L13 P.N (-0.4) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_exp_loglog_le (a := 27) (η := 1 / 72) (by norm_num) (by norm_num),
    eventually_const_mul_exp_loglog_le 900 (a := 27) (b := 26) (by norm_num),
    eventually_const_mul_exp_loglog_le 4 (a := 26) (b := 25) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 54 0 26 (ε := 2.04) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 18 0 26 (ε := 0.54) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 18 10 26 (ε := 0.06) (by norm_num),
    eventually_L13_mono (a := -0.80) (b := -0.4) (by norm_num), eventually_log_ge 0]
    with N h0 h1 h2 h3 h4 h5 h6 h7 P hPN _
  subst hPN; unfold Params.llN
  refine ⟨by linarith, ?_, h6⟩
  simp only [pow_zero, mul_one] at h3 h4
  have hm : L13 P.N 1.50 * L13 P.N (-2.04) = L13 P.N (-0.54) := by
    rw [L13_mul]; norm_num
  have hp : log (P.N : ℝ) ^ 10 ≤ (log (P.N : ℝ) + 1) ^ 10 :=
    pow_le_pow_left₀ h7 (by linarith) 10
  have hL : 0 ≤ L13 P.N (-0.06) := (exp_pos _).le
  have h5' : 18 * (L13 P.N (-0.06) * log (P.N : ℝ) ^ 10) ≤
      exp (-26 * log (log (P.N : ℝ)) ^ 2) := by
    refine le_trans ?_ h5
    nlinarith [mul_le_mul_of_nonneg_left hp hL]
  nlinarith

/-- **L4.4(1) step (numerics for the additive close/`E_sk` terms)**: the extra terms
`900 L_N(1/3,−1.12)` (close pairs: `100 L_N(1/3,−5) |A_clean|² ≤ 100 L_N(1/3,−1.12) μ²`, times the
Chebyshev factor `9`) still fit in `e^{−25(ln ln N)²}`, and the `E_sk` additive term
`30 L_N(1/3,−5)|A_clean| ≤ 30 L_N(1/3,−3.06) μ` still fits in `L_N(1/3,−0.4) μ`. -/
theorem node_concentration_add_numeric : EvParams fun P =>
    900 * exp (-27 * P.llN ^ 2) + 18 * ((3 + L13 P.N 1.50) * L13 P.N (-2.04) +
      L13 P.N (-0.06) * (log P.N) ^ 10) + 900 * L13 P.N (-1.12) ≤ exp (-25 * P.llN ^ 2) ∧
    L13 P.N (-0.80) + 30 * L13 P.N (-3.06) ≤ L13 P.N (-0.4) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_const_mul_exp_loglog_le 900 (a := 27) (b := 26) (by norm_num),
    eventually_const_mul_exp_loglog_le 5 (a := 26) (b := 25) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 54 0 26 (ε := 2.04) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 18 0 26 (ε := 0.54) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 18 10 26 (ε := 0.06) (by norm_num),
    eventually_polylog_L13_le_exp_loglog 900 0 26 (ε := 1.12) (by norm_num),
    eventually_const_mul_L13_le 30 (a := -3.06) (b := -0.80) (by norm_num),
    eventually_const_mul_L13_le 2 (a := -0.80) (b := -0.4) (by norm_num),
    eventually_log_ge 0]
    with N h1 h2 h3 h4 h5 h6 h7 h8 h9 P hPN _
  subst hPN; unfold Params.llN
  refine ⟨?_, by linarith only [h7, h8]⟩
  simp only [pow_zero, mul_one] at h3 h4 h6
  have hm : L13 P.N 1.50 * L13 P.N (-2.04) = L13 P.N (-0.54) := by
    rw [L13_mul]; norm_num
  have hp : log (P.N : ℝ) ^ 10 ≤ (log (P.N : ℝ) + 1) ^ 10 :=
    pow_le_pow_left₀ h9 (by linarith) 10
  have hL : 0 ≤ L13 P.N (-0.06) := (exp_pos _).le
  have h5' : 18 * (L13 P.N (-0.06) * log (P.N : ℝ) ^ 10) ≤
      exp (-26 * log (log (P.N : ℝ)) ^ 2) := by
    refine le_trans ?_ h5
    nlinarith [mul_le_mul_of_nonneg_left hp hL]
  nlinarith

/-- `|A| ≤ μ_node L_N(1/3,1.94)` for `A ⊆ Λ ∩ B_q`, from `ν₁, ν₂ ≥ L_N(1/3,−0.97)`. -/
theorem PolyCtx.card_clean_le (C : PolyCtx) (D : NodeData) (A : Finset (ℤ × ℤ))
    (hν97 : ∀ w ∈ C.P.latBoxPrim D.q D.rq,
      L13 C.P.N (-0.97) ≤ C.ν1 D w ∧ L13 C.P.N (-0.97) ≤ C.ν2 D w)
    (hsub : A ⊆ C.P.latBoxPrim D.q D.rq) : (A.card : ℝ) ≤ C.μnode D * L13 C.P.N 1.94 := by
  have h1 : (A.card : ℝ) * L13 C.P.N (-1.94) ≤ C.μnode D := by
    have h0 : ∑ _w ∈ A, L13 C.P.N (-1.94) ≤ ∑ w ∈ A, C.νν D w := by
      refine Finset.sum_le_sum fun w hw => ?_
      obtain ⟨h1, h2⟩ := hν97 w (hsub hw)
      have e : L13 C.P.N (-1.94) = L13 C.P.N (-0.97) * L13 C.P.N (-0.97) := by
        rw [L13_mul]; norm_num
      rw [e]
      unfold PolyCtx.νν
      exact mul_le_mul h1 h2 (exp_pos _).le (C.ν1_nonneg D w)
    rw [Finset.sum_const, nsmul_eq_mul] at h0
    refine h0.trans ?_
    unfold PolyCtx.μnode
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => C.νν_nonneg D w
  have h2 : L13 C.P.N (-1.94) * L13 C.P.N 1.94 = 1 := by
    rw [L13_mul]; unfold L13; norm_num
  calc (A.card : ℝ) = (A.card * L13 C.P.N (-1.94)) * L13 C.P.N 1.94 := by
        rw [mul_assoc, h2, mul_one]
    _ ≤ C.μnode D * L13 C.P.N 1.94 := mul_le_mul_of_nonneg_right h1 (exp_pos _).le

-- The assembly (pair classification, variance, Chebyshev) is one long proof.
open Classical in
/-- **L4.4(1)** local second-moment concentration at algebraic nodes, under
`P_Lap(·|U_S ∩ L̃_N) ⊗ P_Lap(·|U_O ∩ L̃_N)` (`lap = true`) and under `P₀(·|U_S) ⊗ P₀(·|U_O)`
(`lap = false`), for every set `A_clean` with the properties of Lemma 3.6(4). -/
theorem lemma_4_4_1 (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    C.Hyp → (C.g₀, C.g₁) ∈ P.Gbox →
    ∀ D : NodeData, C.NodeHyp D →
      (C.sliceS D ∩ C.Bcore).Nonempty → (C.sliceO D ∩ C.Bcore).Nonempty →
      ∀ Aclean, P.CleanSet C.g₀ C.g₁ D.anc Aclean →
      L13 P.N 2.04 ≤ C.μnode D ∧
      ∀ lap : Bool,
        let US := if lap then C.sliceS D ∩ C.LNBt else C.sliceS D
        let UO := if lap then C.sliceO D ∩ C.LNBt else C.sliceO D
        (∀ w ∈ Aclean, C.E2 US UO (C.Xa D w) ≤
          (1 + exp (-26 * P.llN ^ 2)) * C.ν1 D w * C.ν2 D w) ∧
        C.E2 US UO (fun cS cO =>
            if ∑ w ∈ Aclean, C.Xa D w cS cO < C.μnode D / 2 then 1 else 0) ≤
          exp (-25 * P.llN ^ 2) ∧
        C.E2 US UO (fun cS cO =>
            ∑ w ∈ Aclean, if C.Esk D w cS cO then C.Xa D w cS cO else 0) ≤
          L13 P.N (-0.4) * C.μnode D := by
  have H := ((Xa_le_one.and (L13_le_μnode_and_νν_comparable hC)).and
    ((E2_Xa_le hC).and (E2_Zclean_ge hC))).and
    (((exists_E2_Xa_mul_le_of_APAdmissible hC).and (E2_Xa_mul_le_of_classB hC)).and
      ((E2_Esk_Xa_le hC).and (node_concentration_numeric.and
        (node_concentration_add_numeric.and (latBoxPrim_card_ν_tn_bounds hC)))))
  refine H.mono fun P _ ⟨⟨⟨hXa, hmu⟩, hup, hlow⟩, ⟨hadm, hclose⟩, hesk, hnum, hnum2, hnu⟩ => ?_
  intro C hCP hHyp hg D hD hS hO A hA
  subst hCP
  have hset : C.NodeSetting D A := ⟨hHyp, hg, hD, hS, hO, hA⟩
  obtain ⟨hμ, hcmp⟩ := hmu C rfl D A hset
  refine ⟨hμ, fun lap => ?_⟩
  suffices key : (∀ w ∈ A, C.E2 (C.US D lap) (C.UO D lap) (C.Xa D w) ≤
        (1 + exp (-26 * C.P.llN ^ 2)) * C.ν1 D w * C.ν2 D w) ∧
      C.E2 (C.US D lap) (C.UO D lap) (fun cS cO =>
          if ∑ w ∈ A, C.Xa D w cS cO < C.μnode D / 2 then 1 else 0) ≤
        exp (-25 * C.P.llN ^ 2) ∧
      C.E2 (C.US D lap) (C.UO D lap) (fun cS cO =>
          ∑ w ∈ A, if C.Esk D w cS cO then C.Xa D w cS cO else 0) ≤
        L13 C.P.N (-0.4) * C.μnode D from key
  set U := C.US D lap
  set U' := C.UO D lap
  set x := exp (-27 * C.P.llN ^ 2) with hx
  obtain ⟨n1, -, -⟩ := hnum
  obtain ⟨m2, m3⟩ := hnum2
  have hx0 : 0 ≤ x := (exp_pos _).le
  have hX0 := C.Xa_nonneg D
  have hX1 := hXa C rfl D A hset
  set e : ℤ × ℤ → ℝ := fun w => C.E2 U U' (C.Xa D w) with he_def
  have he0 : ∀ w, 0 ≤ e w := fun w => C.E2_nonneg fun _ _ _ _ => hX0 w _ _
  have hup' := hup C rfl D A hset lap
  have hμpos : 0 < C.μnode D := lt_of_lt_of_le (exp_pos _) hμ
  have he26 : exp (-26 * C.P.llN ^ 2) ≤ 1 :=
    exp_le_one_iff.2 (by nlinarith only [sq_nonneg C.P.llN])
  have hνsum := C.sum_νν_le hA
  -- `|A_clean| ≤ μ L_N(1/3,1.94)`
  have hAcard : (A.card : ℝ) ≤ C.μnode D * L13 C.P.N 1.94 :=
    C.card_clean_le D A (hnu C rfl D A hset).2.1 (C.A_subset_latBoxPrim hA)
  -- conclusion 1
  refine ⟨fun w hw => by have := hup' w hw; unfold PolyCtx.νν at this; linarith only [this], ?_, ?_⟩
  swap
  · -- conclusion 3 (`E_sk`)
    rw [C.E2_sum]
    have hL8 : 0 ≤ L13 C.P.N (-0.80) := (exp_pos _).le
    have h3 : L13 C.P.N 1.94 * L13 C.P.N (-5) = L13 C.P.N (-3.06) := by
      rw [L13_mul]; norm_num
    have hε0 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
    calc _ ≤ ∑ w ∈ A, (L13 C.P.N (-0.80) * C.νν D w + 30 * L13 C.P.N (-5)) :=
          Finset.sum_le_sum fun w hw => hesk C rfl D A hset lap w hw
      _ = L13 C.P.N (-0.80) * ∑ w ∈ A, C.νν D w + A.card * (30 * L13 C.P.N (-5)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ L13 C.P.N (-0.80) * C.μnode D + (C.μnode D * L13 C.P.N 1.94) *
            (30 * L13 C.P.N (-5)) := by
          have k1 := mul_le_mul_of_nonneg_left hνsum hL8
          have k2 := mul_le_mul_of_nonneg_right hAcard (by positivity : 0 ≤ 30 * L13 C.P.N (-5))
          linarith only [k1, k2]
      _ = (L13 C.P.N (-0.80) + 30 * L13 C.P.N (-3.06)) * C.μnode D := by
          rw [← h3]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right m3 hμpos.le
  -- conclusion 2 (Chebyshev)
  set m := C.E2 U U' (C.Zclean D A) with hm_def
  have hm_eq : m = ∑ w ∈ A, e w := by
    rw [hm_def]; unfold PolyCtx.Zclean; exact C.E2_sum A U U' (fun w => C.Xa D w)
  have hlow' := hlow C rfl D A hset lap
  have hm_up : m ≤ 2 * C.μnode D := by
    rw [hm_eq]
    calc ∑ w ∈ A, e w ≤ ∑ w ∈ A, (1 + exp (-26 * C.P.llN ^ 2)) * C.νν D w :=
          Finset.sum_le_sum fun w hw => hup' w hw
      _ = (1 + exp (-26 * C.P.llN ^ 2)) * ∑ w ∈ A, C.νν D w := by rw [Finset.mul_sum]
      _ ≤ 2 * C.μnode D := by
          have h0 := Finset.sum_nonneg fun w (_ : w ∈ A) => C.νν_nonneg D w
          linarith only [mul_nonneg (sub_nonneg.2 he26) h0, h0, hνsum]
  have hm_lo : 5 / 6 * C.μnode D ≤ m := by
    nlinarith only [hlow', n1, hμpos, mul_nonneg (sub_nonneg.2 n1) hμpos.le]
  have hZ : C.Z0 U ≠ 0 ∧ C.Z0 U' ≠ 0 := by
    by_contra h
    rw [← not_or, not_not] at h
    have : m = 0 := C.E2_of_Z0_eq_zero h _
    linarith only [this, hm_lo, hμpos]
  set t := m - C.μnode D / 2 with ht_def
  have ht : C.μnode D / 3 ≤ t := by linarith only [hm_lo, ht_def]
  have htpos : 0 < t := by linarith only [ht, hμpos]
  have hev : (fun cS cO => if ∑ w ∈ A, C.Xa D w cS cO < C.μnode D / 2 then (1 : ℝ) else 0) =
      fun cS cO => if C.Zclean D A cS cO < m - t then 1 else 0 := by
    funext cS cO; unfold PolyCtx.Zclean; congr 2; ring
  rw [hev]
  refine (C.E2_cheb hZ.1 hZ.2 (C.Zclean D A) htpos).trans ?_
  rw [← hm_def]
  -- second moment as a double sum
  have hZ2 : C.E2 U U' (fun cS cO => C.Zclean D A cS cO ^ 2) =
      ∑ w₁ ∈ A, ∑ w₂ ∈ A, C.E2 U U' (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) := by
    have : (fun cS cO => C.Zclean D A cS cO ^ 2) =
        fun cS cO => ∑ w₁ ∈ A, ∑ w₂ ∈ A, C.Xa D w₁ cS cO * C.Xa D w₂ cS cO := by
      funext cS cO; unfold PolyCtx.Zclean; rw [sq, Finset.sum_mul_sum]
    rw [this, C.E2_sum]
    exact Finset.sum_congr rfl fun w₁ _ =>
      C.E2_sum A U U' (fun w₂ cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO)
  -- the exceptional set `E_q` and the pair classes
  obtain ⟨Eq, hEqA, hEqc, hadm'⟩ := hadm C rfl D A hset
  set L8 := L13 C.P.N 0.08
  have hL8 : 0 ≤ L8 := (exp_pos _).le
  have hε5 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  set B : ℤ × ℤ → ℤ × ℤ → ℝ := fun w₁ w₂ =>
    (1 + 25 * x) * e w₁ * e w₂ + PolyCtx.iv (w₂ ∈ ({w₁} : Finset (ℤ × ℤ))) (e w₁) +
      PolyCtx.iv (w₁ ∈ Eq) (e w₂) + PolyCtx.iv (w₂ ∈ Eq) (e w₁) +
      PolyCtx.iv (w₁ ∈ C.P.classA D.anc A w₂) (e w₂) +
      PolyCtx.iv (w₁ ∈ C.P.classB D.anc A w₂) (L8 * C.νν D w₁ * e w₂) +
      PolyCtx.iv (w₁ ∈ C.P.classB D.anc A w₂) (100 * L13 C.P.N (-5)) with hB
  have hpair : ∀ w₁ ∈ A, ∀ w₂ ∈ A,
      C.E2 U U' (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) ≤ B w₁ w₂ := by
    intro w₁ hw₁ w₂ hw₂
    have t0 : 0 ≤ (1 + 25 * x) * e w₁ * e w₂ := by have := he0 w₁; have := he0 w₂; positivity
    have t1 := PolyCtx.iv_nonneg (w₂ ∈ ({w₁} : Finset (ℤ × ℤ))) (he0 w₁)
    have t2 := PolyCtx.iv_nonneg (w₁ ∈ Eq) (he0 w₂)
    have t3 := PolyCtx.iv_nonneg (w₂ ∈ Eq) (he0 w₁)
    have t4 := PolyCtx.iv_nonneg (w₁ ∈ C.P.classA D.anc A w₂) (he0 w₂)
    have t5 := PolyCtx.iv_nonneg (w₁ ∈ C.P.classB D.anc A w₂)
      (mul_nonneg (mul_nonneg hL8 (C.νν_nonneg D w₁)) (he0 w₂))
    have t6 := PolyCtx.iv_nonneg (w₁ ∈ C.P.classB D.anc A w₂)
      (by positivity : 0 ≤ 100 * L13 C.P.N (-5))
    have hle1 : C.E2 U U' (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) ≤ e w₁ :=
      C.E2_mono fun cS _ cO _ => mul_le_of_le_one_right (hX0 w₁ cS cO) (hX1 w₂ hw₂ cS cO)
    have hle2 : C.E2 U U' (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) ≤ e w₂ :=
      C.E2_mono fun cS _ cO _ => mul_le_of_le_one_left (hX0 w₂ cS cO) (hX1 w₁ hw₁ cS cO)
    simp only [hB]
    by_cases h12 : w₂ ∈ ({w₁} : Finset (ℤ × ℤ))
    · rw [PolyCtx.iv_of h12]; linarith only [hle1, t0, t2, t3, t4, t5, t6]
    by_cases h1 : w₁ ∈ Eq
    · rw [PolyCtx.iv_of h1]; linarith only [hle2, t0, t1, t3, t4, t5, t6]
    by_cases h2 : w₂ ∈ Eq
    · rw [PolyCtx.iv_of h2]; linarith only [hle1, t0, t1, t2, t4, t5, t6]
    have hne : w₁ ≠ w₂ := fun h => h12 (by rw [h, Finset.mem_singleton])
    by_cases had : C.P.APAdmissible D.anc w₁ w₂
    · have := hadm' lap w₁ (Finset.mem_sdiff.2 ⟨hw₁, h1⟩) w₂ (Finset.mem_sdiff.2 ⟨hw₂, h2⟩) had
      linarith only [this, t1, t2, t3, t4, t5, t6]
    unfold Params.APAdmissible at had
    by_cases hdet : (C.P.Efun D.anc.q : ℝ) ^ 2 / Mpair C.P.N ≤
        (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs
    · have hf : ∃ f ∈ C.P.Sbad, f ∣ Params.mAP D.anc w₁ w₂ := by
        by_contra hf; push Not at hf; exact had ⟨hne, hdet, hf⟩
      have hmem : w₁ ∈ C.P.classA D.anc A w₂ := by
        unfold Params.classA
        exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, hw₁⟩, hf⟩
      rw [PolyCtx.iv_of hmem]; linarith only [hle2, t0, t1, t2, t3, t5, t6]
    · have hmem : w₁ ∈ C.P.classB D.anc A w₂ := by
        unfold Params.classB
        exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, hw₁⟩, not_le.1 hdet⟩
      rw [PolyCtx.iv_of hmem, PolyCtx.iv_of hmem]
      have := hclose C rfl D A hset lap w₂ hw₂ w₁ hmem
      linarith only [this, t0, t1, t2, t3, t4]
  -- counting facts
  set A0 := C.P.latBoxPrim D.anc.q D.anc.rq
  set K10 := (log (C.P.N : ℝ)) ^ 10
  have hAA0 : A ⊆ A0 := C.A_subset_latBoxPrim hA
  have hA0pos : (0 : ℝ) < A0.card := by
    have : A0.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have : C.μnode D = 0 := by unfold PolyCtx.μnode; rw [show D.q = D.anc.q from rfl,
        show D.rq = D.anc.rq from rfl]; simp only [A0] at h; rw [h, Finset.sum_empty]
      linarith only [this, hμpos]
    exact_mod_cast this.card_pos
  have hνmax : ∀ w ∈ A, C.νν D w ≤ K10 * C.μnode D / A0.card := by
    intro w hw
    rw [le_div_iff₀ hA0pos]
    have h := Finset.sum_le_sum fun w' (hw' : w' ∈ A0) => hcmp w (hAA0 hw) w' hw'
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
    have : C.μnode D = ∑ w' ∈ A0, C.νν D w' := rfl
    rw [this]; linarith only [h]
  have hcardA : (A.card : ℝ) ≤ A0.card := by exact_mod_cast Finset.card_le_card hAA0
  have hEq1 : ((A ∩ Eq).card : ℝ) ≤ 1 := by
    have := Finset.card_le_card (Finset.inter_subset_right : A ∩ Eq ⊆ Eq)
    exact_mod_cast this.trans hEqc
  have hclean := hA.2.2.2.2
  have hcA : ∀ w₂ ∈ A, ((A ∩ C.P.classA D.anc A w₂).card : ℝ) ≤ L13 C.P.N 1.50 := by
    intro w₂ hw₂
    refine le_trans ?_ (hclean w₂ hw₂).1
    have : A ∩ C.P.classA D.anc A w₂ ⊆ (A.erase w₂).filter
        fun w₁ => ∃ f ∈ C.P.Sbad, f ∣ Params.mAP D.anc w₁ w₂ := by
      intro w hw
      have := (Finset.mem_inter.1 hw).2
      unfold Params.classA at this
      exact Finset.mem_filter.2 (Finset.mem_filter.1 this)
    exact_mod_cast Finset.card_le_card this
  have hcB : ∀ w₂ ∈ A, ((A ∩ C.P.classB D.anc A w₂).card : ℝ) ≤ L13 C.P.N (-0.14) * A.card := by
    intro w₂ hw₂
    refine le_trans ?_ (hclean w₂ hw₂).2
    have : A ∩ C.P.classB D.anc A w₂ ⊆ (A.erase w₂).filter
        fun w₁ => ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs : ℝ) <
          (C.P.Efun D.anc.q : ℝ) ^ 2 / Mpair C.P.N := by
      intro w hw
      have := (Finset.mem_inter.1 hw).2
      unfold Params.classB at this
      exact Finset.mem_filter.2 (Finset.mem_filter.1 this)
    exact_mod_cast Finset.card_le_card this
  -- the six sums
  have hm0 : 0 ≤ m := by linarith only [hm_lo, hμpos]
  have s0 : ∑ w₁ ∈ A, ∑ w₂ ∈ A, (1 + 25 * x) * e w₁ * e w₂ = (1 + 25 * x) * m ^ 2 := by
    rw [hm_eq, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w₂ _ => by ring
  have s1 : ∑ w₁ ∈ A, ∑ w₂ ∈ A, PolyCtx.iv (w₂ ∈ ({w₁} : Finset (ℤ × ℤ))) (e w₁) ≤ m := by
    rw [hm_eq]
    refine Finset.sum_le_sum fun w₁ _ => ?_
    rw [PolyCtx.sum_iv_mem]
    have : ((A ∩ {w₁}).card : ℝ) ≤ 1 := by
      have := Finset.card_le_card (Finset.inter_subset_right : A ∩ {w₁} ⊆ {w₁})
      rw [Finset.card_singleton] at this; exact_mod_cast this
    nlinarith only [mul_nonneg (sub_nonneg.2 this) (he0 w₁)]
  have s2 : ∑ w₁ ∈ A, ∑ w₂ ∈ A, PolyCtx.iv (w₁ ∈ Eq) (e w₂) ≤ m := by
    rw [Finset.sum_comm, hm_eq]
    refine Finset.sum_le_sum fun w₂ _ => ?_
    rw [PolyCtx.sum_iv_mem]; nlinarith only [mul_nonneg (sub_nonneg.2 hEq1) (he0 w₂)]
  have s3 : ∑ w₁ ∈ A, ∑ w₂ ∈ A, PolyCtx.iv (w₂ ∈ Eq) (e w₁) ≤ m := by
    rw [hm_eq]
    refine Finset.sum_le_sum fun w₁ _ => ?_
    rw [PolyCtx.sum_iv_mem]; nlinarith only [mul_nonneg (sub_nonneg.2 hEq1) (he0 w₁)]
  have s4 : ∑ w₁ ∈ A, ∑ w₂ ∈ A, PolyCtx.iv (w₁ ∈ C.P.classA D.anc A w₂) (e w₂) ≤
      L13 C.P.N 1.50 * m := by
    rw [Finset.sum_comm, hm_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun w₂ hw₂ => ?_
    rw [PolyCtx.sum_iv_mem]
    exact mul_le_mul_of_nonneg_right (hcA w₂ hw₂) (he0 w₂)
  have s5 : ∑ w₁ ∈ A, ∑ w₂ ∈ A,
      PolyCtx.iv (w₁ ∈ C.P.classB D.anc A w₂) (L8 * C.νν D w₁ * e w₂) ≤
      L13 C.P.N (-0.06) * K10 * C.μnode D * m := by
    rw [Finset.sum_comm, hm_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun w₂ hw₂ => ?_
    have hK : 0 ≤ K10 * C.μnode D / A0.card := by
      have h1 := C.νν_nonneg D w₂; have h2 := hνmax w₂ hw₂; linarith only [h1, h2]
    calc ∑ w₁ ∈ A, PolyCtx.iv (w₁ ∈ C.P.classB D.anc A w₂) (L8 * C.νν D w₁ * e w₂)
        ≤ ∑ w₁ ∈ A, PolyCtx.iv (w₁ ∈ C.P.classB D.anc A w₂)
            (L8 * (K10 * C.μnode D / A0.card) * e w₂) := by
          refine Finset.sum_le_sum fun w₁ hw₁ => ?_
          by_cases h : w₁ ∈ C.P.classB D.anc A w₂
          · rw [PolyCtx.iv_of h, PolyCtx.iv_of h]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hνmax w₁ hw₁) hL8)
              (he0 w₂)
          · unfold PolyCtx.iv; simp [h]
      _ = (A ∩ C.P.classB D.anc A w₂).card * (L8 * (K10 * C.μnode D / A0.card) * e w₂) :=
          PolyCtx.sum_iv_mem _ _ _
      _ ≤ (L13 C.P.N (-0.14) * A.card) * (L8 * (K10 * C.μnode D / A0.card) * e w₂) :=
          mul_le_mul_of_nonneg_right (hcB w₂ hw₂)
            (mul_nonneg (mul_nonneg hL8 hK) (he0 w₂))
      _ ≤ (L13 C.P.N (-0.14) * A0.card) * (L8 * (K10 * C.μnode D / A0.card) * e w₂) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg hL8 hK) (he0 w₂))
          exact mul_le_mul_of_nonneg_left hcardA (exp_pos _).le
      _ = L13 C.P.N (-0.06) * K10 * C.μnode D * e w₂ := by
          have h06 : L13 C.P.N (-0.06) = L13 C.P.N (-0.14) * L8 := by
            rw [L13_mul]; congr 1; norm_num
          rw [h06]; exact PolyCtx.cancel_aux hA0pos.ne'
  have s6 : ∑ w₁ ∈ A, ∑ w₂ ∈ A, PolyCtx.iv (w₁ ∈ C.P.classB D.anc A w₂)
      (100 * L13 C.P.N (-5)) ≤ 100 * L13 C.P.N (-1.12) * C.μnode D ^ 2 := by
    rw [Finset.sum_comm]
    have hε0 : 0 ≤ 100 * L13 C.P.N (-5) := mul_nonneg (by norm_num) hε5
    calc _ ≤ ∑ _w₂ ∈ A, (A.card : ℝ) * (100 * L13 C.P.N (-5)) := by
          refine Finset.sum_le_sum fun w₂ _ => ?_
          rw [PolyCtx.sum_iv_mem]
          have : ((A ∩ C.P.classB D.anc A w₂).card : ℝ) ≤ A.card := by
            exact_mod_cast Finset.card_le_card Finset.inter_subset_left
          exact mul_le_mul_of_nonneg_right this hε0
      _ = (A.card : ℝ) ^ 2 * (100 * L13 C.P.N (-5)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (C.μnode D * L13 C.P.N 1.94) ^ 2 * (100 * L13 C.P.N (-5)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hAcard 2) hε0
      _ = 100 * L13 C.P.N (-1.12) * C.μnode D ^ 2 := by
          have h3 : L13 C.P.N 1.94 * L13 C.P.N 1.94 * L13 C.P.N (-5) = L13 C.P.N (-1.12) := by
            rw [L13_mul, L13_mul]; norm_num
          rw [← h3]; ring
  -- variance bound
  have hsumB : ∑ w₁ ∈ A, ∑ w₂ ∈ A, B w₁ w₂ ≤ (1 + 25 * x) * m ^ 2 + 3 * m +
      L13 C.P.N 1.50 * m + L13 C.P.N (-0.06) * K10 * C.μnode D * m +
      100 * L13 C.P.N (-1.12) * C.μnode D ^ 2 := by
    simp only [hB, Finset.sum_add_distrib]
    linarith only [s0, s1, s2, s3, s4, s5, s6]
  have hE2 : C.E2 U U' (fun cS cO => C.Zclean D A cS cO ^ 2) ≤ ∑ w₁ ∈ A, ∑ w₂ ∈ A, B w₁ w₂ := by
    rw [hZ2]
    exact Finset.sum_le_sum fun w₁ hw₁ => Finset.sum_le_sum fun w₂ hw₂ => hpair w₁ hw₁ w₂ hw₂
  set L15 := L13 C.P.N 1.50
  set L06 := L13 C.P.N (-0.06)
  have hL15 : 0 ≤ L15 := (exp_pos _).le
  have hL06 : 0 ≤ L06 := (exp_pos _).le
  have hK10 : 0 ≤ K10 := by
    have : (0 : ℝ) ≤ log (C.P.N : ℝ) := log_natCast_nonneg _
    positivity
  set μ := C.μnode D
  set V := 100 * x * μ ^ 2 + 2 * (3 + L15) * μ + 2 * (L06 * K10) * μ ^ 2 +
    100 * L13 C.P.N (-1.12) * μ ^ 2 with hV
  have hvar : C.E2 U U' (fun cS cO => C.Zclean D A cS cO ^ 2) - m ^ 2 ≤ V := by
    have h1 : 25 * x * m ^ 2 ≤ 100 * x * μ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hm_up 2)
        (by positivity : 0 ≤ 25 * x)
      have : (2 * μ) ^ 2 = 4 * μ ^ 2 := by ring
      rw [this] at h; linarith only [h]
    have h2 := mul_le_mul_of_nonneg_left hm_up (by positivity : 0 ≤ 3 + L15)
    have h3 := mul_le_mul_of_nonneg_left hm_up (by positivity : 0 ≤ L06 * K10 * μ)
    have e3 : L06 * K10 * μ * (2 * μ) = 2 * (L06 * K10) * μ ^ 2 := by ring
    have e2 : (3 + L15) * (2 * μ) = 2 * (3 + L15) * μ := by ring
    rw [e3] at h3; rw [e2] at h2
    have e1 : (1 + 25 * x) * m ^ 2 + 3 * m + L15 * m + L06 * K10 * μ * m +
        100 * L13 C.P.N (-1.12) * μ ^ 2 - m ^ 2 =
        25 * x * m ^ 2 + (3 + L15) * m + L06 * K10 * μ * m + 100 * L13 C.P.N (-1.12) * μ ^ 2 := by
      ring
    linarith only [hE2, hsumB, e1, h1, h2, h3, hV]
  have hL112 : 0 ≤ L13 C.P.N (-1.12) := (exp_pos _).le
  have hV0 : 0 ≤ V := by positivity
  have hμ3 : 0 < μ / 3 := div_pos hμpos (by norm_num)
  have ht2 : (μ / 3) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hμ3.le ht 2
  calc _ ≤ V / t ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg t)
    _ ≤ V / (μ / 3) ^ 2 := div_le_div_of_nonneg_left hV0 (pow_pos hμ3 2) ht2
    _ = 900 * x + 18 * ((3 + L15) / μ) + 18 * (L06 * K10) + 900 * L13 C.P.N (-1.12) := by
        rw [hV]; field_simp; ring
    _ ≤ 900 * x + 18 * ((3 + L15) * L13 C.P.N (-2.04)) + 18 * (L06 * K10) +
        900 * L13 C.P.N (-1.12) := by
        have : (3 + L15) / μ ≤ (3 + L15) * L13 C.P.N (-2.04) := by
          rw [div_le_iff₀ hμpos]
          have h1 : L13 C.P.N (-2.04) * L13 C.P.N 2.04 = 1 := by
            rw [L13_mul]; unfold L13; norm_num
          have : 1 ≤ L13 C.P.N (-2.04) * μ := by
            rw [← h1]; exact mul_le_mul_of_nonneg_left hμ (exp_pos _).le
          have h3 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 3 + L15)
          nlinarith only [h3]
        linarith only [this]
    _ = 900 * x + 18 * ((3 + L15) * L13 C.P.N (-2.04) + L06 * K10) +
        900 * L13 C.P.N (-1.12) := by ring
    _ ≤ _ := m2


end IntegerFactorization
