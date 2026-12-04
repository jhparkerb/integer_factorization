module

public import IntegerFactorization.Sec3.LLTGauss

@[expose] public section

/-!
# Local limit bound (PDF p. 20): bounds on the characteristic function of a finite law

Taylor bound near `0`, the Gaussian-type decay `|φ(t)| ≤ e^{-(3/10) σ² t²}` on `|t| ≤ 1`, the gap
`|φ(t)| ≤ 1 − γ/2` on `1 ≤ |t| ≤ T`, and the power comparison `|a^m − b^m| ≤ m r^{m−1} |a − b|`.
-/

namespace IntegerFactorization

open Real MeasureTheory

theorem norm_lawPhi_le_one {A : Finset ℕ} {w X : ℕ → ℝ} (hw0 : ∀ p ∈ A, 0 ≤ w p)
    (hw1 : ∑ p ∈ A, w p = 1) (t : ℝ) : ‖lawPhi A w X t‖ ≤ 1 := by
  unfold lawPhi
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ A, ‖(w p : ℂ) * Complex.exp (Complex.I * ((t * X p : ℝ) : ℂ))‖
      = ∑ p ∈ A, w p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (hw0 p hp)]
    _ = 1 := hw1
    _ ≤ 1 := le_rfl

theorem exp_taylor3 {y : ℝ} (hy : |y| ≤ 1) :
    ‖Complex.exp (Complex.I * (y : ℂ)) - (1 + Complex.I * (y : ℂ) - ((y ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      2 / 9 * |y| ^ 3 := by
  have hx : ‖Complex.I * (y : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hy
  have h := Complex.exp_bound hx (n := 3) (by norm_num)
  have e : ∑ m ∈ Finset.range 3, (Complex.I * (y : ℂ)) ^ m / (m.factorial : ℂ) =
      1 + Complex.I * (y : ℂ) - ((y ^ 2 / 2 : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ, Nat.factorial, mul_pow]
    push_cast; ring_nf
  rw [e, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  norm_num [Nat.factorial]; ring


theorem phi_taylor {A : Finset ℕ} {w X : ℕ → ℝ} (hw0 : ∀ p ∈ A, 0 ≤ w p)
    (hw1 : ∑ p ∈ A, w p = 1) (hX : ∀ p ∈ A, |X p| ≤ log 2) (hm : ∑ p ∈ A, w p * X p = 0)
    {t : ℝ} (ht : |t| ≤ 1) :
    ‖lawPhi A w X t - (((1 - (∑ p ∈ A, w p * X p ^ 2) * t ^ 2 / 2 : ℝ)) : ℂ)‖ ≤
      1 / 4 * log 2 * (∑ p ∈ A, w p * X p ^ 2) * |t| ^ 3 := by
  have hl2 : log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hl20 : 0 < log 2 := Real.log_pos (by norm_num)
  have hy : ∀ p ∈ A, |t * X p| ≤ 1 := fun p hp => by
    rw [abs_mul]
    calc |t| * |X p| ≤ 1 * log 2 := mul_le_mul ht (hX p hp) (abs_nonneg _) zero_le_one
      _ ≤ 1 := by linarith
  have hmain : lawPhi A w X t - (((1 - (∑ p ∈ A, w p * X p ^ 2) * t ^ 2 / 2 : ℝ)) : ℂ) =
      ∑ p ∈ A, (w p : ℂ) * (Complex.exp (Complex.I * ((t * X p : ℝ) : ℂ)) -
        (1 + Complex.I * ((t * X p : ℝ) : ℂ) - (((t * X p) ^ 2 / 2 : ℝ) : ℂ))) := by
    have e1 : ∑ p ∈ A, (w p : ℂ) * (1 + Complex.I * ((t * X p : ℝ) : ℂ) -
        (((t * X p) ^ 2 / 2 : ℝ) : ℂ)) =
        (((1 - (∑ p ∈ A, w p * X p ^ 2) * t ^ 2 / 2 : ℝ)) : ℂ) := by
      have h1 : ∑ p ∈ A, (w p : ℂ) = 1 := by exact_mod_cast hw1
      have h2 : ∑ p ∈ A, (w p : ℂ) * (X p : ℂ) = 0 := by exact_mod_cast hm
      push_cast
      have : ∀ p ∈ A, (w p : ℂ) * (1 + Complex.I * ((t : ℂ) * X p) - ((t : ℂ) * X p) ^ 2 / 2) =
          (w p : ℂ) + Complex.I * t * ((w p : ℂ) * (X p : ℂ)) -
            (t : ℂ) ^ 2 / 2 * ((w p : ℂ) * (X p : ℂ) ^ 2) := fun p _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1,
        ← Finset.mul_sum, h2, ← Finset.mul_sum]
      ring
    rw [← e1, lawPhi, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hmain]
  refine (norm_sum_le _ _).trans ?_
  have hpt : ∀ p ∈ A, ‖(w p : ℂ) * (Complex.exp (Complex.I * ((t * X p : ℝ) : ℂ)) -
        (1 + Complex.I * ((t * X p : ℝ) : ℂ) - (((t * X p) ^ 2 / 2 : ℝ) : ℂ)))‖ ≤
      w p * (1 / 4 * log 2 * |t| ^ 3 * X p ^ 2) := by
    intro p hp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 p hp)]
    refine mul_le_mul_of_nonneg_left ?_ (hw0 p hp)
    refine (exp_taylor3 (hy p hp)).trans ?_
    have hxp := hX p hp
    have : |t * X p| ^ 3 = |t| ^ 3 * |X p| * X p ^ 2 := by
      rw [abs_mul, mul_pow, pow_succ |X p| 2, sq_abs]; ring
    rw [this]
    have h3 : 0 ≤ |t| ^ 3 * X p ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hxp h3, abs_nonneg (X p)]
  refine le_trans (Finset.sum_le_sum hpt) (le_of_eq ?_)
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring


theorem var_nonneg_le {A : Finset ℕ} {w X : ℕ → ℝ} (hw0 : ∀ p ∈ A, 0 ≤ w p)
    (hw1 : ∑ p ∈ A, w p = 1) (hX : ∀ p ∈ A, |X p| ≤ log 2) :
    0 ≤ ∑ p ∈ A, w p * X p ^ 2 ∧ ∑ p ∈ A, w p * X p ^ 2 ≤ log 2 ^ 2 := by
  constructor
  · exact Finset.sum_nonneg fun p hp => mul_nonneg (hw0 p hp) (sq_nonneg _)
  · calc ∑ p ∈ A, w p * X p ^ 2 ≤ ∑ p ∈ A, w p * log 2 ^ 2 := by
          refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hw0 p hp)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hX p hp) 2
      _ = log 2 ^ 2 := by rw [← Finset.sum_mul, hw1, one_mul]

theorem phi_small {A : Finset ℕ} {w X : ℕ → ℝ} (hw0 : ∀ p ∈ A, 0 ≤ w p)
    (hw1 : ∑ p ∈ A, w p = 1) (hX : ∀ p ∈ A, |X p| ≤ log 2) (hm : ∑ p ∈ A, w p * X p = 0)
    {t : ℝ} (ht : |t| ≤ 1) :
    ‖lawPhi A w X t‖ ≤ exp (-(3 / 10) * (∑ p ∈ A, w p * X p ^ 2) * t ^ 2) := by
  have hl2 : log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hl20 : 0 < log 2 := Real.log_pos (by norm_num)
  obtain ⟨hv0, hv1⟩ := var_nonneg_le hw0 hw1 hX
  set σ2 := ∑ p ∈ A, w p * X p ^ 2 with hσ
  have h1 := phi_taylor hw0 hw1 hX hm ht
  have ht2 : t ^ 2 ≤ 1 := by
    have := abs_nonneg t
    nlinarith [sq_abs t]
  have ht3 : |t| ^ 3 ≤ t ^ 2 := by
    have : |t| ^ 3 = t ^ 2 * |t| := by rw [pow_succ, sq_abs]
    rw [this]; nlinarith [sq_nonneg t, abs_nonneg t]
  have hpos : 0 ≤ 1 - σ2 * t ^ 2 / 2 := by nlinarith [mul_nonneg hv0 (sq_nonneg t)]
  have h2 : ‖lawPhi A w X t‖ ≤ 1 - σ2 * t ^ 2 / 2 + 1 / 4 * log 2 * σ2 * |t| ^ 3 := by
    have hn : ‖(((1 - σ2 * t ^ 2 / 2 : ℝ)) : ℂ)‖ = 1 - σ2 * t ^ 2 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    have := norm_le_insert' (lawPhi A w X t) (((1 - σ2 * t ^ 2 / 2 : ℝ)) : ℂ)
    linarith
  have h3 : 1 / 4 * log 2 * σ2 * |t| ^ 3 ≤ 7 / 40 * σ2 * t ^ 2 := by
    have : 1 / 4 * log 2 * σ2 * |t| ^ 3 ≤ 1 / 4 * (7 / 10) * σ2 * t ^ 2 := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hl2 (by norm_num : (0 : ℝ) ≤ 1 / 4)) ht3
        (by positivity) (by norm_num)
      nlinarith [mul_nonneg hv0 (sq_nonneg t), this]
    linarith
  have h4 : 1 - σ2 * t ^ 2 / 2 + 1 / 4 * log 2 * σ2 * |t| ^ 3 ≤ exp (-(3 / 10) * σ2 * t ^ 2) := by
    have := Real.add_one_le_exp (-(3 / 10) * σ2 * t ^ 2)
    nlinarith [mul_nonneg hv0 (sq_nonneg t)]
  linarith


theorem pow_sub_pow_norm_le {a b : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (m : ℕ) :
    ‖a ^ (m + 1) - b ^ (m + 1)‖ ≤ (m + 1) * r ^ m * ‖a - b‖ := by
  have hr : 0 ≤ r := le_trans (norm_nonneg _) ha
  induction m with
  | zero => simp
  | succ m ih =>
    have e : a ^ (m + 1 + 1) - b ^ (m + 1 + 1) =
        a * (a ^ (m + 1) - b ^ (m + 1)) + (a - b) * b ^ (m + 1) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖a‖ * ‖a ^ (m + 1) - b ^ (m + 1)‖ ≤ r * ((m + 1) * r ^ m * ‖a - b‖) :=
      mul_le_mul ha ih (norm_nonneg _) hr
    have h2 : ‖a - b‖ * ‖b‖ ^ (m + 1) ≤ ‖a - b‖ * r ^ (m + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb _) (norm_nonneg _)
    push_cast
    have e2 : r * ((m + 1) * r ^ m * ‖a - b‖) = (m + 1) * r ^ (m + 1) * ‖a - b‖ := by ring
    have e3 : ((m : ℝ) + 1 + 1) * r ^ (m + 1) * ‖a - b‖ =
        (m + 1) * r ^ (m + 1) * ‖a - b‖ + ‖a - b‖ * r ^ (m + 1) := by ring
    linarith [h1, h2, e2, e3]

theorem sinc_gap : ∃ γ : ℝ, 0 < γ ∧ ∀ x : ℝ, κ0 ≤ |x| → |Real.sinc x| ≤ 1 - γ := by
  have hk := kappa_pos
  have hk1 := kappa_le
  set q : ℝ := 1 / √(κ0 ^ 2 / 4 + 1) with hq
  have hs1 : 1 < √(κ0 ^ 2 / 4 + 1) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hq1 : q < 1 := by
    rw [hq, div_lt_one (by linarith)]; exact hs1
  refine ⟨min (1 - q) (1 / 2), lt_min (by linarith) (by norm_num), fun x hx => ?_⟩
  have hγ1 : min (1 - q) (1 / 2) ≤ 1 - q := min_le_left _ _
  have hγ2 : min (1 - q) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hx0 : x ≠ 0 := by
    intro h; rw [h, abs_zero] at hx; linarith
  by_cases hx3 : 3 ≤ |x|
  · rw [Real.sinc_of_ne_zero hx0, abs_div]
    have h1 : |Real.sin x| / |x| ≤ 1 / |x| :=
      div_le_div_of_nonneg_right (Real.abs_sin_le_one x) (abs_nonneg _)
    have h2 : 1 / |x| ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hx3
    linarith
  · rw [not_le] at hx3
    have hy : Real.sinc x = Real.sinc |x| := by
      rcases abs_choice x with h | h
      · rw [h]
      · rw [h, Real.sinc_neg]
    rw [hy]
    set y := |x| with hydef
    have hy0 : 0 < y := lt_of_lt_of_le hk hx
    have hpi := Real.pi_gt_three
    have hsp : 0 ≤ Real.sinc y := (Real.sinc_pos (by rw [abs_of_pos hy0]; linarith)).le
    rw [abs_of_nonneg hsp]
    have hsy : Real.sinc y = Real.sinc (y / 2) * Real.cos (y / 2) := by
      rw [Real.sinc_of_ne_zero hy0.ne', Real.sinc_of_ne_zero (by positivity)]
      have : Real.sin y = 2 * Real.sin (y / 2) * Real.cos (y / 2) := by
        rw [← Real.sin_two_mul]; congr 1; ring
      rw [this]; field_simp
    have hcos0 : 0 ≤ Real.cos (y / 2) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have hcos1 : Real.cos (y / 2) ≤ 1 / √((y / 2) ^ 2 + 1) :=
      Real.cos_le_one_div_sqrt_sq_add_one (by linarith) (by linarith)
    have hmono : 1 / √((y / 2) ^ 2 + 1) ≤ q := by
      rw [hq]
      apply one_div_le_one_div_of_le (by positivity)
      apply Real.sqrt_le_sqrt
      nlinarith
    have : Real.sinc y ≤ Real.cos (y / 2) := by
      rw [hsy]
      exact mul_le_of_le_one_left hcos0 (Real.sinc_le_one _)
    linarith


theorem continuous_lawPhi (A : Finset ℕ) (w X : ℕ → ℝ) : Continuous (lawPhi A w X) := by
  unfold lawPhi
  fun_prop

theorem phi_gap : ∃ γ : ℝ, 0 < γ ∧ ∀ {C L : ℝ} {φ : ℝ → ℂ},
    (∀ t, ‖φ t - ((Real.sinc (κ0 * t) : ℝ) : ℂ)‖ ≤ C * (1 + |t|) / L) →
    ∀ t : ℝ, 1 ≤ |t| → C * (1 + |t|) / L ≤ γ / 2 → ‖φ t‖ ≤ 1 - γ / 2 := by
  obtain ⟨γ, hγ, hs⟩ := sinc_gap
  refine ⟨γ, hγ, fun {C L φ} h t ht hC => ?_⟩
  have h1 := h t
  have h2 : |Real.sinc (κ0 * t)| ≤ 1 - γ := by
    apply hs
    rw [abs_mul, abs_of_pos kappa_pos]
    have := kappa_pos; have := kappa_le
    nlinarith
  have h3 : ‖φ t‖ ≤ ‖((Real.sinc (κ0 * t) : ℝ) : ℂ)‖ + ‖φ t - ((Real.sinc (κ0 * t) : ℝ) : ℂ)‖ :=
    norm_le_norm_add_norm_sub' _ _
  rw [Complex.norm_real, Real.norm_eq_abs] at h3
  linarith


theorem exp_neg_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |exp (-x) - (1 - x)| ≤ 3 / 4 * x ^ 2 := by
  have h := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_nonneg hx0]; exact hx1) (n := 2)
    (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one,
    zero_add, mul_one, Nat.cast_one, pow_zero, pow_one, Nat.cast_ofNat] at h
  rw [abs_neg, abs_of_nonneg hx0] at h
  have e : exp (-x) - (1 - x) = exp (-x) - (1 / 1 + -x / 1) := by ring
  rw [e]
  refine h.trans (le_of_eq ?_)
  norm_num [Nat.factorial]; ring

theorem phi_psi_close {A : Finset ℕ} {w X : ℕ → ℝ} (hw0 : ∀ p ∈ A, 0 ≤ w p)
    (hw1 : ∑ p ∈ A, w p = 1) (hX : ∀ p ∈ A, |X p| ≤ log 2) (hm : ∑ p ∈ A, w p * X p = 0)
    {t : ℝ} (ht : |t| ≤ 1) :
    ‖lawPhi A w X t - ((exp (-(∑ p ∈ A, w p * X p ^ 2) * t ^ 2 / 2) : ℝ) : ℂ)‖ ≤
      (1 / 4 * log 2 * (∑ p ∈ A, w p * X p ^ 2) + 3 / 16 * (∑ p ∈ A, w p * X p ^ 2) ^ 2) *
        |t| ^ 3 := by
  obtain ⟨hv0, hv1⟩ := var_nonneg_le hw0 hw1 hX
  have hl2 : log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  set σ2 := ∑ p ∈ A, w p * X p ^ 2 with hσ
  have h1 := phi_taylor hw0 hw1 hX hm ht
  have ht2 : t ^ 2 ≤ 1 := by
    have := abs_nonneg t
    nlinarith [sq_abs t]
  have hl20 : 0 < log 2 := Real.log_pos (by norm_num)
  have hσ1 : σ2 ≤ 1 := by nlinarith
  have hx1 : σ2 * t ^ 2 / 2 ≤ 1 := by nlinarith [sq_nonneg t, mul_nonneg hv0 (sq_nonneg t)]
  have h2 := exp_neg_sub_one_le (x := σ2 * t ^ 2 / 2) (by positivity) hx1
  have e : -σ2 * t ^ 2 / 2 = -(σ2 * t ^ 2 / 2) := by ring
  rw [e]
  have h3 : ‖(((1 - σ2 * t ^ 2 / 2 : ℝ)) : ℂ) - ((exp (-(σ2 * t ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
      3 / 4 * (σ2 * t ^ 2 / 2) ^ 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact h2
  have h4 : 3 / 4 * (σ2 * t ^ 2 / 2) ^ 2 ≤ 3 / 16 * σ2 ^ 2 * |t| ^ 3 := by
    have : t ^ 4 ≤ |t| ^ 3 := by
      have : t ^ 4 = |t| ^ 4 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ← sq_abs t]; ring
      rw [this]
      have := abs_nonneg t
      nlinarith [pow_nonneg this 3]
    nlinarith [sq_nonneg σ2]
  calc _ ≤ ‖lawPhi A w X t - (((1 - σ2 * t ^ 2 / 2 : ℝ)) : ℂ)‖ +
        ‖(((1 - σ2 * t ^ 2 / 2 : ℝ)) : ℂ) - ((exp (-(σ2 * t ^ 2 / 2)) : ℝ) : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by nlinarith [h1, h3, h4]


theorem phi_pow_approx {A : Finset ℕ} {w X : ℕ → ℝ} (hw0 : ∀ p ∈ A, 0 ≤ w p)
    (hw1 : ∑ p ∈ A, w p = 1) (hX : ∀ p ∈ A, |X p| ≤ log 2) (hm : ∑ p ∈ A, w p * X p = 0)
    {t : ℝ} (ht : |t| ≤ 1) (n : ℕ) :
    ‖lawPhi A w X t ^ (n + 1) -
        ((exp (-(∑ p ∈ A, w p * X p ^ 2) * t ^ 2 / 2) : ℝ) : ℂ) ^ (n + 1)‖ ≤
      (n + 1) * exp (-(3 / 10) * (∑ p ∈ A, w p * X p ^ 2) * n * t ^ 2) *
        ((1 / 4 * log 2 * (∑ p ∈ A, w p * X p ^ 2) + 3 / 16 * (∑ p ∈ A, w p * X p ^ 2) ^ 2) *
          |t| ^ 3) := by
  obtain ⟨hv0, hv1⟩ := var_nonneg_le hw0 hw1 hX
  set σ2 := ∑ p ∈ A, w p * X p ^ 2 with hσ
  have hr1 : ‖lawPhi A w X t‖ ≤ exp (-(3 / 10) * σ2 * t ^ 2) := phi_small hw0 hw1 hX hm ht
  have hr2 : ‖((exp (-σ2 * t ^ 2 / 2) : ℝ) : ℂ)‖ ≤ exp (-(3 / 10) * σ2 * t ^ 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg hv0 (sq_nonneg t)]
  have h := pow_sub_pow_norm_le hr1 hr2 n
  have h2 := phi_psi_close hw0 hw1 hX hm ht
  have hr : exp (-(3 / 10) * σ2 * t ^ 2) ^ n = exp (-(3 / 10) * σ2 * n * t ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hr] at h
  refine h.trans ?_
  have hn : (0 : ℝ) ≤ (n + 1) * exp (-(3 / 10) * σ2 * n * t ^ 2) := by positivity
  calc _ ≤ ((n : ℝ) + 1) * exp (-(3 / 10) * σ2 * n * t ^ 2) *
        ((1 / 4 * log 2 * σ2 + 3 / 16 * σ2 ^ 2) * |t| ^ 3) :=
        mul_le_mul_of_nonneg_left h2 hn
    _ = _ := rfl

end IntegerFactorization
