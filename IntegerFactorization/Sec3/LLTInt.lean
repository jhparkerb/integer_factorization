module

public import IntegerFactorization.Sec3.LLTPhi

@[expose] public section

/-!
# Local limit bound (PDF p. 20): the three ranges for the Fourier integral

`J(s, c) = ∫ e^{-s²t²/2} e^{-itc} φ(t)^m dt`. The upper bound uses `|t| ≤ 1` (Gaussian decay of
`φ`), `1 ≤ |t| ≤ T` (the gap `|φ| ≤ 1 − γ/2`), `|t| > T` (Gaussian decay of the kernel).
-/

namespace IntegerFactorization

open Real MeasureTheory

/-- The Fourier integral of the Gaussian window against `e^{-itc} φ(t)^m`. -/
noncomputable def Jint (A : Finset ℕ) (w X : ℕ → ℝ) (m : ℕ) (s c : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (-((s ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) *
    (Complex.exp (-(Complex.I * ((c * t : ℝ) : ℂ))) * (lawPhi A w X t) ^ m)

theorem norm_Jint_integrand (A : Finset ℕ) (w X : ℕ → ℝ) (m : ℕ) (s c t : ℝ) :
    ‖Complex.exp (-((s ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) *
      (Complex.exp (-(Complex.I * ((c * t : ℝ) : ℂ))) * (lawPhi A w X t) ^ m)‖ =
    exp (-(s ^ 2 / 2) * t ^ 2) * ‖lawPhi A w X t‖ ^ m := by
  rw [norm_mul, norm_mul, norm_pow]
  have h1 : ‖Complex.exp (-((s ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)‖ = exp (-(s ^ 2 / 2) * t ^ 2) := by
    have : (-((s ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) = ((-(s ^ 2 / 2) * t ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal]
  have h2 : ‖Complex.exp (-(Complex.I * ((c * t : ℝ) : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [h1, h2, one_mul]


theorem continuous_Jint_integrand (A : Finset ℕ) (w X : ℕ → ℝ) (m : ℕ) (s c : ℝ) :
    Continuous fun t : ℝ => Complex.exp (-((s ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) *
      (Complex.exp (-(Complex.I * ((c * t : ℝ) : ℂ))) * (lawPhi A w X t) ^ m) := by
  have := continuous_lawPhi A w X
  fun_prop

theorem integrable_H {a b d e1 e2 : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    Integrable fun t : ℝ => exp (-a * t ^ 2) + e1 * exp (-b * t ^ 2) + e2 * exp (-d * t ^ 2) :=
  ((integrable_exp_neg_mul_sq ha).add ((integrable_exp_neg_mul_sq hb).const_mul e1)).add
    ((integrable_exp_neg_mul_sq hd).const_mul e2)

theorem integral_H {a b d e1 e2 : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    ∫ t : ℝ, (exp (-a * t ^ 2) + e1 * exp (-b * t ^ 2) + e2 * exp (-d * t ^ 2)) =
      √(π / a) + e1 * √(π / b) + e2 * √(π / d) := by
  have i1 : Integrable fun t : ℝ => exp (-a * t ^ 2) := integrable_exp_neg_mul_sq ha
  have i2 : Integrable fun t : ℝ => e1 * exp (-b * t ^ 2) :=
    (integrable_exp_neg_mul_sq hb).const_mul e1
  have i3 : Integrable fun t : ℝ => e2 * exp (-d * t ^ 2) :=
    (integrable_exp_neg_mul_sq hd).const_mul e2
  have i12 : Integrable fun t : ℝ => exp (-a * t ^ 2) + e1 * exp (-b * t ^ 2) := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_gaussian, integral_gaussian, integral_gaussian]

/-- Upper bound for the Fourier integral by the three ranges. -/
theorem J_upper {A : Finset ℕ} {w X : ℕ → ℝ} (hw0 : ∀ p ∈ A, 0 ≤ w p)
    (hw1 : ∑ p ∈ A, w p = 1) (hX : ∀ p ∈ A, |X p| ≤ log 2) (hm : ∑ p ∈ A, w p * X p = 0)
    (hσ : 0 < ∑ p ∈ A, w p * X p ^ 2) {s c T γ : ℝ} {m : ℕ} (hs : 0 < s) (_hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hT : 1 ≤ T)
    (hgap : ∀ t : ℝ, 1 ≤ |t| → |t| ≤ T → ‖lawPhi A w X t‖ ≤ 1 - γ / 2) (hm1 : 1 ≤ m) :
    ‖Jint A w X m s c‖ ≤ √(π / ((3 / 10) * (∑ p ∈ A, w p * X p ^ 2) * m)) +
      (1 - γ / 2) ^ m * √(π / (s ^ 2 / 2)) +
        exp (-(s ^ 2 / 2) * T ^ 2 / 2) * √(π / (s ^ 2 / 4)) := by
  set σ2 := ∑ p ∈ A, w p * X p ^ 2 with hσ2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hb : 0 < s ^ 2 / 2 := by positivity
  have ha : 0 < (3 / 10) * σ2 * m := by positivity
  have hb4 : 0 < s ^ 2 / 4 := by positivity
  have hHint := integrable_H (e1 := (1 - γ / 2) ^ m) (e2 := exp (-(s ^ 2 / 2) * T ^ 2 / 2))
    ha hb hb4
  have hbound : ∀ t : ℝ, ‖exp (-(s ^ 2 / 2) * t ^ 2) * ‖lawPhi A w X t‖ ^ m‖ ≤
      exp (-((3 / 10) * σ2 * m) * t ^ 2) + (1 - γ / 2) ^ m * exp (-(s ^ 2 / 2) * t ^ 2) +
        exp (-(s ^ 2 / 2) * T ^ 2 / 2) * exp (-(s ^ 2 / 4) * t ^ 2) := by
    intro t
    have hφ0 := norm_nonneg (lawPhi A w X t)
    have hE1 : 0 ≤ exp (-((3 / 10) * σ2 * m) * t ^ 2) := (exp_pos _).le
    have hE2 : 0 ≤ (1 - γ / 2) ^ m * exp (-(s ^ 2 / 2) * t ^ 2) :=
      mul_nonneg (pow_nonneg (by linarith) _) (exp_pos _).le
    have hE3 : 0 ≤ exp (-(s ^ 2 / 2) * T ^ 2 / 2) * exp (-(s ^ 2 / 4) * t ^ 2) :=
      mul_nonneg (exp_pos _).le (exp_pos _).le
    have hexp1 : exp (-(s ^ 2 / 2) * t ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg t, sq_nonneg s]
    rw [norm_of_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg hφ0 _))]
    by_cases h1 : |t| ≤ 1
    · have h := phi_small hw0 hw1 hX hm h1
      have h' : ‖lawPhi A w X t‖ ^ m ≤ exp (-((3 / 10) * σ2 * m) * t ^ 2) := by
        calc ‖lawPhi A w X t‖ ^ m ≤ (exp (-(3 / 10) * σ2 * t ^ 2)) ^ m :=
              pow_le_pow_left₀ hφ0 h m
          _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
      calc exp (-(s ^ 2 / 2) * t ^ 2) * ‖lawPhi A w X t‖ ^ m ≤ 1 * ‖lawPhi A w X t‖ ^ m :=
            mul_le_mul_of_nonneg_right hexp1 (pow_nonneg hφ0 _)
        _ ≤ _ := by linarith
    · rw [not_le] at h1
      by_cases h2 : |t| ≤ T
      · have h := hgap t h1.le h2
        have h' : ‖lawPhi A w X t‖ ^ m ≤ (1 - γ / 2) ^ m := pow_le_pow_left₀ hφ0 h m
        calc exp (-(s ^ 2 / 2) * t ^ 2) * ‖lawPhi A w X t‖ ^ m ≤
            exp (-(s ^ 2 / 2) * t ^ 2) * (1 - γ / 2) ^ m :=
              mul_le_mul_of_nonneg_left h' (exp_pos _).le
          _ ≤ _ := by nlinarith
      · rw [not_le] at h2
        have h' : ‖lawPhi A w X t‖ ^ m ≤ 1 :=
          pow_le_one₀ hφ0 (norm_lawPhi_le_one hw0 hw1 t)
        have h3 : exp (-(s ^ 2 / 2) * t ^ 2) ≤
            exp (-(s ^ 2 / 2) * T ^ 2 / 2) * exp (-(s ^ 2 / 4) * t ^ 2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.2
          have : T ^ 2 ≤ t ^ 2 := by
            have := abs_nonneg t
            nlinarith [sq_abs t]
          nlinarith [sq_nonneg s]
        calc exp (-(s ^ 2 / 2) * t ^ 2) * ‖lawPhi A w X t‖ ^ m ≤
            exp (-(s ^ 2 / 2) * t ^ 2) * 1 := mul_le_mul_of_nonneg_left h' (exp_pos _).le
          _ ≤ _ := by linarith
  have hFint : Integrable fun t : ℝ => ‖Complex.exp (-((s ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) *
      (Complex.exp (-(Complex.I * ((c * t : ℝ) : ℂ))) * (lawPhi A w X t) ^ m)‖ := by
    refine hHint.mono' (continuous_Jint_integrand A w X m s c).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_norm, norm_Jint_integrand]
    have := hbound t
    rwa [norm_of_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg (norm_nonneg _) _))] at this
  unfold Jint
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono hFint hHint fun t => ?_).trans (le_of_eq ?_)
  · rw [norm_Jint_integrand]
    have := hbound t
    rwa [norm_of_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg (norm_nonneg _) _))] at this
  · rw [integral_H ha hb hb4]


theorem u_exp_le (u : ℝ) (_hu : 0 ≤ u) :
    u * exp (-(u ^ 2 / 2)) ≤ 1 ∧ u ^ 3 * exp (-(u ^ 2 / 2)) ≤ 8 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := u ^ 2 / 2) (by positivity)
  have hpos := exp_pos (u ^ 2 / 2)
  have e : exp (-(u ^ 2 / 2)) = (exp (u ^ 2 / 2))⁻¹ := Real.exp_neg _
  rw [e]
  constructor
  · rw [mul_inv_le_iff₀ hpos]; nlinarith [sq_nonneg (u - 1)]
  · rw [mul_inv_le_iff₀ hpos]; nlinarith [mul_nonneg (sq_nonneg u) (sq_nonneg (u - 1)), sq_nonneg u]

theorem t_exp_le {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    |t| * exp (-(β * t ^ 2 / 2)) ≤ 1 / √β ∧
      |t| ^ 3 * exp (-(β * t ^ 2 / 2)) ≤ 8 / (β * √β) := by
  have hs : 0 < √β := Real.sqrt_pos.2 hβ
  have hss : √β ^ 2 = β := Real.sq_sqrt hβ.le
  obtain ⟨h1, h3⟩ := u_exp_le (√β * |t|) (by positivity)
  have e : (√β * |t|) ^ 2 / 2 = β * t ^ 2 / 2 := by
    rw [mul_pow, hss, sq_abs]
  rw [e] at h1 h3
  constructor
  · rw [le_div_iff₀ hs]; nlinarith
  · rw [le_div_iff₀ (by positivity)]
    have : (√β * |t|) ^ 3 = β * √β * |t| ^ 3 := by rw [mul_pow, pow_succ √β 2, hss]
    rw [this] at h3
    nlinarith


/-- `‖e^{-itc} φ(t)^{n+1} − e^{-σ²t²(n+1)/2}‖`. -/
noncomputable def Dq (A : Finset ℕ) (w X : ℕ → ℝ) (n : ℕ) (c t : ℝ) : ℝ :=
  ‖Complex.exp (-(Complex.I * ((c * t : ℝ) : ℂ))) * lawPhi A w X t ^ (n + 1) -
    ((exp (-(∑ p ∈ A, w p * X p ^ 2) * t ^ 2 / 2) : ℝ) : ℂ) ^ (n + 1)‖

theorem norm_cexp_neg_I (c t : ℝ) : ‖Complex.exp (-(Complex.I * ((c * t : ℝ) : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]; simp

theorem norm_psi_pow (σ2 t : ℝ) (n : ℕ) :
    ‖((exp (-σ2 * t ^ 2 / 2) : ℝ) : ℂ) ^ (n + 1)‖ = exp (-((n + 1) * σ2 * t ^ 2 / 2)) := by
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _), ← Real.exp_nat_mul]
  congr 1; push_cast; ring

theorem Dq_mid {A : Finset ℕ} {w X : ℕ → ℝ} (hw0 : ∀ p ∈ A, 0 ≤ w p)
    (hw1 : ∑ p ∈ A, w p = 1) (hX : ∀ p ∈ A, |X p| ≤ log 2) {c T γ : ℝ} {n : ℕ}
    (hgap : ∀ t : ℝ, 1 ≤ |t| → |t| ≤ T → ‖lawPhi A w X t‖ ≤ 1 - γ / 2) (t : ℝ)
    (h1 : 1 ≤ |t|) (h2 : |t| ≤ T) :
    Dq A w X n c t ≤ (1 - γ / 2) ^ (n + 1) + exp (-((n + 1) * (∑ p ∈ A, w p * X p ^ 2) / 2)) := by
  obtain ⟨hv0, -⟩ := var_nonneg_le hw0 hw1 hX
  unfold Dq
  set σ2 := ∑ p ∈ A, w p * X p ^ 2
  have hg := hgap t h1 h2
  have ht1 : 1 ≤ t ^ 2 := by
    have := pow_le_pow_left₀ zero_le_one h1 2
    rwa [sq_abs, one_pow] at this
  have hψ1 : exp (-((n + 1) * σ2 * t ^ 2 / 2)) ≤ exp (-((n + 1) * σ2 / 2)) := by
    apply Real.exp_le_exp.2
    have h0 : 0 ≤ ((n : ℝ) + 1) * σ2 := by positivity
    have := mul_le_mul_of_nonneg_left ht1 h0
    linarith
  have hphi : ‖lawPhi A w X t ^ (n + 1)‖ ≤ (1 - γ / 2) ^ (n + 1) := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hg _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_cexp_neg_I, one_mul, norm_psi_pow]
  linarith

theorem Dq_tail {A : Finset ℕ} {w X : ℕ → ℝ} (hw0 : ∀ p ∈ A, 0 ≤ w p)
    (hw1 : ∑ p ∈ A, w p = 1) (hX : ∀ p ∈ A, |X p| ≤ log 2) {c : ℝ} {n : ℕ} (t : ℝ) :
    Dq A w X n c t ≤ 2 := by
  obtain ⟨hv0, -⟩ := var_nonneg_le hw0 hw1 hX
  unfold Dq
  set σ2 := ∑ p ∈ A, w p * X p ^ 2
  have h3 : ‖lawPhi A w X t‖ ^ (n + 1) ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (norm_lawPhi_le_one hw0 hw1 t)
  have h4 : exp (-((n + 1) * σ2 * t ^ 2 / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ ((n : ℝ) + 1) * σ2 * t ^ 2 := by positivity
    linarith
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_cexp_neg_I, one_mul, norm_pow, norm_psi_pow]
  linarith

theorem Dq_small {A : Finset ℕ} {w X : ℕ → ℝ} (hw0 : ∀ p ∈ A, 0 ≤ w p)
    (hw1 : ∑ p ∈ A, w p = 1) (hX : ∀ p ∈ A, |X p| ≤ log 2) (hm : ∑ p ∈ A, w p * X p = 0)
    {c : ℝ} {n : ℕ} (t : ℝ) (ht : |t| ≤ 1) :
    Dq A w X n c t ≤
      (|c| * |t| + (n + 1) * (1 / 4 * log 2 * (∑ p ∈ A, w p * X p ^ 2) +
        3 / 16 * (∑ p ∈ A, w p * X p ^ 2) ^ 2) * |t| ^ 3) *
        exp (-((3 / 10) * (∑ p ∈ A, w p * X p ^ 2) * n * t ^ 2)) := by
  obtain ⟨hv0, -⟩ := var_nonneg_le hw0 hw1 hX
  unfold Dq
  set σ2 := ∑ p ∈ A, w p * X p ^ 2
  set κ1 : ℝ := 1 / 4 * log 2 * σ2 + 3 / 16 * σ2 ^ 2
  have hr1 : ‖lawPhi A w X t‖ ≤ exp (-(3 / 10) * σ2 * t ^ 2) := phi_small hw0 hw1 hX hm ht
  have hr : exp (-(3 / 10) * σ2 * t ^ 2) ^ n = exp (-((3 / 10) * σ2 * n * t ^ 2)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hr1le : exp (-(3 / 10) * σ2 * t ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg hv0 (sq_nonneg t)]
  have hphin : ‖lawPhi A w X t ^ (n + 1)‖ ≤ exp (-((3 / 10) * σ2 * n * t ^ 2)) := by
    rw [norm_pow, pow_succ]
    calc ‖lawPhi A w X t‖ ^ n * ‖lawPhi A w X t‖ ≤ exp (-(3 / 10) * σ2 * t ^ 2) ^ n * 1 := by
          refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hr1 n) (hr1.trans hr1le)
            (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_one, hr]
  have hE : ‖Complex.exp (-(Complex.I * ((c * t : ℝ) : ℂ))) - 1‖ ≤ |c| * |t| := by
    have : Complex.exp (-(Complex.I * ((c * t : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((-(c * t) : ℝ) : ℂ)) := by push_cast; ring_nf
    rw [this]
    refine norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_neg, abs_mul]
  have h2 := phi_pow_approx hw0 hw1 hX hm ht n
  have e : Complex.exp (-(Complex.I * ((c * t : ℝ) : ℂ))) * lawPhi A w X t ^ (n + 1) -
      ((exp (-σ2 * t ^ 2 / 2) : ℝ) : ℂ) ^ (n + 1) =
      (Complex.exp (-(Complex.I * ((c * t : ℝ) : ℂ))) - 1) * lawPhi A w X t ^ (n + 1) +
        (lawPhi A w X t ^ (n + 1) - ((exp (-σ2 * t ^ 2 / 2) : ℝ) : ℂ) ^ (n + 1)) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have h3 : ‖Complex.exp (-(Complex.I * ((c * t : ℝ) : ℂ))) - 1‖ *
      ‖lawPhi A w X t ^ (n + 1)‖ ≤ |c| * |t| * exp (-((3 / 10) * σ2 * n * t ^ 2)) :=
    mul_le_mul hE hphin (norm_nonneg _) (by positivity)
  have h4 : ‖lawPhi A w X t ^ (n + 1) - ((exp (-σ2 * t ^ 2 / 2) : ℝ) : ℂ) ^ (n + 1)‖ ≤
      (n + 1) * κ1 * |t| ^ 3 * exp (-((3 / 10) * σ2 * n * t ^ 2)) := by
    refine h2.trans (le_of_eq ?_)
    rw [show -(3 / 10) * σ2 * n * t ^ 2 = -((3 / 10) * σ2 * n * t ^ 2) by ring]
    ring
  nlinarith [h3, h4]


theorem FG_norm_eq (A : Finset ℕ) (w X : ℕ → ℝ) (n : ℕ) (s c t : ℝ) :
    ‖Complex.exp (-((s ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) *
        (Complex.exp (-(Complex.I * ((c * t : ℝ) : ℂ))) * (lawPhi A w X t) ^ (n + 1)) -
      Complex.exp (-((s ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) *
        ((exp (-(∑ p ∈ A, w p * X p ^ 2) * t ^ 2 / 2) : ℝ) : ℂ) ^ (n + 1)‖ =
      exp (-(s ^ 2 / 2) * t ^ 2) * Dq A w X n c t := by
  have hexpb : ‖Complex.exp (-((s ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)‖ =
      exp (-(s ^ 2 / 2) * t ^ 2) := by
    have : (-((s ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) = ((-(s ^ 2 / 2) * t ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal]
  rw [← mul_sub, norm_mul, hexpb]
  rfl

/-- Pointwise comparison of the integrand with the Gaussian `e^{-bt²} e^{-mσ²t²/2}`. -/
theorem FG_pointwise {A : Finset ℕ} {w X : ℕ → ℝ} (hw0 : ∀ p ∈ A, 0 ≤ w p)
    (hw1 : ∑ p ∈ A, w p = 1) (hX : ∀ p ∈ A, |X p| ≤ log 2) (hm : ∑ p ∈ A, w p * X p = 0)
    (hσ : 0 < ∑ p ∈ A, w p * X p ^ 2) {s c T γ : ℝ} {n : ℕ} (hγ1 : γ ≤ 1)
    (hT : 1 ≤ T) (hgap : ∀ t : ℝ, 1 ≤ |t| → |t| ≤ T → ‖lawPhi A w X t‖ ≤ 1 - γ / 2)
    (hn : 1 ≤ n) (t : ℝ) :
    exp (-(s ^ 2 / 2) * t ^ 2) * Dq A w X n c t ≤
      (|c| / √((3 / 10) * (∑ p ∈ A, w p * X p ^ 2) * n) +
        8 * (n + 1) * (1 / 4 * log 2 * (∑ p ∈ A, w p * X p ^ 2) +
          3 / 16 * (∑ p ∈ A, w p * X p ^ 2) ^ 2) /
          (((3 / 10) * (∑ p ∈ A, w p * X p ^ 2) * n) *
            √((3 / 10) * (∑ p ∈ A, w p * X p ^ 2) * n))) *
        exp (-(((3 / 10) * (∑ p ∈ A, w p * X p ^ 2) * n) * t ^ 2 / 2)) +
      ((1 - γ / 2) ^ (n + 1) + exp (-((n + 1) * (∑ p ∈ A, w p * X p ^ 2) / 2))) *
        exp (-(s ^ 2 / 2) * t ^ 2) +
      2 * exp (-(s ^ 2 / 2) * T ^ 2 / 2) * exp (-(s ^ 2 / 4) * t ^ 2) := by
  obtain ⟨hv0, hv1⟩ := var_nonneg_le hw0 hw1 hX
  have hl20 : 0 < log 2 := Real.log_pos (by norm_num)
  set σ2 := ∑ p ∈ A, w p * X p ^ 2 with hσ2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set β : ℝ := (3 / 10) * σ2 * n with hβ
  have hβ0 : 0 < β := by positivity
  set κ1 : ℝ := 1 / 4 * log 2 * σ2 + 3 / 16 * σ2 ^ 2 with hκ
  have hκ0 : 0 ≤ κ1 := by positivity
  have hexp1 : exp (-(s ^ 2 / 2) * t ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg t, sq_nonneg s]
  have hDq0 : 0 ≤ Dq A w X n c t := norm_nonneg _
  have hn1 : 0 ≤ (1 - γ / 2) ^ (n + 1) + exp (-((n + 1) * σ2 / 2)) :=
    add_nonneg (pow_nonneg (by linarith) _) (exp_pos _).le
  have hK1 : 0 ≤ |c| / √β + 8 * (n + 1) * κ1 / (β * √β) := by positivity
  have hT1 : 0 ≤ (|c| / √β + 8 * (n + 1) * κ1 / (β * √β)) * exp (-(β * t ^ 2 / 2)) :=
    mul_nonneg hK1 (exp_pos _).le
  have hT2 : 0 ≤ ((1 - γ / 2) ^ (n + 1) + exp (-((n + 1) * σ2 / 2))) *
      exp (-(s ^ 2 / 2) * t ^ 2) := mul_nonneg hn1 (exp_pos _).le
  have hT3 : 0 ≤ 2 * exp (-(s ^ 2 / 2) * T ^ 2 / 2) * exp (-(s ^ 2 / 4) * t ^ 2) := by positivity
  by_cases h1 : |t| ≤ 1
  · have hd := Dq_small hw0 hw1 hX hm (c := c) (n := n) t h1
    obtain ⟨ht1, ht3⟩ := t_exp_le hβ0 t
    have hh : exp (-(β * t ^ 2)) = exp (-(β * t ^ 2 / 2)) * exp (-(β * t ^ 2 / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hE0 := (exp_pos (-(β * t ^ 2 / 2))).le
    have hb1 : |c| * |t| * exp (-(β * t ^ 2)) ≤ |c| / √β * exp (-(β * t ^ 2 / 2)) := by
      rw [hh]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht1 hE0) (abs_nonneg c)
      calc |c| * |t| * (exp (-(β * t ^ 2 / 2)) * exp (-(β * t ^ 2 / 2))) =
          |c| * (|t| * exp (-(β * t ^ 2 / 2))) * exp (-(β * t ^ 2 / 2)) := by ring
        _ ≤ |c| * (1 / √β) * exp (-(β * t ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht1 (abs_nonneg c)) hE0
        _ = _ := by ring
    have hb3 : (n + 1) * κ1 * |t| ^ 3 * exp (-(β * t ^ 2)) ≤
        8 * (n + 1) * κ1 / (β * √β) * exp (-(β * t ^ 2 / 2)) := by
      rw [hh]
      have h0 : 0 ≤ ((n : ℝ) + 1) * κ1 := by positivity
      calc (n + 1) * κ1 * |t| ^ 3 * (exp (-(β * t ^ 2 / 2)) * exp (-(β * t ^ 2 / 2))) =
          ((n + 1) * κ1) * (|t| ^ 3 * exp (-(β * t ^ 2 / 2))) * exp (-(β * t ^ 2 / 2)) := by ring
        _ ≤ ((n + 1) * κ1) * (8 / (β * √β)) * exp (-(β * t ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht3 h0) hE0
        _ = _ := by ring
    calc exp (-(s ^ 2 / 2) * t ^ 2) * Dq A w X n c t ≤ 1 * Dq A w X n c t :=
          mul_le_mul_of_nonneg_right hexp1 hDq0
      _ ≤ (|c| * |t| + (n + 1) * κ1 * |t| ^ 3) * exp (-(β * t ^ 2)) := by
          rw [one_mul]; exact hd
      _ ≤ (|c| / √β + 8 * (n + 1) * κ1 / (β * √β)) * exp (-(β * t ^ 2 / 2)) := by
          have := add_le_add hb1 hb3
          calc _ = |c| * |t| * exp (-(β * t ^ 2)) +
              (n + 1) * κ1 * |t| ^ 3 * exp (-(β * t ^ 2)) := by ring
            _ ≤ _ := this
            _ = _ := by ring
      _ ≤ _ := by linarith
  · rw [not_le] at h1
    by_cases h2 : |t| ≤ T
    · have hd := Dq_mid hw0 hw1 hX (c := c) (n := n) hgap t h1.le h2
      calc exp (-(s ^ 2 / 2) * t ^ 2) * Dq A w X n c t ≤
          exp (-(s ^ 2 / 2) * t ^ 2) * ((1 - γ / 2) ^ (n + 1) + exp (-((n + 1) * σ2 / 2))) :=
            mul_le_mul_of_nonneg_left hd (exp_pos _).le
        _ = ((1 - γ / 2) ^ (n + 1) + exp (-((n + 1) * σ2 / 2))) * exp (-(s ^ 2 / 2) * t ^ 2) :=
            mul_comm _ _
        _ ≤ _ := by linarith
    · rw [not_le] at h2
      have hd := Dq_tail hw0 hw1 hX (c := c) (n := n) t
      have h5 : exp (-(s ^ 2 / 2) * t ^ 2) ≤
          exp (-(s ^ 2 / 2) * T ^ 2 / 2) * exp (-(s ^ 2 / 4) * t ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have hTt : T ^ 2 ≤ t ^ 2 := by
          have := pow_le_pow_left₀ (by linarith) h2.le 2
          rwa [sq_abs] at this
        nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 hTt)]
      calc exp (-(s ^ 2 / 2) * t ^ 2) * Dq A w X n c t ≤ exp (-(s ^ 2 / 2) * t ^ 2) * 2 :=
            mul_le_mul_of_nonneg_left hd (exp_pos _).le
        _ ≤ (exp (-(s ^ 2 / 2) * T ^ 2 / 2) * exp (-(s ^ 2 / 4) * t ^ 2)) * 2 :=
            mul_le_mul_of_nonneg_right h5 (by norm_num)
        _ = 2 * exp (-(s ^ 2 / 2) * T ^ 2 / 2) * exp (-(s ^ 2 / 4) * t ^ 2) := by ring
        _ ≤ _ := by linarith


theorem integrable_M3 {a b d k1 k2 k3 : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    Integrable fun t : ℝ => k1 * exp (-a * t ^ 2) + k2 * exp (-b * t ^ 2) + k3 * exp (-d * t ^ 2) :=
  (((integrable_exp_neg_mul_sq ha).const_mul k1).add
    ((integrable_exp_neg_mul_sq hb).const_mul k2)).add ((integrable_exp_neg_mul_sq hd).const_mul k3)

theorem integral_M3 {a b d k1 k2 k3 : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    ∫ t : ℝ, (k1 * exp (-a * t ^ 2) + k2 * exp (-b * t ^ 2) + k3 * exp (-d * t ^ 2)) =
      k1 * √(π / a) + k2 * √(π / b) + k3 * √(π / d) := by
  have i1 : Integrable fun t : ℝ => k1 * exp (-a * t ^ 2) :=
    (integrable_exp_neg_mul_sq ha).const_mul k1
  have i2 : Integrable fun t : ℝ => k2 * exp (-b * t ^ 2) :=
    (integrable_exp_neg_mul_sq hb).const_mul k2
  have i3 : Integrable fun t : ℝ => k3 * exp (-d * t ^ 2) :=
    (integrable_exp_neg_mul_sq hd).const_mul k3
  have i12 : Integrable fun t : ℝ => k1 * exp (-a * t ^ 2) + k2 * exp (-b * t ^ 2) := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_gaussian, integral_gaussian, integral_gaussian]


/-- Lower bound for the real part of the Fourier integral: Gaussian main term minus errors. -/
theorem J_lower {A : Finset ℕ} {w X : ℕ → ℝ} (hw0 : ∀ p ∈ A, 0 ≤ w p)
    (hw1 : ∑ p ∈ A, w p = 1) (hX : ∀ p ∈ A, |X p| ≤ log 2) (hm : ∑ p ∈ A, w p * X p = 0)
    (hσ : 0 < ∑ p ∈ A, w p * X p ^ 2) {s c T γ : ℝ} {n : ℕ} (hs : 0 < s) (hγ1 : γ ≤ 1)
    (hT : 1 ≤ T) (hgap : ∀ t : ℝ, 1 ≤ |t| → |t| ≤ T → ‖lawPhi A w X t‖ ≤ 1 - γ / 2)
    (hn : 1 ≤ n) :
    √(π / (s ^ 2 / 2 + (n + 1) * (∑ p ∈ A, w p * X p ^ 2) / 2)) -
      ((|c| / √((3 / 10) * (∑ p ∈ A, w p * X p ^ 2) * n) +
        8 * (n + 1) * (1 / 4 * log 2 * (∑ p ∈ A, w p * X p ^ 2) +
          3 / 16 * (∑ p ∈ A, w p * X p ^ 2) ^ 2) /
          (((3 / 10) * (∑ p ∈ A, w p * X p ^ 2) * n) *
            √((3 / 10) * (∑ p ∈ A, w p * X p ^ 2) * n))) *
          √(π / (((3 / 10) * (∑ p ∈ A, w p * X p ^ 2) * n) / 2)) +
        ((1 - γ / 2) ^ (n + 1) + exp (-((n + 1) * (∑ p ∈ A, w p * X p ^ 2) / 2))) *
          √(π / (s ^ 2 / 2)) +
        2 * exp (-(s ^ 2 / 2) * T ^ 2 / 2) * √(π / (s ^ 2 / 4))) ≤
      (Jint A w X (n + 1) s c).re := by
  obtain ⟨hv0, hv1⟩ := var_nonneg_le hw0 hw1 hX
  set σ2 := ∑ p ∈ A, w p * X p ^ 2 with hσ2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set β : ℝ := (3 / 10) * σ2 * n with hβ
  have hβ0 : 0 < β := by positivity
  set K1 : ℝ := |c| / √β + 8 * (n + 1) * (1 / 4 * log 2 * σ2 + 3 / 16 * σ2 ^ 2) / (β * √β)
    with hK1
  set K2 : ℝ := (1 - γ / 2) ^ (n + 1) + exp (-((n + 1) * σ2 / 2)) with hK2
  set K3 : ℝ := 2 * exp (-(s ^ 2 / 2) * T ^ 2 / 2) with hK3
  have hb : 0 < s ^ 2 / 2 := by positivity
  have hb4 : 0 < s ^ 2 / 4 := by positivity
  have hβ2 : 0 < β / 2 := by positivity
  set a' : ℝ := s ^ 2 / 2 + (n + 1) * σ2 / 2 with ha'
  have ha'0 : 0 < a' := by positivity
  -- the Gaussian comparison function
  set G : ℝ → ℂ := fun t => Complex.exp (-((s ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) *
    ((exp (-σ2 * t ^ 2 / 2) : ℝ) : ℂ) ^ (n + 1) with hG
  have hGe : ∀ t : ℝ, G t = ((exp (-a' * t ^ 2) : ℝ) : ℂ) := by
    intro t
    simp only [hG]
    have : (-((s ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) = ((-(s ^ 2 / 2) * t ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, ← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    rw [ha']; push_cast; ring
  have hGfun : G = fun t : ℝ => ((exp (-a' * t ^ 2) : ℝ) : ℂ) := funext hGe
  have hGint : ∫ t : ℝ, G t = ((√(π / a') : ℝ) : ℂ) := by
    rw [hGfun, integral_complex_ofReal, integral_gaussian]
  have hGi : Integrable G := by
    rw [hGfun]
    exact (integrable_exp_neg_mul_sq ha'0).ofReal
  -- the integrand and the majorant
  set F : ℝ → ℂ := fun t => Complex.exp (-((s ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) *
    (Complex.exp (-(Complex.I * ((c * t : ℝ) : ℂ))) * (lawPhi A w X t) ^ (n + 1)) with hF
  have hFc : Continuous F := continuous_Jint_integrand A w X (n + 1) s c
  set M : ℝ → ℝ := fun t => K1 * exp (-(β / 2) * t ^ 2) + K2 * exp (-(s ^ 2 / 2) * t ^ 2) +
    K3 * exp (-(s ^ 2 / 4) * t ^ 2) with hM
  have hMi : Integrable M := integrable_M3 hβ2 hb hb4
  have hbd : ∀ t, ‖F t - G t‖ ≤ M t := by
    intro t
    have h := FG_pointwise hw0 hw1 hX hm hσ (s := s) (c := c) (hγ1 := hγ1) hT hgap hn t
    rw [← FG_norm_eq A w X n s c t] at h
    have e1 : exp (-(β * t ^ 2 / 2)) = exp (-(β / 2) * t ^ 2) := by congr 1; ring
    rw [e1] at h
    refine h.trans (le_of_eq ?_)
    simp only [hM, hK1, hK2, hK3, hβ, hσ2]
  have hFi : Integrable F := by
    have hb1 := integrable_exp_neg_mul_sq hb
    refine hb1.mono' hFc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    simp only [hF]
    rw [norm_Jint_integrand]
    have h3 : ‖lawPhi A w X t‖ ^ (n + 1) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (norm_lawPhi_le_one hw0 hw1 t)
    calc exp (-(s ^ 2 / 2) * t ^ 2) * ‖lawPhi A w X t‖ ^ (n + 1) ≤ exp (-(s ^ 2 / 2) * t ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left h3 (exp_pos _).le
      _ = _ := mul_one _
  have hFG_int : Integrable fun t => F t - G t := hFi.sub hGi
  have h1 : ‖(∫ t, F t) - ∫ t, G t‖ ≤ ∫ t, M t := by
    rw [← integral_sub hFi hGi]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono hFG_int.norm hMi hbd)
  have h2 : ∫ t, M t = K1 * √(π / (β / 2)) + K2 * √(π / (s ^ 2 / 2)) + K3 * √(π / (s ^ 2 / 4)) :=
    integral_M3 hβ2 hb hb4
  have h3 : |((∫ t, F t) - ∫ t, G t).re| ≤ ‖(∫ t, F t) - ∫ t, G t‖ := Complex.abs_re_le_norm _
  have hGre : (∫ t, G t).re = √(π / a') := by rw [hGint, Complex.ofReal_re]
  rw [Complex.sub_re, hGre] at h3
  have h4 : (Jint A w X (n + 1) s c).re = (∫ t, F t).re := rfl
  rw [h4]
  have h5 := (abs_le.1 h3).1
  rw [h2] at h1
  have hK3' : K3 * √(π / (s ^ 2 / 4)) =
      2 * exp (-(s ^ 2 / 2) * T ^ 2 / 2) * √(π / (s ^ 2 / 4)) := rfl
  linarith

end IntegerFactorization
