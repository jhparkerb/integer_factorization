module

public import IntegerFactorization.Asymp.LNotation
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Lemma 3.1 — Gevrey-2 logarithmic cutoffs and Mellin decay (PDF pp. 15–16) — item L3.1
-/

namespace IntegerFactorization

open Real MeasureTheory Set
open scoped FourierTransform ContDiff

/-- Properties shared by `ψ₋` and `ψ₊` in Lemma 3.1 (smoothness, range, total variation, and the
Mellin bounds of part (2)). `ψ̂(it) = ∫₀^∞ ψ(u) u^{it−1} du` is `mellin ψ (I t)`. -/
def GevreyCutoffCommon (δ₁ η₁ : ℝ) (ψ : ℝ → ℝ) : Prop :=
  let σ := η₁ * δ₁ / 2
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ (Ioi 0) ∧ (∀ u, 0 < u → ψ u ∈ Icc 0 1) ∧
    ∫ u in Ioi (0 : ℝ), |deriv ψ u| = 2 ∧
    (∀ t : ℝ, ‖mellin (fun u => (ψ u : ℂ)) (Complex.I * t)‖ ≤ 2 * δ₁) ∧
    (∀ u, 0 < u → (ψ u : ℂ) =
      (1 / (2 * π)) * ∫ t : ℝ, mellin (fun u => (ψ u : ℂ)) (Complex.I * t) *
        (u : ℂ) ^ (-(Complex.I * t))) ∧
    ∫ t : ℝ, ‖mellin (fun u => (ψ u : ℂ)) (Complex.I * t)‖ ≤ 120 + 4 * log (1 / η₁) ∧
    ∀ T : ℝ, 2000 / σ ≤ T →
      ∫ t in {t : ℝ | T < |t|}, ‖mellin (fun u => (ψ u : ℂ)) (Complex.I * t)‖ ≤
        10 ^ 6 * δ₁ / σ * (1 + sqrt (σ * T)) * exp (-sqrt (σ * T) / 10)

namespace Gevrey

/-! ### The Gevrey-2 bump `φ` (PDF p. 15) -/

/-- A normalized smooth bump on `[-1, 1]` with Gevrey-2 Fourier decay. The paper's
`φ̂(τ) = ∫ φ(x) e^{iτx} dx` is Mathlib's `𝓕 φ (-τ / (2π))`, so the paper's bound
`|φ̂(τ)| ≤ 2e⁶ exp(-√|τ|/10)` (PDF p. 15, for `|τ| ≥ 2000`; for smaller `|τ|` it
follows from `|φ̂| ≤ 1`) reads `‖𝓕 φ w‖ ≤ 2e⁶ exp(-√(2π|w|)/10)`. -/
def GoodBump (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, x ∉ Ioo (-1 : ℝ) 1 → φ x = 0) ∧ ∫ x, φ x = 1 ∧
    ∀ w : ℝ, ‖𝓕 (fun x => (φ x : ℂ)) w‖ ≤ 2 * exp 6 * exp (-sqrt (2 * π * |w|) / 10)

/-- `ϕ₀(x) = h(1+x) h(1-x)` with `h(s) = e^{-1/s}` for `s > 0`, `h = 0` on `s ≤ 0`
(PDF p. 15). -/
noncomputable def phi0 (x : ℝ) : ℝ := expNegInvGlue (1 + x) * expNegInvGlue (1 - x)

theorem norm_two_pi_I_mul (w : ℝ) : ‖2 * π * Complex.I * (w : ℂ)‖ = 2 * π * |w| := by
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
    abs_of_pos pi_pos, mul_one]

theorem iteratedDeriv_ofReal {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (n : ℕ) :
    iteratedDeriv n (fun x => (φ x : ℂ)) = fun x => ((iteratedDeriv n φ x : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    exact ((hφ.differentiable_iteratedDeriv n (by exact_mod_cast WithTop.coe_lt_top _)
      x).hasDerivAt.ofReal_comp).deriv

theorem iteratedDeriv_eq_zero_of_notMem {φ : ℝ → ℝ} (hsupp : ∀ x, x ∉ Ioo (-1 : ℝ) 1 → φ x = 0)
    (n : ℕ) {x : ℝ} (hx : x ∉ Icc (-1 : ℝ) 1) : iteratedDeriv n φ x = 0 := by
  have hts : tsupport φ ⊆ Icc (-1) 1 := closure_minimal (fun y hy => Ioo_subset_Icc_self
    (by by_contra h; exact hy (hsupp y h))) isClosed_Icc
  have : iteratedFDeriv ℝ n φ x = 0 := by
    by_contra h; exact hx (hts (support_iteratedFDeriv_subset n (Function.mem_support.2 h)))
  rw [iteratedDeriv_eq_iteratedFDeriv, this]; rfl

/-- `F(z) = e^{-1/z}`, the holomorphic extension of `h` to `Re z > 0`. -/
noncomputable def glueComplex (z : ℂ) : ℂ := Complex.exp (-z⁻¹)

theorem glueComplex_analyticOnNhd : AnalyticOnNhd ℂ glueComplex {z : ℂ | 0 < z.re} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  exact ((differentiableAt_inv hz0).neg.cexp).differentiableWithinAt

theorem glue_iteratedDeriv_nonpos (k : ℕ) {s : ℝ} (hs : s ≤ 0) :
    iteratedDeriv k expNegInvGlue s = 0 := by
  have hlt : ∀ t : ℝ, t < 0 → iteratedDeriv k expNegInvGlue t = 0 := by
    intro t ht
    have : expNegInvGlue =ᶠ[nhds t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun x hx => expNegInvGlue.zero_of_nonpos
        (le_of_lt (show x < 0 from hx))
    rw [this.iteratedDeriv_eq]; simp
  have hc : Continuous (iteratedDeriv k expNegInvGlue) :=
    expNegInvGlue.contDiff.continuous_iteratedDeriv k (by exact_mod_cast le_top)
  have hcl := (isClosed_eq hc continuous_const).closure_subset_iff.2
    (show Iio (0 : ℝ) ⊆ {y | iteratedDeriv k expNegInvGlue y = 0} from fun t ht => hlt t ht)
  rw [closure_Iio] at hcl
  exact hcl hs

/-- On `t > 0`, `h^{(k)}(t) = Re F^{(k)}(t)`. -/
theorem glue_iteratedDeriv_eq_re (k : ℕ) : ∀ t : ℝ, 0 < t →
    iteratedDeriv k expNegInvGlue t = (iteratedDeriv k glueComplex (t : ℂ)).re := by
  have han : ∀ n, AnalyticOnNhd ℂ (iteratedDeriv n glueComplex) {z : ℂ | 0 < z.re} := fun n => by
    rw [iteratedDeriv_eq_iterate]; exact glueComplex_analyticOnNhd.iterated_deriv n
  induction k with
  | zero =>
    intro t ht
    simp only [iteratedDeriv_zero, glueComplex, expNegInvGlue, not_le.2 ht, ↓reduceIte]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
  | succ k ih =>
    intro t ht
    have hev : iteratedDeriv k expNegInvGlue =ᶠ[nhds t]
        fun x : ℝ => (iteratedDeriv k glueComplex (x : ℂ)).re :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun x hx => ih x hx
    have hd : HasDerivAt (iteratedDeriv k glueComplex) (deriv (iteratedDeriv k glueComplex) (t : ℂ))
        (t : ℂ) :=
      ((han k (t : ℂ) (by simpa using ht)).differentiableAt).hasDerivAt
    rw [iteratedDeriv_succ, hev.deriv_eq, hd.real_of_complex.deriv, ← iteratedDeriv_succ]

/-- On the circle `|z - s| = s/2`: `Re(1/z) ≥ 1/(5s)`, so `|F(z)| ≤ e^{-1/(5s)}`
(PDF p. 15). -/
theorem norm_glueComplex_le_on_sphere {s : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : z ∈ Metric.sphere (s : ℂ) (s / 2)) :
    ‖glueComplex z‖ ≤ exp (-(1 / (5 * s))) := by
  rw [mem_sphere_iff_norm] at hz
  have hn : (z.re - s) ^ 2 + z.im ^ 2 = (s / 2) ^ 2 := by
    rw [← hz, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  have hu : |z.re - s| ≤ s / 2 := by
    have : (z.re - s) ^ 2 ≤ (s / 2) ^ 2 := by nlinarith [sq_nonneg z.im]
    exact abs_le.2 (abs_le_of_sq_le_sq' this (by positivity))
  have hre : s / 2 ≤ z.re := by have := (abs_le.1 hu).1; linarith
  have hN : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by rw [Complex.normSq_apply]; ring
  have hNpos : 0 < Complex.normSq z := by rw [hN]; nlinarith
  have key : 1 / (5 * s) ≤ z.re / Complex.normSq z := by
    rw [div_le_div_iff₀ (by positivity) hNpos, hN]
    nlinarith [(abs_le.1 hu).1, (abs_le.1 hu).2]
  rw [glueComplex, Complex.norm_exp, Complex.neg_re, Complex.inv_re]
  exact Real.exp_le_exp.2 (by linarith)

/-- Cauchy's estimate on the disk `|z - s| ≤ s/2` (PDF p. 15). -/
theorem norm_iteratedDeriv_glueComplex_le (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ‖iteratedDeriv k glueComplex (s : ℂ)‖ ≤ k.factorial * exp (-(1 / (5 * s))) / (s / 2) ^ k := by
  have hR : 0 < s / 2 := by positivity
  have hsub : closure (Metric.ball (s : ℂ) (s / 2)) ⊆ {z : ℂ | 0 < z.re} := by
    rw [closure_ball _ hR.ne']
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 := Complex.abs_re_le_norm (z - s)
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    show 0 < z.re
    have := (abs_le.1 (h1.trans hz)).1
    linarith
  have hdc : DiffContOnCl ℂ glueComplex (Metric.ball (s : ℂ) (s / 2)) :=
    DifferentiableOn.diffContOnCl fun z hz =>
      (glueComplex_analyticOnNhd z (hsub hz)).differentiableAt.differentiableWithinAt
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hdc
    fun z hz => norm_glueComplex_le_on_sphere hs hz

theorem glue_arith (k : ℕ) {s : ℝ} (hs : 0 < s) :
    k.factorial * exp (-(1 / (5 * s))) / (s / 2) ^ k ≤ 10 ^ k * (k.factorial : ℝ) ^ 2 := by
  set x := 1 / (5 * s) with hx
  have hx0 : 0 < x := by positivity
  have hxk : x ^ k ≤ k.factorial * exp x := by
    have := Real.pow_div_factorial_le_exp x hx0.le k
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h5 : (5 * s) ^ k * x ^ k = 1 := by
    rw [← mul_pow, hx, mul_one_div_cancel (by positivity), one_pow]
  have h10 : 10 ^ k * (s / 2) ^ k = (5 * s) ^ k := by rw [← mul_pow]; ring_nf
  rw [div_le_iff₀ (by positivity)]
  calc (k.factorial : ℝ) * exp (-x) = k.factorial * exp (-x) * ((5 * s) ^ k * x ^ k) := by
        rw [h5, mul_one]
    _ ≤ k.factorial * exp (-x) * ((5 * s) ^ k * (k.factorial * exp x)) := by gcongr
    _ = (k.factorial : ℝ) ^ 2 * (5 * s) ^ k * (exp (-x) * exp x) := by ring
    _ = 10 ^ k * (k.factorial : ℝ) ^ 2 * (s / 2) ^ k := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← h10]; ring

/-- Cauchy estimate `|h^{(k)}(s)| ≤ 10^k (k!)²` (PDF p. 15). -/
theorem glue_iteratedDeriv_le (k : ℕ) (s : ℝ) :
    |iteratedDeriv k expNegInvGlue s| ≤ 10 ^ k * (k.factorial : ℝ) ^ 2 := by
  rcases le_or_gt s 0 with hs | hs
  · rw [glue_iteratedDeriv_nonpos k hs, abs_zero]; positivity
  · rw [glue_iteratedDeriv_eq_re k s hs]
    exact (Complex.abs_re_le_norm _).trans
      ((norm_iteratedDeriv_glueComplex_le k hs).trans (glue_arith k hs))

/-- Leibniz: `|ϕ₀^{(k)}(x)| ≤ 20^k (k!)²` (PDF p. 15). -/
theorem phi0_iteratedDeriv_le (k : ℕ) (x : ℝ) :
    |iteratedDeriv k phi0 x| ≤ 20 ^ k * (k.factorial : ℝ) ^ 2 := by
  have hf1 : ContDiff ℝ ∞ (fun x => expNegInvGlue (1 + x)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.add contDiff_id)
  have hf2 : ContDiff ℝ ∞ (fun x => expNegInvGlue (1 - x)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  have hb1 : ∀ i, ‖iteratedFDeriv ℝ i (fun x => expNegInvGlue (1 + x)) x‖ ≤
      10 ^ i * (i.factorial : ℝ) ^ 2 := fun i => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_const_add,
      Real.norm_eq_abs]
    exact glue_iteratedDeriv_le i _
  have hb2 : ∀ i, ‖iteratedFDeriv ℝ i (fun x => expNegInvGlue (1 - x)) x‖ ≤
      10 ^ i * (i.factorial : ℝ) ^ 2 := fun i => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_const_sub, norm_smul,
      norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs]
    exact glue_iteratedDeriv_le i _
  have hnat : ∀ i ∈ Finset.range (k + 1),
      (k.choose i * (i.factorial ^ 2 * (k - i).factorial ^ 2) : ℕ) ≤ k.factorial ^ 2 := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := Nat.choose_mul_factorial_mul_factorial hik
    have h2 : i.factorial * (k - i).factorial ≤ k.factorial := by
      rw [← h1, mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.choose_pos hik)
    calc k.choose i * (i.factorial ^ 2 * (k - i).factorial ^ 2)
        = (k.choose i * i.factorial * (k - i).factorial) * (i.factorial * (k - i).factorial) := by
          ring
      _ ≤ k.factorial * k.factorial := by rw [h1]; exact Nat.mul_le_mul_left _ h2
      _ = k.factorial ^ 2 := by ring
  calc |iteratedDeriv k phi0 x|
      = ‖iteratedFDeriv ℝ k (fun y => expNegInvGlue (1 + y) * expNegInvGlue (1 - y)) x‖ := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]; rfl
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun x => expNegInvGlue (1 + x)) x‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun x => expNegInvGlue (1 - x)) x‖ :=
        norm_iteratedFDeriv_mul_le hf1 hf2 x (by exact_mod_cast le_top)
    _ ≤ ∑ i ∈ Finset.range (k + 1), 10 ^ k * (k.factorial : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hcast : ((k.choose i : ℝ) * ((i.factorial : ℝ) ^ 2 * ((k - i).factorial : ℝ) ^ 2))
            ≤ (k.factorial : ℝ) ^ 2 := by exact_mod_cast hnat i hi
        have h10 : (10 : ℝ) ^ i * 10 ^ (k - i) = 10 ^ k := by
          rw [← pow_add, Nat.add_sub_cancel' hik]
        calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x => expNegInvGlue (1 + x)) x‖ *
              ‖iteratedFDeriv ℝ (k - i) (fun x => expNegInvGlue (1 - x)) x‖
            ≤ (k.choose i : ℝ) * (10 ^ i * (i.factorial : ℝ) ^ 2) *
              (10 ^ (k - i) * ((k - i).factorial : ℝ) ^ 2) := by
              gcongr
              · exact hb1 i
              · exact hb2 (k - i)
          _ = (10 ^ i * 10 ^ (k - i)) * ((k.choose i : ℝ) *
              ((i.factorial : ℝ) ^ 2 * ((k - i).factorial : ℝ) ^ 2)) := by ring
          _ ≤ 10 ^ k * (k.factorial : ℝ) ^ 2 := by
              rw [h10]; exact mul_le_mul_of_nonneg_left hcast (by positivity)
    _ = (k + 1 : ℝ) * (10 ^ k * (k.factorial : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ 2 ^ k * (10 ^ k * (k.factorial : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.lt_two_pow_self
    _ = 20 ^ k * (k.factorial : ℝ) ^ 2 := by rw [← mul_assoc, ← mul_pow]; norm_num

theorem phi0_contDiff : ContDiff ℝ ∞ phi0 := by
  exact (expNegInvGlue.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem phi0_nonneg (x : ℝ) : 0 ≤ phi0 x := by
  exact mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem phi0_eq_zero (x : ℝ) (hx : x ∉ Ioo (-1 : ℝ) 1) : phi0 x = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with hx | hx
  · simp [phi0, expNegInvGlue.zero_of_nonpos (show 1 + x ≤ 0 by linarith)]
  · simp [phi0, expNegInvGlue.zero_of_nonpos (show 1 - x ≤ 0 by linarith)]

/-- `I₀ = ∫ ϕ₀ ≥ ∫_{-1/2}^{1/2} (e^{-2})² = e^{-4}` (PDF p. 15). -/
theorem phi0_integral_ge : exp (-4) ≤ ∫ x, phi0 x := by
  have hc : Continuous phi0 := phi0_contDiff.continuous
  have hcs : HasCompactSupport phi0 := HasCompactSupport.intro isCompact_Icc fun x hx =>
    phi0_eq_zero x fun h => hx (Ioo_subset_Icc_self h)
  have hi : Integrable phi0 := hc.integrable_of_hasCompactSupport hcs
  have hlow : ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2), exp (-4) ≤ phi0 x := by
    intro x hx
    have h2 : expNegInvGlue (1 / 2) = exp (-2) := by
      simp only [expNegInvGlue, show ¬ ((1 / 2 : ℝ) ≤ 0) by norm_num, ite_false]
      norm_num
    have hA : exp (-2) ≤ expNegInvGlue (1 + x) := h2 ▸ expNegInvGlue.monotone (by linarith [hx.1])
    have hB : exp (-2) ≤ expNegInvGlue (1 - x) := h2 ▸ expNegInvGlue.monotone (by linarith [hx.2])
    have : exp (-4) = exp (-2) * exp (-2) := by rw [← Real.exp_add]; norm_num
    rw [this, phi0]
    exact mul_le_mul hA hB (exp_pos _).le (expNegInvGlue.nonneg _)
  calc exp (-4) = ∫ x in (-1 / 2 : ℝ)..(1 / 2), exp (-4) := by simp; norm_num
    _ ≤ ∫ x in (-1 / 2 : ℝ)..(1 / 2), phi0 x :=
      intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (hc.intervalIntegrable _ _) hlow
    _ = ∫ x in Ioc (-1 / 2 : ℝ) (1 / 2), phi0 x := intervalIntegral.integral_of_le (by norm_num)
    _ ≤ ∫ x, phi0 x := setIntegral_le_integral hi (ae_of_all _ phi0_nonneg)

/-- `k`-fold integration by parts: if `φ` is smooth, vanishes off `(-1, 1)` and `|φ^{(k)}| ≤ M`,
then `(2π|w|)^k ‖𝓕 φ w‖ ≤ 2M` (PDF p. 15). -/
theorem pow_mul_norm_fourier_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ x, x ∉ Ioo (-1 : ℝ) 1 → φ x = 0) (k : ℕ) {M : ℝ}
    (hM : ∀ x, |iteratedDeriv k φ x| ≤ M) (w : ℝ) :
    (2 * π * |w|) ^ k * ‖𝓕 (fun x => (φ x : ℂ)) w‖ ≤ 2 * M := by
  set g : ℝ → ℂ := fun x => (φ x : ℂ) with hgdef
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hφ
  have hD := iteratedDeriv_ofReal hφ
  have hzero := fun n x hx => iteratedDeriv_eq_zero_of_notMem hsupp n (x := x) hx
  have hint : ∀ n : ℕ, Integrable (iteratedDeriv n g) := fun n => by
    rw [hD]
    exact ((hφ.continuous_iteratedDeriv n
        (by exact_mod_cast le_top)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_Icc fun x hx => hzero n x hx)).ofReal
  have hF := congrFun (Real.fourier_iteratedDeriv (N := ⊤) (n := k) hg (fun n _ => hint n)
    le_top) w
  have hn : ‖(2 * π * Complex.I * w) ^ k • 𝓕 g w‖ = (2 * π * |w|) ^ k * ‖𝓕 g w‖ := by
    rw [norm_smul, norm_pow, norm_two_pi_I_mul]
  rw [← hn, ← hF]
  calc ‖𝓕 (iteratedDeriv k g) w‖ ≤ ∫ x, ‖iteratedDeriv k g x‖ := norm_fourier_le_integral_norm _ _
    _ = ∫ x in Icc (-1 : ℝ) 1, ‖iteratedDeriv k g x‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hD]; simp [hzero k x hx]).symm
    _ ≤ ∫ x in Icc (-1 : ℝ) 1, M :=
      setIntegral_mono_on (hint k).norm.integrableOn
        (continuousOn_const.integrableOn_compact isCompact_Icc) measurableSet_Icc
        fun x _ => by rw [hD]; simpa using hM x
    _ = 2 * M := by simp [Real.volume_Icc]; norm_num

/-- The choice `k = ⌊√(τ/(20e²))⌋`: `20^k (k!)² ≤ e² exp(-√τ/10) τ^k`
(PDF p. 15, using `k! ≤ k^k` and `2/√(20e²) > 1/10`). -/
theorem gevrey_opt (τ : ℝ) (hτ : 0 < τ) :
    ∃ k : ℕ, 20 ^ k * (k.factorial : ℝ) ^ 2 ≤ exp 2 * exp (-sqrt τ / 10) * τ ^ k := by
  set e := exp 1 with he
  have he0 : 0 < e := exp_pos 1
  have he4 : e ≤ 4 := by have := Real.exp_one_lt_d9; linarith
  have he2 : e ^ 2 = exp 2 := by rw [he, ← Real.exp_nat_mul]; norm_num
  set s := sqrt τ / (5 * e) with hs
  have hs0 : 0 ≤ s := by positivity
  refine ⟨⌊s⌋₊, ?_⟩
  set k := ⌊s⌋₊
  have hk1 : (k : ℝ) ≤ s := Nat.floor_le hs0
  have hk2 : s < k + 1 := Nat.lt_floor_add_one s
  have hsq : sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hfac : ((k.factorial : ℕ) : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have hbase : 20 * (k : ℝ) ^ 2 ≤ τ * exp (-2) := by
    have h1 : (k : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk1 2
    have hs2 : s ^ 2 = τ / (25 * e ^ 2) := by rw [hs, div_pow, hsq]; ring
    have hexp : exp (-2) = 1 / e ^ 2 := by rw [he2, Real.exp_neg, one_div]
    rw [hs2] at h1
    rw [hexp]
    have : τ / (25 * e ^ 2) ≤ τ / (20 * e ^ 2) :=
      div_le_div_of_nonneg_left hτ.le (by positivity) (by nlinarith)
    calc 20 * (k : ℝ) ^ 2 ≤ 20 * (τ / (20 * e ^ 2)) := by linarith
      _ = τ * (1 / e ^ 2) := by field_simp
  have hroot : sqrt τ / 10 ≤ 2 * s := by
    rw [hs, mul_div_assoc', div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Real.sqrt_nonneg τ]
  have hexpk : exp (-2) ^ k ≤ exp 2 * exp (-sqrt τ / 10) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  calc 20 ^ k * (k.factorial : ℝ) ^ 2 ≤ 20 ^ k * ((k : ℝ) ^ k) ^ 2 := by gcongr
    _ = (20 * (k : ℝ) ^ 2) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
    _ ≤ (τ * exp (-2)) ^ k := pow_le_pow_left₀ (by positivity) hbase k
    _ = τ ^ k * exp (-2) ^ k := mul_pow _ _ _
    _ ≤ τ ^ k * (exp 2 * exp (-sqrt τ / 10)) := by gcongr
    _ = exp 2 * exp (-sqrt τ / 10) * τ ^ k := by ring

/-- The normalized bump `φ = I₀⁻¹ ϕ₀` is a `GoodBump` (PDF p. 15). -/
theorem exists_goodBump : ∃ φ, GoodBump φ := by
  set I0 := ∫ x, phi0 x with hI0
  have hI0pos : 0 < I0 := lt_of_lt_of_le (exp_pos _) phi0_integral_ge
  have hinv : I0⁻¹ ≤ exp 4 := by
    have := inv_anti₀ (exp_pos _) phi0_integral_ge
    rwa [Real.exp_neg, inv_inv] at this
  have hc : ContDiff ℝ ∞ (fun x => phi0 x / I0) := phi0_contDiff.div_const _
  have hs : ∀ x, x ∉ Ioo (-1 : ℝ) 1 → phi0 x / I0 = 0 := fun x hx => by
    simp [phi0_eq_zero x hx]
  have hder : ∀ k x, |iteratedDeriv k (fun x => phi0 x / I0) x| ≤
      exp 4 * (20 ^ k * (k.factorial : ℝ) ^ 2) := by
    intro k x
    rw [show (fun x => phi0 x / I0) = fun x => I0⁻¹ * phi0 x by funext; ring,
      iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.2 hI0pos)]
    exact mul_le_mul hinv (phi0_iteratedDeriv_le k x) (abs_nonneg _) (exp_pos _).le
  refine ⟨fun x => phi0 x / I0, hc, fun x => div_nonneg (phi0_nonneg x) hI0pos.le, hs,
    by rw [integral_div, ← hI0, div_self hI0pos.ne'], fun w => ?_⟩
  by_cases hw : w = 0
  · subst hw
    have h := pow_mul_norm_fourier_le hc hs 0 (hder 0) 0
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] at h
    simp only [abs_zero, mul_zero, Real.sqrt_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    have : exp 4 ≤ exp 6 := Real.exp_le_exp.2 (by norm_num)
    linarith
  · set τ := 2 * π * |w| with hτ
    have hτpos : 0 < τ := by have := abs_pos.2 hw; positivity
    obtain ⟨k, hk⟩ := gevrey_opt τ hτpos
    have h := pow_mul_norm_fourier_le hc hs k (hder k) w
    have hτk : 0 < τ ^ k := pow_pos hτpos k
    have h46 : exp 4 * exp 2 = exp 6 := by rw [← Real.exp_add]; norm_num
    refine le_of_mul_le_mul_left ?_ hτk
    calc τ ^ k * ‖𝓕 (fun x => ((phi0 x / I0 : ℝ) : ℂ)) w‖
        ≤ 2 * (exp 4 * (20 ^ k * (k.factorial : ℝ) ^ 2)) := h
      _ ≤ 2 * (exp 4 * (exp 2 * exp (-sqrt τ / 10) * τ ^ k)) := by gcongr
      _ = τ ^ k * (2 * exp 6 * exp (-sqrt τ / 10)) := by rw [← h46]; ring

/-! ### The cutoffs `G_±` and `ψ_±` (PDF p. 15) -/

/-- `Φ(x) = ∫_{-1}^x φ`, so that `Φ((v - c)/σ) = ∫_{-∞}^{v - c} ρ_σ` with `ρ_σ = σ⁻¹ φ(·/σ)`. -/
noncomputable def cdf (φ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (-1 : ℝ)..x, φ y

/-- `G(v) = (1_{[a,b]} ∗ ρ_σ)(v) = Φ((v - a)/σ) - Φ((v - b)/σ)` (PDF p. 15). -/
noncomputable def Gfun (φ : ℝ → ℝ) (σ a b v : ℝ) : ℝ := cdf φ ((v - a) / σ) - cdf φ ((v - b) / σ)

/-- The cutoff `ψ` of `ln u` to `[a, b]` (transition width `2σ`), written as `G_{[-b,-a]}(-ln u)`
so that `ψ(e^{-v}) = G_{[-b,-a]}(v)`, the form of Mathlib's `mellin_eq_fourier`. The paper's
`ψ_± = G_±(ln u)` with `I_- = [σ, δ' - σ]`, `I_+ = [-σ, δ' + σ]` (PDF p. 15) are
`psiFun φ σ σ (δ' - σ)` and `psiFun φ σ (-σ) (δ' + σ)`; for an even `φ` the two forms agree. -/
noncomputable def psiFun (φ : ℝ → ℝ) (σ a b u : ℝ) : ℝ := Gfun φ σ (-b) (-a) (-Real.log u)

/-- For `u > 0`: `ln u ∈ [c, d] ↔ u ∈ [e^c, e^d]`. -/
theorem log_mem_Icc_iff {u c d : ℝ} (hu : 0 < u) :
    Real.log u ∈ Icc c d ↔ u ∈ Icc (exp c) (exp d) := by
  simp only [mem_Icc, Real.le_log_iff_exp_le hu, Real.log_le_iff_le_exp hu]

theorem log_mem_Ioo_iff {u c d : ℝ} (hu : 0 < u) :
    Real.log u ∈ Ioo c d ↔ u ∈ Ioo (exp c) (exp d) := by
  simp only [mem_Ioo, Real.lt_log_iff_exp_lt hu, Real.log_lt_iff_lt_exp hu]

section
variable {φ : ℝ → ℝ}

theorem cdf_eq_zero (hφ : GoodBump φ) {x : ℝ} (hx : x ≤ -1) : cdf φ x = 0 := by
  obtain ⟨-, -, hs, -, -⟩ := hφ
  rw [cdf, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_,
      intervalIntegral.integral_zero]
  intro y hy
  rw [uIcc_of_ge hx] at hy
  exact hs y (fun h => by linarith [h.1, hy.2])

theorem cdf_eq_one (hφ : GoodBump φ) {x : ℝ} (hx : 1 ≤ x) : cdf φ x = 1 := by
  obtain ⟨hc, -, hs, hint, -⟩ := hφ
  rw [cdf, intervalIntegral.integral_of_le (by linarith)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).trans hint
  apply hs y
  intro h; exact hy ⟨h.1, by linarith [h.2]⟩

theorem cdf_mono (hφ : GoodBump φ) : Monotone (cdf φ) := by
  obtain ⟨hc, hnn, -, -, -⟩ := hφ
  intro x y hxy
  have hi : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b =>
      hc.continuous.intervalIntegrable a b
  have := intervalIntegral.integral_interval_sub_left (hi (-1) y) (hi (-1) x)
  have h0 : 0 ≤ ∫ t in x..y, φ t := intervalIntegral.integral_nonneg hxy (fun t _ => hnn t)
  simp only [cdf]; linarith

theorem cdf_mem_Icc (hφ : GoodBump φ) (x : ℝ) : cdf φ x ∈ Icc 0 1 := by
  constructor
  · rw [← cdf_eq_zero hφ (min_le_right x (-1))]; exact cdf_mono hφ (min_le_left _ _)
  · rw [← cdf_eq_one hφ (le_max_right x 1)]; exact cdf_mono hφ (le_max_left _ _)

theorem cdf_hasDerivAt (hφ : GoodBump φ) (x : ℝ) : HasDerivAt (cdf φ) (φ x) x := by
  exact (hφ.1.continuous.integral_hasStrictDerivAt (-1) x).hasDerivAt

theorem cdf_contDiff (hφ : GoodBump φ) : ContDiff ℝ ∞ (cdf φ) := by
  have hd : deriv (cdf φ) = φ := funext fun x => (cdf_hasDerivAt hφ x).deriv
  refine contDiff_infty_iff_deriv.2 ⟨fun x => (cdf_hasDerivAt hφ x).differentiableAt, ?_⟩
  rw [hd]; exact hφ.1

theorem Gfun_mem_Icc (hφ : GoodBump φ) {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) (v : ℝ) :
    Gfun φ σ a b v ∈ Icc 0 1 := by
  have hq : (v - b) / σ ≤ (v - a) / σ := div_le_div_of_nonneg_right (by linarith) hσ.le
  have h1 := cdf_mem_Icc hφ ((v - a) / σ)
  have h2 := cdf_mem_Icc hφ ((v - b) / σ)
  have h3 := cdf_mono hφ hq
  simp only [Gfun, mem_Icc] at *
  constructor <;> linarith

theorem Gfun_eq_zero (hφ : GoodBump φ) {σ a b v : ℝ} (hσ : 0 < σ) (hab : a ≤ b)
    (hv : v ∉ Ioo (a - σ) (b + σ)) : Gfun φ σ a b v = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at hv
  rcases hv with hv | hv
  · rw [Gfun, cdf_eq_zero hφ ((div_le_iff₀ hσ).2 (by linarith)),
      cdf_eq_zero hφ ((div_le_iff₀ hσ).2 (by linarith)), sub_zero]
  · rw [Gfun, cdf_eq_one hφ ((le_div_iff₀ hσ).2 (by linarith)),
      cdf_eq_one hφ ((le_div_iff₀ hσ).2 (by linarith)), sub_self]

theorem Gfun_eq_one (hφ : GoodBump φ) {σ a b v : ℝ} (hσ : 0 < σ)
    (hv : v ∈ Icc (a + σ) (b - σ)) : Gfun φ σ a b v = 1 := by
  rw [Gfun, cdf_eq_one hφ ((le_div_iff₀ hσ).2 (by linarith [hv.1])),
    cdf_eq_zero hφ ((div_le_iff₀ hσ).2 (by linarith [hv.2])), sub_zero]

theorem psiFun_mem_Icc (hφ : GoodBump φ) {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) (u : ℝ) :
    psiFun φ σ a b u ∈ Icc 0 1 :=
  Gfun_mem_Icc hφ hσ (by linarith) _

theorem psiFun_eq_zero (hφ : GoodBump φ) {σ a b u : ℝ} (hσ : 0 < σ) (hab : a ≤ b)
    (hu : Real.log u ∉ Ioo (a - σ) (b + σ)) : psiFun φ σ a b u = 0 := by
  apply Gfun_eq_zero hφ hσ (by linarith)
  intro h; apply hu; constructor <;> linarith [h.1, h.2]

theorem psiFun_eq_one (hφ : GoodBump φ) {σ a b u : ℝ} (hσ : 0 < σ)
    (hu : Real.log u ∈ Icc (a + σ) (b - σ)) : psiFun φ σ a b u = 1 := by
  apply Gfun_eq_one hφ hσ
  constructor <;> linarith [hu.1, hu.2]

theorem Gfun_continuous (hφ : GoodBump φ) (σ a b : ℝ) : Continuous (Gfun φ σ a b) := by
  have hc := (cdf_contDiff hφ).continuous
  exact (hc.comp ((continuous_id.sub continuous_const).div_const σ)).sub
    (hc.comp ((continuous_id.sub continuous_const).div_const σ))

theorem Gfun_hasCompactSupport (hφ : GoodBump φ) {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) :
    HasCompactSupport (fun v => (Gfun φ σ a b v : ℂ)) :=
  HasCompactSupport.intro (isCompact_Icc (a := a - σ) (b := b + σ)) fun v hv => by
    rw [Gfun_eq_zero hφ hσ hab (fun h => hv (Ioo_subset_Icc_self h))]; simp

theorem Gfun_integrable (hφ : GoodBump φ) {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) :
    Integrable (fun v => (Gfun φ σ a b v : ℂ)) :=
  (Complex.continuous_ofReal.comp (Gfun_continuous hφ σ a b)).integrable_of_hasCompactSupport
    (Gfun_hasCompactSupport hφ hσ hab)

theorem two_pi_abs_sigma_mul {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    2 * π * |σ * (t / (2 * π))| = σ * |t| := by
  rw [abs_mul, abs_div, abs_of_pos hσ, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  field_simp

/-! ### Analytic properties of `ψ` (PDF pp. 15–16) -/

theorem psiFun_contDiffOn (hφ : GoodBump φ) (σ a b : ℝ) :
    ContDiffOn ℝ ∞ (psiFun φ σ a b) (Ioi 0) := by
  have hl : ContDiffOn ℝ ∞ Real.log (Ioi 0) :=
    Real.contDiffOn_log.mono fun x hx => ne_of_gt (show (0 : ℝ) < x from hx)
  have h : ∀ c : ℝ, ContDiffOn ℝ ∞ (fun u => cdf φ ((-Real.log u - c) / σ)) (Ioi 0) := fun c =>
    (cdf_contDiff hφ).comp_contDiffOn ((hl.neg.sub contDiffOn_const).div_const σ)
  exact (h (-b)).sub (h (-a))

/-- Substituting `u = e^{-v}`: `ψ̂(it) = 𝓕 G_{[-b,-a]} (t / 2π)` (PDF p. 15). -/
theorem mellin_psiFun (φ : ℝ → ℝ) (σ a b t : ℝ) :
    mellin (fun u => (psiFun φ σ a b u : ℂ)) (Complex.I * t) =
      𝓕 (fun v => (Gfun φ σ (-b) (-a) v : ℂ)) (t / (2 * π)) := by
  have h1 : (Complex.I * t).re = 0 := by simp
  have h2 : (Complex.I * t).im = t := by simp
  have h3 : (fun u : ℝ => rexp (-(Complex.I * t).re * u) • ((psiFun φ σ a b (rexp (-u)) : ℝ) : ℂ))
      = fun v => (Gfun φ σ (-b) (-a) v : ℂ) := by
    funext u; rw [h1]; simp only [psiFun, Real.log_exp, neg_neg, neg_zero, zero_mul,
      Real.exp_zero, one_smul]
  rw [mellin_eq_fourier, h3, h2]

theorem GoodBump.integrable (hφ : GoodBump φ) : Integrable φ :=
  hφ.1.continuous.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc
    fun x hx => hφ.2.2.1 x fun h => hx (Ioo_subset_Icc_self h))

theorem rho_integrable (hφ : GoodBump φ) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    Integrable (fun v => ((φ ((v - c) / σ) / σ : ℝ) : ℂ)) :=
  (((hφ.integrable.comp_div hσ.ne').comp_sub_right c).div_const σ).ofReal

/-- `ρ_{σ,c}(v) = σ⁻¹ φ((v - c)/σ)` has `𝓕 ρ_{σ,c}(w) = e^{-2πicw} 𝓕φ(σw)`. -/
theorem fourier_rho (φ : ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ) (c w : ℝ) :
    𝓕 (fun v => ((φ ((v - c) / σ) / σ : ℝ) : ℂ)) w =
      Complex.exp (↑(-2 * π * c * w) * Complex.I) * 𝓕 (fun x => (φ x : ℂ)) (σ * w) := by
  have key : ∀ F : ℝ → ℂ, ∫ v, F v = σ • ∫ y, F (c + σ * y) := fun F => by
    have := Measure.integral_comp_mul_left (fun v => F (c + v)) σ
    rw [← integral_add_left_eq_self F c, this, abs_inv, abs_of_pos hσ, smul_inv_smul₀ hσ.ne']
  have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ.ne'
  have hpt : ∀ y : ℝ, σ • (Complex.exp (↑(-2 * π * (c + σ * y) * w) * Complex.I) •
      ((φ ((c + σ * y - c) / σ) / σ : ℝ) : ℂ)) = Complex.exp (↑(-2 * π * c * w) * Complex.I) *
        (Complex.exp (↑(-2 * π * y * (σ * w)) * Complex.I) • (φ y : ℂ)) := by
    intro y
    have hy : (c + σ * y - c) / σ = y := by field_simp; ring
    have he : Complex.exp (↑(-2 * π * (c + σ * y) * w) * Complex.I) =
        Complex.exp (↑(-2 * π * c * w) * Complex.I) *
          Complex.exp (↑(-2 * π * y * (σ * w)) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hy, he, smul_eq_mul, smul_eq_mul, Complex.real_smul, Complex.ofReal_div]
    calc (σ : ℂ) * (Complex.exp (↑(-2 * π * c * w) * Complex.I) *
          Complex.exp (↑(-2 * π * y * (σ * w)) * Complex.I) * ((φ y : ℂ) / σ))
        = Complex.exp (↑(-2 * π * c * w) * Complex.I) *
          (Complex.exp (↑(-2 * π * y * (σ * w)) * Complex.I) * (φ y : ℂ)) * ((σ : ℂ) / σ) := by
          ring
      _ = _ := by rw [div_self hσc, mul_one]
  rw [fourier_real_eq_integral_exp_smul, fourier_real_eq_integral_exp_smul, key,
    ← integral_smul, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ hpt)

theorem Gfun_hasDerivAt (hφ : GoodBump φ) {σ : ℝ} (hσ : 0 < σ) (a b v : ℝ) :
    HasDerivAt (Gfun φ σ a b) (φ ((v - a) / σ) / σ - φ ((v - b) / σ) / σ) v := by
  have h : ∀ c, HasDerivAt (fun v => cdf φ ((v - c) / σ)) (φ ((v - c) / σ) / σ) v := by
    intro c
    have h1 := (cdf_hasDerivAt hφ ((v - c) / σ)).comp v
      (((hasDerivAt_id v).sub_const c).div_const σ)
    simp only [Function.comp_def, id] at h1
    convert h1 using 1; field_simp
  exact (h a).sub (h b)

/-- `2πiw 𝓕G(w) = (e^{-2πiaw} - e^{-2πibw}) 𝓕φ(σw)` (PDF p. 15). -/
theorem fourier_Gfun_eq (hφ : GoodBump φ) {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) (w : ℝ) :
    (2 * π * Complex.I * w) * 𝓕 (fun v => (Gfun φ σ a b v : ℂ)) w =
      (Complex.exp (↑(-2 * π * a * w) * Complex.I) -
        Complex.exp (↑(-2 * π * b * w) * Complex.I)) * 𝓕 (fun x => (φ x : ℂ)) (σ * w) := by
  have hd : ∀ v, HasDerivAt (fun v => (Gfun φ σ a b v : ℂ))
      ((φ ((v - a) / σ) / σ - φ ((v - b) / σ) / σ : ℝ) : ℂ) v :=
    fun v => (Gfun_hasDerivAt hφ hσ a b v).ofReal_comp
  have hderiv : deriv (fun v => (Gfun φ σ a b v : ℂ)) = fun v =>
      ((φ ((v - a) / σ) / σ : ℝ) : ℂ) - ((φ ((v - b) / σ) / σ : ℝ) : ℂ) := by
    funext v; rw [(hd v).deriv]; push_cast; ring
  have hdi : Integrable (deriv (fun v => (Gfun φ σ a b v : ℂ))) := by
    rw [hderiv]; exact (rho_integrable hφ hσ a).sub (rho_integrable hφ hσ b)
  have hF := congrFun (Real.fourier_deriv (Gfun_integrable hφ hσ hab)
    (fun v => (hd v).differentiableAt) hdi) w
  rw [hderiv] at hF
  have hsub : 𝓕 (fun v => ((φ ((v - a) / σ) / σ : ℝ) : ℂ) - ((φ ((v - b) / σ) / σ : ℝ) : ℂ)) w =
      𝓕 (fun v => ((φ ((v - a) / σ) / σ : ℝ) : ℂ)) w -
        𝓕 (fun v => ((φ ((v - b) / σ) / σ : ℝ) : ℂ)) w := by
    simp only [Real.fourier_eq, smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff w).2 (rho_integrable hφ hσ a))
      ((Real.fourierIntegral_convergent_iff w).2 (rho_integrable hφ hσ b))
  rw [← smul_eq_mul, ← hF, hsub, fourier_rho φ hσ, fourier_rho φ hσ, sub_mul]

theorem norm_cexp_sub_le (a b w : ℝ) :
    ‖Complex.exp (↑(-2 * π * a * w) * Complex.I) - Complex.exp (↑(-2 * π * b * w) * Complex.I)‖
      ≤ 2 * π * |w| * |b - a| := by
  have he : Complex.exp (↑(-2 * π * a * w) * Complex.I) =
      Complex.exp (↑(-2 * π * b * w) * Complex.I) *
        Complex.exp (Complex.I * ↑(2 * π * (b - a) * w)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [he, ← mul_sub_one, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos pi_pos]
  ring

theorem norm_cexp_sub_le_two (a b w : ℝ) :
    ‖Complex.exp (↑(-2 * π * a * w) * Complex.I) - Complex.exp (↑(-2 * π * b * w) * Complex.I)‖
      ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num

/-- `∫₀^∞ |ψ'(u)| du = ∫_ℝ |G'(v)| dv = 2`: `G' = ρ_σ(· - a) - ρ_σ(· - b)` with disjoint supports
(PDF p. 15). -/
theorem psiFun_tv (hφ : GoodBump φ) {σ a b : ℝ} (hσ : 0 < σ) (hab : a + 2 * σ < b) :
    ∫ u in Ioi (0 : ℝ), |deriv (psiFun φ σ a b) u| = 2 := by
  set D : ℝ → ℝ := fun v => φ ((v - -b) / σ) / σ - φ ((v - -a) / σ) / σ with hD
  have hder : ∀ u : ℝ, 0 < u → HasDerivAt (psiFun φ σ a b) (D (-Real.log u) * -u⁻¹) u := by
    intro u hu
    exact (Gfun_hasDerivAt hφ hσ (-b) (-a) (-Real.log u)).comp u
      (Real.hasDerivAt_log hu.ne').neg
  have h1 : ∫ u in Ioi (0 : ℝ), |deriv (psiFun φ σ a b) u| =
      ∫ u in Ioi (0 : ℝ), u⁻¹ • |D (-Real.log u)| := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
    rw [(hder u hu).deriv, abs_mul, abs_neg, abs_inv, abs_of_pos hu, smul_eq_mul, mul_comm]
  have h2 := integral_comp_log_Ioi_zero (fun y => |D (-y)|)
  have h3 := integral_neg_eq_self (fun y => |D y|) volume
  have hdisj : ∀ v, |D v| = φ ((v - -b) / σ) / σ + φ ((v - -a) / σ) / σ := by
    intro v
    have hn1 := hφ.2.1 ((v - -b) / σ)
    have hn2 := hφ.2.1 ((v - -a) / σ)
    by_cases h : (v - -b) / σ ∈ Ioo (-1 : ℝ) 1
    · have : φ ((v - -a) / σ) = 0 := by
        apply hφ.2.2.1; intro h'
        have e1 := h.2; have e2 := h'.1
        rw [lt_div_iff₀ hσ] at e2; rw [div_lt_iff₀ hσ] at e1
        linarith
      rw [hD]; simp only [this, zero_div, sub_zero, add_zero]
      exact abs_of_nonneg (div_nonneg hn1 hσ.le)
    · rw [hD]; simp only [hφ.2.2.1 _ h, zero_div, zero_sub, zero_add, abs_neg]
      exact abs_of_nonneg (div_nonneg hn2 hσ.le)
  have hρ1 : ∀ c, ∫ v, φ ((v - c) / σ) / σ = 1 := by
    intro c
    rw [integral_div, integral_sub_right_eq_self (fun v => φ (v / σ)) c, Measure.integral_comp_div,
      hφ.2.2.2.1, abs_of_pos hσ, smul_eq_mul, mul_one, div_self hσ.ne']
  have hρi : ∀ c, Integrable (fun v => φ ((v - c) / σ) / σ) := fun c =>
    ((hφ.integrable.comp_div hσ.ne').comp_sub_right c).div_const σ
  rw [h1, h2, h3, integral_congr_ae (ae_of_all _ hdisj), integral_add (hρi _) (hρi _), hρ1, hρ1]
  norm_num

/-- `|𝓕 G(w)| ≤ |I| |φ̂(σ w)|`: from `2πiw 𝓕G(w) = (e^{-2πiaw} - e^{-2πibw}) 𝓕φ(σw)`
(PDF p. 15). -/
theorem fourier_Gfun_le (hφ : GoodBump φ) {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) (w : ℝ) :
    ‖𝓕 (fun v => (Gfun φ σ a b v : ℂ)) w‖ ≤ (b - a) * ‖𝓕 (fun x => (φ x : ℂ)) (σ * w)‖ := by
  have hcont : ∀ {f : ℝ → ℂ}, Integrable f → Continuous (𝓕 f) := fun hf =>
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  have key : ∀ w : ℝ, w ≠ 0 → ‖𝓕 (fun v => (Gfun φ σ a b v : ℂ)) w‖ ≤
      (b - a) * ‖𝓕 (fun x => (φ x : ℂ)) (σ * w)‖ := by
    intro w hw
    have h := congrArg norm (fourier_Gfun_eq hφ hσ hab w)
    rw [norm_mul, norm_two_pi_I_mul, norm_mul] at h
    have hE := norm_cexp_sub_le a b w
    rw [abs_of_nonneg (by linarith : 0 ≤ b - a)] at hE
    have hpos : 0 < 2 * π * |w| := by have := abs_pos.2 hw; positivity
    refine le_of_mul_le_mul_left ?_ hpos
    rw [h]
    calc _ ≤ 2 * π * |w| * (b - a) * ‖𝓕 (fun x => (φ x : ℂ)) (σ * w)‖ :=
          mul_le_mul_of_nonneg_right hE (norm_nonneg _)
      _ = _ := by ring
  have hc1 : Continuous (fun w => ‖𝓕 (fun v => (Gfun φ σ a b v : ℂ)) w‖) :=
    (hcont (Gfun_integrable hφ hσ hab)).norm
  have hc2 : Continuous (fun w => (b - a) * ‖𝓕 (fun x => (φ x : ℂ)) (σ * w)‖) :=
    continuous_const.mul ((hcont hφ.integrable.ofReal).comp
      (continuous_const.mul continuous_id)).norm
  have hcl := (isClosed_le hc1 hc2).closure_subset_iff.2 (fun w (hw : w ∈ ({0}ᶜ : Set ℝ)) =>
    key w hw)
  rw [(dense_compl_singleton (0 : ℝ)).closure_eq] at hcl
  exact hcl (mem_univ w)

/-- `|𝓕 G(w)| ≤ |φ̂(σ w)| / (π |w|)` (the `2/|t|` bound of PDF p. 15). -/
theorem fourier_Gfun_le_div_pi_abs (hφ : GoodBump φ) {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) {w : ℝ}
    (hw : w ≠ 0) :
    ‖𝓕 (fun v => (Gfun φ σ a b v : ℂ)) w‖ ≤ ‖𝓕 (fun x => (φ x : ℂ)) (σ * w)‖ / (π * |w|) := by
  have h := congrArg norm (fourier_Gfun_eq hφ hσ hab w)
  rw [norm_mul, norm_two_pi_I_mul, norm_mul] at h
  have hE := norm_cexp_sub_le_two a b w
  have hpos : 0 < π * |w| := by have := abs_pos.2 hw; positivity
  rw [le_div_iff₀ hpos]
  nlinarith [norm_nonneg (𝓕 (fun x => (φ x : ℂ)) (σ * w))]

theorem GoodBump.norm_fourier_le_one (hφ : GoodBump φ) (w : ℝ) :
    ‖𝓕 (fun x => (φ x : ℂ)) w‖ ≤ 1 := by
  obtain ⟨-, hnn, -, hint, -⟩ := hφ
  calc ‖𝓕 (fun x => (φ x : ℂ)) w‖ ≤ ∫ x, ‖(φ x : ℂ)‖ := norm_fourier_le_integral_norm _ _
    _ = ∫ x, φ x := by congr 1; funext x; simp [abs_of_nonneg (hnn x)]
    _ = 1 := hint

theorem continuous_mellin_psiFun (hφ : GoodBump φ) {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) :
    Continuous (fun t : ℝ => mellin (fun u => (psiFun φ σ a b u : ℂ)) (Complex.I * t)) := by
  rw [show (fun t : ℝ => mellin (fun u => (psiFun φ σ a b u : ℂ)) (Complex.I * t)) =
    fun t => 𝓕 (fun v => (Gfun φ σ (-b) (-a) v : ℂ)) (t / (2 * π)) from
    funext fun t => mellin_psiFun φ σ a b t]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (Gfun_integrable hφ hσ (neg_le_neg hab))).comp
    (continuous_id.div_const _)

/-- `|ψ̂(it)| ≤ |I| min(1, 2e⁶ exp(-√(σ|t|)/10))` (PDF p. 15). -/
theorem mellin_psiFun_le (hφ : GoodBump φ) {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) (t : ℝ) :
    ‖mellin (fun u => (psiFun φ σ a b u : ℂ)) (Complex.I * t)‖ ≤
      (b - a) * min 1 (2 * exp 6 * exp (-sqrt (σ * |t|) / 10)) := by
  rw [mellin_psiFun]
  have h := fourier_Gfun_le hφ hσ (neg_le_neg hab) (t / (2 * π))
  rw [show -a - -b = b - a by ring] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  refine le_min (hφ.norm_fourier_le_one _) ((hφ.2.2.2.2 _).trans_eq ?_)
  rw [two_pi_abs_sigma_mul hσ]

/-- `|ψ̂(it)| ≤ (2/|t|) min(1, 2e⁶ exp(-√(σ|t|)/10))` (PDF p. 15). -/
theorem mellin_psiFun_le_two_div_abs (hφ : GoodBump φ) {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b)
    {t : ℝ}
    (ht : t ≠ 0) :
    ‖mellin (fun u => (psiFun φ σ a b u : ℂ)) (Complex.I * t)‖ ≤
      2 / |t| * min 1 (2 * exp 6 * exp (-sqrt (σ * |t|) / 10)) := by
  rw [mellin_psiFun]
  have hw : t / (2 * π) ≠ 0 := div_ne_zero ht (by positivity)
  have h := fourier_Gfun_le_div_pi_abs hφ hσ (neg_le_neg hab) hw
  have hpi : π * |t / (2 * π)| = |t| / 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]; field_simp
  rw [hpi] at h
  refine h.trans ?_
  rw [show ‖𝓕 (fun x => (φ x : ℂ)) (σ * (t / (2 * π)))‖ / (|t| / 2) =
      2 / |t| * ‖𝓕 (fun x => (φ x : ℂ)) (σ * (t / (2 * π)))‖ by rw [div_div_eq_mul_div]; ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_min (hφ.norm_fourier_le_one _) ((hφ.2.2.2.2 _).trans_eq ?_)
  rw [two_pi_abs_sigma_mul hσ]

/-- Mellin (= Fourier) inversion, pointwise since `ψ` is smooth (PDF p. 15). -/
theorem psiFun_inversion (hφ : GoodBump φ) {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b)
    (hint : Integrable (fun t : ℝ => mellin (fun u => (psiFun φ σ a b u : ℂ)) (Complex.I * t)))
    {u : ℝ} (hu : 0 < u) :
    (psiFun φ σ a b u : ℂ) = (1 / (2 * π)) * ∫ t : ℝ,
      mellin (fun u => (psiFun φ σ a b u : ℂ)) (Complex.I * t) * (u : ℂ) ^ (-(Complex.I * t)) := by
  set f : ℝ → ℂ := fun u => (psiFun φ σ a b u : ℂ) with hfdef
  have hcont : ContinuousOn f (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn (psiFun_contDiffOn hφ σ a b).continuousOn
  have hK : Icc (exp (a - σ)) (exp (b + σ)) ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le (exp_pos _) hx.1
  have hzero : ∀ x ∈ Ioi (0 : ℝ) \ Icc (exp (a - σ)) (exp (b + σ)), f x = 0 := by
    rintro x ⟨hx0, hxK⟩
    simp only [hfdef, Complex.ofReal_eq_zero]
    apply psiFun_eq_zero hφ hσ hab
    rw [log_mem_Ioo_iff hx0]; exact fun h => hxK (Ioo_subset_Icc_self h)
  have hc1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ ((-1 : ℂ))) (Icc (exp (a - σ)) (exp (b + σ))) :=
    fun t ht => (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (hK ht).ne')).continuousWithinAt
  have hmc : MellinConvergent f ((0 : ℝ) : ℂ) := by
    unfold MellinConvergent
    rw [Complex.ofReal_zero, zero_sub]
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := Icc (exp (a - σ)) (exp (b + σ))) ?_
      measurableSet_Ioi ?_
    · exact (hc1.smul (hcont.mono hK)).integrableOn_compact isCompact_Icc
    · intro x hx; rw [hzero x hx, smul_zero]
  have hvi : Complex.VerticalIntegrable (mellin f) (0 : ℝ) := by
    unfold Complex.VerticalIntegrable
    refine hint.congr (ae_of_all _ fun y => ?_)
    simp only
    congr 1; push_cast; ring
  have hfx : ContinuousAt f u := hcont.continuousAt (Ioi_mem_nhds hu)
  show f u = _
  rw [← mellinInv_mellin_eq 0 f hu hmc hvi hfx, mellinInv, Complex.real_smul]
  push_cast
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [zero_add, smul_eq_mul]
  rw [mul_comm, mul_comm (y : ℂ) Complex.I]

end

/-! ### The numerical integrals (PDF pp. 15–16) -/

section numeric
variable {δ₁ η₁ σ : ℝ} {f : ℝ → ℝ}

/-- `F(x) = -2(1 + a√x)/a² · e^{-a√x}` is an antiderivative of `e^{-a√x}` on `x > 0`. -/
theorem hasDerivAt_expSqrt_anti {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun x => -2 * (1 + a * sqrt x) / a ^ 2 * exp (-a * sqrt x))
      (exp (-a * sqrt x)) x := by
  have hs : HasDerivAt sqrt (1 / (2 * sqrt x)) x := by
    have := Real.hasDerivAt_sqrt hx.ne'
    simpa [one_div] using this
  have hsx : 0 < sqrt x := Real.sqrt_pos.2 hx
  have h1 := ((((hs.const_mul a).const_add 1).const_mul (-2)).div_const (a ^ 2)).mul
    ((hs.const_mul (-a)).exp)
  convert h1 using 1
  field_simp
  ring

theorem tendsto_expSqrt_anti {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun x => -2 * (1 + a * sqrt x) / a ^ 2 * exp (-a * sqrt x)) Filter.atTop
      (nhds 0) := by
  have hy : Filter.Tendsto (fun x => a * sqrt x) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.const_mul_atTop ha
  have h0 := (Real.tendsto_exp_neg_atTop_nhds_zero.add
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).comp hy
  have h2 := h0.const_mul (-2 / a ^ 2)
  simp only [zero_add, mul_zero] at h2
  refine h2.congr fun x => ?_
  simp only [Function.comp_apply, pow_one, neg_mul]
  ring

/-- `∫_T^∞ e^{-a√t} dt = 2(1 + a√T)/a² · e^{-a√T}` (PDF p. 15). -/
theorem integral_expSqrt {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) :
    IntegrableOn (fun x => exp (-a * sqrt x)) (Ioi T) ∧
      ∫ x in Ioi T, exp (-a * sqrt x) = 2 * (1 + a * sqrt T) / a ^ 2 * exp (-a * sqrt T) := by
  have hcont : ContinuousWithinAt (fun x => -2 * (1 + a * sqrt x) / a ^ 2 * exp (-a * sqrt x))
      (Ici T) T := by
    apply Continuous.continuousWithinAt; fun_prop
  have hder : ∀ x ∈ Ioi T, HasDerivAt
      (fun x => -2 * (1 + a * sqrt x) / a ^ 2 * exp (-a * sqrt x)) (exp (-a * sqrt x)) x :=
    fun x hx => hasDerivAt_expSqrt_anti ha (lt_of_le_of_lt hT hx)
  have hpos : ∀ x ∈ Ioi T, 0 ≤ exp (-a * sqrt x) := fun x _ => (exp_pos _).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hder hpos (tendsto_expSqrt_anti ha), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hder hpos (tendsto_expSqrt_anti ha)]
  ring

theorem integrable_comp_abs_of {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    Integrable (fun x => g |x|) := by
  have hf : IntegrableOn (fun x => g |x|) (Ioi 0) :=
    hg.congr_fun (fun x (hx : 0 < x) => by simp only [abs_of_pos hx]) measurableSet_Ioi
  have int_Iic : IntegrableOn (fun x ↦ g |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact int_Iic.union hf

theorem exp_sqrt_sigma_abs {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    exp (-sqrt (σ * |t|) / 10) = exp (-(sqrt σ / 10) * sqrt |t|) := by
  rw [Real.sqrt_mul hσ.le]; ring_nf

theorem numeric_integrable (hδ : 0 < δ₁) (hσ : 0 < σ) (hf : Continuous f) (h0 : ∀ t, 0 ≤ f t)
    (h1 : ∀ t, f t ≤ 2 * δ₁ * min 1 (2 * exp 6 * exp (-sqrt (σ * |t|) / 10))) :
    Integrable f := by
  have ha : 0 < sqrt σ / 10 := by have := Real.sqrt_pos.2 hσ; positivity
  have hI := integrable_comp_abs_of (integral_expSqrt ha le_rfl).1
  refine (hI.const_mul (2 * δ₁ * (2 * exp 6))).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (h0 t)]
  calc f t ≤ 2 * δ₁ * min 1 (2 * exp 6 * exp (-sqrt (σ * |t|) / 10)) := h1 t
    _ ≤ 2 * δ₁ * (2 * exp 6 * exp (-sqrt (σ * |t|) / 10)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    _ = _ := by rw [exp_sqrt_sigma_abs hσ]; ring

theorem setIntegral_Ioc_const {A : ℝ} (hA : 0 ≤ A) (c : ℝ) : ∫ _ in Ioc 0 A, c = A * c := by
  rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hA, smul_eq_mul]

theorem setIntegral_Ioc_two_div {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    ∫ x in Ioc A B, 2 * (1 / x) = 2 * log (B / A) := by
  rw [← intervalIntegral.integral_of_le hAB, intervalIntegral.integral_const_mul,
    integral_one_div_of_pos hA (lt_of_lt_of_le hA hAB)]

/-- The numerical constant of the three-range split: with `y = √20`,
`2(2 + 2(ln 4000 + L) + (2/5)e⁶(1 + y)e^{-y}) ≤ 120 + 4L` (PDF p. 15). -/
theorem total_arith {y L : ℝ} (hy0 : 0 ≤ y) (hy2 : y ^ 2 = 20) :
    2 * (2 + (2 * (log 4000 + L) + 2 * exp 6 * (1 + y) * exp (-y) / 5)) ≤ 120 + 4 * L := by
  have hy4 : 4 ≤ y := by nlinarith
  have hy5 : y ≤ 5 := by nlinarith
  have hlog4000 : log 4000 ≤ 8.4 := by
    have h12 : log 4000 ≤ log (2 ^ 12) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h12
    have := Real.log_two_lt_d9
    push_cast at h12
    linarith
  have hexp : exp 6 * exp (-y) ≤ exp 2 := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have he2 : exp 2 ≤ 7.4 := by
    have h1' := Real.exp_one_lt_d9
    have h2' : exp 2 = exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2']; nlinarith [Real.exp_pos 1]
  have h6 : 0 ≤ exp 6 * exp (-y) := by positivity
  have : 2 * exp 6 * (1 + y) * exp (-y) / 5 = 2 * (1 + y) * (exp 6 * exp (-y)) / 5 := by ring
  rw [this]
  nlinarith

/-- Three ranges `|t| ≤ 1/δ₁`, `1/δ₁ < |t| ≤ 2000/σ`, `|t| > 2000/σ` give
`4 + 4 ln(4000/η₁) + 80 < 120 + 4 ln(1/η₁)` (PDF p. 15). -/
theorem numeric_total (hδ : δ₁ ∈ Ioc 0 (1 / 2)) (hη : η₁ ∈ Ioc 0 (1 / 8))
    (hσ : σ = η₁ * δ₁ / 2) (hf : Continuous f) (h0 : ∀ t, 0 ≤ f t)
    (h1 : ∀ t, f t ≤ 2 * δ₁ * min 1 (2 * exp 6 * exp (-sqrt (σ * |t|) / 10)))
    (h2 : ∀ t, t ≠ 0 → f t ≤ 2 / |t| * min 1 (2 * exp 6 * exp (-sqrt (σ * |t|) / 10))) :
    ∫ t, f t ≤ 120 + 4 * log (1 / η₁) := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  obtain ⟨hη0, hη1⟩ := hη
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hfi : Integrable f := numeric_integrable hδ0 hσ0 hf h0 h1
  obtain ⟨a, ha_def⟩ : ∃ a, a = sqrt σ / 10 := ⟨_, rfl⟩
  have ha : 0 < a := by have := Real.sqrt_pos.2 hσ0; rw [ha_def]; positivity
  have ha2 : a ^ 2 = σ / 100 := by rw [ha_def, div_pow, Real.sq_sqrt hσ0.le]; norm_num
  obtain ⟨A, hA⟩ : ∃ A, A = 1 / δ₁ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2000 / σ := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hB0 : 0 < B := by rw [hB]; positivity
  have hAB : A ≤ B := by
    rw [hA, hB, div_le_div_iff₀ hδ0 hσ0, hσ]; nlinarith
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * exp 6 := ⟨_, rfl⟩
  rw [← hK] at h1 h2
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun x =>
      if x ≤ A then 2 * δ₁ else if x ≤ B then 2 * (1 / x) else 2 * K / B * exp (-a * sqrt x) :=
    ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  have hmin0 : ∀ t : ℝ, 0 ≤ min 1 (K * exp (-sqrt (σ * |t|) / 10)) := fun t =>
    le_min zero_le_one (by positivity)
  have hmin1 : ∀ t : ℝ, min 1 (K * exp (-sqrt (σ * |t|) / 10)) ≤ 1 := fun t => min_le_left _ _
  have hmin2 : ∀ t : ℝ, min 1 (K * exp (-sqrt (σ * |t|) / 10)) ≤ K * exp (-a * sqrt |t|) :=
    fun t => (min_le_right _ _).trans_eq (by rw [exp_sqrt_sigma_abs hσ0, ha_def])
  have hpt : ∀ t, f t ≤ h |t| := by
    intro t
    by_cases c1 : |t| ≤ A
    · simp only [hh, c1, ↓reduceIte]
      exact (h1 t).trans (mul_le_of_le_one_right (by linarith) (hmin1 t))
    have ht : t ≠ 0 := fun ht => by rw [ht, abs_zero] at c1; exact c1 hA0.le
    by_cases c2 : |t| ≤ B
    · simp only [hh, c1, c2, ↓reduceIte]
      refine (h2 t ht).trans ?_
      rw [← div_eq_mul_one_div]
      exact mul_le_of_le_one_right (by positivity) (hmin1 t)
    · simp only [hh, c1, c2, ↓reduceIte]
      push Not at c2
      calc f t ≤ 2 / |t| * min 1 (K * exp (-sqrt (σ * |t|) / 10)) := h2 t ht
        _ ≤ 2 / B * (K * exp (-a * sqrt |t|)) :=
          mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hB0 c2.le) (hmin2 t) (hmin0 t)
            (by positivity)
        _ = 2 * K / B * exp (-a * sqrt |t|) := by ring
  have hg := integral_expSqrt ha hB0.le
  have e1 : EqOn (fun _ => 2 * δ₁) h (Ioc 0 A) := fun x hx => by
    simp only [hh, hx.2, ↓reduceIte]
  have e2 : EqOn (fun x => 2 * (1 / x)) h (Ioc A B) := fun x hx => by
    have : ¬ x ≤ A := not_le.2 hx.1
    simp only [hh, this, hx.2, ↓reduceIte]
  have e3 : EqOn (fun x => 2 * K / B * exp (-a * sqrt x)) h (Ioi B) := fun x (hx : B < x) => by
    have c1 : ¬ x ≤ A := not_le.2 (lt_of_le_of_lt hAB hx)
    have c2 : ¬ x ≤ B := not_le.2 hx
    simp only [hh, c1, c2, ↓reduceIte]
  have hI1 : IntegrableOn h (Ioc 0 A) :=
    IntegrableOn.congr_fun (((continuousOn_const (c := 2 * δ₁)).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self) e1 measurableSet_Ioc
  have hI2 : IntegrableOn h (Ioc A B) := by
    have hc : ContinuousOn (fun x : ℝ => 2 * (1 / x)) (Icc A B) :=
      continuousOn_const.mul (continuousOn_const.div continuousOn_id fun x hx =>
        (lt_of_lt_of_le hA0 hx.1).ne')
    exact IntegrableOn.congr_fun ((hc.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self) e2 measurableSet_Ioc
  have hI3 : IntegrableOn h (Ioi B) :=
    IntegrableOn.congr_fun (hg.1.const_mul (2 * K / B)) e3 measurableSet_Ioi
  have hsplit : Ioi (0 : ℝ) = Ioc 0 A ∪ (Ioc A B ∪ Ioi B) := by
    rw [Ioc_union_Ioi_eq_Ioi hAB, Ioc_union_Ioi_eq_Ioi hA0.le]
  have hIh : IntegrableOn h (Ioi 0) := by rw [hsplit]; exact hI1.union (hI2.union hI3)
  have hd1 : Disjoint (Ioc 0 A) (Ioc A B ∪ Ioi B) := Set.disjoint_left.2 fun x hx1 hx2 => by
    rcases hx2 with hx2 | hx2
    · exact absurd hx2.1 (not_lt.2 hx1.2)
    · exact absurd (lt_of_le_of_lt hAB (show B < x from hx2)) (not_lt.2 hx1.2)
  have hd2 : Disjoint (Ioc A B) (Ioi B) := Set.disjoint_left.2 fun x hx1 hx2 =>
    absurd (show B < x from hx2) (not_lt.2 hx1.2)
  have i1 : ∫ x in Ioc 0 A, h x = 2 := by
    rw [← setIntegral_congr_fun measurableSet_Ioc e1, setIntegral_Ioc_const hA0.le, hA]
    field_simp
  have i2 : ∫ x in Ioc A B, h x = 2 * log (B / A) := by
    rw [← setIntegral_congr_fun measurableSet_Ioc e2, setIntegral_Ioc_two_div hA0 hAB]
  have i3 : ∫ x in Ioi B, h x =
      2 * K / B * (2 * (1 + a * sqrt B) / a ^ 2 * exp (-a * sqrt B)) := by
    rw [← setIntegral_congr_fun measurableSet_Ioi e3, integral_const_mul, hg.2]
  obtain ⟨y, hy⟩ : ∃ y, y = a * sqrt B := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hab : a ^ 2 * B = 20 := by rw [ha2, hB]; field_simp; norm_num
  have hy2 : y ^ 2 = 20 := by rw [hy, mul_pow, Real.sq_sqrt hB0.le, hab]
  have hval : 2 * K / B * (2 * (1 + y) / a ^ 2 * exp (-y)) =
      2 * exp 6 * (1 + y) * exp (-y) / 5 := by
    have ha' : a ≠ 0 := ha.ne'
    have hB' : B ≠ 0 := hB0.ne'
    calc 2 * K / B * (2 * (1 + y) / a ^ 2 * exp (-y)) =
          4 * K * (1 + y) * exp (-y) / (a ^ 2 * B) := by field_simp; ring
      _ = _ := by rw [hab, hK]; ring
  have hBA : B / A = 4000 * (1 / η₁) := by rw [hA, hB, hσ]; field_simp; ring
  have hlog : log (B / A) = log 4000 + log (1 / η₁) := by
    rw [hBA, Real.log_mul (by norm_num) (by positivity)]
  calc ∫ t, f t ≤ ∫ t, h |t| := integral_mono hfi (integrable_comp_abs_of hIh) hpt
    _ = 2 * ∫ x in Ioi 0, h x := integral_comp_abs
    _ = 2 * ((∫ x in Ioc 0 A, h x) + ((∫ x in Ioc A B, h x) + ∫ x in Ioi B, h x)) := by
        rw [hsplit, setIntegral_union hd1 (measurableSet_Ioc.union measurableSet_Ioi) hI1
          (hI2.union hI3), setIntegral_union hd2 measurableSet_Ioi hI2 hI3]
    _ = 2 * (2 + (2 * (log 4000 + log (1 / η₁)) + 2 * exp 6 * (1 + y) * exp (-y) / 5)) := by
        rw [i1, i2, i3, neg_mul, ← hy, hval, hlog]
    _ ≤ 120 + 4 * log (1 / η₁) := total_arith hy0 hy2

/-- `∫_{|t|>T} |ψ̂| ≤ 8e⁶δ₁ (200/σ)(1 + √(σT)/10) e^{-√(σT)/10}` (PDF p. 15). -/
theorem numeric_tail (hδ : δ₁ ∈ Ioc 0 (1 / 2)) (hη : η₁ ∈ Ioc 0 (1 / 8))
    (hσ : σ = η₁ * δ₁ / 2) (hf : Continuous f) (h0 : ∀ t, 0 ≤ f t)
    (h1 : ∀ t, f t ≤ 2 * δ₁ * min 1 (2 * exp 6 * exp (-sqrt (σ * |t|) / 10)))
    (T : ℝ) (hT : 2000 / σ ≤ T) :
    ∫ t in {t : ℝ | T < |t|}, f t ≤
      10 ^ 6 * δ₁ / σ * (1 + sqrt (σ * T)) * exp (-sqrt (σ * T) / 10) := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hσ0 : 0 < σ := by rw [hσ]; have := hη.1; positivity
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  have hfi : Integrable f := numeric_integrable hδ0 hσ0 hf h0 h1
  obtain ⟨a, ha_def⟩ : ∃ a, a = sqrt σ / 10 := ⟨_, rfl⟩
  have ha : 0 < a := by have := Real.sqrt_pos.2 hσ0; rw [ha_def]; positivity
  have ha2 : a ^ 2 = σ / 100 := by rw [ha_def, div_pow, Real.sq_sqrt hσ0.le]; norm_num
  have haT : a * sqrt T = sqrt (σ * T) / 10 := by rw [ha_def, Real.sqrt_mul hσ0.le]; ring
  obtain ⟨g, hg_def⟩ : ∃ g : ℝ → ℝ, g = fun x => exp (-a * sqrt x) := ⟨_, rfl⟩
  have hg := integral_expSqrt ha hT0
  rw [← hg_def] at hg
  have hI : Integrable (fun x => g |x|) :=
    integrable_comp_abs_of (by rw [hg_def]; exact (integral_expSqrt ha le_rfl).1)
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * δ₁ * (2 * exp 6) := ⟨_, rfl⟩
  have hfle : ∀ t, f t ≤ C * g |t| := fun t => by
    calc f t ≤ 2 * δ₁ * min 1 (2 * exp 6 * exp (-sqrt (σ * |t|) / 10)) := h1 t
      _ ≤ 2 * δ₁ * (2 * exp 6 * exp (-sqrt (σ * |t|) / 10)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = C * g |t| := by rw [exp_sqrt_sigma_abs hσ0, hC, hg_def, ha_def]; ring
  have hmeas : MeasurableSet {t : ℝ | T < |t|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hsym : ∫ t in {t : ℝ | T < |t|}, g |t| = 2 * ∫ x in Ioi T, g x := by
    rw [← integral_indicator hmeas]
    have : (fun t => {t : ℝ | T < |t|}.indicator (fun t => g |t|) t) =
        fun t => (Ioi T).indicator g |t| := by
      funext t; simp only [indicator, mem_ofPred_eq, mem_Ioi]
    rw [this, integral_comp_abs (f := (Ioi T).indicator g),
      setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hT0]
  have he6 : exp 6 ≤ 625 := by
    have h1' := Real.exp_one_lt_d9
    have h2' : exp 6 = exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2']
    calc exp 1 ^ 6 ≤ 2.7182818286 ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le h1'.le 6
      _ ≤ 625 := by norm_num
  obtain ⟨X, hX⟩ : ∃ X, X = sqrt (σ * T) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; exact Real.sqrt_nonneg _
  rw [← hX]
  rw [← hX] at haT
  have hds : 0 < δ₁ / σ * exp (-X / 10) := by positivity
  have hfin : C * (2 * (2 * (1 + a * sqrt T) / a ^ 2 * exp (-a * sqrt T))) =
      (1600 * exp 6) * (1 + X / 10) * (δ₁ / σ * exp (-X / 10)) := by
    rw [neg_mul, haT, ha2, hC, neg_div]; field_simp; ring
  calc ∫ t in {t : ℝ | T < |t|}, f t ≤ ∫ t in {t : ℝ | T < |t|}, C * g |t| :=
        setIntegral_mono_on hfi.integrableOn (hI.const_mul C).integrableOn hmeas
          (fun t _ => hfle t)
    _ = C * (2 * (2 * (1 + a * sqrt T) / a ^ 2 * exp (-a * sqrt T))) := by
        rw [integral_const_mul, hsym, hg.2]
    _ = (1600 * exp 6) * (1 + X / 10) * (δ₁ / σ * exp (-X / 10)) := hfin
    _ ≤ 10 ^ 6 * (1 + X) * (δ₁ / σ * exp (-X / 10)) := by
        apply mul_le_mul_of_nonneg_right _ hds.le
        nlinarith
    _ = 10 ^ 6 * δ₁ / σ * (1 + X) * exp (-X / 10) := by ring

end numeric

/-- Each of `ψ_±` satisfies the common properties, given `|I_±| = b - a ≤ 2δ₁` and `b - a > 2σ`. -/
theorem psiFun_common {φ : ℝ → ℝ} (hφ : GoodBump φ) {δ₁ η₁ a b : ℝ} (hδ : δ₁ ∈ Ioc 0 (1 / 2))
    (hη : η₁ ∈ Ioc 0 (1 / 8)) (hab : a + 2 * (η₁ * δ₁ / 2) < b) (hlen : b - a ≤ 2 * δ₁) :
    GevreyCutoffCommon δ₁ η₁ (psiFun φ (η₁ * δ₁ / 2) a b) := by
  have hσ : 0 < η₁ * δ₁ / 2 := by have := hδ.1; have := hη.1; positivity
  have hab' : a ≤ b := by linarith
  set σ := η₁ * δ₁ / 2 with hσdef
  set ψ := psiFun φ σ a b
  set f : ℝ → ℝ := fun t => ‖mellin (fun u => (ψ u : ℂ)) (Complex.I * t)‖ with hfdef
  have hfc : Continuous f := (continuous_mellin_psiFun hφ hσ hab').norm
  have h0 : ∀ t, 0 ≤ f t := fun t => norm_nonneg _
  have hm0 : ∀ t : ℝ, 0 ≤ min 1 (2 * exp 6 * exp (-sqrt (σ * |t|) / 10)) := fun t =>
    le_min zero_le_one (by positivity)
  have h1 : ∀ t, f t ≤ 2 * δ₁ * min 1 (2 * exp 6 * exp (-sqrt (σ * |t|) / 10)) := fun t =>
    (mellin_psiFun_le hφ hσ hab' t).trans (mul_le_mul_of_nonneg_right hlen (hm0 t))
  have h2 : ∀ t, t ≠ 0 → f t ≤ 2 / |t| * min 1 (2 * exp 6 * exp (-sqrt (σ * |t|) / 10)) :=
    fun t ht => mellin_psiFun_le_two_div_abs hφ hσ hab' ht
  have hfi : Integrable f := numeric_integrable hδ.1 hσ hfc h0 h1
  have hint : Integrable (fun t : ℝ => mellin (fun u => (ψ u : ℂ)) (Complex.I * t)) :=
    (integrable_norm_iff (continuous_mellin_psiFun hφ hσ hab').aestronglyMeasurable).1 hfi
  refine ⟨psiFun_contDiffOn hφ σ a b, fun u _ => psiFun_mem_Icc hφ hσ hab' u,
    psiFun_tv hφ hσ hab, fun t => ?_, fun u hu => psiFun_inversion hφ hσ hab' hint hu,
    numeric_total hδ hη rfl hfc h0 h1 h2, fun T hT => numeric_tail hδ hη rfl hfc h0 h1 T hT⟩
  calc f t ≤ 2 * δ₁ * min 1 (2 * exp 6 * exp (-sqrt (σ * |t|) / 10)) := h1 t
    _ ≤ 2 * δ₁ := mul_le_of_le_one_right (by linarith [hδ.1]) (min_le_left _ _)

end Gevrey

/-- **L3.1** Gevrey-2 cutoffs `ψ₋ ≤ 1_{[1,1+δ₁]} ≤ ψ₊`. -/
theorem lemma_3_1 (δ₁ η₁ : ℝ) (hδ : δ₁ ∈ Ioc 0 (1 / 2)) (hη : η₁ ∈ Ioc 0 (1 / 8)) :
    ∃ ψm ψp : ℝ → ℝ,
      GevreyCutoffCommon δ₁ η₁ ψm ∧ GevreyCutoffCommon δ₁ η₁ ψp ∧
      (∀ u, 0 < u → ψm u ≤ (Icc 1 (1 + δ₁)).indicator 1 u ∧
        (Icc 1 (1 + δ₁)).indicator 1 u ≤ ψp u) ∧
      (∀ u, 0 < u → ψm u ≠ 0 → u ∈ Icc 1 (1 + δ₁)) ∧
      (∀ u, 0 < u → ψp u ≠ 0 → u ∈ Icc (exp (-(η₁ * δ₁))) ((1 + δ₁) * exp (η₁ * δ₁))) ∧
      Icc (exp (-(η₁ * δ₁))) ((1 + δ₁) * exp (η₁ * δ₁)) ⊆ Icc (1 / 2) 2 ∧
      (∀ u, 0 < u → 0 ≤ ψp u - ψm u ∧
        ψp u - ψm u ≤ (Icc (exp (-(η₁ * δ₁))) (exp (η₁ * δ₁))).indicator 1 u +
          (Icc ((1 + δ₁) * exp (-(η₁ * δ₁))) ((1 + δ₁) * exp (η₁ * δ₁))).indicator 1 u) := by
  open Gevrey in
  obtain ⟨φ, hφ⟩ := Gevrey.exists_goodBump
  have hδ0 := hδ.1; have hδ1 := hδ.2; have hη0 := hη.1; have hη1 := hη.2
  set e := η₁ * δ₁ with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ δ₁ / 8 := by rw [he]; nlinarith
  set σ := e / 2 with hσdef
  have hσ : 0 < σ := by positivity
  set δ' := Real.log (1 + δ₁) with hδ'def
  have h1δ : 0 < 1 + δ₁ := by linarith
  have hexpδ' : exp δ' = 1 + δ₁ := Real.exp_log h1δ
  have hδ'le : δ' ≤ δ₁ := by have := Real.log_le_sub_one_of_pos h1δ; linarith
  have hδ'ge : 2 * δ₁ / 3 ≤ δ' := by
    have h := Real.one_sub_inv_le_log_of_pos h1δ
    have h' : 2 * δ₁ / 3 ≤ 1 - (1 + δ₁)⁻¹ := by
      rw [show 1 - (1 + δ₁)⁻¹ = δ₁ / (1 + δ₁) by field_simp; ring, le_div_iff₀ h1δ]
      nlinarith
    linarith
  have hm_ab : σ ≤ δ' - σ := by rw [hσdef]; linarith
  have hp_ab : -σ ≤ δ' + σ := by rw [hσdef]; linarith
  set ψm := Gevrey.psiFun φ σ σ (δ' - σ) with hψm
  set ψp := Gevrey.psiFun φ σ (-σ) (δ' + σ) with hψp
  have hmI : ∀ u, ψm u ∈ Icc 0 1 := Gevrey.psiFun_mem_Icc hφ hσ hm_ab
  have hpI : ∀ u, ψp u ∈ Icc 0 1 := Gevrey.psiFun_mem_Icc hφ hσ hp_ab
  have hm0 : ∀ u, ψm u ≠ 0 → Real.log u ∈ Ioo 0 δ' := by
    intro u h; by_contra hc; apply h; apply Gevrey.psiFun_eq_zero hφ hσ hm_ab
    rwa [show σ - σ = 0 by ring, show δ' - σ + σ = δ' by ring]
  have hm1 : ∀ u, Real.log u ∈ Icc e (δ' - e) → ψm u = 1 := by
    intro u h; apply Gevrey.psiFun_eq_one hφ hσ
    rwa [show σ + σ = e by rw [hσdef]; ring, show δ' - σ - σ = δ' - e by rw [hσdef]; ring]
  have hp0 : ∀ u, ψp u ≠ 0 → Real.log u ∈ Ioo (-e) (δ' + e) := by
    intro u h; by_contra hc; apply h; apply Gevrey.psiFun_eq_zero hφ hσ hp_ab
    rwa [show -σ - σ = -e by rw [hσdef]; ring, show δ' + σ + σ = δ' + e by rw [hσdef]; ring]
  have hp1 : ∀ u, Real.log u ∈ Icc 0 δ' → ψp u = 1 := by
    intro u h; apply Gevrey.psiFun_eq_one hφ hσ
    rwa [show -σ + σ = 0 by ring, show δ' + σ - σ = δ' by ring]
  have hexp_add : exp (δ' + e) = (1 + δ₁) * exp e := by rw [Real.exp_add, hexpδ']
  have hexp_sub : exp (δ' - e) = (1 + δ₁) * exp (-e) := by
    rw [sub_eq_add_neg, Real.exp_add, hexpδ']
  have hind : ∀ (s : Set ℝ) (u : ℝ), 0 ≤ s.indicator (1 : ℝ → ℝ) u := fun s u =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) u
  refine ⟨ψm, ψp, Gevrey.psiFun_common hφ hδ hη (by rw [hσdef]; linarith) (by linarith),
    Gevrey.psiFun_common hφ hδ hη (by rw [hσdef]; linarith) (by rw [hσdef]; linarith),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    constructor
    · by_cases h : u ∈ Icc 1 (1 + δ₁)
      · rw [indicator_of_mem h, Pi.one_apply]; exact (hmI u).2
      · rw [indicator_of_notMem h]
        by_contra hlt; push Not at hlt
        have := (log_mem_Ioo_iff hu).1 (hm0 u hlt.ne')
        rw [Real.exp_zero, hexpδ'] at this
        exact h (Ioo_subset_Icc_self this)
    · by_cases h : u ∈ Icc 1 (1 + δ₁)
      · rw [indicator_of_mem h, Pi.one_apply, hp1 u ?_]
        rw [log_mem_Icc_iff hu, Real.exp_zero, hexpδ']; exact h
      · rw [indicator_of_notMem h]; exact (hpI u).1
  · intro u hu h
    have := (log_mem_Ioo_iff hu).1 (hm0 u h)
    rw [Real.exp_zero, hexpδ'] at this
    exact Ioo_subset_Icc_self this
  · intro u hu h
    have := (log_mem_Ioo_iff hu).1 (hp0 u h)
    rw [hexp_add] at this
    exact Ioo_subset_Icc_self this
  · apply Icc_subset_Icc
    · have := Real.add_one_le_exp (-e); linarith
    · have h := Real.abs_exp_sub_one_sub_id_le (x := e) (by rw [abs_of_pos he0]; linarith)
      have h' := (abs_le.1 h).2
      nlinarith
  · intro u hu
    constructor
    · by_cases h : Real.log u ∈ Ioo 0 δ'
      · rw [hp1 u (Ioo_subset_Icc_self h)]; linarith [(hmI u).2]
      · have : ψm u = 0 := by by_contra hne; exact h (hm0 u hne)
        rw [this]; linarith [(hpI u).1]
    · by_cases h1 : Real.log u ∈ Icc (-e) e
      · have hu1 := (log_mem_Icc_iff hu).1 h1
        rw [indicator_of_mem hu1, Pi.one_apply]
        linarith [(hpI u).2, (hmI u).1, hind (Icc ((1 + δ₁) * exp (-e)) ((1 + δ₁) * exp e)) u]
      by_cases h2 : Real.log u ∈ Icc (δ' - e) (δ' + e)
      · have hu2 := (log_mem_Icc_iff hu).1 h2
        rw [hexp_add, hexp_sub] at hu2
        rw [indicator_of_mem hu2, Pi.one_apply]
        linarith [(hpI u).2, (hmI u).1, hind (Icc (exp (-e)) (exp e)) u]
      have hle : ψp u - ψm u ≤ 0 := by
        by_cases h3 : Real.log u ∈ Icc e (δ' - e)
        · rw [hm1 u h3]; linarith [(hpI u).2]
        · have : ψp u = 0 := by
            by_contra hne
            have h4 := hp0 u hne
            simp only [mem_Icc, mem_Ioo, not_and_or, not_le] at h1 h2 h3 h4
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
              linarith [h4.1, h4.2]
          rw [this]; linarith [(hmI u).1]
      linarith [hind (Icc (exp (-e)) (exp e)) u,
        hind (Icc ((1 + δ₁) * exp (-e)) ((1 + δ₁) * exp e)) u]

end IntegerFactorization
