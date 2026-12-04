module

public import IntegerFactorization.ClassicalInputs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Lemma 3.2 — explicit hybrid large sieve (PDF pp. 16–17) — item L3.2

Proof (PDF p. 16), with one change of route: the paper's Plancherel identity on `ℝ` for the
step function `g` is replaced by Parseval for Fourier series on an interval `(a, b]` containing
the support of `g` (`hasSum_sq_fourierCoeffOn`), averaged over the shifts `t ↦ t + 2πk/(b-a)`.
This gives the same bound `∫_{-U}^{U} |ĝ|² ≤ 2π ∫ |g|²`. We obtain the constant `45 < 120`.

* `sobolev_sup` — (3.1).
* `hasDerivAt_hybridSum` — `A'(χ, it) = A_{(-i ln n) a_n}(χ, it)`.
* `mean_value` — `∑_r ∑*_χ ∫_{-U}^{U} |A(χ,it)|² dt ≤ 15 (X + Q²U) ∑ |a_n|²` for `U ≥ 4`, from
  `stepG_fourier` (`ĝ = A · δ sinc(tδ/2)`, `δ = 1/U`), `sinc_lower`, `bessel_shift`,
  `stepG_LS` (Prop 2.6(4) pointwise in `η`) and `stepG_int`.
-/

namespace IntegerFactorization

open Real MeasureTheory

/-- `A(χ, it) = ∑_{n ≤ X} a_n χ(n) n^{−it}`. -/
noncomputable def hybridSum {r : ℕ} (X : ℕ) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ r) (t : ℝ) :
    ℂ :=
  ∑ n ∈ Finset.Icc 1 X, a n * χ (n : ZMod r) * (n : ℂ) ^ (-(Complex.I * t))

/-- The step function `g(η) = ∑_{n ≤ X} c_n 1[|ln n − η| ≤ δ/2]` (paper:
`∑_{|ln n−ξ| ≤ 1/(2U)} c_n`, PDF p. 16). -/
noncomputable def stepG (X : ℕ) (δ : ℝ) (c : ℕ → ℂ) (η : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, (Set.Icc (log n - δ / 2) (log n + δ / 2)).indicator (fun _ => c n) η

/-- Finite sums of interval-integrable real functions, in pointwise form. -/
lemma iiSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {A B : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume A B) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume A B := by
  have := IntervalIntegrable.sum s h
  convert this using 1
  ext x; simp

/-- `d/dt A(χ, it) = ∑ (−i ln n) a_n χ(n) n^{−it}` (PDF p. 16, `A′`). -/
lemma hasDerivAt_hybridSum {r : ℕ} (X : ℕ) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ r) (t : ℝ) :
    HasDerivAt (hybridSum X a χ)
      (hybridSum X (fun n => -(Complex.I * (Real.log n : ℂ)) * a n) χ t) t := by
  unfold hybridSum
  have hfun : (fun t : ℝ => ∑ n ∈
      Finset.Icc 1 X, a n * χ (n : ZMod r) * (n : ℂ) ^ (-(Complex.I * t)))
      = fun t : ℝ => ∑ n ∈ Finset.Icc 1 X, a n * χ (n : ZMod r) *
          Complex.exp ((Real.log n : ℂ) * (-(Complex.I * t))) := by
    funext t
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (n : ℂ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : n ≠ 0)
    rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.natCast_log]
  rw [hfun]
  refine HasDerivAt.fun_sum fun n hn => ?_
  have hn0 : (n : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : n ≠ 0)
  have hd : HasDerivAt (fun t : ℝ => (Real.log n : ℂ) * (-(Complex.I * t)))
      ((Real.log n : ℂ) * (-(Complex.I * 1))) t :=
    ((((hasDerivAt_id t).ofReal_comp).const_mul Complex.I).neg).const_mul _
  have := (hd.cexp).const_mul (a n * χ (n : ZMod r))
  convert this using 1
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.natCast_log]
  ring

/-- **(3.1)** Sobolev: for `F ∈ C¹`, `λ ≥ 1`, `|t₀| ≤ T`,
`|F(t₀)|² ≤ 2λ ∫_{-U}^{U} |F|² + λ⁻¹ ∫_{-U}^{U} |F′|²`, `U = T + 1` (PDF p. 16). -/
lemma sobolev_sup (F F' : ℝ → ℂ) (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F')
    (T lam : ℝ) (hlam : 1 ≤ lam) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (-T) T) :
    ‖F t₀‖ ^ 2 ≤ 2 * lam * (∫ t in (-(T + 1))..(T + 1), ‖F t‖ ^ 2) +
      lam⁻¹ * ∫ t in (-(T + 1))..(T + 1), ‖F' t‖ ^ 2 := by
  have hF0 : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
  have hlam0 : 0 < lam := by linarith
  set G' : ℝ → ℝ := fun t => 2 * inner ℝ (F t) (F' t) with hG'
  have hG'c : Continuous G' := continuous_const.mul (hF0.inner hF')
  set h : ℝ → ℝ := fun t => ‖F t‖ ^ 2 + (t - t₀ + 1) * G' t with hh
  have hH : ∀ t, HasDerivAt (fun t => (t - t₀ + 1) * ‖F t‖ ^ 2) (h t) t := by
    intro t
    have := (((hasDerivAt_id t).sub_const t₀).add_const 1).fun_mul (hF t).norm_sq
    convert this using 1
    · rfl
    · show ‖F t‖ ^ 2 + (t - t₀ + 1) * (2 * inner ℝ (F t) (F' t)) = _
      simp
  have hhc : Continuous h := (hF0.norm.pow 2).add ((by fun_prop : Continuous fun t : ℝ =>
    t - t₀ + 1).mul hG'c)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₀ - 1) (b := t₀)
    (fun t _ => hH t) (hhc.intervalIntegrable _ _)
  have hval : ‖F t₀‖ ^ 2 = ∫ t in (t₀ - 1)..t₀, h t := by rw [hftc]; simp
  set k : ℝ → ℝ := fun t => 2 * lam * ‖F t‖ ^ 2 + lam⁻¹ * ‖F' t‖ ^ 2 with hk
  have hkc : Continuous k :=
    (continuous_const.mul (hF0.norm.pow 2)).add (continuous_const.mul (hF'.norm.pow 2))
  have hpt : ∀ t ∈ Set.Icc (t₀ - 1) t₀, h t ≤ k t := by
    intro t ht
    have hw0 : 0 ≤ t - t₀ + 1 := by linarith [ht.1]
    have hw1 : t - t₀ + 1 ≤ 1 := by linarith [ht.2]
    have hin : |G' t| ≤ 2 * (‖F t‖ * ‖F' t‖) := by
      rw [hG', abs_mul, abs_two]
      gcongr
      exact abs_real_inner_le_norm _ _
    have hamgm : 2 * (‖F t‖ * ‖F' t‖) ≤ lam * ‖F t‖ ^ 2 + lam⁻¹ * ‖F' t‖ ^ 2 := by
      have h1 : 0 ≤ (lam * ‖F t‖ - ‖F' t‖) ^ 2 := sq_nonneg _
      have h2 : lam * (2 * (‖F t‖ * ‖F' t‖)) ≤ lam * (lam * ‖F t‖ ^ 2 + lam⁻¹ * ‖F' t‖ ^ 2) := by
        rw [mul_add, ← mul_assoc lam lam⁻¹, mul_inv_cancel₀ hlam0.ne']
        nlinarith
      exact le_of_mul_le_mul_left h2 hlam0
    have hwG : (t - t₀ + 1) * G' t ≤ |G' t| := by
      calc (t - t₀ + 1) * G' t ≤ (t - t₀ + 1) * |G' t| := by gcongr; exact le_abs_self _
        _ ≤ 1 * |G' t| := by gcongr
        _ = |G' t| := one_mul _
    have hF2 : ‖F t‖ ^ 2 ≤ lam * ‖F t‖ ^ 2 := le_mul_of_one_le_left (by positivity) hlam
    simp only [hh, hk]
    linarith
  have hab : -(T + 1) ≤ t₀ - 1 := by linarith [ht₀.1]
  have hknn : ∀ t, 0 ≤ k t := fun t => by simp only [hk]; positivity
  calc ‖F t₀‖ ^ 2 = ∫ t in (t₀ - 1)..t₀, h t := hval
    _ ≤ ∫ t in (t₀ - 1)..t₀, k t :=
        intervalIntegral.integral_mono_on (by linarith) (hhc.intervalIntegrable _ _)
          (hkc.intervalIntegrable _ _) hpt
    _ ≤ ∫ t in (-(T + 1))..(T + 1), k t :=
        intervalIntegral.integral_mono_interval hab (by linarith) (by linarith [ht₀.2])
          (Filter.Eventually.of_forall hknn) (hkc.intervalIntegrable _ _)
    _ = _ := by
        simp only [hk]
        rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
        · exact (continuous_const.mul (hF0.norm.pow 2)).intervalIntegrable _ _
        · exact (continuous_const.mul (hF'.norm.pow 2)).intervalIntegrable _ _

/-- `sinc x ≥ 15/16` for `|x| ≤ 1/2` (paper: `|K̂_U| ≥ 9/10`, PDF p. 16). -/
lemma sinc_lower {x : ℝ} (hx : |x| ≤ 1 / 2) : 15 / 16 ≤ sinc x := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp; norm_num
  wlog hpos : 0 < x generalizing x
  · have hneg : 0 < -x := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) h0)
    have := this (x := -x) (by rwa [abs_neg]) (neg_ne_zero.mpr h0) hneg
    rwa [sinc_neg] at this
  rw [sinc_of_ne_zero h0, le_div_iff₀ hpos]
  have h1 := sin_gt_sub_cube hpos
  have h2 : x ≤ 1 / 2 := (le_abs_self x).trans hx
  have h3 : x ^ 3 ≤ x * (1 / 4) := by
    have : x * x ≤ 1 / 4 := by nlinarith
    nlinarith
  linarith

/-- `∫_{L−δ/2}^{L+δ/2} e^{−iηt} dη = e^{−iLt} δ sinc(tδ/2)`. -/
lemma integral_exp_seg (L δ t : ℝ) :
    ∫ η in (L - δ / 2)..(L + δ / 2), Complex.exp (-(η * t * Complex.I)) =
      Complex.exp (-(L * t * Complex.I)) * (δ * sinc (t * δ / 2) : ℝ) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp
  have hc : (-(t * Complex.I) : ℂ) ≠ 0 := by
    simp [Complex.ofReal_ne_zero.mpr ht, Complex.I_ne_zero]
  have hfun : (fun η : ℝ => Complex.exp (-(η * t * Complex.I))) =
      fun η : ℝ => Complex.exp (-(t * Complex.I) * η) := by
    funext η; ring_nf
  rw [hfun, integral_exp_mul_complex hc, sinc_of_ne_zero (by positivity)]
  set u : ℝ := t * δ / 2 with hu
  have hu' : (u : ℂ) = t * δ / 2 := by rw [hu]; push_cast; ring
  have e1 : -((t : ℂ) * Complex.I) * ((L + δ / 2 : ℝ) : ℂ) =
      -(L * t * Complex.I) + (-(u : ℂ) * Complex.I) := by rw [hu']; push_cast; ring
  have e2 : -((t : ℂ) * Complex.I) * ((L - δ / 2 : ℝ) : ℂ) =
      -(L * t * Complex.I) + ((u : ℂ) * Complex.I) := by rw [hu']; push_cast; ring
  rw [e1, e2, Complex.exp_add, Complex.exp_add]
  have hs : ((δ * (sin u / u) : ℝ) : ℂ) =
      δ * ((Complex.exp (-(u : ℂ) * Complex.I) - Complex.exp ((u : ℂ) * Complex.I)) *
        Complex.I / 2) / u := by
    rw [← Complex.sin, ← Complex.ofReal_sin]; push_cast; ring
  rw [hs, hu']
  generalize Complex.exp (-(u : ℂ) * Complex.I) = E₁
  generalize Complex.exp ((u : ℂ) * Complex.I) = E₂
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `σ.indicator (const c) η * f η = σ.indicator (c * f) η`. -/
lemma indicator_const_mul (σ : Set ℝ) (c : ℂ) (f : ℝ → ℂ) (η : ℝ) :
    σ.indicator (fun _ => c) η * f η = σ.indicator (fun η => c * f η) η := by
  by_cases h : η ∈ σ <;> simp [h]

/-- `ĝ(t) = ∫ g(η) e^{−iηt} dη = A(χ, it) · δ sinc(tδ/2)` for `c_n = a_n χ(n)`
(paper: `K̂_U(t) ∑ c_n n^{−it}` is the Fourier transform of `∑ c_n K_U(ξ − ln n)`, PDF p. 16). -/
lemma stepG_fourier {r : ℕ} (X : ℕ) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ r) {δ : ℝ} (hδ : 0 < δ)
    (t : ℝ) :
    ∫ η in (-(δ / 2))..(log X + δ / 2),
        stepG X δ (fun n => a n * χ (n : ZMod r)) η * Complex.exp (-(η * t * Complex.I)) =
      hybridSum X a χ t * (δ * sinc (t * δ / 2) : ℝ) := by
  have hlogX : 0 ≤ log (X : ℝ) := Real.log_natCast_nonneg X
  have hAB : -(δ / 2) ≤ log X + δ / 2 := by linarith
  have hcg : ∀ n : ℕ, (fun x : ℝ => (Set.Icc (log n - δ / 2) (log n + δ / 2)).indicator
        (fun _ => a n * χ (n : ZMod r)) x * Complex.exp (-(x * t * Complex.I))) =
      (Set.Icc (log n - δ / 2) (log n + δ / 2)).indicator
        (fun x : ℝ => a n * χ (n : ZMod r) * Complex.exp (-(x * t * Complex.I))) := fun n =>
    funext fun x => indicator_const_mul _ _ (fun x : ℝ => Complex.exp (-(x * t * Complex.I))) x
  unfold stepG hybridSum
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
    have hl0 : 0 ≤ log (n : ℝ) := Real.log_natCast_nonneg n
    have hlX : log (n : ℝ) ≤ log X :=
      Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnX)
    have hle : log (n : ℝ) - δ / 2 ≤ log n + δ / 2 := by linarith
    rw [hcg n]
    rw [intervalIntegral.integral_of_le hAB, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr (Set.Icc_subset_Icc (by linarith) (by linarith)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_const_mul, integral_exp_seg]
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.natCast_log]
    ring_nf
  · intro n _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hAB]
    rw [hcg n]
    exact (Continuous.integrableOn_Ioc (by fun_prop)).indicator measurableSet_Icc

/-- Bessel on `(a, b]` for one shift: `∑_{k ∈ F} |ĝ(s + 2πk/(b−a))|² ≤ (b−a) ∫_a^b |g|²`. -/
lemma bessel_one {a b : ℝ} (hab : a < b) (g : ℝ → ℂ)
    (hg : MemLp g 2 (volume.restrict (Set.Ioc a b)))
    (Φ : ℝ → ℂ) (hΦ : ∀ t, Φ t = ∫ η in a..b, g η * Complex.exp (-(η * t * Complex.I)))
    (s : ℝ) (F : Finset ℤ) :
    ∑ k ∈ F, ‖Φ (s + k * (2 * π / (b - a)))‖ ^ 2 ≤ (b - a) * ∫ η in a..b, ‖g η‖ ^ 2 := by
  have hP : 0 < b - a := sub_pos.mpr hab
  have := Fact.mk hP
  set h : ℝ → ℂ := fun η => g η * Complex.exp (-(η * s * Complex.I)) with hh
  have hnorm : ∀ η, ‖h η‖ = ‖g η‖ := by
    intro η
    rw [hh, norm_mul, Complex.norm_exp]
    simp
  have hL2 : MemLp h 2 (volume.restrict (Set.Ioc a b)) :=
    hg.of_le (hg.aestronglyMeasurable.mul (by fun_prop : Continuous fun η : ℝ =>
      Complex.exp (-(η * s * Complex.I))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun η => (hnorm η).le)
  have hsum := hasSum_sq_fourierCoeffOn hab hL2
  have hcoeff : ∀ k : ℤ,
      Φ (s + k * (2 * π / (b - a))) = ((b - a : ℝ) : ℂ) * fourierCoeffOn hab h k := by
    intro k
    rw [fourierCoeffOn_eq_integral h k hab, hΦ, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, mul_one_div_cancel hP.ne', Complex.ofReal_one, one_mul]
    refine intervalIntegral.integral_congr fun η _ => ?_
    simp only [hh, smul_eq_mul]
    rw [fourier_coe_apply, mul_left_comm, ← Complex.exp_add]
    congr 2
    have : ((b - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
    push_cast
    field_simp
    ring
  have hP2 : ∀ k : ℤ, ‖Φ (s + k * (2 * π / (b - a)))‖ ^ 2 =
      (b - a) ^ 2 * ‖fourierCoeffOn hab h k‖ ^ 2 := by
    intro k
    rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP, mul_pow]
  have hint : ∫ η in a..b, ‖h η‖ ^ 2 = ∫ η in a..b, ‖g η‖ ^ 2 := by simp_rw [hnorm]
  calc ∑ k ∈ F, ‖Φ (s + k * (2 * π / (b - a)))‖ ^ 2
      = (b - a) ^ 2 * ∑ k ∈ F, ‖fourierCoeffOn hab h k‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => hP2 k
    _ ≤ (b - a) ^ 2 * ((b - a)⁻¹ • ∫ η in a..b, ‖h η‖ ^ 2) := by
        gcongr
        exact sum_le_hasSum F (fun _ _ => by positivity) hsum
    _ = (b - a) * ∫ η in a..b, ‖g η‖ ^ 2 := by
        rw [hint, smul_eq_mul]; field_simp

/-- Bessel/Parseval on `(a, b]`, averaged over shifts: if `Φ = ĝ` with `g ∈ L²(a, b]` then
`∫_{-U}^{U} |Φ|² ≤ 2π ∫_a^b |g|²` (replaces Plancherel, PDF p. 16). -/
lemma bessel_shift {a b : ℝ} (hab : a < b) (g : ℝ → ℂ)
    (hg : MemLp g 2 (volume.restrict (Set.Ioc a b)))
    (Φ : ℝ → ℂ) (hΦc : Continuous Φ)
    (hΦ : ∀ t, Φ t = ∫ η in a..b, g η * Complex.exp (-(η * t * Complex.I))) (U : ℝ) :
    ∫ t in (-U)..U, ‖Φ t‖ ^ 2 ≤ 2 * π * ∫ η in a..b, ‖g η‖ ^ 2 := by
  have hP : 0 < b - a := sub_pos.mpr hab
  set w : ℝ := 2 * π / (b - a) with hw
  have hw0 : 0 < w := by positivity
  set I : ℝ := ∫ η in a..b, ‖g η‖ ^ 2 with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hab.le fun _ _ => by positivity
  set φ : ℝ → ℝ := fun t => ‖Φ t‖ ^ 2 with hφ
  have hφc : Continuous φ := hΦc.norm.pow 2
  have hφ0 : ∀ t, 0 ≤ φ t := fun t => by positivity
  rcases le_or_gt U 0 with hU | hU
  · rw [intervalIntegral.integral_symm]
    have : 0 ≤ ∫ t in U..(-U), φ t := intervalIntegral.integral_nonneg (by linarith) fun t _ =>
        hφ0 t
    have : 0 ≤ 2 * π * I := by positivity
    linarith
  set N : ℕ := ⌈2 * U / w⌉₊ with hN
  have hNw : 2 * U ≤ N * w := by
    rw [← div_le_iff₀ hw0]; exact Nat.le_ceil _
  set c : ℕ → ℝ := fun k => -U + k * w with hc
  -- per-shift Bessel, indexed by `range N`
  have hB : ∀ s, ∑ k ∈ Finset.range N, φ (s + c k) ≤ (b - a) * I := by
    intro s
    have := bessel_one hab g hg Φ hΦ (s - U) ((Finset.range N).map Nat.castEmbedding)
    rw [Finset.sum_map] at this
    refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) this
    simp only [hφ, hc, Nat.castEmbedding_apply, Int.cast_natCast]
    congr 3
    ring
  calc ∫ t in (-U)..U, φ t ≤ ∫ t in (c 0)..(c N), φ t := by
        refine intervalIntegral.integral_mono_interval (by simp [hc]) (by linarith)
          (by simp only [hc]; linarith) (Filter.Eventually.of_forall hφ0)
          (hφc.intervalIntegrable _ _)
    _ = ∑ k ∈ Finset.range N, ∫ t in (c k)..(c (k + 1)), φ t :=
        (intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
          hφc.intervalIntegrable _ _).symm
    _ = ∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..w, φ (s + c k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_comp_add_right]
        congr 1
        · simp
        · simp only [hc]; push_cast; ring
    _ = ∫ s in (0 : ℝ)..w, ∑ k ∈ Finset.range N, φ (s + c k) :=
        (intervalIntegral.integral_finsetSum fun k _ =>
          (hφc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _).symm
    _ ≤ ∫ s in (0 : ℝ)..w, (b - a) * I := by
        refine intervalIntegral.integral_mono_on hw0.le ?_ intervalIntegrable_const
          fun s _ => hB s
        exact (continuous_finsetSum _ fun k _ =>
          hφc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
    _ = 2 * π * I := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hw, sub_zero]; field_simp

/-- `stepG` is in `L²` on any `(a, b]`. -/
lemma stepG_memLp (X : ℕ) (δ : ℝ) (c : ℕ → ℂ) (a b : ℝ) :
    MemLp (stepG X δ c) 2 (volume.restrict (Set.Ioc a b)) := by
  unfold stepG
  refine memLp_finsetSum _ fun n _ => ?_
  exact memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet _ (Or.inr (by finiteness))

/-- For `n ≥ 1`: `|ln n − η| ≤ δ/2 ↔ e^{η−δ/2} ≤ n ≤ e^{η+δ/2}`. -/
lemma mem_seg_iff {n : ℕ} (hn : 1 ≤ n) (δ η : ℝ) :
    η ∈ Set.Icc (log n - δ / 2) (log n + δ / 2) ↔
      exp (η - δ / 2) ≤ n ∧ (n : ℝ) ≤ exp (η + δ / 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Set.mem_Icc, ← Real.le_log_iff_exp_le hn0, ← Real.log_le_iff_le_exp hn0]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The integers in `[⌈x⌉, ⌊y⌋]`, cut to `[1, X]`, are the `n ∈ [1, X]` with `x ≤ n ≤ y`. -/
lemma sum_Ioc_eq_sum_filter {E : Type*} [AddCommMonoid E] (X : ℕ) (x y : ℝ) (g : ℤ → E)
    (f : ℕ → E) (hg : ∀ m : ℤ, g m = if 1 ≤ m ∧ m ≤ X then f m.toNat else 0)
    (M₁ M₂ : ℤ) (hM₁ : M₁ = ⌈x⌉ - 1) (hM₂ : M₂ = ⌊y⌋) :
    ∑ m ∈ Finset.Ioc M₁ M₂, g m =
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => x ≤ n ∧ (n : ℝ) ≤ y), f n := by
  simp_rw [hg]
  rw [← Finset.sum_filter]
  have hset : (Finset.Ioc M₁ M₂).filter (fun m : ℤ => 1 ≤ m ∧ m ≤ X) =
      ((Finset.Icc 1 X).filter (fun n : ℕ => x ≤ n ∧ (n : ℝ) ≤ y)).map Nat.castEmbedding := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_map, Finset.mem_Icc,
      Nat.castEmbedding_apply]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨m.toNat, ⟨⟨by omega, by omega⟩, ?_, ?_⟩, by omega⟩
      · have : ⌈x⌉ ≤ m := by omega
        have h := Int.ceil_le.mp this
        have hm : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
        rw [hm]; exact h
      · have : m ≤ ⌊y⌋ := by omega
        have h := Int.le_floor.mp this
        have hm : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
        rw [hm]; exact h
    · rintro ⟨n, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
      have c1 : ⌈x⌉ ≤ (n : ℤ) := Int.ceil_le.mpr (by exact_mod_cast h3)
      have c2 : (n : ℤ) ≤ ⌊y⌋ := Int.le_floor.mpr (by exact_mod_cast h4)
      refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  rw [hset, Finset.sum_map]
  rfl

/-- Prop 2.6(4) pointwise in `η`: the `n` with `|ln n − η| ≤ δ/2` form an interval of
`L ≤ x(e^δ − 1) + 1` integers, `x = e^{η−δ/2} ≤ X`, and `e^δ − 1 ≤ 2δ` (PDF p. 16). -/
lemma stepG_LS (hLS : LargeSieve) (Q X : ℕ) (hQ : 1 ≤ Q) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (a : ℕ → ℂ) (η : ℝ) :
    ∑ r ∈ Finset.Icc 1 Q, ∑ χ ∈ primChars r, ‖stepG X δ (fun n => a n * χ (n : ZMod r)) η‖ ^ 2 ≤
      (2 * δ * X + (Q : ℝ) ^ 2) *
        ∑ n ∈ Finset.Icc 1 X,
          ‖a n‖ ^ 2 * (Set.Icc (log n - δ / 2) (log n + δ / 2)).indicator (fun _ => (1 : ℝ)) η := by
  classical
  set x := exp (η - δ / 2) with hx
  set y := exp (η + δ / 2) with hy
  set Sη := (Finset.Icc 1 X).filter (fun n : ℕ => x ≤ n ∧ (n : ℝ) ≤ y) with hSη
  -- rewrite both sides as sums over `Sη`
  have hstep : ∀ c : ℕ → ℂ, stepG X δ c η = ∑ n ∈ Sη, c n := by
    intro c
    rw [stepG, hSη, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Set.indicator_apply]
    exact if_congr (mem_seg_iff (Finset.mem_Icc.mp hn).1 δ η) rfl rfl
  have hrhs : ∑ n ∈ Finset.Icc 1 X,
      ‖a n‖ ^ 2 * (Set.Icc (log n - δ / 2) (log n + δ / 2)).indicator (fun _ => (1 : ℝ)) η =
        ∑ n ∈ Sη, ‖a n‖ ^ 2 := by
    rw [hSη, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Set.indicator_apply]
    by_cases h : η ∈ Set.Icc (log n - δ / 2) (log n + δ / 2)
    · rw [ite_eq_left h, ite_eq_left ((mem_seg_iff (Finset.mem_Icc.mp hn).1 δ η).mp h), mul_one]
    · rw [ite_eq_right h, ite_eq_right (fun h' =>
        h ((mem_seg_iff (Finset.mem_Icc.mp hn).1 δ η).mpr h')),
        mul_zero]
  simp_rw [hstep]
  rw [hrhs]
  rcases Finset.eq_empty_or_nonempty Sη with hE | ⟨n₀, hn₀⟩
  · simp [hE]
  obtain ⟨hn₀I, hxn, hny⟩ := Finset.mem_filter.mp hn₀
  have hn₀X : (n₀ : ℝ) ≤ X := by exact_mod_cast (Finset.mem_Icc.mp hn₀I).2
  set M₁ : ℤ := ⌈x⌉ - 1 with hM₁
  set M₂ : ℤ := ⌊y⌋ with hM₂
  have c1 : ⌈x⌉ ≤ (n₀ : ℤ) := Int.ceil_le.mpr (by exact_mod_cast hxn)
  have c2 : (n₀ : ℤ) ≤ ⌊y⌋ := Int.le_floor.mpr (by exact_mod_cast hny)
  set L : ℕ := (M₂ - M₁).toNat with hL
  have hLz : (L : ℤ) = M₂ - M₁ := Int.toNat_of_nonneg (by omega)
  have hL1 : 1 ≤ L := by omega
  have hML : M₁ + L = M₂ := by omega
  set a' : ℤ → ℂ := fun m => if 1 ≤ m ∧ m ≤ X then a m.toNat else 0 with ha'
  have hLS' := hLS Q M₁ L a' hQ hL1
  rw [hML] at hLS'
  have hchar : ∀ r (χ : DirichletCharacter ℂ r),
      ∑ m ∈ Finset.Ioc M₁ M₂, a' m * χ (m : ZMod r) = ∑ n ∈ Sη, a n * χ (n : ZMod r) := by
    intro r χ
    refine sum_Ioc_eq_sum_filter X x y _ _ (fun m => ?_) M₁ M₂ hM₁ hM₂
    simp only [ha']
    split_ifs with h
    · congr 2
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    · simp
  have hnorm : ∑ m ∈ Finset.Ioc M₁ M₂, ‖a' m‖ ^ 2 = ∑ n ∈ Sη, ‖a n‖ ^ 2 := by
    refine sum_Ioc_eq_sum_filter X x y _ _ (fun m => ?_) M₁ M₂ hM₁ hM₂
    simp only [ha']
    split_ifs <;> simp
  simp_rw [hchar, hnorm] at hLS'
  -- `L − 1 ≤ y − x ≤ 2δx ≤ 2δX`
  have hLreal : (L : ℝ) - 1 ≤ 2 * δ * X := by
    have hLr : (L : ℝ) - 1 = (⌊y⌋ : ℝ) - ⌈x⌉ := by
      have : ((L : ℤ) : ℝ) = ((M₂ - M₁ : ℤ) : ℝ) := by rw [hLz]
      push_cast at this
      rw [this, hM₁, hM₂]; push_cast; ring
    have hyx : y = x * exp δ := by
      rw [hx, hy, ← Real.exp_add]; ring_nf
    have hexp : exp δ - 1 ≤ 2 * δ := by
      have := Real.abs_exp_sub_one_le (x := δ) (by rw [abs_of_pos hδ]; linarith)
      rw [abs_of_pos hδ] at this
      exact (le_abs_self _).trans this
    have hx0 : 0 < x := Real.exp_pos _
    calc (L : ℝ) - 1 = (⌊y⌋ : ℝ) - ⌈x⌉ := hLr
      _ ≤ y - x := by linarith [Int.floor_le y, Int.le_ceil x]
      _ = x * (exp δ - 1) := by rw [hyx]; ring
      _ ≤ x * (2 * δ) := by gcongr
      _ ≤ X * (2 * δ) := by gcongr; linarith
      _ = 2 * δ * X := by ring
  -- `r/φ(r) ≥ 1`
  have hphi : ∀ r ∈ Finset.Icc 1 Q,
      ∑ χ ∈ primChars r, ‖∑ n ∈ Sη, a n * χ (n : ZMod r)‖ ^ 2 ≤
        (r : ℝ) / Nat.totient r * ∑ χ ∈ primChars r, ‖∑ n ∈ Sη, a n * χ (n : ZMod r)‖ ^ 2 := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hφ0 : (0 : ℝ) < Nat.totient r := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hφ : (Nat.totient r : ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
    refine le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => by positivity) ?_
    rw [one_le_div hφ0]; exact hφ
  have hS0 : 0 ≤ ∑ n ∈ Sη, ‖a n‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ r ∈ Finset.Icc 1 Q, ∑ χ ∈ primChars r, ‖∑ n ∈ Sη, a n * χ (n : ZMod r)‖ ^ 2
      ≤ ∑ r ∈ Finset.Icc 1 Q, (r : ℝ) / Nat.totient r *
          ∑ χ ∈ primChars r, ‖∑ n ∈ Sη, a n * χ (n : ZMod r)‖ ^ 2 := Finset.sum_le_sum hphi
    _ ≤ ((L : ℝ) - 1 + (Q : ℝ) ^ 2) * ∑ n ∈ Sη, ‖a n‖ ^ 2 := hLS'
    _ ≤ (2 * δ * X + (Q : ℝ) ^ 2) * ∑ n ∈ Sη, ‖a n‖ ^ 2 := by gcongr

/-- `∫_{-δ/2}^{ln X + δ/2} ∑_n |a_n|² 1[|ln n − η| ≤ δ/2] dη = δ ∑ |a_n|²`. -/
lemma stepG_int (X : ℕ) {δ : ℝ} (hδ : 0 < δ) (a : ℕ → ℂ) :
    ∫ η in (-(δ / 2))..(log X + δ / 2), ∑ n ∈ Finset.Icc 1 X,
        ‖a n‖ ^ 2 * (Set.Icc (log n - δ / 2) (log n + δ / 2)).indicator (fun _ => (1 : ℝ)) η =
      δ * ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 := by
  have hlogX : 0 ≤ log (X : ℝ) := Real.log_natCast_nonneg X
  have hAB : -(δ / 2) ≤ log X + δ / 2 := by linarith
  rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
    have hl0 : 0 ≤ log (n : ℝ) := Real.log_natCast_nonneg n
    have hlX : log (n : ℝ) ≤ log X :=
      Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnX)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hAB,
      ← integral_Icc_eq_integral_Ioc, setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr (Set.Icc_subset_Icc (by linarith) (by linarith))]
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
      Real.volume_real_Icc, smul_eq_mul, mul_one]
    rw [max_eq_left (by linarith)]
    ring
  · intro n _
    refine IntervalIntegrable.const_mul ?_ _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hAB]
    exact (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).indicator measurableSet_Icc

/-- Mean-value form (the `L²`-integral sum, PDF p. 16; the paper gets `16`):
`∑_r ∑*_χ ∫_{-U}^{U} |A(χ,it)|² dt ≤ 15 (X + Q²U) ∑ |a_n|²` for `U ≥ 4`. -/
lemma mean_value (hLS : LargeSieve) (Q X : ℕ) (U : ℝ) (a : ℕ → ℂ) (hQ : 1 ≤ Q) (hU : 4 ≤ U) :
    ∑ r ∈ Finset.Icc 1 Q, ∑ χ ∈ primChars r, ∫ t in (-U)..U, ‖hybridSum X a χ t‖ ^ 2 ≤
      15 * (X + (Q : ℝ) ^ 2 * U) * ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 := by
  have hU0 : 0 < U := by linarith
  set δ : ℝ := 1 / U with hδ_def
  have hδ : 0 < δ := by positivity
  have hδ' : δ ≤ 1 / 4 := by
    rw [hδ_def]; exact one_div_le_one_div_of_le (by norm_num) hU
  have hδU : δ * U = 1 := by rw [hδ_def]; field_simp
  have hlogX : 0 ≤ log (X : ℝ) := Real.log_natCast_nonneg X
  set A : ℝ := -(δ / 2) with hA
  set B : ℝ := log X + δ / 2 with hB
  have hAB : A < B := by rw [hA, hB]; linarith
  set S : ℝ := ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ => by positivity
  set ind : ℝ → ℝ := fun η => ∑ n ∈ Finset.Icc 1 X,
    ‖a n‖ ^ 2 * (Set.Icc (log n - δ / 2) (log n + δ / 2)).indicator (fun _ => (1 : ℝ)) η
    with hind
  -- the `L²` norm of `g_χ`
  set G : (r : ℕ) → DirichletCharacter ℂ r → ℝ → ℝ :=
    fun r χ η => ‖stepG X δ (fun n => a n * χ (n : ZMod r)) η‖ ^ 2 with hG
  have hGi : ∀ r (χ : DirichletCharacter ℂ r), IntervalIntegrable (G r χ) volume A B := by
    intro r χ
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hAB.le]
    exact (stepG_memLp X δ _ A B).integrable_norm_pow two_ne_zero
  -- per character: `∫|A|² ≤ (256/225) U² · 2π ∫ |g|²`
  have hchar : ∀ r (χ : DirichletCharacter ℂ r),
      ∫ t in (-U)..U, ‖hybridSum X a χ t‖ ^ 2 ≤
        256 / 225 * U ^ 2 * (2 * π * ∫ η in A..B, G r χ η) := by
    intro r χ
    set Φ : ℝ → ℂ := fun t => hybridSum X a χ t * (δ * sinc (t * δ / 2) : ℝ) with hΦ
    have hFc : Continuous (hybridSum X a χ) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_hybridSum X a χ t).continuousAt
    have hΦc : Continuous Φ := by
      refine hFc.mul (Complex.continuous_ofReal.comp ?_)
      exact continuous_const.mul (continuous_sinc.comp (by fun_prop))
    have hpt : ∀ t ∈ Set.Icc (-U) U,
        ‖hybridSum X a χ t‖ ^ 2 ≤ 256 / 225 * U ^ 2 * ‖Φ t‖ ^ 2 := by
      intro t ht
      have hx : |t * δ / 2| ≤ 1 / 2 := by
        rw [abs_div, abs_mul, abs_of_pos hδ, abs_two]
        have : |t| ≤ U := abs_le.mpr ⟨ht.1, ht.2⟩
        rw [div_le_div_iff_of_pos_right two_pos]
        calc |t| * δ ≤ U * δ := by gcongr
          _ = 1 := by rw [mul_comm]; exact hδU
      have hs := sinc_lower hx
      have hs0 : 0 ≤ δ * sinc (t * δ / 2) := by positivity
      have hnorm : ‖Φ t‖ = ‖hybridSum X a χ t‖ * (δ * sinc (t * δ / 2)) := by
        rw [hΦ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
      rw [hnorm, mul_pow, mul_pow]
      have h1 : 1 ≤ 256 / 225 * U ^ 2 * (δ ^ 2 * sinc (t * δ / 2) ^ 2) := by
        have : U ^ 2 * δ ^ 2 = 1 := by rw [← mul_pow, mul_comm, hδU, one_pow]
        have h2 : (15 / 16) ^ 2 ≤ sinc (t * δ / 2) ^ 2 := by gcongr
        nlinarith
      nlinarith [sq_nonneg ‖hybridSum X a χ t‖]
    calc ∫ t in (-U)..U, ‖hybridSum X a χ t‖ ^ 2
        ≤ ∫ t in (-U)..U, 256 / 225 * U ^ 2 * ‖Φ t‖ ^ 2 := by
          refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ hpt
          · exact (hFc.norm.pow 2).intervalIntegrable _ _
          · exact (continuous_const.mul (hΦc.norm.pow 2)).intervalIntegrable _ _
      _ = 256 / 225 * U ^ 2 * ∫ t in (-U)..U, ‖Φ t‖ ^ 2 := intervalIntegral.integral_const_mul _ _
      _ ≤ 256 / 225 * U ^ 2 * (2 * π * ∫ η in A..B, G r χ η) := by
          gcongr
          exact bessel_shift hAB _ (stepG_memLp X δ _ A B) Φ hΦc
            (fun t => (stepG_fourier X a χ hδ t).symm) U
  -- sum over characters, then the large sieve pointwise in `η`
  have hsumG : ∑ r ∈ Finset.Icc 1 Q, ∑ χ ∈ primChars r, ∫ η in A..B, G r χ η ≤
      (2 * δ * X + (Q : ℝ) ^ 2) * (δ * S) := by
    have hindi : IntervalIntegrable ind volume A B := by
      refine iiSum _ fun n _ => ?_
      refine IntervalIntegrable.const_mul ?_ _
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hAB.le]
      exact (integrableOn_const (C := (1 : ℝ)) (s := Set.Ioc A B) (μ := volume)
        measure_Ioc_lt_top.ne).indicator
        measurableSet_Icc
    calc ∑ r ∈ Finset.Icc 1 Q, ∑ χ ∈ primChars r, ∫ η in A..B, G r χ η
        = ∫ η in A..B, ∑ r ∈ Finset.Icc 1 Q, ∑ χ ∈ primChars r, G r χ η := by
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun r _ => ?_
            rw [intervalIntegral.integral_finsetSum fun χ _ => hGi r χ]
          · exact fun r _ => iiSum _ fun χ _ => hGi r χ
      _ ≤ ∫ η in A..B, (2 * δ * X + (Q : ℝ) ^ 2) * ind η := by
          refine intervalIntegral.integral_mono_on hAB.le ?_ (hindi.const_mul _) ?_
          · exact iiSum _ fun r _ => iiSum _ fun χ _ => hGi r χ
          · intro η _
            exact stepG_LS hLS Q X hQ hδ hδ' a η
      _ = (2 * δ * X + (Q : ℝ) ^ 2) * (δ * S) := by
          rw [intervalIntegral.integral_const_mul, hind, stepG_int X hδ a]
  calc ∑ r ∈ Finset.Icc 1 Q, ∑ χ ∈ primChars r, ∫ t in (-U)..U, ‖hybridSum X a χ t‖ ^ 2
      ≤ ∑ r ∈ Finset.Icc 1 Q, ∑ χ ∈ primChars r,
          256 / 225 * U ^ 2 * (2 * π * ∫ η in A..B, G r χ η) :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun χ _ => hchar r χ
    _ = 256 / 225 * U ^ 2 * (2 * π) *
          ∑ r ∈ Finset.Icc 1 Q, ∑ χ ∈ primChars r, ∫ η in A..B, G r χ η := by
        simp only [Finset.mul_sum]; ring_nf
    _ ≤ 256 / 225 * U ^ 2 * (2 * π) * ((2 * δ * X + (Q : ℝ) ^ 2) * (δ * S)) := by
        gcongr
    _ = 512 * π / 225 * (2 * X + (Q : ℝ) ^ 2 * U) * S := by
        rw [hδ_def]; field_simp; ring
    _ ≤ 15 * (X + (Q : ℝ) ^ 2 * U) * S := by
        have hπ := Real.pi_lt_d2
        have : (0 : ℝ) ≤ (Q : ℝ) ^ 2 * U := by positivity
        have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
        gcongr ?_ * S
        nlinarith

/-- **L3.2** `∑_{r ≤ Q} ∑*_χ sup_{|t| ≤ T} |A(χ,it)|² ≤ 120 ln(eX)(X + Q²(T+1)) ∑|a_n|²`. -/
theorem lemma_3_2 (hLS : LargeSieve) (Q X : ℕ) (T : ℝ) (a : ℕ → ℂ)
    (hQ : 1 ≤ Q) (hX : 2 ≤ X) (hT : 3 ≤ T) :
    ∑ r ∈ Finset.Icc 1 Q, ∑ χ ∈ primChars r,
        sSup ((fun t => ‖hybridSum X a χ t‖ ^ 2) '' Set.Icc (-T) T) ≤
      120 * log (exp 1 * X) * (X + (Q : ℝ) ^ 2 * (T + 1)) *
        ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 := by
  set lam := log (exp 1 * X) with hlam_def
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hlam : lam = 1 + log X := by
    rw [hlam_def, Real.log_mul (exp_pos 1).ne' hX0.ne', Real.log_exp]
  have hlogX : 0 ≤ log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hlam1 : 1 ≤ lam := by rw [hlam]; linarith
  have hlam0 : 0 < lam := by linarith
  set a' : ℕ → ℂ := fun n => -(Complex.I * (Real.log n : ℂ)) * a n with ha'
  set W : ℝ := X + (Q : ℝ) ^ 2 * (T + 1) with hW
  set S : ℝ := ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ => by positivity
  have hW0 : 0 ≤ W := by positivity
  -- `|a'_n|² ≤ λ² |a_n|²`
  have hS' : ∑ n ∈ Finset.Icc 1 X, ‖a' n‖ ^ 2 ≤ lam ^ 2 * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
    have hl0 : 0 ≤ log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hlX : log (n : ℝ) ≤ log X :=
      Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnX)
    have hnorm : ‖a' n‖ = log (n : ℝ) * ‖a n‖ := by
      simp only [ha', norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hl0]
    rw [hnorm, mul_pow]
    gcongr
    rw [hlam]; linarith
  -- Sobolev for each character
  have hsup : ∀ r ∈ Finset.Icc 1 Q, ∀ χ ∈ primChars r,
      sSup ((fun t => ‖hybridSum X a χ t‖ ^ 2) '' Set.Icc (-T) T) ≤
        2 * lam * (∫ t in (-(T + 1))..(T + 1), ‖hybridSum X a χ t‖ ^ 2) +
          lam⁻¹ * ∫ t in (-(T + 1))..(T + 1), ‖hybridSum X a' χ t‖ ^ 2 := by
    intro r _ χ _
    refine csSup_le ((Set.nonempty_Icc.mpr (by linarith)).image _) ?_
    rintro _ ⟨t₀, ht₀, rfl⟩
    exact sobolev_sup _ _ (fun t => hasDerivAt_hybridSum X a χ t)
      (continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_hybridSum X a' χ t).continuousAt) T lam hlam1 t₀ ht₀
  have hU : (4 : ℝ) ≤ T + 1 := by linarith
  have h0 := mean_value hLS Q X (T + 1) a hQ hU
  have h1 := mean_value hLS Q X (T + 1) a' hQ hU
  calc _ ≤ ∑ r ∈ Finset.Icc 1 Q, ∑ χ ∈ primChars r,
        (2 * lam * (∫ t in (-(T + 1))..(T + 1), ‖hybridSum X a χ t‖ ^ 2) +
          lam⁻¹ * ∫ t in (-(T + 1))..(T + 1), ‖hybridSum X a' χ t‖ ^ 2) :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun χ hχ => hsup r hr χ hχ
    _ = 2 * lam * (∑ r ∈ Finset.Icc 1 Q, ∑ χ ∈ primChars r,
            ∫ t in (-(T + 1))..(T + 1), ‖hybridSum X a χ t‖ ^ 2) +
          lam⁻¹ * (∑ r ∈ Finset.Icc 1 Q, ∑ χ ∈ primChars r,
            ∫ t in (-(T + 1))..(T + 1), ‖hybridSum X a' χ t‖ ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ 2 * lam * (15 * W * S) + lam⁻¹ * (15 * W * (lam ^ 2 * S)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = 45 * lam * W * S := by field_simp; ring
    _ ≤ 120 * lam * W * S := by gcongr; norm_num

end IntegerFactorization
