module

public import IntegerFactorization.Sec3.PrimeSums
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section

/-!
# Lemma 3.5(3), PDF p. 20: mean, variance and characteristic function of `Q`

`prime_char` is proved from `abel_approx` (PNT with error term and Abel summation) and the
explicit integrals `∫_{L−ln 2}^{L} (s−m)^k ds`, `∫ e^{it(s−m)} ds`, `m = L − κ₀`.
-/

namespace IntegerFactorization

open Real Set

/-- `∫_{L−ln 2}^{L} ds/s = ln L − ln(L − ln 2)`, the main term of `Z_P(y)`. -/
noncomputable def Zint (y : ℕ) : ℝ := log (log y) - log (log y - log 2)

theorem Zint_bounds {L : ℝ} (hL : 4 ≤ L) :
    log 2 / L ≤ log L - log (L - log 2) ∧ log L - log (L - log 2) ≤ log 2 / (L - log 2) := by
  have hl2 : log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hl20 : 0 < log 2 := Real.log_pos (by norm_num)
  have hd : 0 < L - log 2 := by linarith
  have hx : 0 < L / (L - log 2) := div_pos (by linarith) hd
  rw [← Real.log_div (by linarith) hd.ne']
  constructor
  · have := Real.one_sub_inv_le_log_of_pos hx
    have e : 1 - (L / (L - log 2))⁻¹ = log 2 / L := by field_simp; ring
    linarith
  · have := Real.log_le_sub_one_of_pos hx
    have e : L / (L - log 2) - 1 = log 2 / (L - log 2) := by field_simp; ring
    linarith

/-- Replacing the weight `1/s` by its average on `[L − ln 2, L]`. -/
theorem avg_approx {L : ℝ} (hL : 4 ≤ L) {G : ℝ → ℂ} (hG : Continuous G) {B : ℝ}
    (hB : ∀ s ∈ Icc (L - log 2) L, ‖G s‖ ≤ B) :
    ‖(∫ s in (L - log 2)..L, s⁻¹ • G s) -
      ((log L - log (L - log 2)) / log 2) • ∫ s in (L - log 2)..L, G s‖ ≤ B / L ^ 2 := by
  have hl2 : log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hl20 : 0 < log 2 := Real.log_pos (by norm_num)
  have hd : 0 < L - log 2 := by linarith
  have hle : L - log 2 ≤ L := by linarith
  obtain ⟨hZ1, hZ2⟩ := Zint_bounds hL
  set r : ℝ := (log L - log (L - log 2)) / log 2 with hr
  have hr1 : 1 / L ≤ r := by
    rw [hr, le_div_iff₀ hl20]
    calc 1 / L * log 2 = log 2 / L := by ring
      _ ≤ _ := hZ1
  have hr2 : r ≤ 1 / (L - log 2) := by
    rw [hr, div_le_iff₀ hl20]
    calc _ ≤ log 2 / (L - log 2) := hZ2
      _ = _ := by ring
  have hc : ContinuousOn (fun s : ℝ => s⁻¹ • G s) (Icc (L - log 2) L) := by
    intro s hs
    have : s ≠ 0 := by linarith [hs.1]
    exact ((continuousAt_inv₀ this).smul hG.continuousAt).continuousWithinAt
  have h1 : IntervalIntegrable (fun s : ℝ => s⁻¹ • G s) MeasureTheory.volume (L - log 2) L :=
    hc.intervalIntegrable_of_Icc hle
  have h2 : IntervalIntegrable (fun s : ℝ => r • G s) MeasureTheory.volume (L - log 2) L :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_sub h1 h2]
  have hb : ∀ s ∈ uIoc (L - log 2) L, ‖s⁻¹ • G s - r • G s‖ ≤ (2 * log 2 / L ^ 2) * B := by
    intro s hs
    rw [uIoc_of_le hle] at hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB L ⟨hle, le_rfl⟩)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hs1 : 1 / L ≤ s⁻¹ := by rw [one_div]; exact inv_anti₀ hs0 hs.2
    have hs2 : s⁻¹ ≤ 1 / (L - log 2) := by
      rw [one_div]; exact inv_anti₀ hd hs.1.le
    have hdiff : |s⁻¹ - r| ≤ 2 * log 2 / L ^ 2 := by
      have e : 1 / (L - log 2) - 1 / L = log 2 / (L * (L - log 2)) := by field_simp; ring
      have h3 : log 2 / (L * (L - log 2)) ≤ 2 * log 2 / L ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (mul_nonneg hl20.le (by linarith : (0 : ℝ) ≤ L))
          (by linarith : (0 : ℝ) ≤ L - 2 * log 2)]
      rw [abs_le]; constructor <;> linarith
    exact mul_le_mul hdiff (hB s ⟨hs.1.le, hs.2⟩) (norm_nonneg _) (by positivity)
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [abs_of_nonneg (by linarith)] at this
  refine this.trans ?_
  have : (2 * log 2 / L ^ 2) * B * (L - (L - log 2)) = (2 * log 2 ^ 2) * (B / L ^ 2) := by ring
  rw [this]
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB L ⟨hle, le_rfl⟩)
  have : 2 * log 2 ^ 2 ≤ 1 := by nlinarith
  calc (2 * log 2 ^ 2) * (B / L ^ 2) ≤ 1 * (B / L ^ 2) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := one_mul _


theorem exp_decay_aux {c : ℝ} (hc : 0 < c) {L : ℝ} (hL : 1 ≤ L) :
    exp (-c * sqrt L) ≤ (24 / c ^ 4) / L ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hu : 0 ≤ c * sqrt L := by positivity
  have h := Real.pow_div_factorial_le_exp (c * sqrt L) hu 4
  have h4 : (c * sqrt L) ^ 4 = c ^ 4 * L ^ 2 := by
    calc (c * sqrt L) ^ 4 = c ^ 4 * (sqrt L ^ 2) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hL0.le]
  rw [h4] at h
  have hpos : 0 < c ^ 4 * L ^ 2 / (Nat.factorial 4 : ℝ) := by positivity
  have e : exp (-c * sqrt L) = (exp (c * sqrt L))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [e]
  calc (exp (c * sqrt L))⁻¹ ≤ (c ^ 4 * L ^ 2 / (Nat.factorial 4 : ℝ))⁻¹ := inv_anti₀ hpos h
    _ = (24 / c ^ 4) / L ^ 2 := by
      simp [Nat.factorial]; field_simp

/-- Abel summation with the Riemann-sum replacement `1/s ↦ (Z_int/ln 2)`. -/
theorem main_approx (hPNT : PNTWithError) : ∃ A Y₀ : ℝ, 0 ≤ A ∧ ∀ y : ℕ, Y₀ ≤ y →
    ∀ (g g' : ℝ → ℂ) (B B' : ℝ), (∀ s, HasDerivAt g (g' s) s) → Continuous g' →
    (∀ s ∈ Icc (log y - 1) (log y), ‖g s‖ ≤ B ∧ ‖g' s‖ ≤ B') →
    ‖(∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ • g (log p)) -
      (Zint y / log 2) • ∫ s in (log y - log 2)..log y, g s‖ ≤ A * (B + B') / log y ^ 2 := by
  obtain ⟨K, c, Y₀, hK0, hc, hc1, hK⟩ := abel_approx hPNT
  have hl2 : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  refine ⟨K * (24 / c ^ 4) + 1, max Y₀ 100, by positivity, fun y hy g g' B B' hg hg' hB => ?_⟩
  have hyY : Y₀ ≤ y := le_trans (le_max_left _ _) hy
  have hyR : (100 : ℝ) ≤ y := le_trans (le_max_right _ _) hy
  have hL : 4 ≤ log (y : ℝ) := log_ge_four hyR
  have h1 := hK y hyY g g' B B' hg hg' hB
  have hB0 : 0 ≤ B ∧ 0 ≤ B' := by
    have := hB (log y) ⟨by linarith, le_rfl⟩
    exact ⟨le_trans (norm_nonneg _) this.1, le_trans (norm_nonneg _) this.2⟩
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun s => (hg s).continuousAt
  have h2 := avg_approx hL hgc (B := B) fun s hs =>
    (hB s ⟨by linarith [hs.1], hs.2⟩).1
  have hd := exp_decay_aux hc (by linarith : 1 ≤ log (y : ℝ))
  have hL0 : 0 < log (y : ℝ) ^ 2 := by positivity
  calc _ ≤ ‖(∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ • g (log p)) -
        ∫ s in (log y - log 2)..log y, s⁻¹ • g s‖ +
        ‖(∫ s in (log y - log 2)..log y, s⁻¹ • g s) -
      (Zint y / log 2) • ∫ s in (log y - log 2)..log y, g s‖ := by
        refine le_trans (le_of_eq ?_) (norm_add_le _ _)
        congr 1; ring
    _ ≤ K * (B + B') * exp (-c * sqrt (log y)) + B / log y ^ 2 := add_le_add h1 h2
    _ ≤ K * (B + B') * ((24 / c ^ 4) / log y ^ 2) + B / log y ^ 2 := by
        have : 0 ≤ K * (B + B') := mul_nonneg hK0 (add_nonneg hB0.1 hB0.2)
        gcongr
    _ ≤ _ := by
        rw [← sub_nonneg]
        have : (K * (24 / c ^ 4) + 1) * (B + B') / log (y : ℝ) ^ 2 -
            (K * (B + B') * ((24 / c ^ 4) / log y ^ 2) + B / log y ^ 2) = B' / log y ^ 2 := by
          field_simp; ring
        rw [this]; exact div_nonneg hB0.2 hL0.le


theorem shift_interval (L : ℝ) (f : ℝ → ℝ) :
    ∫ s in (L - log 2)..L, f (s - (L - κ0)) = ∫ u in (-κ0)..κ0, f u := by
  rw [intervalIntegral.integral_comp_sub_right f (L - κ0)]
  congr 1 <;> unfold κ0 <;> ring

theorem int_lin (L : ℝ) : ∫ s in (L - log 2)..L, (s - (L - κ0)) = 0 := by
  have := shift_interval L (fun u => u)
  rw [this]
  simp

theorem int_sq (L : ℝ) : ∫ s in (L - log 2)..L, (s - (L - κ0)) ^ 2 = log 2 ^ 3 / 12 := by
  have := shift_interval L (fun u => u ^ 2)
  rw [this]
  simp only [integral_pow]
  unfold κ0
  ring

theorem int_exp (L t : ℝ) : ∫ s in (L - log 2)..L,
    Complex.exp (Complex.I * ((t * (s - (L - κ0)) : ℝ) : ℂ)) =
      ((log 2 * Real.sinc (κ0 * t) : ℝ) : ℂ) := by
  have hshift : ∫ s in (L - log 2)..L, Complex.exp (Complex.I * ((t * (s - (L - κ0)) : ℝ) : ℂ)) =
      ∫ u in (-κ0)..κ0, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => Complex.exp (Complex.I * ((t * u : ℝ) : ℂ))) (L - κ0)]
    congr 1 <;> unfold κ0 <;> ring
  rw [hshift]
  by_cases ht : t = 0
  · subst ht
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const, Real.sinc_zero]
    simp [κ0]
  · have hI : Complex.I * (t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ht)
    have hf : ∀ u : ℝ, Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) =
        Complex.exp ((Complex.I * t) * (u : ℂ)) := fun u => by push_cast; ring_nf
    simp only [hf]
    rw [integral_exp_mul_complex hI]
    have hk : κ0 ≠ 0 := by unfold κ0; have := Real.log_pos (one_lt_two (α := ℝ)); positivity
    rw [Real.sinc_of_ne_zero (mul_ne_zero hk ht)]
    have h2 : log 2 = 2 * κ0 := by unfold κ0; ring
    have hs : Complex.sin ((t : ℂ) * κ0) = (Complex.exp (-((t : ℂ) * κ0) * Complex.I) -
        Complex.exp (((t : ℂ) * κ0) * Complex.I)) * Complex.I / 2 := Complex.sin.eq_1 _
    have e1 : Complex.I * (t : ℂ) * (κ0 : ℂ) = ((t * κ0 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have e2 : Complex.I * (t : ℂ) * ((-κ0 : ℝ) : ℂ) = -((t * κ0 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e1, e2]
    have hsr : ((Real.sin (t * κ0) : ℝ) : ℂ) = Complex.sin ((t * κ0 : ℝ) : ℂ) :=
      Complex.ofReal_sin _
    rw [h2]
    have : ((2 * κ0 * (Real.sin (κ0 * t) / (κ0 * t)) : ℝ) : ℂ) =
        ((2 * Real.sin (t * κ0) / t : ℝ) : ℂ) := by
      congr 1; rw [mul_comm κ0 t]; field_simp
    rw [this]
    push_cast
    rw [hs]
    field_simp
    rw [Complex.I_sq]
    ring


theorem real_inst (hPNT : PNTWithError) : ∃ A Y₀ : ℝ, 0 ≤ A ∧ ∀ y : ℕ, Y₀ ≤ y →
    ∀ (f f' : ℝ → ℝ) (B B' : ℝ), (∀ s, HasDerivAt f (f' s) s) → Continuous f' →
    (∀ s ∈ Icc (log y - 1) (log y), |f s| ≤ B ∧ |f' s| ≤ B') →
    |(∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ * f (log p)) -
      (Zint y / log 2) * ∫ s in (log y - log 2)..log y, f s| ≤ A * (B + B') / log y ^ 2 := by
  obtain ⟨A, Y₀, hA, h⟩ := main_approx hPNT
  refine ⟨A, Y₀, hA, fun y hy f f' B B' hf hf' hB => ?_⟩
  have := h y hy (fun s => (f s : ℂ)) (fun s => (f' s : ℂ)) B B' (fun s => (hf s).ofReal_comp)
    (Complex.continuous_ofReal.comp hf') (fun s hs => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hB s hs)
  have e : (∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ • (f (log p) : ℂ)) -
      (Zint y / log 2) • ∫ s in (log y - log 2)..log y, (f s : ℂ) =
      (((∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ * f (log p)) -
      (Zint y / log 2) * ∫ s in (log y - log 2)..log y, f s : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal]
    push_cast
    simp only [Complex.real_smul]
    push_cast
    rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs] at this
  exact this



theorem kappa_le : κ0 ≤ 7 / 20 := by
  unfold κ0; linarith [Real.log_two_lt_d9]

theorem kappa_pos : 0 < κ0 := by
  unfold κ0; have := Real.log_pos (one_lt_two (α := ℝ)); positivity

theorem moments (hPNT : PNTWithError) : ∃ A Y₀ : ℝ, 0 ≤ A ∧ ∀ y : ℕ, Y₀ ≤ y →
    |Zsum y - Zint y| ≤ A / log y ^ 2 ∧
    |(∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ * (log p - (log y - κ0)))| ≤ A / log y ^ 2 ∧
    |(∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ * (log p - (log y - κ0)) ^ 2) -
      Zint y * log 2 ^ 2 / 12| ≤ A / log y ^ 2 := by
  obtain ⟨A, Y₀, hA, h⟩ := real_inst hPNT
  have hl20 : 0 < log 2 := Real.log_pos (by norm_num)
  have hk := kappa_le
  refine ⟨3 * A, max Y₀ 100, by linarith, fun y hy => ?_⟩
  have hyY : Y₀ ≤ y := le_trans (le_max_left _ _) hy
  have hL0 : 0 < log (y : ℝ) ^ 2 := by
    have := log_ge_four (le_trans (le_max_right _ _) hy)
    positivity
  refine ⟨?_, ?_, ?_⟩
  · have := h y hyY (fun _ => 1) (fun _ => 0) 1 0 (fun s => hasDerivAt_const s 1)
      continuous_const (fun s _ => by simp)
    simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at this
    have e : Zint y / log 2 * log 2 = Zint y := by field_simp
    rw [e] at this
    have e2 : Zsum y = ∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ := by
      unfold Zsum; simp
    rw [e2]
    refine this.trans ?_
    rw [add_zero, mul_one]
    exact div_le_div_of_nonneg_right (by linarith) hL0.le
  · have := h y hyY (fun s => s - (log y - κ0)) (fun _ => 1) 1 1
      (fun s => (hasDerivAt_id s).sub_const _) continuous_const (fun s hs => by
        have := kappa_pos
        constructor
        · rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
        · simp)
    rw [int_lin, mul_zero, sub_zero] at this
    refine this.trans ?_
    exact div_le_div_of_nonneg_right (by linarith) hL0.le
  · have := h y hyY (fun s => (s - (log y - κ0)) ^ 2) (fun s => 2 * (s - (log y - κ0))) 1 2
      (fun s => by
        have := ((hasDerivAt_id s).sub_const (log y - κ0)).fun_pow 2
        simpa using this)
      (by fun_prop) (fun s hs => by
        have := kappa_pos
        constructor
        · rw [abs_of_nonneg (sq_nonneg _)]
          nlinarith [hs.1, hs.2]
        · rw [abs_mul, abs_two]
          have : |s - (log y - κ0)| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
          linarith)
    rw [int_sq] at this
    have e : Zint y / log 2 * (log 2 ^ 3 / 12) = Zint y * log 2 ^ 2 / 12 := by
      field_simp
    rw [e] at this
    refine this.trans ?_
    exact div_le_div_of_nonneg_right (by linarith) hL0.le



theorem char_inst (hPNT : PNTWithError) : ∃ A Y₀ : ℝ, 0 ≤ A ∧ ∀ y : ℕ, Y₀ ≤ y → ∀ t : ℝ,
    ‖(∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ •
        Complex.exp (Complex.I * ((t * (log p - (log y - κ0)) : ℝ) : ℂ))) -
      ((Zint y * Real.sinc (κ0 * t) : ℝ) : ℂ)‖ ≤ A * (1 + |t|) / log y ^ 2 := by
  obtain ⟨A, Y₀, hA, h⟩ := main_approx hPNT
  refine ⟨A, max Y₀ 100, hA, fun y hy t => ?_⟩
  have hyY : Y₀ ≤ y := le_trans (le_max_left _ _) hy
  have hl20 : 0 < log 2 := Real.log_pos (by norm_num)
  have hg : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => Complex.exp (Complex.I * ((t * (s - (log y - κ0)) : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((t * (s - (log y - κ0)) : ℝ) : ℂ)) *
        (Complex.I * ((t * 1 : ℝ) : ℂ))) s := by
    intro s
    have h1 := (((hasDerivAt_id s).sub_const (log y - κ0)).const_mul t).ofReal_comp
    exact (h1.const_mul Complex.I).cexp
  have hcont : Continuous (fun s : ℝ =>
      Complex.exp (Complex.I * ((t * (s - (log y - κ0)) : ℝ) : ℂ)) *
      (Complex.I * ((t * 1 : ℝ) : ℂ))) := by
    have hin : Continuous (fun s : ℝ => (t * (s - (log y - κ0)) : ℝ)) := by fun_prop
    exact (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp hin))).mul continuous_const
  have := h y hyY (fun s : ℝ => Complex.exp (Complex.I * ((t * (s - (log y - κ0)) : ℝ) : ℂ)))
    (fun s : ℝ => Complex.exp (Complex.I * ((t * (s - (log y - κ0)) : ℝ) : ℂ)) *
      (Complex.I * ((t * 1 : ℝ) : ℂ))) 1 |t| hg hcont (fun s _ => by
    constructor
    · rw [Complex.norm_exp_I_mul_ofReal]
    · rw [norm_mul, Complex.norm_exp_I_mul_ofReal, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_one, one_mul])
  rw [int_exp] at this
  have e : (Zint y / log 2) • ((log 2 * Real.sinc (κ0 * t) : ℝ) : ℂ) =
      ((Zint y * Real.sinc (κ0 * t) : ℝ) : ℂ) := by
    rw [Complex.real_smul]
    push_cast
    have : ((log 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl20.ne'
    field_simp
  rw [e] at this
  refine this.trans (le_of_eq ?_)
  ring



theorem Zsum_eq_inv (y : ℕ) : Zsum y = ∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ := by
  unfold Zsum; simp

/-- Abstract arithmetic: from the moment bounds to the mean and variance bounds. -/
theorem mean_var_arith {Z Zi S1 T L a l2 : ℝ} (hl2 : 0 < l2) (hl21 : l2 ≤ 7 / 10) (hL : 4 ≤ L)
    (ha : 0 ≤ a) (haL : 2 * a ≤ l2 * L) (hZi1 : l2 / L ≤ Zi)
    (hZ : |Z - Zi| ≤ a / L ^ 2) (hS1 : |S1| ≤ a / L ^ 2)
    (hT : |T - Zi * l2 ^ 2 / 12| ≤ a / L ^ 2) :
    0 < Z ∧ |Z⁻¹ * S1| ≤ 2 * a / l2 / L ∧
      |Z⁻¹ * T - (Z⁻¹ * S1) ^ 2 - l2 ^ 2 / 12| ≤ 6 * a / l2 / L := by
  have hL0 : 0 < L := by linarith
  have hLL : 0 < L ^ 2 := by positivity
  have hZl : l2 / (2 * L) ≤ Z := by
    have h1 : a / L ^ 2 ≤ l2 / (2 * L) := by
      rw [div_le_div_iff₀ hLL (by positivity)]; nlinarith
    have h2 : l2 / (2 * L) ≤ l2 / L - a / L ^ 2 := by
      have : l2 / L - l2 / (2 * L) = l2 / (2 * L) := by field_simp; ring
      linarith
    rw [abs_le] at hZ
    linarith [hZ.1]
  have hZpos : 0 < Z := lt_of_lt_of_le (by positivity) hZl
  have hZinv : Z⁻¹ ≤ 2 * L / l2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hZpos hl2]
    have : l2 / (2 * L) * (2 * L) = l2 := by field_simp
    nlinarith
  have hZinv0 : 0 ≤ Z⁻¹ := inv_nonneg.2 hZpos.le
  refine ⟨hZpos, ?_, ?_⟩
  · have e : 2 * L / l2 * (a / L ^ 2) = 2 * a / l2 / L := by field_simp
    calc |Z⁻¹ * S1| = Z⁻¹ * |S1| := by rw [abs_mul, abs_of_nonneg hZinv0]
      _ ≤ 2 * L / l2 * (a / L ^ 2) := mul_le_mul hZinv hS1 (abs_nonneg _) (by positivity)
      _ = 2 * a / l2 / L := e
  · have hδ : |Z⁻¹ * S1| ≤ 2 * a / l2 / L := by
      have e : 2 * L / l2 * (a / L ^ 2) = 2 * a / l2 / L := by field_simp
      calc |Z⁻¹ * S1| = Z⁻¹ * |S1| := by rw [abs_mul, abs_of_nonneg hZinv0]
        _ ≤ 2 * L / l2 * (a / L ^ 2) := mul_le_mul hZinv hS1 (abs_nonneg _) (by positivity)
        _ = _ := e
    have hε1 : 2 * a / l2 / L ≤ 1 := by
      rw [div_div, div_le_one (by positivity)]; nlinarith
    have hδ2 : (Z⁻¹ * S1) ^ 2 ≤ 2 * a / l2 / L := by
      have h0 := abs_nonneg (Z⁻¹ * S1)
      have : |Z⁻¹ * S1| ^ 2 ≤ 1 * (2 * a / l2 / L) := by
        rw [sq]; exact mul_le_mul (hδ.trans hε1) hδ h0 zero_le_one
      rw [sq_abs] at this; linarith
    have hTZ : |T - Z * l2 ^ 2 / 12| ≤ 2 * (a / L ^ 2) := by
      have h1 : |Zi - Z| * (l2 ^ 2 / 12) ≤ a / L ^ 2 := by
        rw [abs_sub_comm]
        calc _ ≤ a / L ^ 2 * 1 := by
              apply mul_le_mul hZ _ (by positivity) (by positivity)
              nlinarith
          _ = _ := mul_one _
      have e : T - Z * l2 ^ 2 / 12 = (T - Zi * l2 ^ 2 / 12) + (Zi - Z) * (l2 ^ 2 / 12) := by ring
      rw [e]
      calc _ ≤ |T - Zi * l2 ^ 2 / 12| + |(Zi - Z) * (l2 ^ 2 / 12)| := abs_add_le _ _
        _ ≤ a / L ^ 2 + a / L ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ l2 ^ 2 / 12)]
          exact add_le_add hT h1
        _ = _ := by ring
    have hV : |Z⁻¹ * T - l2 ^ 2 / 12| ≤ 4 * a / l2 / L := by
      have e : Z⁻¹ * T - l2 ^ 2 / 12 = Z⁻¹ * (T - Z * l2 ^ 2 / 12) := by field_simp
      rw [e, abs_mul, abs_of_nonneg hZinv0]
      calc _ ≤ 2 * L / l2 * (2 * (a / L ^ 2)) :=
            mul_le_mul hZinv hTZ (abs_nonneg _) (by positivity)
        _ = 4 * a / l2 / L := by field_simp; ring
    have e : Z⁻¹ * T - (Z⁻¹ * S1) ^ 2 - l2 ^ 2 / 12 =
        (Z⁻¹ * T - l2 ^ 2 / 12) - (Z⁻¹ * S1) ^ 2 := by ring
    rw [e]
    calc _ ≤ |Z⁻¹ * T - l2 ^ 2 / 12| + |(Z⁻¹ * S1) ^ 2| := abs_sub _ _
      _ ≤ 4 * a / l2 / L + 2 * a / l2 / L := by
          rw [abs_of_nonneg (sq_nonneg (Z⁻¹ * S1))]; exact add_le_add hV hδ2
      _ = 6 * a / l2 / L := by ring



theorem char_arith {Z Zi L a l2 t s : ℝ} {S E : ℂ} (hl2 : 0 < l2) (hL : 4 ≤ L)
    (ha : 0 ≤ a) (haL : 2 * a ≤ l2 * L) (hZi1 : l2 / L ≤ Zi)
    (hZ : |Z - Zi| ≤ a / L ^ 2) (hs : |s| ≤ 1)
    (hS : ‖S - ((Zi * s : ℝ) : ℂ)‖ ≤ a * (1 + |t|) / L ^ 2)
    (hE1 : ‖E‖ ≤ 1) (hE2 : ‖E - 1‖ ≤ |t| * (2 * a / l2 / L)) :
    ‖E * (((Z⁻¹ : ℝ)) : ℂ) * S - (s : ℂ)‖ ≤ 6 * a / l2 * (1 + |t|) / L := by
  have hL0 : 0 < L := by linarith
  have hLL : 0 < L ^ 2 := by positivity
  have ht0 := abs_nonneg t
  have hZl : l2 / (2 * L) ≤ Z := by
    have h1 : a / L ^ 2 ≤ l2 / (2 * L) := by
      rw [div_le_div_iff₀ hLL (by positivity)]; nlinarith
    have h2 : l2 / (2 * L) ≤ l2 / L - a / L ^ 2 := by
      have : l2 / L - l2 / (2 * L) = l2 / (2 * L) := by field_simp; ring
      linarith
    rw [abs_le] at hZ
    linarith [hZ.1]
  have hZpos : 0 < Z := lt_of_lt_of_le (by positivity) hZl
  have hZinv : Z⁻¹ ≤ 2 * L / l2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hZpos hl2]
    have : l2 / (2 * L) * (2 * L) = l2 := by field_simp
    nlinarith
  have hZinv0 : 0 ≤ Z⁻¹ := inv_nonneg.2 hZpos.le
  -- ‖S - Z s‖ ≤ 2 a (1+|t|)/L²
  have hSZ : ‖S - ((Z * s : ℝ) : ℂ)‖ ≤ 2 * (a * (1 + |t|) / L ^ 2) := by
    have e : S - ((Z * s : ℝ) : ℂ) = (S - ((Zi * s : ℝ) : ℂ)) + (((Zi - Z) * s : ℝ) : ℂ) := by
      push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sub_comm]
    have h1 : |Z - Zi| * |s| ≤ a / L ^ 2 * 1 := mul_le_mul hZ hs (abs_nonneg _) (by positivity)
    have h2 : a / L ^ 2 ≤ a * (1 + |t|) / L ^ 2 := by
      apply div_le_div_of_nonneg_right _ hLL.le; nlinarith
    linarith
  have hψ : ‖(((Z⁻¹ : ℝ)) : ℂ) * S - (s : ℂ)‖ ≤ 4 * a / l2 * (1 + |t|) / L := by
    have e : (((Z⁻¹ : ℝ)) : ℂ) * S - (s : ℂ) = (((Z⁻¹ : ℝ)) : ℂ) * (S - ((Z * s : ℝ) : ℂ)) := by
      have : (Z : ℂ) ≠ 0 := by exact_mod_cast hZpos.ne'
      push_cast; field_simp
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hZinv0]
    calc _ ≤ 2 * L / l2 * (2 * (a * (1 + |t|) / L ^ 2)) :=
          mul_le_mul hZinv hSZ (norm_nonneg _) (by positivity)
      _ = 4 * a / l2 * (1 + |t|) / L := by field_simp; ring
  have e : E * (((Z⁻¹ : ℝ)) : ℂ) * S - (s : ℂ) =
      E * ((((Z⁻¹ : ℝ)) : ℂ) * S - (s : ℂ)) + (E - 1) * (s : ℂ) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖E * ((((Z⁻¹ : ℝ)) : ℂ) * S - (s : ℂ))‖ ≤ 4 * a / l2 * (1 + |t|) / L := by
    rw [norm_mul]
    calc _ ≤ 1 * (4 * a / l2 * (1 + |t|) / L) :=
          mul_le_mul hE1 hψ (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h2 : ‖(E - 1) * (s : ℂ)‖ ≤ 2 * a / l2 * (1 + |t|) / L := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ (|t| * (2 * a / l2 / L)) * 1 :=
          mul_le_mul hE2 hs (abs_nonneg _) (by positivity)
      _ ≤ 2 * a / l2 * (1 + |t|) / L := by
          have : 0 ≤ 2 * a / l2 / L := by positivity
          calc (|t| * (2 * a / l2 / L)) * 1 ≤ (1 + |t|) * (2 * a / l2 / L) := by nlinarith
            _ = _ := by ring
  have : 6 * a / l2 * (1 + |t|) / L = 4 * a / l2 * (1 + |t|) / L + 2 * a / l2 * (1 + |t|) / L := by
    ring
  linarith



theorem var_identity {ι : Type*} (P : Finset ι) (q x : ι → ℝ) (m : ℝ)
    (hZ : ∑ p ∈ P, q p ≠ 0) :
    ∑ p ∈ P, (∑ p ∈ P, q p)⁻¹ * q p *
        (x p - (m + (∑ p ∈ P, q p)⁻¹ * ∑ p ∈ P, q p * (x p - m))) ^ 2 =
      (∑ p ∈ P, q p)⁻¹ * (∑ p ∈ P, q p * (x p - m) ^ 2) -
        ((∑ p ∈ P, q p)⁻¹ * ∑ p ∈ P, q p * (x p - m)) ^ 2 := by
  generalize hZd : ∑ p ∈ P, q p = Z at hZ ⊢
  generalize hS : ∑ p ∈ P, q p * (x p - m) = S1
  have hk : ∀ p ∈ P, Z⁻¹ * q p * (x p - (m + Z⁻¹ * S1)) ^ 2 =
      Z⁻¹ * (q p * (x p - m) ^ 2) - (2 * Z⁻¹ * (Z⁻¹ * S1)) * (q p * (x p - m)) +
        (Z⁻¹ * (Z⁻¹ * S1) ^ 2) * q p := fun p _ => by ring
  rw [Finset.sum_congr rfl hk, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, hS, hZd]
  field_simp
  ring

theorem char_identity {ι : Type*} (P : Finset ι) (q x : ι → ℝ) (m t : ℝ)
    (_hZ : ∑ p ∈ P, q p ≠ 0) :
    ∑ p ∈ P, (((∑ p ∈ P, q p)⁻¹ * q p : ℝ) : ℂ) * Complex.exp (Complex.I * (t * (x p -
        (m + (∑ p ∈ P, q p)⁻¹ * ∑ p ∈ P, q p * (x p - m))) : ℝ)) =
      Complex.exp (Complex.I * ((-(t * ((∑ p ∈ P, q p)⁻¹ * ∑ p ∈ P, q p * (x p - m)))) : ℝ)) *
        (((∑ p ∈ P, q p)⁻¹ : ℝ) : ℂ) *
        ∑ p ∈ P, (q p : ℝ) • Complex.exp (Complex.I * ((t * (x p - m) : ℝ) : ℂ)) := by
  generalize (∑ p ∈ P, q p)⁻¹ * ∑ p ∈ P, q p * (x p - m) = δ
  generalize hZd : (∑ p ∈ P, q p)⁻¹ = Zi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have : Complex.I * ((t * (x p - (m + δ)) : ℝ) : ℂ) =
      Complex.I * ((-(t * δ) : ℝ) : ℂ) + Complex.I * ((t * (x p - m) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.real_smul]
  push_cast
  ring



/-- **Paper-specific input** (PDF p. 20: "By the prime number theorem and Abel summation, ...").
For the law `w(p) = 1/(Z_P(y) p)` on `P(y)` with mean `μ₁ = E ln p`:
`μ₁ = ln y − κ₀ + O(1/ln y)`, `σ₁² = (ln 2)²/12 (1 + O(1/ln y))`, and
`φ₁(t) = E e^{it(ln p − μ₁)} = sin(κ₀ t)/(κ₀ t) + O((1+|t|)/ln y)` for all real `t`. -/
theorem prime_char (hPNT : PNTWithError) :
    ∃ C Y₀ : ℝ, ∀ y : ℕ, Y₀ ≤ y → 0 < Zsum y ∧
      |(∑ p ∈ dyadicPrimes y, (1 / (Zsum y * p)) * log p) - (log y - κ0)| ≤ C / log y ∧
      |(∑ p ∈ dyadicPrimes y, (1 / (Zsum y * p)) *
          (log p - ∑ r ∈ dyadicPrimes y, (1 / (Zsum y * r)) * log r) ^ 2) - (log 2) ^ 2 / 12|
        ≤ C / log y ∧
      ∀ t : ℝ, ‖(∑ p ∈ dyadicPrimes y, (1 / (Zsum y * p) : ℝ) *
          Complex.exp (Complex.I * (t * (log p - ∑ r ∈ dyadicPrimes y,
            (1 / (Zsum y * r)) * log r) : ℝ))) - (Real.sinc (κ0 * t) : ℝ)‖
        ≤ C * (1 + |t|) / log y := by
  obtain ⟨A1, Y1, hA1, hm⟩ := moments hPNT
  obtain ⟨A2, Y2, hA2, hc⟩ := char_inst hPNT
  have hl2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hl21 : log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  set a := max A1 A2 with ha_def
  have ha : 0 ≤ a := le_max_of_le_left hA1
  refine ⟨6 * a / log 2, max (max Y1 Y2) (max 100 (exp (2 * a / log 2))), fun y hy => ?_⟩
  have hyY1 : Y1 ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hyY2 : Y2 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hy100 : (100 : ℝ) ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hyE : exp (2 * a / log 2) ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have hy0 : (0 : ℝ) < y := by linarith
  have hL4 : 4 ≤ log (y : ℝ) := log_ge_four hy100
  have hLa : 2 * a / log 2 ≤ log y := (Real.le_log_iff_exp_le hy0).2 hyE
  have haL : 2 * a ≤ log 2 * log y := by rw [div_le_iff₀ hl2] at hLa; linarith
  have hLL : 0 < log (y : ℝ) ^ 2 := by positivity
  have hmono : ∀ b : ℝ, b ≤ a → b / log (y : ℝ) ^ 2 ≤ a / log y ^ 2 := fun b hb =>
    div_le_div_of_nonneg_right hb hLL.le
  obtain ⟨hZ, hS1, hT⟩ := hm y hyY1
  have hZint : log 2 / log y ≤ Zint y := (Zint_bounds hL4).1
  have hq : ∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ = Zsum y := (Zsum_eq_inv y).symm
  obtain ⟨hZpos, hδ, hvar⟩ := mean_var_arith (Z := Zsum y) (Zi := Zint y) hl2 hl21 hL4 ha haL
    hZint ((hZ.trans (hmono _ (le_max_left _ _)))) (hS1.trans (hmono _ (le_max_left _ _)))
    (hT.trans (hmono _ (le_max_left _ _)))
  have hneZ : ∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ ≠ 0 := by rw [hq]; exact hZpos.ne'
  have hw : ∀ p : ℕ, 1 / (Zsum y * (p : ℝ)) = (Zsum y)⁻¹ * (p : ℝ)⁻¹ := fun p => by
    rw [one_div, mul_inv]
  have hμ : (∑ r ∈ dyadicPrimes y, (1 / (Zsum y * (r : ℝ))) * log r) =
      (log y - κ0) + (Zsum y)⁻¹ * ∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ * (log p - (log y - κ0)) := by
    have h1 : ∑ r ∈ dyadicPrimes y, (1 / (Zsum y * (r : ℝ))) * log r =
        (Zsum y)⁻¹ * ∑ r ∈ dyadicPrimes y, (r : ℝ)⁻¹ * log r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [hw]; ring
    have h2 : ∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ * (log p - (log y - κ0)) =
        ∑ r ∈ dyadicPrimes y, (r : ℝ)⁻¹ * log r - (log y - κ0) * Zsum y := by
      have : ∀ r ∈ dyadicPrimes y, (r : ℝ)⁻¹ * (log r - (log y - κ0)) =
          (r : ℝ)⁻¹ * log r - (log y - κ0) * (r : ℝ)⁻¹ := fun r _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, hq]
    rw [h1, h2]
    have := hZpos.ne'
    field_simp
    ring
  refine ⟨hZpos, ?_, ?_, ?_⟩
  · rw [hμ, add_sub_cancel_left]
    refine hδ.trans ?_
    apply div_le_div_of_nonneg_right _ (by linarith)
    apply div_le_div_of_nonneg_right _ hl2.le
    linarith
  · rw [hμ]
    have hvi := var_identity (dyadicPrimes y) (fun p : ℕ => (p : ℝ)⁻¹) (fun p : ℕ => log p)
      (log y - κ0) hneZ
    simp only [hq] at hvi
    have e : ∑ p ∈ dyadicPrimes y, (1 / (Zsum y * (p : ℝ))) *
        (log p - ((log y - κ0) + (Zsum y)⁻¹ * ∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ *
          (log p - (log y - κ0)))) ^ 2 =
        (Zsum y)⁻¹ * (∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ * (log p - (log y - κ0)) ^ 2) -
        ((Zsum y)⁻¹ * ∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ * (log p - (log y - κ0))) ^ 2 := by
      rw [← hvi]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hw]
    rw [e]
    exact hvar
  · intro t
    rw [hμ]
    have hci := char_identity (dyadicPrimes y) (fun p : ℕ => (p : ℝ)⁻¹) (fun p : ℕ => log p)
      (log y - κ0) t hneZ
    simp only [hq] at hci
    have e : (∑ p ∈ dyadicPrimes y, (1 / (Zsum y * (p : ℝ)) : ℝ) *
        Complex.exp (Complex.I * ((t * (log p - ((log y - κ0) + (Zsum y)⁻¹ *
          ∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ * (log p - (log y - κ0))))) : ℝ))) =
        Complex.exp (Complex.I * ((-(t * ((Zsum y)⁻¹ * ∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ *
          (log p - (log y - κ0))))) : ℝ)) * (((Zsum y)⁻¹ : ℝ) : ℂ) *
        ∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ • Complex.exp (Complex.I *
          ((t * (log p - (log y - κ0)) : ℝ) : ℂ)) := by
      rw [← hci]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hw]
    rw [e]
    refine char_arith (Z := Zsum y) (Zi := Zint y) (a := a) hl2 hL4 ha haL hZint
      (hZ.trans (hmono _ (le_max_left _ _))) (abs_sinc_le_one _)
      ((hc y hyY2 t).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hLL.le))
      (le_of_eq (Complex.norm_exp_I_mul_ofReal _)) ?_
    refine norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left hδ (abs_nonneg _)

end IntegerFactorization
