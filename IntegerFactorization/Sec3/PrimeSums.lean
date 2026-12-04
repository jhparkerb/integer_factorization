module

public import IntegerFactorization.Sec3.Weight
public import IntegerFactorization.ClassicalInputs
public import IntegerFactorization.Asymp.PrimeCount
public import Mathlib.NumberTheory.AbelSummation

@[expose] public section

/-!
# Abel summation over the dyadic primes, with the PNT error term

`Zsum`, the two small tools `primeCounting_eq_sum`, `Li_hasDerivAt`, and the general Abel
comparison `abel_core` between `∑_{p ∈ (a, y]} g(ln p)/p` and `∫ g(s)/s ds`.
-/

namespace IntegerFactorization

open Real Set

/-- `Z_P(y) = ∑_{p ∈ P(y)} 1/p` (the same number as `ZP y`, defined later). -/
noncomputable def Zsum (y : ℕ) : ℝ := ∑ p ∈ dyadicPrimes y, (1 : ℝ) / p

theorem primeCounting_eq_sum (N : ℕ) :
    ∑ k ∈ Finset.Icc 0 N, (if k.Prime then (1 : ℝ) else 0) = (Nat.primeCounting N : ℝ) := by
  classical
  have h : (Finset.Icc 0 N).filter Nat.Prime = Nat.primesLE N := by
    ext k
    simp [Nat.primesLE_eq_filter_range, Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff]
  rw [Finset.sum_boole, h, Nat.primesLE_card_eq_primeCounting]

theorem Li_hasDerivAt {t : ℝ} (ht : 2 ≤ t) : HasDerivAt Li (1 / log t) t := by
  have hcont : ContinuousOn (fun t : ℝ => 1 / log t) (Set.Ioi 1) := by
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_log.mono fun s hs => by
        have : (1 : ℝ) < s := hs
        exact ne_of_gt (by linarith)
    · intro s hs
      exact (log_pos hs).ne'
  have ht1 : t ∈ Set.Ioi (1 : ℝ) := by
    show (1 : ℝ) < t; linarith
  show HasDerivAt (fun x => ∫ s in (2 : ℝ)..x, 1 / log s) (1 / log t) t
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_inv_log le_rfl ht)
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi t ht1)
    (hcont.continuousAt (Ioi_mem_nhds (by linarith)))

/-- The test function `F(t) = g(ln t)/t`. -/
noncomputable def absF (g : ℝ → ℂ) (t : ℝ) : ℂ := t⁻¹ • g (log t)

/-- Its derivative `F'(t) = (g'(ln t) − g(ln t))/t²`. -/
noncomputable def absF' (g g' : ℝ → ℂ) (t : ℝ) : ℂ :=
  (-(t ^ 2)⁻¹) • g (log t) + t⁻¹ • (t⁻¹ • g' (log t))

theorem absF_hasDerivAt {g g' : ℝ → ℂ} (hg : ∀ s, HasDerivAt g (g' s) s) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (absF g) (absF' g g' t) t := by
  have h1 := (hasDerivAt_inv ht.ne').smul ((hg (log t)).scomp t (Real.hasDerivAt_log ht.ne'))
  unfold absF absF'
  rw [add_comm]
  exact h1

theorem absF'_continuousOn {g g' : ℝ → ℂ} (hg : ∀ s, HasDerivAt g (g' s) s)
    (hg' : Continuous g') {a b : ℝ} (ha : 0 < a) : ContinuousOn (absF' g g') (Icc a b) := by
  intro t ht
  have ht0 : t ≠ 0 := (lt_of_lt_of_le ha ht.1).ne'
  have hl : ContinuousAt log t := Real.continuousAt_log ht0
  have hgc : ContinuousAt g (log t) := (hg _).continuousAt
  have hg'c : ContinuousAt g' (log t) := hg'.continuousAt
  unfold absF'
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.add ?_ ?_
  · exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 ht0)).neg.smul (hgc.comp hl)
  · exact (continuousAt_inv₀ ht0).smul ((continuousAt_inv₀ ht0).smul (hg'c.comp hl))

theorem absF_norm_le {g g' : ℝ → ℂ} {a t B B' : ℝ} (ha : 0 < a) (hat : a ≤ t)
    (hB : ‖g (log t)‖ ≤ B) (hB' : ‖g' (log t)‖ ≤ B') :
    ‖absF g t‖ ≤ B / a ∧ ‖absF' g g' t‖ ≤ (B + B') / a ^ 2 := by
  have ht : 0 < t := lt_of_lt_of_le ha hat
  have h0 : 0 ≤ B := le_trans (norm_nonneg _) hB
  have h0' : 0 ≤ B' := le_trans (norm_nonneg _) hB'
  have hti : t⁻¹ ≤ a⁻¹ := inv_anti₀ ha hat
  have hti2 : (t ^ 2)⁻¹ ≤ (a ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le hat 2)
  constructor
  · unfold absF
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht)]
    calc t⁻¹ * ‖g (log t)‖ ≤ a⁻¹ * B := mul_le_mul hti hB (norm_nonneg _) (by positivity)
      _ = B / a := by ring
  · unfold absF'
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    rw [abs_neg, abs_of_pos (inv_pos.2 (pow_pos ht 2)), abs_of_pos (inv_pos.2 ht)]
    have e1 : (t ^ 2)⁻¹ * ‖g (log t)‖ ≤ (a ^ 2)⁻¹ * B :=
      mul_le_mul hti2 hB (norm_nonneg _) (by positivity)
    have e2 : t⁻¹ * (t⁻¹ * ‖g' (log t)‖) ≤ (a ^ 2)⁻¹ * B' := by
      have : t⁻¹ * (t⁻¹ * ‖g' (log t)‖) = (t ^ 2)⁻¹ * ‖g' (log t)‖ := by
        rw [sq, mul_inv, mul_assoc]
      rw [this]
      exact mul_le_mul hti2 hB' (norm_nonneg _) (by positivity)
    calc _ ≤ (a ^ 2)⁻¹ * B + (a ^ 2)⁻¹ * B' := add_le_add e1 e2
      _ = (B + B') / a ^ 2 := by ring


theorem sum_cast_c (N : ℕ) :
    ∑ k ∈ Finset.Icc 0 N, (if k.Prime then (1 : ℂ) else 0) = ((Nat.primeCounting N : ℝ) : ℂ) := by
  rw [← primeCounting_eq_sum N]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem Li_continuousAt {t : ℝ} (ht : 2 ≤ t) : ContinuousAt Li t :=
  (Li_hasDerivAt ht).continuousAt

/-- Change of variables `s = ln t` in the main term. -/
theorem abel_subst {a y : ℕ} (ha : 2 ≤ a) (hay : a ≤ y) {g g' : ℝ → ℂ}
    (hg : ∀ s, HasDerivAt g (g' s) s) :
    ∫ t in (a : ℝ)..y, (1 / log t) • absF g t = ∫ s in log a..log y, s⁻¹ • g s := by
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hayR : (a : ℝ) ≤ y := by exact_mod_cast hay
  have hf : ∀ x ∈ uIcc (a : ℝ) y, HasDerivAt log (x⁻¹) x := fun x hx => by
    rw [uIcc_of_le hayR] at hx
    exact Real.hasDerivAt_log (by linarith [hx.1])
  have hf' : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc (a : ℝ) y) := by
    intro x hx
    rw [uIcc_of_le hayR] at hx
    exact (continuousAt_inv₀ (by linarith [hx.1])).continuousWithinAt
  have hgc : ContinuousOn (fun s : ℝ => s⁻¹ • g s) (log '' uIcc (a : ℝ) y) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [uIcc_of_le hayR] at hx
    have : 0 < log x := log_pos (by linarith [hx.1])
    exact ((continuousAt_inv₀ this.ne').smul (hg _).continuousAt).continuousWithinAt
  have := intervalIntegral.integral_deriv_smul_comp' (g := fun s : ℝ => s⁻¹ • g s) hf hf' hgc
  rw [← this]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [Function.comp, absF, smul_comm (x⁻¹) ((log x)⁻¹), one_div]

theorem abel_core {a y : ℕ} (ha : 2 ≤ a) (hay : a ≤ y) {g g' : ℝ → ℂ}
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : Continuous g') {B B' D : ℝ}
    (hB : ∀ s ∈ Icc (log a) (log y), ‖g s‖ ≤ B ∧ ‖g' s‖ ≤ B')
    (hD : ∀ t ∈ Icc (a : ℝ) y, |(Nat.primeCounting ⌊t⌋₊ : ℝ) - Li t| ≤ D) :
    ‖(∑ k ∈ Finset.Ioc a y, (if k.Prime then (k : ℝ)⁻¹ • g (log k) else 0)) -
      ∫ s in log a..log y, s⁻¹ • g s‖ ≤ D * (2 * B / a + (y - a) * (B + B') / a ^ 2) := by
  classical
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < a := by linarith
  have hayR : (a : ℝ) ≤ y := by exact_mod_cast hay
  have hdiff : ∀ t ∈ Icc (a : ℝ) y, DifferentiableAt ℝ (absF g) t := fun t ht =>
    (absF_hasDerivAt hg (by linarith [ht.1])).differentiableAt
  have hderiv : ∀ t ∈ Icc (a : ℝ) y, deriv (absF g) t = absF' g g' t := fun t ht =>
    (absF_hasDerivAt hg (by linarith [ht.1])).deriv
  have hcont := absF'_continuousOn hg hg' (a := a) (b := y) ha0
  have hint : MeasureTheory.IntegrableOn (deriv (absF g)) (Icc (a : ℝ) y) :=
    (hcont.integrableOn_Icc).congr_fun (fun t ht => (hderiv t ht).symm) measurableSet_Icc
  have hab := sum_mul_eq_sub_sub_integral_mul' (fun k : ℕ => if k.Prime then (1 : ℂ) else 0)
    hay hdiff hint
  simp only [sum_cast_c] at hab
  have hterm : ∀ k : ℕ, absF g k * (if k.Prime then (1 : ℂ) else 0) =
      if k.Prime then (k : ℝ)⁻¹ • g (log k) else 0 := by
    intro k; split_ifs <;> simp [absF]
  simp only [hterm] at hab
  have hI : ∫ t in Ioc (a : ℝ) y, deriv (absF g) t * ((Nat.primeCounting ⌊t⌋₊ : ℝ) : ℂ) =
      ∫ t in Ioc (a : ℝ) y, (Nat.primeCounting ⌊t⌋₊ : ℝ) • absF' g g' t := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [hderiv t (Ioc_subset_Icc_self ht), Complex.real_smul, mul_comm]
  rw [hI] at hab
  have hH : ∀ t ∈ uIcc (a : ℝ) y, HasDerivAt (fun t => Li t • absF g t)
      (Li t • absF' g g' t + (1 / log t) • absF g t) t := by
    intro t ht; rw [uIcc_of_le hayR] at ht
    exact (Li_hasDerivAt (by linarith [ht.1])).smul (absF_hasDerivAt hg (by linarith [ht.1]))
  have hc1 : ContinuousOn (fun t => (1 / log t) • absF g t) (Icc (a : ℝ) y) := by
    intro t ht
    have ht2 : 2 ≤ t := by linarith [ht.1]
    have hl : log t ≠ 0 := (log_pos (by linarith)).ne'
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_const.div (Real.continuousAt_log (by linarith)) hl).smul
      (absF_hasDerivAt hg (by linarith)).continuousAt
  have hc2 : ContinuousOn (fun t => Li t • absF' g g' t) (Icc (a : ℝ) y) :=
    fun t ht => ((Li_continuousAt (by linarith [ht.1])).continuousWithinAt).smul (hcont t ht)
  have hLi := intervalIntegral.integral_eq_sub_of_hasDerivAt hH
    ((hc2.add hc1).intervalIntegrable_of_Icc hayR)
  rw [intervalIntegral.integral_add (hc2.intervalIntegrable_of_Icc hayR)
    (hc1.intervalIntegrable_of_Icc hayR)] at hLi
  have hP : MeasureTheory.IntegrableOn (fun t => (Nat.primeCounting ⌊t⌋₊ : ℝ) • absF' g g' t)
      (Icc (a : ℝ) y) := by
    have := integrableOn_mul_sum_Icc (m := 0) (fun k : ℕ => if k.Prime then (1 : ℂ) else 0)
      ha0.le hcont.integrableOn_Icc
    refine this.congr_fun (fun t _ => ?_) measurableSet_Icc
    simp only [sum_cast_c, Complex.real_smul]; ring
  have hPi : IntervalIntegrable (fun t => (Nat.primeCounting ⌊t⌋₊ : ℝ) • absF' g g' t)
      MeasureTheory.volume (a : ℝ) y := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hayR]; exact hP
  have hLii : IntervalIntegrable (fun t => Li t • absF' g g' t) MeasureTheory.volume (a : ℝ) y :=
    hc2.intervalIntegrable_of_Icc hayR
  rw [← abel_subst ha hay hg]
  have hmain : (∑ k ∈ Finset.Ioc a y, (if k.Prime then (k : ℝ)⁻¹ • g (log k) else 0)) -
      ∫ t in (a : ℝ)..y, (1 / log t) • absF g t =
      ((Nat.primeCounting y : ℝ) - Li y) • absF g y - ((Nat.primeCounting a : ℝ) - Li a) • absF g a
      - ∫ t in (a : ℝ)..y, ((Nat.primeCounting ⌊t⌋₊ : ℝ) - Li t) • absF' g g' t := by
    simp only [sub_smul]
    rw [intervalIntegral.integral_sub hPi hLii,
      intervalIntegral.integral_of_le (μ := MeasureTheory.volume) (f := fun t =>
        (Nat.primeCounting ⌊t⌋₊ : ℝ) • absF' g g' t) hayR]
    rw [hab]
    simp only [Complex.real_smul] at hLi ⊢
    linear_combination (-1 : ℂ) * hLi
  rw [hmain]
  have hB0 : 0 ≤ B ∧ 0 ≤ B' := by
    have := hB (log a) ⟨le_rfl, Real.log_le_log (by linarith) hayR⟩
    exact ⟨le_trans (norm_nonneg _) this.1, le_trans (norm_nonneg _) this.2⟩
  have hlog : ∀ t ∈ Icc (a : ℝ) y, log t ∈ Icc (log a) (log y) := fun t ht =>
    ⟨Real.log_le_log ha0 ht.1, Real.log_le_log (by linarith [ht.1]) ht.2⟩
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hD a ⟨le_rfl, hayR⟩)
  have hEF : ∀ t ∈ Icc (a : ℝ) y,
      ‖((Nat.primeCounting ⌊t⌋₊ : ℝ) - Li t) • absF g t‖ ≤ D * (B / a) := by
    intro t ht
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hD t ht) (absF_norm_le ha0 ht.1 (hB _ (hlog t ht)).1
      (hB _ (hlog t ht)).2).1 (norm_nonneg _) hD0
  have h1 := hEF y ⟨hayR, le_rfl⟩
  have h2 := hEF a ⟨le_rfl, hayR⟩
  simp only [Nat.floor_natCast] at h1 h2
  have h3 : ‖∫ t in (a : ℝ)..y, ((Nat.primeCounting ⌊t⌋₊ : ℝ) - Li t) • absF' g g' t‖ ≤
      D * ((B + B') / a ^ 2) * |(y : ℝ) - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le hayR] at ht
    have ht' : t ∈ Icc (a : ℝ) y := ⟨ht.1.le, ht.2⟩
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hD t ht') (absF_norm_le ha0 ht'.1 (hB _ (hlog t ht')).1
      (hB _ (hlog t ht')).2).2 (norm_nonneg _) hD0
  rw [abs_of_nonneg (sub_nonneg.2 hayR)] at h3
  calc _ ≤ ‖((Nat.primeCounting y : ℝ) - Li y) • absF g y‖ +
        ‖((Nat.primeCounting a : ℝ) - Li a) • absF g a‖ +
        ‖∫ t in (a : ℝ)..y, ((Nat.primeCounting ⌊t⌋₊ : ℝ) - Li t) • absF' g g' t‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _ |>.trans' le_rfl)
    _ ≤ D * (B / a) + D * (B / a) + D * ((B + B') / a ^ 2) * (y - a) := by
        gcongr
    _ = _ := by ring


theorem dyadicPrimes_sum_eq (y : ℕ) (f : ℕ → ℂ) :
    ∑ p ∈ dyadicPrimes y, f p = ∑ k ∈ Finset.Ioc (y / 2) y, (if k.Prime then f k else 0) := by
  unfold dyadicPrimes dyadicInts
  rw [Finset.sum_filter]

theorem log_floor_half_bounds {y : ℕ} (hy : 100 ≤ y) :
    log y - log 2 - 2 / y ≤ log ((y / 2 : ℕ) : ℝ) ∧ log ((y / 2 : ℕ) : ℝ) ≤ log y - log 2 := by
  have hy0 : (0 : ℝ) < y := by positivity
  have hyR : (100 : ℝ) ≤ y := by exact_mod_cast hy
  have ha2 : ((y / 2 : ℕ) : ℝ) ≤ y / 2 := by
    have := Nat.cast_div_le (α := ℝ) (m := y) (n := 2)
    simpa using this
  have ha1 : ((y : ℝ) - 1) / 2 ≤ ((y / 2 : ℕ) : ℝ) := by
    have : y ≤ 2 * (y / 2) + 1 := by omega
    have : (y : ℝ) ≤ 2 * ((y / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hapos : (0 : ℝ) < ((y / 2 : ℕ) : ℝ) := by linarith
  constructor
  · have h1 : log (((y : ℝ) - 1) / 2) ≤ log ((y / 2 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) ha1
    have h2 : log (((y : ℝ) - 1) / 2) = log ((y : ℝ) - 1) - log 2 :=
      Real.log_div (by linarith) (by norm_num)
    have h3 : log (y : ℝ) - log ((y : ℝ) - 1) ≤ 2 / y := by
      rw [← Real.log_div hy0.ne' (by linarith)]
      have := Real.log_le_sub_one_of_pos (show 0 < (y : ℝ) / ((y : ℝ) - 1) by
        apply div_pos hy0; linarith)
      have h4 : (y : ℝ) / ((y : ℝ) - 1) - 1 ≤ 2 / y := by
        rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) hy0]
        nlinarith
      linarith
    linarith
  · have : log ((y / 2 : ℕ) : ℝ) ≤ log ((y : ℝ) / 2) := Real.log_le_log hapos ha2
    rw [Real.log_div hy0.ne' (by norm_num)] at this
    exact this

theorem sqrt_log_ge {L : ℝ} (hL : 1 ≤ L) : sqrt L - 1 ≤ sqrt (L - 1) := by
  have h0 : 0 ≤ L - 1 := by linarith
  have h1 : 1 ≤ sqrt L := by
    rw [show (1 : ℝ) = sqrt 1 by simp]; exact Real.sqrt_le_sqrt hL
  apply Real.le_sqrt_of_sq_le
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ L)]



theorem log_ge_four {y : ℝ} (hyR : 100 ≤ y) : 4 ≤ log y := by
  have : log (100 : ℝ) ≤ log y := Real.log_le_log (by norm_num) hyR
  have h100 : (4 : ℝ) ≤ log 100 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    calc exp 4 = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 4 := by gcongr
      _ ≤ 100 := by norm_num
  linarith

theorem abel_swap {y : ℕ} (hyN : 100 ≤ y) {g g' : ℝ → ℂ} {B : ℝ}
    (hg : ∀ s, HasDerivAt g (g' s) s) (hB0 : 0 ≤ B)
    (hB : ∀ s ∈ Icc (log y - 1) (log y), ‖g s‖ ≤ B) :
    ‖(∑ k ∈ Finset.Ioc (y / 2) y, (if k.Prime then (k : ℝ)⁻¹ • g (log k) else 0)) -
      ∫ s in (log y - log 2)..log y, s⁻¹ • g s‖ ≤
    ‖(∑ k ∈ Finset.Ioc (y / 2) y, (if k.Prime then (k : ℝ)⁻¹ • g (log k) else 0)) -
        ∫ s in log ((y / 2 : ℕ) : ℝ)..log y, s⁻¹ • g s‖ + B * (2 / y) := by
  have hyR : (100 : ℝ) ≤ y := by exact_mod_cast hyN
  have hy0 : (0 : ℝ) < y := by linarith
  obtain ⟨hl1, hl2⟩ := log_floor_half_bounds hyN
  have hL : 4 ≤ log (y : ℝ) := log_ge_four hyR
  have hl2' : log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hl20 : 0 < log 2 := Real.log_pos (by norm_num)
  have h2y : 2 / (y : ℝ) ≤ 1 / 50 := by
    rw [div_le_div_iff₀ hy0 (by norm_num)]; linarith
  set a : ℕ := y / 2 with hadef
  have hcs : ContinuousOn (fun s : ℝ => s⁻¹ • g s) (Icc (log y - 1) (log y)) := by
    intro s hs
    have : s ≠ 0 := by linarith [hs.1]
    exact ((continuousAt_inv₀ this).smul (hg s).continuousAt).continuousWithinAt
  have hi1 : log a ≤ log y - log 2 := hl2
  have hint1 : IntervalIntegrable (fun s : ℝ => s⁻¹ • g s) MeasureTheory.volume (log a)
      (log y - log 2) :=
    (hcs.mono (Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc hi1
  have hint2 : IntervalIntegrable (fun s : ℝ => s⁻¹ • g s) MeasureTheory.volume
      (log y - log 2) (log y) :=
    (hcs.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hdiff : ‖∫ s in log a..(log y - log 2), s⁻¹ • g s‖ ≤ B * |log y - log 2 - log a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le hi1] at hs
    have hs3 : (3 : ℝ) ≤ s := by linarith [hs.1]
    have hsB := (hB s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith))]
    calc s⁻¹ * ‖g s‖ ≤ 1 * B := mul_le_mul (inv_le_one_of_one_le₀ (by linarith)) hsB
          (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  rw [abs_of_nonneg (by linarith)] at hdiff
  have hsw : ‖(∑ k ∈ Finset.Ioc a y, (if k.Prime then (k : ℝ)⁻¹ • g (log k) else 0)) -
      ∫ s in (log y - log 2)..log y, s⁻¹ • g s‖ ≤
      ‖(∑ k ∈ Finset.Ioc a y, (if k.Prime then (k : ℝ)⁻¹ • g (log k) else 0)) -
        ∫ s in log a..log y, s⁻¹ • g s‖ + ‖∫ s in log a..(log y - log 2), s⁻¹ • g s‖ := by
    have : (∑ k ∈ Finset.Ioc a y, (if k.Prime then (k : ℝ)⁻¹ • g (log k) else 0)) -
        ∫ s in (log y - log 2)..log y, s⁻¹ • g s =
        ((∑ k ∈ Finset.Ioc a y, (if k.Prime then (k : ℝ)⁻¹ • g (log k) else 0)) -
        ∫ s in log a..log y, s⁻¹ • g s) + ∫ s in log a..(log y - log 2), s⁻¹ • g s := by
      rw [← hsplit]; ring
    rw [this]; exact norm_add_le _ _
  have h3 : B * (log y - log 2 - log a) ≤ B * (2 / y) :=
    mul_le_mul_of_nonneg_left (by linarith) hB0
  linarith


/-- **Abel summation with the PNT error term** (PDF p. 20, "by the prime number theorem and
Abel summation"): for a `C¹` function `g`, `∑_{p ∈ P(y)} g(ln p)/p = ∫_{ln y − ln 2}^{ln y}
g(s)/s ds + O((B + B') e^{-c √(ln y)})`, `B, B'` bounding `g, g'` on `[ln y − 1, ln y]`. -/
theorem abel_approx (hPNT : PNTWithError) :
    ∃ K c Y₀ : ℝ, 0 ≤ K ∧ 0 < c ∧ c ≤ 1 ∧ ∀ y : ℕ, Y₀ ≤ y →
    ∀ (g g' : ℝ → ℂ) (B B' : ℝ), (∀ s, HasDerivAt g (g' s) s) → Continuous g' →
    (∀ s ∈ Icc (log y - 1) (log y), ‖g s‖ ≤ B ∧ ‖g' s‖ ≤ B') →
    ‖(∑ p ∈ dyadicPrimes y, (p : ℝ)⁻¹ • g (log p)) - ∫ s in (log y - log 2)..log y, s⁻¹ • g s‖
      ≤ K * (B + B') * exp (-c * sqrt (log y)) := by
  obtain ⟨c₀, hc₀, C, hC1, hpnt⟩ := hPNT
  set c := min c₀ 1 with hcdef
  have hc : 0 < c := lt_min hc₀ one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hcc : c ≤ c₀ := min_le_left _ _
  refine ⟨12 * C * exp c + 2, c, 100, by have := exp_pos c; positivity, hc, hc1,
    fun y hy g g' B B' hg hg' hB => ?_⟩
  have hyR : (100 : ℝ) ≤ y := hy
  have hyN : 100 ≤ y := by exact_mod_cast hy
  have hy0 : (0 : ℝ) < y := by linarith
  obtain ⟨hl1, hl2⟩ := log_floor_half_bounds hyN
  have hL : 4 ≤ log (y : ℝ) := log_ge_four hyR
  set a : ℕ := y / 2 with hadef
  have ha50 : 50 ≤ a := by omega
  have ha2 : 2 ≤ a := by omega
  have hay : a ≤ y := Nat.div_le_self _ _
  have haR : (50 : ℝ) ≤ a := by exact_mod_cast ha50
  have hayR : (a : ℝ) ≤ y := by exact_mod_cast hay
  have hy3a : (y : ℝ) ≤ 3 * a := by
    have : y ≤ 3 * a := by omega
    exact_mod_cast this
  have hl2' : log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hl20 : 0 < log 2 := Real.log_pos (by norm_num)
  have h2y : 2 / (y : ℝ) ≤ 1 / 50 := by
    rw [div_le_div_iff₀ hy0 (by norm_num)]; linarith
  have hlogA : log (y : ℝ) - 1 ≤ log a := by linarith
  have hB' : ∀ s ∈ Icc (log (a : ℝ)) (log y), ‖g s‖ ≤ B ∧ ‖g' s‖ ≤ B' := fun s hs =>
    hB s ⟨by linarith [hs.1], hs.2⟩
  have hB0 : 0 ≤ B ∧ 0 ≤ B' := by
    have := hB (log y) ⟨by linarith, le_rfl⟩
    exact ⟨le_trans (norm_nonneg _) this.1, le_trans (norm_nonneg _) this.2⟩
  -- the error bound D
  set D : ℝ := C * y * exp (-c * sqrt (log a)) with hD
  have hDb : ∀ t ∈ Icc (a : ℝ) y, |(Nat.primeCounting ⌊t⌋₊ : ℝ) - Li t| ≤ D := by
    intro t ht
    have ht2 : 2 ≤ t := by linarith [ht.1]
    refine (hpnt t ht2).trans ?_
    have hlt : log a ≤ log t := Real.log_le_log (by linarith) ht.1
    have hs : sqrt (log a) ≤ sqrt (log t) := Real.sqrt_le_sqrt hlt
    have : exp (-c₀ * sqrt (log t)) ≤ exp (-c * sqrt (log a)) := by
      apply Real.exp_le_exp.2
      have h1 : c * sqrt (log a) ≤ c₀ * sqrt (log t) :=
        mul_le_mul hcc hs (Real.sqrt_nonneg _) hc₀.le
      linarith
    have := mul_le_mul ht.2 this (exp_pos _).le hy0.le
    calc C * t * exp (-c₀ * sqrt (log t)) = C * (t * exp (-c₀ * sqrt (log t))) := by ring
      _ ≤ C * (y * exp (-c * sqrt (log a))) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = D := by rw [hD]; ring
  have hcore := abel_core ha2 hay hg hg' hB' hDb
  rw [dyadicPrimes_sum_eq]
  have hsw := abel_swap hyN hg hB0.1 (fun s hs => (hB s hs).1)
  refine hsw.trans ?_
  -- the Abel error
  have hy3 : (y : ℝ) - a ≤ 2 * a := by
    have : y ≤ 2 * a + 1 := by omega
    have : (y : ℝ) ≤ 2 * a + 1 := by exact_mod_cast this
    linarith
  have hbr : 2 * B / a + (y - a) * (B + B') / a ^ 2 ≤ 4 * (B + B') / a := by
    have h1 : (y - a) * (B + B') / (a : ℝ) ^ 2 ≤ 2 * (B + B') / a := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (add_nonneg hB0.1 hB0.2) (by linarith : (0 : ℝ) ≤ a),
        mul_nonneg (mul_nonneg (add_nonneg hB0.1 hB0.2) (by linarith : (0 : ℝ) ≤ a))
          (by linarith : (0 : ℝ) ≤ 2 * a - (y - a))]
    have h2 : 2 * B / (a : ℝ) ≤ 2 * (B + B') / a :=
      div_le_div_of_nonneg_right (by linarith [hB0.2]) (by linarith)
    have : 2 * (B + B') / (a : ℝ) + 2 * (B + B') / a = 4 * (B + B') / a := by ring
    linarith
  have hexp : exp (-c * sqrt (log a)) ≤ exp c * exp (-c * sqrt (log y)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : sqrt (log y) - 1 ≤ sqrt (log a) := by
      refine (sqrt_log_ge (by linarith)).trans (Real.sqrt_le_sqrt hlogA)
    nlinarith
  have hAbel : D * (2 * B / a + (y - a) * (B + B') / a ^ 2) ≤
      12 * C * exp c * (B + B') * exp (-c * sqrt (log y)) := by
    have hDn : 0 ≤ D := by positivity
    calc D * (2 * B / a + (y - a) * (B + B') / a ^ 2) ≤ D * (4 * (B + B') / a) :=
          mul_le_mul_of_nonneg_left hbr hDn
      _ = 4 * C * (y / a) * (B + B') * exp (-c * sqrt (log a)) := by rw [hD]; field_simp
      _ ≤ 4 * C * 3 * (B + B') * (exp c * exp (-c * sqrt (log y))) := by
          have hya : (y : ℝ) / a ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
          have hBB : 0 ≤ B + B' := add_nonneg hB0.1 hB0.2
          have h4 : 4 * C * (y / a) ≤ 4 * C * 3 := by gcongr
          exact mul_le_mul (mul_le_mul_of_nonneg_right h4 hBB) hexp (exp_pos _).le (by positivity)
      _ = _ := by ring
  have hshift : B * (2 / y) ≤ 2 * B * exp (-c * sqrt (log y)) := by
    have h1 : 2 / (y : ℝ) ≤ 2 * exp (-c * sqrt (log y)) := by
      have : (y : ℝ)⁻¹ = exp (-log y) := by rw [Real.exp_neg, Real.exp_log hy0]
      have h2 : exp (-log y) ≤ exp (-c * sqrt (log y)) := by
        apply Real.exp_le_exp.2
        have hs0 : 0 ≤ sqrt (log y) := Real.sqrt_nonneg _
        have hs1 : 1 ≤ sqrt (log y) := by
          rw [show (1 : ℝ) = sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
        have hs2 : sqrt (log y) * sqrt (log y) = log y := Real.mul_self_sqrt (by linarith)
        nlinarith
      calc 2 / (y : ℝ) = 2 * (y : ℝ)⁻¹ := by ring
        _ ≤ _ := by rw [this]; linarith
    calc B * (2 / y) ≤ B * (2 * exp (-c * sqrt (log y))) := mul_le_mul_of_nonneg_left h1 hB0.1
      _ = _ := by ring
  have hE0 := exp_pos (-c * sqrt (log (y : ℝ)))
  have hBB : 0 ≤ B + B' := add_nonneg hB0.1 hB0.2
  have hfin : 12 * C * exp c * (B + B') * exp (-c * sqrt (log y)) +
      B * (2 * exp (-c * sqrt (log y)))
      ≤ (12 * C * exp c + 2) * (B + B') * exp (-c * sqrt (log y)) := by
    have : (12 * C * exp c + 2) * (B + B') * exp (-c * sqrt (log y)) =
        12 * C * exp c * (B + B') * exp (-c * sqrt (log y)) +
        2 * (B + B') * exp (-c * sqrt (log y)) := by ring
    rw [this]
    have : B * (2 * exp (-c * sqrt (log y))) ≤ 2 * (B + B') * exp (-c * sqrt (log y)) := by
      nlinarith [mul_nonneg hB0.2 hE0.le]
    linarith
  linarith [hcore, hAbel, hshift, hfin]

end IntegerFactorization
