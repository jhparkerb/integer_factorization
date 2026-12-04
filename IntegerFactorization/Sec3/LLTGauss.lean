module

public import IntegerFactorization.Sec3.PrimeChar
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section

/-!
# Local limit bound (PDF p. 20): Gaussian kernel and Fourier inversion for a finite law

For `s > 0` the Gaussian `e^{-x²/(2s²)}` is `(s/√(2π)) ∫ e^{-s²t²/2} e^{itx} dt`; averaging over a
finite law (a finite sum) gives `E[g_s(S − c)] = (s/√(2π)) ∫ e^{-s²t²/2} e^{-itc} φ(t)^m dt`.
-/

namespace IntegerFactorization

open Real MeasureTheory

/-- `∫ e^{-s²t²/2} e^{itx} dt = (√(2π)/s) e^{-x²/(2s²)}`. -/
theorem gauss_fourier (s x : ℝ) (hs : 0 < s) :
    ∫ t : ℝ, Complex.exp (Complex.I * (x * t : ℝ)) *
        Complex.exp (-((s ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) =
      ((√(2 * π) / s * exp (-x ^ 2 / (2 * s ^ 2)) : ℝ) : ℂ) := by
  have hb : 0 < (((s ^ 2 / 2 : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re]; positivity
  have h := fourierIntegral_gaussian hb (x : ℂ)
  have e1 : ∀ t : ℝ, Complex.exp (Complex.I * ((x * t : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) := fun t => by push_cast; ring_nf
  simp_rw [e1]
  rw [h]
  have hpos : (0 : ℝ) ≤ π / (s ^ 2 / 2) := by positivity
  have e2 : (((π : ℂ) / (((s ^ 2 / 2 : ℝ)) : ℂ)) ^ (1 / 2 : ℂ)) = ((√(2 * π) / s : ℝ) : ℂ) := by
    have := Complex.ofReal_cpow hpos (1 / 2)
    have e3 : (((π / (s ^ 2 / 2) : ℝ)) : ℂ) = (π : ℂ) / (((s ^ 2 / 2 : ℝ)) : ℂ) := by
      push_cast; ring
    rw [← e3]
    have e4 : (((1 / 2 : ℝ)) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
    rw [← e4, ← this]
    congr 1
    rw [← Real.sqrt_eq_rpow, show π / (s ^ 2 / 2) = 2 * π / s ^ 2 by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq hs.le]
  rw [e2]
  have e5 : (-(x : ℂ) ^ 2 / (4 * (((s ^ 2 / 2 : ℝ)) : ℂ))) =
      ((-x ^ 2 / (2 * s ^ 2) : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  rw [e5, ← Complex.ofReal_exp, ← Complex.ofReal_mul]


/-- The characteristic function `φ(t) = ∑ w(p) e^{itX(p)}` of a finite law. -/
noncomputable def lawPhi (A : Finset ℕ) (w X : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ p ∈ A, (w p : ℂ) * Complex.exp (Complex.I * ((t * X p : ℝ) : ℂ))

theorem lawPhi_pow (A : Finset ℕ) (w X : ℕ → ℝ) (m : ℕ) (t c : ℝ) :
    ∑ q ∈ Fintype.piFinset (fun _ : Fin m => A), (((∏ i, w (q i) : ℝ)) : ℂ) *
        Complex.exp (Complex.I * (((∑ i, X (q i)) - c) * t : ℝ)) =
      Complex.exp (-(Complex.I * (c * t : ℝ))) * (lawPhi A w X t) ^ m := by
  have h1 : (lawPhi A w X t) ^ m = ∑ q ∈ Fintype.piFinset (fun _ : Fin m => A),
      ∏ i, ((w (q i) : ℂ) * Complex.exp (Complex.I * ((t * X (q i) : ℝ) : ℂ))) := by
    have := Finset.prod_univ_sum (fun _ : Fin m => A)
      (fun _ p => (w p : ℂ) * Complex.exp (Complex.I * ((t * X p : ℝ) : ℂ)))
    rw [← this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Complex.exp_sum]
  have hexp : Complex.exp (Complex.I * ((((∑ i, X (q i)) - c) * t : ℝ) : ℂ)) =
      Complex.exp (-(Complex.I * ((c * t : ℝ) : ℂ))) *
        Complex.exp (∑ i, Complex.I * ((t * X (q i) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hexp]
  ring


theorem gauss_integrable (s x : ℝ) (hs : 0 < s) :
    Integrable fun t : ℝ => Complex.exp (Complex.I * ((x * t : ℝ) : ℂ)) *
        Complex.exp (-((s ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
  have hb : 0 < (((s ^ 2 / 2 : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re]; positivity
  have h := integrable_cexp_quadratic hb (Complex.I * x) 0
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [add_zero, ← Complex.exp_add]
  congr 1
  push_cast; ring

theorem gauss_law (A : Finset ℕ) (w X : ℕ → ℝ) (m : ℕ) (s c : ℝ) (hs : 0 < s) :
    ((∑ q ∈ Fintype.piFinset (fun _ : Fin m => A), (∏ i, w (q i)) *
        exp (-((∑ i, X (q i)) - c) ^ 2 / (2 * s ^ 2)) : ℝ) : ℂ) =
      ((s / √(2 * π) : ℝ) : ℂ) * ∫ t : ℝ, Complex.exp (-((s ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) *
        (Complex.exp (-(Complex.I * ((c * t : ℝ) : ℂ))) * (lawPhi A w X t) ^ m) := by
  have h2pi : (0 : ℝ) < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have key : ∀ x : ℝ, ((exp (-x ^ 2 / (2 * s ^ 2)) : ℝ) : ℂ) = ((s / √(2 * π) : ℝ) : ℂ) *
      ∫ t : ℝ, Complex.exp (Complex.I * (x * t : ℝ)) *
        Complex.exp (-((s ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
    intro x
    rw [gauss_fourier s x hs, ← Complex.ofReal_mul]
    congr 1
    field_simp
  set Q := Fintype.piFinset (fun _ : Fin m => A) with hQ
  calc ((∑ q ∈ Q, (∏ i, w (q i)) * exp (-((∑ i, X (q i)) - c) ^ 2 / (2 * s ^ 2)) : ℝ) : ℂ)
      = ∑ q ∈ Q, (((∏ i, w (q i) : ℝ)) : ℂ) *
          ((exp (-((∑ i, X (q i)) - c) ^ 2 / (2 * s ^ 2)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun q _ => Complex.ofReal_mul _ _
    _ = ((s / √(2 * π) : ℝ) : ℂ) * ∑ q ∈ Q, ∫ t : ℝ, (((∏ i, w (q i) : ℝ)) : ℂ) *
          (Complex.exp (Complex.I * (((∑ i, X (q i)) - c) * t : ℝ)) *
          Complex.exp (-((s ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [key, integral_const_mul]
        ring
    _ = ((s / √(2 * π) : ℝ) : ℂ) * ∫ t : ℝ, ∑ q ∈ Q, (((∏ i, w (q i) : ℝ)) : ℂ) *
          (Complex.exp (Complex.I * (((∑ i, X (q i)) - c) * t : ℝ)) *
          Complex.exp (-((s ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)) := by
        rw [MeasureTheory.integral_finsetSum _ (fun q _ => (gauss_integrable s _ hs).const_mul _)]
    _ = _ := by
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only
        have := lawPhi_pow A w X m t c
        calc _ = (∑ q ∈ Q, (((∏ i, w (q i) : ℝ)) : ℂ) *
            Complex.exp (Complex.I * (((∑ i, X (q i)) - c) * t : ℝ))) *
              Complex.exp (-((s ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun q _ => by ring
          _ = _ := by rw [this]; ring

end IntegerFactorization
