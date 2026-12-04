module

public import IntegerFactorization.Sec3.LLTInt

@[expose] public section

/-!
# Lemma 3.5(3), local limit bound: the window probability `Pwin` via Gaussian kernels

`1_{|x| ≤ κ₀} ≤ e^{1/2} g_{κ₀}(x)` and `1_{|x| ≤ κ₀} ≥ g_{κ₀/3}(x) − e^{-4} g_{κ₀}(x)`, where
`g_s(x) = e^{-x²/(2s²)}`; averaging over the law and using `gauss_law` reduces `Pwin` to the
Fourier integrals `Jint`.
-/

namespace IntegerFactorization

open Real MeasureTheory

/-- The window probability for a generic finite law: `m` independent draws from `A` with
weights `w`, values `v`; `P[|∑ v(qᵢ) − xs| ≤ κ₀]`. `Qwin` is the case `w p = 1/(Z_P p)`,
`v = ln`. -/
noncomputable def Pwin (A : Finset ℕ) (w v : ℕ → ℝ) (m : ℕ) (xs : ℝ) : ℝ :=
  ∑ q ∈ Fintype.piFinset (fun _ : Fin m => A),
    (∏ i, w (q i)) * (if |∑ i, v (q i) - xs| ≤ κ0 then 1 else 0)

theorem ind_le_gauss (x : ℝ) :
    (if |x| ≤ κ0 then (1 : ℝ) else 0) ≤ exp (1 / 2) * exp (-x ^ 2 / (2 * κ0 ^ 2)) := by
  have hk := kappa_pos
  have h0 : 0 ≤ exp (1 / 2) * exp (-x ^ 2 / (2 * κ0 ^ 2)) := by positivity
  split_ifs with h
  · rw [← Real.exp_add]
    apply Real.one_le_exp
    have : x ^ 2 ≤ κ0 ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg x) h 2
      rwa [sq_abs] at this
    have e : -x ^ 2 / (2 * κ0 ^ 2) = -(x ^ 2 / (2 * κ0 ^ 2)) := by ring
    rw [e]
    have : x ^ 2 / (2 * κ0 ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  · exact h0

theorem ind_ge_gauss (x : ℝ) :
    exp (-x ^ 2 / (2 * (κ0 / 3) ^ 2)) - exp (-4) * exp (-x ^ 2 / (2 * κ0 ^ 2)) ≤
      (if |x| ≤ κ0 then (1 : ℝ) else 0) := by
  have hk := kappa_pos
  split_ifs with h
  · have h1 : exp (-x ^ 2 / (2 * (κ0 / 3) ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ x ^ 2 / (2 * (κ0 / 3) ^ 2) := by positivity
      have e : -x ^ 2 / (2 * (κ0 / 3) ^ 2) = -(x ^ 2 / (2 * (κ0 / 3) ^ 2)) := by ring
      linarith
    have h2 : 0 ≤ exp (-4) * exp (-x ^ 2 / (2 * κ0 ^ 2)) := by positivity
    linarith
  · rw [not_le] at h
    have hx : κ0 ^ 2 ≤ x ^ 2 := by
      have := pow_le_pow_left₀ hk.le h.le 2
      rwa [sq_abs] at this
    have : exp (-x ^ 2 / (2 * (κ0 / 3) ^ 2)) ≤ exp (-4) * exp (-x ^ 2 / (2 * κ0 ^ 2)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have e1 : -x ^ 2 / (2 * (κ0 / 3) ^ 2) = -(9 * x ^ 2) / (2 * κ0 ^ 2) := by
        field_simp; ring
      have e2 : -4 + -x ^ 2 / (2 * κ0 ^ 2) = (-(8 * κ0 ^ 2) - x ^ 2) / (2 * κ0 ^ 2) := by
        field_simp; ring
      rw [e1, e2]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    linarith


theorem gauss_sum_eq (A : Finset ℕ) (w v : ℕ → ℝ) (μ : ℝ) (m : ℕ) (xs s : ℝ) (hs : 0 < s) :
    ∑ q ∈ Fintype.piFinset (fun _ : Fin m => A), (∏ i, w (q i)) *
        exp (-(∑ i, v (q i) - xs) ^ 2 / (2 * s ^ 2)) =
      s / √(2 * π) * (Jint A w (fun p => v p - μ) m s (xs - m * μ)).re := by
  have h := gauss_law A w (fun p => v p - μ) m s (xs - m * μ) hs
  have e : ∀ q : Fin m → ℕ, (∑ i, (v (q i) - μ)) - (xs - m * μ) = ∑ i, v (q i) - xs := by
    intro q
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  simp only [e] at h
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h2
  exact h2

theorem Pwin_upper_gauss (A : Finset ℕ) (w v : ℕ → ℝ) (μ : ℝ) (m : ℕ) (xs : ℝ)
    (hw0 : ∀ p ∈ A, 0 ≤ w p) :
    Pwin A w v m xs ≤ exp (1 / 2) * (κ0 / √(2 * π) *
      (Jint A w (fun p => v p - μ) m κ0 (xs - m * μ)).re) := by
  have hk := kappa_pos
  rw [← gauss_sum_eq A w v μ m xs κ0 hk, Finset.mul_sum]
  unfold Pwin
  refine Finset.sum_le_sum fun q hq => ?_
  have hP : 0 ≤ ∏ i, w (q i) := Finset.prod_nonneg fun i _ =>
    hw0 _ (Fintype.mem_piFinset.1 hq i)
  have := ind_le_gauss (∑ i, v (q i) - xs)
  calc (∏ i, w (q i)) * (if |∑ i, v (q i) - xs| ≤ κ0 then (1 : ℝ) else 0) ≤
      (∏ i, w (q i)) * (exp (1 / 2) * exp (-(∑ i, v (q i) - xs) ^ 2 / (2 * κ0 ^ 2))) :=
        mul_le_mul_of_nonneg_left this hP
    _ = _ := by ring

theorem Pwin_lower_gauss (A : Finset ℕ) (w v : ℕ → ℝ) (μ : ℝ) (m : ℕ) (xs : ℝ)
    (hw0 : ∀ p ∈ A, 0 ≤ w p) :
    (κ0 / 3) / √(2 * π) * (Jint A w (fun p => v p - μ) m (κ0 / 3) (xs - m * μ)).re -
      exp (-4) * (κ0 / √(2 * π) * (Jint A w (fun p => v p - μ) m κ0 (xs - m * μ)).re) ≤
      Pwin A w v m xs := by
  have hk := kappa_pos
  rw [← gauss_sum_eq A w v μ m xs (κ0 / 3) (by positivity), ← gauss_sum_eq A w v μ m xs κ0 hk,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  unfold Pwin
  refine Finset.sum_le_sum fun q hq => ?_
  have hP : 0 ≤ ∏ i, w (q i) := Finset.prod_nonneg fun i _ =>
    hw0 _ (Fintype.mem_piFinset.1 hq i)
  have := ind_ge_gauss (∑ i, v (q i) - xs)
  calc (∏ i, w (q i)) * exp (-(∑ i, v (q i) - xs) ^ 2 / (2 * (κ0 / 3) ^ 2)) -
        exp (-4) * ((∏ i, w (q i)) * exp (-(∑ i, v (q i) - xs) ^ 2 / (2 * κ0 ^ 2))) =
      (∏ i, w (q i)) * (exp (-(∑ i, v (q i) - xs) ^ 2 / (2 * (κ0 / 3) ^ 2)) -
        exp (-4) * exp (-(∑ i, v (q i) - xs) ^ 2 / (2 * κ0 ^ 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this hP

end IntegerFactorization
