import Mathlib.RingTheory.Polynomial.Resultant.Basic
import IntegerFactorization.Sec5.Hadamard
import IntegerFactorization.Sec5.FormField

/-!
# Hadamard bound for the discriminant of `f̃` (PDF p. 42)

`|Δ̃| ≤ d^{3d} (2M)^{d²}`: Hadamard's inequality (`abs_det_le_prod_sqrt`) applied to the
Sylvester matrix of `(f̃, f̃′)` after scaling rows and columns by powers of `B = 2M`.
-/

namespace IntegerFactorization

open Polynomial Matrix

/-- Scaled Hadamard: if `|A_{ij}| B^{u_i} ≤ x B^{w_j}` then
`|det A| B^{∑ u} ≤ B^{∑ w} (√n x)^n`. -/
theorem abs_det_mul_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {B : ℝ} (hB : 0 < B)
    (u w : Fin n → ℕ) {x : ℝ} (hx : ∀ i j, |A i j| * B ^ u i ≤ x * B ^ w j) :
    |A.det| * B ^ (∑ i, u i) ≤ B ^ (∑ j, w j) * (√n * x) ^ n := by
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => B ^ u i * A i j / B ^ w j
  have hS : S.det = (∏ i, B ^ u i) * (∏ j, (B ^ w j)⁻¹) * A.det := by
    have h1 : S = Matrix.of fun i j => (B ^ u i) *
        (Matrix.of (fun i j => (B ^ w j)⁻¹ * A i j) i j) := by
      ext i j; simp [S]; ring
    rw [h1, det_mul_column, det_mul_row, mul_assoc]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hBp : ∀ k : ℕ, 0 < B ^ k := fun k => pow_pos hB k
  have hSij : ∀ i j, |S i j| ≤ x := by
    intro i j
    simp only [S, Matrix.of_apply]
    rw [abs_div, abs_mul, abs_of_pos (hBp _), abs_of_pos (hBp _), div_le_iff₀ (hBp _)]
    linarith only [hx i j, mul_comm |A i j| (B ^ u i)]
  have hx0 : 0 ≤ x := le_trans (abs_nonneg _) (hSij ⟨0, hn⟩ ⟨0, hn⟩)
  have hcol : ∀ j, √(∑ i, S i j ^ 2) ≤ √n * x := by
    intro j
    rw [show √(n : ℝ) * x = √((n : ℝ) * x ^ 2) by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hx0]]
    apply Real.sqrt_le_sqrt
    calc ∑ i, S i j ^ 2 ≤ ∑ _i : Fin n, x ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hSij i j) 2
      _ = n * x ^ 2 := by simp
  have hH : |S.det| ≤ (√n * x) ^ n := by
    calc |S.det| ≤ ∏ j, √(∑ i, S i j ^ 2) := abs_det_le_prod_sqrt S
      _ ≤ ∏ _j : Fin n, (√n * x) := by
          exact Finset.prod_le_prod₀ (fun j _ => Real.sqrt_nonneg _) (fun j _ => hcol j)
      _ = (√n * x) ^ n := by simp
  have hP1 : 0 < ∏ i, B ^ u i := Finset.prod_pos fun i _ => hBp _
  have hP2 : 0 < ∏ j, (B ^ w j)⁻¹ := Finset.prod_pos fun i _ => inv_pos.2 (hBp _)
  have hP2' : ∏ j, (B ^ w j)⁻¹ = (B ^ (∑ j, w j))⁻¹ := by
    rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hS, abs_mul, abs_mul, abs_of_pos hP1, abs_of_pos hP2, hP2', Finset.prod_pow_eq_pow_sum] at hH
  have hBw := hBp (∑ j, w j)
  have : (B ^ ∑ i, u i) * (B ^ ∑ j, w j)⁻¹ * |A.det| * B ^ (∑ j, w j) ≤
      (√n * x) ^ n * B ^ (∑ j, w j) := by gcongr
  have e : (B ^ ∑ i, u i) * (B ^ ∑ j, w j)⁻¹ * |A.det| * B ^ (∑ j, w j) =
      |A.det| * B ^ (∑ i, u i) := by field_simp
  rw [e] at this
  linarith only [this, mul_comm ((√n * x) ^ n) (B ^ (∑ j, w j))]

end IntegerFactorization
