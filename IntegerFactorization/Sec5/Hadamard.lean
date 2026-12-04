module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Hadamard's inequality for real determinants

`|det A| ≤ ∏_j ‖column j‖` (Hadamard 1893; Mathlib has the inequality only for the volume form
of an oriented inner product space, `Orientation.abs_volumeForm_apply_le`; here it is
transported to matrices through Gram–Schmidt).
-/

namespace IntegerFactorization

open InnerProductSpace

/-- **Hadamard's inequality** (columns): `|det A| ≤ ∏_j (∑_i A_{ij}²)^{1/2}`. -/
theorem abs_det_le_prod_sqrt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ j, √(∑ i, A i j ^ 2) := by
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun j => WithLp.toLp 2 (fun i => A i j)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  let b := gramSchmidtOrthonormalBasis hfin v
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have h1 : b.toBasis.det v = ∏ i, inner ℝ (b i) (v i) := gramSchmidtOrthonormalBasis_det hfin v
  have h2 : e.det v = A.det := by
    rw [Module.Basis.det_apply]
    congr 1
  have h3 : e.det v = e.det b.toBasis * b.toBasis.det v := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply, ← Matrix.det_mul,
      Module.Basis.toMatrix_mul_toMatrix]
  have h4 : |e.det b.toBasis| = 1 := by
    rcases (EuclideanSpace.basisFun (Fin n) ℝ).det_to_matrix_orthonormalBasis_real b with h | h
    · simp [e, h]
    · simp [e, h]
  rw [← h2, h3, abs_mul, h4, one_mul, h1, Finset.abs_prod]
  gcongr with j
  calc |inner ℝ (b j) (v j)| ≤ ‖b j‖ * ‖v j‖ := abs_real_inner_le_norm _ _
    _ = ‖v j‖ := by simp [b.orthonormal.1 j]
    _ = _ := by
      rw [EuclideanSpace.norm_eq]
      simp [v]

end IntegerFactorization
