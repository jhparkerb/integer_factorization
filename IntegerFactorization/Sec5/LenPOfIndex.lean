import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Discriminant
import IntegerFactorization.ClassicalInputs
import IntegerFactorization.Alg.Lengths

/-!
# `|A/γA| = |N(γ)|` from the index formula `disc(H) = [G : H]² disc(G)` (PDF p. 42)

For `A = ℤ[θ] ⊆ 𝓞_K` with `ℚ(θ) = K` and `0 ≠ γ ∈ A`: apply `DiscIndexFormula` (Marcus, Ch. 2,
Ex. 27(c)) to `G = A` and `H = γA`, using `disc(γ b) = N(γ)² disc(b)`.
-/

namespace IntegerFactorization

open NumberField Module Matrix

section MulDiscr

variable {K : Type} [Field K] [NumberField K]

/-- `disc(γ b) = N(γ)² disc(b)` for a `ℚ`-basis `b` of `K`. -/
theorem discr_mul_basis {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K) (γ : K) :
    Algebra.discr ℚ (fun i => γ * b i) = (Algebra.norm ℚ γ) ^ 2 * Algebra.discr ℚ b := by
  have h1 : (fun i => γ * b i) =
      b ᵥ* (Algebra.leftMulMatrix b γ).map (algebraMap ℚ K) := by
    funext i
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
    conv_lhs => rw [← b.sum_repr (γ * b i)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Algebra.smul_def, mul_comm]
  rw [h1, Algebra.discr_of_matrix_vecMul, ← Algebra.norm_eq_matrix_det b γ]

end MulDiscr

section Index

variable {K : Type} [Field K] [NumberField K]

/-- The degree of `minpoly ℤ θ` is `[K : ℚ]` when `ℚ(θ) = K`. -/
theorem natDegree_minpoly_int (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (minpoly ℤ θ).natDegree = Module.finrank ℚ K := by
  have hint : IsIntegral ℤ θ := Algebra.IsIntegral.isIntegral θ
  have h1 : minpoly ℚ (algebraMap (𝓞 K) K θ) = (minpoly ℤ θ).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions ℚ K hint
  have hintQ : IsIntegral ℚ (θ : K) := IsIntegral.of_finite ℚ _
  have h3 := (PowerBasis.ofAdjoinEqTop hintQ hθ).finrank
  rw [PowerBasis.ofAdjoinEqTop_dim, show (θ : K) = algebraMap (𝓞 K) K θ from rfl, h1,
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int] at h3
  exact h3.symm

end Index

end IntegerFactorization
