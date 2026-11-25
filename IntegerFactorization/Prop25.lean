import Mathlib

/-!
# Proposition 2.5(2), conductor part: `f̃'(θ) 𝒪_K ⊆ ℤ[θ]`

For an algebraic integer `θ` generating a number field `K`, with monic minimal polynomial
`f̃ = minpoly ℤ θ`, every `y ∈ 𝒪_K` satisfies `f̃'(θ) y ∈ ℤ[θ]`. This is the inclusion used in
Lemma 5.2 (the square root `β̂` is computed for `f̃'(θ)² Γ`). It follows from Mathlib's
`conductor_mul_differentIdeal` (`𝔣 · 𝔇 = (f̃'(θ))`), since `𝔣 · 𝔇 ⊆ 𝔣`.

The remaining claims of Prop. 2.5 (Jordan–Hölder length valuations on the non-maximal order
`ℤ[θ]` and the bound `dim_{𝔽₂} V_A/(K^×)² ≤ 2d log₂(|Δ̃|+4) + d`, which uses Dirichlet's unit
theorem, Minkowski's bound and a divisor-function count of ideals) are not formalized yet.
-/

namespace IntegerFactorization

open Polynomial NumberField

theorem deriv_mul_ringOfIntegers_mem_adjoin (L : Type*) [Field L] [NumberField L]
    (θ : 𝓞 L) (hθ : Algebra.adjoin ℚ {algebraMap (𝓞 L) L θ} = ⊤) (y : 𝓞 L) :
    aeval θ (derivative (minpoly ℤ θ)) * y ∈ Algebra.adjoin ℤ {θ} := by
  have h := conductor_mul_differentIdeal ℤ ℚ L θ hθ
  have hmem : aeval θ (derivative (minpoly ℤ θ)) ∈ conductor ℤ θ := by
    have h1 : aeval θ (derivative (minpoly ℤ θ)) ∈ conductor ℤ θ * differentIdeal ℤ (𝓞 L) := by
      rw [h]; exact Ideal.mem_span_singleton_self _
    exact (Ideal.mul_le_inf.trans inf_le_left) h1
  exact (mem_conductor_iff.1 hmem) y

end IntegerFactorization
