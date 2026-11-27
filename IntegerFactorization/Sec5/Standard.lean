import IntegerFactorization.Sec5.QuadChar
import IntegerFactorization.Alg.Lengths

/-!
# Standard facts used in §5 that Mathlib lacks

Each lemma below is a textbook theorem (not new in the paper), stated faithfully and left
`sorry`, tagged `-- STANDARD: <reference>`; the owner may move them into `ClassicalInputs`.
-/

namespace IntegerFactorization

open NumberField

variable {K : Type} [Field K] [NumberField K]

-- STANDARD: Dedekind–Kummer theorem (Neukirch, ANT, I.8.3; Cohen, GTM 138, Thm 4.8.13;
-- Marcus, Number Fields, Thm 27) for the index-prime case `ℓ ∤ disc(minpoly θ)`, which implies
-- `ℓ ∤ [𝓞_K : ℤ[θ]]`.
/-- Let `θ ∈ 𝓞_K` generate `K`, `ℓ` a prime with `ℓ ∤ disc(minpoly_ℤ θ)` and `s` an integer with
`ℓ ∣ minpoly_ℤ θ (s)`. Then `𝔏 = (ℓ, θ − s)` is a prime of `𝓞_K` of residue degree one
(`𝓞_K/𝔏 ≅ 𝔽_ℓ` via `π` with `π θ = s`), and `ℓ` is a uniformizer at `𝔏` (`ord_𝔏(ℓ) = 1`:
`ℓ 𝓞_K = 𝔏 · 𝔞` with `𝔞 ⊄ 𝔏`), i.e. every `x ∈ K^×` is `ℓ^k a/b` with `a, b ∈ 𝓞_K ∖ 𝔏`. -/
theorem dedekindKummer (θ : 𝓞 K) (_hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (ℓ s : ℕ)
    (_hℓ : ℓ.Prime) (_hnd : ¬ (ℓ : ℤ) ∣ discTilde θ)
    (_hs : (ℓ : ℤ) ∣ (minpoly ℤ θ).eval (s : ℤ)) :
    ∃ Q : QuadData K ℓ, Q.𝔏 = Ideal.span {(ℓ : 𝓞 K), θ - (s : 𝓞 K)} ∧ Q.π θ = (s : ZMod ℓ) := by
  sorry

end IntegerFactorization
