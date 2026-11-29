import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Pinning `f mod 3` (§1.2 item 2, §4)

The paper pins `f_c̃(X, 1) ≡ h₀(X) (mod 3)` with `h₀ ∈ 𝔽₃[X]` monic irreducible of degree
`d ≥ 2`, and claims that then `3 ∤ f(a, b)` for every primitive pair `(a, b)`.
This file only defines the binary form `homogEval` and the reduction `reduceMod3`; the claim
is not proved here. Irreducibility over `ℚ` is the standard
`Polynomial.Monic.irreducible_of_irreducible_map`-type argument and is not repeated here.
-/

namespace IntegerFactorization

open Polynomial

/-- The binary form `f(a, b) = ∑_{i ≤ d} cᵢ aⁱ b^{d-i}`. -/
def homogEval (d : ℕ) (c : ℕ → ℤ) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (d + 1), c i * a ^ i * b ^ (d - i)

/-- The reduction `f(X, 1) mod 3`. -/
noncomputable def reduceMod3 (d : ℕ) (c : ℕ → ℤ) : (ZMod 3)[X] :=
  ∑ i ∈ Finset.range (d + 1), C (c i : ZMod 3) * X ^ i

end IntegerFactorization
