import Mathlib.Data.Nat.Factorization.Basic
import IntegerFactorization.Sec3.Weight

/-!
# Definitions for the evaluation of `w̃_{y₁,u₀}(n)` (Lemma 3.5(1), PDF pp. 18–19)
-/

namespace IntegerFactorization

/-- The integer `n = ∏ pᵢ^{eᵢ}` encoded by `[p₁, e₁, …, p_k, e_k]`. -/
def decodeFactored : List ℤ → ℕ
  | p :: e :: rest => p.toNat ^ e.toNat * decodeFactored rest
  | _ => 1

/-- The prime factors of `n` lying in `P(y₁) = {p : y₁/2 < p ≤ y₁}`. -/
def pPart (y₁ n : ℕ) : Finset ℕ := n.primeFactors.filter fun p => y₁ < 2 * p ∧ p ≤ y₁

/-- The part of `n` coprime to `P(y₁)`. -/
def offPart (y₁ n : ℕ) : ℕ := ∏ p ∈ n.primeFactors \ pPart y₁ n, p ^ n.factorization p

/-- Closed form of `w̃_{y₁,u₀}(n)`: with `c = ∑_{q ∈ P(y₁)} v_q(n)`, `F = ∏_{q ∈ P(y₁)} v_q(n)!`
and `m = ` the part of `n` off `P(y₁)`, the value is `1/F` if `m = 1, c = 4u₀` (case `m₁` prime),
`1/(4u₀ F)` if `m ∈ I(y₁), c = 4u₀ − 1` (case `m₁` composite, `m₁ = m`), and `0` otherwise. -/
def wtFormula (y₁ u₀ n : ℕ) : ℚ :=
  let c := ∑ p ∈ pPart y₁ n, n.factorization p
  let F : ℚ := ∏ p ∈ pPart y₁ n, ((n.factorization p).factorial : ℚ)
  let m := offPart y₁ n
  (if m = 1 ∧ c = 4 * u₀ then 1 / F else 0) +
    (if y₁ < 2 * m ∧ m ≤ y₁ ∧ c + 1 = 4 * u₀ then 1 / (4 * u₀ * F) else 0)

end IntegerFactorization
