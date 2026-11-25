import IntegerFactorization.Params

/-!
# Definition 3.4 — single-integer hybrid smooth weight; Lemma 3.5(1) (`paper.txt:1334–1478`)

Items D3.4 and L3.5(1). The computability half of L3.5(1) is `lemma_3_5_1_eval` in `Sec3/Algorithms.lean`.
-/

namespace IntegerFactorization

open Real

/-- `I(y₁) = (y₁/2, y₁] ∩ ℤ`. -/
def dyadicInts (y₁ : ℕ) : Finset ℕ := Finset.Ioc (y₁ / 2) y₁

/-- `P(y₁) = {p prime : y₁/2 < p ≤ y₁}`. -/
def dyadicPrimes (y₁ : ℕ) : Finset ℕ := (dyadicInts y₁).filter Nat.Prime

/-- The representations `n = m₁ p₁ ⋯ p_{4u₀−1}` with `m₁ ∈ I(y₁)`, `pᵢ ∈ P(y₁)`. -/
def weightReps (y₁ u₀ n : ℕ) : Finset (ℕ × (Fin (4 * u₀ - 1) → ℕ)) :=
  (dyadicInts y₁ ×ˢ Fintype.piFinset (fun _ => dyadicPrimes y₁)).filter
    (fun x => x.1 * ∏ i, x.2 i = n)

/-- `w_{y₁,u₀}(n) = (c₀ ∗ c₁ ∗ c₁ ∗ c₁)(n)`, the number of representations. -/
def weight (y₁ u₀ n : ℕ) : ℕ := (weightReps y₁ u₀ n).card

/-- `w̃_{y₁,u₀}(n) = w_{y₁,u₀}(n)/(4u₀)!` on `ℤ`, and `0` for `n ≤ 0`. -/
def wt (y₁ u₀ : ℕ) (n : ℤ) : ℚ :=
  if 0 < n then (weight y₁ u₀ n.toNat : ℚ) / (4 * u₀).factorial else 0

/-- `n` is `y`-smooth (`P⁺(|n|) ≤ y`). -/
def IsSmooth (y : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ≤ y

/-- **L3.5(1)** support and range of `w̃` (valid for all `y₁ ≥ 2^100`, `u₀ ≥ 10`). -/
theorem lemma_3_5_1 (y₁ u₀ n : ℕ) (hy : 2 ^ 100 ≤ y₁) (hu : 10 ≤ u₀)
    (hn : 0 < wt y₁ u₀ n) :
    IsSmooth y₁ n ∧ ((y₁ : ℚ) / 2) ^ (4 * u₀) < n ∧ n ≤ y₁ ^ (4 * u₀) ∧ wt y₁ u₀ n ≤ 1 ∧
      (∃ k : ℕ, wt y₁ u₀ n * (4 * u₀).factorial = k) ∧
      ((∀ q ∈ dyadicPrimes y₁, n.factorization q ≤ 1) →
        wt y₁ u₀ n = 1 / (4 * u₀) ∨ wt y₁ u₀ n = 1) := by
  sorry

end IntegerFactorization
