import IntegerFactorization.ClassicalInputs

/-!
# Lemma 3.3 — truncated Brun sieve on short intervals (`paper.txt:1237–1333`) — item L3.3
-/

namespace IntegerFactorization

open Real

/-- The integers in `J₀ = [α, β]` (`closed = true`) or `J₀ = (α, β]` (`closed = false`). -/
noncomputable def intsIn (closed : Bool) (α β : ℝ) : Finset ℤ :=
  if closed then Finset.Icc ⌈α⌉ ⌊β⌋ else Finset.Ioc ⌊α⌋ ⌊β⌋

/-- `ω(m)`, the number of distinct prime factors. -/
abbrev omega (m : ℕ) : ℕ := m.primeFactors.card

/-- **L3.3(1)** coprime count. -/
theorem lemma_3_3_1 (z : ℝ) (ℓ₀ m' : ℕ) (closed : Bool) (α β : ℝ)
    (hz : 16 ≤ z) (hℓ : 8 * log (log z) ≤ ℓ₀) (hm : 1 ≤ m') (hα : 0 ≤ α) (hαβ : α ≤ β) :
    |(((intsIn closed α β).filter (fun n => Int.gcd n m' = 1)).card : ℝ) -
        (Nat.totient m' : ℝ) / m' * (β - α)| ≤
      (2 * omega m' / z + 2 * exp (-(ℓ₀ : ℝ))) * (β - α) + 2 * z ^ (2 * ℓ₀) + omega m' := by
  sorry

/-- **L3.3(2)** character twist (uses Pólya–Vinogradov). -/
theorem lemma_3_3_2 (hPV : PolyaVinogradov) (z : ℝ) (ℓ₀ m' : ℕ) (closed : Bool) (α β : ℝ)
    (hz : 16 ≤ z) (hℓ : 8 * log (log z) ≤ ℓ₀) (hm : 1 ≤ m') (hα : 0 ≤ α) (hαβ : α ≤ β)
    (r : ℕ) (χ : DirichletCharacter ℂ r) (hr : 1 < r) (hχ : χ.IsPrimitive) (hrm : r ∣ m') :
    ‖∑ n ∈ (intsIn closed α β).filter (fun n => Int.gcd n m' = 1), χ (n : ZMod r)‖ ≤
      (omega m' / z + exp (-(ℓ₀ : ℝ))) * (β - α) + z ^ (2 * ℓ₀) * sqrt r * log r +
        z ^ (2 * ℓ₀) + omega m' := by
  sorry

end IntegerFactorization
