import IntegerFactorization.Sec3.Weight
import IntegerFactorization.Model.Prog

/-!
# Evaluation of `w̃_{y₁,u₀}(n)` from the factorization of `n` (Lemma 3.5(1), PDF pp. 18–19)

Skeleton for `lemma_3_5_1_eval` (`Sec3/Algorithms.lean`). The evaluator reads the
factorization word, aggregates the exponent of each prime (the word may repeat a prime),
and returns `1/∏ e_q!` or `1/(4u₀ ∏ e_q!)` (over the primes `q ∈ P(y₁)` of `n`) or `0`:

* `weight_formula` (mathematics): `w̃ = wtFormula`, the closed form of the count of
  representations `n = m₁ p₁ ⋯ p_{4u₀−1}`;
* `wt_prog` (program): a `Prog` that outputs the reduced fraction `wtFormula` within the stated
  cost.
-/

namespace IntegerFactorization

open Model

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

/-- **Closed form of `w̃`** (proof of L3.5(1), PDF p. 19, made explicit): the representations
`n = m₁ p₁ ⋯ p_{4u₀−1}` are the orderings of the multiset of primes of `n` in `P(y₁)`, plus
`m₁ = ` the off-part when `m₁` is composite. Count: multinomial `(4u₀)!/∏ e_q!` resp.
`(4u₀−1)!/∏ e_q!`. -/
theorem weight_formula (y₁ u₀ n : ℕ) (hy : 2 ^ 100 ≤ y₁) (hu : 10 ≤ u₀) (hn : 1 ≤ n) :
    wt y₁ u₀ n = wtFormula y₁ u₀ n := by
  sorry

/-- **The evaluator program** (variable-length word in array `0`, scalars `[y₁, u₀]`). -/
theorem wt_prog : ∃ (ev : Prog) (K : ℝ),
    ∀ (y₁ u₀ : ℕ) (fac : List ℤ), 2 ^ 100 ≤ y₁ → 10 ≤ u₀ → Even fac.length →
      (∀ i, 2 * i < fac.length → (fac.getD (2 * i) 0).toNat.Prime) → 1 ≤ decodeFactored fac →
      let xlog : List ℤ := (y₁ : ℤ) :: (u₀ : ℤ) :: fac
      ∀ ω, ∃ r, ev.runFr ⟨[(y₁ : ℤ), (u₀ : ℤ)], [fac]⟩ ω = some r ∧
        r.out = (let w := wtFormula y₁ u₀ (decodeFactored fac); [w.num, w.den]) ∧
        (r.time : ℝ) ≤ K * ((xlog.map fun z => (Model.bitlen z : ℝ)).sum + (u₀ : ℝ) + 2) ^ K ∧
        (r.space : ℝ) ≤ K * ((xlog.map fun z => (Model.bitlen z : ℝ)).sum + (u₀ : ℝ) + 2) ^ K := by
  sorry

end IntegerFactorization
