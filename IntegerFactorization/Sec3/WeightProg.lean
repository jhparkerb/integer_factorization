import IntegerFactorization.Sec3.WeightDefs
import IntegerFactorization.Sec3.WeightFormula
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

/-- **Closed form of `w̃`** (proof of L3.5(1), PDF p. 19, made explicit): the representations
`n = m₁ p₁ ⋯ p_{4u₀−1}` are the orderings of the multiset of primes of `n` in `P(y₁)`, plus
`m₁ = ` the off-part when `m₁` is composite. Count: multinomial `(4u₀)!/∏ e_q!` resp.
`(4u₀−1)!/∏ e_q!`. -/
theorem weight_formula (y₁ u₀ n : ℕ) (hy : 2 ^ 100 ≤ y₁) (hu : 10 ≤ u₀) (hn : 1 ≤ n) :
    wt y₁ u₀ n = wtFormula y₁ u₀ n :=
  WF.weight_formula_aux (le_trans (by norm_num) hy) (by omega) hn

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
