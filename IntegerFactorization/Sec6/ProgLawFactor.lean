import IntegerFactorization.Sec6.ProgLawSingle

/-!
# The `Factor` program law by strong induction on `N`

`Factor(N)` (`factorS`, Sec6/FactorProgramProcs.lean) never calls `Factor`:
it calls `SingleSplit(n)`
on odd composite `n ≤ N`, `n > N_alg`, and `SingleSplit(n)` needs the law of `Factor` only below `n`
(through the descent). So `factorP_lawSpec` is a strong induction on `N`:
`factorP_of_singleSplit` (the program reasoning on `factorS`, with the `SingleSplit` law at every
`n ≤ N` as a hypothesis) plus `singleSplitP_lawSpec_of`.
-/

namespace IntegerFactorization

open Model
open scoped ENNReal

/-- **`Factor(N)`, `2 ≤ N ≤ N_alg`.** `tdFactor` (complete trial division) fills `O` with the prime
factors in increasing order, `sortGroup` groups them into the factorization word, the check
`∏ pᵢ^{eᵢ} = N` and `primeTest` of each `pᵢ` pass, and the output is `facWord N`, deterministically.
(`lawEx_tdFactorP`, `lawEx_sortGroupP`, the check loop; `groupWord (primeFactorsList N) =
facWord N`.) -/
theorem factorP_small (pp : ParamProgs) (N : ℕ) (h2 : 2 ≤ N) (hN : N ≤ Nalg) :
    FactorLawAt pp N := by
  sorry

/-- **`Factor(N)`, `N > N_alg`.** Strip `2^{v₂(N)}` into `O`; the worklist loop `factorStepS`
maintains (with `W`, `O` the arrays) `∏ W · ∏ O = N`, every `w ∈ W` odd, `w ≥ 2` and `w ∣ N`, `O`
consisting of primes; each step pops `n₁ = n₂^{k₂}` (`perfPow_spec`), moves a prime `n₂` to `O`
(`primeTest`), and otherwise finds `d* ∣ n₂`, `1 < d* < n₂`, by trial division (`n₂ ≤ N_alg`:
`lawEx_trialDivP`), or by trial division up to `min(B, n₂ − 2)` and then `SingleSplit(n₂)`
(hypothesis `hSS`, `n₂ ≤ N` odd composite `> N_alg`; the output is verified, with trial-division
fallback), pushing `k₂` copies of `d*` and `n₂/d*`. The variant `Σ_{w ∈ W} 3^{Ω(w)}` decreases
strictly, the reachable frames are finite, so `lawEx_while_fin` applies; the result frame is
determined up to the `SingleSplit` outputs, whose effect is only through `d*`, so the final multiset
`O` is `primeFactorsList N` on every outcome, and `sortGroup` yields `facWord N`. Space is finite
(`S < ⊤`) since the loop is a finite-state iteration of `LawEx` bodies. -/
theorem factorP_large (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) (N : ℕ) (hN : Nalg < N)
    (hSS : ∀ n, Nalg < n → n ≤ N → Odd n → ¬ n.Prime → SingleSplitAt pp n) :
    FactorLawAt pp N := by
  sorry

/-- **`Factor(N)` from the `SingleSplit` law on `[N_alg + 1, N]`.** -/
theorem factorP_of_singleSplit (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) (N : ℕ) (h2 : 2 ≤ N)
    (hSS : ∀ n, Nalg < n → n ≤ N → Odd n → ¬ n.Prime → SingleSplitAt pp n) :
    FactorLawAt pp N := by
  by_cases hN : N ≤ Nalg
  · exact factorP_small pp N h2 hN
  · exact factorP_large pp K hpp N (not_le.1 hN) hSS

/-- **`Factor` program law**, by strong induction on `N`. -/
theorem factorP_lawSpec_aux (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∀ N : ℕ, 2 ≤ N → FactorLawAt pp N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro h2
    exact factorP_of_singleSplit pp K hpp N h2 fun n hn hnN hodd hnp =>
      singleSplitP_lawSpec_of pp K hpp n hn hodd hnp fun m hm hmn =>
        ih m (lt_of_lt_of_le hmn hnN) hm

end IntegerFactorization
