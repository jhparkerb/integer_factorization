module

public import IntegerFactorization.Sec4.Lemma43.Final

@[expose] public section

/-!
# Lemma 4.3 — level-0 rational base-`(g₀, g₁)` smoothing (PDF pp. 32–35), item L4.3

Depth 1: `lemma_4_3` is proved from skeleton steps, one theorem per step.

* `card_subBlock_fail_le` (proved from the steps): for a fixed admissible root prime `q₀` and a
  fixed
  sub-block `I = I^{(s₀)} × I^{(s₁)}` of `[G, 2G]²`, at most `|I|/300` pairs of `I` lie in `G_box`
  and fail (`q₀ ∣ g₀g₁` or `q₀` not rationally good). The proof is the union bound over: skewed
  residue (`card_subBlock_eskew_le`); `W_rat < ¾μ_rat` (Chebyshev from `L13_le_μrat`,
  `sum_subBlock_Wrat_sq_le`); more than
  `μ_rat/8` pruned pairs (Markov from `sum_subBlock_Prune_le`); the slope-bin sum too big (Markov
  from
  `sum_subBlock_adjSum_le`). Off these events `Wrat_sub_Prune_le_card_Rq0` gives
  `|R_{q₀}| ≥ μ_rat/2 ≥ L_N(1/3,3.80)`.
* `lemma_4_3` (proved): summing the local bound over the `M_G²` sub-blocks and over the admissible
  primes, then Markov's inequality over `(g₀, g₁)`, using `card_Gbox_gt_quarter`
  (`|G_box| > |G₀|/4`) and
  `card_admPrimes_lt_rootPrimes` (the inadmissible primes and the primes dividing `3Ng₀g₁` are few).
-/
