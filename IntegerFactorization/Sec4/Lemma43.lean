import IntegerFactorization.Sec4.Lemma43.Final

/-!
# Lemma 4.3 — level-0 rational base-`(g₀, g₁)` smoothing (PDF pp. 32–35), item L4.3

Depth 1: `lemma_4_3` is proved from sorried skeleton steps `lemma_4_3_step_*`.

* `lemma_4_3_local` (proved from the steps): for a fixed admissible root prime `q₀` and a fixed
  sub-block `I = I^{(s₀)} × I^{(s₁)}` of `[G, 2G]²`, at most `|I|/300` pairs of `I` lie in `G_box`
  and fail (`q₀ ∣ g₀g₁` or `q₀` not rationally good). The proof is the union bound over: skewed
  residue (`step_skew`); `W_rat < ¾μ_rat` (Chebyshev from `step_mu`, `step_var`); more than
  `μ_rat/8` pruned pairs (Markov from `step_prune`); the slope-bin sum too big (Markov from
  `step_bins`). Off these events `step_det` gives `|R_{q₀}| ≥ μ_rat/2 ≥ L_N(1/3,3.80)`.
* `lemma_4_3` (proved): summing the local bound over the `M_G²` sub-blocks and over the admissible
  primes, then Markov's inequality over `(g₀, g₁)`, using `step_box` (`|G_box| > |G₀|/4`) and
  `step_primes` (the inadmissible primes and the primes dividing `3Ng₀g₁` are few).
-/
