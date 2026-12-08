# Paper → PDF page reference

The source of truth for "PDF p. N" citations of the paper's own numbered results. When a comment
or doc cites a result generally, cite the **statement page** below. Citing a specific part at the
page where it is proved or used is also correct, as long as the page is accurate; this table fixes
where each result is **stated** so a drifted citation can be caught by eye.

- **Paper pinned by sha256:** `9ac07593ca90c0f315af0b0214320823a43e7c905e6700948261ebb09a4d537d`
  (the repository's `paper.pdf`, 54 pages, letter). Re-verify this table if that hash changes.
- **PDF page = printed paper page.** Each PDF page *i* carries the printed footer "*i*" (verified
  across the document); there is no front-matter offset. "PDF p. N" and the paper's own page N are
  the same number, 1 to 54.

## Statement pages

| Result | Stmt p. | Title (short) |
|---|---|---|
| Theorem 1.1 | 2 | Unconditional Las Vegas factorization in LN[1/3,O(1)] |
| Definition 2.1 | 7 | Uniform zero-error Las Vegas multitape Turing machine |
| Proposition 2.2 | 8 | Mod-N polynomial lattice bound |
| Proposition 2.3 | 9 | Lagrange–Gauss reduction and smooth modular ratio splitting |
| Proposition 2.4 | 9 | Equidistribution of discrete homogeneous linear forms |
| Proposition 2.5 | 9 | Monogenic length valuations and square-obstruction dimension |
| Proposition 2.6 | 10 | Classical analytic and algebraic number theory bounds |
| Definition 2.7 | 11 | Algorithmic and analytic parameters |
| Lemma 2.8 | 12 | Computability and asymptotic parameter inequalities |
| Lemma 3.1 | 15 | Gevrey-2 logarithmic cutoff and Mellin decay |
| Lemma 3.2 | 16 | Explicit hybrid large sieve inequality |
| Lemma 3.3 | 17 | Truncated Brun sieve on short intervals |
| Definition 3.4 | 18 | Single-integer hybrid smooth weight |
| Lemma 3.5 | 18 | Computability and Siegel-free short-interval AP asymptotic |
| Lemma 3.6 | 24 | Lattice-box sampling, skewness excision, bad-conductor geometry |
| Definition 4.1 | 28 | Mod-3-pinned mod-N polynomial lattice and discrete Laplace law |
| Lemma 4.2 | 29 | Exact layer-cake sampler, fiber decoupling, Laplace sub-averaging |
| Lemma 4.3 | 32 | Level-0 rational base-(g₀,g₁) smoothing |
| Lemma 4.4 | 35 | Local second-moment concentration across descent levels |
| Definition 4.5 | 38 | Bounded-budget randomized descent tree subroutine DescentTree |
| Lemma 4.6 | 39 | Path-telescoping global descent readiness (proof runs onto p. 40) |
| Lemma 5.1 | 41 | Enlarged obstruction group and Stark–Chebotarev square certification |
| Lemma 5.2 | 43 | Deterministic 3-adic Newton–Hensel algebraic square root |
| Lemma 5.3 | 44 | Transcript-symmetric Dixon congruence-of-squares fruitfulness |
| Definition 6.1 | 44 | The uniform Las Vegas factoring machine M (algorithm runs pp. 44–49) |

Results stated in §2 (pp. 7–13) are in several cases proved later: the proofs of Propositions
2.2–2.5 are in the appendix (around pp. 49–53). Theorem 1.1's proof is the whole algorithm and its
analysis in §6 (pp. 44–49). So a citation that names a §6 page for Theorem 1.1, or an appendix
page for a §2 proposition, is not by itself wrong.

## External results

The paper also cites results it does not state, against their own sources rather than a PDF page
of this paper: effective Chebotarev (Lalley–Oesterlé, Thm 1.3), LLL (Math. Ann. 261, Prop. 1.26),
AKS primality (Annals, Thm 5.1), and Montgomery–Vaughan Ch. 9 (Thm 7.13, Lemma 8, Thm 9.18).
These are referenced near pp. 7 and 10 and are out of scope for the table above.

