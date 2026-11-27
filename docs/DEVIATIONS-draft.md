# Deviations from the paper (draft)

One bullet per deviation (or checked non-deviation). Owner decision date for all entries:
2026-11-28.

- **Phase cap `⌈3 L̂₁⌉` instead of `⌈3 ln N⌉`.** What: `SingleSplit` runs at most `⌈3 L̂₁⌉` outer
  phases, `L̂₁` the parameter word's computable approximation of `ln N`, before the trial-division
  fallback. Where: `PW.phaseCap` / `paramWord` (`Sec6/FactorProgramBase.lean`), `singleSplitS`
  (`Sec6/FactorProgramProcs.lean`), docstring of `step_6_1` (`Sec6/Machine.lean`). Why: a program
  cannot compute `ln N` exactly; `L̂₁` is what the `params` leaf provides. Owner accepted.
- **(a) Order of the `Δ′_t` checks follows the paper (no deviation).** The paper (§4.5, PDF
  pp. 37-38) checks `1 ≤ Δ_t ≤ ⌊½√N⌋` and `M_wed` (condition (i)) BEFORE calling `Factor` on
  `Δ′_t`. The earlier trace `DescCtx.descentTreeT` and the program called `FactorPos(Δ′_t)`
  first; both now check first (trace: `nodeTrialT`; program: `nodeTrialS`, with the `aalg` leaf
  in mode 0 for the pre-check and mode 1 for the rest of `A_alg`, which needs the
  factorization). The abstract `nodeTrial` has no `FactorPos` and is unchanged. The cofactor
  bound `2 ≤ m ≤ N^{1/10}` for `Δ′_t` relies on the check coming first.
- **(b) Option B for L4.4(1) `close` / `esk`.** What: additive-error transfer instead of the
  paper's literal "preserving every stated inequality" (route A, which is preferred). Where:
  `Sec4/Lemma441.lean` (`lemma_4_4_1_step_close`, `lemma_4_4_1_step_esk`). Why: see PLAN.md,
  2026-11-26 entry on L4.4(1) (the additive transfer is insufficient where `E[X_{a₂}]` may be
  tiny; the `-0.80` constant of `esk` has no slack), so route A is the intended final form.
- **(c) D9a: phase cap plus trial-division fallback instead of 1:1 interleaving.** What:
  `SingleSplit` runs capped outer phases, then trial division, rather than interleaving the
  randomized thread 1:1 with trial division. Where: `singleSplitS`; `step_6_1` states
  correctness and halting only, without the `O(N log³N)` worst-case time bound. Why: no
  threads in the frame-local language; extra expected cost `o(1)` (PLAN.md, D9a). Revisit
  (option A) if a later step needs the exact interleaving.
- **(d) Input and output tape conventions of `Statement.lean`.** Input (matches Def. 2.1):
  separate input, work and output tapes, the input tape `kin` read-only, `N` in standard binary
  with the most significant bit first in cells `0, 1, …`. Output (our convention; the paper
  fixes no output format): read from cell `0` of the output tape `kout`, as `p₁ # e₁ # p₂ # e₂ #
  ⋯` with `p₁ < ⋯ < p_k`, numbers in binary most significant bit first, ended by a cell that
  decodes to `none`. Where: `IntegerFactorization/Statement.lean`. Owner approval 2026-11-27.
