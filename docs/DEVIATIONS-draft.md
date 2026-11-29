# Deviations from the paper (draft)

One bullet per deviation (or checked non-deviation). Entries (a)–(d) were decided by the owner on
2026-11-28; the record was updated on 2026-11-29 for version 0 (the `Comp` cost model of
`CostModel.lean`, which replaced the program, compiler and Turing-machine layer). The modelling
choices of the cost model itself (`Primitives` as a hypothesis, the race `RaceAdmissible` as a
choice, the coin split, space as `Comp` units) are stated in the module docstrings of
`CostModel.lean` and `Statement.lean`; every charged step against the paper's stated cost is in
`docs/plans/costs.md`.

- **Phase cap `⌈3 L̂₁⌉` instead of `⌈3 ln N⌉` — retired.** It concerned the removed program
  `singleSplitS`. `SingleSplit` is now the paper's race (`race`, `raceAdmissible_race`,
  `Sec6/RaceC.lean`): the uncapped outer-phase loop against trial division, time `2 · min` of the
  two threads (PDF pp. 45, 49).
- **(a) Order of the `Δ′_t` checks follows the paper (no deviation).** The paper (§4.5, PDF
  pp. 38–39) checks `1 ≤ Δ_t ≤ ⌊½√N⌋` and `M_wed` (condition (i)) BEFORE calling `Factor` on
  `Δ′_t`. Both the trace `nodeTrialT` (`Sec6/DescentTraceBase.lean`) and the computation
  `ancCheckC` (`Sec6/DescentTreeComp.lean`, called by `nodeTrialC`) check first and call
  `FactorPos(Δ′_t)` only after both checks pass. The cofactor bound `2 ≤ m ≤ N^{1/10}` for `Δ′_t`
  relies on the check coming first.
- **(b) L4.4(1) `close`/`esk` transfer — record correction (was mislabeled a deviation).** The
  paper proves the moments of Lemma 4.4(1) under `P₀` and transfers them to `P_Lap` in **one
  additive application of Lemma 4.2(3)(c)** at the end of the proof (PDF p. 38: "transfers every
  single-side first moment, second moment, and `E_sk` expectation … within error
  `≪ e^{−30(ln ln N)²}ν₁ν₂`, preserving every stated inequality"; Lemma 4.2(3)(c) itself, p. 29,
  is additive: `|E_Lap − E_P₀| ≤ 2ε·E_P₀ + 5ε`). The code's additive steps
  (`lemma_4_4_1_step_close`, `lemma_4_4_1_step_esk`, and the `P₀` sub-lemmas, `Sec4/Lemma441.lean`)
  render this faithfully; they are **not** a departure. An earlier note (and six code docstrings,
  corrected 2026-11-29) wrongly called the additive form "option B, a departure" and a
  clean-multiplicative "split by the value of `f(a₂)`" the paper's route; there is no such split in
  the paper (checked against the PDF, pp. 35–38); the clean-multiplicative form is a strengthening
  *beyond* the paper. *Sharpening:* read as an isolated two-sided `P_Lap` bound, the paper's close
  inequality is not meaningful: the transfer additive `e^{−30(ln ln N)²}ν₁ν₂` exceeds the close
  right-hand side `≈ L_N(1/3,−3.80)` by a factor `→ ∞`; it is correct only aggregated into the
  variance sum, where the independent part cancels. The code's explicit additive, absorbed in that
  sum (`lemma_4_4_1_step_numeric_add`), is the faithful reading. `lemma_4_4_1_P0_esk` states the
  paper's displayed clean `P₀` bound `L_N(1/3,−0.80)ν₁ν₂` (since 2026-11-29: its box-shift tail
  `6L_N(1/3,−5)` is folded into the `−0.85 → −0.80` slack). Remaining code-only differences: the
  single-side pair additive is `3L_N(1/3,−5)` where the paper writes `2L_N(1/3,−5)`
  (`lemma_4_4_1_P0_pair`; same tail, looser constant), and the box-shift and transfer tails are
  carried explicitly (`+3ε`, `+15ε` under `P₀`; `+100ε`, `+30ε` under `P_Lap`). The public
  `lemma_4_4_1` is paper-exact.
- **(c) D9a: phase cap plus trial-division fallback instead of 1:1 interleaving — retired.** It
  concerned the removed program `singleSplitS`; the race of `Sec6/RaceC.lean` interleaves the two
  threads as the paper does (see the first entry).
- **(d) Input and output tape conventions of `Statement.lean` — retired.** `Statement.lean` no
  longer has a machine or tapes. `Theorem_1_1` is about the named algorithm `Factor`; its output
  is the returned value, the list `sortedFactorization N` of pairs `(pᵢ, eᵢ)` with
  `p₁ < ⋯ < p_k` (PDF p. 2; the paper fixes no output format).
