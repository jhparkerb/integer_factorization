# Deviations from the paper

One bullet per deviation, or per place checked and found not to deviate. The modelling choices of
the cost model itself (`Primitives` as a hypothesis, the race `RaceAdmissible` as a choice, the
coin split, space as `Comp` units) are stated in the module docstrings of `CostModel.lean` and
`Statement.lean`; every charged step against the paper's stated cost is in `docs/costs.md`.

- **(a) Order of the `Δ′_t` checks follows the paper (no deviation).** The paper (§4.5, PDF
  pp. 38–39) checks `1 ≤ Δ_t ≤ ⌊½√N⌋` and `M_wed` (condition (i)) BEFORE calling `Factor` on
  `Δ′_t`. Both the trace `nodeTrialT` (`Sec6/DescentTraceBase.lean`) and the computation
  `ancCheckC` (`Sec6/DescentTreeComp.lean`, called by `nodeTrialC`) check first and call
  `FactorPos(Δ′_t)` only after both checks pass. The cofactor bound `2 ≤ m ≤ N^{1/10}` for `Δ′_t`
  relies on the check coming first.
- **(b) Lemma 4.4(1) `close`/`esk` transfer follows the paper (no deviation).** The paper proves
  the moments of Lemma 4.4(1) under `P₀` and transfers them to `P_Lap` in one additive application
  of Lemma 4.2(3)(c) at the end of the proof (PDF p. 38: "transfers every single-side first
  moment, second moment, and `E_sk` expectation … within error `≪ e^{−30(ln ln N)²}ν₁ν₂`,
  preserving every stated inequality"; Lemma 4.2(3)(c) itself, p. 29, is additive:
  `|E_Lap − E_P₀| ≤ 2ε·E_P₀ + 5ε`). The code's additive steps (`lemma_4_4_1_step_close`,
  `lemma_4_4_1_step_esk`, and the `P₀` sub-lemmas, `Sec4/Lemma441.lean`) render this faithfully.
  Read as an isolated two-sided `P_Lap` bound, the paper's close inequality is not meaningful: the
  transfer additive `e^{−30(ln ln N)²}ν₁ν₂` exceeds the close right-hand side
  `≈ L_N(1/3,−3.80)` by a factor `→ ∞`; it is correct only aggregated into the variance sum, where
  the independent part cancels. The code's explicit additive, absorbed in that sum
  (`lemma_4_4_1_step_numeric_add`), is that reading. `lemma_4_4_1_P0_esk` states the paper's
  displayed clean `P₀` bound `L_N(1/3,−0.80)ν₁ν₂` (its box-shift tail `6L_N(1/3,−5)` is folded
  into the `−0.85 → −0.80` slack). Code-only differences: the single-side pair additive is
  `3L_N(1/3,−5)` where the paper writes `2L_N(1/3,−5)` (`lemma_4_4_1_P0_pair`; same tail, looser
  constant), and the box-shift and transfer tails are carried explicitly (`+3ε`, `+15ε` under
  `P₀`; `+100ε`, `+30ε` under `P_Lap`). The public `lemma_4_4_1` is paper-exact.
- **(c) `M_cf ≈ 16 e^{3.1 Λ̂_{1/3}}` instead of the paper's factor `8`.** The paper (PDF p. 45) sets
  `M_cap = ⌈8 R_tot e^{3.1 Λ̂_{1/3}}⌉`. The code computes `M_cf` to a window around
  `16 e^{3.1 Λ̂_{1/3}}` (`Params/Exists.lean`, `Spec.Mcf_win` in `Params/Defs.lean`) and sets
  `M_cap = R_tot · M_cf` (`Sec6/Phase.lean`), so `M_cap ≥ ⌈8 R_tot e^{3.1 Λ̂_{1/3}}⌉` (`Mcap_ge`).
  A larger cap only helps the paper's argument.
- **(d) `ln̂` rounds down.** Definition 2.7(1) (PDF p. 11) approximates to `2^{−P−2}` and rounds to
  the nearest multiple; the code takes the floor (`dyRound`, `Params/Exists.lean`). The result
  stays within the stated tolerance, which is all the proofs use.
- **(e) Free existence test before Lemma 5.2.** `PhaseC.sqrtSideC` looks up the form field of
  `c̃⁽ι⁾` (`Finisher.formOf`, `Sec6/Finisher.lean`), in effect a free test that `f̃` gives a form
  field. The sampler's outputs always pass it, so it never changes the run.
- **(f) Extra divisibility check on every `d*`.** See the `procC` docstring (`Sec6/FactorC.lean`):
  the paper verifies only `SingleSplit`'s `d*`; the code also verifies (one `divmod`) the `d*` of
  the trial-division and minimum-divisor branches.
- **(g) `T_try` computed to a window.** Definition 4.5 (PDF p. 38) sets
  `T_try(q) := ⌈8(L̂₁+1)³⌈E_q²/(31q)⌉/exp(κ Λ̂_{1/3})⌉` exactly (`κ = 2.75` at the root, `2.00` at
  algebraic nodes). The code's `Params.Ttry` may be any value in `[T_try(q), 2 T_try(q)]`
  (`Spec.Ttry_win`, `TtryLo` in `Params/Defs.lean`), because the exact ceiling of a real involving
  `exp` of a rational is not computable. More trials only help the success bounds; the cost bound
  `T_try ≤ L_N(1/3, 2.05)` (p. 49) is proved for the whole window (`Params.Ttry_le_L13`,
  `Sec6/CapNumeric.lean`).
