# Design: the probabilistic program layer

Owner decisions of 2026-11-27. This note covers the parts the probabilistic-program-layer owner is
responsible for: `Prog.runFr`, the probability toolkit, the `LawSpec` Prog→Dist bridge, the
library-linking lemma, the structure of `factorProgram`, and the restated §6 statements. It does
**not** cover `Model/Compile.lean` or the `Prog` cost model (the compile designer owns those); the
only change to `Model/Prog.lean` is the additive `runFr` block.

## 0. Where this sits

```
factoring_program_exists                      (Budget.lean, PROVED, consumes the sorries below)
 ├─ step_6_1   step_6_3   lemma_4_6_1          (Machine.lean, sorry)     ── need LawSpec
 ├─ step_6_4_{base,factor,singleSplit,phase}   (Budget.lean, sorry)      ── need LawSpec + Wald
 ├─ step_6_2_{base,factor,singleSplit,phase}   (Budget.lean, sorry)      ── need LawSpec + Hoare
 └─ factorProgram                              (Machine.lean, sorry)     ── need linking
```

All the §6 *analysis* (`step_6_4_rec`, `step_6_2_rec`, the absorption chains, `LeL13_of_rec`) is
already proved and consumes the per-procedure steps as black boxes. The program layer must (a)
write `factorProgram`, and (b) discharge the per-procedure steps by pushing the proved `Dist`-layer
results (`phase_success`, `valid_descentTree`, `lemma_4_6_2`, `step_6_3_abstract`) through a bridge.
The bridge is the one piece of genuinely new infrastructure, and the central risk.

## 1. `Prog.runFr` (Model/Prog.lean, additive)

`runFuel`/`run` seed the main frame as `⟨input, []⟩` — input in the *scalars*, readable only by
constant index, so a `Prog` cannot loop over a variable-length input. Several subroutine cost
lemmas take variable-length inputs (`samp.run C.input`, `descentInput`, `lemma_5_2_alg`), so they
are unprovable as stated. Fix, additively:

```
def runFuelFr (fr : Frame) (ω) (fuel) : Option Result :=
  (exec p.procs ω fuel (p.procs.getD p.main .skip) fr 0).map fun o => ⟨o.fr.getAr 0, o.time, o.space⟩
def HaltsFr / runFr / timeFr / spaceFr / expTimeFr / worstSpaceFr / probFr   -- as for run
@[simp] runFr_input : p.runFr ⟨input, []⟩ ω = p.run input ω := rfl        -- old entry = special case
```

Convention: the variable-length input goes in **array 0** of the start frame; output stays array 0
of the final frame. The samplers are restated as `samp.runFr ⟨[], [x]⟩` (see §6). `run` is
definitionally `runFr ⟨input, []⟩`, so nothing downstream breaks; `run_eq_runFr`/`time_eq_timeFr`
record this. **No statement in Prog.lean is changed** — only new declarations are added.

## 2. Probability toolkit (Model/Prob.lean)

Three groups, stated over `ℝ` and the `Dist` monad.

* **Capped rejection.** `reject_all_le` (all-reject ≤ `r^T`), `reject_tail_half`
  (`r ≤ 1/2 → r^T ≤ (1/2)^T = 2^{-T}`, proved), `cappedLoop` (the capped loop as a `Dist`), `capped_exact` (its expectation is exactly
  `(1-(1-s)^T)/s · E_base[ψ 1_acc] + (1-s)^T ψ(dflt)`) and `valid_cappedLoop`. This realizes
  `Dist.uniform` by a program `while` and bounds the `Ttry`-window loss.
* **Wald.** `wald_tsum` (`∑ (1-q)^k (q c) = c`), `wald_capped` (`(∑_{k<T}(1-q)^k)·c ≤ c/q`). Used by
  `step_6_4_singleSplit` (≤ 3 expected phases from success ≥ 1/3; the paper's factor 6 covers the
  interleaving).
* **Coupling.** `Close d d' ε := ∀ ψ:[0,1]-valued, |d.expect ψ − d'.expect ψ| ≤ ε`. Lemmas:
  `close_expect`, `close_prob`, `close_bind` (errors add under `bind` — the compositional step),
  and `success_survives` (proved: `0.36 ≤ exact`, `ε ≤ 0.02` ⟹ `> 1/3`). `Close` is the vehicle
  that carries every PLAN.md §9 deviation (capped draws, discretized Bernoulli, oracle `Factor`).

Proved now: `reject_tail_half`, `success_survives`. The rest are `sorry` with exact signatures.

## 3. The `LawSpec` bridge (Model/ProbHoare.lean)

`Spec` (Hoare.lean) is coin-free total correctness. `LawSpec` is its probabilistic analogue:

```
structure LawSpec (procs) (s : Stmt) (fr : Frame) (proj : Outcome → α) (d : Dist α) (T S : ℝ≥0∞) where
  valid     : d.Valid
  prob_eq   : ∀ P, coinMeasure {ω | ∃ o, execRun procs ω s fr 0 = some o ∧ P (proj o)} = ofReal (d.prob P)
  halts_ae  : coinMeasure {ω | outTime procs ω s fr 0 = ⊤} = 0
  time_le   : ∫⁻ ω, (outTime procs ω s fr 0 : ℝ≥0∞) ∂coinMeasure ≤ T
  space_le  : ⨆ ω, (outSpace procs ω s fr 0 : ℝ≥0∞) ≤ S
```

`execRun`/`outTime`/`outSpace` are the least-fuel outcome and its time/space (`⊤` if non-halting),
mirroring `Prog.run`.

Realization rules (mirror the `Dist` monad):

| rule | `Dist` meaning |
|---|---|
| `lawSpec_coin` | drawn bit ∼ `Dist.bernoulli (1/2)` |
| `lawSpec_of_spec` | a coin-free `Spec` ⟹ point mass `Dist.pure` |
| `lawSpec_seq` | `Dist.bind` (time adds in exp., space maxes) |
| `lawSpec_ite` | branch chosen by the deterministic guard |
| `lawSpec_call` | image of the callee's law under the return-frame map (frame-size bounds `Fo`, `Fr`) |
| (no `while` rule yet) | a capped `while` is unfolded with `lawSpec_seq`/`_ite` against `Prob.cappedLoop`; a general `lawSpec_while` by induction on the cap is still to be stated (O4) |

Read-off connectors: `probFr_eq_of_lawSpec` (`probFr = ofReal (d.prob ·)`), `expTimeFr_le_of_lawSpec`,
`worstSpaceFr_le_of_lawSpec`, `expect_eq_of_lawSpec`.

**The subtle part (flagged for the owner).** `exec` reads coins from an index `pos`; `LawSpec` is
stated with fresh coins (`pos = 0`). `lawSpec_seq`/`lawSpec_call` therefore need a
measure-preserving reindexing of `coinMeasure` by the number of coins the prefix consumes. This is
`coinShift`/`coinMeasure_coinShift` in the file (the only genuinely measure-theoretic obligation).
This mirrors, at the program level, the coin-index bookkeeping that `Model/Compile.lean`'s §4 plan
calls out for the machine. **Open question O1:** confirm `coinMeasure` (an `infinitePi` of i.i.d.
Bernoulli) is invariant under the finite shift map — it is, via `Measure.infinitePi`'s
exchangeability, but Mathlib may need a helper; estimate M-sized.

## 4. Library linking (Model/Linking.lean)

Each algorithmic lemma returns its own `Prog`. Assembling them:

* `Stmt.CallsBelow n` / `Stmt.shiftCalls k` — calls in range / relocate calls by an offset.
* `exec_append_right`, `spec_append_right`, `lawSpec_append_right` — appending procedures on the
  right is invariant for in-range statements (`List.getD` on a prefix is stable).
* `exec_shiftCalls`, `spec_shiftCalls`, `lawSpec_shiftCalls` — relocate a whole library to a fresh
  index block (`base ++ procs.map (shiftCalls base.length)`).

All routine inductions over `exec`; `sorry` for now. These are **S** (Sonnet) once stated.

## 5. Structure of `factorProgram`

`factorProgram pp : FactorProgram` assembles one `prog.procs` table. Layout (index blocks, low to
high), each block relocated by `shiftCalls` and appended by `spec/lawSpec_append_right`:

```
[ 0 .. a)  parameter programs pp.*         (L2.8(0))          — Spec (deterministic)
[ a .. b)  leaf cost libraries:            prop_2_3_1_cost, lemma_3_5_1_eval, lemma_5_2_alg
[ b .. c)  samplers (runFr inputs):        lemma_3_6_2_alg, lemma_4_2_2_sampler, lemma_5_1_3_sampler
[ c .. d)  AlgNode / DescentTree           ── LawSpec = descentTree Dist
[ d .. e)  outerPhase (Steps 1–5)          ── LawSpec = outerPhase, success via phase_success
[ e .. f)  SingleSplit  (phase loop + trial division, D9a cap ⌈3 ln N⌉)
[ f .. g)  Factor       (worklist W, O; trial division interleave)
```

Register maps per procedure follow the `Lattice/LLLProg.lean` convention (documented at the top of
each procedure). Each §6 procedure is a `Stmt` tree over fixed scalar/array indices; it connects to
the Dist layer by one `LawSpec`:

| procedure | `Stmt` shape | `Dist` object | success/cost fact |
|---|---|---|---|
| `AlgNode`/`DescentTree` | recursion over buckets; `Ttry`-windowed trial `while` | `DescCtx.descentTree q₀` | `valid_descentTree`, `lemma_4_6_2` (not-FAIL ≥ 1−(ln N)⁻²) |
| `outerPhase` | Steps 1–5: sample, certify, collect `M` trials, finish | `Phase.outerPhase P palg` | `step_6_3_abstract` (0.36) ⟹ `step_6_3` (>1/3) |
| `SingleSplit` | `while` over phases, cap, trial-division fallback | i.i.d. phases | Wald (`wald_capped`) ⟹ `step_6_4_singleSplit` |
| `Factor` | worklist loop; `primeTest`; recursive splits | — | zero-error `step_6_1`; additivity `step_6_4_factor` |

Connecting each `Prog.prob`/`expTime`/`worstSpace` to the Dist `prob`/`expect` is exactly
`probFr_eq_of_lawSpec` / `expTimeFr_le_of_lawSpec` / `worstSpaceFr_le_of_lawSpec` composed with the
realization rules. The `o(1)` deviations live in the `Prob.Close` bound of `capped_exact`, never in
the Dist proofs.

## 6. Restated §6 statements (Sec6/ProgLaw.lean) and composition

* `step_6_3_abstract`: `0.36 ≤ Φ.success` with `OuterPhase.phase_success`'s hypotheses. The raw
  chain gives `0.36015… ≥ 0.36`; the margin > 0.02 feeds `success_survives`.
* `step_6_3_abstract_survives` (**proved**): program law `Close ε` to the abstract law with
  `ε ≤ 0.02` and `0.36 ≤ abstract` ⟹ program `> 1/3`. This is the `step_6_3` endgame.
* `lemma_5_1_3_sampler_fr`, `lemma_4_2_2_sampler_fr`: the samplers with `runFr ⟨[], [x]⟩` and
  `ℝ≥0∞` costs. These **replace** the existing `run`-based `lemma_5_1_3_sampler` /
  `lemma_4_2_2_sampler` once the input convention (§1) is adopted.
* `DescIn'`: `DescIn` with `q₀ ∈ P.goodRootPrimes C.g₀ C.g₁` added. **Replaces**
  `FactorProgram.DescIn`; ripples into `descTime`/`descSpace` and `lemma_4_6_1` (see O2).
* `descentNodeBound P = e^{(ln ln N)²} L_N(1/3, 2.06)` and `lemma_4_6_1_split`: Lemma 4.6(1) with the
  deterministic tree size isolated as a named coefficient (the Dist/tree-layer bound) times the
  per-call cost. The tree-size half is a deterministic statement on the Dist/tree layer
  (`Sec6/Lemma46Tree.lean`); `q₀ ∈ Q₀(g₀,g₁)` is the restriction under which it holds.
* `ttry_tail` (**proved**): the `Ttry`-windowed trial loop fails w.p. `≤ (1/2)^{Ttry}`.

`step_6_4_base`/`step_6_2_base` (finiteness) follow from `step_6_1` + the D9a phase cap `⌈3 ln N⌉`
by compactness: on every ω the run halts (step_6_1) and the number of phases is `≤ ⌈3 ln N⌉`, so
time/space are bounded on every ω, hence the integral/`iSup` are finite. (The owner's note.)

## 7. Statements changed vs added

**Changed:** none of the existing theorem/def *statements*. Only `Model/Prog.lean` gains additive
declarations (the `runFr` block). The restatements that the owner decisions require (samplers via
`runFr`, `DescIn` restriction, `lemma_4_6_1` split) are delivered as **new** declarations in
`Sec6/ProgLaw.lean`, so the already-proved Budget recurrences keep compiling. Swapping the old
statements for these new ones is a follow-up edit once the proofs exist (it touches
`descTime`/`descSpace` and the sampler call sites).

## 8. Risks and open questions

* **O1 (coin reindexing).** `coinMeasure_coinShift`: invariance of the i.i.d. coin measure under a
  finite prefix drop. Needed for every compositional `LawSpec` rule. M-sized, measure-theoretic.
* **O2 (`DescIn` swap).** Replacing `DescIn` with `DescIn'` changes `descTime`/`descSpace`, which the
  proved `step_6_4_rec`/`step_6_2_rec` consume via `lemma_4_6_1`. Confirm the recurrences still close
  with the restricted sup (they should — a smaller input set only lowers the sup). Owner decision
  needed before the swap.
* **O3 (sampler input convention).** Adopting array-0 input (§1) requires re-stating
  `lemma_5_1_3_sampler` etc. at their call sites and in `factorProgram`. Confirm all §3–5 samplers
  move together.

* **O4 (`while` rule).** No general `lawSpec_while` is stated. Capped loops with a literal cap can
  be unfolded, but the caps here (`Ttry`, `⌈3 ln N⌉`, `M_cap`) are runtime values, so a rule by
  induction on a counted invariant (the analogue of `spec_while`, with the law given by a
  recursively defined `Dist` such as `Prob.cappedLoop`) is required. Its exact shape depends on
  how the expected-time bound is threaded (per-iteration uniform bound vs. Wald); to be designed.
* **Not delivered in Lean.** The `factorProgram` body, the per-procedure `LawSpec` statements
  (program `descentP`/`phaseP` vs. `DescCtx.descentTree`/`Phase.outerPhase`, which need an
  encoding `DOut DescRel → List ℤ`), the Dist-layer tree-size half of Lemma 4.6(1) (needs a
  node-count functional on the descent tree), and restated versions of `step_6_1`, `step_6_3` and
  the 8 Budget steps (their existing statements are kept unchanged). §5–§6 describe them in prose
  only.

## 9. Size estimates and who

| piece | file | size | who |
|---|---|---|---|
| `runFr` block | Prog.lean | S (done) | — |
| toolkit | Prob.lean | M | O design, S fill |
| `LawSpec` + rules + connectors | ProbHoare.lean | L | O |
| linking | Linking.lean | M | S/O |
| restatements | ProgLaw.lean | M (done as skeleton) | O |
| `factorProgram` def | Machine.lean | L | O |

Critical path: toolkit + bridge ⟹ sampler LawSpecs ⟹ `factorProgram` ⟹ the 8 Budget steps
⟹ `factoring_program_exists`. The bridge (ProbHoare) and `coinMeasure_coinShift` are the gate.
