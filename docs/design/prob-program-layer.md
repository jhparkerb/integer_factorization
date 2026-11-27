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

---

## Round 2 (owner decisions, 2026-11-27)

Round 2 reviews the round-1 rule signatures, unifies the coin reindexing, implements the owner's
decisions, and delivers the pieces round 1 left in prose. Every statement-level change is listed in
the "Swaps" subsection.

### R2.1 Critical review of the `LawSpec` rules (ProbHoare.lean)

* **`lawSpec_coin` — projection typing (was wrong).** Round 1 named the law
  `Dist.map (· = true) (Dist.bernoulli (1/2))`, which elaborates to `Dist Prop` (`(· = true)` is
  `Bool → Prop`), while projecting to `o.fr.getSc x = 1 : Prop`. `α = Prop` is unusable. Fixed to the
  `Bool`-valued Bernoulli with projection `decide (o.fr.getSc x = 1) : Bool`.
* **`lawSpec_of_spec` — redundant hypotheses (removed).** Given `ho : ∀ ω, execRun … = some o₀`
  (the run is constantly `o₀`), the outcome/time/space are already pinned, so the round-1 extra
  `Spec procs s (· = fr0) Q T S` and its postcondition `Q` were dead. Kept only `ho` and the two
  bounds (now `ℝ≥0∞`). The `Spec ⟹ ho` direction (coin-freeness forces determinism) is flagged as a
  separate obligation needing a coin-free `Stmt` predicate.
* **`lawSpec_seq` — over-strong `ht`, dead `proj` (fixed).** Round 1 required a body `LawSpec` for
  **every** `a : α`, including frames `s` never produces — unprovable and unusable. Restricted to
  `d.Supp a`; the uniform-on-support time bound `Tt` dominates `∫ time_t(a) dd(a)` on a mass-one
  measure, so the `Ts + Tt` conclusion survives. The unused `proj : Outcome → α` parameter was
  removed. (The tight form `Ts + ∫ Tt(a) dd(a)` is noted for later.)
* **`lawSpec_call` — copy-back charge (reviewed, correct).** The time charge
  `fr.size + 1 + (calleeFrame …).size + Fo + Tc` is exactly `spec_call`'s
  `… + o.size + Tc` with the random final-callee-frame size `o.size` replaced by its support bound
  `Fo` (`hFo : dc.All (·.size ≤ Fo)`, `dc` mass one ⟹ `E[o.size] ≤ Fo`). The copy-back is charged,
  not dropped. No statement change; docstring made explicit. `hFo`/`hFr` are support-restricted
  (`Dist.All` = over atoms), consistent with the `lawSpec_seq` fix.

### R2.2 Coin reindexing unified into one shared lemma

Round 1 carried two separate measure obligations: `ProbHoare.coinMeasure_coinShift` (drop a fixed
prefix) and `Compile/Resample`'s optional-skipping lemmas. They are now **one**:
`Model.coinMeasure_map_select (hτ : Selection τ) : Measure.map (select τ) coinMeasure = coinMeasure`
(Resample.lean) — the push-forward of the fair-coin measure under any predictable selection is
fair. `coinShift n = select (constShiftSel n)` for the constant selection `constShiftSel n ω = · + n`
(proved a `Selection`: `constShiftSel_isSelection`), so `coinMeasure_coinShift` is **derived** from
the shared lemma (`rw [coinShift_eq_select]; exact coinMeasure_map_select …`). ProbHoare now imports
`Model.Compile.Resample`. The single remaining measure-theoretic `sorry` is `coinMeasure_map_select`.

### R2.3 Owner decisions implemented

* **`DescIn` ← `DescIn'` swap.** `FactorProgram.DescIn` (Budget.lean) now carries
  `q₀ ∈ P.goodRootPrimes C.g₀ C.g₁`. Restricting the descent-input set only shrinks the suprema
  `descTime`/`descSpace`, which the already-proved `step_6_4_rec`/`step_6_2_rec` consume as upper
  bounds, so they keep compiling. `ProgLaw.DescIn'` is now definitionally equal and kept only for the
  program-law layer (ProgLaw does not import Budget).
* **Input convention.** Fixed parameters (`N`, `K_ch`, …) go in the frame **scalars**; variable-
  length data (the sampler input words) go in **array 0**, read via `runFr`/`.get`/`.len`. The
  samplers are restated with `runFr ⟨[], [x]⟩` (`lemma_5_1_3_sampler_fr`, `lemma_4_2_2_sampler_fr`);
  `phaseP`/`factorP` take `N` in scalar 0 (`⟨[N], []⟩`), consistent with `run`.
* **`while` rules.** Two regimes, both skeletons in ProbHoare.lean:
  `lawSpec_while_counted` (hard cap — `Ttry`, `⌈3 ln N⌉`, `M_cap` — realizes `Prob.cappedLoop base
  acc dflt cap`, time `≤ cap·Tstep`, halts on every coin stream) and `lawSpec_while_wald`
  (geometric iteration count, expected time `≤ Tstep/q` from per-trial exit prob `≥ q`), used by
  `step_6_4_singleSplit`.

### R2.4 Delivered in Lean (what round 1 left in prose)

* **Output encoding `DOut DescRel → List ℤ`** (ProgLaw.lean): `encodeSide`, `encodeNodeRec`,
  `encodeDescRel`, `encodeDOut` (`[0]` FAIL, `[1,g]` SPLIT, `2 :: relations` success), matching the
  `FactorProgram.descent` convention.
* **Lemma 4.6(1) tree half (Dist layer):** `descRelNodeCount : DOut DescRel → ℕ` and
  `descentTree_nodeCount_bound` (`E[node count] ≤ descentNodeBound = exp((ln ln N)²)·L_N(1/3,2.06)`
  for `q₀ ∈ Q₀(g₀,g₁)`), plus the cofactor half `descentTree_cofactor_le`
  (every split `g ≤ N^{1/10}`). Deterministic; no program. `lemma_4_6_1_split` multiplies this by the
  per-`Factor`-call program cost.
* **Per-procedure `LawSpec` statements:** `descentP_lawSpec` (program `DescentTree` law =
  `(DescCtx.descentTree q₀).map encodeDOut`), `phaseP_close` (program phase law `Prob.Close` within
  `ε ≤ 0.02` to an abstract law — the `step_6_3` endgame via `step_6_3_abstract_survives`). The
  `singleSplitP`/`factorP` laws follow the same shape (Wald loop / worklist) and are described here;
  stating them in Lean waits on the `factorProgram` body.
* **`factorProgram` structure.** The procedure-table layout, register maps, and per-procedure `Stmt`
  shapes are as in §5 above. The body remains `sorry` (it is the single largest program piece);
  round 2 fixes the *interfaces* (encodings, laws, input convention) it must satisfy so it can be
  filled against fixed targets. The eight Budget steps and `step_6_1`/`step_6_3` keep their existing
  statements; `step_6_4_base`/`step_6_2_base` are derived from `step_6_1` + the D9a phase cap by
  compactness (every ω halts within `⌈3 ln N⌉` phases ⟹ bounded time/space ⟹ finite integral/sup).

### R2.5 Swaps — every statement changed

* `Model/ProbHoare.lean`: `lawSpec_coin` (projection `Prop`→`Bool`, law `Dist Prop`→`Dist Bool`);
  `lawSpec_of_spec` (dropped `Spec`/`Q` hypotheses, `T S : ℕ`→`ℝ≥0∞`, added `hT`/`hS`); `lawSpec_seq`
  (dropped `proj`, `ht` restricted to `d.Supp`); `coinMeasure_coinShift` (axiom→derived; added
  `constShiftSel`, `constShiftSel_isSelection`, `coinShift_eq_select`); added `lawSpec_while_counted`,
  `lawSpec_while_wald`. `lawSpec_call` docstring only.
* `Model/Compile/Resample.lean`: added `coinMeasure_map_select` (the shared lemma).
* `Sec6/Budget.lean`: `DescIn` body gains `q₀ ∈ P.goodRootPrimes C.g₀ C.g₁`.
* `Sec6/ProgLaw.lean`: `DescIn'` docstring; added `encodeSide/encodeNodeRec/encodeDescRel/encodeDOut`,
  `descRelNodeCount`, `descentTree_nodeCount_bound`, `descentTree_cofactor_le`, `descentP_lawSpec`,
  `phaseP_close`.

No existing **proved** theorem's statement was weakened; the `DescIn` swap only shrinks the
`descTime`/`descSpace` suprema the recurrences bound from above.

---

## Round 3a (2026-11-27)

### R3a.1 `while` rules (Model/ProbHoare.lean, Model/Prob.lean)

Round 2's `lawSpec_while_counted` / `lawSpec_while_wald` were false (no hypothesis tied the guard
to `acc`/`cap`; with `c = const 0` the loop does nothing). Deleted and replaced.

New `Dist` combinators (Prob.lean, all proved): `map_pure`, `map_bind`, `map_map`, `supp_map`,
`valid_of_valid_map`, `all_iff_supp`; `lexpect` (the `ℝ≥0∞` expectation) with `lexpect_add`,
`lexpect_ofReal_mul`, `lexpect_const`, `lexpect_mono`, `lexpect_le_of_le`,
`lexpect_add_indicator`; and the loop law

```
Dist.iter step cont : ℕ → α → Dist α
  | 0, a => pure a
  | n+1, a => if cont a then (step a).bind (iter step cont n) else pure a
```

Rules (ProbHoare.lean). State type `σ`, `repr : σ → Frame`, guard `cont a := evalE (repr a) c ≠ 0`:

```
lawSpec_while (repr step I V Tb)
  (hstop : ∀ a, I 0 a → evalE (repr a) c = 0)
  (hbody : ∀ k a, I (k+1) a → evalE (repr a) c ≠ 0 →
     LawSpec procs body (repr a) (·.fr) ((step a).map repr) (Tb a) S ∧ (step a).All (I k))
  (hcost : ∀ k a, I k a → ↑((repr a).size + 1 + costE (repr a) c) ≤ Tc ∧ ↑(repr a).size ≤ S)
  (hV0 : ∀ k a, I k a → evalE (repr a) c = 0 → Tc ≤ V k a)
  (hV  : ∀ k a, I (k+1) a → evalE (repr a) c ≠ 0 → Tc + Tb a + (step a).lexpect (V k) ≤ V (k+1) a) :
  ∀ k a, I k a → LawSpec procs (.while c body) (repr a) (·.fr)
     ((Dist.iter step cont k a).map repr) (V k a) S
```

* `lawSpec_while_capped`: uniform `Tb`, time `k·(Tc+Tb)+Tc` (the `spec_while` bound).
* `lawSpec_while_wald`: extra hypothesis `(step a).prob cont ≤ 1 − q`; time `Tc + (Tc+Tb)/q`,
  independent of `k`.

All three are **proved**, from three sorried primitives: `lawSpec_seq_tight` (time
`Ts + d.lexpect Tt`; the round-2 `lawSpec_seq` is now derived from it), `lawSpec_while_step`
(one unfolding with true guard) and `lawSpec_of_spec`. Also added: `execRun_eq_of_exec` (proved),
`LawSpec.mono`, `LawSpec.map` (proved), `lawSpec_det` (proved from `lawSpec_of_spec`),
`lawSpec_while_exit` (proved from it), `lawSpec_coin_fr` (frame form of the coin rule, sorry; the
round-2 `lawSpec_coin` projects to a `Bool` and cannot feed `seq`).

Truth note on `lawSpec_seq_tight`: restricting `ht` to `d.Supp` is enough for the worst-case
space clause because a halting run reads finitely many coins, so every outcome that occurs has
positive probability.

Toy (`Model.Toy`, proved): `while n ≠ 0 do { b ← coin; if b then n := 0 else n := n−1 }`.
`Toy.lawSpec_loop` (time `cap·((2W+6)+(5W+22))+(2W+6)`, space `W+4`, `W = Nat.size cap`),
`Toy.lawSpec_loop_wald` (time `(2W+6) + ((2W+6)+(5W+22))/(1/2)`), and `Toy.law_fail_prob`
(`Pr[no heads] = 2^{-cap}`).

### R3a.2 Coin reindexing (Model/Compile/Resample.lean)

`coinMeasure_map_select` is the single reindexing primitive (sorry). Derived and proved:
`aemeasurable_select`, `coinMeasure_select_prefix`, `lintegral_select` (statements unchanged), and
`measurable_of_prefix`. The prefix form needs one base fact about `coinMeasure` itself,
`coinMeasure_prefix` (cylinder measure `(1/2)^n`, sorry; not a reindexing fact). Note: in this
Mathlib `Measure.map` of a non-a.e.-measurable map is a Dirac mass, so `aemeasurable_select` is
derived by showing `coinMeasure` is not a Dirac mass.

### R3a.3 Lemma 4.6(1), tree half (new Sec6/DescentTrace.lean)

`DescCtx.descentTree` does not record nodes of failed runs or `Factor` arguments, so the paper's
per-execution statement cannot be said about it. `descentTreeT : Dist (DOut DescRel × DTrace)` is
the same definition over a writer (`DistT`), logging `DTrace.node` (root, each entered `AlgNode`)
and `DTrace.fpos m` (each `FactorPos(m)`, `m ≥ 2`). Statements (sorry):

* `descentTreeT_erase`: erasing the trace gives the expectations of `descentTree`.
* `descentTree_nodeCount_bound`: `EvParams`, `C.Hyp`, `c̃ ∈ LNBt`, `q₀ ∈ P.rootPrimes`:
  `(descentTreeT q₀).All fun x => x.2.nodes ≤ (log₂ N)^((J+1)/2+1)`.
* `descentNodes_le_exp`: that bound is `≤ exp((ln ln N)²)`.
* `descentTree_cofactor_le`: `.All fun x => ∀ m ∈ x.2.fargs, 2 ≤ m ∧ m ≤ N^{1/10}`.
* `_good` corollaries for `goodRootPrimes` (proved).

The round-2 versions (an expectation over successful outputs; a bound on `SPLIT` values, which
are divisors of `N` and can exceed `N^{1/10}`) are deleted.

**Finding.** The paper's proof uses `q₀ ≤ Q₀` (the number), i.e. `q₀ ∈ P₀(g₀,g₁) = rootPrimes`,
not `Q₀(g₀,g₁) = goodRootPrimes`. `Phase.trialLaw` calls the descent on `A ∪ B ⊆ rootPrimes`. So
`DescIn` restricted to `goodRootPrimes` (round 2) does not cover the calls the phase makes, and
`step_6_4_phase` / `step_6_2_phase` (bounded by `descTime`/`descSpace`) are not provable with it.
Recommended: `rootPrimes` in `DescIn` and `lemma_4_6_1`. Not changed here (owner decision).

### R3a.4 `lemma_4_6_1`

Hypothesis `q₀ ∈ P.goodRootPrimes C.g₀ C.g₁` added (Machine.lean); `step_6_4_rec`, `step_6_2_rec`
pass `hq₀` from `DescIn` (Budget.lean).

### R3a.5 Program laws (Sec6/ProgLaw.lean)

* `descentP_lawSpec`: restated. `EvParams`, inputs with `C.Hyp`, `c̃ ∈ LNBt`, `q₀ ∈ rootPrimes`;
  the program law is `Prob.Close` within `descentCapLoss N = exp(−(ln N)²)` of
  `(descentTree q₀).map encodeDOut` (round 2 claimed equality for all inputs).
* `phaseP_lawSpec` replaces `phaseP_close`: there is a sampler law `palg` with `SamplerLaw` such
  that the phase output is `[]` or a proper divisor, and
  `(outerPhase P palg).success − 0.02 ≤ Pr[proper divisor]`.
* `singleSplitP_lawSpec`, `factorP_lawSpec`: halting everywhere (`S < ⊤`) and zero error.

**Not delivered:** the `factorProgram` `Stmt` skeleton (procedure table, register maps, the five
procedures). `factorProgram` is still `sorry`.

### R3a.6 Other

* Linking.lean: `exec_shiftCalls`, `spec_shiftCalls`, `lawSpec_shiftCalls` carried the spurious
  hypothesis `base.length = procs.length`; removed.
* Open: `descTime`, `lemma_4_6_1` use `descentP.expTime x` (input word in scalars, not iterable);
  the law uses `descentFrame` (array 0). To be aligned in the Budget round.
* Open: `descentCapLoss` is a budget, not yet checked against the paper's caps.
* Note: `step_6_3_abstract` exists twice, `IntegerFactorization.step_6_3_abstract` (ProgLaw, `0.36`,
  sorry) and `IntegerFactorization.Phase.step_6_3_abstract` (Step3, `> 1/3`, proved modulo steps).

---

## Round 3b (2026-11-27)

Statement/interface surgery implementing the owner's round-3b decisions. The factoring program's
text stays `sorry` (owner decision); only the `FactorProgram` interface is used. Full build green
(`lake build …Main`, exit 0); every remaining `sorry` is expected.

### R3b.1 `rootPrimes` in `DescIn` and `lemma_4_6_1` (Task 1)

The round-3a "Finding" is adopted: the phase calls `DescentTree` on every `q₀ ∈ A_m ∪ B_m ⊆
P₀(g₀,g₁)` (`Phase.trialLaw`), and Lemma 4.6(1)'s tree-size proof uses only `q₀ ≤ Q₀`, so the cost
bound must hold on all of `rootPrimes`, not just `goodRootPrimes`. `FactorProgram.DescIn`
(Budget.lean) and `lemma_4_6_1` (Machine.lean) now carry `q₀ ∈ P.rootPrimes C.g₀ C.g₁`. Enlarging
the descent-input set only raises `descTime`/`descSpace`, which `step_6_4_rec`/`step_6_2_rec` bound
from above via `lemma_4_6_1` — both recurrences keep compiling unchanged.

### R3b.2 Frame entry convention for the descent (Task 2)

`descTime`/`descSpace` (Budget), `lemma_4_6_1` (Machine) and `lemma_4_6_1_split` (ProgLaw) are
stated with the frame-started costs `expTimeFr`/`worstSpaceFr` from `⟨[], [x]⟩` (the variable-length
input word in array `0`), matching `descentFrame` that the program laws already use. Added
`FactorProgram.descentFrame` (Machine.lean); `⟨[], [descentInput C q₀ c₁ c₂]⟩` is it unfolded, so
the recurrence proofs match after `subst`.

### R3b.3 Compactness base derivation (Task 3)

New `expTime_worstSpace_lt_top_of_halts` (Budget.lean, `sorry`): halting on *every* coin sequence
plus sequential coin reading ⇒ finite `expTime` and finite `worstSpace`, by compactness of the coin
space (the paper's `C_time, C_sp < ∞`). `step_6_4_base`/`step_6_2_base` are now **derived** from it
via `step_6_1` (pointwise halting) — no longer `sorry`. The six per-procedure budget steps
(`step_6_{2,4}_{factor,singleSplit,phase}`) keep their statements and stay `sorry`;
`factoring_program_exists` and `Main.lean` close unchanged.

### R3b.4 Samplers/cost lemmas via `runFr` (Task 4)

Fixed parameters go in the frame scalars, variable-length data in arrays, entered via `runFr`.
Restated (the `_fr` round-1 versions in ProgLaw are now the main statements, deleted from ProgLaw):

* `lemma_4_2_2_sampler` (Sec4/Sampler.lean): `fr = ⟨[], [C.input]⟩`; `ℝ≥0∞` costs + `HaltsFr`.
* `lemma_5_1_3_sampler` (Sec5/Algorithms.lean): `fr = ⟨[N, K_ch], [F.input]⟩`; `ℝ≥0∞` costs +
  `HaltsFr`.
* `lemma_5_2_alg` (Sec5/Algorithms.lean): `fr = ⟨[N, M], [F.input, ab-flattened]⟩` (two array
  slots); deterministic, `runFr`.
* `prop_2_3_1_cost`, `lemma_3_5_1_eval`, `lemma_3_6_2_alg` (Sec3/Algorithms.lean): restated over
  `runFr`; `lemma_3_5_1_eval` puts `fac` in array `0`, the other two are fixed-arity (scalars only,
  empty arrays). All still `sorry`.

### R3b.5 `step_6_3_abstract` at 0.36 proved (Task 5)

`IntegerFactorization.step_6_3_abstract` (ProgLaw.lean, generic `Φ : OuterPhase N`) is **proved**:
`(0.36 : ℝ) ≤ Φ.success`, mirroring `OuterPhase.phase_success` but reading off the raw lower bound
`(99/100)·(1/2)·(3/4)·(98/100) = 0.3638… ≥ 0.36` instead of discarding it to `1/3 < success`. This
feeds `step_6_3_abstract_survives` (the 0.02 capped-draw margin).

### R3b.6 Swaps — every statement changed

* `Sec6/Machine.lean`: `lemma_4_6_1` (`goodRootPrimes`→`rootPrimes`; `expTime`/`worstSpace` →
  `expTimeFr`/`worstSpaceFr ⟨[], [x]⟩`). Added `FactorProgram.descentFrame`.
* `Sec6/Budget.lean`: `DescIn` (`goodRootPrimes`→`rootPrimes`); `descTime`/`descSpace`
  (`expTime`/`worstSpace` → frame forms). Added `expTime_worstSpace_lt_top_of_halts`; derived
  `step_6_4_base`/`step_6_2_base`.
* `Sec6/ProgLaw.lean`: `step_6_3_abstract` (`sorry`→proved); `lemma_4_6_1_split`
  (`goodRootPrimes`→`rootPrimes`, frame form); `DescIn'` (`goodRootPrimes`→`rootPrimes`);
  `descentP_lawSpec` (uses `FactorProgram.descentFrame`). Deleted `lemma_5_1_3_sampler_fr`,
  `lemma_4_2_2_sampler_fr`, the local `descentFrame`.
* `Sec4/Sampler.lean`: `lemma_4_2_2_sampler` (frame form, `ℝ≥0∞` costs + `HaltsFr`).
* `Sec5/Algorithms.lean`: `lemma_5_1_3_sampler`, `lemma_5_2_alg` (frame forms).
* `Sec3/Algorithms.lean`: `prop_2_3_1_cost`, `lemma_3_5_1_eval`, `lemma_3_6_2_alg` (frame forms).

No proved theorem's statement was weakened; `step_6_1`, `step_6_3`, `factoring_program_exists` and
`Main.lean` are unchanged and still close.

### R3b.7 Open for the owner

* `step_6_1`/`step_6_3` remain `sorry` in `Machine.lean`. They cannot be *proved* there from the
  per-procedure LawSpecs, which live in `ProgLaw.lean` (downstream of Machine). Discharging
  `step_6_3` at the program level additionally needs a `0.36`-version of the *concrete*
  `Phase.step_6_3_abstract` (threading `step_6_3_setup`/`_descents`/`_finish` into the new generic
  0.36 lemma); the generic `step_6_3_abstract` (R3b.5) is the reusable half. This is a bounded proof
  left out of round 3b.
