import IntegerFactorization.Model.Hoare
import IntegerFactorization.Model.Prob
import IntegerFactorization.Model.Compile.Resample

/-!
# The `LawSpec` bridge from `Prog` to `Dist` (T0.2 / P2)

`Spec` (`Model/Hoare.lean`) is coin-free total correctness; it cannot see the randomness. The
probabilistic §6 obligations are stated about `Prog.prob`/`expTime`/`worstSpace` while all the
mathematics is proved in the `Dist` monad (`phase_success`, `valid_descentTree`, `lemma_4_6_2`).
`LawSpec` is the missing bridge: it says that running a statement `s` from a frame `fr`, over the
fair-coin measure, *realizes* a finitely supported law `d : Dist α` on a projection `proj` of the
outcome, with expected time `≤ T` and worst-case space `≤ S`.

The realization rules mirror the `Dist` monad:

* `coin x` realizes `Dist.bernoulli (1/2)` (the drawn bit);
* a capped rejection `while` is unfolded `T` times with `lawSpec_seq`/`lawSpec_ite` against
  `Prob.cappedLoop`, whose law `Prob.capped_exact` gives exactly (tail `(1-s)^T`); a general
  `while` rule (induction on the cap) is not yet stated;
* `seq`/`ite`/`call` realize `Dist.bind`;
* `primeTest` is deterministic (a point mass).

From a `LawSpec` the program quantities read off directly: `probFr = ofReal (Dist.prob …)`,
`expTimeFr ≤ T`, `worstSpaceFr ≤ S`. The `o(1)` deviations of PLAN.md §9 (capped draws, discretized
Bernoulli, oracle `Factor`) live entirely in matching the realized law to the exact one through
`Prob.Close`, never in the §6 Dist proofs.

**Subtlety (the central risk, flagged for the owner).** `exec` reads coins from an index `pos`;
`LawSpec` is phrased with fresh coins (`pos = 0`). The compositional rules (`lawSpec_seq`/`_call`)
therefore require a *measure-preserving reindexing* of `coinMeasure` by the number of coins the
prefix consumes (`coinShift`). This is stated below and is the one genuinely measure-theoretic
obligation of the bridge.
-/

namespace IntegerFactorization.Model

open IntegerFactorization MeasureTheory
open scoped ENNReal

variable {α β : Type}

/-! ### The canonical (least-fuel) outcome of a run -/

/-- The run of `s` from `fr` at coin index `pos` halts. -/
def HaltsAt (procs : List Stmt) (ω : ℕ → Bool) (s : Stmt) (fr : Frame) (pos : ℕ) : Prop :=
  ∃ f, (exec procs ω f s fr pos).isSome

open Classical in
/-- The canonical outcome of a run (least sufficient fuel), or `none` if it does not halt. -/
noncomputable def execRun (procs : List Stmt) (ω : ℕ → Bool) (s : Stmt) (fr : Frame) (pos : ℕ) :
    Option Outcome :=
  if h : HaltsAt procs ω s fr pos then exec procs ω (Nat.find h) s fr pos else none

/-- Time of a run, `⊤` if it does not halt. -/
noncomputable def outTime (procs : List Stmt) (ω : ℕ → Bool) (s : Stmt) (fr : Frame) (pos : ℕ) :
    ℕ∞ :=
  match execRun procs ω s fr pos with
  | some o => o.time
  | none => ⊤

/-- Space of a run, `⊤` if it does not halt. -/
noncomputable def outSpace (procs : List Stmt) (ω : ℕ → Bool) (s : Stmt) (fr : Frame) (pos : ℕ) :
    ℕ∞ :=
  match execRun procs ω s fr pos with
  | some o => o.space
  | none => ⊤

/-- Coin shift: `coinShift n ω` drops the first `n` coins. `coinMeasure` is invariant under it
(the measure-preserving reindexing behind compositional `LawSpec`). -/
def coinShift (n : ℕ) (ω : ℕ → Bool) : ℕ → Bool := fun k => ω (k + n)

/-- The constant selection `j ↦ j + n`: dropping a fixed prefix of `n` coins is the special case of
the general optional-skipping selection in which the skip pattern does not depend on the coins. -/
def constShiftSel (n : ℕ) : (ℕ → Bool) → ℕ → ℕ := fun _ j => j + n

/-- The constant prefix-drop is a `Selection`: strictly increasing, and (not depending on `ω`)
trivially predictable. -/
theorem constShiftSel_isSelection (n : ℕ) : Selection (constShiftSel n) where
  mono _ := by intro a b hab; exact Nat.add_lt_add_right hab n
  pred _ _ _ _ := rfl

/-- `coinShift n` *is* the selection map of `constShiftSel n`. -/
theorem coinShift_eq_select (n : ℕ) : coinShift n = select (constShiftSel n) := rfl

/-- `coinMeasure` is preserved by dropping a fixed-length prefix of coins. **Derived** from the one
shared coin-reindexing lemma `coinMeasure_map_select` (Resample.lean) by specializing it to the
constant selection `constShiftSel n`: ProbHoare and the compile layer now share a single
measure-theoretic obligation instead of two. -/
theorem coinMeasure_coinShift (n : ℕ) :
    Measure.map (coinShift n) coinMeasure = coinMeasure := by
  rw [coinShift_eq_select]
  exact coinMeasure_map_select (constShiftSel_isSelection n)

/-! ### The bridge relation -/

/-- `LawSpec procs s fr proj d T S`: from `fr`, over the fair-coin measure, `s` realizes the
finitely supported law `d` on `proj : Outcome → α`, with expected time `≤ T` and worst-case space
`≤ S`. The law is measured with fresh coins (`pos = 0`). -/
structure LawSpec {α : Type} (procs : List Stmt) (s : Stmt) (fr : Frame) (proj : Outcome → α)
    (d : Dist α) (T S : ℝ≥0∞) : Prop where
  valid : d.Valid
  /-- The pushforward of `coinMeasure` under `proj` is the law `d`. -/
  prob_eq : ∀ P : α → Prop,
    coinMeasure {ω | ∃ o, execRun procs ω s fr 0 = some o ∧ P (proj o)} =
      ENNReal.ofReal (d.prob P)
  /-- Almost-sure halting (the law has mass one). -/
  halts_ae : coinMeasure {ω | outTime procs ω s fr 0 = ⊤} = 0
  time_le : (∫⁻ ω, (outTime procs ω s fr 0 : ℝ≥0∞) ∂coinMeasure) ≤ T
  space_le : (⨆ ω, (outSpace procs ω s fr 0 : ℝ≥0∞)) ≤ S

/-! ### Realization rules (mirror the `Dist` monad) -/

/-- `coin x` realizes `Dist.bernoulli (1/2)` on the drawn bit. **Round-1 typing fix.** The round-1
statement projected to `o.fr.getSc x = 1 : Prop` while naming the law `Dist.map (· = true) …`, which
elaborates to `Dist Prop` — an unusable `α`. The intended law is the `Bool`-valued Bernoulli and the
projection is the decidable drawn bit `decide (o.fr.getSc x = 1) : Bool`. -/
theorem lawSpec_coin (procs : List Stmt) (x : ℕ) (fr : Frame) :
    LawSpec procs (.coin x) fr (fun o => decide (o.fr.getSc x = 1))
      (Dist.bernoulli (1 / 2)) (fr.size + 1) (max fr.size (fr.setSc x 1).size) := by
  sorry

/-- A deterministic (coin-free) statement whose run is the *same* outcome `o₀` on every coin stream
realizes a point mass. **Round-1 redundancy fix.** The round-1 version additionally took a full
`Spec procs s (· = fr0) Q T S`; but given `ho` (the run is constantly `o₀`), the outcome, its time
and its space are already pinned, so the `Spec` and its postcondition `Q` were dead hypotheses. We
keep only `ho` and the two bounds (now in `ℝ≥0∞`, matching `LawSpec`). The `Spec ⟹ ho` direction
(coin-freeness forces determinism across `ω`) is a separate obligation, to be supplied by a
coin-free predicate on `Stmt`. -/
theorem lawSpec_of_spec {procs : List Stmt} {s : Stmt} {fr0 : Frame} {proj : Outcome → α}
    (o₀ : Outcome) (ho : ∀ ω, execRun procs ω s fr0 0 = some o₀) {T S : ℝ≥0∞}
    (hT : (o₀.time : ℝ≥0∞) ≤ T) (hS : (o₀.space : ℝ≥0∞) ≤ S) :
    LawSpec procs s fr0 proj (Dist.pure (proj o₀)) T S := by
  sorry

/-- `seq` realizes `Dist.bind`: the law of `s; t` is `d >>= k` where `k a` is the law of `t`
started from the frame `a` leaves. Time adds (in expectation), space maxes. The compositional proof
uses the coin-shift invariance `coinMeasure_coinShift`.

**Round-1 fixes.**
* *Support restriction.* Round 1 required `ht` for **every** `a : α`, i.e. a `LawSpec` for `t` from
  the frame `projf a` even for values `a` that `s` never produces. That is unprovable (unreachable
  frames carry no bound) and too strong to use. We restrict `ht` to the support `d.Supp a`; since
  the real expected time is `Ts + ∫ time_t(a) d(a)` and the uniform-on-support bound `Tt` dominates
  the integrand on a mass-one measure, the conclusion `Ts + Tt` still holds.
* *Dead parameter.* The round-1 `proj : Outcome → α` was never used (the conclusion projects with
  `projt`); removed. -/
theorem lawSpec_seq {procs : List Stmt} {s t : Stmt} {fr : Frame}
    {d : Dist α} {projf : α → Frame} {k : α → Dist β} {projt : Outcome → β}
    {Ts Tt Ss St : ℝ≥0∞}
    (hs : LawSpec procs s fr (fun o => o.fr) (d.map projf) Ts Ss)
    (ht : ∀ a, d.Supp a → LawSpec procs t (projf a) projt (k a) Tt St) :
    LawSpec procs (.seq s t) fr projt (d.bind k) (Ts + Tt) (max Ss St) := by
  sorry

/-- `ite` realizes the branch chosen by the (deterministic, coin-free) guard. -/
theorem lawSpec_ite {procs : List Stmt} {c : Expr} {s t : Stmt} {fr : Frame}
    {proj : Outcome → α} {d : Dist α} {T S : ℝ≥0∞}
    (h : LawSpec procs (if evalE fr c ≠ 0 then s else t) fr proj d T S) :
    LawSpec procs (.ite c s t) fr proj d (fr.size + 1 + costE fr c + T) (max fr.size S) := by
  sorry

/-- `call` realizes the image of the callee's law under the return-frame map.

**Copy-back charge (round-1 review).** The time bound reads
`fr.size + 1` (seek) `+ (calleeFrame …).size` (copy-in) `+ Fo` (copy-back) `+ Tc` (callee). This is
exactly the deterministic `spec_call` charge `fr.size + 1 + (calleeFrame …).size + o.size + Tc` with
the random final-callee-frame size `o.size` replaced by its bound `Fo`: `hFo : dc.All (·.size
≤ Fo)` bounds `o.size` on the support of the callee's final-frame law `dc`, and `dc` has mass one
(from `hcallee.valid`), so `E[o.size] ≤ Fo`; the copy-back is therefore charged, not dropped. `Fr`
(via `hFr`) bounds the resulting caller frame for the space max. Both `hFo`/`hFr` are
support-restricted (`Dist.All` ranges over atoms), consistent with `lawSpec_seq`. -/
theorem lawSpec_call {procs : List Stmt} {p : ℕ} {args arrArgs rets arrRets : List ℕ} {fr : Frame}
    {proj : Frame → α} {dc : Dist Frame} {Tc Sc : ℝ≥0∞} {Fo Fr : ℕ}
    (hcallee : LawSpec procs (procs.getD p .skip) (calleeFrame fr args arrArgs)
      (fun o => o.fr) dc Tc Sc)
    (hFo : dc.All fun c => c.size ≤ Fo)
    (hFr : dc.All fun c => (retFrame fr c rets arrRets).size ≤ Fr) :
    LawSpec procs (.call p args arrArgs rets arrRets) fr
      (fun o => proj o.fr) (dc.map fun c => proj (retFrame fr c rets arrRets))
      (fr.size + 1 + (calleeFrame fr args arrArgs).size + Fo + Tc)
      (max (fr.size + Sc) Fr) := by
  sorry

/-! ### `while` rules (Task 3: Wald for random iteration counts, counted-invariant for caps)

Round 1 stated no `while` rule. Two regimes occur in `factorProgram`:
* **Runtime caps** — `Ttry`, `⌈3 ln N⌉`, `M_cap` — are computed iteration bounds; the loop is a
  capped rejection scheme and its law is `Prob.cappedLoop` (tail mass on the default), evaluated by
  `Prob.capped_exact`. This is `lawSpec_while_counted`.
* **Expected cost** of a geometric number of i.i.d. trials to the first success is Wald's `1/q`
  (`Prob.wald_capped`). This is `lawSpec_while_wald`, used by `step_6_4_singleSplit`.
Both are skeletons: the precise coupling of the guard `c` to the accept predicate is in the
docstrings and deferred; the body is given a uniform per-iteration `LawSpec`. -/

/-- **Counted-invariant `while` rule (hard iteration cap).** If the body realizes one trial with
value-law `base` uniformly from any frame, and the guard `c` re-enters exactly while the accept
predicate `acc` fails and enforces a hard cap of `cap` iterations, then `.while c body` realizes the
capped rejection law `Prob.cappedLoop base acc dflt cap`, halting on every coin stream, with time
`≤ cap · Tstep` and space `≤ Sstep`. -/
theorem lawSpec_while_counted {procs : List Stmt} {c : Expr} {body : Stmt} {fr : Frame}
    {proj : Outcome → α} (cap : ℕ) (base : Dist α) (acc : α → Prop) (dflt : α)
    {Tstep Sstep : ℝ≥0∞}
    (hstep : ∀ fr', LawSpec procs body fr' proj base Tstep Sstep) :
    LawSpec procs (.while c body) fr proj (Prob.cappedLoop base acc dflt cap)
      (cap * Tstep) Sstep := by
  sorry

/-- **Wald `while` rule (random iteration count).** If the body realizes a single trial with law `d`
uniformly from any entry frame, and each trial exits (accepts) with probability `≥ q > 0`, then the
loop halts a.s. after a geometric number of trials, with expected time `≤ Tstep / q`. -/
theorem lawSpec_while_wald {procs : List Stmt} {c : Expr} {body : Stmt} {fr : Frame}
    {proj : Outcome → α} {d : Dist α} {Tstep Sstep : ℝ≥0∞} {q : ℝ}
    (hq : 0 < q) (hqle : q ≤ 1) (accept : α → Prop) (hsucc : q ≤ d.prob accept)
    (hstep : ∀ fr', LawSpec procs body fr' proj d Tstep Sstep) :
    LawSpec procs (.while c body) fr proj d (Tstep / ENNReal.ofReal q) Sstep := by
  sorry

/-! ### Reading the program quantities off a `LawSpec` -/

variable {α : Type}

/-- The halting-with-output-in-`S` probability of a program equals the `Dist` probability of the
corresponding event, when the program's run from `fr` has a `LawSpec` with `proj = output`. -/
theorem probFr_eq_of_lawSpec {p : Prog} {fr : Frame} {d : Dist (List ℤ)} {T S : ℝ≥0∞}
    (h : LawSpec p.procs (p.procs.getD p.main .skip) fr (fun o => o.fr.getAr 0) d T S)
    (A : Set (List ℤ)) :
    p.probFr fr A = ENNReal.ofReal (d.prob (· ∈ A)) := by
  sorry

/-- Expected time read off a `LawSpec`. -/
theorem expTimeFr_le_of_lawSpec {p : Prog} {fr : Frame} {d : Dist α} {proj : Outcome → α}
    {T S : ℝ≥0∞} (h : LawSpec p.procs (p.procs.getD p.main .skip) fr proj d T S) :
    p.expTimeFr fr ≤ T := by
  sorry

/-- Worst-case space read off a `LawSpec`. -/
theorem worstSpaceFr_le_of_lawSpec {p : Prog} {fr : Frame} {d : Dist α} {proj : Outcome → α}
    {T S : ℝ≥0∞} (h : LawSpec p.procs (p.procs.getD p.main .skip) fr proj d T S) :
    (p.worstSpaceFr fr : ℝ≥0∞) ≤ S := by
  sorry

/-- Expectation transfer: the program's expected value of a bounded functional of the output
equals the `Dist` expectation. The quantitative form used to cash in `phase_success` etc. -/
theorem expect_eq_of_lawSpec {p : Prog} {fr : Frame} {d : Dist (List ℤ)} {T S : ℝ≥0∞}
    (h : LawSpec p.procs (p.procs.getD p.main .skip) fr (fun o => o.fr.getAr 0) d T S)
    (φ : List ℤ → ℝ) (hb : ∀ l, 0 ≤ φ l ∧ φ l ≤ 1) :
    (∫⁻ ω, ENNReal.ofReal (match p.runFr fr ω with | some r => φ r.out | none => 0) ∂coinMeasure)
      = ENNReal.ofReal (d.expect φ) := by
  sorry

end IntegerFactorization.Model
