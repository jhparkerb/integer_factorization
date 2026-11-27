import IntegerFactorization.Model.Hoare
import IntegerFactorization.Model.Prob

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

/-- `coinMeasure` is preserved by dropping a fixed-length prefix of coins. -/
theorem coinMeasure_coinShift (n : ℕ) :
    Measure.map (coinShift n) coinMeasure = coinMeasure := by
  sorry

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

/-- `coin x` realizes `Dist.bernoulli (1/2)` on the drawn bit (`true ↦ scalar x = 1`). -/
theorem lawSpec_coin (procs : List Stmt) (x : ℕ) (fr : Frame) :
    LawSpec procs (.coin x) fr (fun o => o.fr.getSc x = 1)
      (Dist.map (· = true) (Dist.bernoulli (1 / 2))) (fr.size + 1) (max fr.size (fr.setSc x 1).size)
      := by
  sorry

/-- A deterministic (coin-free) statement with a `Spec` realizes a point mass on its result frame
projection. Bridges the Hoare layer into the probabilistic one. -/
theorem lawSpec_of_spec {procs : List Stmt} {s : Stmt} {fr0 : Frame} {Q : Frame → Prop}
    {T S : ℕ} {proj : Outcome → α} (h : Spec procs s (fun fr => fr = fr0) Q T S)
    (o₀ : Outcome) (ho : ∀ ω, execRun procs ω s fr0 0 = some o₀) :
    LawSpec procs s fr0 proj (Dist.pure (proj o₀)) T S := by
  sorry

/-- `seq` realizes `Dist.bind`: the law of `s; t` is `d >>= k` where `k a` is the law of `t`
started from the frame `a` leaves. Time adds (in expectation), space maxes. The additional
hypothesis is the coin-shift invariance `coinMeasure_coinShift`. -/
theorem lawSpec_seq {procs : List Stmt} {s t : Stmt} {fr : Frame} {proj : Outcome → α}
    {d : Dist α} {projf : α → Frame} {k : α → Dist β} {projt : Outcome → β}
    {Ts Tt Ss St : ℝ≥0∞}
    (hs : LawSpec procs s fr (fun o => o.fr) (d.map projf) Ts Ss)
    (ht : ∀ a, LawSpec procs t (projf a) projt (k a) Tt St) :
    LawSpec procs (.seq s t) fr projt (d.bind k) (Ts + Tt) (max Ss St) := by
  sorry

/-- `ite` realizes the branch chosen by the (deterministic, coin-free) guard. -/
theorem lawSpec_ite {procs : List Stmt} {c : Expr} {s t : Stmt} {fr : Frame}
    {proj : Outcome → α} {d : Dist α} {T S : ℝ≥0∞}
    (h : LawSpec procs (if evalE fr c ≠ 0 then s else t) fr proj d T S) :
    LawSpec procs (.ite c s t) fr proj d (fr.size + 1 + costE fr c + T) (max fr.size S) := by
  sorry

/-- `call` realizes the image of the callee's law under the return-frame map. `Fo` bounds the
size of every final callee frame (charged by the copy-back), `Fr` the size of every resulting
caller frame. -/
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
