import IntegerFactorization.Model.Hoare
import IntegerFactorization.Model.Prob
import IntegerFactorization.Model.Compile.Resample
import IntegerFactorization.Model.RunMeasure
import IntegerFactorization.Model.RunDecomp
import IntegerFactorization.Model.DistSum
import Mathlib.Algebra.Order.Floor.Extended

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
* `while` realizes the bounded iterate `Dist.iter` of the body's law (`lawSpec_while`: frame
  invariant, counter variant, expected time by a potential; `lawSpec_while_capped` and
  `lawSpec_while_wald` are the worst-case and Wald instances; `Toy` is a proved example);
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

/-- Weaken the cost bounds of a `LawSpec`. -/
theorem LawSpec.mono {procs : List Stmt} {s : Stmt} {fr : Frame} {proj : Outcome → α}
    {d : Dist α} {T S T' S' : ℝ≥0∞} (h : LawSpec procs s fr proj d T S) (hT : T ≤ T')
    (hS : S ≤ S') : LawSpec procs s fr proj d T' S' :=
  ⟨h.valid, h.prob_eq, h.halts_ae, h.time_le.trans hT, h.space_le.trans hS⟩

/-- A law-realizing statement's run outcomes lie in the support of the law: every outcome
that occurs for some coin sequence is an atom of `d` (it occurs on a cylinder of positive
measure). -/
theorem LawSpec.supp_of_run {procs : List Stmt} {s : Stmt} {fr : Frame} {proj : Outcome → α}
    {d : Dist α} {T S : ℝ≥0∞} (h : LawSpec procs s fr proj d T S) {ω : ℕ → Bool} {o : Outcome}
    (ho : execRun procs ω s fr 0 = some o) : d.Supp (proj o) := by
  classical
  obtain ⟨f, hf⟩ := exists_exec_of_execRun ho
  have hsub : {ω' : ℕ → Bool | ∀ j : Fin o.pos, ω' j = ω j} ⊆
      {ω' | ∃ o', execRun procs ω' s fr 0 = some o' ∧ proj o' = proj o} := by
    intro ω' hω'
    refine ⟨o, execRun_eq_of_exec (f := f) (exec_congr hf fun i _ hlt => ?_), rfl⟩
    exact hω' ⟨i, hlt⟩
  have hpos : 0 < coinMeasure {ω' : ℕ → Bool | ∀ j : Fin o.pos, ω' j = ω j} := by
    rw [coinMeasure_prefix o.pos fun j => ω j]
    exact ENNReal.pow_pos (by norm_num) _
  have h1 := h.prob_eq (fun a => a = proj o)
  have h2 : 0 < ENNReal.ofReal (d.prob fun a => a = proj o) := by
    rw [← h1]; exact lt_of_lt_of_le hpos (measure_mono hsub)
  by_contra hns
  have : d.prob (fun a => a = proj o) = 0 := by
    unfold Dist.prob Dist.expect
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    have : x.2 ≠ proj o := fun he => hns ⟨x.1, he ▸ hx⟩
    simp [this]
  rw [this] at h2
  simp at h2

/-- `LawSpec` only depends on the canonical run: a statement/frame/table with the same canonical
runs (for every coin stream, from coin index `0`) has the same `LawSpec`. -/
theorem LawSpec.congr_execRun {procs procs' : List Stmt} {s s' : Stmt} {fr fr' : Frame}
    {proj : Outcome → α} {d : Dist α} {T S : ℝ≥0∞} (h : LawSpec procs s fr proj d T S)
    (hrun : ∀ ω, execRun procs' ω s' fr' 0 = execRun procs ω s fr 0) :
    LawSpec procs' s' fr' proj d T S := by
  have ht : ∀ ω, outTime procs' ω s' fr' 0 = outTime procs ω s fr 0 := fun ω => by
    simp only [outTime, hrun ω]
  have hs : ∀ ω, outSpace procs' ω s' fr' 0 = outSpace procs ω s fr 0 := fun ω => by
    simp only [outSpace, hrun ω]
  refine ⟨h.valid, fun P => ?_, ?_, ?_, ?_⟩
  · simp only [hrun]; exact h.prob_eq P
  · simp only [ht]; exact h.halts_ae
  · simp only [ht]; exact h.time_le
  · simp only [hs]; exact h.space_le

/-- A statement whose fuel-`f+1` runs are the relabelled fuel-`f+k` runs of another statement has
the relabelled canonical run. (`k = 0` for `ite`, `k = 1` for the `while` unfolding.) -/
theorem execRun_map_of_fuel {procs : List Stmt} {ω : ℕ → Bool} {s s' : Stmt} {fr fr' : Frame}
    {pos : ℕ} (k : ℕ) (g : Outcome → Outcome)
    (h : ∀ f, exec procs ω (f + 1) s fr pos = (exec procs ω (f + k) s' fr' pos).map g) :
    execRun procs ω s fr pos = (execRun procs ω s' fr' pos).map g := by
  classical
  by_cases hH : HaltsAt procs ω s' fr' pos
  · obtain ⟨f₀, hf₀⟩ := hH
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hf₀
    have ho' : exec procs ω (f₀ + k) s' fr' pos = some o := exec_mono procs ω f₀ ho (by omega)
    have h1 : exec procs ω (f₀ + 1) s fr pos = some (g o) := by rw [h, ho']; rfl
    rw [execRun_eq_of_exec h1, execRun_eq_of_exec ho]
    rfl
  · have hH2 : ¬ HaltsAt procs ω s fr pos := by
      rintro ⟨f, hf⟩
      cases f with
      | zero => simp [exec] at hf
      | succ f =>
        rw [h] at hf
        apply hH
        refine ⟨f + k, ?_⟩
        cases hh : exec procs ω (f + k) s' fr' pos with
        | none => simp [hh] at hf
        | some o => simp
    simp only [execRun, hH, hH2, dite_false, Option.map_none]

/-- Relabelling the outcome of a run by adding `c` to the time and `max`ing the space with `a`
(frame and coin index untouched) transports a `LawSpec` whose projection only reads frame and
coin index. -/
theorem LawSpec.of_map {procs : List Stmt} {s s' : Stmt} {fr fr' : Frame} {proj : Outcome → α}
    {d : Dist α} {T S : ℝ≥0∞} (c a : ℕ) (h : LawSpec procs s' fr' proj d T S)
    (hrun : ∀ ω, execRun procs ω s fr 0 = (execRun procs ω s' fr' 0).map
      fun o => ⟨o.fr, o.pos, c + o.time, max a o.space⟩)
    (hproj : ∀ o : Outcome, proj ⟨o.fr, o.pos, c + o.time, max a o.space⟩ = proj o) :
    LawSpec procs s fr proj d ((c : ℝ≥0∞) + T) (max (a : ℝ≥0∞) S) := by
  have hT : ∀ ω, outTime procs ω s fr 0 = (c : ℕ∞) + outTime procs ω s' fr' 0 := fun ω => by
    simp only [outTime, hrun ω]
    cases execRun procs ω s' fr' 0 <;> simp
  have hS : ∀ ω, (outSpace procs ω s fr 0 : ℝ≥0∞) ≤
      max (a : ℝ≥0∞) (outSpace procs ω s' fr' 0 : ℝ≥0∞) := fun ω => by
    simp only [outSpace, hrun ω]
    cases execRun procs ω s' fr' 0 with
    | none => simp
    | some o =>
      simp only [Option.map_some, ENat.toENNReal_coe]
      rw [← natCast_max]
  refine ⟨h.valid, fun P => ?_, ?_, ?_, ?_⟩
  · rw [← h.prob_eq P]
    congr 1
    ext ω
    simp only [hrun ω, Set.mem_ofPred_eq]
    cases execRun procs ω s' fr' 0 <;> simp [hproj]
  · have := h.halts_ae
    convert this using 2
    ext ω
    simp only [hT, Set.mem_ofPred_eq]
    simp
  · simp only [hT, ENat.toENNReal_add, ENat.toENNReal_coe]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    exact add_le_add le_rfl h.time_le
  · refine iSup_le fun ω => (hS ω).trans (max_le_max le_rfl ?_)
    exact (le_iSup (fun ω => (outSpace procs ω s' fr' 0 : ℝ≥0∞)) ω).trans h.space_le

/-- A projection of the outcome that only reads the final frame (not the time, space or coin
index, which composite statements relabel). **Added 2026-11-27** to `lawSpec_seq_tight`,
`lawSpec_seq`, `lawSpec_ite`, `lawSpec_while_step`: without it those statements are false (e.g.
`proj = Outcome.time`, `s = t = skip`: the law of the time of `skip; skip` is not the law of the
time of `skip`; likewise `proj = Outcome.pos` with `s = coin 0`, `t = skip`); all uses project to
`Outcome.fr`. -/
def FrameProj {α : Type} (proj : Outcome → α) : Prop :=
  ∀ o o' : Outcome, o.fr = o'.fr → proj o = proj o'

/-- `Outcome.fr` reads only the frame. -/
theorem frameProj_fr : FrameProj (fun o : Outcome => o.fr) := fun _ _ h => h

/-- Post-compose the projection: a law on `proj` gives the image law on `g ∘ proj`. -/
theorem LawSpec.map {procs : List Stmt} {s : Stmt} {fr : Frame} {proj : Outcome → α}
    {d : Dist α} {T S : ℝ≥0∞} (g : α → β) (h : LawSpec procs s fr proj d T S) :
    LawSpec procs s fr (fun o => g (proj o)) (d.map g) T S := by
  classical
  refine ⟨Dist.valid_map g h.valid, fun P => ?_, h.halts_ae, h.time_le, h.space_le⟩
  have := h.prob_eq (fun a => P (g a))
  rw [this]
  simp [Dist.prob, Function.comp_def]

/-! ### Realization rules (mirror the `Dist` monad) -/

/-- Setting a list cell to `0` never makes the list larger than setting it to `1`. -/
theorem listSize_setPad_zero_le (l : List ℤ) (i : ℕ) :
    Frame.listSize (setPad l i 0 0) ≤ Frame.listSize (setPad l i 1 0) := by
  have b1 : bitlen (1 : ℤ) = 1 := by decide
  have b0 : bitlen (0 : ℤ) = 0 := rfl
  by_cases h : i < l.length
  · simp only [setPad, h, ↓reduceIte, List.set_eq_take_append_cons_drop]
    simp [Frame.listSize, b0, b1]
  · simp [setPad, h, Frame.listSize, b0, b1]

/-- The frame with scalar `x` set to the bit `0` is no larger than with the bit `1`. -/
theorem size_setSc_zero_le (fr : Frame) (x : ℕ) :
    (fr.setSc x 0).size ≤ (fr.setSc x 1).size := by
  simp only [Frame.size, Frame.setSc]
  have := listSize_setPad_zero_le fr.sc x
  omega

/-- The law of a function of the first coin. -/
theorem coinMeasure_coin0 (Q : Bool → Prop) [DecidablePred Q] :
    coinMeasure {ω : ℕ → Bool | Q (ω 0)} =
      ENNReal.ofReal
        ((1 / 2) * (if Q true then 1 else 0) + (1 / 2) * (if Q false then 1 else 0)) := by
  by_cases h1 : Q true <;> by_cases h0 : Q false
  · have : {ω : ℕ → Bool | Q (ω 0)} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq]; cases h : ω 0 <;> simp [h1, h0]
    rw [this, measure_univ]
    simp [h1, h0]
    rw [← ENNReal.ofReal_one]; congr 1; norm_num
  · have : {ω : ℕ → Bool | Q (ω 0)} = {ω | ω 0 = true} := by
      ext ω; simp only [Set.mem_ofPred_eq]; cases h : ω 0 <;> simp [h1, h0]
    rw [this, coinMeasure_coord]
    simp [h1, h0]
  · have : {ω : ℕ → Bool | Q (ω 0)} = {ω | ω 0 = false} := by
      ext ω; simp only [Set.mem_ofPred_eq]; cases h : ω 0 <;> simp [h1, h0]
    rw [this, coinMeasure_coord]
    simp [h1, h0]
  · have : {ω : ℕ → Bool | Q (ω 0)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq]; cases h : ω 0 <;> simp [h1, h0]
    rw [this, measure_empty]
    simp [h1, h0]
/-- The canonical run of `coin x`. -/
theorem execRun_coin (procs : List Stmt) (ω : ℕ → Bool) (x : ℕ) (fr : Frame) (pos : ℕ) :
    execRun procs ω (.coin x) fr pos =
      some ⟨fr.setSc x (if ω pos then 1 else 0), pos + 1, fr.size + 1,
        max fr.size (fr.setSc x (if ω pos then 1 else 0)).size⟩ :=
  execRun_eq_of_exec (f := 1) (by simp [exec])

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
  classical
  have hTo : ∀ ω, outTime procs ω s fr0 0 = (o₀.time : ℕ∞) := fun ω => by simp [outTime, ho ω]
  have hSo : ∀ ω, outSpace procs ω s fr0 0 = (o₀.space : ℕ∞) := fun ω => by simp [outSpace, ho ω]
  refine ⟨Dist.valid_pure _, fun P => ?_, ?_, ?_, ?_⟩
  · by_cases hP : P (proj o₀)
    · have : {ω : ℕ → Bool | ∃ o, execRun procs ω s fr0 0 = some o ∧ P (proj o)} = Set.univ := by
        ext ω; simp [ho ω, hP]
      rw [this, measure_univ]
      simp [Dist.prob, Dist.expect, Dist.pure, hP]
    · have : {ω : ℕ → Bool | ∃ o, execRun procs ω s fr0 0 = some o ∧ P (proj o)} = ∅ := by
        ext ω; simp [ho ω, hP]
      rw [this, measure_empty]
      simp [Dist.prob, Dist.expect, Dist.pure, hP]
  · simp [hTo]
  · simp only [hTo]
    rw [lintegral_const, measure_univ, mul_one]
    simpa using hT
  · simp only [hSo]
    simpa using hS

/-- `coin x`, frame form: the final frame is `fr` with scalar `x` set to the drawn bit. This is
the form that feeds `lawSpec_seq` (whose first premise is a law on final frames); `lawSpec_coin`
is its image under `LawSpec.map` (`decide (·.getSc x = 1)`). Space: the frame with the bit `0`
is no larger than the frame with the bit `1` (same padding, `bitlen 0 ≤ bitlen 1`). -/
theorem lawSpec_coin_fr (procs : List Stmt) (x : ℕ) (fr : Frame) :
    LawSpec procs (.coin x) fr (fun o => o.fr)
      ((Dist.bernoulli (1 / 2)).map fun b => fr.setSc x (if b then 1 else 0))
      (fr.size + 1) (max fr.size (fr.setSc x 1).size) := by
  classical
  have hrun := fun ω => execRun_coin procs ω x fr 0
  refine ⟨(Dist.valid_map _ (Dist.valid_bernoulli (by norm_num) (by norm_num))), fun P => ?_, ?_,
    ?_, ?_⟩
  · simp only [hrun, Option.some.injEq, exists_eq_left']
    have hd : ((Dist.bernoulli (1 / 2)).map fun b => fr.setSc x (if b then 1 else 0)).prob P =
        (1 / 2) * (if P (fr.setSc x 1) then 1 else 0) +
          (1 / 2) * (if P (fr.setSc x 0) then 1 else 0) := by
      simp [Dist.prob, Dist.expect, Dist.map, Dist.bernoulli]
      norm_num
    rw [hd]
    refine (coinMeasure_coin0 (fun b => P (fr.setSc x (if b then 1 else 0)))).trans ?_
    simp
  · simp [outTime, hrun]
  · simp only [outTime, hrun]
    rw [lintegral_const, measure_univ, mul_one]
    simp
  · refine iSup_le fun ω => ?_
    simp only [outSpace, hrun]
    cases hb : ω 0
    · simp only [Bool.false_eq_true, ↓reduceIte, ENat.toENNReal_coe]
      rw [← natCast_max]
      exact Nat.cast_le.2 (max_le_max le_rfl (size_setSc_zero_le fr x))
    · simp only [↓reduceIte, ENat.toENNReal_coe]
      rw [← natCast_max]

/-- `coin x` realizes `Dist.bernoulli (1/2)` on the drawn bit. **Round-1 typing fix.** The round-1
statement projected to `o.fr.getSc x = 1 : Prop` while naming the law `Dist.map (· = true) …`, which
elaborates to `Dist Prop` — an unusable `α`. The intended law is the `Bool`-valued Bernoulli and the
projection is the decidable drawn bit `decide (o.fr.getSc x = 1) : Bool`. -/
theorem lawSpec_coin (procs : List Stmt) (x : ℕ) (fr : Frame) :
    LawSpec procs (.coin x) fr (fun o => decide (o.fr.getSc x = 1))
      (Dist.bernoulli (1 / 2)) (fr.size + 1) (max fr.size (fr.setSc x 1).size) := by
  have h := (lawSpec_coin_fr procs x fr).map (fun f : Frame => decide (f.getSc x = 1))
  rw [Dist.map_map] at h
  have hid : ((fun f : Frame => decide (f.getSc x = 1)) ∘
      fun b : Bool => fr.setSc x (if b then 1 else 0)) = fun b => b := by
    funext b; cases b <;> simp
  rw [hid, Dist.map_id'] at h
  exact h

/-- A statement whose fuel-`f` run is the same outcome `o₀` on every coin stream realizes the point
mass at `proj o₀`, with exactly its time and space. (`lawSpec_of_spec` through
`execRun_eq_of_exec`; this is the form used for straight-line deterministic statements.) -/
theorem lawSpec_det {procs : List Stmt} {s : Stmt} {fr : Frame} (proj : Outcome → α)
    {o₀ : Outcome} {f : ℕ} (h : ∀ ω, exec procs ω f s fr 0 = some o₀) :
    LawSpec procs s fr proj (Dist.pure (proj o₀)) o₀.time o₀.space :=
  lawSpec_of_spec o₀ (fun ω => execRun_eq_of_exec (h ω)) le_rfl le_rfl

/-- **`seq` realizes `Dist.bind` (tight form).** The law of `s; t` is `d >>= k`, where `k a` is the
law of `t` started from the frame `projf a` that `s` leaves. The expected time is the expected
time of `s` plus the `d`-average of the expected time `Tt a` of `t` from `projf a`; space maxes.

Truth notes (for the proof):
* `ht` is only required on the support `d.Supp a`. This suffices for the *worst-case* space clause
  as well, because a halting run reads finitely many coins, so every outcome of `s` that occurs
  for some `ω` occurs on a cylinder of positive measure and is therefore (the image of) an atom of
  `d` of positive weight (if `s` fails to halt somewhere then `Ss = ⊤` and there is nothing to
  prove).
* `projf` need not be injective: two atoms `a, a'` with `projf a = projf a'` get laws `k a`, `k a'`
  that agree as measures (both are the law of `t` from that frame), and the time of `t` from that
  frame is below both `Tt a` and `Tt a'`.
* The compositional step uses `coinMeasure_coinShift` conditionally on the (finite) coin prefix
  consumed by `s`. -/
theorem lawSpec_seq_tight {procs : List Stmt} {s t : Stmt} {fr : Frame}
    {d : Dist α} {projf : α → Frame} {k : α → Dist β} {projt : Outcome → β}
    {Ts Ss St : ℝ≥0∞} {Tt : α → ℝ≥0∞}
    (hproj : FrameProj projt)
    (hs : LawSpec procs s fr (fun o => o.fr) (d.map projf) Ts Ss)
    (ht : ∀ a, d.Supp a → LawSpec procs t (projf a) projt (k a) (Tt a) St) :
    LawSpec procs (.seq s t) fr projt (d.bind k) (Ts + d.lexpect Tt) (max Ss St) := by
  classical
  have hd : d.Valid := Dist.valid_of_valid_map hs.valid
  have hL0 : ∀ x ∈ d.atoms, 0 ≤ x.1 := hd.1
  have hTF : ∀ x ∈ d.atoms, LawSpec procs t (projf x.2) projt (k x.2) (Tt x.2) St :=
    fun x hx => ht x.2 ⟨x.1, hx⟩
  let 𝔽 : Finset Frame := (d.atoms.map fun x => projf x.2).toFinset
  have h𝔽 : ∀ F ∈ 𝔽, ∃ x ∈ d.atoms, projf x.2 = F := by
    intro F hF
    simpa [𝔽] using hF
  have h𝔽' : ∀ x ∈ d.atoms, projf x.2 ∈ 𝔽 := fun x hx => by
    simp only [𝔽, List.mem_toFinset, List.mem_map]
    exact ⟨x, hx, rfl⟩
  have hrunF : ∀ ω o₁, execRun procs ω s fr 0 = some o₁ → ∃ x ∈ d.atoms, projf x.2 = o₁.fr := by
    intro ω o₁ h
    obtain ⟨w, hw⟩ := hs.supp_of_run h
    simp only [Dist.map, List.mem_map] at hw
    obtain ⟨x, hx, hx2⟩ := hw
    exact ⟨x, hx, (Prod.mk.inj hx2).2⟩
  have hmem : ∀ ω o₁, execRun procs ω s fr 0 = some o₁ → o₁.fr ∈ 𝔽 := fun ω o₁ h => by
    obtain ⟨x, hx, hxe⟩ := hrunF ω o₁ h
    rw [← hxe]; exact h𝔽' x hx
  -- the events "s ends in `F` after reading exactly `n` coins"
  let E : Frame → ℕ → Set (ℕ → Bool) := fun F n =>
    {ω | ∃ o₁, execRun procs ω s fr 0 = some o₁ ∧ o₁.fr = F ∧ o₁.pos = n}
  have hdec1 : ∀ F n ω ω', (∀ i < n, ω i = ω' i) → ω ∈ E F n → ω' ∈ E F n := by
    rintro F n ω ω' h ⟨o₁, ho, hF, hn⟩
    obtain ⟨f, hf⟩ := exists_exec_of_execRun ho
    exact ⟨o₁, execRun_eq_of_exec (f := f)
      (exec_congr hf fun i _ hlt => (h i (hn ▸ hlt)).symm), hF, hn⟩
  have hdec : ∀ F n ω ω', (∀ i < n, ω i = ω' i) → (ω ∈ E F n ↔ ω' ∈ E F n) :=
    fun F n ω ω' h => ⟨hdec1 F n ω ω' h, hdec1 F n ω' ω fun i hi => (h i hi).symm⟩
  have hdis : ∀ F n F' n', (F ≠ F' ∨ n ≠ n') → Disjoint (E F n) (E F' n') := by
    intro F n F' n' hne
    refine Set.disjoint_left.2 fun ω h h' => ?_
    obtain ⟨o₁, ho, hF, hn⟩ := h
    obtain ⟨o₁', ho', hF', hn'⟩ := h'
    rw [ho] at ho'
    obtain rfl := Option.some.inj ho'
    rcases hne with hne | hne
    · exact hne (hF.symm.trans hF')
    · exact hne (hn.symm.trans hn')
  have hmE : ∀ F n, MeasurableSet (E F n) := fun F n => measurableSet_of_prefix _ n (hdec F n)
  have hEunion : ∀ F, ∑' n, coinMeasure (E F n) =
      ENNReal.ofReal ((d.map projf).prob (fun a => a = F)) := by
    intro F
    rw [← measure_iUnion (fun n n' hnn' => hdis F n F n' (Or.inr hnn')) (hmE F),
      ← hs.prob_eq (fun a => a = F)]
    congr 1
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
    constructor
    · rintro ⟨n, o₁, h1, h2, h3⟩
      exact ⟨o₁, h1, h2⟩
    · rintro ⟨o₁, h1, h2⟩
      exact ⟨o₁.pos, o₁, h1, h2, rfl⟩
  have hprobF : ∀ F, ENNReal.ofReal ((d.map projf).prob (fun a => a = F)) =
      (d.atoms.map fun x => if projf x.2 = F then ENNReal.ofReal x.1 else 0).sum :=
    fun F => Dist.ofReal_prob_map_eq d hL0 projf F
  have hmeasG : ∀ (P : β → Prop) F,
      MeasurableSet {ω' : ℕ → Bool | ∃ o₂, execRun procs ω' t F 0 = some o₂ ∧ P (projt o₂)} :=
    fun P F => measurableSet_run procs t F 0 _
  refine ⟨Dist.valid_bind hd fun a ha => (ht a ha).valid, fun P => ?_, ?_, ?_, ?_⟩
  · -- law
    have hev : {ω | ∃ o, execRun procs ω (.seq s t) fr 0 = some o ∧ P (projt o)} =
        ⋃ F ∈ 𝔽, ⋃ n, E F n ∩ coinShift n ⁻¹'
          {ω' | ∃ o₂, execRun procs ω' t F 0 = some o₂ ∧ P (projt o₂)} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, E,
        exists_prop]
      constructor
      · rintro ⟨o, ho, hP⟩
        obtain ⟨o₁, o₂, h1, h2, rfl⟩ := (execRun_seq_eq_some procs ω s t fr o).1 ho
        refine ⟨o₁.fr, hmem ω o₁ h1, o₁.pos, ⟨o₁, h1, rfl, rfl⟩, o₂, h2, ?_⟩
        rwa [← hproj ⟨o₂.fr, o₂.pos + o₁.pos, o₁.time + o₂.time, max o₁.space o₂.space⟩ o₂ rfl]
      · rintro ⟨F, hF, n, ⟨o₁, h1, rfl, rfl⟩, o₂, h2, hP⟩
        refine ⟨_, (execRun_seq_eq_some procs ω s t fr _).2 ⟨o₁, o₂, h1, h2, rfl⟩, ?_⟩
        rwa [hproj ⟨o₂.fr, o₂.pos + o₁.pos, o₁.time + o₂.time, max o₁.space o₂.space⟩ o₂ rfl]
    rw [hev, measure_decomp 𝔽 E hdec hdis _ (hmeasG P)]
    simp only [hEunion, hprobF]
    rw [Dist.fiber_sum_eq d.atoms projf 𝔽
      (fun F => coinMeasure {ω' | ∃ o₂, execRun procs ω' t F 0 = some o₂ ∧ P (projt o₂)}) h𝔽']
    have hpr : (d.bind k).prob P = d.expect fun a => (k a).prob P := Dist.expect_bind d k _
    rw [hpr, Dist.ofReal_expect_eq d hL0 _
      (fun x hx => Dist.prob_nonneg (hTF x hx).valid.1 P)]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    rw [← (hTF x hx).prob_eq P]
  · -- halts a.e.
    have hN : ∀ F ∈ 𝔽, coinMeasure {ω' | execRun procs ω' t F 0 = none} = 0 := by
      intro F hF
      obtain ⟨x, hx, rfl⟩ := h𝔽 F hF
      have := (hTF x hx).halts_ae
      simpa only [outTime_eq_top_iff] using this
    have hS0 : coinMeasure {ω | execRun procs ω s fr 0 = none} = 0 := by
      have := hs.halts_ae
      simpa only [outTime_eq_top_iff] using this
    have hsub : {ω | outTime procs ω (.seq s t) fr 0 = ⊤} ⊆
        {ω | execRun procs ω s fr 0 = none} ∪ ⋃ F ∈ 𝔽, ⋃ n, E F n ∩ coinShift n ⁻¹'
          {ω' | execRun procs ω' t F 0 = none} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, outTime_eq_top_iff] at hω
      rcases h1 : execRun procs ω s fr 0 with _ | o₁
      · exact Or.inl h1
      · refine Or.inr ?_
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, E,
          exists_prop]
        refine ⟨o₁.fr, hmem ω o₁ h1, o₁.pos, ⟨o₁, h1, rfl, rfl⟩, ?_⟩
        by_contra hne
        obtain ⟨o₂, ho₂⟩ := Option.ne_none_iff_exists'.1 hne
        have := (execRun_seq_eq_some procs ω s t fr _).2 ⟨o₁, o₂, h1, ho₂, rfl⟩
        rw [hω] at this
        exact absurd this (by simp)
    refine measure_mono_null hsub (measure_union_null hS0 ?_)
    rw [measure_decomp 𝔽 E hdec hdis _ (fun F => measurableSet_run_none procs t F 0)]
    exact Finset.sum_eq_zero fun F hF => by rw [hN F hF, mul_zero]
  · -- expected time
    set g : Frame → (ℕ → Bool) → ℝ≥0∞ := fun F ω' => (outTime procs ω' t F 0 : ℝ≥0∞) with hg
    have hgm : ∀ F, Measurable (g F) := fun F => measurable_outTime procs t F 0
    set Y : (ℕ → Bool) → ℝ≥0∞ := fun ω =>
      ∑ F ∈ 𝔽, ∑' n, (E F n).indicator (fun ω => g F (coinShift n ω)) ω with hY
    have hYm : Measurable Y := Finset.measurable_sum _ fun F _ =>
      Measurable.tsum fun n => ((hgm F).comp (measurable_coinShift n)).indicator (hmE F n)
    have hpt : ∀ ω, (outTime procs ω (.seq s t) fr 0 : ℝ≥0∞) =
        (outTime procs ω s fr 0 : ℝ≥0∞) + Y ω := by
      intro ω
      rw [outTime_seq]
      rcases h1 : execRun procs ω s fr 0 with _ | o₁
      · have : (outTime procs ω s fr 0 : ℝ≥0∞) = ⊤ := by simp [outTime, h1]
        simp [this]
      · have hω : ω ∈ E o₁.fr o₁.pos := ⟨o₁, h1, rfl, rfl⟩
        have hYω : Y ω = g o₁.fr (coinShift o₁.pos ω) :=
          sum_indicator_eq 𝔽 E hdis g (hmem ω o₁ h1) hω
        simp [outTime, h1, hYω, hg]
    calc ∫⁻ ω, (outTime procs ω (.seq s t) fr 0 : ℝ≥0∞) ∂coinMeasure
        = ∫⁻ ω, ((outTime procs ω s fr 0 : ℝ≥0∞) + Y ω) ∂coinMeasure := by simp only [hpt]
      _ = (∫⁻ ω, (outTime procs ω s fr 0 : ℝ≥0∞) ∂coinMeasure) + ∫⁻ ω, Y ω ∂coinMeasure :=
          lintegral_add_right _ hYm
      _ ≤ Ts + d.lexpect Tt := by
        refine add_le_add hs.time_le ?_
        rw [hY, lintegral_decomp 𝔽 E hdec g hgm]
        simp only [hEunion, hprobF]
        rw [Dist.fiber_sum_eq d.atoms projf 𝔽 (fun F => ∫⁻ ω, g F ω ∂coinMeasure) h𝔽']
        unfold Dist.lexpect
        refine List.sum_le_sum fun x hx => ?_
        exact mul_le_mul' le_rfl (hTF x hx).time_le
  · -- space
    refine iSup_le fun ω => ?_
    refine (outSpace_seq_le procs ω s t fr).trans ?_
    have h0 : (outSpace procs ω s fr 0 : ℝ≥0∞) ≤ Ss :=
      (le_iSup (fun ω => (outSpace procs ω s fr 0 : ℝ≥0∞)) ω).trans hs.space_le
    rcases h1 : execRun procs ω s fr 0 with _ | o₁
    · have : (outSpace procs ω s fr 0 : ℝ≥0∞) = ⊤ := by simp [outSpace, h1]
      rw [this] at h0
      exact le_max_of_le_left h0
    · obtain ⟨x, hx, hxe⟩ := hrunF ω o₁ h1
      have h2 := (le_iSup (fun ω' => (outSpace procs ω' t (projf x.2) 0 : ℝ≥0∞))
        (coinShift o₁.pos ω)).trans (hTF x hx).space_le
      rw [hxe] at h2
      exact max_le_max h0 h2

/-- `seq` with a uniform time bound for the second statement: **derived** from
`lawSpec_seq_tight` (the average of a bound that holds on the support of a probability
distribution is below the bound). Statement unchanged from round 2. -/
theorem lawSpec_seq {procs : List Stmt} {s t : Stmt} {fr : Frame}
    {d : Dist α} {projf : α → Frame} {k : α → Dist β} {projt : Outcome → β}
    {Ts Tt Ss St : ℝ≥0∞}
    (hproj : FrameProj projt)
    (hs : LawSpec procs s fr (fun o => o.fr) (d.map projf) Ts Ss)
    (ht : ∀ a, d.Supp a → LawSpec procs t (projf a) projt (k a) Tt St) :
    LawSpec procs (.seq s t) fr projt (d.bind k) (Ts + Tt) (max Ss St) :=
  (lawSpec_seq_tight hproj hs ht).mono
    (add_le_add le_rfl (Dist.lexpect_le_of_le (Dist.valid_of_valid_map hs.valid) fun _ _ => le_rfl))
    le_rfl

/-- `ite` realizes the branch chosen by the (deterministic, coin-free) guard. -/
theorem lawSpec_ite {procs : List Stmt} {c : Expr} {s t : Stmt} {fr : Frame}
    {proj : Outcome → α} {d : Dist α} {T S : ℝ≥0∞} (hproj : FrameProj proj)
    (h : LawSpec procs (if evalE fr c ≠ 0 then s else t) fr proj d T S) :
    LawSpec procs (.ite c s t) fr proj d (fr.size + 1 + costE fr c + T) (max fr.size S) := by
  have hrun : ∀ ω, execRun procs ω (.ite c s t) fr 0 =
      (execRun procs ω (if evalE fr c ≠ 0 then s else t) fr 0).map
        fun o => ⟨o.fr, o.pos, (fr.size + 1 + costE fr c) + o.time, max fr.size o.space⟩ :=
    fun ω => execRun_map_of_fuel 0 _ fun f => by
      simp only [exec, Nat.add_zero]
      cases exec procs ω f (if evalE fr c ≠ 0 then s else t) fr 0 <;> simp
  have := h.of_map (fr' := fr) (s := .ite c s t) (fr.size + 1 + costE fr c) fr.size hrun
    (fun o => hproj _ _ rfl)
  simpa only [Nat.cast_add, Nat.cast_one] using this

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
  classical
  have hrun : ∀ ω, execRun procs ω (.call p args arrArgs rets arrRets) fr 0 =
      (execRun procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0).map
        fun o => ⟨retFrame fr o.fr rets arrRets, o.pos,
          fr.size + 1 + (calleeFrame fr args arrArgs).size + o.fr.size + o.time,
          max (fr.size + o.space) (retFrame fr o.fr rets arrRets).size⟩ :=
    fun ω => execRun_map_of_fuel 0 _ fun f => by
      simp only [exec, Nat.add_zero]
      rcases hh : exec procs ω f (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 with
        _ | o <;> simp only [calleeFrame, retFrame] at hh ⊢ <;> rw [hh] <;> rfl
  have hT : ∀ ω, outTime procs ω (.call p args arrArgs rets arrRets) fr 0 = ⊤ ↔
      outTime procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 = ⊤ := fun ω => by
    simp only [outTime, hrun ω]
    cases execRun procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 <;> simp
  refine ⟨Dist.valid_map _ hcallee.valid, fun P => ?_, ?_, ?_, ?_⟩
  · have := hcallee.prob_eq fun c => P (proj (retFrame fr c rets arrRets))
    rw [show (dc.map fun c => proj (retFrame fr c rets arrRets)).prob P =
      dc.prob fun c => P (proj (retFrame fr c rets arrRets)) by
        simp [Dist.prob, Function.comp_def], ← this]
    congr 1
    ext ω
    simp only [hrun ω, Set.mem_ofPred_eq]
    cases execRun procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 <;> simp
  · have := hcallee.halts_ae
    convert this using 2
    ext ω
    exact hT ω
  · -- time
    have hbad : coinMeasure {ω | ∃ o, execRun procs ω (procs.getD p .skip)
        (calleeFrame fr args arrArgs) 0 = some o ∧ ¬ o.fr.size ≤ Fo} = 0 := by
      rw [hcallee.prob_eq fun c : Frame => ¬ c.size ≤ Fo]
      have : dc.prob (fun c : Frame => ¬ c.size ≤ Fo) = 0 := by
        unfold Dist.prob Dist.expect
        refine List.sum_eq_zero fun a ha => ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        simp [hFo x hx]
      rw [this]; simp
    have hpt : ∀ᵐ ω ∂coinMeasure,
        (outTime procs ω (.call p args arrArgs rets arrRets) fr 0 : ℝ≥0∞) ≤
          ((fr.size + 1 + (calleeFrame fr args arrArgs).size + Fo : ℕ) : ℝ≥0∞) +
            (outTime procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 : ℝ≥0∞) := by
      have hae : ∀ᵐ ω ∂coinMeasure, ω ∉ {ω | ∃ o, execRun procs ω (procs.getD p .skip)
          (calleeFrame fr args arrArgs) 0 = some o ∧ ¬ o.fr.size ≤ Fo} :=
        measure_eq_zero_iff_ae_notMem.1 hbad
      filter_upwards [hae] with ω hω
      simp only [outTime, hrun ω]
      cases hh : execRun procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 with
      | none => simp
      | some o =>
        have hs : o.fr.size ≤ Fo := by
          by_contra hn
          exact hω ⟨o, hh, hn⟩
        simp only [Option.map_some, ENat.toENNReal_coe]
        rw [← Nat.cast_add]
        exact_mod_cast (by omega : fr.size + 1 + (calleeFrame fr args arrArgs).size + o.fr.size +
          o.time ≤ fr.size + 1 + (calleeFrame fr args arrArgs).size + Fo + o.time)
    calc ∫⁻ ω, (outTime procs ω (.call p args arrArgs rets arrRets) fr 0 : ℝ≥0∞) ∂coinMeasure
        ≤ ∫⁻ ω, (((fr.size + 1 + (calleeFrame fr args arrArgs).size + Fo : ℕ) : ℝ≥0∞) +
            (outTime procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 : ℝ≥0∞))
            ∂coinMeasure := lintegral_mono_ae hpt
      _ = ((fr.size + 1 + (calleeFrame fr args arrArgs).size + Fo : ℕ) : ℝ≥0∞) +
          ∫⁻ ω, (outTime procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 : ℝ≥0∞)
            ∂coinMeasure := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by
        push_cast
        calc _ ≤ ((fr.size : ℝ≥0∞) + 1 + (calleeFrame fr args arrArgs).size + Fo) + Tc :=
              add_le_add le_rfl hcallee.time_le
          _ = _ := rfl
  · -- space
    refine iSup_le fun ω => ?_
    simp only [outSpace, hrun ω]
    cases hh : execRun procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 with
    | none =>
      have h1 : (outSpace procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 : ℝ≥0∞)
          ≤ Sc := (le_iSup (fun ω => (outSpace procs ω (procs.getD p .skip)
            (calleeFrame fr args arrArgs) 0 : ℝ≥0∞)) ω).trans hcallee.space_le
      simp only [outSpace, hh] at h1
      simp only [Option.map_none, ENat.toENNReal_top]
      have : Sc = ⊤ := top_le_iff.1 (by simpa using h1)
      rw [this]; simp
    | some o =>
      have h1 : (o.space : ℝ≥0∞) ≤ Sc := by
        have := (le_iSup (fun ω => (outSpace procs ω (procs.getD p .skip)
          (calleeFrame fr args arrArgs) 0 : ℝ≥0∞)) ω).trans hcallee.space_le
        simp only [outSpace, hh, ENat.toENNReal_coe] at this
        exact this
      have h2 : (retFrame fr o.fr rets arrRets).size ≤ Fr := by
        obtain ⟨w, hw⟩ := hcallee.supp_of_run hh
        exact hFr _ hw
      simp only [Option.map_some, ENat.toENNReal_coe]
      rw [natCast_max]
      refine max_le_max ?_ (Nat.cast_le.2 h2)
      push_cast
      exact add_le_add le_rfl h1

/-! ### `while` rules

The law of a loop is the bounded iterate `Dist.iter step cont k` of the law `step` of its body,
on an abstract state type `σ` represented in frames by `repr : σ → Frame`. As in `spec_while`
(`Model/Hoare.lean`) the loop carries a frame invariant indexed by a counter variant:
`I k a` says "the state `a` is legal and the loop exits within `k` more iterations", so `I 0`
forces the guard to be false and the body takes `I (k+1)` (guard true) into `I k` on the whole
support of its law. This is what ties the guard to the law: the continuation predicate of the
iterate *is* the guard, `cont a := evalE (repr a) c ≠ 0`.

The expected-time clause is a potential (supermartingale) condition: any `V k a` with
`Tc ≤ V k a` on exit and `Tc + Tb a + E_{a' ∼ step a}[V k a'] ≤ V (k+1) a` on a step bounds the
expected time of the loop from `a`. Two instances are derived:
* `lawSpec_while_capped` — worst-case count, `V = k·(Tc + Tb) + Tc` (the `spec_while` bound);
* `lawSpec_while_wald` — Wald: if every iteration continues with probability `≤ 1 − q`, the
  expected time is `≤ Tc + (Tc + Tb)/q`, *independent of the cap `k`*.

The two round-2 rules `lawSpec_while_counted`/`lawSpec_while_wald` (which had no hypothesis tying
the guard `c` to `acc`/`cap` and were false as stated — e.g. for `c = const 0` the loop does
nothing, yet they claimed the capped-rejection law) are **replaced** by these. -/

/-- One unfolding of `while` when the guard is false: the loop exits immediately. -/
theorem lawSpec_while_exit {procs : List Stmt} {c : Expr} {body : Stmt} {fr : Frame}
    (h : evalE fr c = 0) :
    LawSpec procs (.while c body) fr (fun o => o.fr) (Dist.pure fr)
      ((fr.size + 1 + costE fr c : ℕ) : ℝ≥0∞) fr.size := by
  have := lawSpec_det (procs := procs) (s := .while c body) (fr := fr) (fun o => o.fr)
    (o₀ := ⟨fr, 0, fr.size + 1 + costE fr c, fr.size⟩) (f := 1) (fun ω => by simp [exec, h])
  exact this

/-- One unfolding of `while` when the guard is true: `while c body` runs as `body; while c body`,
charged the guard evaluation. (Pointwise in `ω` the two runs have the same final frame; the time
differs by the guard charge `fr.size + 1 + costE fr c` and the space is `max fr.size ·`.) -/
theorem lawSpec_while_step {procs : List Stmt} {c : Expr} {body : Stmt} {fr : Frame}
    {proj : Outcome → α} {d : Dist α} {T S : ℝ≥0∞} (hproj : FrameProj proj)
    (h : evalE fr c ≠ 0)
    (hseq : LawSpec procs (.seq body (.while c body)) fr proj d T S) :
    LawSpec procs (.while c body) fr proj d
      (((fr.size + 1 + costE fr c : ℕ) : ℝ≥0∞) + T) (max (fr.size : ℝ≥0∞) S) := by
  have hrun : ∀ ω, execRun procs ω (.while c body) fr 0 =
      (execRun procs ω (.seq body (.while c body)) fr 0).map
        fun o => ⟨o.fr, o.pos, (fr.size + 1 + costE fr c) + o.time, max fr.size o.space⟩ :=
    fun ω => execRun_map_of_fuel 1 _ fun f => by
      simp only [exec, h, ne_eq, not_false_eq_true, ↓reduceIte]
      cases exec procs ω f body fr 0 with
      | none => simp
      | some o₁ =>
        cases hh : exec procs ω f (.while c body) o₁.fr o₁.pos <;> simp [Nat.add_assoc]
  exact hseq.of_map (fr' := fr) (s := .while c body) (fr.size + 1 + costE fr c) fr.size hrun
    (fun o => hproj _ _ rfl)

/-- **The `while` rule** (frame invariant + counter variant; law = bounded iterate of the body's
law; expected time by a potential). Proved from `lawSpec_seq_tight` and the two unfoldings by
induction on the variant `k`, exactly like `spec_while`.

* `repr : σ → Frame` represents abstract loop states as frames (the whole frame is a function of
  the state, as in `lawSpec_seq`);
* `hstop`: `I 0` forces the guard to be false;
* `hbody`: from a state with `I (k+1)` and true guard, the body realizes `step a` (on frames:
  `(step a).map repr`) in expected time `Tb a`, and every atom of `step a` satisfies `I k`;
* `hcost`: guard evaluation costs `≤ Tc` and the frame fits in `S` on the invariant;
* `hV0`, `hV`: the potential `V` dominates the exit cost and is a supermartingale along a step.

Conclusion: from any `a` with `I k a`, the loop realizes `Dist.iter step guard k a` in expected
time `≤ V k a` and space `≤ S`. -/
theorem lawSpec_while {procs : List Stmt} {σ : Type} {c : Expr} {body : Stmt}
    (repr : σ → Frame) (step : σ → Dist σ) (I : ℕ → σ → Prop) (V : ℕ → σ → ℝ≥0∞)
    (Tb : σ → ℝ≥0∞) {Tc S : ℝ≥0∞}
    (hstop : ∀ a, I 0 a → evalE (repr a) c = 0)
    (hbody : ∀ k a, I (k + 1) a → evalE (repr a) c ≠ 0 →
      LawSpec procs body (repr a) (fun o => o.fr) ((step a).map repr) (Tb a) S ∧
        (step a).All (I k))
    (hcost : ∀ k a, I k a →
      (((repr a).size + 1 + costE (repr a) c : ℕ) : ℝ≥0∞) ≤ Tc ∧ ((repr a).size : ℝ≥0∞) ≤ S)
    (hV0 : ∀ k a, I k a → evalE (repr a) c = 0 → Tc ≤ V k a)
    (hV : ∀ k a, I (k + 1) a → evalE (repr a) c ≠ 0 →
      Tc + Tb a + (step a).lexpect (V k) ≤ V (k + 1) a) :
    ∀ k a, I k a → LawSpec procs (.while c body) (repr a) (fun o => o.fr)
      ((Dist.iter step (fun a => evalE (repr a) c ≠ 0) k a).map repr) (V k a) S := by
  have hexit : ∀ k a, I k a → evalE (repr a) c = 0 →
      LawSpec procs (.while c body) (repr a) (fun o => o.fr)
        ((Dist.iter step (fun a => evalE (repr a) c ≠ 0) k a).map repr) (V k a) S := by
    intro k a hI h0
    rw [Dist.iter_of_not_cont (by simpa using h0), Dist.map_pure]
    exact (lawSpec_while_exit h0).mono ((hcost k a hI).1.trans (hV0 k a hI h0)) (hcost k a hI).2
  intro k
  induction k with
  | zero => intro a hI; exact hexit 0 a hI (hstop a hI)
  | succ k ih =>
    intro a hI
    by_cases h0 : evalE (repr a) c = 0
    · exact hexit _ a hI h0
    · obtain ⟨hb, hall⟩ := hbody k a hI h0
      have hseq := lawSpec_seq_tight (k := fun a' =>
          (Dist.iter step (fun a => evalE (repr a) c ≠ 0) k a').map repr) frameProj_fr hb
        (fun a' ha' => ih a' (Dist.all_iff_supp.1 hall a' ha'))
      rw [Dist.iter_succ_of_cont (cont := fun a => evalE (repr a) c ≠ 0) h0, Dist.map_bind]
      refine (lawSpec_while_step frameProj_fr h0 hseq).mono ?_ ?_
      · calc (((repr a).size + 1 + costE (repr a) c : ℕ) : ℝ≥0∞) +
              (Tb a + (step a).lexpect (V k))
            ≤ Tc + (Tb a + (step a).lexpect (V k)) := add_le_add (hcost _ a hI).1 le_rfl
          _ = Tc + Tb a + (step a).lexpect (V k) := (add_assoc _ _ _).symm
          _ ≤ V (k + 1) a := hV k a hI h0
      · exact max_le (hcost _ a hI).2 (max_le le_rfl le_rfl)

/-- **`while`, worst-case iteration count** (the probabilistic `spec_while`): with a uniform body
time `Tb`, the loop from a state with variant `k` takes expected time `≤ k·(Tc + Tb) + Tc`, and
the law is the bounded iterate. Derived from `lawSpec_while` with the constant potential. -/
theorem lawSpec_while_capped {procs : List Stmt} {σ : Type} {c : Expr} {body : Stmt}
    (repr : σ → Frame) (step : σ → Dist σ) (I : ℕ → σ → Prop) {Tb Tc S : ℝ≥0∞}
    (hstop : ∀ a, I 0 a → evalE (repr a) c = 0)
    (hbody : ∀ k a, I (k + 1) a → evalE (repr a) c ≠ 0 →
      LawSpec procs body (repr a) (fun o => o.fr) ((step a).map repr) Tb S ∧
        (step a).All (I k))
    (hcost : ∀ k a, I k a →
      (((repr a).size + 1 + costE (repr a) c : ℕ) : ℝ≥0∞) ≤ Tc ∧ ((repr a).size : ℝ≥0∞) ≤ S) :
    ∀ k a, I k a → LawSpec procs (.while c body) (repr a) (fun o => o.fr)
      ((Dist.iter step (fun a => evalE (repr a) c ≠ 0) k a).map repr) (k * (Tc + Tb) + Tc) S := by
  refine lawSpec_while repr step I (fun k _ => k * (Tc + Tb) + Tc) (fun _ => Tb) hstop hbody hcost
    (fun k a _ _ => le_add_self) (fun k a hI h0 => ?_)
  have hv : (step a).Valid := Dist.valid_of_valid_map (hbody k a hI h0).1.valid
  rw [Dist.lexpect_const hv]
  push_cast
  exact le_of_eq (by ring)

/-- The partial geometric sum is at most `1/q`. -/
theorem geom_partial_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 - q) ^ j ≤ 1 / q := by
  rw [le_div_iff₀ hq0]
  have h := geom_sum_mul_neg (1 - q) k
  have h1 : (0 : ℝ) ≤ (1 - q) ^ k := pow_nonneg (by linarith) k
  have : (∑ j ∈ Finset.range k, (1 - q) ^ j) * q = 1 - (1 - q) ^ k := by
    rw [← h]; ring
  linarith

/-- **`while`, Wald clause** (random iteration count). If, from every state the loop can be in,
one iteration of the body ends in a state where the guard is still true with probability
`≤ 1 − q` (`q > 0`), then the expected time of the loop is `≤ Tc + (Tc + Tb)/q`, whatever the cap
`k`: the expected number of iterations is `≤ 1/q`. Derived from `lawSpec_while` with the potential
`V k a = Tc + 1_{guard a} · (Tc + Tb) · ∑_{j<k} (1−q)^j`. The law is the same bounded iterate. -/
theorem lawSpec_while_wald {procs : List Stmt} {σ : Type} {c : Expr} {body : Stmt}
    (repr : σ → Frame) (step : σ → Dist σ) (I : ℕ → σ → Prop) {Tb Tc S : ℝ≥0∞} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hstop : ∀ a, I 0 a → evalE (repr a) c = 0)
    (hbody : ∀ k a, I (k + 1) a → evalE (repr a) c ≠ 0 →
      LawSpec procs body (repr a) (fun o => o.fr) ((step a).map repr) Tb S ∧
        (step a).All (I k))
    (hcost : ∀ k a, I k a →
      (((repr a).size + 1 + costE (repr a) c : ℕ) : ℝ≥0∞) ≤ Tc ∧ ((repr a).size : ℝ≥0∞) ≤ S)
    (hexit : ∀ k a, I (k + 1) a → evalE (repr a) c ≠ 0 →
      (step a).prob (fun a' => evalE (repr a') c ≠ 0) ≤ 1 - q) :
    ∀ k a, I k a → LawSpec procs (.while c body) (repr a) (fun o => o.fr)
      ((Dist.iter step (fun a => evalE (repr a) c ≠ 0) k a).map repr)
      (Tc + (Tc + Tb) / ENNReal.ofReal q) S := by
  classical
  set g : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, (1 - q) ^ j with hg
  have hg0 : ∀ k, 0 ≤ g k := fun k =>
    Finset.sum_nonneg fun j _ => pow_nonneg (by linarith) j
  set V : ℕ → σ → ℝ≥0∞ := fun k a =>
    Tc + if evalE (repr a) c ≠ 0 then ENNReal.ofReal (g k) * (Tc + Tb) else 0 with hVdef
  have hmain := lawSpec_while repr step I V (fun _ => Tb) hstop hbody hcost
    (fun k a _ _ => le_self_add) (fun k a hI h0 => ?_)
  · intro k a hI
    refine (hmain k a hI).mono ?_ le_rfl
    simp only [hVdef]
    refine add_le_add le_rfl ?_
    split_ifs
    · rw [ENNReal.div_eq_inv_mul]
      refine mul_le_mul_left ?_ _
      rw [← ENNReal.ofReal_inv_of_pos hq0]
      exact ENNReal.ofReal_le_ofReal (by simpa using geom_partial_le hq0 hq1 k)
    · exact zero_le
  · have hv : (step a).Valid := Dist.valid_of_valid_map (hbody k a hI h0).1.valid
    have hp := hexit k a hI h0
    have hp0 : 0 ≤ (step a).prob (fun a' => evalE (repr a') c ≠ 0) := Dist.prob_nonneg hv.1 _
    simp only [hVdef]
    rw [Dist.lexpect_add_indicator hv, ite_eq_left h0]
    have hgk : g (k + 1) = 1 + (1 - q) * g k := by
      simp only [hg, Finset.sum_range_succ', pow_succ, pow_zero]
      rw [← Finset.sum_mul]; ring
    have hle : ENNReal.ofReal ((step a).prob fun a' => evalE (repr a') c ≠ 0) *
        (ENNReal.ofReal (g k) * (Tc + Tb)) ≤ ENNReal.ofReal ((1 - q) * g k) * (Tc + Tb) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hp0]
      exact mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hp (hg0 k))) _
    calc Tc + Tb + (Tc + ENNReal.ofReal ((step a).prob fun a' => evalE (repr a') c ≠ 0) *
            (ENNReal.ofReal (g k) * (Tc + Tb)))
        ≤ Tc + Tb + (Tc + ENNReal.ofReal ((1 - q) * g k) * (Tc + Tb)) :=
          add_le_add le_rfl (add_le_add le_rfl hle)
      _ = Tc + (ENNReal.ofReal 1 + ENNReal.ofReal ((1 - q) * g k)) * (Tc + Tb) := by
          rw [ENNReal.ofReal_one]; ring
      _ = Tc + ENNReal.ofReal (g (k + 1)) * (Tc + Tb) := by
          rw [hgk, ENNReal.ofReal_add zero_le_one (mul_nonneg (by linarith) (hg0 k))]

/-! ### Reading the program quantities off a `LawSpec` -/

variable {α : Type}

/-- The program-level run from a frame is the relabelled canonical run of its main statement. -/
theorem runFr_eq_map_execRun (p : Prog) (fr : Frame) (ω : ℕ → Bool) :
    p.runFr fr ω = (execRun p.procs ω (p.procs.getD p.main .skip) fr 0).map
      fun o => ⟨o.fr.getAr 0, o.time, o.space⟩ := by
  classical
  by_cases hH : HaltsAt p.procs ω (p.procs.getD p.main .skip) fr 0
  · obtain ⟨f, hf⟩ := hH
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hf
    have hf' : (p.runFuelFr fr ω f).isSome := by
      simp only [Prog.runFuelFr, ho, Option.map_some, Option.isSome_some]
    have hH' : p.HaltsFr fr ω := ⟨f, hf'⟩
    rw [execRun_eq_of_exec ho]
    unfold Prog.runFr
    rw [dite_eq_left hH']
    have hle := Nat.find_min' hH' hf'
    obtain ⟨o₀, ho₀⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hH')
    simp only [Prog.runFuelFr, Option.map_eq_some_iff] at ho₀
    obtain ⟨o₁, h₁, -⟩ := ho₀
    have := exec_mono p.procs ω _ h₁ hle
    rw [ho] at this
    obtain rfl := Option.some.inj this
    simp only [Prog.runFuelFr, h₁, Option.map_some]
  · have hH' : ¬ p.HaltsFr fr ω := fun ⟨f, hf⟩ => hH ⟨f, by simpa [Prog.runFuelFr] using hf⟩
    simp only [Prog.runFr, execRun, hH, hH', dite_false, Option.map_none]

/-- The halting-with-output-in-`S` probability of a program equals the `Dist` probability of the
corresponding event, when the program's run from `fr` has a `LawSpec` with `proj = output`. -/
theorem probFr_eq_of_lawSpec {p : Prog} {fr : Frame} {d : Dist (List ℤ)} {T S : ℝ≥0∞}
    (h : LawSpec p.procs (p.procs.getD p.main .skip) fr (fun o => o.fr.getAr 0) d T S)
    (A : Set (List ℤ)) :
    p.probFr fr A = ENNReal.ofReal (d.prob (· ∈ A)) := by
  unfold Prog.probFr
  have : {ω | ∃ r, p.runFr fr ω = some r ∧ r.out ∈ A} =
      {ω | ∃ o, execRun p.procs ω (p.procs.getD p.main .skip) fr 0 = some o ∧
        o.fr.getAr 0 ∈ A} := by
    ext ω
    simp only [Set.mem_ofPred_eq, runFr_eq_map_execRun]
    cases execRun p.procs ω (p.procs.getD p.main .skip) fr 0 <;> simp
  rw [this]
  exact h.prob_eq (· ∈ A)

/-- Expected time read off a `LawSpec`. -/
theorem expTimeFr_le_of_lawSpec {p : Prog} {fr : Frame} {d : Dist α} {proj : Outcome → α}
    {T S : ℝ≥0∞} (h : LawSpec p.procs (p.procs.getD p.main .skip) fr proj d T S) :
    p.expTimeFr fr ≤ T := by
  unfold Prog.expTimeFr
  have : ∀ ω, (p.timeFr fr ω : ℝ≥0∞) =
      (outTime p.procs ω (p.procs.getD p.main .skip) fr 0 : ℝ≥0∞) := fun ω => by
    simp only [Prog.timeFr, runFr_eq_map_execRun, outTime]
    cases execRun p.procs ω (p.procs.getD p.main .skip) fr 0 <;> simp
  simp only [this]
  exact h.time_le

/-- Worst-case space read off a `LawSpec`. -/
theorem worstSpaceFr_le_of_lawSpec {p : Prog} {fr : Frame} {d : Dist α} {proj : Outcome → α}
    {T S : ℝ≥0∞} (h : LawSpec p.procs (p.procs.getD p.main .skip) fr proj d T S) :
    (p.worstSpaceFr fr : ℝ≥0∞) ≤ S := by
  unfold Prog.worstSpaceFr
  rw [ENat.toENNReal_iSup]
  have : ∀ ω, (p.spaceFr fr ω : ℝ≥0∞) =
      (outSpace p.procs ω (p.procs.getD p.main .skip) fr 0 : ℝ≥0∞) := fun ω => by
    simp only [Prog.spaceFr, runFr_eq_map_execRun, outSpace]
    cases execRun p.procs ω (p.procs.getD p.main .skip) fr 0 <;> simp
  simp only [this]
  exact h.space_le

/-- Expectation transfer: the program's expected value of a bounded functional of the output
equals the `Dist` expectation. The quantitative form used to cash in `phase_success` etc. -/
theorem expect_eq_of_lawSpec {p : Prog} {fr : Frame} {d : Dist (List ℤ)} {T S : ℝ≥0∞}
    (h : LawSpec p.procs (p.procs.getD p.main .skip) fr (fun o => o.fr.getAr 0) d T S)
    (φ : List ℤ → ℝ) (hb : ∀ l, 0 ≤ φ l ∧ φ l ≤ 1) :
    (∫⁻ ω, ENNReal.ofReal (match p.runFr fr ω with | some r => φ r.out | none => 0) ∂coinMeasure)
      = ENNReal.ofReal (d.expect φ) := by
  classical
  have hd : d.Valid := h.valid
  have hL0 : ∀ x ∈ d.atoms, 0 ≤ x.1 := hd.1
  set main := p.procs.getD p.main .skip with hmain
  let 𝔸 : Finset (List ℤ) := (d.atoms.map Prod.snd).toFinset
  have h𝔸 : ∀ x ∈ d.atoms, x.2 ∈ 𝔸 := fun x hx => by
    simp only [𝔸, List.mem_toFinset, List.mem_map]
    exact ⟨x, hx, rfl⟩
  have hmem : ∀ ω o, execRun p.procs ω main fr 0 = some o → o.fr.getAr 0 ∈ 𝔸 := by
    intro ω o ho
    obtain ⟨w, hw⟩ := h.supp_of_run ho
    exact h𝔸 (w, o.fr.getAr 0) hw
  let E : List ℤ → Set (ℕ → Bool) := fun a =>
    {ω | ∃ o, execRun p.procs ω main fr 0 = some o ∧ o.fr.getAr 0 = a}
  have hmE : ∀ a, MeasurableSet (E a) := fun a => measurableSet_run _ _ _ _ _
  have hEmem : ∀ a ω, ω ∈ E a ↔ ∃ o, execRun p.procs ω main fr 0 = some o ∧ o.fr.getAr 0 = a :=
    fun _ _ => Iff.rfl
  have hpt : ∀ ω, ENNReal.ofReal (match p.runFr fr ω with | some r => φ r.out | none => 0) =
      ∑ a ∈ 𝔸, (E a).indicator (fun _ => ENNReal.ofReal (φ a)) ω := by
    intro ω
    rw [runFr_eq_map_execRun]
    rcases ho : execRun p.procs ω main fr 0 with _ | o
    · simp only [Option.map_none, ENNReal.ofReal_zero]
      refine (Finset.sum_eq_zero fun a _ => ?_).symm
      exact Set.indicator_of_notMem (fun hm => by
        obtain ⟨o, h1, _⟩ := (hEmem _ _).1 hm
        simp [ho] at h1) _
    · simp only [Option.map_some]
      rw [Finset.sum_eq_single (o.fr.getAr 0)]
      · exact (Set.indicator_of_mem (s := E (o.fr.getAr 0))
          (f := fun _ => ENNReal.ofReal (φ (o.fr.getAr 0))) ((hEmem _ _).2 ⟨o, ho, rfl⟩)).symm
      · intro a _ hne
        exact Set.indicator_of_notMem (fun hm => by
          obtain ⟨o', h1, h2⟩ := (hEmem _ _).1 hm
          rw [ho] at h1; obtain rfl := Option.some.inj h1; exact hne h2.symm) _
      · intro hn; exact absurd (hmem ω o ho) hn
  simp only [hpt]
  rw [lintegral_finsetSum _ fun a _ => measurable_const.indicator (hmE a)]
  have hE : ∀ a, coinMeasure (E a) = ENNReal.ofReal (d.prob (fun x => x = a)) := fun a =>
    h.prob_eq (fun x => x = a)
  have hterm : ∀ a, ∫⁻ ω, (E a).indicator (fun _ => ENNReal.ofReal (φ a)) ω ∂coinMeasure =
      (d.atoms.map fun x => if x.2 = a then ENNReal.ofReal x.1 else 0).sum *
        ENNReal.ofReal (φ a) := by
    intro a
    rw [lintegral_indicator_const (hmE a), hE, mul_comm]
    congr 1
    have := Dist.ofReal_prob_map_eq d hL0 (fun a => a) a
    rwa [Dist.map_id'] at this
  simp only [hterm]
  rw [Dist.fiber_sum_eq d.atoms (fun a => a) 𝔸 (fun a => ENNReal.ofReal (φ a)) h𝔸,
    Dist.ofReal_expect_eq d hL0 φ (fun x _ => (hb x.2).1)]

/-! ### A toy instance: a capped rejection sampler

`n := cap; while n ≠ 0 do { b ← coin; if b then n := 0 else n := n − 1 }` — flip a fair coin
until it shows heads, at most `cap` times. Scalar `0` holds the last coin `b`, scalar `1` the
remaining budget `n` (set to `0` on acceptance, so the guard is just `n ≠ 0`).

This is the usability check of the `while` rules: the instance is *proved* from the rules
(`lawSpec_coin_fr`, `lawSpec_ite`, `lawSpec_det`, `lawSpec_seq`, `lawSpec_while_capped`,
`lawSpec_while_wald`), with explicit time and space bounds. The loop's law is the bounded iterate
of the one-step law `Toy.step`; `Toy.fail_prob` evaluates it (`Pr[no heads] = 2^{-cap}`), and
`Toy.lawSpec_loop_wald` gives the cap-independent expected time. -/

namespace Toy

/-- The body: draw `b`; on heads clear the budget, otherwise decrement it. -/
def body : Stmt :=
  .seq (.coin 0)
    (.ite (.var 0) (.assign 1 (.const 0)) (.assign 1 (.sub (.var 1) (.const 1))))

/-- The loop. -/
def loop : Stmt := .while (.var 1) body

/-- Abstract state `(b, n)`: last coin and remaining budget. -/
def repr (a : Bool × ℕ) : Frame := ⟨[if a.1 then 1 else 0, (a.2 : ℤ)], []⟩

/-- One iteration on abstract states. -/
noncomputable def step (a : Bool × ℕ) : Dist (Bool × ℕ) :=
  (Dist.bernoulli (1 / 2)).bind fun b => Dist.pure (b, if b then 0 else a.2 - 1)

/-- The law of the loop from `(false, cap)`: the bounded iterate of `step` under the guard. -/
noncomputable def law (cap : ℕ) : Dist (Bool × ℕ) :=
  Dist.iter step (fun a => evalE (repr a) (.var 1) ≠ 0) cap (false, cap)

theorem guard_eq (a : Bool × ℕ) : evalE (repr a) (.var 1) = (a.2 : ℤ) := rfl

theorem size_two (b m : ℤ) : (⟨[b, m], []⟩ : Frame).size = bitlen b + bitlen m + 3 := by
  simp [Frame.size, Frame.listSize]; omega

theorem bitlen_bit (b : Bool) : bitlen (if b then 1 else 0) ≤ 1 := by
  cases b <;> simp [bitlen]

theorem bitlen_natCast_le {n cap : ℕ} (h : n ≤ cap) : bitlen (n : ℤ) ≤ Nat.size cap := by
  simpa [bitlen] using Nat.size_le_size h

/-- The body from `(b, n)` with `1 ≤ n ≤ cap` realizes `step`, in time `≤ 5·W + 22` and space
`≤ W + 4`, `W = Nat.size cap`. -/
theorem lawSpec_body (procs : List Stmt) {cap : ℕ} (a : Bool × ℕ) (h1 : 1 ≤ a.2)
    (hcap : a.2 ≤ cap) :
    LawSpec procs body (repr a) (fun o => o.fr) ((step a).map repr)
      ((5 * Nat.size cap + 22 : ℕ) : ℝ≥0∞) ((Nat.size cap + 4 : ℕ) : ℝ≥0∞) := by
  obtain ⟨b, n⟩ := a
  simp only at h1 hcap
  have hn := bitlen_natCast_le hcap
  have hn' : bitlen ((n : ℤ) - 1) ≤ Nat.size cap := by
    have : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
    rw [this]; exact bitlen_natCast_le (by omega)
  have hb := bitlen_bit b
  -- the frame after the coin
  have hset : ∀ b' : Bool, (repr (b, n)).setSc 0 (if b' then 1 else 0) = repr (b', n) := by
    intro b'; cases b <;> cases b' <;> rfl
  have hs := lawSpec_coin_fr procs 0 (repr (b, n))
  simp only [hset] at hs
  -- the branch
  have ht : ∀ b' : Bool, LawSpec procs
      (.ite (.var 0) (.assign 1 (.const 0)) (.assign 1 (.sub (.var 1) (.const 1))))
      (repr (b', n)) (fun o => o.fr) (Dist.pure (repr (b', if b' then 0 else n - 1)))
      ((4 * Nat.size cap + 17 : ℕ) : ℝ≥0∞) ((Nat.size cap + 4 : ℕ) : ℝ≥0∞) := by
    intro b'
    cases b'
    · -- tails: `n := n - 1`
      have hd := lawSpec_det (procs := procs) (s := .assign 1 (.sub (.var 1) (.const 1)))
        (fr := repr (false, n)) (fun o => o.fr) (f := 1) (fun ω => rfl)
      have hi := lawSpec_ite (c := .var 0) (s := .assign 1 (.const 0)) (hproj := frameProj_fr)
        (t := .assign 1 (.sub (.var 1) (.const 1))) (fr := repr (false, n))
        (show LawSpec procs (if evalE (repr (false, n)) (.var 0) ≠ 0 then _ else _) _ _ _ _ _
          from hd)
      have hfr : (repr (false, n)).setSc 1 (evalE (repr (false, n)) (.sub (.var 1) (.const 1))) =
          repr (false, n - 1) := by
        show (⟨[0, (n : ℤ) - 1], []⟩ : Frame) = ⟨[0, ((n - 1 : ℕ) : ℤ)], []⟩
        congr 2; simp; omega
      have b0 : bitlen (0 : ℤ) = 0 := rfl
      have hsz1 : (repr (false, n)).size = bitlen (0 : ℤ) + bitlen (n : ℤ) + 3 := size_two 0 n
      have hsz2 : (repr (false, n - 1)).size = bitlen (0 : ℤ) + bitlen ((n - 1 : ℕ) : ℤ) + 3 :=
        size_two 0 _
      have hn2 : bitlen ((n - 1 : ℕ) : ℤ) ≤ Nat.size cap := bitlen_natCast_le (by omega)
      refine (hfr ▸ hi).mono ?_ ?_
      · have : (repr (false, n)).size + 1 + costE (repr (false, n)) (.var 0) +
            ((repr (false, n)).size + 1 +
              costE (repr (false, n)) (.sub (.var 1) (.const 1))) ≤ 4 * Nat.size cap + 17 := by
          have e1 : costE (repr (false, n)) (.var 0) = 1 := by
            simp [costE, repr, Frame.getSc, bitlen]
          have e2 : costE (repr (false, n)) (.sub (.var 1) (.const 1)) =
              bitlen (n : ℤ) + 1 + 2 + max (bitlen (n : ℤ)) 1 + 1 := by
            simp [costE, evalE, repr, Frame.getSc, bitlen]
          rw [e1, e2, hsz1]
          have : max (bitlen (n : ℤ)) 1 ≤ Nat.size cap + 1 := max_le (by omega) (by omega)
          omega
        exact_mod_cast this
      · have hA : (repr (false, n)).size ≤ Nat.size cap + 4 := by rw [hsz1]; omega
        have hB : (repr (false, n - 1)).size ≤ Nat.size cap + 4 := by rw [hsz2]; omega
        exact max_le (Nat.cast_le.2 hA) (Nat.cast_le.2 (max_le hA hB))
    · -- heads: `n := 0`
      have hd := lawSpec_det (procs := procs) (s := .assign 1 (.const 0))
        (fr := repr (true, n)) (fun o => o.fr) (f := 1) (fun ω => rfl)
      have hi := lawSpec_ite (c := .var 0) (s := .assign 1 (.const 0)) (hproj := frameProj_fr)
        (t := .assign 1 (.sub (.var 1) (.const 1))) (fr := repr (true, n))
        (show LawSpec procs (if evalE (repr (true, n)) (.var 0) ≠ 0 then _ else _) _ _ _ _ _
          from hd)
      have b1 : bitlen (1 : ℤ) = 1 := by decide
      have b0 : bitlen (0 : ℤ) = 0 := rfl
      have hsz1 : (repr (true, n)).size = bitlen (1 : ℤ) + bitlen (n : ℤ) + 3 := size_two 1 n
      have hsz2 : ((repr (true, n)).setSc 1 (evalE (repr (true, n)) (.const 0))).size =
          bitlen (1 : ℤ) + bitlen (0 : ℤ) + 3 := size_two 1 0
      refine hi.mono ?_ ?_
      · have : (repr (true, n)).size + 1 + costE (repr (true, n)) (.var 0) +
            ((repr (true, n)).size + 1 + costE (repr (true, n)) (.const 0)) ≤
            4 * Nat.size cap + 17 := by
          have e1 : costE (repr (true, n)) (.var 0) = 2 := by
            simp [costE, repr, Frame.getSc, bitlen]
          have e2 : costE (repr (true, n)) (.const 0) = 1 := by simp [costE, bitlen]
          rw [e1, e2, hsz1]; omega
        exact_mod_cast this
      · have hA : (repr (true, n)).size ≤ Nat.size cap + 4 := by rw [hsz1]; omega
        have hB : ((repr (true, n)).setSc 1 (evalE (repr (true, n)) (.const 0))).size ≤
            Nat.size cap + 4 := by rw [hsz2]; omega
        exact max_le (Nat.cast_le.2 hA) (Nat.cast_le.2 (max_le hA hB))
  have hseq := lawSpec_seq frameProj_fr (d := Dist.bernoulli (1 / 2))
    (projf := fun b' => repr (b', n))
    (k := fun b' => Dist.pure (repr (b', if b' then 0 else n - 1))) hs (fun b' _ => ht b')
  have hlaw : (step (b, n)).map repr =
      (Dist.bernoulli (1 / 2)).bind fun b' => Dist.pure (repr (b', if b' then 0 else n - 1)) := by
    simp [step, Dist.map_bind]
  rw [hlaw]
  refine hseq.mono ?_ ?_
  · have hsz : (repr (b, n)).size = bitlen (if b then (1 : ℤ) else 0) + bitlen (n : ℤ) + 3 :=
      size_two _ _
    have : (repr (b, n)).size + 1 + (4 * Nat.size cap + 17) ≤ 5 * Nat.size cap + 22 := by
      rw [hsz]; omega
    exact_mod_cast this
  · have hsz : (repr (b, n)).size = bitlen (if b then (1 : ℤ) else 0) + bitlen (n : ℤ) + 3 :=
      size_two _ _
    have b1 : bitlen (1 : ℤ) = 1 := by decide
    have hsz' : ((repr (b, n)).setSc 0 1).size = bitlen (1 : ℤ) + bitlen (n : ℤ) + 3 := by
      have : (repr (b, n)).setSc 0 1 = ⟨[1, (n : ℤ)], []⟩ := by cases b <;> rfl
      rw [this]; exact size_two 1 n
    have hA : (repr (b, n)).size ≤ Nat.size cap + 4 := by rw [hsz]; omega
    have hB : ((repr (b, n)).setSc 0 1).size ≤ Nat.size cap + 4 := by rw [hsz']; omega
    exact max_le (max_le (Nat.cast_le.2 hA) (Nat.cast_le.2 hB)) le_rfl

/-- The loop invariant with variant `k`: the budget is `≤ k` (and `≤ cap`). -/
def Inv (cap k : ℕ) (a : Bool × ℕ) : Prop := a.2 ≤ k ∧ a.2 ≤ cap

theorem hstop (cap : ℕ) (a : Bool × ℕ) (h : Inv cap 0 a) : evalE (repr a) (.var 1) = 0 := by
  rw [guard_eq]; have := h.1; omega

theorem hbody (procs : List Stmt) (cap k : ℕ) (a : Bool × ℕ) (h : Inv cap (k + 1) a)
    (hg : evalE (repr a) (.var 1) ≠ 0) :
    LawSpec procs body (repr a) (fun o => o.fr) ((step a).map repr)
        ((5 * Nat.size cap + 22 : ℕ) : ℝ≥0∞) ((Nat.size cap + 4 : ℕ) : ℝ≥0∞) ∧
      (step a).All (Inv cap k) := by
  rw [guard_eq] at hg
  have h1 : 1 ≤ a.2 := by omega
  refine ⟨lawSpec_body procs a h1 h.2, ?_⟩
  intro x hx
  simp only [step, Dist.bind, Dist.pure, Dist.bernoulli, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨hk, hc⟩ := h
  rcases hx with rfl | rfl
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp; omega, by simp; omega⟩

theorem hcost (cap k : ℕ) (a : Bool × ℕ) (h : Inv cap k a) :
    (((repr a).size + 1 + costE (repr a) (.var 1) : ℕ) : ℝ≥0∞) ≤
        ((2 * Nat.size cap + 6 : ℕ) : ℝ≥0∞) ∧
      ((repr a).size : ℝ≥0∞) ≤ ((Nat.size cap + 4 : ℕ) : ℝ≥0∞) := by
  obtain ⟨b, n⟩ := a
  have hn := bitlen_natCast_le h.2
  have hb := bitlen_bit b
  have hsz : (repr (b, n)).size = bitlen (if b then (1 : ℤ) else 0) + bitlen (n : ℤ) + 3 :=
    size_two _ _
  have e : costE (repr (b, n)) (.var 1) = bitlen (n : ℤ) + 1 := rfl
  constructor
  · have : (repr (b, n)).size + 1 + costE (repr (b, n)) (.var 1) ≤ 2 * Nat.size cap + 6 := by
      rw [hsz, e]; simp only at hn; omega
    exact_mod_cast this
  · have : (repr (b, n)).size ≤ Nat.size cap + 4 := by rw [hsz]; simp only at hn; omega
    exact_mod_cast this

/-- **The toy loop meets its law, worst-case count.** From `(false, cap)` the loop realizes
`Toy.law cap` (on frames), in expected time `≤ cap·((2W+6) + (5W+22)) + (2W+6)` and space
`≤ W + 4`, `W = Nat.size cap`; in particular it halts on every coin sequence. -/
theorem lawSpec_loop (procs : List Stmt) (cap : ℕ) :
    LawSpec procs loop (repr (false, cap)) (fun o => o.fr) ((law cap).map repr)
      (cap * (((2 * Nat.size cap + 6 : ℕ) : ℝ≥0∞) + ((5 * Nat.size cap + 22 : ℕ) : ℝ≥0∞)) +
        ((2 * Nat.size cap + 6 : ℕ) : ℝ≥0∞))
      ((Nat.size cap + 4 : ℕ) : ℝ≥0∞) :=
  lawSpec_while_capped repr step (Inv cap) (hstop cap) (hbody procs cap) (hcost cap) cap
    (false, cap) ⟨le_rfl, le_rfl⟩

/-- **The toy loop, Wald clause.** Each iteration leaves the guard true with probability `≤ 1/2`,
so the expected time is `≤ (2W+6) + 2·((2W+6) + (5W+22))`: polylogarithmic in `cap` instead of
linear. Same law. -/
theorem lawSpec_loop_wald (procs : List Stmt) (cap : ℕ) :
    LawSpec procs loop (repr (false, cap)) (fun o => o.fr) ((law cap).map repr)
      (((2 * Nat.size cap + 6 : ℕ) : ℝ≥0∞) +
        (((2 * Nat.size cap + 6 : ℕ) : ℝ≥0∞) + ((5 * Nat.size cap + 22 : ℕ) : ℝ≥0∞)) /
          ENNReal.ofReal (1 / 2))
      ((Nat.size cap + 4 : ℕ) : ℝ≥0∞) := by
  refine lawSpec_while_wald repr step (Inv cap) (q := 1 / 2) (by norm_num) (by norm_num)
    (hstop cap) (hbody procs cap) (hcost cap) (fun k a _ _ => ?_) cap (false, cap)
    ⟨le_rfl, le_rfl⟩
  classical
  simp only [guard_eq, Dist.prob, Dist.expect, step, Dist.bind, Dist.pure, Dist.bernoulli,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
    List.cons_append, List.nil_append, List.sum_cons, List.sum_nil]
  split_ifs <;> norm_num at *

/-- The law, evaluated: started with budget `n ≤ k` the loop ends without heads with probability
`2^{-n}` (for `n ≥ 1`; with `n = 0` the loop does not run and the state is unchanged). -/
theorem fail_prob (k : ℕ) : ∀ n, 1 ≤ n → n ≤ k → ∀ b,
    (Dist.iter step (fun a => evalE (repr a) (.var 1) ≠ 0) k (b, n)).prob (fun a => a.1 = false) =
      (1 / 2 : ℝ) ^ n := by
  classical
  induction k with
  | zero => intro n h1 h0; omega
  | succ k ih =>
    intro n h1 hk b
    have hg : evalE (repr (b, n)) (.var 1) ≠ 0 := by rw [guard_eq]; simp; omega
    rw [Dist.iter_succ_of_cont (cont := fun a => evalE (repr a) (.var 1) ≠ 0) hg]
    have hbind : ((step (b, n)).bind
          (Dist.iter step (fun a => evalE (repr a) (.var 1) ≠ 0) k)).prob (fun a => a.1 = false) =
        (step (b, n)).expect fun a =>
          (Dist.iter step (fun a => evalE (repr a) (.var 1) ≠ 0) k a).prob (fun a => a.1 = false) :=
      Dist.expect_bind _ _ _
    have hT : (Dist.iter step (fun a => evalE (repr a) (.var 1) ≠ 0) k (true, 0)).prob
        (fun a => a.1 = false) = 0 := by
      rw [Dist.iter_of_not_cont (by simp [guard_eq]) k]; simp [Dist.prob]
    have hF : (Dist.iter step (fun a => evalE (repr a) (.var 1) ≠ 0) k (false, n - 1)).prob
        (fun a => a.1 = false) = (1 / 2 : ℝ) ^ (n - 1) := by
      by_cases hn : n = 1
      · subst hn
        rw [Dist.iter_of_not_cont (by simp [guard_eq]) k]; simp [Dist.prob]
      · exact ih (n - 1) (by omega) (by omega) false
    rw [hbind, show step (b, n) = (Dist.bernoulli (1 / 2)).bind fun b' =>
      Dist.pure (b', if b' then 0 else n - 1) from rfl, Dist.expect_bind]
    simp only [Dist.expect_pure]
    simp only [Dist.expect, Dist.bernoulli, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, ↓reduceIte, Bool.false_eq_true, hT, hF]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; ring

/-- The capped sampler started from `(false, cap)`, `cap ≥ 1`, fails with probability `2^{-cap}`. -/
theorem law_fail_prob {cap : ℕ} (h : 1 ≤ cap) :
    (law cap).prob (fun a => a.1 = false) = (1 / 2 : ℝ) ^ cap :=
  fail_prob cap cap h le_rfl false

end Toy

end IntegerFactorization.Model
