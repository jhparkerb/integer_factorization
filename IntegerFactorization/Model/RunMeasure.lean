import IntegerFactorization.Model.Compile.ExecFacts
import IntegerFactorization.Model.Compile.Resample

/-!
# Canonical runs and their measure theory

The canonical (least-fuel) outcome `execRun` of a statement, the coin shift, and the
measure-theoretic facts about runs that the `LawSpec` bridge (`Model/ProbHoare.lean`) needs:
a run event decided by a bounded coin prefix is measurable, a finite prefix event is independent
of the shifted tail, and `exec` commutes with dropping a coin prefix.
-/

namespace IntegerFactorization.Model

open MeasureTheory
open scoped ENNReal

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

/-- The canonical run is the fuel-indexed run at any sufficient fuel. -/
theorem execRun_eq_of_exec {procs : List Stmt} {ω : ℕ → Bool} {s : Stmt} {fr : Frame} {pos f : ℕ}
    {o : Outcome} (h : exec procs ω f s fr pos = some o) : execRun procs ω s fr pos = some o := by
  classical
  have hH : HaltsAt procs ω s fr pos := ⟨f, by simp [h]⟩
  unfold execRun
  rw [dite_eq_left hH]
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hH)
  have hle : Nat.find hH ≤ f := Nat.find_min' hH (by simp [h])
  have := exec_mono procs ω _ ho' hle
  rw [h] at this
  rw [ho', Option.some.inj this]

/-- The canonical run depends only on the fuel-indexed runs. -/
theorem execRun_congr_fuel {procs procs' : List Stmt} {s s' : Stmt} {fr fr' : Frame}
    {ω : ℕ → Bool} {pos : ℕ}
    (hf : ∀ f, exec procs' ω f s' fr' pos = exec procs ω f s fr pos) :
    execRun procs' ω s' fr' pos = execRun procs ω s fr pos := by
  classical
  by_cases hH : HaltsAt procs ω s fr pos
  · obtain ⟨f, hf1⟩ := hH
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hf1
    rw [execRun_eq_of_exec ho, execRun_eq_of_exec (f := f) (by rw [hf]; exact ho)]
  · have hH' : ¬ HaltsAt procs' ω s' fr' pos := fun ⟨f, h⟩ => hH ⟨f, by rwa [hf] at h⟩
    simp only [execRun, hH, hH', dite_false]

/-! ### Dropping a coin prefix -/

/-- `exec` commutes with dropping a coin prefix: starting at coin index `pos + n` on `ω` is
starting at `pos` on `coinShift n ω`, up to the shift of the final coin index. -/
theorem exec_shift (procs : List Stmt) (ω : ℕ → Bool) (n : ℕ) :
    ∀ (f : ℕ) (s : Stmt) (fr : Frame) (pos : ℕ),
      exec procs ω f s fr (pos + n) =
        (exec procs (coinShift n ω) f s fr pos).map fun o => { o with pos := o.pos + n } := by
  intro f
  induction f with
  | zero => intro s fr pos; simp [exec]
  | succ f ih =>
    intro s fr pos
    cases s with
    | seq s t =>
      simp only [exec, ih]
      rcases h1 : exec procs (coinShift n ω) f s fr pos with _ | o₁
      · simp
      · rcases h2 : exec procs (coinShift n ω) f t o₁.fr o₁.pos with _ | o₂ <;> simp [ih, h2]
    | ite c s t =>
      simp only [exec, ih]
      cases exec procs (coinShift n ω) f (if evalE fr c ≠ 0 then s else t) fr pos <;> simp
    | «while» c body =>
      simp only [exec]
      by_cases h : evalE fr c ≠ 0
      · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, ih]
        rcases h1 : exec procs (coinShift n ω) f body fr pos with _ | o₁
        · simp
        · rcases h2 : exec procs (coinShift n ω) f (.while c body) o₁.fr o₁.pos with _ | o₂ <;>
            simp [ih, h2]
      · simp [h]
    | call p args arrArgs rets arrRets =>
      simp only [exec, ih]
      cases exec procs (coinShift n ω) f (procs.getD p .skip)
        ⟨args.map fr.getSc, arrArgs.map fr.getAr⟩ pos <;> simp
    | coin x =>
      have : pos + n + 1 = pos + 1 + n := by omega
      simp [exec, coinShift, this]
      exact ⟨rfl, rfl⟩
    | _ => simp [exec]

/-! ### The canonical run of a sequence -/

/-- A canonical outcome is the outcome at some fuel. -/
theorem exists_exec_of_execRun {procs : List Stmt} {ω : ℕ → Bool} {s : Stmt} {fr : Frame}
    {pos : ℕ} {o : Outcome} (h : execRun procs ω s fr pos = some o) :
    ∃ f, exec procs ω f s fr pos = some o := by
  classical
  unfold execRun at h
  split_ifs at h with hh
  exact ⟨Nat.find hh, h⟩

/-- **The canonical run of `s; t`**: run `s`, then run `t` on the coins after those `s` read. -/
theorem execRun_seq_eq_some (procs : List Stmt) (ω : ℕ → Bool) (s t : Stmt) (fr : Frame)
    (o : Outcome) :
    execRun procs ω (.seq s t) fr 0 = some o ↔
      ∃ o₁ o₂, execRun procs ω s fr 0 = some o₁ ∧
        execRun procs (coinShift o₁.pos ω) t o₁.fr 0 = some o₂ ∧
        o = ⟨o₂.fr, o₂.pos + o₁.pos, o₁.time + o₂.time, max o₁.space o₂.space⟩ := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_exec_of_execRun h
    cases f with
    | zero => simp [exec] at hf
    | succ f =>
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Option.pure_def] at hf
      obtain ⟨o₁, h₁, o₂, h₂, rfl⟩ := hf
      have h₂' := exec_shift procs ω o₁.pos f t o₁.fr 0
      rw [Nat.zero_add, h₂] at h₂'
      obtain ⟨o₂', h₂'', rfl⟩ := Option.map_eq_some_iff.1 h₂'.symm
      exact ⟨o₁, o₂', execRun_eq_of_exec h₁, execRun_eq_of_exec h₂'', rfl⟩
  · rintro ⟨o₁, o₂, h₁, h₂, rfl⟩
    obtain ⟨f₁, hf₁⟩ := exists_exec_of_execRun h₁
    obtain ⟨f₂, hf₂⟩ := exists_exec_of_execRun h₂
    have e1 := exec_mono procs ω f₁ hf₁ (le_max_left f₁ f₂)
    have e2 : exec procs ω (max f₁ f₂) t o₁.fr o₁.pos =
        some { o₂ with pos := o₂.pos + o₁.pos } := by
      have := exec_shift procs ω o₁.pos (max f₁ f₂) t o₁.fr 0
      rw [Nat.zero_add] at this
      rw [this, exec_mono procs _ f₂ hf₂ (le_max_right f₁ f₂)]
      rfl
    refine execRun_eq_of_exec (f := max f₁ f₂ + 1) ?_
    simp [exec, e1, e2]

/-- The cast `ℕ → ℝ≥0∞` commutes with `max`. -/
theorem natCast_max (a b : ℕ) : ((max a b : ℕ) : ℝ≥0∞) = max (a : ℝ≥0∞) (b : ℝ≥0∞) :=
  Monotone.map_max Nat.mono_cast

/-! ### Measurability of run events -/

theorem measurable_coinShift (n : ℕ) : Measurable (coinShift n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- A fuel-`f` run event is decided by the first `pos + 2 ^ f` coins, hence measurable. -/
theorem measurableSet_exec (procs : List Stmt) (f : ℕ) (s : Stmt) (fr : Frame) (pos : ℕ)
    (Q : Outcome → Prop) :
    MeasurableSet {ω : ℕ → Bool | ∃ o, exec procs ω f s fr pos = some o ∧ Q o} := by
  refine measurableSet_of_prefix _ (pos + 2 ^ f) fun ω ω' h => ?_
  have key : ∀ ω ω' : ℕ → Bool, (∀ i < pos + 2 ^ f, ω i = ω' i) →
      (∃ o, exec procs ω f s fr pos = some o ∧ Q o) →
      ∃ o, exec procs ω' f s fr pos = some o ∧ Q o := by
    rintro ω ω' h ⟨o, ho, hq⟩
    refine ⟨o, exec_congr ho fun i _ hlt => (h i ?_).symm, hq⟩
    have := exec_pos_lt ho
    omega
  exact ⟨key ω ω' h, key ω' ω fun i hi => (h i hi).symm⟩

/-- Run events are measurable. -/
theorem measurableSet_run (procs : List Stmt) (s : Stmt) (fr : Frame) (pos : ℕ)
    (Q : Outcome → Prop) :
    MeasurableSet {ω : ℕ → Bool | ∃ o, execRun procs ω s fr pos = some o ∧ Q o} := by
  have : {ω : ℕ → Bool | ∃ o, execRun procs ω s fr pos = some o ∧ Q o} =
      ⋃ f, {ω : ℕ → Bool | ∃ o, exec procs ω f s fr pos = some o ∧ Q o} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨o, h, hq⟩
      obtain ⟨f, hf⟩ := exists_exec_of_execRun h
      exact ⟨f, o, hf, hq⟩
    · rintro ⟨f, o, hf, hq⟩
      exact ⟨o, execRun_eq_of_exec hf, hq⟩
  rw [this]
  exact MeasurableSet.iUnion fun f => measurableSet_exec procs f s fr pos Q

/-! ### Independence of a prefix event and the shifted tail -/

/-- A cylinder of the first `n` coins is independent of any event of the coins from `m ≥ n` on. -/
theorem measure_cyl_inter_shift (m : ℕ) (G : Set (ℕ → Bool)) :
    ∀ (n : ℕ), n ≤ m → ∀ b : Fin n → Bool,
      coinMeasure ({ω | ∀ j : Fin n, ω j = b j} ∩ coinShift m ⁻¹' G) =
        (1 / 2 : ℝ≥0∞) ^ n * coinMeasure (coinShift m ⁻¹' G) := by
  intro n
  induction n with
  | zero => intro _ b; simp
  | succ n ih =>
    intro hnm b
    have hset : {ω : ℕ → Bool | ∀ j : Fin (n + 1), ω j = b j} ∩ coinShift m ⁻¹' G =
        ({ω | ∀ j : Fin n, ω j = b j.castSucc} ∩ coinShift m ⁻¹' G) ∩
          {ω | ω n = b (Fin.last n)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ']
      simp only [Fin.val_castSucc, Fin.val_last]
      tauto
    have hE : ∀ ω : ℕ → Bool, ω ∈ ({ω | ∀ j : Fin n, ω j = b j.castSucc} ∩ coinShift m ⁻¹' G) ↔
        Function.update ω n (!ω n) ∈
          ({ω | ∀ j : Fin n, ω j = b j.castSucc} ∩ coinShift m ⁻¹' G) := by
      intro ω
      have h1 : ∀ j : Fin n, Function.update ω n (!ω n) j = ω j := fun j =>
        Function.update_of_ne (Nat.ne_of_lt j.2) _ _
      have h2 : coinShift m (Function.update ω n (!ω n)) = coinShift m ω := by
        funext k
        simp only [coinShift]
        exact Function.update_of_ne (by omega) _ _
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, h1, h2]
    rw [hset, coinMeasure_inter_coord _ n _ hE, ih (by omega) (fun j => b j.castSucc), pow_succ]
    ring

open scoped Classical in
/-- **A prefix event is independent of the tail after the prefix**: for `E` decided by the first
`n` coins and any `G`, `μ (E ∩ {ω | coinShift n ω ∈ G}) = μ E * μ {ω | coinShift n ω ∈ G}`. -/
theorem measure_prefix_inter_shift (n : ℕ) (E : Set (ℕ → Bool))
    (hE : ∀ ω ω' : ℕ → Bool, (∀ i < n, ω i = ω' i) → (ω ∈ E ↔ ω' ∈ E))
    (G : Set (ℕ → Bool)) :
    coinMeasure (E ∩ coinShift n ⁻¹' G) = coinMeasure E * coinMeasure (coinShift n ⁻¹' G) := by
  have h1 := measure_prefix_decided (coinMeasure.restrict (coinShift n ⁻¹' G)) n
    ((1 / 2 : ℝ≥0∞) ^ n * coinMeasure (coinShift n ⁻¹' G))
    (fun b => by
      rw [Measure.restrict_apply (measurableSet_cyl n b)]
      exact measure_cyl_inter_shift n G n le_rfl b) E hE
  have h2 := measure_prefix_decided coinMeasure n ((1 / 2 : ℝ≥0∞) ^ n)
    (fun b => coinMeasure_prefix n b) E hE
  rw [Measure.restrict_apply (measurableSet_of_prefix E n hE)] at h1
  rw [h1, h2, mul_assoc]

/-- Integral form: for measurable `f`, integrating `f` along the shifted tail over a prefix event
`E` is `μ E` times the integral of `f`. -/
theorem lintegral_prefix_shift (n : ℕ) (E : Set (ℕ → Bool))
    (hE : ∀ ω ω' : ℕ → Bool, (∀ i < n, ω i = ω' i) → (ω ∈ E ↔ ω' ∈ E))
    (f : (ℕ → Bool) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω in E, f (coinShift n ω) ∂coinMeasure = coinMeasure E * ∫⁻ ω, f ω ∂coinMeasure := by
  have hmap : (coinMeasure.restrict E).map (coinShift n) = coinMeasure E • coinMeasure := by
    ext G hG
    rw [Measure.map_apply (measurable_coinShift n) hG,
      Measure.restrict_apply ((measurable_coinShift n) hG), Set.inter_comm,
      measure_prefix_inter_shift n E hE G, smul_apply, smul_eq_mul]
    congr 1
    rw [← Measure.map_apply (measurable_coinShift n) hG, coinMeasure_coinShift]
  rw [← lintegral_map hf (measurable_coinShift n), hmap, lintegral_smul_measure]
  rfl

theorem measurableSet_run_none (procs : List Stmt) (s : Stmt) (fr : Frame) (pos : ℕ) :
    MeasurableSet {ω : ℕ → Bool | execRun procs ω s fr pos = none} := by
  have : {ω : ℕ → Bool | execRun procs ω s fr pos = none} =
      {ω : ℕ → Bool | ∃ o, execRun procs ω s fr pos = some o ∧ True}ᶜ := by
    ext ω
    cases h : execRun procs ω s fr pos <;> simp [h]
  rw [this]
  exact (measurableSet_run procs s fr pos fun _ => True).compl

/-- The running time (`⊤` if the run does not halt) is a measurable function. -/
theorem measurable_outTime (procs : List Stmt) (s : Stmt) (fr : Frame) (pos : ℕ) :
    Measurable fun ω => (outTime procs ω s fr pos : ℝ≥0∞) := by
  refine measurable_of_Iic fun r => ?_
  by_cases hr : (⊤ : ℝ≥0∞) ≤ r
  · have : (fun ω => (outTime procs ω s fr pos : ℝ≥0∞)) ⁻¹' Set.Iic r = Set.univ := by
      ext ω; simp [le_trans le_top hr]
    rw [this]; exact MeasurableSet.univ
  · have : (fun ω => (outTime procs ω s fr pos : ℝ≥0∞)) ⁻¹' Set.Iic r =
        {ω : ℕ → Bool | ∃ o, execRun procs ω s fr pos = some o ∧ (o.time : ℝ≥0∞) ≤ r} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, outTime]
      cases h : execRun procs ω s fr pos <;> simp [hr]
    rw [this]
    exact measurableSet_run procs s fr pos _

theorem outTime_eq_top_iff (procs : List Stmt) (ω : ℕ → Bool) (s : Stmt) (fr : Frame)
    (pos : ℕ) : outTime procs ω s fr pos = ⊤ ↔ execRun procs ω s fr pos = none := by
  unfold outTime
  cases h : execRun procs ω s fr pos <;> simp

/-- Time of a sequence, pointwise. -/
theorem outTime_seq (procs : List Stmt) (ω : ℕ → Bool) (s t : Stmt) (fr : Frame) :
    (outTime procs ω (.seq s t) fr 0 : ℝ≥0∞) =
      match execRun procs ω s fr 0 with
      | none => ⊤
      | some o₁ => (o₁.time : ℝ≥0∞) +
          (outTime procs (coinShift o₁.pos ω) t o₁.fr 0 : ℝ≥0∞) := by
  rcases h1 : execRun procs ω s fr 0 with _ | o₁
  · have : execRun procs ω (.seq s t) fr 0 = none := by
      by_contra hne
      obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hne
      obtain ⟨o₁, o₂, h1', -⟩ := (execRun_seq_eq_some procs ω s t fr o).1 ho
      rw [h1] at h1'; exact absurd h1' (by simp)
    simp [outTime, this]
  · rcases h2 : execRun procs (coinShift o₁.pos ω) t o₁.fr 0 with _ | o₂
    · have : execRun procs ω (.seq s t) fr 0 = none := by
        by_contra hne
        obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hne
        obtain ⟨o₁', o₂', h1', h2', -⟩ := (execRun_seq_eq_some procs ω s t fr o).1 ho
        rw [h1] at h1'
        obtain rfl := Option.some.inj h1'
        rw [h2] at h2'; exact absurd h2' (by simp)
      simp [outTime, this, h2]
    · have := (execRun_seq_eq_some procs ω s t fr ⟨o₂.fr, o₂.pos + o₁.pos, o₁.time + o₂.time,
        max o₁.space o₂.space⟩).2 ⟨o₁, o₂, h1, h2, rfl⟩
      simp [outTime, this, h2]

/-- Space of a sequence, pointwise (as an upper bound). -/
theorem outSpace_seq_le (procs : List Stmt) (ω : ℕ → Bool) (s t : Stmt) (fr : Frame) :
    (outSpace procs ω (.seq s t) fr 0 : ℝ≥0∞) ≤
      match execRun procs ω s fr 0 with
      | none => ⊤
      | some o₁ => max (outSpace procs ω s fr 0 : ℝ≥0∞)
          (outSpace procs (coinShift o₁.pos ω) t o₁.fr 0 : ℝ≥0∞) := by
  rcases h1 : execRun procs ω s fr 0 with _ | o₁
  · exact le_top
  · rcases h2 : execRun procs (coinShift o₁.pos ω) t o₁.fr 0 with _ | o₂
    · have : execRun procs ω (.seq s t) fr 0 = none := by
        by_contra hne
        obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hne
        obtain ⟨o₁', o₂', h1', h2', -⟩ := (execRun_seq_eq_some procs ω s t fr o).1 ho
        rw [h1] at h1'
        obtain rfl := Option.some.inj h1'
        rw [h2] at h2'; exact absurd h2' (by simp)
      simp [outSpace, this, h2]
    · have := (execRun_seq_eq_some procs ω s t fr ⟨o₂.fr, o₂.pos + o₁.pos, o₁.time + o₂.time,
        max o₁.space o₂.space⟩).2 ⟨o₁, o₂, h1, h2, rfl⟩
      simp only [outSpace, this, h1, h2, ENat.toENNReal_coe]
      rw [← natCast_max]


end IntegerFactorization.Model
