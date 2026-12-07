module

public import IntegerFactorization.Sec6.PhaseCleanC

@[expose] public section

/-!
# The race of `SingleSplit` (Definition 6.1, PDF p. 45) as a computation

Definition 6.1 (PDF p. 45): "run the randomized outer-phase loop below interleaved step-for-step
(1 transition for 1 transition) with a deterministic background thread performing trial division
of `N` by odd integers `3, 5, 7, …, N − 2`. Whichever thread first finds `d* ∈ (1, N)` with
`d* ∣ N` halts both threads and returns `d*`. Each iteration of the outer-phase loop overwrites
its phase workspace".

The race is a choice (`RaceAdmissible`, `CostModel.lean`): either thread's answer is allowed, the
time is `2 · min` of the two threads' times ("Multiplying by 2 for step-for-step interleaving",
PDF p. 49), the space is at most the sum of the largest phase space and the background thread's
(the two threads are interleaved on one machine, so both workspaces are held at once).
`race phase b` is one admissible race: it returns the thread that finishes first (the foreground
on a tie), at time exactly `2 · min (loopTime phase ω) (b.time ω)` and space exactly
`(⨆ j, phase.space (phaseCoins ω j)) + b.space ω`. `raceAdmissible_race` proves it
admissible; every later bound uses only `RaceAdmissible`.

* `race`, `raceAdmissible_race`;
* `out_race` (an answer is the first successful phase's or the background's);
* `returns_race` (returns a value whenever the background thread does), `meas_race`.
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal

variable {α : Type}

/-- The race's result from the foreground answer `lo`, the foreground time `lt`, the phases'
space `ss` and the background run `bv`: the first thread to finish answers (the foreground on a
tie); time `2 · min lt (background time)`, space `ss + background space` (both threads'
workspaces are held). -/
noncomputable def raceVal (lo : Option α) (lt ss : ℕ∞) (bv : Option (α × Cost)) :
    Option (α × Cost) :=
  let bt : ℕ∞ := bv.elim ⊤ (·.2.time)
  let bs : ℕ∞ := bv.elim ⊤ (·.2.space)
  let ans : Option α := match lo, bv with
    | some x, some (y, _) => some (if lt ≤ bt then x else y)
    | some x, none => some x
    | none, some (y, _) => some y
    | none, none => none
  ans.map fun a => (a, ⟨2 * min lt bt, ss + bs⟩)

/-- **The race** of `SingleSplit` (Definition 6.1, PDF p. 45) between the outer-phase loop
(`phase`, repeated; phase `j` reads `phaseCoins ω j`) and the background thread `b`. -/
noncomputable def race (phase : Comp (Option α)) (b : Comp α) : Comp α := fun ω =>
  raceVal (loopOut phase ω) (loopTime phase ω) (⨆ j, phase.space (phaseCoins ω j)) (b ω)

variable (phase : Comp (Option α)) (b : Comp α)

theorem firstSuccess_some {ω : ℕ → Bool} {k : ℕ} (h : firstSuccess phase ω = some k) :
    PhaseSucceeds phase ω k := by
  classical
  unfold firstSuccess at h
  split_ifs at h with hs
  · cases h; exact Nat.find_spec hs

theorem loopOut_eq_none {ω : ℕ → Bool} (h : loopOut phase ω = none) :
    firstSuccess phase ω = none := by
  rcases hk : firstSuccess phase ω with _ | k
  · rfl
  · obtain ⟨d, hd⟩ := firstSuccess_some phase hk
    simp [loopOut, hk, hd] at h

theorem loopTime_of_none {ω : ℕ → Bool} (h : loopOut phase ω = none) :
    loopTime phase ω = ⊤ := by
  simp [loopTime, loopOut_eq_none phase h]

/-- An answer of the foreground loop is the answer of a phase that returned a divisor. -/
theorem loopOut_some {ω : ℕ → Bool} {x : α} (h : loopOut phase ω = some x) :
    ∃ k, phase.out (phaseCoins ω k) = some (some x) := by
  unfold loopOut at h
  obtain ⟨k, -, hk⟩ := Option.bind_eq_some_iff.1 h
  rcases hv : phase.out (phaseCoins ω k) with _ | _ | y
  · simp [hv] at hk
  · simp [hv] at hk
  · simp only [hv, Option.join_some] at hk
    exact ⟨k, (Option.some.inj hk) ▸ hv⟩

/-- **`race` is an admissible race** (`RaceAdmissible`, PDF p. 45). -/
theorem raceAdmissible_race : RaceAdmissible phase b (race phase b) := by
  intro ω
  have hT : (race phase b).time ω = 2 * min (loopTime phase ω) (b.time ω) := by
    simp only [Comp.time, race, raceVal]
    rcases hl : loopOut phase ω with _ | x <;> rcases hb : b ω with _ | ⟨y, k⟩ <;> simp
    rw [loopTime_of_none phase hl]; simp
  have hS : (race phase b).space ω ≤
      (⨆ j, phase.space (phaseCoins ω j)) + b.space ω := by
    simp only [Comp.space, race, raceVal]
    rcases hl : loopOut phase ω with _ | x <;> rcases hb : b ω with _ | ⟨y, k⟩ <;> simp
  refine ⟨?_, hT, hS⟩
  simp only [Comp.out, race, raceVal]
  rcases hl : loopOut phase ω with _ | x <;> rcases hb : b ω with _ | ⟨y, k⟩ <;> simp
  by_cases hc : loopTime phase ω ≤ k.time <;> simp [hc]

/-- An answer of the race is a phase's divisor or the background thread's answer. -/
theorem out_race {ω : ℕ → Bool} {y : α} (h : (race phase b).out ω = some y) :
    (∃ k, phase.out (phaseCoins ω k) = some (some y)) ∨ b.out ω = some y := by
  have hr := (raceAdmissible_race phase b ω).1
  rcases hl : loopOut phase ω with _ | x <;> rcases hb : b.out ω with _ | z <;>
    simp only [hl, hb] at hr
  · rw [hr] at h; cases h
  · rw [hr] at h; cases h; exact Or.inr rfl
  · rw [hr] at h; cases h; exact Or.inl (loopOut_some phase hl)
  · rcases hr with hr | hr <;> rw [hr] at h <;> cases h
    · exact Or.inl (loopOut_some phase hl)
    · exact Or.inr rfl

/-- The race returns a value whenever the background thread does. -/
theorem returns_race (hb : b.Returns) : (race phase b).Returns := by
  intro ω
  have := hb ω
  simp only [race, raceVal]
  rcases hl : loopOut phase ω with _ | x <;> rcases hbw : b ω with _ | ⟨y, k⟩ <;>
    simp_all

/-! ### Measurability -/

theorem measurable_phaseCoins (j : ℕ) : Measurable fun ω : ℕ → Bool => phaseCoins ω j :=
  measurable_evens.comp (measurable_odds.iterate j)

theorem CMeas.pair {X β γ : Type*} [MeasurableSpace X] {f : X → β} {g : X → γ} (hf : CMeas f)
    (hg : CMeas g) : CMeas fun x => (f x, g x) :=
  CMeas.dep hf fun y => hg.comp_left fun z => (y, z)

/-- The fibres of the index of the first set containing the point. -/
def findFibre (A : ℕ → Set (ℕ → Bool)) : Option ℕ → Set (ℕ → Bool)
  | none => ⋂ j, (A j)ᶜ
  | some k => A k ∩ ⋂ i ∈ Finset.range k, (A i)ᶜ

/-- The index of the first set containing the point, as a map with measurable fibres. -/
theorem cmeas_find {A : ℕ → Set (ℕ → Bool)} (hA : ∀ j, MeasurableSet (A j)) :
    CMeas fun ω => (open Classical in
      if h : ∃ j, ω ∈ A j then some (Nat.find h) else none) := by
  classical
  refine ⟨Set.to_countable _, fun s => ?_⟩
  have e : (fun ω => if h : ∃ j, ω ∈ A j then some (Nat.find h) else none) ⁻¹' s =
      ⋃ v ∈ s, findFibre A v := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hω
      refine ⟨_, hω, ?_⟩
      split_ifs with h
      · refine ⟨Nat.find_spec h, ?_⟩
        simp only [Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff]
        exact fun i hi => Nat.find_min h hi
      · simp only [findFibre, Set.mem_iInter, Set.mem_compl_iff]
        exact fun j hj => h ⟨j, hj⟩
    · rintro ⟨v, hv, hω⟩
      rcases v with _ | k
      · simp only [findFibre, Set.mem_iInter, Set.mem_compl_iff] at hω
        rwa [dite_eq_right_of_eq_false (eq_false fun ⟨j, hj⟩ => hω j hj)]
      · simp only [findFibre, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
          Set.mem_compl_iff] at hω
        have h : ∃ j, ω ∈ A j := ⟨k, hω.1⟩
        rw [dite_eq_left_of_eq_true (eq_true h)]
        have : Nat.find h = k :=
          (Nat.find_eq_iff h).2 ⟨hω.1, fun i hi => hω.2 i hi⟩
        rwa [this]
  rw [e]
  refine MeasurableSet.biUnion (Set.to_countable s) fun v _ => ?_
  rcases v with _ | k
  · exact MeasurableSet.iInter fun j => (hA j).compl
  · exact (hA k).inter (MeasurableSet.biInter (Set.to_countable _) fun i _ => (hA i).compl)

/-- The supremum of countably many `ℕ∞`-valued maps with measurable fibres. -/
theorem cmeas_iSup {X : Type*} [MeasurableSpace X] {g : ℕ → X → ℕ∞} (hg : ∀ j, CMeas (g j)) :
    CMeas fun x => ⨆ j, g j x := by
  have hm : Measurable fun x => ⨆ j, g j x := by
    refine ENat.measurable_iff.2 fun n => ?_
    have e : (fun x => ⨆ j, g j x) ⁻¹' {(n : ℕ∞)} =
        (⋂ j, {x | g j x ≤ n}) ∩ ⋃ j, {x | g j x = n} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        refine ⟨fun j => h ▸ le_iSup (fun j => g j x) j, ?_⟩
        by_contra hne
        push Not at hne
        rcases n with _ | m
        · exact absurd (h ▸ (le_iSup (fun j => g j x) 0)) (fun h0 =>
            hne 0 (le_antisymm (by simpa using h0) bot_le))
        · have hle : ∀ j, g j x ≤ m := by
            intro j
            have h1 : g j x ≤ (m + 1 : ℕ) := h ▸ le_iSup (fun j => g j x) j
            have h2 : g j x < (m + 1 : ℕ) := lt_of_le_of_ne h1 (hne j)
            rw [Nat.cast_succ] at h2
            exact (ENat.lt_add_one_iff (ENat.natCast_ne_top m)).1 h2
          have : (⨆ j, g j x) ≤ m := iSup_le hle
          rw [h] at this
          exact absurd this (by norm_cast; omega)
      · rintro ⟨hle, j, hj⟩
        exact le_antisymm (iSup_le hle) (hj ▸ le_iSup (fun j => g j x) j)
    rw [e]
    exact (MeasurableSet.iInter fun j => (hg j).measurableSet (· ≤ (n : ℕ∞))).inter
      (MeasurableSet.iUnion fun j => (hg j).measurableSet (· = (n : ℕ∞)))
  exact ⟨Set.to_countable _, fun s => hm (MeasurableSet.of_discrete)⟩

variable {phase b}

theorem cmeas_phaseRun (hp : phase.Meas) (j : ℕ) : CMeas fun ω => phase (phaseCoins ω j) :=
  CMeas.comp_measurable (f := phase) hp (measurable_phaseCoins j)

theorem cmeas_firstSuccess (hp : phase.Meas) : CMeas (firstSuccess phase) := by
  have hA : ∀ j, MeasurableSet {ω | PhaseSucceeds phase ω j} := fun j =>
    (cmeas_phaseRun hp j).measurableSet fun v => ∃ d, v.map (·.1) = some (some d)
  exact cmeas_find hA

theorem cmeas_loopOut (hp : phase.Meas) : CMeas (loopOut phase) := by
  refine CMeas.dep (h := fun v ω => v.bind fun k => (phase.out (phaseCoins ω k)).join)
    (cmeas_firstSuccess hp) fun v => ?_
  rcases v with _ | k
  · exact CMeas.const _
  · exact (cmeas_phaseRun hp k).comp_left fun v => (v.map (·.1)).join

theorem cmeas_loopTime (hp : phase.Meas) : CMeas (loopTime phase) := by
  refine CMeas.dep (h := fun v ω => match v with
    | some k => ∑ j ∈ Finset.range (k + 1), phase.time (phaseCoins ω j)
    | none => ⊤) (cmeas_firstSuccess hp) fun v => ?_
  rcases v with _ | k
  · exact CMeas.const _
  · have hT : ∀ j : ℕ, CMeas fun ω => phase.time (phaseCoins ω j) := fun j =>
      (cmeas_phaseRun hp j).comp_left fun v => (v.elim ⊤ (·.2.time) : ℕ∞)
    have h := (CMeas.pi (ι := Fin (k + 1)) fun i => hT i).comp_left fun v => ∑ i, v i
    have e : (fun ω => ∑ j ∈ Finset.range (k + 1), phase.time (phaseCoins ω j)) =
        (fun v : Fin (k + 1) → ℕ∞ => ∑ i, v i) ∘ fun ω i => phase.time (phaseCoins ω i) :=
      funext fun ω => Finset.sum_range _
    show CMeas fun ω => ∑ j ∈ Finset.range (k + 1), phase.time (phaseCoins ω j)
    rw [e]; exact h

/-- **The race is measurable** when the phase and the background thread are. -/
theorem meas_race (hp : phase.Meas) (hb : b.Meas) : (race phase b).Meas := by
  have h := ((cmeas_loopOut hp).pair ((cmeas_loopTime hp).pair
    ((cmeas_iSup fun j => (cmeas_phaseRun hp j).comp_left fun v =>
      (v.elim ⊤ (·.2.space) : ℕ∞)).pair (show CMeas b from hb)))).comp_left
    fun t => raceVal t.1 t.2.1 t.2.2.1 t.2.2.2
  exact h

end IntegerFactorization
