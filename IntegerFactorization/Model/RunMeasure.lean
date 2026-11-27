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

end IntegerFactorization.Model
