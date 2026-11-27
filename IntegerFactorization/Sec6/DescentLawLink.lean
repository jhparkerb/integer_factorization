import IntegerFactorization.Model.Linking

/-!
# Closing library programs before linking (support for `descentP_lawSpec`)

`FP.linkLibs` (Sec6/FactorProgramBase.lean) relocates a leaf `Prog` `q` by `Stmt.shiftCalls k`.
The leaves are `Classical.choose` of specifications that only describe `Prog.runFr`, so nothing
says that the calls of `q` stay inside `q.procs` (nor that `q.main < q.procs.length`). A call of
`q` to an index `p ≥ q.procs.length` runs `skip` standalone (`List.getD`), but after linking it
runs whatever the table holds at `p + k` (a later library, or a main procedure). The standalone
specification then does not transfer to the table (`exec_shiftCalls` does not apply once
procedures follow the block).

This file gives the repair: `Prog.close q` appends a `skip` procedure and sends out-of-range calls
(and an out-of-range `main`) to it. It has the same runs as `q` (`Prog.runFr_close`) and is closed
(`Prog.close_callsBelow`), and a closed block embedded anywhere in a table (`exec_block`) behaves
as standalone.
-/

namespace IntegerFactorization.Model

open scoped ENNReal

/-- Send every call to an index `≥ n` to index `n`. -/
def Stmt.clip (n : ℕ) : Stmt → Stmt
  | .seq s t => .seq (s.clip n) (t.clip n)
  | .ite c s t => .ite c (s.clip n) (t.clip n)
  | .while c s => .while c (s.clip n)
  | .call p a b c d => .call (if p < n then p else n) a b c d
  | s => s

/-- `q` with out-of-range calls and an out-of-range entry sent to an appended `skip` procedure. -/
def Prog.close (q : Prog) : Prog :=
  ⟨q.procs.map (Stmt.clip q.procs.length) ++ [.skip],
    if q.main < q.procs.length then q.main else q.procs.length⟩

theorem Stmt.clip_callsBelow (n : ℕ) : ∀ s : Stmt, (s.clip n).CallsBelow (n + 1)
  | .seq s t => ⟨s.clip_callsBelow n, t.clip_callsBelow n⟩
  | .ite _ s t => ⟨s.clip_callsBelow n, t.clip_callsBelow n⟩
  | .while _ s => s.clip_callsBelow n
  | .call p _ _ _ _ => by
      show (if p < n then p else n) < n + 1
      split_ifs <;> omega
  | .skip | .assign _ _ | .set _ _ _ | .push _ _ | .pop _ | .clear _ | .coin _
  | .primeTest _ _ => trivial

theorem Prog.close_length (q : Prog) : q.close.procs.length = q.procs.length + 1 := by
  simp [Prog.close]

/-- Every procedure of `q.close` only calls procedures of `q.close`. -/
theorem Prog.close_callsBelow (q : Prog) :
    ∀ p < q.close.procs.length, (q.close.procs.getD p .skip).CallsBelow q.close.procs.length := by
  intro p hp
  rw [Prog.close_length] at hp ⊢
  by_cases h : p < q.procs.length
  · have : q.close.procs.getD p .skip = (q.procs.getD p .skip).clip q.procs.length := by
      simp only [Prog.close]
      rw [List.getD_append _ _ _ _ (by simpa using h)]
      exact List.getD_map (f := Stmt.clip q.procs.length) (l := q.procs) (n := p) (d := Stmt.skip)
    rw [this]; exact Stmt.clip_callsBelow _ _
  · have : q.close.procs.getD p .skip = .skip := by
      simp only [Prog.close]
      rw [List.getD_append_right _ _ _ _ (by simpa using not_lt.1 h)]
      simp
    rw [this]; trivial

/-- The table of `q.close` at an index `p`: the clipped procedure when in range, else `skip`. -/
theorem Prog.close_getD (q : Prog) (p : ℕ) :
    q.close.procs.getD (if p < q.procs.length then p else q.procs.length) .skip =
      (q.procs.getD p .skip).clip q.procs.length := by
  split_ifs with h
  · simp only [Prog.close]
    rw [List.getD_append _ _ _ _ (by simpa using h)]
    exact List.getD_map (f := Stmt.clip q.procs.length) (l := q.procs) (n := p) (d := Stmt.skip)
  · have h1 : q.procs.getD p .skip = .skip := List.getD_eq_default _ _ (by omega)
    rw [h1]
    show q.close.procs.getD q.procs.length .skip = Stmt.skip
    simp only [Prog.close]
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp

/-- Running a clipped statement in the closed table is running it in the original table. -/
theorem exec_clip (q : Prog) (ω : ℕ → Bool) (f : ℕ) (s : Stmt) (fr : Frame) (pos : ℕ) :
    exec q.close.procs ω f (s.clip q.procs.length) fr pos = exec q.procs ω f s fr pos := by
  induction f generalizing s fr pos with
  | zero => simp [exec]
  | succ f ih =>
    cases s with
    | seq s t => simp [exec, Stmt.clip, ih]
    | ite c s t =>
      by_cases h : evalE fr c ≠ 0 <;> simp [exec, Stmt.clip, h, ih]
    | «while» c body =>
      have ihw : ∀ fr' pos', exec q.close.procs ω f (.while c (body.clip q.procs.length)) fr'
          pos' = exec q.procs ω f (.while c body) fr' pos' :=
        fun fr' pos' => ih (.while c body) fr' pos'
      simp [exec, Stmt.clip, ih, ihw]
    | call p args arrArgs rets arrRets =>
      simp only [exec, Stmt.clip]
      rw [Prog.close_getD, ih]
    | _ => simp [exec, Stmt.clip]

/-- `q.close` has the same fueled runs as `q`. -/
theorem Prog.runFuelFr_close (q : Prog) (fr : Frame) (ω : ℕ → Bool) (fuel : ℕ) :
    q.close.runFuelFr fr ω fuel = q.runFuelFr fr ω fuel := by
  unfold Prog.runFuelFr
  have : q.close.procs.getD q.close.main .skip =
      (q.procs.getD q.main .skip).clip q.procs.length := by
    have := Prog.close_getD q q.main
    simpa [Prog.close] using this
  rw [this, exec_clip]

theorem Prog.haltsFr_close (q : Prog) (fr : Frame) (ω : ℕ → Bool) :
    q.close.HaltsFr fr ω ↔ q.HaltsFr fr ω := by
  simp [Prog.HaltsFr, Prog.runFuelFr_close]

/-- `q.close` has the same runs as `q`: any specification of `runFr` transfers. -/
theorem Prog.runFr_close (q : Prog) (fr : Frame) (ω : ℕ → Bool) :
    q.close.runFr fr ω = q.runFr fr ω := by
  have hr : q.close.runFuelFr fr ω = q.runFuelFr fr ω :=
    funext fun fuel => Prog.runFuelFr_close q fr ω fuel
  unfold Prog.runFr
  by_cases h : q.HaltsFr fr ω
  · have h' := (Prog.haltsFr_close q fr ω).2 h
    rw [dite_eq_left h, dite_eq_left h']
    have h1 : Nat.find h' ≤ Nat.find h :=
      Nat.find_min' h' (by simpa [hr] using Nat.find_spec h)
    have h2 : Nat.find h ≤ Nat.find h' :=
      Nat.find_min' h (by simpa [hr] using Nat.find_spec h')
    rw [le_antisymm h1 h2, hr]
  · rw [dite_eq_right h, dite_eq_right (mt (Prog.haltsFr_close q fr ω).1 h)]

/-- A closed block of procedures embedded at offset `k` of a table `T` (anything before and after)
runs as standalone: `T.getD (k + p) = (procs.getD p).shiftCalls k` for `p < procs.length`. -/
theorem exec_block (T procs : List Stmt) (k : ℕ)
    (hT : ∀ p < procs.length, T.getD (k + p) .skip = (procs.getD p .skip).shiftCalls k)
    (hcl : ∀ p < procs.length, (procs.getD p .skip).CallsBelow procs.length)
    (ω : ℕ → Bool) (f : ℕ) (s : Stmt) (fr : Frame) (pos : ℕ)
    (hs : s.CallsBelow procs.length) :
    exec T ω f (s.shiftCalls k) fr pos = exec procs ω f s fr pos := by
  induction f generalizing s fr pos with
  | zero => simp [exec]
  | succ f ih =>
    cases s with
    | seq s t =>
      obtain ⟨hs1, hs2⟩ := hs
      simp [exec, Stmt.shiftCalls, ih _ _ _ hs1, ih _ _ _ hs2]
    | ite c s t =>
      obtain ⟨hs1, hs2⟩ := hs
      by_cases h : evalE fr c ≠ 0 <;> simp [exec, Stmt.shiftCalls, h, ih _ _ _ hs1, ih _ _ _ hs2]
    | «while» c body =>
      have hb : body.CallsBelow procs.length := hs
      have ihw : ∀ fr' pos', exec T ω f (.while c (body.shiftCalls k)) fr' pos' =
          exec procs ω f (.while c body) fr' pos' := fun fr' pos' => ih (.while c body) fr' pos' hs
      simp [exec, Stmt.shiftCalls, ih _ _ _ hb, ihw]
    | call p args arrArgs rets arrRets =>
      have hp : p < procs.length := hs
      simp only [exec, Stmt.shiftCalls]
      rw [Nat.add_comm p k, hT p hp, ih _ _ _ (hcl p hp)]
    | _ => simp [exec, Stmt.shiftCalls]

/-- `LawSpec` transfers from a closed block to the table that contains it. -/
theorem lawSpec_block {α : Type} {T procs : List Stmt} {k : ℕ} {s : Stmt} {fr : Frame}
    {proj : Outcome → α} {d : Dist α} {Tm S : ℝ≥0∞}
    (hT : ∀ p < procs.length, T.getD (k + p) .skip = (procs.getD p .skip).shiftCalls k)
    (hcl : ∀ p < procs.length, (procs.getD p .skip).CallsBelow procs.length)
    (hs : s.CallsBelow procs.length) (h : LawSpec procs s fr proj d Tm S) :
    LawSpec T (s.shiftCalls k) fr proj d Tm S :=
  h.congr_execRun fun ω =>
    execRun_congr_fuel (hf := fun f => exec_block T procs k hT hcl ω f s fr 0 hs)

end IntegerFactorization.Model
