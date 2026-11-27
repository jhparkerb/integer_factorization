import IntegerFactorization.Model.ProbHoare

/-!
# Library linking: appending and reindexing procedure tables (T0.3 / P3)

Each algorithmic lemma (`prop_2_3_1_cost`, `lemma_3_5_1_eval`, `lemma_4_2_2_sampler`,
`lemma_5_1_3_sampler`, `lemma_5_2_alg`, the `ParamProgs`) returns its own `Prog` with its own
procedure indices. Assembling them into the single table of `factorProgram` requires relocating
each library by an index offset and knowing that `Spec`/`LawSpec` survive relocation. Two moves:

* **Append on the right.** A statement whose calls all target indices `< procs.length` runs
  identically under `procs ++ extra` (`List.getD` on a prefix is stable), so its `Spec`/`LawSpec`
  is preserved. This lets a procedure use callees defined earlier in the table while new procedures
  are appended.
* **Shift.** `Stmt.shiftCalls k` adds `k` to every callee index. Running `shiftCalls k s` under
  `base ++ procs` (with `base.length = k`) reproduces running `s` under `procs`. This relocates a
  whole library to a fresh index block.

Everything is stated here; the proofs are routine inductions over `exec` (`sorry` for now).
-/

namespace IntegerFactorization.Model

open scoped ENNReal

/-- Every `call` in `s` targets a procedure index `< n`. -/
def Stmt.CallsBelow (n : ℕ) : Stmt → Prop
  | .seq s t | .ite _ s t => s.CallsBelow n ∧ t.CallsBelow n
  | .while _ s => s.CallsBelow n
  | .call p _ _ _ _ => p < n
  | _ => True

/-- Add `k` to every callee index of `s` (relocate its calls by an offset). -/
def Stmt.shiftCalls (k : ℕ) : Stmt → Stmt
  | .seq s t => .seq (s.shiftCalls k) (t.shiftCalls k)
  | .ite c s t => .ite c (s.shiftCalls k) (t.shiftCalls k)
  | .while c s => .while c (s.shiftCalls k)
  | .call p a b c d => .call (p + k) a b c d
  | s => s

/-- Appending procedures on the right does not change a run whose calls stay in range. -/
theorem exec_append_right (procs extra : List Stmt) (ω : ℕ → Bool) (f : ℕ) (s : Stmt)
    (fr : Frame) (pos : ℕ) (hs : s.CallsBelow procs.length)
    (hcall : ∀ p < procs.length, (procs.getD p .skip).CallsBelow procs.length) :
    exec (procs ++ extra) ω f s fr pos = exec procs ω f s fr pos := by
  induction f generalizing s fr pos with
  | zero => simp [exec]
  | succ f ih =>
    have ih' : ∀ (s' : Stmt) (fr' : Frame) (pos' : ℕ), s'.CallsBelow procs.length →
        exec (procs ++ extra) ω f s' fr' pos' = exec procs ω f s' fr' pos' :=
      fun s' fr' pos' h => ih s' fr' pos' h
    cases s with
    | seq s t =>
      obtain ⟨hs1, hs2⟩ := hs
      simp [exec, ih', hs1, hs2]
    | ite c s t =>
      obtain ⟨hs1, hs2⟩ := hs
      simp only [exec]
      split_ifs <;> simp [ih', hs1, hs2]
    | «while» c body =>
      have hw : (Stmt.while c body).CallsBelow procs.length := hs
      have hb : body.CallsBelow procs.length := hs
      simp [exec, ih', hb, hw]
    | call p args arrArgs rets arrRets =>
      have hp : p < procs.length := hs
      have hg : (procs ++ extra).getD p .skip = procs.getD p .skip := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hp]
      simp only [exec]
      rw [hg, ih' _ _ _ (hcall p hp)]
    | _ => simp [exec]

/-- `Spec` is preserved by appending procedures on the right (calls stay in range). -/
theorem spec_append_right {procs : List Stmt} {s : Stmt} {P Q : Frame → Prop} {T S : ℕ}
    (extra : List Stmt) (hs : s.CallsBelow procs.length)
    (hcall : ∀ p < procs.length, (procs.getD p .skip).CallsBelow procs.length)
    (h : Spec procs s P Q T S) : Spec (procs ++ extra) s P Q T S := by
  intro ω pos fr hfr
  obtain ⟨o, ⟨f, hf⟩, h2⟩ := h ω pos fr hfr
  exact ⟨o, ⟨f, by rw [exec_append_right procs extra ω f s fr pos hs hcall]; exact hf⟩, h2⟩

/-- Running `shiftCalls k s` under `base ++ procs.map (shiftCalls k)` (with `k = base.length`)
reproduces running `s` under `procs`: a call of `p` becomes a call of `p + k`, and
`(base ++ L).getD (p + k) .skip = L.getD p .skip`; out-of-range calls are `skip` on both sides, so
no range hypothesis is needed. (Round 3a: the round-2 statement carried the spurious hypothesis
`base.length = procs.length`, which made the lemma unusable for relocating a library behind a
block of a different size; removed here and in `spec_shiftCalls`/`lawSpec_shiftCalls`.) -/
theorem exec_shiftCalls (base procs : List Stmt) (ω : ℕ → Bool) (f : ℕ) (s : Stmt)
    (fr : Frame) (pos : ℕ) :
    exec (base ++ procs.map (Stmt.shiftCalls base.length)) ω f (s.shiftCalls base.length) fr pos =
      exec procs ω f s fr pos := by
  have hg : ∀ p : ℕ, (base ++ procs.map (Stmt.shiftCalls base.length)).getD
      (p + base.length) .skip = (procs.getD p .skip).shiftCalls base.length := fun p => by
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel]
    exact List.getD_map (f := Stmt.shiftCalls base.length) (l := procs) (n := p) (d := Stmt.skip)
  induction f generalizing s fr pos with
  | zero => simp [exec]
  | succ f ih =>
    cases s with
    | seq s t => simp [exec, Stmt.shiftCalls, ih]
    | ite c s t =>
      by_cases h : evalE fr c ≠ 0 <;> simp [exec, Stmt.shiftCalls, h, ih]
    | «while» c body =>
      have ihw : ∀ fr' pos', exec (base ++ procs.map (Stmt.shiftCalls base.length)) ω f
          (.while c (body.shiftCalls base.length)) fr' pos' = exec procs ω f (.while c body) fr'
            pos' := fun fr' pos' => ih (.while c body) fr' pos'
      simp [exec, Stmt.shiftCalls, ih, ihw]
    | call p args arrArgs rets arrRets =>
      simp only [exec, Stmt.shiftCalls]
      rw [hg, ih]
    | _ => simp [exec, Stmt.shiftCalls]

/-- `Spec` is preserved under relocation by an offset block `base`. -/
theorem spec_shiftCalls {procs : List Stmt} {s : Stmt} {P Q : Frame → Prop} {T S : ℕ}
    (base : List Stmt) (h : Spec procs s P Q T S) :
    Spec (base ++ procs.map (Stmt.shiftCalls base.length)) (s.shiftCalls base.length) P Q T S := by
  intro ω pos fr hfr
  obtain ⟨o, ⟨f, hf⟩, h2⟩ := h ω pos fr hfr
  exact ⟨o, ⟨f, by rw [exec_shiftCalls base procs ω f s fr pos]; exact hf⟩, h2⟩

/-- `LawSpec` is preserved by appending procedures on the right. -/
theorem lawSpec_append_right {α : Type} {procs : List Stmt} {s : Stmt} {fr : Frame}
    {proj : Outcome → α} {d : Dist α} {T S : ℝ≥0∞} (extra : List Stmt)
    (hs : s.CallsBelow procs.length)
    (hcall : ∀ p < procs.length, (procs.getD p .skip).CallsBelow procs.length)
    (h : LawSpec procs s fr proj d T S) : LawSpec (procs ++ extra) s fr proj d T S :=
  h.congr_execRun fun ω => by
    have hf : ∀ f, exec (procs ++ extra) ω f s fr 0 = exec procs ω f s fr 0 := fun f =>
      exec_append_right procs extra ω f s fr 0 hs hcall
    exact execRun_congr_fuel (hf := hf)

/-- `LawSpec` is preserved under relocation by an offset block. -/
theorem lawSpec_shiftCalls {α : Type} {procs : List Stmt} {s : Stmt} {fr : Frame}
    {proj : Outcome → α} {d : Dist α} {T S : ℝ≥0∞} (base : List Stmt)
    (h : LawSpec procs s fr proj d T S) :
    LawSpec (base ++ procs.map (Stmt.shiftCalls base.length)) (s.shiftCalls base.length) fr proj d
      T S :=
  h.congr_execRun fun ω => by
    exact execRun_congr_fuel (hf := fun f => exec_shiftCalls base procs ω f s fr 0)

end IntegerFactorization.Model
