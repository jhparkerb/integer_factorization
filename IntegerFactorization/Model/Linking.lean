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
  sorry

/-- `Spec` is preserved by appending procedures on the right (calls stay in range). -/
theorem spec_append_right {procs : List Stmt} {s : Stmt} {P Q : Frame → Prop} {T S : ℕ}
    (extra : List Stmt) (hs : s.CallsBelow procs.length)
    (hcall : ∀ p < procs.length, (procs.getD p .skip).CallsBelow procs.length)
    (h : Spec procs s P Q T S) : Spec (procs ++ extra) s P Q T S := by
  sorry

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
  sorry

/-- `Spec` is preserved under relocation by an offset block `base`. -/
theorem spec_shiftCalls {procs : List Stmt} {s : Stmt} {P Q : Frame → Prop} {T S : ℕ}
    (base : List Stmt) (h : Spec procs s P Q T S) :
    Spec (base ++ procs.map (Stmt.shiftCalls base.length)) (s.shiftCalls base.length) P Q T S := by
  sorry

/-- `LawSpec` is preserved by appending procedures on the right. -/
theorem lawSpec_append_right {α : Type} {procs : List Stmt} {s : Stmt} {fr : Frame}
    {proj : Outcome → α} {d : Dist α} {T S : ℝ≥0∞} (extra : List Stmt)
    (hs : s.CallsBelow procs.length)
    (hcall : ∀ p < procs.length, (procs.getD p .skip).CallsBelow procs.length)
    (h : LawSpec procs s fr proj d T S) : LawSpec (procs ++ extra) s fr proj d T S := by
  sorry

/-- `LawSpec` is preserved under relocation by an offset block. -/
theorem lawSpec_shiftCalls {α : Type} {procs : List Stmt} {s : Stmt} {fr : Frame}
    {proj : Outcome → α} {d : Dist α} {T S : ℝ≥0∞} (base : List Stmt)
    (h : LawSpec procs s fr proj d T S) :
    LawSpec (base ++ procs.map (Stmt.shiftCalls base.length)) (s.shiftCalls base.length) fr proj d
      T S := by
  sorry

end IntegerFactorization.Model
