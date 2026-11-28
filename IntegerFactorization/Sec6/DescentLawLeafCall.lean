import IntegerFactorization.Sec6.DescentLawDet2
import IntegerFactorization.Sec6.Machine

/-!
# Deterministic leaf calls, in the `LawEx` calculus (program-semantics work, Sec. 6)

`lawEx_call_leafDet`: the finite-space (`LawEx`) form of `lawSpec_call_leafDet`; and
`lawEx_leafDet`: its instance on the table of `factorProgram pp`, for the `i`-th leaf of
`(FP.stdLib pp).progs pp`.
-/

namespace IntegerFactorization

open Model
open scoped ENNReal

theorem lawEx_call_leafDet {T : List Stmt} {q : Prog} {k : ℕ}
    (hT : ∀ p < q.close.procs.length,
      T.getD (k + p) .skip = (q.close.procs.getD p .skip).shiftCalls k)
    {args arrArgs : List ℕ} {o : ℕ} {fr : Frame} {out : List ℤ} {T0 S0 : ℝ}
    (hdet : q.DetFr (calleeFrame fr args arrArgs) out T0 S0) :
    LawEx T (.call (k + q.close.main) args arrArgs [] [o]) fr (fun o' => o'.fr)
      (Dist.pure (fr.setAr o out)) := by
  classical
  have hmain : q.close.main < q.close.procs.length := by
    simp only [Prog.close, List.length_append, List.length_map, List.length_singleton]
    split_ifs <;> omega
  have h1 : LawSpec q.close.procs (q.close.procs.getD q.close.main .skip)
      (calleeFrame fr args arrArgs) (fun o => o.fr.getAr 0) (Dist.pure out)
      (ENNReal.ofReal T0) (ENNReal.ofReal S0) := by
    refine lawSpec_of_runFr_det q.close _ out fun ω => ?_
    obtain ⟨r, hr, ho, ht, hs⟩ := hdet ω
    refine ⟨r, by rw [Prog.runFr_close]; exact hr, ho, ?_, ?_⟩
    · rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal ht
    · rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hs
  have h2 := lawSpec_block (T := T) (k := k) hT (Prog.close_callsBelow q)
    (Prog.close_callsBelow q _ hmain) h1
  rw [← hT _ hmain] at h2
  have h2' : LawEx T (T.getD (k + q.close.main) .skip) (calleeFrame fr args arrArgs)
      (fun o => o.fr.getAr 0) (Dist.pure out) :=
    ⟨_, ⌈S0⌉₊, h2.mono le_rfl
      ((ENNReal.ofReal_le_ofReal (Nat.le_ceil S0)).trans_eq (ENNReal.ofReal_natCast _))⟩
  have := lawEx_call_out (procs := T) (p := k + q.close.main) (args := args)
    (arrArgs := arrArgs) (rets := []) (arrRets := [o]) (fr := fr) (g := fun f => f.getAr 0)
    (ρ := fun l => fr.setAr o l) (fun c => retFrame_out fr c o) (proj := fun f => f)
    (dg := Dist.pure out) h2'
  simpa [Dist.map_pure] using this

/-- The table content of the block of the `i`-th leaf. -/
theorem table_block (pp : ParamProgs) (lib : FP.FactorLib) (i : ℕ)
    (hi : i < (lib.progs pp).length) :
    ∀ p < ((lib.progs pp)[i]'hi).close.procs.length,
      (FP.table pp lib).getD (FP.blockOff FP.nMain (lib.progs pp) i + p) .skip =
        (((lib.progs pp)[i]'hi).close.procs.getD p .skip).shiftCalls
          (FP.blockOff FP.nMain (lib.progs pp) i) := by
  intro p hp
  have := FP.linkLibs_getD_block (FP.mainProcs (FP.entries pp lib)) FP.nMain
    (FP.mainProcs_length _) (lib.progs pp) i hi p hp
  simpa [FP.table, FP.entries] using this

/-- **A deterministic leaf of the linked table.** -/
theorem lawEx_leafDet (pp : ParamProgs) (i : ℕ) (hi : i < ((FP.stdLib pp).progs pp).length)
    {args arrArgs : List ℕ} {o : ℕ} {fr : Frame} {out : List ℤ} {T0 S0 : ℝ}
    (hdet : (((FP.stdLib pp).progs pp)[i]'hi).DetFr (calleeFrame fr args arrArgs) out T0 S0) :
    LawEx (factorProgram pp).prog.procs
      (.call ((FP.linkLibs FP.nMain ((FP.stdLib pp).progs pp)).2.getD i 0) args arrArgs [] [o])
      fr (fun o' => o'.fr) (Dist.pure (fr.setAr o out)) := by
  rw [FP.linkLibs_snd_getD FP.nMain _ i hi]
  exact lawEx_call_leafDet (table_block pp (FP.stdLib pp) i hi) hdet

end IntegerFactorization
