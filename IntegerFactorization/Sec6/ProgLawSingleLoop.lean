import IntegerFactorization.Sec6.ProgLawPost
import IntegerFactorization.Sec6.ProgLawProcs
import IntegerFactorization.Sec6.DescentLawLeafCall
import IntegerFactorization.Sec6.Phase

/-!
# The program `SingleSplit` (program-semantics work, Sec. 6)

`singleSplitS` (Sec6/FactorProgramProcs.lean), analysed with the `LawP` calculus
(Sec6/ProgLawPost.lean). The only random steps are the calls of the outer phase; their output is
verified (`btw 1 g N ∧ N % g = 0`) before it is accepted, and trial division is the fallback, so
only the existence of a law with finite space for the phase is used (`hph`).
-/

namespace IntegerFactorization

open Model IntegerFactorization.Phase
open scoped ENNReal

/-- The phase-loop invariant (`cap` the value of register `cap`): `N` and `cap` are constant, the
output array is empty, and `dd` is `0` or a proper divisor. -/
def SsInv (N : ℕ) (C : ℤ) (f : Frame) : Prop :=
  f.getSc 0 = (N : ℤ) ∧ f.getSc 2 = C ∧ f.getAr 0 = [] ∧
    (f.getSc 4 = 0 ∨ ∃ g : ℕ, f.getSc 4 = (g : ℤ) ∧ Proper N g)

/-- State after `clear 0`, `params`, and the five assignments. -/
def SsPre (pp : ParamProgs) (N : ℕ) (f : Frame) : Prop :=
  f.getSc 0 = (N : ℤ) ∧ f.getAr 0 = [] ∧ f.getSc 4 = 0 ∧ f.getSc 3 = 0 ∧
    (f.getSc 1 ≠ 0 ↔ (pp.toParams N).Valid)

theorem procs_singleSplit (pp : ParamProgs) :
    (factorProgram pp).prog.procs.getD FP.Idx.singleSplit .skip =
      FP.singleSplitS (FP.entries pp (FP.stdLib pp)) := by
  show (FP.table pp (FP.stdLib pp)).getD 1 .skip = _
  rw [FP.table_getD_main pp _ (by decide)]
  rfl

section ss
variable (pp : ParamProgs)

/-- `clear 0`, `params`, the assignments of `valid`, `cap`, `dd`, `k`. -/
theorem ss_pre (K : ℝ) (hpp : pp.Good K) (N : ℕ) (hN : Nalg < N) (rest : Stmt) {Q : Frame → Prop}
    (hrest : ∀ f, SsPre pp N f → LawP (factorProgram pp).prog.procs rest f Q) :
    LawP (factorProgram pp).prog.procs
      (.seq (.clear 0)
        (.seq (FP.callA (FP.entries pp (FP.stdLib pp)).params [FP.RS.N] FP.RS.prm)
          (.seq (.assign FP.RS.valid (FP.ix FP.RS.prm (FP.C FP.PW.valid)))
            (.seq (.assign FP.RS.cap (FP.ix FP.RS.prm (FP.C FP.PW.phaseCap)))
              (.seq (.assign FP.RS.dd (FP.C 0))
                (.seq (.assign FP.RS.k (FP.C 0)) rest))))))
      (⟨[(N : ℤ)], []⟩ : Frame) Q := by
  sorry

/-- The phase loop. -/
theorem ss_loop (N : ℕ) (hN : Nalg < N)
    (hph : ∃ (d : Dist (List ℤ)) (T S : ℝ≥0∞), S < ⊤ ∧
        LawSpec (factorProgram pp).phaseP.procs
          ((factorProgram pp).phaseP.procs.getD (factorProgram pp).phaseP.main .skip)
          ⟨[(N : ℤ)], []⟩ (fun o => o.fr.getAr 0) d T S)
    (f : Frame) (h0 : SsInv N (f.getSc 2) f) :
    LawP (factorProgram pp).prog.procs
      (.while (FP.andE (.eq (FP.V FP.RS.dd) (FP.C 0)) (.lt (FP.V FP.RS.k) (FP.V FP.RS.cap)))
        (FP.seqs [
          FP.callA FP.Idx.outerPhase [FP.RS.N] FP.RS.tmp,
          FP.when (.lt (FP.C 0) (.len FP.RS.tmp)) (FP.seqs [
            .assign FP.RS.g (FP.ix FP.RS.tmp (FP.C 0)),
            FP.when (FP.andE (FP.btw (FP.C 1) (FP.V FP.RS.g) (FP.V FP.RS.N))
                (.eq (.mod (FP.V FP.RS.N) (FP.V FP.RS.g)) (FP.C 0)))
              (.assign FP.RS.dd (FP.V FP.RS.g))]),
          .assign FP.RS.k (.add (FP.V FP.RS.k) (FP.C 1))])) f
      (fun b => SsInv N (f.getSc 2) b) := by
  sorry

/-- The tail: trial division if no divisor was found, then `push 0 dd`. -/
theorem ss_end (N : ℕ) (hodd : Odd N) (hnp : ¬ N.Prime) (hN : Nalg < N) (f : Frame)
    (h : f.getSc 0 = (N : ℤ) ∧ f.getAr 0 = [] ∧
      (f.getSc 4 = 0 ∨ ∃ g : ℕ, f.getSc 4 = (g : ℤ) ∧ Proper N g)) :
    LawP (factorProgram pp).prog.procs
      (.seq (FP.when (.eq (FP.V FP.RS.dd) (FP.C 0)) (FP.seqs [
          .assign FP.RS.lo (FP.C 3), .assign FP.RS.hi (.sub (FP.V FP.RS.N) (FP.C 2)),
          .assign FP.RS.step (FP.C 2),
          FP.callA FP.Idx.trialDiv [FP.RS.N, FP.RS.lo, FP.RS.hi, FP.RS.step] FP.RS.tmp,
          FP.when (.lt (FP.C 0) (.len FP.RS.tmp))
            (.assign FP.RS.dd (FP.ix FP.RS.tmp (FP.C 0)))]))
        (.push 0 (FP.V FP.RS.dd))) f
      (fun b => ∃ g : ℕ, b.getAr 0 = [(g : ℤ)] ∧ Proper N g) := by
  sorry

end ss

end IntegerFactorization
