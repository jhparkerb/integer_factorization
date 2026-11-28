import IntegerFactorization.Sec6.DescentLawLeafCall

/-!
# Sampler leaf calls, in the `LawEx` calculus (program-semantics work, Sec. 6)

`lawEx_call_leafProb`: the finite-space (`LawEx`) form of `lawSpec_call_leafProb`; and
`lawEx_leafProb`: its instance on the table of `factorProgram pp`, for the `i`-th leaf of
`(FP.stdLib pp).progs pp` (companion of `lawEx_leafDet`).
-/

namespace IntegerFactorization

open Model
open scoped ENNReal

theorem lawEx_call_leafProb {T : List Stmt} {q : Prog} {k : ℕ}
    (hT : ∀ p < q.close.procs.length,
      T.getD (k + p) .skip = (q.close.procs.getD p .skip).shiftCalls k)
    {args arrArgs : List ℕ} {o : ℕ} {fr : Frame} {d : Dist (List ℤ)} {Tq Sq : ℝ≥0∞}
    (hSq : Sq ≠ ⊤) (hv : d.Valid) (hh : ∀ ω, q.HaltsFr (calleeFrame fr args arrArgs) ω)
    (hp : ∀ A : Set (List ℤ), q.probFr (calleeFrame fr args arrArgs) A =
      ENNReal.ofReal (d.prob (· ∈ A)))
    (ht : q.expTimeFr (calleeFrame fr args arrArgs) ≤ Tq)
    (hs : (q.worstSpaceFr (calleeFrame fr args arrArgs) : ℝ≥0∞) ≤ Sq) :
    LawEx T (.call (k + q.close.main) args arrArgs [] [o]) fr (fun o' => o'.fr)
      (d.map fun l => fr.setAr o l) := by
  classical
  have hmain : q.close.main < q.close.procs.length := by
    simp only [Prog.close, List.length_append, List.length_map, List.length_singleton]
    split_ifs <;> omega
  have h1 : LawSpec q.close.procs (q.close.procs.getD q.close.main .skip)
      (calleeFrame fr args arrArgs) (fun o => o.fr.getAr 0) d Tq Sq :=
    lawSpec_of_probFr q.close _ hv (fun ω => (Prog.haltsFr_close q _ ω).2 (hh ω))
      (fun A => (Prog.probFr_close q _ A).trans (hp A))
      ((Prog.expTimeFr_close q _).le.trans ht)
      (by rw [Prog.worstSpaceFr_close]; exact hs)
  have h2 := lawSpec_block (T := T) (k := k) hT (Prog.close_callsBelow q)
    (Prog.close_callsBelow q _ hmain) h1
  rw [← hT _ hmain] at h2
  obtain ⟨Fo, hFo⟩ := ENNReal.exists_nat_gt hSq
  have h2' : LawEx T (T.getD (k + q.close.main) .skip) (calleeFrame fr args arrArgs)
      (fun o => o.fr.getAr 0) d := ⟨_, Fo, h2.mono le_rfl hFo.le⟩
  exact lawEx_call_out (procs := T) (p := k + q.close.main) (args := args)
    (arrArgs := arrArgs) (rets := []) (arrRets := [o]) (fr := fr) (g := fun f => f.getAr 0)
    (ρ := fun l => fr.setAr o l) (fun c => retFrame_out fr c o) (proj := fun f => f)
    (dg := d) h2'

/-- **A sampler leaf of the linked table.** -/
theorem lawEx_leafProb (pp : ParamProgs) (i : ℕ) (hi : i < ((FP.stdLib pp).progs pp).length)
    {args arrArgs : List ℕ} {o : ℕ} {fr : Frame} {d : Dist (List ℤ)} {Tq Sq : ℝ≥0∞}
    (hSq : Sq ≠ ⊤) (hv : d.Valid)
    (hh : ∀ ω, (((FP.stdLib pp).progs pp)[i]'hi).HaltsFr (calleeFrame fr args arrArgs) ω)
    (hp : ∀ A : Set (List ℤ), (((FP.stdLib pp).progs pp)[i]'hi).probFr
      (calleeFrame fr args arrArgs) A = ENNReal.ofReal (d.prob (· ∈ A)))
    (ht : (((FP.stdLib pp).progs pp)[i]'hi).expTimeFr (calleeFrame fr args arrArgs) ≤ Tq)
    (hs : ((((FP.stdLib pp).progs pp)[i]'hi).worstSpaceFr (calleeFrame fr args arrArgs) :
      ℝ≥0∞) ≤ Sq) :
    LawEx (factorProgram pp).prog.procs
      (.call ((FP.linkLibs FP.nMain ((FP.stdLib pp).progs pp)).2.getD i 0) args arrArgs [] [o])
      fr (fun o' => o'.fr) (d.map fun l => fr.setAr o l) := by
  rw [FP.linkLibs_snd_getD FP.nMain _ i hi]
  exact lawEx_call_leafProb (table_block pp (FP.stdLib pp) i hi) hSq hv hh hp ht hs

end IntegerFactorization
