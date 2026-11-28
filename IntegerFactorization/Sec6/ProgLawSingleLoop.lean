import IntegerFactorization.Sec6.ProgLawPost
import IntegerFactorization.Sec6.ProgLawProcs
import IntegerFactorization.Sec6.DescentLawLeafCall
import IntegerFactorization.Sec6.Phase
import IntegerFactorization.Sec6.ProgLawArith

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
  classical
  obtain ⟨hh, hspec⟩ := Classical.choose_spec (params_spec pp)
  obtain ⟨K', hK'⟩ := hspec K hpp
  refine lawP_clear_seq ?_
  have hcf : calleeFrame ((⟨[(N : ℤ)], []⟩ : Frame).setAr 0 []) [FP.RS.N] [] =
      ⟨[(N : ℤ)], []⟩ := by
    simp [calleeFrame, FP.RS.N, Frame.getSc]
  refine lawP_seq (lawP_of_pure (P := fun a => a = _)
    (lawEx_leafDet pp 1 (by simp [FP.FactorLib.progs]) (args := [FP.RS.N]) (arrArgs := [])
      (o := FP.RS.prm) (out := FP.paramWord (pp.toParams N)) (T0 := Real.logb 2 N ^ K')
      (S0 := Real.logb 2 N ^ K') (by rw [hcf]; exact hK' N hN)) rfl) ?_
  rintro _ rfl
  refine lawP_assign_seq (lawP_assign_seq (lawP_assign_seq (lawP_assign_seq (hrest _ ?_))))
  have hv : (FP.paramWord (pp.toParams N)).getD 0 0 =
      (if (pp.toParams N).Valid then (1 : ℤ) else 0) := by
    simp [FP.paramWord]
  have e0 : ({ sc := [(N : ℤ)] } : Frame).getSc 0 = N := rfl
  simp [evalE, FP.RS.valid, FP.RS.cap, FP.RS.dd, FP.RS.k, FP.RS.prm, hv, SsPre, e0]
  rw [show gd (FP.paramWord (pp.toParams N)) 0 =
    (if (pp.toParams N).Valid then (1 : ℤ) else 0) from hv]
  split_ifs with h <;> simp [h]

theorem ss_check {N : ℕ} {g0 : ℤ} (h : 1 < g0 ∧ g0 < N ∧ (N : ℤ) % g0 = 0) :
    ∃ g : ℕ, g0 = (g : ℤ) ∧ Proper N g := by
  obtain ⟨h1, h2, h3⟩ := h
  lift g0 to ℕ using (by omega)
  exact ⟨g0, rfl, by omega, by omega, Int.natCast_dvd_natCast.1 (Int.dvd_of_emod_eq_zero h3)⟩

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
  obtain ⟨dl, T, S, hS, hlaw⟩ := hph
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hS.ne
  have hLE : LawEx (factorProgram pp).prog.procs
      (((factorProgram pp).prog.procs).getD FP.Idx.outerPhase .skip)
      (⟨[(N : ℤ)], []⟩ : Frame) (fun o => o.fr.getAr 0) dl :=
    ⟨T, n, hlaw.mono le_rfl hn.le⟩
  refine (lawP_while (SsInv N (f.getSc 2)) (fun b => (f.getSc 2 - b.getSc 3).toNat) ?_ ?_ f h0).mono
    fun b hb => hb.1
  · rintro a ⟨ha0, ha2, ha3, ha4⟩ hv
    have : ¬ a.getSc 3 < a.getSc 2 := by omega
    simp [evalE, FP.andE, FP.RS.k, FP.RS.cap, this]
  · rintro a ⟨ha0, ha2, ha3, ha4⟩ hc
    have hc' : a.getSc 4 = 0 ∧ a.getSc 3 < a.getSc 2 := by
      simp only [evalE, FP.andE, FP.RS.k, FP.RS.cap, FP.RS.dd, FP.V, FP.C] at hc
      by_cases h4 : a.getSc 4 = 0 <;> by_cases h5 : a.getSc 3 < a.getSc 2 <;>
        simp [h4, h5] at hc ⊢
    have hcf : calleeFrame a [FP.RS.N] [] = ⟨[(N : ℤ)], []⟩ := by
      simp only [calleeFrame, List.map_cons, List.map_nil, FP.RS.N, ha0]
    simp only [FP.seqs, FP.when]
    refine lawP_seq (lawP_call_ret (o := FP.RS.tmp) (by rw [← hcf] at hLE; exact hLE)) ?_
    rintro f' ⟨l, hl, rfl⟩
    refine lawP_seq (P1 := fun b => b.getSc 0 = (N : ℤ) ∧ b.getSc 2 = f.getSc 2 ∧
      b.getAr 0 = [] ∧ b.getSc 3 = a.getSc 3 ∧
      (b.getSc 4 = 0 ∨ ∃ g : ℕ, b.getSc 4 = (g : ℤ) ∧ Proper N g)) ?_ ?_
    · cases l with
      | nil =>
        exact lawP_when_neg (by simp [evalE]) ⟨by simpa using ha0, by simpa using ha2,
          by simpa using ha3, by simp, by simpa using ha4⟩
      | cons g0 rest =>
        refine lawP_when_pos (by simp [evalE]) (lawP_assign_seq ?_)
        by_cases hch : 1 < g0 ∧ g0 < N ∧ (N : ℤ) % g0 = 0
        · obtain ⟨g, hg, hP⟩ := ss_check hch
          obtain ⟨c1, c2, c3⟩ := hch
          refine lawP_when_pos ?_ (lawP_assign ?_)
          · simp [evalE, FP.andE, FP.btw, FP.RS.g, FP.RS.N, FP.RS.tmp, ha0, c1, c2, c3]
          · simp [evalE, FP.RS.g, FP.RS.dd, FP.RS.tmp]
            exact ⟨ha0, ha2, ha3, Or.inr ⟨g, hg, hP⟩⟩
        · refine lawP_when_neg ?_ ?_
          · simp [evalE, FP.andE, FP.btw, FP.RS.g, FP.RS.N, FP.RS.tmp, ha0]
            intro hd hlt
            by_contra h
            exact hch ⟨by omega, hlt, Int.emod_eq_zero_of_dvd hd⟩
          · simp
            exact ⟨ha0, ha2, ha3, ha4⟩
    · rintro b ⟨b0, b2, b3, b4, b5⟩
      refine lawP_assign ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simpa [FP.RS.k] using b0
      · simpa [FP.RS.k] using b2
      · simpa [FP.RS.k] using b3
      · simpa [FP.RS.k] using b5
      · simp [evalE, FP.RS.k, b4]
        omega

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
  have hN2 : 2 ≤ N := by
    have : 1 ≤ Nalg := Nat.one_le_two_pow
    omega
  obtain ⟨h0, h1, h2⟩ := h
  refine lawP_seq (P1 := fun b => b.getSc 0 = (N : ℤ) ∧ b.getAr 0 = [] ∧
      ∃ g : ℕ, b.getSc 4 = (g : ℤ) ∧ Proper N g) ?_ ?_
  · by_cases hd : f.getSc 4 = 0
    · refine lawP_when_pos (by simp [evalE, hd]) ?_
      simp only [FP.seqs, FP.when]
      refine lawP_assign_seq ?_
      refine lawP_assign_seq ?_
      refine lawP_assign_seq ?_
      refine lawP_seq (lawP_of_pure (P := fun a => a = _)
        (lawEx_trialDivP pp _ 0 6 7 8 2 (by simp [evalE])) rfl) ?_
      rintro _ rfl
      obtain ⟨t, ht1, ht2⟩ := (td_proper N hodd hnp hN2 ((N : ℤ) - 2)).2 le_rfl
      simp [evalE, FP.RS.lo, FP.RS.hi, FP.RS.step, FP.RS.N, FP.RS.tmp, FP.RS.dd, h0, ht1]
      refine lawP_when_pos (by simp [evalE]) (lawP_assign ?_)
      simp [evalE, FP.RS.tmp, FP.RS.dd, h0, h1, FP.RS.N, FP.RS.hi, FP.RS.lo, FP.RS.step]
      exact ht2
    · rcases h2 with h2 | h2
      · exact absurd h2 hd
      · obtain ⟨g, hg1, hg2⟩ := h2
        exact lawP_when_neg (by simp [evalE, hd]) ⟨h0, h1, g, hg1, hg2⟩
  · rintro b ⟨hb0, hb1, g, hg1, hg2⟩
    refine lawP_push ⟨g, ?_, hg2⟩
    simp [evalE, hb1, hg1]

end ss

end IntegerFactorization
