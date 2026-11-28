import IntegerFactorization.Sec6.ProgLawProcs
import IntegerFactorization.Sec6.ProgLawFinalMath

/-!
# The final stage of `Factor`: sort/group, the check `∏ pᵢ^{eᵢ} = N`, the output

`chkTail` is the tail of `factorS` from the `sortGroup` call on. From any frame whose array `O`
(array 2) is a permutation of the prime factors of `N ≥ 2` and with scalar `0 = N`, it realizes
the point mass at the output word `facWord N` (array `0`).
-/

namespace IntegerFactorization

open Model
open scoped ENNReal

def chkInner : Stmt := forS 13 (FP.C 0) (FP.V 12) (.assign 10 (.mul (FP.V 10) (FP.V 11)))

def factorChkBody : Stmt := FP.seqs [
  .assign 11 (FP.ix 0 (.mul (FP.C 2) (FP.V 8))),
  .assign 12 (FP.ix 0 (.add (.mul (FP.C 2) (FP.V 8)) (FP.C 1))),
  .primeTest 4 (FP.V 11), .assign 9 (FP.andE (FP.V 9) (FP.V 4)), chkInner]

def chkTail : Stmt := FP.seqs [
  .call FP.Idx.sortGroup [] [0, 2] [] [0], .assign 9 (FP.C 1), .assign 10 (FP.C 1),
  forS 8 (FP.C 0) (.div (.len 0) (FP.C 2)) factorChkBody,
  FP.when (FP.notE (FP.andE (FP.V 9) (.eq (FP.V 10) (FP.V 0)))) (.clear 0)]

/-! ### Frame transformers of the loop body -/

def cb1 (f : Frame) : Frame := f.setSc 11 (evalE f (FP.ix 0 (.mul (FP.C 2) (FP.V 8))))
def cb2 (f : Frame) : Frame :=
  f.setSc 12 (evalE f (FP.ix 0 (.add (.mul (FP.C 2) (FP.V 8)) (FP.C 1))))
def cb3 (f : Frame) : Frame :=
  f.setSc 4 (if (evalE f (FP.V 11)).toNat.Prime ∧ 0 ≤ evalE f (FP.V 11) then 1 else 0)
def cb4 (f : Frame) : Frame := f.setSc 9 (evalE f (FP.andE (FP.V 9) (FP.V 4)))
def cbIn (f : Frame) : Frame := f.setSc 10 (evalE f (.mul (FP.V 10) (FP.V 11)))
def cbF (f : Frame) : Frame := (cbIn f).setSc 13 ((cbIn f).getSc 13 + 1)
def cb5 (f : Frame) : Frame := cbF^[(f.getSc 12).toNat] (f.setSc 13 0)
def cbB (f : Frame) : Frame := cb5 (cb4 (cb3 (cb2 (cb1 f))))

theorem cbF_getSc (f : Frame) (x : ℕ) (h10 : x ≠ 10) (h13 : x ≠ 13) :
    (cbF f).getSc x = f.getSc x := by
  simp [cbF, cbIn, evalE, h10, h13]

theorem cbF_getSc10 (f : Frame) : (cbF f).getSc 10 = f.getSc 10 * f.getSc 11 := by
  simp [cbF, cbIn, evalE]

theorem cbF_getAr (f : Frame) (a : ℕ) : (cbF f).getAr a = f.getAr a := by
  simp [cbF, cbIn]

theorem cbF_iter_other (x : ℕ) (h10 : x ≠ 10) (h13 : x ≠ 13) :
    ∀ (j : ℕ) (g : Frame), (cbF^[j] g).getSc x = g.getSc x := by
  intro j
  induction j with
  | zero => intro g; rfl
  | succ j ih => intro g; rw [Function.iterate_succ_apply', cbF_getSc _ _ h10 h13, ih]

theorem cbF_iter_ar (a : ℕ) : ∀ (j : ℕ) (g : Frame), (cbF^[j] g).getAr a = g.getAr a := by
  intro j
  induction j with
  | zero => intro g; rfl
  | succ j ih => intro g; rw [Function.iterate_succ_apply', cbF_getAr, ih]

theorem cbF_iter_10 : ∀ (j : ℕ) (g : Frame),
    (cbF^[j] g).getSc 10 = g.getSc 10 * g.getSc 11 ^ j := by
  intro j
  induction j with
  | zero => intro g; simp
  | succ j ih =>
    intro g
    rw [Function.iterate_succ_apply', cbF_getSc10, ih, cbF_iter_other 11 (by omega) (by omega)]
    ring

theorem cbB_sc8 (f : Frame) : (cbB f).getSc 8 = f.getSc 8 := by
  simp [cbB, cb5, cb1, cb2, cb3, cb4, evalE, cbF_iter_other 8 (by omega) (by omega)]

theorem cbB_sc0 (f : Frame) : (cbB f).getSc 0 = f.getSc 0 := by
  simp [cbB, cb5, cb1, cb2, cb3, cb4, evalE, cbF_iter_other 0 (by omega) (by omega)]

theorem cbB_ar (f : Frame) (a : ℕ) : (cbB f).getAr a = f.getAr a := by
  simp [cbB, cb5, cb1, cb2, cb3, cb4, cbF_iter_ar]

theorem cbB_sc9 (f : Frame) : (cbB f).getSc 9 = f.getSc 9 *
    (if ((f.getAr 0).getD (2 * f.getSc 8).toNat 0).toNat.Prime ∧
      0 ≤ (f.getAr 0).getD (2 * f.getSc 8).toNat 0 then 1 else 0) := by
  simp [cbB, cb5, cb1, cb2, cb3, cb4, evalE, FP.andE, cbF_iter_other 9 (by omega) (by omega)]

theorem cbB_sc10 (f : Frame) : (cbB f).getSc 10 = f.getSc 10 *
    ((f.getAr 0).getD (2 * f.getSc 8).toNat 0) ^
      ((f.getAr 0).getD (2 * f.getSc 8 + 1).toNat 0).toNat := by
  simp [cbB, cb5, cb1, cb2, cb3, cb4, evalE, cbF_iter_10]

theorem lawEx_factorChkBody (procs : List Stmt) (f : Frame) (hnn : 0 ≤ (cb2 (cb1 f)).getSc 12) :
    LawEx procs factorChkBody f (fun o => o.fr) (Dist.pure (cbB f)) := by
  unfold factorChkBody
  simp only [FP.seqs]
  refine lawEx_seq_dl frameProj_fr (lawEx_assign procs 11 _ f) ?_
  refine lawEx_seq_dl frameProj_fr (lawEx_assign procs 12 _ _) ?_
  refine lawEx_seq_dl frameProj_fr (lawEx_primeTest procs 4 _ _) ?_
  refine lawEx_seq_dl frameProj_fr (lawEx_assign procs 9 _ _) ?_
  have hnn' : 0 ≤ (cb4 (cb3 (cb2 (cb1 f)))).getSc 12 := by
    simpa [cb3, cb4] using hnn
  have key := lawEx_forS_iter (procs := procs) 13 (FP.V 12)
    (.assign 10 (.mul (FP.V 10) (FP.V 11))) (cb4 (cb3 (cb2 (cb1 f)))) cbIn
    ((cb4 (cb3 (cb2 (cb1 f)))).getSc 12).toNat
    (fun g => by simp [cbIn])
    (fun j _ => by
      show (cbF^[j] ((cb4 (cb3 (cb2 (cb1 f)))).setSc 13 0)).getSc 12 = _
      rw [cbF_iter_other 12 (by omega) (by omega)]
      simp [Int.toNat_of_nonneg hnn'])
    (fun j _ => lawEx_assign procs 10 _ _)
  exact key

theorem lawEx_chkTail (pp : ParamProgs) (fr : Frame) (N : ℕ) (hN : 2 ≤ N)
    (h0 : fr.getSc 0 = N) (hO : (fr.getAr 2).Perm (pfZ N)) :
    LawEx (factorProgram pp).prog.procs chkTail fr (fun o => o.fr.getAr 0)
      (Dist.pure (FP.facWord N)) := by
  have hproj : FrameProj (fun o : Outcome => o.fr.getAr 0) := fun o o' h => by simp [h]
  have hgw : groupWord (fr.getAr 2) = FP.facWord N :=
    (groupWord_perm hO).trans (groupWord_pfZ N)
  obtain ⟨Ls, hLs⟩ : ∃ Ls : List ℕ, Ls = N.primeFactors.sort (· ≤ ·) := ⟨_, rfl⟩
  obtain ⟨w, hwd⟩ : ∃ w : List ℤ, w = FP.facWord N := ⟨_, rfl⟩
  have hwdef : w = Ls.flatMap fun p : ℕ => [(p : ℤ), (N.factorization p : ℤ)] := by
    rw [hwd, hLs]; rfl
  have hwlen : w.length = 2 * Ls.length := by rw [hwdef]; exact flat_length _ _ _
  have hmemLs : ∀ x ∈ Ls, x ∈ N.primeFactors := fun x hx => by
    rw [hLs] at hx
    exact (Finset.mem_sort _).1 hx
  have hprime : ∀ k (hk : k < Ls.length), (Ls[k]).Prime := fun k hk =>
    Nat.prime_of_mem_primeFactors (hmemLs _ (List.getElem_mem hk))
  have hwj : ∀ j (hj : j < Ls.length), gd w (2 * j) = (Ls[j] : ℤ) ∧
      gd w (2 * j + 1) = (N.factorization Ls[j] : ℤ) := fun j hj => by
    rw [hwdef]; exact flat_getD Ls (fun p => (p : ℤ)) (fun p => (N.factorization p : ℤ)) j hj
  have hs := lawEx_sortGroupP pp fr 2
  rw [hgw, ← hwd] at hs
  unfold chkTail
  simp only [FP.seqs]
  refine lawEx_seq_dl hproj hs ?_
  refine lawEx_assign_seq hproj (fr' := (fr.setAr 0 w).setSc 9 1) rfl ?_
  refine lawEx_assign_seq hproj (fr' := ((fr.setAr 0 w).setSc 9 1).setSc 10 1) rfl ?_
  generalize hf3 : ((fr.setAr 0 w).setSc 9 1).setSc 10 1 = f3
  have hf3_8 : f3.getSc 0 = N ∧ f3.getAr 0 = w ∧ f3.getSc 9 = 1 ∧ f3.getSc 10 = 1 := by
    rw [← hf3]; simp [h0]
  have hinv : ∀ j ≤ Ls.length,
      ((fun f => (cbB f).setSc 8 ((cbB f).getSc 8 + 1))^[j] (f3.setSc 8 0)).getSc 8 = j ∧
      ((fun f => (cbB f).setSc 8 ((cbB f).getSc 8 + 1))^[j] (f3.setSc 8 0)).getAr 0 = w ∧
      ((fun f => (cbB f).setSc 8 ((cbB f).getSc 8 + 1))^[j] (f3.setSc 8 0)).getSc 9 = 1 ∧
      ((fun f => (cbB f).setSc 8 ((cbB f).getSc 8 + 1))^[j] (f3.setSc 8 0)).getSc 10 =
        pw N Ls j ∧
      ((fun f => (cbB f).setSc 8 ((cbB f).getSc 8 + 1))^[j] (f3.setSc 8 0)).getSc 0 = N := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨a, b, c, d⟩ := hf3_8
      simp [a, b, c, d, pw]
    | succ j ih =>
      intro hj
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih (by omega)
      have hjl : j < Ls.length := by omega
      obtain ⟨e1, e2⟩ := hwj j hjl
      rw [Function.iterate_succ_apply']
      generalize ((fun f => (cbB f).setSc 8 ((cbB f).getSc 8 + 1))^[j] (f3.setSc 8 0)) = f at *
      have t1 : (2 * (j : ℤ)).toNat = 2 * j := by omega
      have t2 : (2 * (j : ℤ) + 1).toNat = 2 * j + 1 := by omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [cbB_sc8, i1]
      · simp [cbB_ar, i2]
      · simp [cbB_sc9, i1, i2, i3, t1, e1, hprime j hjl]
      · simp [cbB_sc10, i1, i2, i4, t1, t2, e1, e2, pw_succ N Ls j hjl]
      · simp [cbB_sc0, i5]
  have key := lawEx_forS_iter (procs := (factorProgram pp).prog.procs) 8
    (.div (.len 0) (FP.C 2)) factorChkBody f3 cbB Ls.length cbB_sc8 ?_ ?_
  · refine lawEx_seq_dl hproj key ?_
    obtain ⟨i1, i2, i3, i4, i5⟩ := hinv Ls.length le_rfl
    generalize ((fun f => (cbB f).setSc 8 ((cbB f).getSc 8 + 1))^[Ls.length] (f3.setSc 8 0)) = f
      at *
    have hpw : pw N Ls Ls.length = N := by
      rw [hLs]; exact pw_full N (by omega)
    unfold FP.when
    refine lawEx_ite hproj ?_
    have hc : ¬ evalE f (FP.notE (FP.andE (FP.V 9) (.eq (FP.V 10) (FP.V 0)))) ≠ 0 := by
      simp [evalE, FP.notE, FP.andE, i3, i4, i5, hpw]
    rw [ite_eq_right hc]
    have := (lawEx_skip (factorProgram pp).prog.procs f).map (fun f => f.getAr 0)
    rw [← hwd]
    simpa [i2] using this
  · intro j hj
    obtain ⟨i1, i2, i3, i4, i5⟩ := hinv j hj
    simp only [evalE]
    rw [i2, hwlen]
    simp
  · intro j hj
    obtain ⟨i1, i2, i3, i4, i5⟩ := hinv j hj.le
    refine lawEx_factorChkBody _ _ ?_
    obtain ⟨e1, e2⟩ := hwj j hj
    have t2 : (2 * (j : ℤ) + 1).toNat = 2 * j + 1 := by omega
    simp [cb2, cb1, evalE, i1, i2, t2, e2]

theorem procs_factor (pp : ParamProgs) :
    (factorProgram pp).prog.procs.getD FP.Idx.factor .skip =
      FP.factorS (FP.entries pp (FP.stdLib pp)) := by
  show (FP.table pp (FP.stdLib pp)).getD 0 .skip = _
  rw [FP.table_getD_main pp _ (by decide)]
  rfl

/-- A `LawEx` of the main statement of `Factor` with output a point mass gives `FactorLawAt`. -/
theorem factorLawAt_of_lawEx (pp : ParamProgs) (N : ℕ) (o : List ℤ)
    (ho : encodeOut o = encodeFactorization N)
    (h : LawEx (factorProgram pp).prog.procs (FP.factorS (FP.entries pp (FP.stdLib pp)))
      ⟨[(N : ℤ)], []⟩ (fun o => o.fr.getAr 0) (Dist.pure o)) :
    FactorLawAt pp N := by
  obtain ⟨T, S, h⟩ := h
  refine ⟨Dist.pure o, T, S, ENNReal.natCast_lt_top S, ?_, Dist.all_pure ho⟩
  show LawSpec (factorProgram pp).prog.procs
    ((factorProgram pp).prog.procs.getD FP.Idx.factor .skip) _ _ _ _ _
  rw [procs_factor]
  exact h

end IntegerFactorization
