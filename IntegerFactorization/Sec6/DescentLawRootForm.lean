import IntegerFactorization.Sec6.DescentLawRootBase
import IntegerFactorization.Sec6.DescentLawNode

/-!
# `formEval` into `n_alg`, `n′_alg` (Sec. 6)

`det_formEval` (Sec6/DescentLawAccept.lean) for the destination registers `nalg`, `nalg2` of the
root trial (it is stated for `fi`).
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

theorem det_formEvalN1 (pp : ParamProgs) (X : DescCtx) (q₀ : ℕ) (w : ℤ × ℤ)
    (hform : ∀ (c : X.C.Vec) (a b : ℤ), ∃ T0 S0 : ℝ, (FP.stdLib pp).formEval.DetFr
      ⟨[], [X.C.input ++ X.C.encVec c ++ [a, b]]⟩ [X.C.f c a b] T0 S0)
    (s : Side) (f : Frame) (hd : f.getSc FP.RN.d = X.C.P.d) (ha : f.getSc FP.RN.a = w.1)
    (hb : f.getSc FP.RN.b = w.2)
    (hctx : f.getAr FP.RN.ctx = FactorProgram.descentInput X.C q₀ X.c₁ X.c₂) :
    ∃ f', DetE (PR pp) (FP.formEvalS (LIx pp) (FP.C (encodeSide s)) FP.RN.nalg) f f' ∧
      f'.getSc FP.RN.nalg = X.fs s w ∧ Pres [FP.RN.i, FP.RN.nalg] [FP.RN.fin, FP.RN.tmp] f f' := by
  obtain ⟨T0, S0, hdet⟩ := hform (X.vec s) w.1 w.2
  have hlen := descentInput_length X q₀
  -- step 1: clear fin
  have s1 := DetE.clear (procs := PR pp) FP.RN.fin f
  set g1 := f.setAr FP.RN.fin [] with hg1
  have P1 : Pres [] [FP.RN.fin] f g1 := Pres.setAr _ _ _
  -- step 2: the input prefix
  obtain ⟨g2, s2, e2, p2⟩ := appendRange_det (procs := PR pp) FP.RN.fin FP.RN.ctx FP.RN.i
    (FP.C 0) (.add (FP.V FP.RN.d) (FP.C 3)) g1 0 (X.C.P.d + 3) (Nat.zero_le _) (by decide)
    (by simp [FP.C, evalE]) (by simp [hg1, hctx, hlen]; omega)
    (fun f' h1 _ => by simp [evalE, FP.V, FP.C, h1 FP.RN.d (by decide), hg1, hd])
  have fin2 : g2.getAr FP.RN.fin = X.C.input := by
    rw [e2]; simp [hg1, hctx, descentInput_take]
  have P2 : Pres [FP.RN.i] [FP.RN.fin] f g2 := (P1.trans p2).mono (by simp) (by simp)
  have d2 : g2.getSc FP.RN.d = X.C.P.d := by rw [P2.1 _ (by decide), hd]
  have ctx2 : g2.getAr FP.RN.ctx = FactorProgram.descentInput X.C q₀ X.c₁ X.c₂ := by
    rw [P2.2 _ (by decide), hctx]
  -- step 3: the vector
  have hL : evalE g2 (FP.coffE (FP.C (encodeSide s))) =
      ((X.C.P.d + 4 + (encodeSide s).toNat * (X.C.P.d + 1) : ℕ) : ℤ) := by
    cases s <;> simp [FP.coffE, FP.C, FP.V, evalE, encodeSide, d2]
  obtain ⟨g3, s3, e3, p3⟩ := appendRange_det (procs := PR pp) FP.RN.fin FP.RN.ctx FP.RN.i
    (FP.coffE (FP.C (encodeSide s)))
    (.add (FP.coffE (FP.C (encodeSide s))) (.add (FP.V FP.RN.d) (FP.C 1))) g2
    (X.C.P.d + 4 + (encodeSide s).toNat * (X.C.P.d + 1)) (X.C.P.d + 4 +
      (encodeSide s).toNat * (X.C.P.d + 1) + (X.C.P.d + 1)) (by omega) (by decide)
    hL (by rw [ctx2, hlen]; cases s <;> simp [encodeSide] <;> omega)
    (fun f' h1 _ => by
      have hd' : f'.getSc FP.RN.d = X.C.P.d := by rw [h1 _ (by decide), d2]
      cases s <;> simp [FP.coffE, FP.C, FP.V, evalE, encodeSide, hd'])
  have fin3 : g3.getAr FP.RN.fin = X.C.input ++ X.C.encVec (X.vec s) := by
    rw [e3, fin2, ctx2, Nat.add_sub_cancel_left, descentInput_slice]
  have P3 : Pres [FP.RN.i] [FP.RN.fin] f g3 := (P2.trans p3).mono (by simp) (by simp)
  -- steps 4, 5: the pair
  have s4 := DetE.push (procs := PR pp) FP.RN.fin (FP.V FP.RN.a) g3
  set g4 := g3.setAr FP.RN.fin (g3.getAr FP.RN.fin ++ [evalE g3 (FP.V FP.RN.a)]) with hg4
  have ea : evalE g3 (FP.V FP.RN.a) = w.1 := by
    simp [evalE, FP.V, P3.1 FP.RN.a (by decide), ha]
  have s5 := DetE.push (procs := PR pp) FP.RN.fin (FP.V FP.RN.b) g4
  set g5 := g4.setAr FP.RN.fin (g4.getAr FP.RN.fin ++ [evalE g4 (FP.V FP.RN.b)]) with hg5
  have eb : evalE g4 (FP.V FP.RN.b) = w.2 := by
    simp [evalE, FP.V, hg4, P3.1 FP.RN.b (by decide), hb]
  have fin4 : g4.getAr FP.RN.fin = X.C.input ++ X.C.encVec (X.vec s) ++ [w.1] := by
    rw [hg4]; simp only [Frame.getAr_setAr, ite_true, fin3, ea]
  have fin5 : g5.getAr FP.RN.fin = X.C.input ++ X.C.encVec (X.vec s) ++ [w.1, w.2] := by
    rw [hg5]; simp only [Frame.getAr_setAr, ite_true, fin4, eb]; simp
  -- step 6: the leaf call
  have hcf : calleeFrame g5 [] [FP.RN.fin] =
      ⟨[], [X.C.input ++ X.C.encVec (X.vec s) ++ [w.1, w.2]]⟩ := by
    simp [calleeFrame, fin5]
  have s6 : DetE (PR pp) (FP.callB (LIx pp).formEval FP.RN.fin FP.RN.tmp) g5
      (g5.setAr FP.RN.tmp [X.C.f (X.vec s) w.1 w.2]) := by
    have hi : 13 < ((FP.stdLib pp).progs pp).length := by simp [FP.FactorLib.progs]
    exact lawEx_leafDet pp 13 hi (args := []) (arrArgs := [FP.RN.fin]) (o := FP.RN.tmp)
      (fr := g5) (out := [X.C.f (X.vec s) w.1 w.2]) (T0 := T0) (S0 := S0)
      (by rw [hcf]; exact hdet)
  set g6 := g5.setAr FP.RN.tmp [X.C.f (X.vec s) w.1 w.2] with hg6
  have s7 := DetE.assign (procs := PR pp) FP.RN.nalg (FP.ix FP.RN.tmp (FP.C 0)) g6
  have e7 : evalE g6 (FP.ix FP.RN.tmp (FP.C 0)) = X.fs s w := by
    simp [evalE, FP.ix, FP.C, hg6, DescCtx.fs]
  rw [e7] at s7
  refine ⟨g6.setSc FP.RN.nalg (X.fs s w), ?_, ?_, ?_⟩
  · exact DetE.seqs_cons (by simp) s1 (DetE.seqs_cons (by simp) s2 (DetE.seqs_cons (by simp) s3
      (DetE.seqs_cons (by simp) s4 (DetE.seqs_cons (by simp) s5
        (DetE.seqs_cons (by simp) s6 s7)))))
  · simp
  · have := ((((P3.trans (Pres.setAr FP.RN.fin _ g3)).trans (Pres.setAr FP.RN.fin _ g4)).trans
      (Pres.setAr FP.RN.tmp _ g5)).trans (Pres.setSc FP.RN.nalg (X.fs s w) g6))
    exact this.mono (by simp) (by simp)

theorem det_formEvalN2 (pp : ParamProgs) (X : DescCtx) (q₀ : ℕ) (w : ℤ × ℤ)
    (hform : ∀ (c : X.C.Vec) (a b : ℤ), ∃ T0 S0 : ℝ, (FP.stdLib pp).formEval.DetFr
      ⟨[], [X.C.input ++ X.C.encVec c ++ [a, b]]⟩ [X.C.f c a b] T0 S0)
    (s : Side) (f : Frame) (hd : f.getSc FP.RN.d = X.C.P.d) (ha : f.getSc FP.RN.a = w.1)
    (hb : f.getSc FP.RN.b = w.2)
    (hctx : f.getAr FP.RN.ctx = FactorProgram.descentInput X.C q₀ X.c₁ X.c₂) :
    ∃ f', DetE (PR pp) (FP.formEvalS (LIx pp) (FP.C (encodeSide s)) FP.RN.nalg2) f f' ∧
      f'.getSc FP.RN.nalg2 = X.fs s w ∧
      Pres [FP.RN.i, FP.RN.nalg2] [FP.RN.fin, FP.RN.tmp] f f' := by
  obtain ⟨T0, S0, hdet⟩ := hform (X.vec s) w.1 w.2
  have hlen := descentInput_length X q₀
  -- step 1: clear fin
  have s1 := DetE.clear (procs := PR pp) FP.RN.fin f
  set g1 := f.setAr FP.RN.fin [] with hg1
  have P1 : Pres [] [FP.RN.fin] f g1 := Pres.setAr _ _ _
  -- step 2: the input prefix
  obtain ⟨g2, s2, e2, p2⟩ := appendRange_det (procs := PR pp) FP.RN.fin FP.RN.ctx FP.RN.i
    (FP.C 0) (.add (FP.V FP.RN.d) (FP.C 3)) g1 0 (X.C.P.d + 3) (Nat.zero_le _) (by decide)
    (by simp [FP.C, evalE]) (by simp [hg1, hctx, hlen]; omega)
    (fun f' h1 _ => by simp [evalE, FP.V, FP.C, h1 FP.RN.d (by decide), hg1, hd])
  have fin2 : g2.getAr FP.RN.fin = X.C.input := by
    rw [e2]; simp [hg1, hctx, descentInput_take]
  have P2 : Pres [FP.RN.i] [FP.RN.fin] f g2 := (P1.trans p2).mono (by simp) (by simp)
  have d2 : g2.getSc FP.RN.d = X.C.P.d := by rw [P2.1 _ (by decide), hd]
  have ctx2 : g2.getAr FP.RN.ctx = FactorProgram.descentInput X.C q₀ X.c₁ X.c₂ := by
    rw [P2.2 _ (by decide), hctx]
  -- step 3: the vector
  have hL : evalE g2 (FP.coffE (FP.C (encodeSide s))) =
      ((X.C.P.d + 4 + (encodeSide s).toNat * (X.C.P.d + 1) : ℕ) : ℤ) := by
    cases s <;> simp [FP.coffE, FP.C, FP.V, evalE, encodeSide, d2]
  obtain ⟨g3, s3, e3, p3⟩ := appendRange_det (procs := PR pp) FP.RN.fin FP.RN.ctx FP.RN.i
    (FP.coffE (FP.C (encodeSide s)))
    (.add (FP.coffE (FP.C (encodeSide s))) (.add (FP.V FP.RN.d) (FP.C 1))) g2
    (X.C.P.d + 4 + (encodeSide s).toNat * (X.C.P.d + 1)) (X.C.P.d + 4 +
      (encodeSide s).toNat * (X.C.P.d + 1) + (X.C.P.d + 1)) (by omega) (by decide)
    hL (by rw [ctx2, hlen]; cases s <;> simp [encodeSide] <;> omega)
    (fun f' h1 _ => by
      have hd' : f'.getSc FP.RN.d = X.C.P.d := by rw [h1 _ (by decide), d2]
      cases s <;> simp [FP.coffE, FP.C, FP.V, evalE, encodeSide, hd'])
  have fin3 : g3.getAr FP.RN.fin = X.C.input ++ X.C.encVec (X.vec s) := by
    rw [e3, fin2, ctx2, Nat.add_sub_cancel_left, descentInput_slice]
  have P3 : Pres [FP.RN.i] [FP.RN.fin] f g3 := (P2.trans p3).mono (by simp) (by simp)
  -- steps 4, 5: the pair
  have s4 := DetE.push (procs := PR pp) FP.RN.fin (FP.V FP.RN.a) g3
  set g4 := g3.setAr FP.RN.fin (g3.getAr FP.RN.fin ++ [evalE g3 (FP.V FP.RN.a)]) with hg4
  have ea : evalE g3 (FP.V FP.RN.a) = w.1 := by
    simp [evalE, FP.V, P3.1 FP.RN.a (by decide), ha]
  have s5 := DetE.push (procs := PR pp) FP.RN.fin (FP.V FP.RN.b) g4
  set g5 := g4.setAr FP.RN.fin (g4.getAr FP.RN.fin ++ [evalE g4 (FP.V FP.RN.b)]) with hg5
  have eb : evalE g4 (FP.V FP.RN.b) = w.2 := by
    simp [evalE, FP.V, hg4, P3.1 FP.RN.b (by decide), hb]
  have fin4 : g4.getAr FP.RN.fin = X.C.input ++ X.C.encVec (X.vec s) ++ [w.1] := by
    rw [hg4]; simp only [Frame.getAr_setAr, ite_true, fin3, ea]
  have fin5 : g5.getAr FP.RN.fin = X.C.input ++ X.C.encVec (X.vec s) ++ [w.1, w.2] := by
    rw [hg5]; simp only [Frame.getAr_setAr, ite_true, fin4, eb]; simp
  -- step 6: the leaf call
  have hcf : calleeFrame g5 [] [FP.RN.fin] =
      ⟨[], [X.C.input ++ X.C.encVec (X.vec s) ++ [w.1, w.2]]⟩ := by
    simp [calleeFrame, fin5]
  have s6 : DetE (PR pp) (FP.callB (LIx pp).formEval FP.RN.fin FP.RN.tmp) g5
      (g5.setAr FP.RN.tmp [X.C.f (X.vec s) w.1 w.2]) := by
    have hi : 13 < ((FP.stdLib pp).progs pp).length := by simp [FP.FactorLib.progs]
    exact lawEx_leafDet pp 13 hi (args := []) (arrArgs := [FP.RN.fin]) (o := FP.RN.tmp)
      (fr := g5) (out := [X.C.f (X.vec s) w.1 w.2]) (T0 := T0) (S0 := S0)
      (by rw [hcf]; exact hdet)
  set g6 := g5.setAr FP.RN.tmp [X.C.f (X.vec s) w.1 w.2] with hg6
  have s7 := DetE.assign (procs := PR pp) FP.RN.nalg2 (FP.ix FP.RN.tmp (FP.C 0)) g6
  have e7 : evalE g6 (FP.ix FP.RN.tmp (FP.C 0)) = X.fs s w := by
    simp [evalE, FP.ix, FP.C, hg6, DescCtx.fs]
  rw [e7] at s7
  refine ⟨g6.setSc FP.RN.nalg2 (X.fs s w), ?_, ?_, ?_⟩
  · exact DetE.seqs_cons (by simp) s1 (DetE.seqs_cons (by simp) s2 (DetE.seqs_cons (by simp) s3
      (DetE.seqs_cons (by simp) s4 (DetE.seqs_cons (by simp) s5
        (DetE.seqs_cons (by simp) s6 s7)))))
  · simp
  · have := ((((P3.trans (Pres.setAr FP.RN.fin _ g3)).trans (Pres.setAr FP.RN.fin _ g4)).trans
      (Pres.setAr FP.RN.tmp _ g5)).trans (Pres.setSc FP.RN.nalg2 (X.fs s w) g6))
    exact this.mono (by simp) (by simp)

end IntegerFactorization
