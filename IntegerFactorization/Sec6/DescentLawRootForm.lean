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
      f'.getSc FP.RN.nalg = X.fs s w ∧
      Pres [FP.RN.i, FP.RN.nalg] [FP.RN.fin, FP.RN.tmp] f f' :=
  det_formEval' pp X q₀ w hform s (FP.C (encodeSide s)) FP.RN.nalg f
    (fun g _ => by simp [evalE, FP.C]) hd ha hb hctx

theorem det_formEvalN2 (pp : ParamProgs) (X : DescCtx) (q₀ : ℕ) (w : ℤ × ℤ)
    (hform : ∀ (c : X.C.Vec) (a b : ℤ), ∃ T0 S0 : ℝ, (FP.stdLib pp).formEval.DetFr
      ⟨[], [X.C.input ++ X.C.encVec c ++ [a, b]]⟩ [X.C.f c a b] T0 S0)
    (s : Side) (f : Frame) (hd : f.getSc FP.RN.d = X.C.P.d) (ha : f.getSc FP.RN.a = w.1)
    (hb : f.getSc FP.RN.b = w.2)
    (hctx : f.getAr FP.RN.ctx = FactorProgram.descentInput X.C q₀ X.c₁ X.c₂) :
    ∃ f', DetE (PR pp) (FP.formEvalS (LIx pp) (FP.C (encodeSide s)) FP.RN.nalg2) f f' ∧
      f'.getSc FP.RN.nalg2 = X.fs s w ∧
      Pres [FP.RN.i, FP.RN.nalg2] [FP.RN.fin, FP.RN.tmp] f f' :=
  det_formEval' pp X q₀ w hform s (FP.C (encodeSide s)) FP.RN.nalg2 f
    (fun g _ => by simp [evalE, FP.C]) hd ha hb hctx

end IntegerFactorization
