import IntegerFactorization.Sec6.DescentLawProgBase
import IntegerFactorization.Sec6.DescentLawLeafCall
import IntegerFactorization.Sec6.DescentLawProcs

/-!
# The deterministic stages of `algNodeS` (program-semantics work, Sec. 6)

The prologue (`loadCtxS`), the checks (`nodeChecksS`) and the setup of the trial loop, stated
with the data of a call spelled out (`NC.Load` is `LoadD` of the fields), so that they can be
proved before `Sec6/DescentLawNode.lean`.
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

/-- `NC.Load` with the data of the call spelled out. -/
def LoadD (C : PolyCtx) (q₀ : ℕ) (c₁ c₂ : C.Vec) (ι : Side) (q rq : ℕ) (H : List HEntry)
    (σ : ℤ) (fuel : ℕ) (fr : Frame) : Prop :=
  fr.getSc FP.RN.side = encodeSide ι ∧ fr.getSc FP.RN.q = q ∧ fr.getSc FP.RN.rq = rq ∧
  fr.getSc FP.RN.sig = σ ∧ fr.getSc FP.RN.fuel = fuel ∧
  fr.getSc FP.RN.N = C.P.N ∧ fr.getSc FP.RN.g0 = C.g₀ ∧ fr.getSc FP.RN.g1 = C.g₁ ∧
  fr.getSc FP.RN.d = C.P.d ∧ fr.getSc FP.RN.J = C.P.J ∧ fr.getSc FP.RN.M = C.P.M ∧
  fr.getSc FP.RN.W = C.P.W ∧ fr.getSc FP.RN.B = C.P.B ∧ fr.getSc FP.RN.Sk = C.P.Sskew ∧
  fr.getSc FP.RN.sh = C.P.sqrtHalf ∧
  fr.getSc FP.RN.pcap = ⌈10 ^ 4 * ((C.P.L1h : ℝ) + 1) ^ 3⌉₊ ∧
  fr.getSc FP.RN.dcap = ⌈10 * ((C.P.L1h : ℝ) + 1) ^ 2⌉₊ ∧
  fr.getSc FP.RN.one = 1 ∧ fr.getSc FP.RN.big = 2 ^ 100 ∧
  fr.getSc FP.RN.other = 1 - encodeSide ι ∧
  fr.getAr FP.RN.ctx = FactorProgram.descentInput C q₀ c₁ c₂ ∧
  fr.getAr FP.RN.H = FP.histWord H ∧ fr.getAr FP.RN.prm = FP.paramWord C.P

theorem prologue_gen (pp : ParamProgs) (C : PolyCtx) (q₀ : ℕ) (c₁ c₂ : C.Vec) (ι : Side)
    (q rq : ℕ) (H : List HEntry) (σ : ℤ) (fuel : ℕ)
    (hparams : ∃ T0 S0 : ℝ, (FP.stdLib pp).params.DetFr ⟨[(C.P.N : ℤ)], []⟩
      (FP.paramWord C.P) T0 S0) :
    ∃ f₁, DetRun (factorProgram pp).prog.procs [.clear 0,
      FP.loadCtxS (FP.entries pp (FP.stdLib pp)),
      .assign FP.RN.other (.sub (.const 1) (.var FP.RN.side))]
      (algFrame C q₀ c₁ c₂ ι q rq H σ fuel) f₁ ∧ LoadD C q₀ c₁ c₂ ι q rq H σ fuel f₁ := by
  classical
  obtain ⟨T0, S0, hd⟩ := hparams
  set procs := (factorProgram pp).prog.procs with hprocs
  set f0 := algFrame C q₀ c₁ c₂ ι q rq H σ fuel with hf0
  have a0 : f0.getSc FP.RN.side = encodeSide ι := rfl
  have a1 : f0.getSc FP.RN.q = q := rfl
  have a2 : f0.getSc FP.RN.rq = rq := rfl
  have a3 : f0.getSc FP.RN.sig = σ := rfl
  have a4 : f0.getSc FP.RN.fuel = fuel := rfl
  have b1 : f0.getAr FP.RN.ctx = FactorProgram.descentInput C q₀ c₁ c₂ := rfl
  have b2 : f0.getAr FP.RN.H = FP.histWord H := rfl
  have b3 : f0.getAr FP.RN.prm = FP.paramWord C.P := rfl
  have c0 : (FactorProgram.descentInput C q₀ c₁ c₂).getD 0 0 = C.P.N := rfl
  have c1 : (FactorProgram.descentInput C q₀ c₁ c₂).getD 1 0 = C.g₀ := rfl
  have c2 : (FactorProgram.descentInput C q₀ c₁ c₂).getD 2 0 = C.g₁ := rfl
  have d_d : (FP.paramWord C.P).getD FP.PW.d 0 = C.P.d := rfl
  have d_J : (FP.paramWord C.P).getD FP.PW.J 0 = C.P.J := rfl
  have d_M : (FP.paramWord C.P).getD FP.PW.M 0 = C.P.M := rfl
  have d_W : (FP.paramWord C.P).getD FP.PW.W 0 = C.P.W := rfl
  have d_B : (FP.paramWord C.P).getD FP.PW.B 0 = C.P.B := rfl
  have d_S : (FP.paramWord C.P).getD FP.PW.Sskew 0 = C.P.Sskew := rfl
  have d_h : (FP.paramWord C.P).getD FP.PW.sqrtHalf 0 = C.P.sqrtHalf := rfl
  have d_p : (FP.paramWord C.P).getD FP.PW.propCap 0 =
      ⌈10 ^ 4 * ((C.P.L1h : ℝ) + 1) ^ 3⌉₊ := rfl
  have d_c : (FP.paramWord C.P).getD FP.PW.drawCap 0 =
      ⌈10 * ((C.P.L1h : ℝ) + 1) ^ 2⌉₊ := rfl
  set L := FP.entries pp (FP.stdLib pp) with hL
  let pre : List (ℕ × Expr) := [(FP.RN.N, FP.ix FP.RN.ctx (FP.C 0)),
    (FP.RN.g0, FP.ix FP.RN.ctx (FP.C 1)), (FP.RN.g1, FP.ix FP.RN.ctx (FP.C 2))]
  let post : List (ℕ × Expr) := [(FP.RN.d, FP.ix FP.RN.prm (FP.C FP.PW.d)),
    (FP.RN.J, FP.ix FP.RN.prm (FP.C FP.PW.J)), (FP.RN.M, FP.ix FP.RN.prm (FP.C FP.PW.M)),
    (FP.RN.W, FP.ix FP.RN.prm (FP.C FP.PW.W)), (FP.RN.B, FP.ix FP.RN.prm (FP.C FP.PW.B)),
    (FP.RN.Sk, FP.ix FP.RN.prm (FP.C FP.PW.Sskew)),
    (FP.RN.sh, FP.ix FP.RN.prm (FP.C FP.PW.sqrtHalf)),
    (FP.RN.pcap, FP.ix FP.RN.prm (FP.C FP.PW.propCap)),
    (FP.RN.dcap, FP.ix FP.RN.prm (FP.C FP.PW.drawCap)),
    (FP.RN.one, FP.C 1), (FP.RN.big, FP.C (2 ^ 100))]
  set fa := f0.setAr 0 [] with hfa
  set f3 := pre.foldl DetE.stepA fa with hf3
  have hN3 : f3.getSc FP.RN.N = C.P.N := by
    simp (config := {decide := true}) [hf3, pre, hfa, DetE.stepA, evalE, b1]
    exact c0
  have hcallee : calleeFrame f3 [FP.RN.N] [] = ⟨[(C.P.N : ℤ)], []⟩ := by
    simp [calleeFrame, hN3]
  have hcall : DetE procs (FP.callA L.params [FP.RN.N] FP.RN.prm) f3
      (f3.setAr FP.RN.prm (FP.paramWord C.P)) := by
    have hi : 1 < ((FP.stdLib pp).progs pp).length := by simp [FP.FactorLib.progs]
    have := lawEx_leafDet pp 1 hi (args := [FP.RN.N]) (arrArgs := []) (o := FP.RN.prm)
      (fr := f3) (out := FP.paramWord C.P) (T0 := T0) (S0 := S0) (by rw [hcallee]; exact hd)
    exact this
  set f4 := f3.setAr FP.RN.prm (FP.paramWord C.P) with hf4
  set f5 := post.foldl DetE.stepA f4 with hf5
  have hload : DetE procs (FP.loadCtxS L) fa f5 := by
    have := DetE.seqs_run (procs := procs)
      (tl := FP.callA L.params [FP.RN.N] FP.RN.prm :: post.map fun p => Stmt.assign p.1 p.2)
      (by simp) (pre.map fun p => Stmt.assign p.1 p.2) (DetE.detRun_assigns pre fa)
      (DetE.seqs_cons (by simp) hcall (DetE.assigns post f4 (by simp)))
    exact this
  refine ⟨_, ⟨fa, DetE.clear 0 f0, ⟨f5, hload, ⟨_, DetE.assign _ _ _, rfl⟩⟩⟩, ?_⟩
  have g3 : ∀ y, y ≠ FP.RN.N → y ≠ FP.RN.g0 → y ≠ FP.RN.g1 → f3.getSc y = f0.getSc y := by
    intro y h1 h2 h3
    simp (config := {decide := true}) [hf3, pre, hfa, DetE.stepA, evalE, h1, h2, h3]
  have g3N : f3.getSc FP.RN.N = C.P.N := hN3
  have g3g0 : f3.getSc FP.RN.g0 = C.g₀ := by
    simp (config := {decide := true}) [hf3, pre, hfa, DetE.stepA, evalE, b1]
    exact c1
  have g3g1 : f3.getSc FP.RN.g1 = C.g₁ := by
    simp (config := {decide := true}) [hf3, pre, hfa, DetE.stepA, evalE, b1]
    exact c2
  have g3a : ∀ a, f3.getAr a = fa.getAr a := by
    intro a; simp [hf3, pre, DetE.stepA]
  have hfaa : ∀ a, a ≠ 0 → fa.getAr a = f0.getAr a := by
    intro a ha; simp [hfa, ha]
  have hp3 : f4.getAr FP.RN.prm = FP.paramWord C.P := by simp [hf4]
  unfold LoadD
  simp (config := {decide := true}) [hf5, post, DetE.stepA, evalE, hf4, hp3]
  have h3 : ∀ y, y ≠ FP.RN.N → y ≠ FP.RN.g0 → y ≠ FP.RN.g1 → f3.getSc y = f0.getSc y := g3
  refine ⟨?_, ?_, ?_, ?_, ?_, g3N, g3g0, g3g1, d_d, d_J, d_M, d_W, d_B, d_S, d_h, d_p, d_c,
    ?_, ?_, ?_⟩
  · rw [h3 _ (by decide) (by decide) (by decide)]; exact a0
  · rw [h3 _ (by decide) (by decide) (by decide)]; exact a1
  · rw [h3 _ (by decide) (by decide) (by decide)]; exact a2
  · rw [h3 _ (by decide) (by decide) (by decide)]; exact a3
  · rw [h3 _ (by decide) (by decide) (by decide)]; exact a4
  · rw [h3 _ (by decide) (by decide) (by decide)]; exact a0
  · rw [g3a, hfaa _ (by decide)]; exact b1
  · rw [g3a, hfaa _ (by decide)]; exact b2

end IntegerFactorization
