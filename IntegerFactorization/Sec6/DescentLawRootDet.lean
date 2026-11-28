import IntegerFactorization.Sec6.DescentLawRoot

/-!
# The deterministic stages of `descentS` (program-semantics work, Sec. 6)

The prologue (`copyA`, `loadCtxS`, `q`, `r_q`), the skew check and the setup of the root trial
loop, with `RC.Load` / `RC.LoopInv` (Sec6/DescentLawRootBase.lean). Root analogues of
`prologue_gen`, `nodeChecks_gen`, `setup_gen` (Sec6/DescentLawNodeCalls.lean,
Sec6/DescentLawSetup.lean).
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

section Det

variable (pp : ParamProgs)

open Classical in
/-- The skew check (leaf `nonSkew`, `NodeEnv.nonSkew` at `(q₀, r_q)`): `tmp = [1]` iff
`NonSkewed`. -/
theorem root_nonskew {P : Params} (hE : NodeEnv pp P) (r : RC) (hP : r.C.P = P)
    (hQ : QOK P r.q₀ r.rq) (f : Frame) (hf : r.Load f) :
    ∃ f', LawEx (PR pp) (rootCheckS (LIx pp)) f (fun o => o.fr) (Dist.pure f') ∧ r.Load f' ∧
      f'.getSc FP.RN.g = f.getSc FP.RN.g ∧
      f'.getAr FP.RN.tmp = [if P.NonSkewed r.q₀ r.rq then 1 else 0] := by
  classical
  subst hP
  obtain ⟨T0, S0, hd⟩ := hE.nonSkew r.q₀ r.rq hQ
  have hf' := hf
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18⟩ := hf'
  have hcallee : calleeFrame f [FP.RN.q, FP.RN.rq, FP.RN.Sk] [] =
      ⟨[(r.q₀ : ℤ), (r.rq : ℤ), (r.C.P.Sskew : ℤ)], []⟩ := by
    simp [calleeFrame, l1, l2, l11]
  have hcall : LawEx (PR pp) (rootCheckS (LIx pp)) f (fun o => o.fr)
      (Dist.pure (f.setAr FP.RN.tmp [if r.C.P.NonSkewed r.q₀ r.rq then 1 else 0])) := by
    have hi : 11 < ((FP.stdLib pp).progs pp).length := by simp [FP.FactorLib.progs]
    exact lawEx_leafDet pp 11 hi (args := [FP.RN.q, FP.RN.rq, FP.RN.Sk]) (arrArgs := [])
      (o := FP.RN.tmp) (fr := f) (out := [if r.C.P.NonSkewed r.q₀ r.rq then 1 else 0])
      (T0 := T0) (S0 := S0) (by rw [hcallee]; exact hd)
  refine ⟨_, hcall, ?_, by simp, by simp⟩
  exact RC.Load.of_pres hf (Pres.setAr FP.RN.tmp _ f) (fun x _ => List.not_mem_nil)
    (by decide)

/-- The setup of the root trial loop (`rootSetupS`): `T = T_try(q₀, 2.75)` (leaf `ttry`,
`RootEnv.ttry0`), `E = E_{q₀}` (leaf `efun`), `res = k = 0`. -/
theorem root_setup {P : Params} (hE : NodeEnv pp P) (hRE : RootEnv pp P) (r : RC)
    (hP : r.C.P = P) (hQ : QOK P r.q₀ r.rq) (f : Frame) (hf : r.Load f)
    (hg : 0 ≤ f.getSc FP.RN.g) :
    ∃ f', DetRun (PR pp) (rootSetupS (LIx pp)) f f' ∧
      r.LoopInv (Caps.prog pp P.N) f' ∧ f'.getSc FP.RN.res = 0 ∧ f'.getSc FP.RN.k = 0 := by
  classical
  subst hP
  obtain ⟨T0, S0, hdT⟩ := hRE.ttry0 r.q₀ r.rq hQ
  obtain ⟨T1, S1, hdE⟩ := hE.efun r.q₀ r.rq hQ
  set procs := PR pp with hprocs
  set L := LIx pp with hL
  set Tn : ℕ := (Caps.prog pp r.C.P.N).Tn r.q₀ 2.75 with hTn
  have hf' := hf
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18⟩ := hf'
  have d1 := DetE.assign (procs := procs) FP.RN.kap (FP.C 0) f
  set f1 := f.setSc FP.RN.kap (evalE f (FP.C 0)) with hf1
  have hcallee2 : calleeFrame f1 [FP.RN.N, FP.RN.q, FP.RN.kap] [] =
      ⟨[(r.C.P.N : ℤ), (r.q₀ : ℤ), 0], []⟩ := by
    simp [calleeFrame, hf1, l3, l1, evalE, FP.C]
  have d2 : DetE procs (FP.callA L.ttry [FP.RN.N, FP.RN.q, FP.RN.kap] FP.RN.tmp) f1
      (f1.setAr FP.RN.tmp [(Tn : ℤ)]) := by
    have hi : 2 < ((FP.stdLib pp).progs pp).length := by simp [FP.FactorLib.progs]
    exact lawEx_leafDet pp 2 hi (args := [FP.RN.N, FP.RN.q, FP.RN.kap]) (arrArgs := [])
      (o := FP.RN.tmp) (fr := f1) (out := [(Tn : ℤ)]) (T0 := T0) (S0 := S0)
      (by rw [hcallee2]; exact hdT)
  set f2 := f1.setAr FP.RN.tmp [(Tn : ℤ)] with hf2
  have e3 : evalE f2 (FP.ix FP.RN.tmp (FP.C 0)) = (Tn : ℤ) := by simp [evalE, hf2]
  have d3 := DetE.assign (procs := procs) FP.RN.T (FP.ix FP.RN.tmp (FP.C 0)) f2
  rw [e3] at d3
  set f3 := f2.setSc FP.RN.T (Tn : ℤ) with hf3
  have hcallee4 : calleeFrame f3 [FP.RN.N, FP.RN.q] [] = ⟨[(r.C.P.N : ℤ), (r.q₀ : ℤ)], []⟩ := by
    simp [calleeFrame, hf3, hf2, hf1, l3, l1]
  have d4 : DetE procs (FP.callA L.efun [FP.RN.N, FP.RN.q] FP.RN.tmp) f3
      (f3.setAr FP.RN.tmp [(r.C.P.Efun r.q₀ : ℤ)]) := by
    have hi : 0 < ((FP.stdLib pp).progs pp).length := by simp [FP.FactorLib.progs]
    exact lawEx_leafDet pp 0 hi (args := [FP.RN.N, FP.RN.q]) (arrArgs := [])
      (o := FP.RN.tmp) (fr := f3) (out := [(r.C.P.Efun r.q₀ : ℤ)]) (T0 := T1) (S0 := S1)
      (by rw [hcallee4]; exact hdE)
  set f4 := f3.setAr FP.RN.tmp [(r.C.P.Efun r.q₀ : ℤ)] with hf4
  have e5 : evalE f4 (FP.ix FP.RN.tmp (FP.C 0)) = (r.C.P.Efun r.q₀ : ℤ) := by
    simp [evalE, hf4]
  have d5 := DetE.assign (procs := procs) FP.RN.E (FP.ix FP.RN.tmp (FP.C 0)) f4
  rw [e5] at d5
  set f5 := f4.setSc FP.RN.E (r.C.P.Efun r.q₀ : ℤ) with hf5
  have d6 := DetE.assign (procs := procs) FP.RN.res (FP.C 0) f5
  set f6 := f5.setSc FP.RN.res (evalE f5 (FP.C 0)) with hf6
  have d7 := DetE.assign (procs := procs) FP.RN.k (FP.C 0) f6
  set f7 := f6.setSc FP.RN.k (evalE f6 (FP.C 0)) with hf7
  have P1 : Pres [FP.RN.kap] [] f f1 := Pres.setSc _ _ _
  have P2 : Pres [] [FP.RN.tmp] f1 f2 := Pres.setAr _ _ _
  have P3 : Pres [FP.RN.T] [] f2 f3 := Pres.setSc _ _ _
  have P4 : Pres [] [FP.RN.tmp] f3 f4 := Pres.setAr _ _ _
  have P5 : Pres [FP.RN.E] [] f4 f5 := Pres.setSc _ _ _
  have P6 : Pres [FP.RN.res] [] f5 f6 := Pres.setSc _ _ _
  have P7 : Pres [FP.RN.k] [] f6 f7 := Pres.setSc _ _ _
  have P := (((((P1.trans P2).trans P3).trans P4).trans P5).trans P6).trans P7
  have hL7 : r.Load f7 := RC.Load.of_pres hf P (by decide) (by decide)
  have hT7 : f7.getSc FP.RN.T = (Tn : ℤ) := by
    simp (config := {decide := true}) [hf7, hf6, hf5, hf4, hf3, Frame.getSc_setSc]
  have hE7 : f7.getSc FP.RN.E = (r.C.P.Efun r.q₀ : ℤ) := by
    simp (config := {decide := true}) [hf7, hf6, hf5, Frame.getSc_setSc]
  have hres7 : f7.getSc FP.RN.res = 0 := by
    simp (config := {decide := true}) [hf7, hf6, Frame.getSc_setSc, evalE, FP.C]
  have hk7 : f7.getSc FP.RN.k = 0 := by simp [hf7, evalE, FP.C]
  have hg7 : f7.getSc FP.RN.g = f.getSc FP.RN.g := P.1 _ (by decide)
  refine ⟨f7, ⟨f1, d1, f2, d2, f3, d3, f4, d4, f5, d5, f6, d6, f7, d7, rfl⟩,
    ⟨hL7, hT7, hE7, by rw [hk7], by rw [hg7]; exact hg, Or.inl hres7, fun h => ?_, fun h => ?_⟩,
    hres7, hk7⟩
  · rw [hres7] at h; exact absurd h (by decide)
  · rw [hres7] at h; exact absurd h (by decide)

/-- `x := ctx[d + 3]` reads `q₀` from the descent input (the `d + 3` entries of `C.input`
precede it). -/
theorem descentInput_q0 (C : PolyCtx) (q₀ : ℕ) (c₁ c₂ : C.Vec) :
    (FactorProgram.descentInput C q₀ c₁ c₂).getD (C.P.d + 3) 0 = q₀ := by
  have hlen : C.input.length = C.P.d + 3 := input_length C
  unfold FactorProgram.descentInput
  rw [List.getD_eq_getElem?_getD, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by omega)]
  simp [hlen]

/-- `loadCtxS` on a frame whose array `ctx` is the descent input: only `N, g₀, g₁`, the
parameters and the array `prm` are written. -/
theorem loadCtx_det (C : PolyCtx) (q₀ : ℕ) (c₁ c₂ : C.Vec)
    (hparams : ∃ T0 S0 : ℝ, (FP.stdLib pp).params.DetFr ⟨[(C.P.N : ℤ)], []⟩
      (FP.paramWord C.P) T0 S0)
    (f : Frame) (hctx : f.getAr FP.RN.ctx = FactorProgram.descentInput C q₀ c₁ c₂) :
    ∃ f', DetE (PR pp) (FP.loadCtxS (LIx pp)) f f' ∧
      Pres [FP.RN.N, FP.RN.g0, FP.RN.g1, FP.RN.d, FP.RN.J, FP.RN.M, FP.RN.W, FP.RN.B, FP.RN.Sk,
        FP.RN.sh, FP.RN.pcap, FP.RN.dcap, FP.RN.one, FP.RN.big] [FP.RN.prm] f f' ∧
      f'.getSc FP.RN.N = C.P.N ∧ f'.getSc FP.RN.g0 = C.g₀ ∧ f'.getSc FP.RN.g1 = C.g₁ ∧
      f'.getSc FP.RN.d = C.P.d ∧ f'.getSc FP.RN.J = C.P.J ∧ f'.getSc FP.RN.M = C.P.M ∧
      f'.getSc FP.RN.W = C.P.W ∧ f'.getSc FP.RN.B = C.P.B ∧ f'.getSc FP.RN.Sk = C.P.Sskew ∧
      f'.getSc FP.RN.sh = C.P.sqrtHalf ∧
      f'.getSc FP.RN.pcap = ⌈10 ^ 4 * ((C.P.L1h : ℝ) + 1) ^ 3⌉₊ ∧
      f'.getSc FP.RN.dcap = ⌈10 * ((C.P.L1h : ℝ) + 1) ^ 2⌉₊ ∧
      f'.getSc FP.RN.one = 1 ∧ f'.getSc FP.RN.big = 2 ^ 100 ∧
      f'.getAr FP.RN.prm = FP.paramWord C.P := by
  classical
  obtain ⟨T0, S0, hd⟩ := hparams
  set procs := PR pp with hprocs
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
  set L := LIx pp with hL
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
  set f3 := pre.foldl DetE.stepA f with hf3
  have hN3 : f3.getSc FP.RN.N = C.P.N := by
    simp (config := {decide := true}) [hf3, pre, DetE.stepA, evalE, hctx]
    exact c0
  have hcallee : calleeFrame f3 [FP.RN.N] [] = ⟨[(C.P.N : ℤ)], []⟩ := by
    simp [calleeFrame, hN3]
  have hcall : DetE procs (FP.callA L.params [FP.RN.N] FP.RN.prm) f3
      (f3.setAr FP.RN.prm (FP.paramWord C.P)) := by
    have hi : 1 < ((FP.stdLib pp).progs pp).length := by simp [FP.FactorLib.progs]
    exact lawEx_leafDet pp 1 hi (args := [FP.RN.N]) (arrArgs := []) (o := FP.RN.prm)
      (fr := f3) (out := FP.paramWord C.P) (T0 := T0) (S0 := S0) (by rw [hcallee]; exact hd)
  set f4 := f3.setAr FP.RN.prm (FP.paramWord C.P) with hf4
  set f5 := post.foldl DetE.stepA f4 with hf5
  have hload : DetE procs (FP.loadCtxS L) f f5 := by
    have := DetE.seqs_run (procs := procs)
      (tl := FP.callA L.params [FP.RN.N] FP.RN.prm :: post.map fun p => Stmt.assign p.1 p.2)
      (by simp) (pre.map fun p => Stmt.assign p.1 p.2) (DetE.detRun_assigns pre f)
      (DetE.seqs_cons (by simp) hcall (DetE.assigns post f4 (by simp)))
    exact this
  have g3N : f3.getSc FP.RN.N = C.P.N := hN3
  have g3g0 : f3.getSc FP.RN.g0 = C.g₀ := by
    simp (config := {decide := true}) [hf3, pre, DetE.stepA, evalE, hctx]
    exact c1
  have g3g1 : f3.getSc FP.RN.g1 = C.g₁ := by
    simp (config := {decide := true}) [hf3, pre, DetE.stepA, evalE, hctx]
    exact c2
  have hp3 : f4.getAr FP.RN.prm = FP.paramWord C.P := by simp [hf4]
  refine ⟨f5, hload, ?_, ?_⟩
  · refine ⟨fun x hx => ?_, fun a ha => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hx
      simp [hf5, post, hf4, hf3, pre, DetE.stepA, Frame.getSc_setSc, h1, h2, h3, h4, h5, h6, h7,
        h8, h9, h10, h11, h12, h13, h14]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
      simp [hf5, post, hf4, hf3, pre, DetE.stepA, Frame.getAr_setAr, ha]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [hf5, post, hf4, hp3, DetE.stepA, evalE]
    all_goals first
      | exact g3N | exact g3g0 | exact g3g1
      | simpa [List.getD_eq_getElem?_getD] using d_d | simpa [List.getD_eq_getElem?_getD] using d_J
      | simpa [List.getD_eq_getElem?_getD] using d_M | simpa [List.getD_eq_getElem?_getD] using d_W
      | simpa [List.getD_eq_getElem?_getD] using d_B | simpa [List.getD_eq_getElem?_getD] using d_S
      | simpa [List.getD_eq_getElem?_getD] using d_h | simpa [List.getD_eq_getElem?_getD] using d_p
      | simpa [List.getD_eq_getElem?_getD] using d_c

/-- The prologue (`copyA ctx 0 i; clear 0; loadCtxS; q := ctx[d+3]; r_q := g₀ g₁⁻¹ mod q`):
from the start frame `r.frame`, deterministically, to a frame with `r.Load` (the leaf `params`
gives the parameter word; `q₀ ∈ P₀(g₀, g₁)` gives `gcd(g₁, q₀) = 1`, so `modInv` applies, and
`cr_eq` identifies `r_q` with `Params.rrat`; the registers not set are `0`, so `0 ≤ g`). -/
theorem root_prologue {P : Params} (hE : NodeEnv pp P) (r : RC) (hP : r.C.P = P)
    (hq : r.q₀ ∈ P.rootPrimes r.C.g₀ r.C.g₁) :
    ∃ f₁, DetRun (PR pp) (rootPreS (LIx pp)) r.frame f₁ ∧ r.Load f₁ ∧
      0 ≤ f₁.getSc FP.RN.g := by
  classical
  subst hP
  obtain ⟨T0, S0, hpar⟩ := hE.params
  set procs := PR pp with hprocs
  have hq' := Finset.mem_filter.1 hq
  have hqp : r.q₀.Prime := hq'.2.1
  have hnd : ¬ r.q₀ ∣ r.C.g₁ := fun h => hq'.2.2 (Dvd.dvd.mul_left h _)
  set f0 := r.frame with hf0
  have hf0a : f0.getAr 0 = FactorProgram.descentInput r.C r.q₀ r.c₁ r.c₂ := rfl
  have hf0s : ∀ x, f0.getSc x = 0 := fun x => rfl
  -- copyA ctx 0 i
  have dcl := DetE.clear (procs := procs) FP.RN.ctx f0
  set fa := f0.setAr FP.RN.ctx [] with hfa
  obtain ⟨fb, dapp, hb1, pb⟩ := appendA_det (procs := procs) FP.RN.ctx 0 FP.RN.i fa (by decide)
  have dcopy : DetE procs (FP.copyA FP.RN.ctx 0 FP.RN.i) f0 fb := dcl.seq dapp
  have hbctx : fb.getAr FP.RN.ctx = FactorProgram.descentInput r.C r.q₀ r.c₁ r.c₂ := by
    rw [hb1]; simp [hfa, hf0a]
  -- clear 0
  have dc0 := DetE.clear (procs := procs) 0 fb
  set fc := fb.setAr 0 [] with hfc
  have hcctx : fc.getAr FP.RN.ctx = FactorProgram.descentInput r.C r.q₀ r.c₁ r.c₂ := by
    rw [hfc, Frame.getAr_setAr, ite_eq_right (by decide)]; exact hbctx
  have hcg : fc.getSc FP.RN.g = 0 := by
    have : fb.getSc FP.RN.g = fa.getSc FP.RN.g := pb.1 _ (by decide)
    simp [hfc, this, hfa, hf0s]
  -- loadCtxS
  obtain ⟨fd, hld, hpd, vN, vg0, vg1, vd, vJ, vM, vW, vB, vSk, vsh, vpc, vdc, vone, vbig,
    vprm⟩ := loadCtx_det pp r.C r.q₀ r.c₁ r.c₂ ⟨T0, S0, hpar⟩ fc hcctx
  have hdctx : fd.getAr FP.RN.ctx = FactorProgram.descentInput r.C r.q₀ r.c₁ r.c₂ := by
    rw [hpd.2 _ (by decide)]; exact hcctx
  have hdg : fd.getSc FP.RN.g = 0 := by rw [hpd.1 _ (by decide)]; exact hcg
  -- q := ctx[d+3]
  have e4 : evalE fd (FP.ix FP.RN.ctx (.add (FP.V FP.RN.d) (FP.C 3))) = (r.q₀ : ℤ) := by
    have : (fd.getSc FP.RN.d + 3).toNat = r.C.P.d + 3 := by rw [vd]; omega
    simp only [evalE, FP.ix, FP.V, FP.C, hdctx, this]
    exact_mod_cast descentInput_q0 r.C r.q₀ r.c₁ r.c₂
  have d4 := DetE.assign (procs := procs) FP.RN.q
    (FP.ix FP.RN.ctx (.add (FP.V FP.RN.d) (FP.C 3))) fd
  rw [e4] at d4
  set fe := fd.setSc FP.RN.q (r.q₀ : ℤ) with hfe
  have hqe : fe.getSc FP.RN.q = (r.q₀ : ℤ) := by simp [hfe]
  have hg1e : fe.getSc FP.RN.g1 = (r.C.g₁ : ℤ) := by
    rw [hfe, Frame.getSc_setSc, ite_eq_right (by decide)]; exact vg1
  -- modInv
  have hm1 : 1 ≤ fe.getSc FP.RN.q := by rw [hqe]; exact_mod_cast hqp.one_lt.le
  have hgc : Int.gcd (fe.getSc FP.RN.g1) (fe.getSc FP.RN.q) = 1 := by
    rw [hg1e, hqe]
    exact gcd_one_of_not_dvd _ _ hqp (by exact_mod_cast hnd)
  have d5 := lawEx_modInvCall pp fe FP.RN.g1 FP.RN.q FP.RN.tmp hm1 hgc
  set ff := fe.setAr FP.RN.tmp
    [((((fe.getSc FP.RN.g1 : ℤ) : ZMod (fe.getSc FP.RN.q).toNat)⁻¹).val : ℤ)] with hff
  -- rq
  have hg0f : ff.getSc FP.RN.g0 = (r.C.g₀ : ℤ) := by
    simp [hff, hfe, vg0]
  have hqf : ff.getSc FP.RN.q = (r.q₀ : ℤ) := by simp [hff, hfe]
  have e6 : evalE ff (.mod (.mul (.mod (FP.V FP.RN.g0) (FP.V FP.RN.q)) (FP.ix FP.RN.tmp (FP.C 0)))
      (FP.V FP.RN.q)) = (r.rq : ℤ) := by
    simp only [evalE, FP.V, FP.C, FP.ix, hg0f, hqf]
    simp only [hff, Frame.getAr_setAr, ite_true, List.getD_cons_zero, Int.toNat_zero, hg1e, hqe,
      Int.toNat_natCast]
    have := crval (r.C.g₀ : ℤ) (r.C.g₁ : ℤ) (r.q₀ : ℤ) r.q₀ rfl hqp
    simp only [Int.toNat_natCast] at this
    have hqn : (fe.getSc FP.RN.q).toNat = r.q₀ := by rw [hqe]; simp
    rw [hqn]
    refine this.trans ?_
    simp [RC.rq, Params.rrat]
  have d6 := DetE.assign (procs := procs) FP.RN.rq (.mod (.mul (.mod (FP.V FP.RN.g0)
    (FP.V FP.RN.q)) (FP.ix FP.RN.tmp (FP.C 0))) (FP.V FP.RN.q)) ff
  rw [e6] at d6
  set fg := ff.setSc FP.RN.rq (r.rq : ℤ) with hfg
  have P4 : Pres [FP.RN.q] [] fd fe := Pres.setSc _ _ _
  have P5 : Pres [] [FP.RN.tmp] fe ff := Pres.setAr _ _ _
  have P6 : Pres [FP.RN.rq] [] ff fg := Pres.setSc _ _ _
  have Pt := (P4.trans P5).trans P6
  have hgg : fg.getSc FP.RN.g = 0 := by rw [Pt.1 _ (by decide)]; exact hdg
  refine ⟨fg, ⟨fb, dcopy, fc, dc0, fd, hld, fe, d4, ff, d5, fg, d6, rfl⟩, ?_, by rw [hgg]⟩
  refine ⟨?_, by simp [hfg], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfg, Frame.getSc_setSc, ite_eq_right (by decide)]; exact hqf
  · rw [Pt.1 _ (by decide)]; exact vN
  · rw [Pt.1 _ (by decide)]; exact vg0
  · rw [Pt.1 _ (by decide)]; exact vg1
  · rw [Pt.1 _ (by decide)]; exact vd
  · rw [Pt.1 _ (by decide)]; exact vJ
  · rw [Pt.1 _ (by decide)]; exact vM
  · rw [Pt.1 _ (by decide)]; exact vW
  · rw [Pt.1 _ (by decide)]; exact vB
  · rw [Pt.1 _ (by decide)]; exact vSk
  · rw [Pt.1 _ (by decide)]; exact vsh
  · rw [Pt.1 _ (by decide)]; exact vpc
  · rw [Pt.1 _ (by decide)]; exact vdc
  · rw [Pt.1 _ (by decide)]; exact vone
  · rw [Pt.1 _ (by decide)]; exact vbig
  · rw [Pt.2 _ (by decide)]; exact hdctx
  · rw [Pt.2 _ (by decide)]; exact vprm

end Det

end IntegerFactorization
