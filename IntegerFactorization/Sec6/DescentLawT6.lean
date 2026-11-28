import IntegerFactorization.Sec6.DescentLawT7

/-!
# Tiers `pT6`, `pT5` of the trial body: `f_ι(a)`, `C_ι`, `C_ι′` (program-semantics work, Sec. 6)
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

section T6

variable {pp : ParamProgs}

theorem evalE_inRange (f : Frame) (x : ℕ) :
    evalE f (FP.inRange x) ≠ 0 ↔ 1 ≤ f.getSc x ∧ f.getSc x ≤ f.getSc FP.RN.sh := by
  simp only [FP.inRange, FP.andE, FP.le, evalE]
  split_ifs <;> simp_all <;> omega

theorem evalE_andE (f : Frame) (A B : Expr) :
    evalE f (FP.andE A B) ≠ 0 ↔ evalE f A ≠ 0 ∧ evalE f B ≠ 0 := by
  simp [FP.andE, evalE]

/-- The view of the model law after a frame that is `skip`. -/
theorem stage_skip {n : NC} {cp : Caps} {k0 : ℤ} {w : ℤ × ℤ} {f : Frame} {s : Stmt}
    (procs : List Stmt) (h : LawEx procs s f (fun o => o.fr) (Dist.pure f))
    (hf : TB n cp k0 w f) : Stage procs s f (TJ n cp k0) tview (Dist.pure TrialStep.skip) := by
  have := Stage.det (procs := procs) (J := TJ n cp k0) tview h hf.1
  have ht : tview f = .skip := by simp [tview, hf.2.1]
  rwa [ht] at this

/-- **Tier 6** (`pT6`): `C_ι = f_ι / q`, `C_ι′ = f_ι′(a)`, the range checks. -/
theorem stage_T6 {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) {k0 : ℤ} {f : Frame}
    (hf : TB n (Caps.prog pp n.C.P.N) k0 w f) (hfi : f.getSc FP.RN.fi = n.X.fs n.ι w) :
    Stage (PR pp) (FP.pT6 (LIx pp)) f (TJ n (Caps.prog pp n.C.P.N) k0) tview
      (DescCtx.nt4 n.X (Caps.prog pp n.C.P.N) n.ι (n.C.P.bucket n.q) n.q n.rq n.H w) := by
  set cp := Caps.prog pp n.C.P.N with hcp
  have hL := hf.1.1.1
  obtain ⟨-, hq, -, -, -, -, -, -, hd, -, -, -, -, -, hsh, -, -, -, -, hother, hctx, -, -⟩ := hL
  show Stage (PR pp) (.seq (.assign FP.RN.Ci (.div (FP.V FP.RN.fi) (FP.V FP.RN.q)))
    (.seq (FP.formEvalS (LIx pp) (FP.V FP.RN.other) FP.RN.Ci2)
      (FP.when (FP.andE (FP.inRange FP.RN.Ci) (FP.inRange FP.RN.Ci2)) (FP.pT7 (LIx pp))))) f _ _ _
  refine Stage.seq_det (lawEx_assign (PR pp) FP.RN.Ci _ f) ?_
  set f1 := f.setSc FP.RN.Ci (evalE f (.div (FP.V FP.RN.fi) (FP.V FP.RN.q))) with hf1
  have hp1 : Pres [FP.RN.Ci] [] f f1 := Pres.setSc _ _ _
  have hT1 : TB n cp k0 w f1 := hf.pres hp1 (by simp [keySc, loadScs]) (by simp [arrs])
  have hCi1 : f1.getSc FP.RN.Ci = n.X.fs n.ι w / n.q := by
    simp [hf1, evalE, FP.V, hfi, hq]
  obtain ⟨-, hq1, -, -, -, -, -, -, hd1, -, -, -, -, -, -, -, -, -, -, hother1, hctx1, -, -⟩ :=
    hT1.1.1.1
  obtain ⟨f2, hdet, hfi2, hp2⟩ := det_formEval' pp n.X n.q₀ w (hc.hE.formEval n.C rfl)
    n.ι.other (FP.V FP.RN.other) FP.RN.Ci2 f1
    (fun g hg => by
      simp only [evalE, FP.V]
      rw [hg _ (by decide), hother1, encodeSide_other]) hd1 hT1.2.2.1 hT1.2.2.2 hctx1
  refine Stage.seq_det hdet ?_
  have hT2 : TB n cp k0 w f2 := hT1.pres hp2 (by simp [keySc, loadScs]) (by simp [arrs])
  have hCi2 : f2.getSc FP.RN.Ci = n.X.fs n.ι w / n.q := by
    rw [hp2.1 _ (by simp)]; exact hCi1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hsh2, -⟩ := hT2.1.1.1
  refine Stage.ite ?_
  unfold DescCtx.nt4
  dsimp only
  by_cases hr : 1 ≤ n.X.fs n.ι w / n.q ∧ n.X.fs n.ι w / n.q ≤ n.X.C.P.sqrtHalf ∧
      1 ≤ n.X.fs n.ι.other w ∧ n.X.fs n.ι.other w ≤ n.X.C.P.sqrtHalf
  · have hev : evalE f2 (FP.andE (FP.inRange FP.RN.Ci) (FP.inRange FP.RN.Ci2)) ≠ 0 := by
      rw [evalE_andE, evalE_inRange, evalE_inRange, hCi2, hfi2, hsh2]
      exact ⟨⟨hr.1, hr.2.1⟩, hr.2.2.1, hr.2.2.2⟩
    rw [ite_eq_left hev, ite_eq_right (not_not.2 hr)]
    exact stage_T7 hc hT2 hCi2 hfi2 ⟨hr.1, hr.2.1⟩ ⟨hr.2.2.1, hr.2.2.2⟩
  · have hev : ¬ evalE f2 (FP.andE (FP.inRange FP.RN.Ci) (FP.inRange FP.RN.Ci2)) ≠ 0 := by
      rw [evalE_andE, evalE_inRange, evalE_inRange, hCi2, hfi2, hsh2]
      rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact hr ⟨h1, h2, h3, h4⟩
    rw [ite_eq_right hev, ite_eq_left hr]
    exact stage_skip (PR pp) (lawEx_skip (PR pp) f2) hT2

/-- **Tier 5** (`pT5`): `f_ι(a)` and `q ∣ f_ι(a)`. -/
theorem stage_T5 {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) {k0 : ℤ} {f : Frame}
    (hf : TB n (Caps.prog pp n.C.P.N) k0 w f) :
    Stage (PR pp) (FP.pT5 (LIx pp)) f (TJ n (Caps.prog pp n.C.P.N) k0) tview
      (DescCtx.nt3 n.X (Caps.prog pp n.C.P.N) n.ι (n.C.P.bucket n.q) n.q n.rq n.H w) := by
  set cp := Caps.prog pp n.C.P.N with hcp
  obtain ⟨-, hq, -, -, -, -, -, -, hd, -, -, -, -, -, -, -, -, -, -, -, hctx, -, -⟩ := hf.1.1.1
  have hside := hf.1.1.1.1
  show Stage (PR pp) (.seq (FP.formEvalS (LIx pp) (FP.V FP.RN.side) FP.RN.fi)
    (FP.when (.eq (.mod (FP.V FP.RN.fi) (FP.V FP.RN.q)) (FP.C 0)) (FP.pT6 (LIx pp)))) f _ _ _
  obtain ⟨f1, hdet, hfi1, hp1⟩ := det_formEval' pp n.X n.q₀ w (hc.hE.formEval n.C rfl)
    n.ι (FP.V FP.RN.side) FP.RN.fi f
    (fun g hg => by simp only [evalE, FP.V]; rw [hg _ (by decide), hside]) hd hf.2.2.1 hf.2.2.2
    hctx
  refine Stage.seq_det hdet ?_
  have hT1 : TB n cp k0 w f1 := hf.pres hp1 (by simp [keySc, loadScs]) (by simp [arrs])
  have hq1 : f1.getSc FP.RN.q = n.q := by rw [hp1.1 _ (by simp)]; exact hq
  refine Stage.ite ?_
  unfold DescCtx.nt3
  by_cases hdv : (n.q : ℤ) ∣ n.X.fs n.ι w
  · have hev : evalE f1 (.eq (.mod (FP.V FP.RN.fi) (FP.V FP.RN.q)) (FP.C 0)) ≠ 0 := by
      simp only [evalE, FP.V, FP.C, hfi1, hq1]
      rw [if_pos (Int.emod_eq_zero_of_dvd hdv)]; exact one_ne_zero
    rw [ite_eq_left hev, ite_eq_right (not_not.2 hdv)]
    exact stage_T6 hc hT1 hfi1
  · have hev : ¬ evalE f1 (.eq (.mod (FP.V FP.RN.fi) (FP.V FP.RN.q)) (FP.C 0)) ≠ 0 := by
      simp only [evalE, FP.V, FP.C, hfi1, hq1, not_not]
      rw [if_neg (fun h => hdv (Int.dvd_of_emod_eq_zero h))]
    rw [ite_eq_right hev, ite_eq_left hdv]
    exact stage_skip (PR pp) (lawEx_skip (PR pp) f1) hT1

end T6

end IntegerFactorization
