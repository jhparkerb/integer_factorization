import IntegerFactorization.Sec6.DescentLawT6

/-!
# Tiers `pT3`, `pT4` of the trial body: the `A_alg` checks (program-semantics work, Sec. 6)
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

section T3

variable {pp : ParamProgs}

theorem pT4_eq (L : FP.LibIx) : FP.pT4 L = FP.seqs ((facsLoopS :: ([.clear FP.RN.aIn,
      .push FP.RN.aIn (FP.C 1), .push FP.RN.aIn (FP.V FP.RN.N), .push FP.RN.aIn (FP.V FP.RN.g0),
      .push FP.RN.aIn (FP.V FP.RN.g1), .push FP.RN.aIn (FP.V FP.RN.q),
      .push FP.RN.aIn (FP.V FP.RN.rq), .push FP.RN.aIn (FP.V FP.RN.a),
      .push FP.RN.aIn (FP.V FP.RN.b), .push FP.RN.aIn (FP.V FP.RN.r),
      FP.appendA FP.RN.aIn FP.RN.H FP.RN.i] ++ [FP.appendA FP.RN.aIn FP.RN.facs FP.RN.i])) ++
      [FP.callB L.aalg FP.RN.aIn FP.RN.tmp,
        FP.when (.eq (FP.ix FP.RN.tmp (FP.C 0)) (FP.C 1)) (FP.pT5 L)]) := rfl

theorem T4_prefix {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) {k0 : ℤ} {f : Frame}
    (hf : TB n (Caps.prog pp n.C.P.N) k0 w f) (hfacs : f.getAr FP.RN.facs = [])
    (hR : ∀ t : Fin (DescCtx.ancData n.q n.rq n.H).r,
      1 ≤ (DescCtx.ancData n.q n.rq n.H).Δ t w ∧
        (DescCtx.ancData n.q n.rq n.H).Δ t w ≤ n.C.P.sqrtHalf) :
    ∃ f3, DetRun (PR pp) (facsLoopS :: ([.clear FP.RN.aIn,
      .push FP.RN.aIn (FP.C 1), .push FP.RN.aIn (FP.V FP.RN.N), .push FP.RN.aIn (FP.V FP.RN.g0),
      .push FP.RN.aIn (FP.V FP.RN.g1), .push FP.RN.aIn (FP.V FP.RN.q),
      .push FP.RN.aIn (FP.V FP.RN.rq), .push FP.RN.aIn (FP.V FP.RN.a),
      .push FP.RN.aIn (FP.V FP.RN.b), .push FP.RN.aIn (FP.V FP.RN.r),
      FP.appendA FP.RN.aIn FP.RN.H FP.RN.i] ++ [FP.appendA FP.RN.aIn FP.RN.facs FP.RN.i])) f f3 ∧
      TB n (Caps.prog pp n.C.P.N) k0 w f3 ∧
      f3.getAr FP.RN.aIn = FP.aalgIn 1 n.C.P.N n.C.g₀ n.C.g₁ n.q n.rq w n.H ++
        FP.facsWord (DescCtx.ancData n.q n.rq n.H) w := by
  set cp := Caps.prog pp n.C.P.N with hcp
  have hf0 := hf
  obtain ⟨⟨hJ, hk⟩, hres, ha, hb⟩ := hf
  have hr : f.getSc FP.RN.r = n.H.length := hJ.2.2.2.2.2.2.2.2.2.2
  obtain ⟨f1, hdet1, hfacs1, hp1⟩ := det_facsLoop hc f hJ.1 ha hb hr hfacs hR
  have hT1 : TB n cp k0 w f1 := hf0.pres hp1 (by simp [keySc, loadScs]) (by simp [arrs])
  have hr1 : f1.getSc FP.RN.r = n.H.length := hT1.1.1.2.2.2.2.2.2.2.2.2.2
  obtain ⟨f2, hrun2, hin2, hp2⟩ := det_aIn (pp := pp) (n := n) (w := w) 1 f1
    hT1.1.1.1 hT1.2.2.1 hT1.2.2.2 hr1
  have hfacs2 : f2.getAr FP.RN.facs = FP.facsWord (DescCtx.ancData n.q n.rq n.H) w := by
    rw [hp2.2 _ (by simp)]; exact hfacs1
  have hT2 : TB n cp k0 w f2 := hT1.pres hp2 (by simp [keySc, loadScs]) (by simp [arrs])
  obtain ⟨f3, hd3, e3, p3⟩ := appendRange_det (procs := PR pp) FP.RN.aIn FP.RN.facs FP.RN.i
    (FP.C 0) (.len FP.RN.facs) f2 0 (FP.facsWord (DescCtx.ancData n.q n.rq n.H) w).length
    (Nat.zero_le _) (by decide) (by simp [FP.C, evalE]) (by rw [hfacs2])
    (fun f' _ h2 => by simp [evalE, h2 FP.RN.facs (by decide), hfacs2])
  have hin3 : f3.getAr FP.RN.aIn = FP.aalgIn 1 n.C.P.N n.C.g₀ n.C.g₁ n.q n.rq w n.H ++
      FP.facsWord (DescCtx.ancData n.q n.rq n.H) w := by
    rw [e3, hin2, hfacs2]; simp
  have hT3 : TB n cp k0 w f3 := hT2.pres p3 (by simp [keySc, loadScs]) (by simp [arrs])
  exact ⟨f3, ⟨f1, hdet1, detRun_append _ _ hrun2 ⟨f3, hd3, rfl⟩⟩, hT3, hin3⟩

theorem T4_tail {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) {k0 : ℤ} {f3 : Frame}
    (hT3 : TB n (Caps.prog pp n.C.P.N) k0 w f3)
    (hin3 : f3.getAr FP.RN.aIn = FP.aalgIn 1 n.C.P.N n.C.g₀ n.C.g₁ n.q n.rq w n.H ++
      FP.facsWord (DescCtx.ancData n.q n.rq n.H) w)
    (hR : ∀ t : Fin (DescCtx.ancData n.q n.rq n.H).r,
      1 ≤ (DescCtx.ancData n.q n.rq n.H).Δ t w ∧
        (DescCtx.ancData n.q n.rq n.H).Δ t w ≤ n.C.P.sqrtHalf) :
    Stage (PR pp) (.seq (FP.callB (LIx pp).aalg FP.RN.aIn FP.RN.tmp)
      (FP.when (.eq (FP.ix FP.RN.tmp (FP.C 0)) (FP.C 1)) (FP.pT5 (LIx pp)))) f3
      (TJ n (Caps.prog pp n.C.P.N) k0) tview
      (DescCtx.nt2 n.X (Caps.prog pp n.C.P.N) n.ι (n.C.P.bucket n.q) n.q n.rq n.H w) := by
  set cp := Caps.prog pp n.C.P.N with hcp
  refine Stage.seq_det (det_aalg1 hc f3 hin3) ?_
  set D := DescCtx.ancData n.q n.rq n.H with hD
  classical
  set Q1 : Prop := w ∈ n.C.P.Aalg n.C.g₀ n.C.g₁ D with hQ1
  set f4 := f3.setAr FP.RN.tmp [if (∀ t : Fin D.r, 1 ≤ D.Δ t w ∧ D.Δ t w ≤ n.C.P.sqrtHalf) ∧ Q1
    then 1 else 0] with hf4
  have hp4 : Pres [] [FP.RN.tmp] f3 f4 := Pres.setAr _ _ _
  have hT4 : TB n cp k0 w f4 := hT3.pres hp4 (by simp [keySc, loadScs]) (by simp [arrs])
  refine Stage.ite ?_
  have hev : evalE f4 (.eq (FP.ix FP.RN.tmp (FP.C 0)) (FP.C 1)) ≠ 0 ↔ Q1 := by
    simp [evalE, hf4, hR]
  unfold DescCtx.nt2
  dsimp only
  by_cases hA : Q1
  · rw [ite_eq_left (hev.2 hA), ite_eq_right (not_not.2 ⟨hR, hA⟩)]
    exact stage_T5 hc hT4
  · rw [ite_eq_right (fun h => hA (hev.1 h)), ite_eq_left (fun h => hA h.2)]
    exact stage_skip (PR pp) (lawEx_skip (PR pp) f4) hT4

/-- **Tier 4** (`pT4`): the `Δ′_t` factorizations and `aalg` mode 1 (given the range checks of
mode 0 and `facs = []`). -/
theorem stage_T4 {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) {k0 : ℤ} {f : Frame}
    (hf : TB n (Caps.prog pp n.C.P.N) k0 w f) (hfacs : f.getAr FP.RN.facs = [])
    (hR : ∀ t : Fin (DescCtx.ancData n.q n.rq n.H).r,
      1 ≤ (DescCtx.ancData n.q n.rq n.H).Δ t w ∧
        (DescCtx.ancData n.q n.rq n.H).Δ t w ≤ n.C.P.sqrtHalf) :
    Stage (PR pp) (FP.pT4 (LIx pp)) f (TJ n (Caps.prog pp n.C.P.N) k0) tview
      (DescCtx.nt2 n.X (Caps.prog pp n.C.P.N) n.ι (n.C.P.bucket n.q) n.q n.rq n.H w) := by
  obtain ⟨f3, hrun, hT3, hin3⟩ := T4_prefix hc hf hfacs hR
  rw [pT4_eq]
  exact Stage.seqs_det (procs := PR pp) _ (by simp) _ hrun (T4_tail hc hT3 hin3 hR)

/-- **Tiers 3 to 8** (`pT3`): the `A_alg` checks (`pT3`, `pT4`: leaf `aalg`, modes 0 and 1, the
`Δ′_t` factorizations by `hF`), `f_ι(a)` (`pT5`, `det_formEval`), `C_ι, C_ι′` (`pT6`), the
`tuned` parameters (`pT7`: `FactorPos` by `hF`, leaf `tuned` with `1 ≤ M a^d` by `M_pos` and
`a ≥ 1`), and `wt` and the coin (`pT8`: leaf `wt`, `bernP_lawSpec`, `bernOut ↔ coin`). -/
theorem stage_T3 (pp : ParamProgs) {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (n : NC) (hP : n.C.P = P) (hQ : QOK P n.q n.rq) (hchk : n.X.nodeChecks n.ι n.q n.rq n.H)
    (k0 : ℤ) (w : ℤ × ℤ) (hw : w ∈ P.latBox n.q n.rq) (hg1 : Int.gcd w.1 w.2 = 1)
    (f : Frame) (hf : TB n (Caps.prog pp P.N) k0 w f) :
    Stage (PR pp) (FP.pT3 (LIx pp)) f (TJ n (Caps.prog pp P.N) k0) tview
      (DescCtx.nt2 n.X (Caps.prog pp P.N) n.ι (P.bucket n.q) n.q n.rq n.H w) := by
  subst hP
  have hc : TCtx pp n w := ⟨hE, hF, hpp, hQ, hw, hg1⟩
  clear hE hF hpp hQ hw hg1 hchk
  set cp := Caps.prog pp n.C.P.N with hcp
  obtain ⟨⟨hJ, hk⟩, hres, ha, hb⟩ := hf
  have hf : TB n cp k0 w f := ⟨⟨hJ, hk⟩, hres, ha, hb⟩
  have hr : f.getSc FP.RN.r = n.H.length := hJ.2.2.2.2.2.2.2.2.2.2
  -- the prefix: `clear facs`, then the input of `aalg`
  set f0 := f.setAr FP.RN.facs [] with hf0
  have hp0 : Pres [] [FP.RN.facs] f f0 := Pres.setAr _ _ _
  have hT0 : TB n cp k0 w f0 := hf.pres hp0 (by simp [keySc, loadScs]) (by simp [arrs])
  obtain ⟨f1, hrun1, hin1, hpr1⟩ := det_aIn (pp := pp) (n := n) (w := w) 0 f0
    hT0.1.1.1 hT0.2.2.1 hT0.2.2.2 (by rw [hp0.1 _ (by simp)]; exact hr)
  have hp1 := hp0.trans hpr1
  have hT1 : TB n cp k0 w f1 := hf.pres hp1 (by simp [keySc, loadScs]) (by simp [arrs])
  have hfacs1 : f1.getAr FP.RN.facs = [] := by
    rw [hpr1.2 _ (by simp), hf0]; simp
  have hS : FP.pT3 (LIx pp) = FP.seqs ((Stmt.clear FP.RN.facs :: [.clear FP.RN.aIn,
      .push FP.RN.aIn (FP.C 0), .push FP.RN.aIn (FP.V FP.RN.N), .push FP.RN.aIn (FP.V FP.RN.g0),
      .push FP.RN.aIn (FP.V FP.RN.g1), .push FP.RN.aIn (FP.V FP.RN.q),
      .push FP.RN.aIn (FP.V FP.RN.rq), .push FP.RN.aIn (FP.V FP.RN.a),
      .push FP.RN.aIn (FP.V FP.RN.b), .push FP.RN.aIn (FP.V FP.RN.r),
      FP.appendA FP.RN.aIn FP.RN.H FP.RN.i]) ++
      [FP.callB (LIx pp).aalg FP.RN.aIn FP.RN.tmp,
        FP.when (.eq (FP.ix FP.RN.tmp (FP.C 0)) (FP.C 1)) (FP.pT4 (LIx pp))]) := rfl
  rw [hS]
  refine Stage.seqs_det (procs := PR pp) _ (by simp) _ ⟨f0, DetE.clear _ f, hrun1⟩ ?_
  show Stage (PR pp) (.seq (FP.callB (LIx pp).aalg FP.RN.aIn FP.RN.tmp)
    (FP.when (.eq (FP.ix FP.RN.tmp (FP.C 0)) (FP.C 1)) (FP.pT4 (LIx pp)))) f1 _ _ _
  refine Stage.seq_det (det_aalg0 hc f1 hin1) ?_
  set D := DescCtx.ancData n.q n.rq n.H with hD
  set Q0 : Prop := ∀ t : Fin D.r, 1 ≤ D.Δ t w ∧ D.Δ t w ≤ n.C.P.sqrtHalf ∧
    (D.astar t).1 * n.C.P.Efun n.q ≤ n.C.P.Mwed * D.Δ t w with hQ0
  classical
  set f2 := f1.setAr FP.RN.tmp [if Q0 then 1 else 0] with hf2
  have hp2 : Pres [] [FP.RN.tmp] f1 f2 := Pres.setAr _ _ _
  have hT2 : TB n cp k0 w f2 := hT1.pres hp2 (by simp [keySc, loadScs]) (by simp [arrs])
  refine Stage.ite ?_
  have hev : evalE f2 (.eq (FP.ix FP.RN.tmp (FP.C 0)) (FP.C 1)) ≠ 0 ↔ Q0 := by
    simp [evalE, hf2]
  by_cases hq0 : Q0
  · rw [ite_eq_left (hev.2 hq0)]
    refine stage_T4 hc hT2
      (by rw [hf2, Frame.getAr_setAr, ite_eq_right (by decide)]; exact hfacs1) ?_
    intro t
    exact ⟨(hq0 t).1, (hq0 t).2.1⟩
  · rw [ite_eq_right (fun h => hq0 (hev.1 h))]
    have hnt : DescCtx.nt2 n.X cp n.ι (n.C.P.bucket n.q) n.q n.rq n.H w =
        Dist.pure .skip := by
      unfold DescCtx.nt2
      refine ite_eq_left ?_
      rintro ⟨hR, hA⟩
      refine hq0 fun t => ⟨(hR t).1, (hR t).2, ?_⟩
      have hA' := hA
      unfold Params.Aalg at hA'
      rw [Finset.mem_filter] at hA'
      exact (hA'.2.2 t).1
    rw [hnt]
    have := Stage.det (procs := PR pp) (J := TJ n cp k0) tview (lawEx_skip (PR pp) f2) hT2.1
    have ht : tview f2 = .skip := by simp [tview, hT2.2.1]
    rwa [ht] at this

end T3

end IntegerFactorization
