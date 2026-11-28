import IntegerFactorization.Sec6.DescentLawT8

/-!
# Tier `pT7` of the trial body: `FactorPos(C)`, `tuned` twice (program-semantics work, Sec. 6)
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

section T7

variable {pp : ParamProgs}

open Classical in
/-- `a ≥ 1` for a primitive point of the box (`a = 0` forces `E = 0` and then `b = 0`). -/
theorem latBox_a_pos {P : Params} {q rq : ℕ} {w : ℤ × ℤ} (hw : w ∈ P.latBox q rq)
    (hg1 : Int.gcd w.1 w.2 = 1) : 1 ≤ w.1 := by
  unfold Params.latBox at hw
  rw [Finset.mem_filter, Params.Bq, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hw
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hw
  by_contra hlt
  have h0 : (0 : ℤ) ≤ ⌈(3 : ℚ) * P.Efun q / 4⌉ := Int.ceil_nonneg (by positivity)
  have hw1 : w.1 = 0 := by omega
  have hE : (P.Efun q : ℚ) ≤ 0 := by
    have := Int.ceil_le.1 (h1.trans hw1.le)
    push_cast at this
    linarith
  have hE0 : P.Efun q = 0 := by
    have : (P.Efun q : ℚ) = 0 := le_antisymm hE (by positivity)
    exact_mod_cast this
  rw [hE0] at h3 h4
  simp at h3 h4
  have hw2 : w.2 = 0 := by omega
  rw [hw1, hw2] at hg1
  simp at hg1

/-- `X := M a^d`. -/
theorem det_powM (f : Frame) (M a d : ℤ) (hM : f.getSc FP.RN.M = M) (ha : f.getSc FP.RN.a = a)
    (hd : f.getSc FP.RN.d = d) (hd0 : 0 ≤ d) :
    ∃ f', DetE (PR pp) FP.powMS f f' ∧ f'.getSc FP.RN.X = M * a ^ d.toNat ∧
      Pres [FP.RN.X, FP.RN.i] [] f f' := by
  let I : ℕ → Frame → Prop := fun n f' =>
    f'.getSc FP.RN.X = M * a ^ n ∧ (∀ x, x ≠ FP.RN.X → x ≠ FP.RN.i → f'.getSc x = f.getSc x) ∧
      (∀ k, f'.getAr k = f.getAr k) ∧ f'.getSc FP.RN.i = n
  set f0 := f.setSc FP.RN.X (evalE f (FP.V FP.RN.M)) with hf0
  obtain ⟨f', hdet, hI⟩ := DetE.for_ (procs := PR pp) (v := FP.RN.i) (lo := FP.C 0)
    (hi := FP.V FP.RN.d) (body := .assign FP.RN.X (.mul (FP.V FP.RN.X) (FP.V FP.RN.a))) I 0 d.toNat
    (Nat.zero_le _) f0 (by simp [FP.C, evalE]) ⟨by simp [hf0, evalE, FP.V, hM, Frame.getSc_setSc],
      fun x hx hxi => by simp [hf0, Frame.getSc_setSc, hx, hxi], fun k => by simp [hf0], by simp⟩
    (fun n f' hI => ⟨hI.2.2.2, by
      simp only [evalE, FP.V]
      rw [hI.2.1 _ (by decide) (by decide), hd]; omega⟩)
    (fun n f' _ _ hI => by
      refine ⟨f'.setSc FP.RN.X (evalE f' (.mul (FP.V FP.RN.X) (FP.V FP.RN.a))),
        DetE.assign _ _ _, by simp [Frame.getSc_setSc, hI.2.2.2], ?_, ?_⟩
      · simp only [evalE, FP.V, Frame.getSc_setSc]
        rw [if_neg (by decide), hI.2.1 _ (by decide) (by decide), hd]; omega
      · refine ⟨?_, fun x hx hxi => ?_, fun k => by simp [hI.2.2.1 k], by simp⟩
        · simp [evalE, FP.V, Frame.getSc_setSc, hI.1, hI.2.1 FP.RN.a (by decide) (by decide), ha,
            pow_succ, mul_assoc]
        · simp [Frame.getSc_setSc, hx, hxi, hI.2.1 x hx hxi])
  refine ⟨f', (DetE.assign _ _ _).seq hdet, hI.1, ?_, ?_⟩
  · intro x hx
    exact hI.2.1 x (fun h => hx (by simp [h])) (fun h => hx (by simp [h]))
  · intro k _
    exact hI.2.2.1 k

theorem evalE_le (f : Frame) (A B : Expr) :
    evalE f (FP.le A B) ≠ 0 ↔ evalE f A ≤ evalE f B := by
  simp only [FP.le, evalE]
  split_ifs <;> simp_all <;> omega

/-- **Leaf `tuned`** on registers `[N, xreg, yreg, kreg]` (from `NodeEnv.tuned`). -/
theorem det_tunedCallE {P : Params} (hE : NodeEnv pp P) (f : Frame) (xreg yreg kreg : ℕ)
    (x y k : ℕ) (hN : f.getSc FP.RN.N = P.N) (hX : f.getSc xreg = x)
    (hy : f.getSc yreg = y) (hk : f.getSc kreg = k) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hyN : y ≤ P.N) :
    DetE (PR pp) (FP.callA (LIx pp).tuned [FP.RN.N, xreg, yreg, kreg] FP.RN.tmp) f
      (f.setAr FP.RN.tmp [((P.tuned ((x : ℚ) / (y : ℚ)) k).1 : ℤ),
        ((P.tuned ((x : ℚ) / (y : ℚ)) k).2 : ℤ)]) := by
  obtain ⟨T0, S0, hd⟩ := hE.tuned x y k hx1 hy1 hyN
  have hcf : calleeFrame f [FP.RN.N, xreg, yreg, kreg] [] =
      ⟨[(P.N : ℤ), (x : ℤ), (y : ℤ), (k : ℤ)], []⟩ := by
    simp [calleeFrame, hN, hX, hy, hk]
  have hi : 14 < ((FP.stdLib pp).progs pp).length := by simp [FP.FactorLib.progs]
  exact lawEx_leafDet pp 14 hi (args := [FP.RN.N, xreg, yreg, kreg]) (arrArgs := [])
    (o := FP.RN.tmp) (fr := f) (T0 := T0) (S0 := S0) (by rw [hcf]; exact hd)

/-- **Leaf `tuned`** on registers `[N, X, y, kk]`. -/
theorem det_tunedCall {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) (f : Frame) (yreg : ℕ)
    (x y k : ℕ) (hN : f.getSc FP.RN.N = n.C.P.N) (hX : f.getSc FP.RN.X = x)
    (hy : f.getSc yreg = y) (hk : f.getSc FP.RN.kk = k) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hyN : y ≤ n.C.P.N) :
    DetE (PR pp) (FP.callA (LIx pp).tuned [FP.RN.N, FP.RN.X, yreg, FP.RN.kk] FP.RN.tmp) f
      (f.setAr FP.RN.tmp [((n.C.P.tuned ((x : ℚ) / (y : ℚ)) k).1 : ℤ),
        ((n.C.P.tuned ((x : ℚ) / (y : ℚ)) k).2 : ℤ)]) :=
  det_tunedCallE hc.hE f _ _ _ x y k hN hX hy hk hx1 hy1 hyN

/-- **Tier 7** (`pT7`): the factorizations of `C_ι`, `C_ι′`, `X := M a^d`, the two `tuned`
calls, and the test `2^100 ≤ y₁, y₂`. -/
theorem stage_T7 {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) {k0 : ℤ} {f : Frame}
    (hf : TB n (Caps.prog pp n.C.P.N) k0 w f)
    (hCi : f.getSc FP.RN.Ci = n.X.fs n.ι w / n.q) (hCi2 : f.getSc FP.RN.Ci2 = n.X.fs n.ι.other w)
    (hr1 : 1 ≤ n.X.fs n.ι w / n.q ∧ n.X.fs n.ι w / n.q ≤ n.C.P.sqrtHalf)
    (hr2 : 1 ≤ n.X.fs n.ι.other w ∧ n.X.fs n.ι.other w ≤ n.C.P.sqrtHalf) :
    Stage (PR pp) (FP.pT7 (LIx pp)) f (TJ n (Caps.prog pp n.C.P.N) k0) tview
      (DescCtx.nt5 n.X (Caps.prog pp n.C.P.N) n.ι (n.C.P.bucket n.q) n.q n.rq n.H w) := by
  set cp := Caps.prog pp n.C.P.N with hcp
  have hf0 := hf
  set Cv : ℤ := n.X.fs n.ι w / n.q with hCv
  set Cv2 : ℤ := n.X.fs n.ι.other w with hCv2
  have hq2 : 2 ≤ n.q := hc.hQ.1.two_le
  have hqN : n.q ≤ n.C.P.N := hc.hQ.2.2.1.trans Params.Q0_le_N
  have hlt : n.C.P.sqrtHalf < n.C.P.N := by
    have h1 : Nat.sqrt n.C.P.N ≤ n.C.P.N := Nat.sqrt_le_self _
    unfold Params.sqrtHalf; omega
  have ha1 : 1 ≤ w.1 := latBox_a_pos hc.hw hc.hg1
  -- step 1: `FactorPos(C_ι)`
  have hF1 : 2 ≤ f.getSc FP.RN.Ci → FactorLawAt pp (f.getSc FP.RN.Ci).toNat := fun h => by
    rw [hCi] at h ⊢
    exact hc.hF _ (by omega) (by omega)
  have d1 := det_factorPos (pp := pp) f FP.RN.Ci FP.RN.facC hF1
  rw [hCi, facWord_if_one _ hr1.1] at d1
  set f1 := f.setAr FP.RN.facC (FP.facWord Cv.toNat) with hf1
  have hT1 : TB n cp k0 w f1 := hf0.pres (Pres.setAr _ _ _) (by simp [keySc, loadScs])
    (by simp [arrs])
  -- step 2: `FactorPos(C_ι′)`
  have hCi2' : f1.getSc FP.RN.Ci2 = Cv2 := by simpa [hf1] using hCi2
  have hF2 : 2 ≤ f1.getSc FP.RN.Ci2 → FactorLawAt pp (f1.getSc FP.RN.Ci2).toNat := fun h => by
    rw [hCi2'] at h ⊢
    exact hc.hF _ (by omega) (by omega)
  have d2 := det_factorPos (pp := pp) f1 FP.RN.Ci2 FP.RN.facC2 hF2
  rw [hCi2', facWord_if_one _ hr2.1] at d2
  set f2 := f1.setAr FP.RN.facC2 (FP.facWord Cv2.toNat) with hf2
  have hT2 : TB n cp k0 w f2 := hT1.pres (Pres.setAr _ _ _) (by simp [keySc, loadScs])
    (by simp [arrs])
  have key : ∀ g, TB n cp k0 w g → g.getSc FP.RN.N = n.C.P.N ∧ g.getSc FP.RN.q = n.q ∧
      g.getSc FP.RN.one = 1 ∧ g.getSc FP.RN.big = 2 ^ 100 ∧ g.getSc FP.RN.M = n.C.P.M ∧
      g.getSc FP.RN.d = n.C.P.d ∧
      g.getSc FP.RN.kk = ((min (n.C.P.bucket n.q + 2) n.C.P.J : ℕ) : ℤ) ∧
      g.getSc FP.RN.a = w.1 := fun g hg => by
    obtain ⟨-, hq, -, -, -, hN, -, -, hd, -, hM, -, -, -, -, -, -, h1, hbig, -⟩ := hg.1.1.1
    refine ⟨hN, hq, h1, hbig, hM, hd, ?_, hg.2.2.1⟩
    have := hg.1.1.2.2.2.2.1
    rw [this]
  -- step 3: `X := M a^d`
  obtain ⟨f3, d3, hX3, hp3⟩ := det_powM (pp := pp) f2 n.C.P.M w.1 n.C.P.d
    (key f2 hT2).2.2.2.2.1 (key f2 hT2).2.2.2.2.2.2.2 (key f2 hT2).2.2.2.2.2.1 (by positivity)
  have hT3 : TB n cp k0 w f3 := hT2.pres hp3 (by simp [keySc, loadScs]) (by simp [arrs])
  set xv : ℕ := n.C.P.M * w.1.toNat ^ n.C.P.d with hxv
  have hxw : (w.1.toNat : ℤ) = w.1 := Int.toNat_of_nonneg (by omega)
  have hX3' : f3.getSc FP.RN.X = (xv : ℤ) := by
    rw [hX3, hxv]; push_cast; rw [hxw]; simp
  have hx1 : 1 ≤ xv := Nat.mul_pos hc.hE.M_pos (pow_pos (by omega) _)
  set kk : ℕ := min (n.C.P.bucket n.q + 2) n.C.P.J with hkkd
  -- step 4: the first `tuned` call
  obtain ⟨kN, kq, k1, kbig, kM, kd, kk3, ka⟩ := key f3 hT3
  have d4 := det_tunedCall hc f3 FP.RN.q xv n.q kk kN hX3' kq kk3 hx1 (by omega) hqN
  set f4 := f3.setAr FP.RN.tmp [((n.C.P.tuned ((xv : ℚ) / (n.q : ℚ)) kk).1 : ℤ),
    ((n.C.P.tuned ((xv : ℚ) / (n.q : ℚ)) kk).2 : ℤ)] with hf4
  have hT4 : TB n cp k0 w f4 := hT3.pres (Pres.setAr _ _ _) (by simp [keySc, loadScs])
    (by simp [arrs])
  have d5 := DetE.assign (procs := PR pp) FP.RN.u1 (FP.ix FP.RN.tmp (FP.C 0)) f4
  set f5 := f4.setSc FP.RN.u1 (evalE f4 (FP.ix FP.RN.tmp (FP.C 0))) with hf5
  have hT5 : TB n cp k0 w f5 := hT4.pres (Pres.setSc _ _ _) (by simp [keySc, loadScs])
    (by simp [arrs])
  have d6 := DetE.assign (procs := PR pp) FP.RN.y1 (FP.ix FP.RN.tmp (FP.C 1)) f5
  set f6 := f5.setSc FP.RN.y1 (evalE f5 (FP.ix FP.RN.tmp (FP.C 1))) with hf6
  have hT6 : TB n cp k0 w f6 := hT5.pres (Pres.setSc _ _ _) (by simp [keySc, loadScs])
    (by simp [arrs])
  -- step 7: the second `tuned` call
  obtain ⟨kN6, kq6, k16, kbig6, kM6, kd6, kk6, ka6⟩ := key f6 hT6
  have hX6 : f6.getSc FP.RN.X = (xv : ℤ) := by
    simp [hf6, hf5, hf4, Frame.getSc_setSc, hX3']
  have hone6 : f6.getSc FP.RN.one = ((1 : ℕ) : ℤ) := by rw [k16]; rfl
  have d7 := det_tunedCall hc f6 FP.RN.one xv 1 kk kN6 hX6 hone6 kk6 hx1 le_rfl (by omega)
  set f7 := f6.setAr FP.RN.tmp [((n.C.P.tuned ((xv : ℚ) / ((1 : ℕ) : ℚ)) kk).1 : ℤ),
    ((n.C.P.tuned ((xv : ℚ) / ((1 : ℕ) : ℚ)) kk).2 : ℤ)] with hf7
  have hT7 : TB n cp k0 w f7 := hT6.pres (Pres.setAr _ _ _) (by simp [keySc, loadScs])
    (by simp [arrs])
  have d8 := DetE.assign (procs := PR pp) FP.RN.u2 (FP.ix FP.RN.tmp (FP.C 0)) f7
  set f8 := f7.setSc FP.RN.u2 (evalE f7 (FP.ix FP.RN.tmp (FP.C 0))) with hf8
  have hT8 : TB n cp k0 w f8 := hT7.pres (Pres.setSc _ _ _) (by simp [keySc, loadScs])
    (by simp [arrs])
  have d9 := DetE.assign (procs := PR pp) FP.RN.y2 (FP.ix FP.RN.tmp (FP.C 1)) f8
  set f9 := f8.setSc FP.RN.y2 (evalE f8 (FP.ix FP.RN.tmp (FP.C 1))) with hf9
  have hT9 : TB n cp k0 w f9 := hT8.pres (Pres.setSc _ _ _) (by simp [keySc, loadScs])
    (by simp [arrs])
  have hS : FP.pT7 (LIx pp) = FP.seqs ([FP.callA FP.Idx.factorPos [FP.RN.Ci] FP.RN.facC,
      FP.callA FP.Idx.factorPos [FP.RN.Ci2] FP.RN.facC2, FP.powMS,
      FP.callA (LIx pp).tuned [FP.RN.N, FP.RN.X, FP.RN.q, FP.RN.kk] FP.RN.tmp,
      .assign FP.RN.u1 (FP.ix FP.RN.tmp (FP.C 0)), .assign FP.RN.y1 (FP.ix FP.RN.tmp (FP.C 1)),
      FP.callA (LIx pp).tuned [FP.RN.N, FP.RN.X, FP.RN.one, FP.RN.kk] FP.RN.tmp,
      .assign FP.RN.u2 (FP.ix FP.RN.tmp (FP.C 0)), .assign FP.RN.y2 (FP.ix FP.RN.tmp (FP.C 1))] ++
      [FP.when (FP.andE (FP.le (FP.V FP.RN.big) (FP.V FP.RN.y1))
        (FP.le (FP.V FP.RN.big) (FP.V FP.RN.y2))) (FP.pT8 (LIx pp))]) := rfl
  rw [hS]
  refine Stage.seqs_det (procs := PR pp) _ (by simp) _
    ⟨f1, d1, f2, d2, f3, d3, f4, d4, f5, d5, f6, d6, f7, d7, f8, d8, f9, d9, rfl⟩ ?_
  show Stage (PR pp) (FP.when (FP.andE (FP.le (FP.V FP.RN.big) (FP.V FP.RN.y1))
    (FP.le (FP.V FP.RN.big) (FP.V FP.RN.y2))) (FP.pT8 (LIx pp))) f9 _ _ _
  refine Stage.ite ?_
  set tn := n.X.tunedNode (n.C.P.bucket n.q) n.q w with htn
  have hxq : (xv : ℚ) = (n.C.P.M : ℚ) * (w.1 : ℚ) ^ n.C.P.d := by
    have h1 : ((w.1.toNat : ℕ) : ℚ) = (w.1 : ℚ) := by
      exact_mod_cast hxw
    rw [hxv]; push_cast; rw [h1]
  have ht1 : n.C.P.tuned ((xv : ℚ) / (n.q : ℚ)) kk = tn.1 := by
    simp only [htn, DescCtx.tunedNode, hxq]; rfl
  have ht2 : n.C.P.tuned ((xv : ℚ) / ((1 : ℕ) : ℚ)) kk = tn.2 := by
    simp only [htn, DescCtx.tunedNode, hxq]; simp; rfl
  have ht2' : n.C.P.tuned (xv : ℚ) kk = tn.2 := by simpa using ht2
  have hy1 : f9.getSc FP.RN.y1 = (tn.1.2 : ℤ) := by
    simp [hf9, hf8, hf7, hf6, hf5, hf4, Frame.getSc_setSc, evalE, FP.ix, FP.C, ht1]
  have hu1 : f9.getSc FP.RN.u1 = (tn.1.1 : ℤ) := by
    simp [hf9, hf8, hf7, hf6, hf5, hf4, Frame.getSc_setSc, evalE, FP.ix, FP.C, ht1]
  have hy2 : f9.getSc FP.RN.y2 = (tn.2.2 : ℤ) := by
    simp [hf9, hf8, hf7, Frame.getSc_setSc, evalE, FP.ix, FP.C, ht2']
  have hu2 : f9.getSc FP.RN.u2 = (tn.2.1 : ℤ) := by
    simp [hf9, hf8, hf7, Frame.getSc_setSc, evalE, FP.ix, FP.C, ht2']
  have hbig9 : f9.getSc FP.RN.big = 2 ^ 100 := (key f9 hT9).2.2.2.1
  have h100 : ∀ a : ℕ, (2 : ℤ) ^ 100 ≤ (a : ℤ) ↔ 2 ^ 100 ≤ a := fun a => by
    exact_mod_cast Iff.rfl
  have hev : evalE f9 (FP.andE (FP.le (FP.V FP.RN.big) (FP.V FP.RN.y1))
      (FP.le (FP.V FP.RN.big) (FP.V FP.RN.y2))) ≠ 0 ↔
      2 ^ 100 ≤ tn.1.2 ∧ 2 ^ 100 ≤ tn.2.2 := by
    rw [evalE_andE, evalE_le, evalE_le]
    simp only [evalE, FP.V, hbig9, hy1, hy2, h100]
  unfold DescCtx.nt5
  dsimp only
  by_cases hb : tn.1.2 < 2 ^ 100 ∨ tn.2.2 < 2 ^ 100
  · have hn : ¬ (evalE f9 (FP.andE (FP.le (FP.V FP.RN.big) (FP.V FP.RN.y1))
        (FP.le (FP.V FP.RN.big) (FP.V FP.RN.y2))) ≠ 0) := by
      rw [hev]; omega
    rw [ite_eq_right hn, ite_eq_left hb]
    exact stage_skip (PR pp) (lawEx_skip (PR pp) f9) hT9
  · have hp : evalE f9 (FP.andE (FP.le (FP.V FP.RN.big) (FP.V FP.RN.y1))
        (FP.le (FP.V FP.RN.big) (FP.V FP.RN.y2))) ≠ 0 := by
      rw [hev]; omega
    rw [ite_eq_left hp, ite_eq_right hb]
    have e3 : ∀ a, f3.getAr a = f2.getAr a := fun a => hp3.2 a (by simp)
    have hfC : f9.getAr FP.RN.facC = FP.facWord (n.X.fs n.ι w / n.q).toNat := by
      simp [hf9, hf8, hf7, hf6, hf5, hf4, e3, hf2, hf1, Frame.getAr_setAr, hCv]
    have hfC2 : f9.getAr FP.RN.facC2 = FP.facWord (n.X.fs n.ι.other w).toNat := by
      simp [hf9, hf8, hf7, hf6, hf5, hf4, e3, hf2, Frame.getAr_setAr, hCv2]
    rw [not_or, not_lt, not_lt] at hb
    exact stage_T8 hc hT9 hr1.1 hr2.1 hfC hfC2 hy1 hu1 hy2 hu2 hb.1 hb.2

end T7

end IntegerFactorization
