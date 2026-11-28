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

theorem facWord_if_one (c : ℤ) (hc : 1 ≤ c) :
    (if 2 ≤ c then FP.facWord c.toNat else []) = FP.facWord c.toNat := by
  by_cases h2 : 2 ≤ c
  · rw [if_pos h2]
  · have : c = 1 := by omega
    subst this
    simp [FP.facWord]

theorem evalE_le (f : Frame) (A B : Expr) :
    evalE f (FP.le A B) ≠ 0 ↔ evalE f A ≤ evalE f B := by
  simp only [FP.le, evalE]
  split_ifs <;> simp_all <;> omega

/-- **Leaf `tuned`** on registers `[N, X, y, kk]`. -/
theorem det_tunedCall {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) (f : Frame) (yreg : ℕ)
    (x y k : ℕ) (hN : f.getSc FP.RN.N = n.C.P.N) (hX : f.getSc FP.RN.X = x)
    (hy : f.getSc yreg = y) (hk : f.getSc FP.RN.kk = k) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hyN : y ≤ n.C.P.N) :
    DetE (PR pp) (FP.callA (LIx pp).tuned [FP.RN.N, FP.RN.X, yreg, FP.RN.kk] FP.RN.tmp) f
      (f.setAr FP.RN.tmp [((n.C.P.tuned ((x : ℚ) / (y : ℚ)) k).1 : ℤ),
        ((n.C.P.tuned ((x : ℚ) / (y : ℚ)) k).2 : ℤ)]) := by
  obtain ⟨T0, S0, hd⟩ := hc.hE.tuned x y k hx1 hy1 hyN
  have hcf : calleeFrame f [FP.RN.N, FP.RN.X, yreg, FP.RN.kk] [] =
      ⟨[(n.C.P.N : ℤ), (x : ℤ), (y : ℤ), (k : ℤ)], []⟩ := by
    simp [calleeFrame, hN, hX, hy, hk]
  have hi : 14 < ((FP.stdLib pp).progs pp).length := by simp [FP.FactorLib.progs]
  exact lawEx_leafDet pp 14 hi (args := [FP.RN.N, FP.RN.X, yreg, FP.RN.kk]) (arrArgs := [])
    (o := FP.RN.tmp) (fr := f) (T0 := T0) (S0 := S0) (by rw [hcf]; exact hd)

/-- **Tier 7** (`pT7`): the factorizations of `C_ι`, `C_ι′`, `X := M a^d`, the two `tuned`
calls, and the test `2^100 ≤ y₁, y₂`. -/
theorem stage_T7 {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) {k0 : ℤ} {f : Frame}
    (hf : TB n (Caps.prog pp n.C.P.N) k0 w f)
    (hCi : f.getSc FP.RN.Ci = n.X.fs n.ι w / n.q) (hCi2 : f.getSc FP.RN.Ci2 = n.X.fs n.ι.other w)
    (hr1 : 1 ≤ n.X.fs n.ι w / n.q ∧ n.X.fs n.ι w / n.q ≤ n.C.P.sqrtHalf)
    (hr2 : 1 ≤ n.X.fs n.ι.other w ∧ n.X.fs n.ι.other w ≤ n.C.P.sqrtHalf) :
    Stage (PR pp) (FP.pT7 (LIx pp)) f (TJ n (Caps.prog pp n.C.P.N) k0) tview
      (DescCtx.nt5 n.X (Caps.prog pp n.C.P.N) n.ι (n.C.P.bucket n.q) n.q n.rq n.H w) := by
  sorry

end T7

end IntegerFactorization
