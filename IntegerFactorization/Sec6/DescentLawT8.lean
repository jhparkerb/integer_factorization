import IntegerFactorization.Sec6.DescentLawT3H

/-!
# Tier `pT8` of the trial body: `wt` twice and the coin (program-semantics work, Sec. 6)
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

section T8

variable {pp : ParamProgs}

/-- `res := 1` (accept) preserves `LoopInv`, given the `Acc` facts. -/
theorem LoopInv.setRes1 {n : NC} {cp : Caps} {f : Frame} (h : n.LoopInv cp f)
    (hres : f.getSc FP.RN.res = 0)
    (hacc : n.Acc (f.getSc FP.RN.a, f.getSc FP.RN.b) f) :
    n.LoopInv cp (f.setSc FP.RN.res 1) := by
  obtain ⟨hl, hT, hEr, hj, hkk, hk0, hg0, -, -, -, hr⟩ := h
  have hne : ∀ x, x ≠ FP.RN.res → (f.setSc FP.RN.res 1).getSc x = f.getSc x :=
    fun x hx => by simp [Frame.getSc_setSc, hx]
  obtain ⟨-, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hacc
  have hl' : n.Load (f.setSc FP.RN.res 1) := NC.Load_setSc _ (by decide) hl
  refine ⟨hl', ?_, ?_, ?_, ?_, ?_, ?_, Or.inr (Or.inl ?_), fun _ => ?_, fun h => ?_, ?_⟩
  · rw [hne _ (by decide)]; exact hT
  · rw [hne _ (by decide)]; exact hEr
  · rw [hne _ (by decide)]; exact hj
  · rw [hne _ (by decide)]; exact hkk
  · rw [hne _ (by decide)]; exact hk0
  · rw [hne _ (by decide)]; exact hg0
  · simp [Frame.getSc_setSc]
  · refine ⟨hl', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Frame.getSc_setSc] using a1
    · simpa [Frame.getSc_setSc] using a2
    · simpa [Frame.getSc_setSc] using a3
    · simpa [Frame.getSc_setSc] using a4
    · simpa [Frame.getSc_setSc] using a5
    · simpa [Frame.getSc_setSc] using a6
    · simpa using a7
    · simpa using a8
  · simp [Frame.getSc_setSc] at h
  · rw [hne _ (by decide)]; exact hr

theorem facWord_length_eq (L : List ℕ) (e : ℕ → ℕ) :
    (L.flatMap fun p : ℕ => [(p : ℤ), (e p : ℤ)]).length = 2 * L.length := by
  induction L with
  | nil => simp
  | cons p L ih => simp [List.flatMap_cons, ih]; ring

theorem facWord_length_even (L : List ℕ) (e : ℕ → ℕ) :
    Even (L.flatMap fun p : ℕ => [(p : ℤ), (e p : ℤ)]).length :=
  ⟨L.length, by rw [facWord_length_eq]; ring⟩

theorem facWord_getD_even (L : List ℕ) (e : ℕ → ℕ) (i : ℕ) (hi : i < L.length) :
    (L.flatMap fun p : ℕ => [(p : ℤ), (e p : ℤ)]).getD (2 * i) 0 = ((L[i] : ℕ) : ℤ) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons p L ih =>
    cases i with
    | zero => simp
    | succ i =>
      have := ih i (by simpa using hi)
      have h2 : 2 * (i + 1) = 2 * i + 1 + 1 := by ring
      rw [h2]
      simpa [List.flatMap_cons] using this

theorem decode_flatMap (L : List ℕ) (e : ℕ → ℕ) :
    decodeFactored (L.flatMap fun p : ℕ => [(p : ℤ), (e p : ℤ)]) =
      (L.map fun p => p ^ e p).prod := by
  induction L with
  | nil => simp [decodeFactored]
  | cons p L ih => simp [List.flatMap_cons, decodeFactored, ih]

/-- A factorization word of `m ≥ 1` has the shape required by the `wt` leaf. -/
theorem facWord_wtShape (m : ℕ) (hm : 1 ≤ m) :
    Even (FP.facWord m).length ∧
      (∀ i, 2 * i < (FP.facWord m).length → ((FP.facWord m).getD (2 * i) 0).toNat.Prime) ∧
      decodeFactored (FP.facWord m) = m := by
  unfold FP.facWord
  refine ⟨facWord_length_even _ _, fun i hi => ?_, ?_⟩
  · have h2 : i < (m.primeFactors.sort (· ≤ ·)).length := by
      rw [facWord_length_eq] at hi
      omega
    rw [facWord_getD_even _ _ i h2]
    simp only [Int.toNat_natCast]
    exact Nat.prime_of_mem_primeFactors ((Finset.mem_sort _).1 (List.getElem_mem h2))
  · rw [decode_flatMap]
    have hnd := Finset.sort_nodup m.primeFactors (· ≤ ·)
    have := List.prod_toFinset (fun p : ℕ => p ^ m.factorization p) hnd
    rw [Finset.sort_toFinset] at this
    rw [← this]
    exact (Nat.prod_primeFactors_pow_factorization (n := m) (by omega)).symm

theorem tuned_ten_le (P : Params) (X : ℚ) (k : ℕ) (h : 2 ^ 100 ≤ (P.tuned X k).2) :
    10 ≤ (P.tuned X k).1 := by
  obtain ⟨⟨-, -, -, -, -, h10, -⟩, hu⟩ := tuned_fst_of_pos (P := P) (X := X) (k := k)
    (lt_of_lt_of_le (by positivity) h)
  rw [hu]
  omega

/-- `wt` through the leaf: `[nu, de] := w̃_{y,u}(m)`. -/
theorem det_wtS {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) (f : Frame)
    (yreg ureg facreg nu de : ℕ) (m y u : ℕ) (hm : 1 ≤ m) (hy : f.getSc yreg = y)
    (hu : f.getSc ureg = u) (hfac : f.getAr facreg = FP.facWord m) (hy100 : 2 ^ 100 ≤ y)
    (hu10 : 10 ≤ u) (hnd : nu ≠ de) :
    ∃ f', DetE (PR pp) (FP.wtS (LIx pp) yreg ureg facreg nu de) f f' ∧
      f'.getSc nu = (wt y u (m : ℤ)).num ∧ f'.getSc de = ((wt y u (m : ℤ)).den : ℤ) ∧
      Pres [nu, de] [FP.RN.tmp] f f' := by
  obtain ⟨hev, hpr, hdec⟩ := facWord_wtShape m hm
  obtain ⟨T0, S0, hd⟩ := hc.hE.wt y u (FP.facWord m) hy100 hu10 hev hpr (by rw [hdec]; exact hm)
  rw [hdec] at hd
  have hcf : calleeFrame f [yreg, ureg] [facreg] = ⟨[(y : ℤ), (u : ℤ)], [FP.facWord m]⟩ := by
    simp [calleeFrame, hy, hu, hfac]
  have hi : 15 < ((FP.stdLib pp).progs pp).length := by simp [FP.FactorLib.progs]
  have s1 : DetE (PR pp) (.call (LIx pp).wt [yreg, ureg] [facreg] [] [FP.RN.tmp]) f
      (f.setAr FP.RN.tmp [(wt y u (m : ℤ)).num, ((wt y u (m : ℤ)).den : ℤ)]) :=
    lawEx_leafDet pp 15 hi (args := [yreg, ureg]) (arrArgs := [facreg]) (o := FP.RN.tmp)
      (fr := f) (T0 := T0) (S0 := S0) (by rw [hcf]; exact hd)
  set f1 := f.setAr FP.RN.tmp [(wt y u (m : ℤ)).num, ((wt y u (m : ℤ)).den : ℤ)] with hf1
  have s2 := DetE.assign (procs := PR pp) nu (FP.ix FP.RN.tmp (FP.C 0)) f1
  set f2 := f1.setSc nu (evalE f1 (FP.ix FP.RN.tmp (FP.C 0))) with hf2
  have s3 := DetE.assign (procs := PR pp) de (FP.ix FP.RN.tmp (FP.C 1)) f2
  set f3 := f2.setSc de (evalE f2 (FP.ix FP.RN.tmp (FP.C 1))) with hf3
  refine ⟨f3, DetE.seqs_cons (by simp) s1 (DetE.seqs_cons (by simp) s2 s3), ?_, ?_, ?_⟩
  · simp [hf3, hf2, hf1, Frame.getSc_setSc, evalE, hnd]
  · simp [hf3, hf2, hf1, Frame.getSc_setSc, evalE]
  · have := ((Pres.setAr FP.RN.tmp [(wt y u (m : ℤ)).num, ((wt y u (m : ℤ)).den : ℤ)] f).trans
      (Pres.setSc nu (evalE f1 (FP.ix FP.RN.tmp (FP.C 0))) f1)).trans
      (Pres.setSc de (evalE f2 (FP.ix FP.RN.tmp (FP.C 1))) f2)
    exact this.mono (by simp) (by simp)

/-- The tail of `pT8`: `res := 2` on a timeout, `res := 1` on a success. -/
theorem stage_T8_tail {n : NC} {w : ℤ × ℤ} {k0 : ℤ} {g : Frame}
    (hg : TB n (Caps.prog pp n.C.P.N) k0 w g)
    (hC : 1 ≤ n.X.fs n.ι w / n.q) (hC2 : 1 ≤ n.X.fs n.ι.other w)
    (hfC : g.getAr FP.RN.facC = FP.facWord (n.X.fs n.ι w / n.q).toNat)
    (hfC2 : g.getAr FP.RN.facC2 = FP.facWord (n.X.fs n.ι.other w).toNat) :
    Stage (PR pp) (.ite (.eq (.len FP.RN.tmp) (FP.C 0)) (.assign FP.RN.res (FP.C 2))
      (FP.when (.eq (FP.ix FP.RN.tmp (FP.C 0)) (FP.C 1)) (.assign FP.RN.res (FP.C 1)))) g
      (TJ n (Caps.prog pp n.C.P.N) k0) tview
      (Dist.pure (if (g.getAr FP.RN.tmp).length = 0 then TrialStep.fail
        else if (g.getAr FP.RN.tmp).getD 0 0 = 1 then TrialStep.accept w else TrialStep.skip)) := by
  have hw' : (g.getSc FP.RN.a, g.getSc FP.RN.b) = w := Prod.ext hg.2.2.1 hg.2.2.2
  have hacc : n.Acc (g.getSc FP.RN.a, g.getSc FP.RN.b) g := by
    rw [hw']
    exact ⟨hg.1.1.1, hg.2.2.1, hg.2.2.2, hg.1.1.2.2.2.1, hg.1.1.2.2.2.2.1, hC, hC2, hfC, hfC2⟩
  refine Stage.ite ?_
  by_cases hl : (g.getAr FP.RN.tmp).length = 0
  · have hc : evalE g (.eq (.len FP.RN.tmp) (FP.C 0)) ≠ 0 := by simp [evalE, FP.C, hl]
    rw [ite_eq_left hc, ite_eq_left hl]
    have hJ' : TJ n (Caps.prog pp n.C.P.N) k0 (g.setSc FP.RN.res (evalE g (FP.C 2))) :=
      ⟨by simpa [evalE, FP.C] using LoopInv.setRes2 hg.1.1, by simp [Frame.getSc_setSc, hg.1.2]⟩
    have := Stage.det (procs := PR pp) tview (lawEx_assign (PR pp) FP.RN.res (FP.C 2) g) hJ'
    have ht : tview (g.setSc FP.RN.res (evalE g (FP.C 2))) = .fail := by
      simp [tview, Frame.getSc_setSc, evalE, FP.C]
    rwa [ht] at this
  · have hc : ¬ evalE g (.eq (.len FP.RN.tmp) (FP.C 0)) ≠ 0 := by simp [evalE, FP.C, hl]
    rw [ite_eq_right hc, ite_eq_right hl]
    refine Stage.ite ?_
    by_cases h1 : (g.getAr FP.RN.tmp).getD 0 0 = 1
    · have hc1 : evalE g (.eq (FP.ix FP.RN.tmp (FP.C 0)) (FP.C 1)) ≠ 0 := by
        simp [evalE, FP.ix, FP.C]
        simpa [List.getD_eq_getElem?_getD] using h1
      rw [ite_eq_left hc1, ite_eq_left h1]
      have hJ' : TJ n (Caps.prog pp n.C.P.N) k0 (g.setSc FP.RN.res (evalE g (FP.C 1))) :=
        ⟨by simpa [evalE, FP.C] using LoopInv.setRes1 hg.1.1 hg.2.1 hacc,
          by simp [Frame.getSc_setSc, hg.1.2]⟩
      have := Stage.det (procs := PR pp) tview (lawEx_assign (PR pp) FP.RN.res (FP.C 1) g) hJ'
      have ht : tview (g.setSc FP.RN.res (evalE g (FP.C 1))) = .accept w := by
        simp [tview, Frame.getSc_setSc, evalE, FP.C, ← hw']
      rwa [ht] at this
    · have hc1 : ¬ evalE g (.eq (FP.ix FP.RN.tmp (FP.C 0)) (FP.C 1)) ≠ 0 := by
        simp [evalE, FP.ix, FP.C]
        simpa [List.getD_eq_getElem?_getD] using h1
      rw [ite_eq_right hc1, ite_eq_right h1]
      exact stage_skip (PR pp) (lawEx_skip (PR pp) g) hg

/-- The continuation of the coin: `fail` on a timeout, `accept w` on `[1]`, else `skip`. -/
def coinK (w : ℤ × ℤ) (l : List ℤ) : Dist (TrialStep (ℤ × ℤ)) :=
  Dist.pure (if l.length = 0 then TrialStep.fail
    else if l.getD 0 0 = 1 then TrialStep.accept w else TrialStep.skip)

/-- The capped coin of `bern` on `(num₁ num₂, den₁ den₂)` followed by `coinK` is the last tier
`nt6` of the model. -/
theorem bern_bind_eq {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) (cap : ℕ)
    (hcap : cap = ⌈10 * ((n.C.P.L1h : ℝ) + 1) ^ 2⌉₊) :
    (bernOut ((wt (n.X.tunedNode (n.C.P.bucket n.q) n.q w).1.2
        (n.X.tunedNode (n.C.P.bucket n.q) n.q w).1.1 (n.X.fs n.ι w / n.q)).num *
      (wt (n.X.tunedNode (n.C.P.bucket n.q) n.q w).2.2
        (n.X.tunedNode (n.C.P.bucket n.q) n.q w).2.1 (n.X.fs n.ι.other w)).num)
      (((wt (n.X.tunedNode (n.C.P.bucket n.q) n.q w).1.2
        (n.X.tunedNode (n.C.P.bucket n.q) n.q w).1.1 (n.X.fs n.ι w / n.q)).den : ℤ) *
      ((wt (n.X.tunedNode (n.C.P.bucket n.q) n.q w).2.2
        (n.X.tunedNode (n.C.P.bucket n.q) n.q w).2.1 (n.X.fs n.ι.other w)).den : ℤ)) cap).bind
      (coinK w) =
    DescCtx.nt6 n.X (Caps.prog pp n.C.P.N) n.ι (n.C.P.bucket n.q) n.q n.rq n.H w := by
  sorry

/-- **Tier 8** (`pT8`): `wt` twice, the coin `bern`; `res := 1` on a success, `2` on a timeout. -/
theorem stage_T8 {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) {k0 : ℤ} {f : Frame}
    (hf : TB n (Caps.prog pp n.C.P.N) k0 w f)
    (hC : 1 ≤ n.X.fs n.ι w / n.q) (hC2 : 1 ≤ n.X.fs n.ι.other w)
    (hfC : f.getAr FP.RN.facC = FP.facWord (n.X.fs n.ι w / n.q).toNat)
    (hfC2 : f.getAr FP.RN.facC2 = FP.facWord (n.X.fs n.ι.other w).toNat)
    (hy1 : f.getSc FP.RN.y1 = ((n.X.tunedNode (n.C.P.bucket n.q) n.q w).1.2 : ℤ))
    (hu1 : f.getSc FP.RN.u1 = ((n.X.tunedNode (n.C.P.bucket n.q) n.q w).1.1 : ℤ))
    (hy2 : f.getSc FP.RN.y2 = ((n.X.tunedNode (n.C.P.bucket n.q) n.q w).2.2 : ℤ))
    (hu2 : f.getSc FP.RN.u2 = ((n.X.tunedNode (n.C.P.bucket n.q) n.q w).2.1 : ℤ))
    (hb1 : 2 ^ 100 ≤ (n.X.tunedNode (n.C.P.bucket n.q) n.q w).1.2)
    (hb2 : 2 ^ 100 ≤ (n.X.tunedNode (n.C.P.bucket n.q) n.q w).2.2) :
    Stage (PR pp) (FP.pT8 (LIx pp)) f (TJ n (Caps.prog pp n.C.P.N) k0) tview
      (DescCtx.nt6 n.X (Caps.prog pp n.C.P.N) n.ι (n.C.P.bucket n.q) n.q n.rq n.H w) := by
  set cp := Caps.prog pp n.C.P.N with hcp
  have hf0 := hf
  set Cv : ℤ := n.X.fs n.ι w / n.q with hCv
  set Cv2 : ℤ := n.X.fs n.ι.other w with hCv2
  set tn := n.X.tunedNode (n.C.P.bucket n.q) n.q w with htn
  have hCvn : (Cv.toNat : ℤ) = Cv := Int.toNat_of_nonneg (by omega)
  have hCv2n : (Cv2.toNat : ℤ) = Cv2 := Int.toNat_of_nonneg (by omega)
  -- the two `wt` calls
  obtain ⟨f1, d1, hn1, hd1, p1⟩ := det_wtS hc f FP.RN.y1 FP.RN.u1 FP.RN.facC FP.RN.num1
    FP.RN.den1 Cv.toNat tn.1.2 tn.1.1 (by omega) hy1 hu1 hfC hb1
    (tuned_ten_le _ _ _ hb1) (by decide)
  rw [hCvn] at hn1 hd1
  have hT1 : TB n cp k0 w f1 := hf0.pres p1 (by simp [keySc, loadScs]) (by simp [arrs])
  obtain ⟨f2, d2, hn2, hd2, p2⟩ := det_wtS hc f1 FP.RN.y2 FP.RN.u2 FP.RN.facC2 FP.RN.num2
    FP.RN.den2 Cv2.toNat tn.2.2 tn.2.1 (by omega) (by rw [p1.1 _ (by simp), hy2])
    (by rw [p1.1 _ (by simp), hu2]) (by rw [p1.2 _ (by simp), hfC2]) hb2
    (tuned_ten_le _ _ _ hb2) (by decide)
  rw [hCv2n] at hn2 hd2
  have hT2 : TB n cp k0 w f2 := hT1.pres p2 (by simp [keySc, loadScs]) (by simp [arrs])
  sorry

end T8

end IntegerFactorization
