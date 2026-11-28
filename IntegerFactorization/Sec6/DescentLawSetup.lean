import IntegerFactorization.Sec6.DescentLawNodeCalls

/-!
# The setup of the trial loop of `algNodeS` (program-semantics work, Sec. 6)

The bucket loop (`bucketS`), the leaf calls `ttry`, `efun`, and the `kk` assignments.
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

theorem paramWord_ladder (P : Params) (k : ℕ) (hk : k ≤ P.J) :
    (FP.paramWord P).getD (FP.PW.Y0 + k) 0 = (P.Y k : ℤ) := by
  unfold FP.paramWord FP.PW.Y0
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp [List.getElem?_map, List.getElem?_range (show k < P.J + 1 by omega)]

theorem yAt_det {procs : List Stmt} (P : Params) (dst : ℕ) (kE : Expr) (f : Frame)
    (hprm : f.getAr FP.RN.prm = FP.paramWord P) (hJ : f.getSc FP.RN.J = P.J) (kv : ℕ)
    (hk : evalE f kE = kv) :
    DetE procs (FP.yAtS dst kE) f (f.setSc dst (P.Y kv)) := by
  unfold FP.yAtS
  by_cases h0 : kv = 0
  · have hc : evalE f (.eq kE (FP.C 0)) ≠ 0 := by simp [evalE, hk, h0]
    refine DetE.ite_pos hc ?_
    have := DetE.assign (procs := procs) dst (FP.ix FP.RN.prm (FP.C FP.PW.Y0)) f
    have hv : evalE f (FP.ix FP.RN.prm (FP.C FP.PW.Y0)) = (P.Y kv : ℤ) := by
      have := paramWord_ladder P 0 (Nat.zero_le _)
      subst h0
      simpa [evalE, hprm] using this
    rwa [hv] at this
  · have hc : evalE f (.eq kE (FP.C 0)) = 0 := by simp [evalE, hk, h0]
    refine DetE.ite_neg hc ?_
    by_cases h1 : kv < P.J
    · have hc2 : evalE f (.lt kE (FP.V FP.RN.J)) ≠ 0 := by simp [evalE, hk, hJ, h1]
      refine DetE.ite_pos hc2 ?_
      have := DetE.assign (procs := procs) dst
        (FP.ix FP.RN.prm (.add (FP.C FP.PW.Y0) kE)) f
      have hv : evalE f (FP.ix FP.RN.prm (.add (FP.C FP.PW.Y0) kE)) = (P.Y kv : ℤ) := by
        have := paramWord_ladder P kv h1.le
        have e : ((FP.PW.Y0 : ℤ) + kv).toNat = FP.PW.Y0 + kv := by omega
        simp only [evalE, hprm, hk, e]
        exact this
      rwa [hv] at this
    · have hc2 : evalE f (.lt kE (FP.V FP.RN.J)) = 0 := by simp [evalE, hk, hJ, h1]
      refine DetE.ite_neg hc2 ?_
      have := DetE.assign (procs := procs) dst (FP.ix FP.RN.prm (FP.C FP.PW.B)) f
      have hv : evalE f (FP.ix FP.RN.prm (FP.C FP.PW.B)) = (P.Y kv : ℤ) := by
        have hY : P.Y kv = P.B := by simp [Params.Y, h0, h1]
        rw [hY]
        have hB : (FP.paramWord P).getD FP.PW.B 0 = P.B := rfl
        simp only [evalE, hprm]
        exact hB
      rwa [hv] at this

theorem bucket_eq (P : Params) (q jn : ℕ) (hlt : ∀ i < jn, ¬ P.InBucket i q)
    (h : jn = P.J ∨ (jn < P.J ∧ P.InBucket jn q)) : P.bucket q = jn := by
  classical
  unfold Params.bucket
  by_cases hex : ∃ j, j < P.J ∧ P.InBucket j q
  · rw [dif_pos hex]
    rcases h with h | ⟨h1, h2⟩
    · obtain ⟨j, hj, hb⟩ := hex
      exact absurd hb (hlt j (by omega))
    · exact (Nat.find_eq_iff hex).2 ⟨⟨h1, h2⟩, fun i hi ⟨_, h3⟩ => hlt i hi h3⟩
  · rw [dif_neg hex]
    rcases h with h | ⟨h1, h2⟩
    · exact h.symm
    · exact absurd ⟨jn, h1, h2⟩ hex

open FP FP.RN in
/-- The body of the bucket loop. -/
def bucketBody : Stmt :=
  seqs [
      yAtS y1 (.add (V j) (C 1)), yAtS y2 (V j),
      .ite (andE (.lt (V y1) (V q)) (le (V q) (V y2))) (.assign found (C 1))
        (.assign j (.add (V j) (C 1)))]

theorem bucket_det {procs : List Stmt} (P : Params) (q : ℕ) (f : Frame)
    (hprm : f.getAr FP.RN.prm = FP.paramWord P) (hJ : f.getSc FP.RN.J = P.J)
    (hq : f.getSc FP.RN.q = q) :
    ∃ f', DetE procs FP.bucketS f f' ∧ f'.getSc FP.RN.j = (P.bucket q : ℕ) ∧
      (∀ y, y ≠ FP.RN.j → y ≠ FP.RN.found → y ≠ FP.RN.y1 → y ≠ FP.RN.y2 →
        f'.getSc y = f.getSc y) ∧ ∀ a, f'.getAr a = f.getAr a := by
  classical
  let Jv : Frame → Prop := fun g =>
    ∃ jn : ℕ, g.getSc FP.RN.j = jn ∧ jn ≤ P.J ∧ (∀ i < jn, ¬ P.InBucket i q) ∧
      (g.getSc FP.RN.found = 0 ∨ (g.getSc FP.RN.found = 1 ∧ jn < P.J ∧ P.InBucket jn q)) ∧
      (∀ y, y ≠ FP.RN.j → y ≠ FP.RN.found → y ≠ FP.RN.y1 → y ≠ FP.RN.y2 →
        g.getSc y = f.getSc y) ∧ ∀ a, g.getAr a = f.getAr a
  let f2 := (f.setSc FP.RN.j (evalE f (FP.C 0))).setSc FP.RN.found
    (evalE (f.setSc FP.RN.j (evalE f (FP.C 0))) (FP.C 0))
  have hJ2 : Jv f2 := by
    refine ⟨0, by simp [f2, evalE], Nat.zero_le _, fun i hi => absurd hi (by omega), ?_, ?_, ?_⟩
    · left; simp [f2, evalE]
    · intro y h1 h2 _ _; simp [f2, h1, h2, evalE]
    · intro a; simp [f2]
  have hbody : ∀ g, Jv g → evalE g (FP.andE (.eq (FP.V FP.RN.found) (FP.C 0))
      (.lt (FP.V FP.RN.j) (FP.V FP.RN.J))) ≠ 0 →
      ∃ g₁, DetE procs bucketBody g g₁ ∧ Jv g₁ ∧
        (if g₁.getSc FP.RN.found = 0 then P.J + 1 - (g₁.getSc FP.RN.j).toNat else 0) <
        (if g.getSc FP.RN.found = 0 then P.J + 1 - (g.getSc FP.RN.j).toNat else 0) := by
    rintro g ⟨jn, hj, hjJ, hlt, hf, hag, har⟩ hc
    have hgJ : g.getSc FP.RN.J = P.J := by
      rw [hag _ (by decide) (by decide) (by decide) (by decide), hJ]
    have hgq : g.getSc FP.RN.q = q := by
      rw [hag _ (by decide) (by decide) (by decide) (by decide), hq]
    have hgp : g.getAr FP.RN.prm = FP.paramWord P := by rw [har, hprm]
    simp only [FP.andE, evalE] at hc
    have hfound : g.getSc FP.RN.found = 0 := by
      by_contra hne; simp [hne] at hc
    have hjlt : jn < P.J := by
      have : g.getSc FP.RN.j < g.getSc FP.RN.J := by
        by_contra hn; simp [hfound, hn] at hc
      rw [hj, hgJ] at this; exact_mod_cast this
    have s1 := yAt_det (procs := procs) P FP.RN.y1 (.add (FP.V FP.RN.j) (FP.C 1)) g hgp hgJ
      (jn + 1) (by simp [evalE, hj])
    set g1 := g.setSc FP.RN.y1 (P.Y (jn + 1) : ℤ) with hg1
    have s2 := yAt_det (procs := procs) P FP.RN.y2 (FP.V FP.RN.j) g1 (by simpa [hg1] using hgp)
      (by simpa [hg1] using hgJ) jn (by simp [evalE, hg1, hj])
    set g2 := g1.setSc FP.RN.y2 (P.Y jn : ℤ) with hg2
    have hy1 : g2.getSc FP.RN.y1 = P.Y (jn + 1) := by simp [hg2, hg1]
    have hy2 : g2.getSc FP.RN.y2 = P.Y jn := by simp [hg2]
    have hgq2 : g2.getSc FP.RN.q = q := by simp [hg2, hg1, hgq]
    have key : evalE g2 (FP.andE (.lt (FP.V FP.RN.y1) (FP.V FP.RN.q))
        (FP.le (FP.V FP.RN.q) (FP.V FP.RN.y2))) ≠ 0 ↔ P.InBucket jn q := by
      simp only [FP.andE, FP.le, evalE, hy1, hy2, hgq2, Params.InBucket]
      by_cases h1 : (P.Y (jn + 1) : ℤ) < q <;> by_cases h2 : (q : ℤ) < P.Y jn <;>
        simp [h1, h2] <;> omega
    have hgf : g2.getSc FP.RN.found = 0 := by simp [hg2, hg1, hfound]
    have hgj : g2.getSc FP.RN.j = jn := by simp [hg2, hg1, hj]
    have hga : ∀ a, g2.getAr a = f.getAr a := by intro a; simp [hg2, hg1, har]
    have hgg : ∀ y, y ≠ FP.RN.y1 → y ≠ FP.RN.y2 → g2.getSc y = g.getSc y := by
      intro y h1 h2; simp [hg2, hg1, h1, h2]
    by_cases hb : P.InBucket jn q
    · have hcond := key.2 hb
      refine ⟨_, DetE.seqs_cons (by simp) s1 (DetE.seqs_cons (by simp) s2
        (DetE.ite_pos hcond (DetE.assign FP.RN.found (FP.C 1) g2))), ?_, ?_⟩
      · refine ⟨jn, ?_, hjJ, hlt, Or.inr ⟨?_, hjlt, hb⟩, ?_, ?_⟩
        · simp [hg2, hg1, hj]
        · simp [evalE]
        · intro y h1 h2 h3 h4
          simp [h2, hg2, hg1, h3, h4, hag y h1 h2 h3 h4]
        · intro a; simp [hga]
      · simp only [Frame.getSc_setSc, ite_true, evalE]
        rw [ite_eq_right (by decide), hfound, hj]
        simp
        omega
    · have hcond : evalE g2 (FP.andE (.lt (FP.V FP.RN.y1) (FP.V FP.RN.q))
          (FP.le (FP.V FP.RN.q) (FP.V FP.RN.y2))) = 0 := by
        by_contra hne; exact hb (key.1 hne)
      refine ⟨_, DetE.seqs_cons (by simp) s1 (DetE.seqs_cons (by simp) s2
        (DetE.ite_neg hcond (DetE.assign FP.RN.j (.add (FP.V FP.RN.j) (FP.C 1)) g2))), ?_, ?_⟩
      · have ej : evalE g2 (.add (FP.V FP.RN.j) (FP.C 1)) = ((jn + 1 : ℕ) : ℤ) := by
          simp [evalE, hgj]
        rw [ej]
        refine ⟨jn + 1, by simp, by omega, ?_, Or.inl ?_, ?_, ?_⟩
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
          · exact hlt i h
          · subst h; exact hb
        · simp [hgf]
        · intro y h1 h2 h3 h4
          rw [Frame.getSc_setSc, ite_eq_right h1, hgg y h3 h4, hag y h1 h2 h3 h4]
        · intro a; simp [hga]
      · have ej : evalE g2 (.add (FP.V FP.RN.j) (FP.C 1)) = ((jn + 1 : ℕ) : ℤ) := by
          simp [evalE, hgj]
        rw [ej]
        simp only [Frame.getSc_setSc, ite_true, hgf, hfound, hj,
          ite_eq_right (show ¬ FP.RN.found = FP.RN.j by decide)]
        simp
        omega
  have hw := DetE.while_ (procs := procs) (c := FP.andE (.eq (FP.V FP.RN.found) (FP.C 0))
    (.lt (FP.V FP.RN.j) (FP.V FP.RN.J))) (body := bucketBody) (J := Jv)
    (fun g => if g.getSc FP.RN.found = 0 then P.J + 1 - (g.getSc FP.RN.j).toNat else 0)
    hbody f2 hJ2
  obtain ⟨f3, hd, ⟨jn, hj, hjJ, hlt, hf, hag, har⟩, hc⟩ := hw
  have hgJ : f3.getSc FP.RN.J = P.J := by
    rw [hag _ (by decide) (by decide) (by decide) (by decide), hJ]
  have hdone : jn = P.J ∨ (jn < P.J ∧ P.InBucket jn q) := by
    rcases hf with hf | ⟨hf1, hf2, hf3⟩
    · left
      by_contra hne
      have : jn < P.J := by omega
      simp [FP.andE, evalE, hf, hj, hgJ, this] at hc
    · right; exact ⟨hf2, hf3⟩
  refine ⟨f3, DetE.seqs_cons (by simp) (DetE.assign FP.RN.j (FP.C 0) f)
    (DetE.seqs_cons (by simp) (DetE.assign FP.RN.found (FP.C 0) _) hd), ?_, ?_, ?_⟩
  · rw [hj, bucket_eq P q jn hlt hdone]
  · intro y h1 h2 h3 h4
    rw [hag y h1 h2 h3 h4]
  · intro a; rw [har]

theorem loadRegs_ne2 : ∀ y ∈ loadRegs, y ≠ FP.RN.j ∧ y ≠ FP.RN.found ∧ y ≠ FP.RN.y1 ∧
    y ≠ FP.RN.y2 ∧ y ≠ FP.RN.kap ∧ y ≠ FP.RN.T ∧ y ≠ FP.RN.E ∧ y ≠ FP.RN.kk ∧
    y ≠ FP.RN.res ∧ y ≠ FP.RN.k ∧ y ≠ FP.RN.g := by
  unfold loadRegs; decide

open Classical in
theorem setup_gen (pp : ParamProgs) (C : PolyCtx) (q₀ : ℕ) (c₁ c₂ : C.Vec) (ι : Side)
    (q rq : ℕ) (H : List HEntry) (σ : ℤ) (fuel : ℕ) (Tn Ev : ℕ)
    (hT : ∃ T0 S0 : ℝ, (FP.stdLib pp).ttry.DetFr ⟨[(C.P.N : ℤ), (q : ℤ), 1], []⟩ [(Tn : ℤ)] T0 S0)
    (hEf : ∃ T0 S0 : ℝ, pp.Ef.DetFr ⟨[(C.P.N : ℤ), (q : ℤ)], []⟩ [(Ev : ℤ)] T0 S0)
    (f : Frame) (hf : LoadD C q₀ c₁ c₂ ι q rq H σ fuel f) :
    ∃ f', DetRun (factorProgram pp).prog.procs
      [FP.bucketS, .assign FP.RN.kap (FP.C 1),
        FP.callA (FP.entries pp (FP.stdLib pp)).ttry [FP.RN.N, FP.RN.q, FP.RN.kap] FP.RN.tmp,
        .assign FP.RN.T (FP.ix FP.RN.tmp (FP.C 0)),
        FP.callA (FP.entries pp (FP.stdLib pp)).efun [FP.RN.N, FP.RN.q] FP.RN.tmp,
        .assign FP.RN.E (FP.ix FP.RN.tmp (FP.C 0)),
        .assign FP.RN.kk (.add (FP.V FP.RN.j) (FP.C 2)),
        FP.when (.lt (FP.V FP.RN.J) (FP.V FP.RN.kk)) (.assign FP.RN.kk (FP.V FP.RN.J)),
        .assign FP.RN.res (FP.C 0), .assign FP.RN.k (FP.C 0)] f f' ∧
      LoadD C q₀ c₁ c₂ ι q rq H σ fuel f' ∧ f'.getSc FP.RN.T = (Tn : ℤ) ∧
      f'.getSc FP.RN.E = (Ev : ℤ) ∧ f'.getSc FP.RN.j = (C.P.bucket q : ℕ) ∧
      f'.getSc FP.RN.kk = ((min (C.P.bucket q + 2) C.P.J : ℕ) : ℤ) ∧
      f'.getSc FP.RN.res = 0 ∧ f'.getSc FP.RN.k = 0 ∧ f'.getSc FP.RN.g = f.getSc FP.RN.g ∧
      f'.getSc FP.RN.r = f.getSc FP.RN.r := by
  classical
  obtain ⟨T0, S0, hdT⟩ := hT
  obtain ⟨T1, S1, hdE⟩ := hEf
  set procs := (factorProgram pp).prog.procs with hprocs
  set L := FP.entries pp (FP.stdLib pp) with hL
  have hf' := hf
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18,
    l19, l20, l21, l22⟩ := hf'
  obtain ⟨f1, d1, hj1, ag1, ar1⟩ := bucket_det (procs := procs) C.P q f l22 l9 l1
  have hN1 : f1.getSc FP.RN.N = C.P.N := by
    rw [ag1 _ (by decide) (by decide) (by decide) (by decide)]; exact l5
  have hq1 : f1.getSc FP.RN.q = q := by
    rw [ag1 _ (by decide) (by decide) (by decide) (by decide)]; exact l1
  have hJ1 : f1.getSc FP.RN.J = C.P.J := by
    rw [ag1 _ (by decide) (by decide) (by decide) (by decide)]; exact l9
  -- kap := 1
  have d2 := DetE.assign (procs := procs) FP.RN.kap (FP.C 1) f1
  set f2 := f1.setSc FP.RN.kap (evalE f1 (FP.C 1)) with hf2
  have hk2 : f2.getSc FP.RN.kap = 1 := by simp [hf2, evalE]
  have hcallee3 : calleeFrame f2 [FP.RN.N, FP.RN.q, FP.RN.kap] [] =
      ⟨[(C.P.N : ℤ), (q : ℤ), 1], []⟩ := by
    simp [calleeFrame, hf2, hN1, hq1, evalE]
  have d3 : DetE procs (FP.callA L.ttry [FP.RN.N, FP.RN.q, FP.RN.kap] FP.RN.tmp) f2
      (f2.setAr FP.RN.tmp [(Tn : ℤ)]) := by
    have hi : 2 < ((FP.stdLib pp).progs pp).length := by simp [FP.FactorLib.progs]
    exact lawEx_leafDet pp 2 hi (args := [FP.RN.N, FP.RN.q, FP.RN.kap]) (arrArgs := [])
      (o := FP.RN.tmp) (fr := f2) (out := [(Tn : ℤ)]) (T0 := T0) (S0 := S0)
      (by rw [hcallee3]; exact hdT)
  set f3 := f2.setAr FP.RN.tmp [(Tn : ℤ)] with hf3
  have e4 : evalE f3 (FP.ix FP.RN.tmp (FP.C 0)) = (Tn : ℤ) := by simp [evalE, hf3]
  have d4 := DetE.assign (procs := procs) FP.RN.T (FP.ix FP.RN.tmp (FP.C 0)) f3
  rw [e4] at d4
  set f4 := f3.setSc FP.RN.T (Tn : ℤ) with hf4
  have hcallee5 : calleeFrame f4 [FP.RN.N, FP.RN.q] [] = ⟨[(C.P.N : ℤ), (q : ℤ)], []⟩ := by
    simp [calleeFrame, hf4, hf3, hf2, hN1, hq1]
  have d5 : DetE procs (FP.callA L.efun [FP.RN.N, FP.RN.q] FP.RN.tmp) f4
      (f4.setAr FP.RN.tmp [(Ev : ℤ)]) := by
    have hi : 0 < ((FP.stdLib pp).progs pp).length := by simp [FP.FactorLib.progs]
    exact lawEx_leafDet pp 0 hi (args := [FP.RN.N, FP.RN.q]) (arrArgs := [])
      (o := FP.RN.tmp) (fr := f4) (out := [(Ev : ℤ)]) (T0 := T1) (S0 := S1)
      (by rw [hcallee5]; exact hdE)
  set f5 := f4.setAr FP.RN.tmp [(Ev : ℤ)] with hf5
  have e6 : evalE f5 (FP.ix FP.RN.tmp (FP.C 0)) = (Ev : ℤ) := by simp [evalE, hf5]
  have d6 := DetE.assign (procs := procs) FP.RN.E (FP.ix FP.RN.tmp (FP.C 0)) f5
  rw [e6] at d6
  set f6 := f5.setSc FP.RN.E (Ev : ℤ) with hf6
  have hj6 : f6.getSc FP.RN.j = (C.P.bucket q : ℕ) := by
    simp (config := {decide := true}) [hf6, hf5, hf4, hf3, hf2, hj1]
  have e7 : evalE f6 (.add (FP.V FP.RN.j) (FP.C 2)) = ((C.P.bucket q + 2 : ℕ) : ℤ) := by
    simp [evalE, hj6]
  have d7 := DetE.assign (procs := procs) FP.RN.kk (.add (FP.V FP.RN.j) (FP.C 2)) f6
  rw [e7] at d7
  set f7 := f6.setSc FP.RN.kk ((C.P.bucket q + 2 : ℕ) : ℤ) with hf7
  have hJ7 : f7.getSc FP.RN.J = C.P.J := by
    simp (config := {decide := true}) [hf7, hf6, hf5, hf4, hf3, hf2, hJ1]
  have hkk7 : f7.getSc FP.RN.kk = ((C.P.bucket q + 2 : ℕ) : ℤ) := by simp [hf7]
  obtain ⟨f8, d8, hkk8, hag8, har8⟩ : ∃ f8, DetE procs
      (FP.when (.lt (FP.V FP.RN.J) (FP.V FP.RN.kk)) (.assign FP.RN.kk (FP.V FP.RN.J))) f7 f8 ∧
      f8.getSc FP.RN.kk = ((min (C.P.bucket q + 2) C.P.J : ℕ) : ℤ) ∧
      (∀ y, y ≠ FP.RN.kk → f8.getSc y = f7.getSc y) ∧ ∀ a, f8.getAr a = f7.getAr a := by
    by_cases h : C.P.J < C.P.bucket q + 2
    · have hc : evalE f7 (.lt (FP.V FP.RN.J) (FP.V FP.RN.kk)) ≠ 0 := by
        simp only [evalE, hJ7, hkk7]; simp; omega
      refine ⟨_, DetE.when_pos hc (DetE.assign _ _ _), ?_, ?_, ?_⟩
      · simp only [evalE, Frame.getSc_setSc, ite_true]
        rw [hJ7, min_eq_right h.le]
      · intro y hy; simp [hy]
      · intro a; simp
    · have hc : evalE f7 (.lt (FP.V FP.RN.J) (FP.V FP.RN.kk)) = 0 := by
        simp only [evalE, hJ7, hkk7]; simp; omega
      refine ⟨_, DetE.when_neg hc, ?_, fun y _ => rfl, fun a => rfl⟩
      rw [hkk7, min_eq_left (by omega)]
  have d9 := DetE.assign (procs := procs) FP.RN.res (FP.C 0) f8
  set f9 := f8.setSc FP.RN.res (evalE f8 (FP.C 0)) with hf9
  have d10 := DetE.assign (procs := procs) FP.RN.k (FP.C 0) f9
  set f10 := f9.setSc FP.RN.k (evalE f9 (FP.C 0)) with hf10
  have hsc : ∀ y, y ≠ FP.RN.j → y ≠ FP.RN.found → y ≠ FP.RN.y1 → y ≠ FP.RN.y2 →
      y ≠ FP.RN.kap → y ≠ FP.RN.T → y ≠ FP.RN.E → y ≠ FP.RN.kk → y ≠ FP.RN.res →
      y ≠ FP.RN.k → f10.getSc y = f.getSc y := by
    intro y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [hf10, hf9, Frame.getSc_setSc, Frame.getSc_setSc, ite_eq_right h10, ite_eq_right h9,
      hag8 y h8, hf7, hf6, hf5, hf4, hf3, hf2]
    simp only [Frame.getSc_setSc, Frame.getSc_setAr, ite_eq_right h8, ite_eq_right h7,
      ite_eq_right h6, ite_eq_right h5]
    exact ag1 y h1 h2 h3 h4
  have har : ∀ a, a ≠ FP.RN.tmp → f10.getAr a = f.getAr a := by
    intro a ha
    simp only [hf10, hf9, Frame.getAr_setSc, har8 a, hf7, hf6, hf5, hf4, hf3, hf2,
      Frame.getAr_setSc, Frame.getAr_setAr, ite_eq_right ha]
    exact ar1 a
  refine ⟨f10, ⟨f1, d1, f2, d2, f3, d3, f4, d4, f5, d5, f6, d6, f7, d7, f8, d8, f9, d9, f10,
    d10, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine LoadD.congr hf ?_ ?_
    · intro y hy
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := loadRegs_ne2 y hy
      exact hsc y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    · intro a ha
      exact har a (by rcases ha with rfl | rfl | rfl <;> decide)
  · rw [hf10, hf9, Frame.getSc_setSc, Frame.getSc_setSc, ite_eq_right (by decide),
      ite_eq_right (by decide), hag8 _ (by decide), hf7, hf6, hf5]
    simp only [Frame.getSc_setSc, Frame.getSc_setAr,
      ite_eq_right (show ¬ FP.RN.T = FP.RN.kk by decide),
      ite_eq_right (show ¬ FP.RN.T = FP.RN.E by decide), hf4]
    simp
  · rw [hf10, hf9, Frame.getSc_setSc, Frame.getSc_setSc, ite_eq_right (by decide),
      ite_eq_right (by decide), hag8 _ (by decide), hf7, hf6]
    simp (config := {decide := true})
  · rw [hf10, hf9, Frame.getSc_setSc, Frame.getSc_setSc, ite_eq_right (by decide),
      ite_eq_right (by decide), hag8 _ (by decide), hf7, hf6, hf5, hf4, hf3, hf2]
    simp (config := {decide := true}) [hj1]
  · rw [hf10, hf9, Frame.getSc_setSc, Frame.getSc_setSc, ite_eq_right (by decide),
      ite_eq_right (by decide)]
    exact hkk8
  · simp [hf10, hf9, evalE]
  · simp [hf10, evalE]
  · exact (hsc _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide))
  · exact (hsc _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide))

end IntegerFactorization
