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

theorem Model.Frame.setAr_setAr_same (f : Frame) (a : ℕ) (l l' : List ℤ) :
    (f.setAr a l).setAr a l' = f.setAr a l' := by
  simp only [Frame.setAr]
  by_cases h : a < f.ar.length
  · simp [setPad, h, List.set_set]
  · have h3 : a < (f.ar ++ List.replicate (a - f.ar.length) [] ++ [l]).length := by simp; omega
    simp only [setPad, h, ite_false, h3, ite_true]
    rw [List.set_append_right _ _ (by simp; omega)]
    have : a - (f.ar.length + (a - f.ar.length)) = 0 := by omega
    simp [this]

theorem prologue_gen (pp : ParamProgs) (C : PolyCtx) (q₀ : ℕ) (c₁ c₂ : C.Vec) (ι : Side)
    (q rq : ℕ) (H : List HEntry) (σ : ℤ) (fuel : ℕ)
    (hparams : ∃ T0 S0 : ℝ, (FP.stdLib pp).params.DetFr ⟨[(C.P.N : ℤ)], []⟩
      (FP.paramWord C.P) T0 S0) (Y : List ℤ) :
    ∃ f₁, DetRun (factorProgram pp).prog.procs [.clear 0,
      FP.loadCtxS (FP.entries pp (FP.stdLib pp)),
      .assign FP.RN.other (.sub (.const 1) (.var FP.RN.side))]
      ((algFrame C q₀ c₁ c₂ ι q rq H σ fuel).setAr 0 Y) f₁ ∧
      LoadD C q₀ c₁ c₂ ι q rq H σ fuel f₁ := by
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
  refine ⟨_, ⟨fa, by
    have h := DetE.clear (procs := procs) 0 (f0.setAr 0 Y)
    rw [Frame.setAr_setAr_same] at h
    exact h, ⟨f5, hload, ⟨_, DetE.assign _ _ _, rfl⟩⟩⟩, ?_⟩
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

/-! ### The checks -/

/-- The scalar registers read by `LoadD`. -/
def loadRegs : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 48, 49, 50, 11, 29, 23, 44, 34, 64, 61]

theorem LoadD.congr {C : PolyCtx} {q₀ : ℕ} {c₁ c₂ : C.Vec} {ι : Side} {q rq : ℕ}
    {H : List HEntry} {σ : ℤ} {fuel : ℕ} {f f' : Frame}
    (h : LoadD C q₀ c₁ c₂ ι q rq H σ fuel f) (hs : ∀ y ∈ loadRegs, f'.getSc y = f.getSc y)
    (ha : ∀ a, a = 1 ∨ a = 2 ∨ a = 3 → f'.getAr a = f.getAr a) :
    LoadD C q₀ c₁ c₂ ι q rq H σ fuel f' := by
  unfold LoadD at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  all_goals first
    | (rw [hs _ (by simp [loadRegs])]; assumption)
    | (rw [ha _ (by simp)]; assumption)

theorem hist_getD (H : List HEntry) : ∀ i (hi : i < H.length),
    (FP.histWord H).getD (4 * i) 0 = (H[i]).1.1 ∧
    (FP.histWord H).getD (4 * i + 1) 0 = (H[i]).1.2 ∧
    (FP.histWord H).getD (4 * i + 2) 0 = (H[i]).2.1 ∧
    (FP.histWord H).getD (4 * i + 3) 0 = (H[i]).2.2 := by
  induction H with
  | nil => intro i hi; simp at hi
  | cons e H ih =>
    intro i hi
    cases i with
    | zero => simp [FP.histWord]
    | succ i =>
      obtain ⟨h0, h1, h2, h3⟩ := ih i (by simpa using hi)
      have e1 : 4 * (i + 1) = 4 * i + 4 := by ring
      simp only [FP.histWord, List.flatMap_cons, e1, List.getElem_cons_succ] at h0 h1 h2 h3 ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [List.getD_eq_getElem?_getD] using h0
      · simpa [List.getD_eq_getElem?_getD, show 4 * i + 4 + 1 = 4 * i + 1 + 4 by ring] using h1
      · simpa [List.getD_eq_getElem?_getD, show 4 * i + 4 + 2 = 4 * i + 2 + 4 by ring] using h2
      · simpa [List.getD_eq_getElem?_getD, show 4 * i + 4 + 3 = 4 * i + 3 + 4 by ring] using h3

theorem histWord_length (H : List HEntry) : (FP.histWord H).length = 4 * H.length := by
  induction H with
  | nil => simp [FP.histWord]
  | cons e H ih => simp [FP.histWord, List.flatMap_cons] at ih ⊢; omega

theorem hist_y (ι : Side) (Hl : List HEntry) (n : ℕ) (hn : n < Hl.length) :
    (FP.histWord Hl).getD ((4 * (n : ℤ) + (2 + (1 - encodeSide ι))).toNat) 0 =
      DescCtx.hy ι.other Hl[n] := by
  obtain ⟨h0, h1, h2, h3⟩ := hist_getD Hl n hn
  cases ι
  · have : (4 * (n : ℤ) + (2 + (1 - encodeSide .one))).toNat = 4 * n + 3 := by
      simp [encodeSide]; omega
    rw [this, h3]; rfl
  · have : (4 * (n : ℤ) + (2 + (1 - encodeSide .two))).toNat = 4 * n + 2 := by
      simp [encodeSide]; omega
    rw [this, h2]; rfl

/-- The registers the check loops read (`H`, `q`, `other`, `r`). -/
def ChkBase (ι : Side) (q : ℕ) (Hl : List HEntry) (f : Frame) : Prop :=
  f.getAr FP.RN.H = FP.histWord Hl ∧ f.getSc FP.RN.q = q ∧
    f.getSc FP.RN.other = 1 - encodeSide ι ∧ f.getSc FP.RN.r = Hl.length

theorem chk_loop1 {procs : List Stmt} (ι : Side) (q : ℕ) (Hl : List HEntry) (f : Frame)
    (hb : ChkBase ι q Hl f) :
    ∃ f', DetE procs (forS FP.RN.t (FP.C 0) (FP.V FP.RN.r)
      (FP.when (.eq (.mod (FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t))
        (.add (FP.C 2) (FP.V FP.RN.other)))) (FP.V FP.RN.q)) (FP.C 0))
        (.assign FP.RN.ok (FP.C 0)))) f f' ∧
      (f'.getSc FP.RN.ok ≠ 0 ↔ f.getSc FP.RN.ok ≠ 0 ∧
        ∀ e ∈ Hl, ¬ (q : ℤ) ∣ DescCtx.hy ι.other e) ∧
      (∀ y, y ≠ FP.RN.ok → y ≠ FP.RN.t → f'.getSc y = f.getSc y) ∧
      ∀ a, f'.getAr a = f.getAr a := by
  classical
  obtain ⟨hH, hq, ho, hr⟩ := hb
  let I : ℕ → Frame → Prop := fun n g =>
    (∀ y, y ≠ FP.RN.ok → y ≠ FP.RN.t → g.getSc y = f.getSc y) ∧
    (∀ a, g.getAr a = f.getAr a) ∧ g.getSc FP.RN.t = n ∧
    (g.getSc FP.RN.ok ≠ 0 ↔ f.getSc FP.RN.ok ≠ 0 ∧
      ∀ e ∈ Hl.take n, ¬ (q : ℤ) ∣ DescCtx.hy ι.other e)
  have hI0 : I 0 (f.setSc FP.RN.t ((0 : ℕ) : ℤ)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y h1 h2; simp [h2]
    · intro a; simp
    · simp
    · simp (config := {decide := true})
  have hv : ∀ (n : ℕ) (g : Frame), I n g → g.getSc FP.RN.t = n ∧
      evalE g (FP.V FP.RN.r) = (Hl.length : ℤ) := by
    rintro n g ⟨h1, -, h3, -⟩
    refine ⟨h3, ?_⟩
    simp only [evalE]
    rw [h1 FP.RN.r (by decide) (by decide), hr]
  have hbody : ∀ (n : ℕ) (g : Frame), 0 ≤ n → n < Hl.length → I n g →
      ∃ g₁, DetE procs (FP.when (.eq (.mod (FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t))
        (.add (FP.C 2) (FP.V FP.RN.other)))) (FP.V FP.RN.q)) (FP.C 0))
        (.assign FP.RN.ok (FP.C 0))) g g₁ ∧ g₁.getSc FP.RN.t = n ∧
        evalE g₁ (FP.V FP.RN.r) = (Hl.length : ℤ) ∧
        I (n + 1) (g₁.setSc FP.RN.t ((n + 1 : ℕ) : ℤ)) := by
    intro n g _ hn hIg
    obtain ⟨h1, h2, h3, h4⟩ := hIg
    have e1 : evalE g (.mod (FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t))
        (.add (FP.C 2) (FP.V FP.RN.other)))) (FP.V FP.RN.q)) =
        DescCtx.hy ι.other Hl[n] % (q : ℤ) := by
      have := hist_y ι Hl n hn
      simp only [evalE, h2, hH, h3, h1 FP.RN.other (by decide) (by decide), ho,
        h1 FP.RN.q (by decide) (by decide), hq]
      rw [this]
    have htake : Hl.take (n + 1) = Hl.take n ++ [Hl[n]] := List.take_succ_eq_append_getElem hn
    by_cases hc : DescCtx.hy ι.other Hl[n] % (q : ℤ) = 0
    · have hcond : evalE g (.eq (.mod (FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t))
          (.add (FP.C 2) (FP.V FP.RN.other)))) (FP.V FP.RN.q)) (FP.C 0)) ≠ 0 := by
        have key : evalE g (.eq (.mod (FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t))
            (.add (FP.C 2) (FP.V FP.RN.other)))) (FP.V FP.RN.q)) (FP.C 0)) =
            if evalE g (.mod (FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t))
            (.add (FP.C 2) (FP.V FP.RN.other)))) (FP.V FP.RN.q)) = 0 then 1 else 0 := rfl
        rw [key]; simp only [e1, hc]; simp
      refine ⟨_, DetE.when_pos hcond (DetE.assign _ _ _), ?_, ?_, ?_⟩
      · simp (config := {decide := true}) [h3]
      · simp only [evalE]
        rw [Frame.getSc_setSc, ite_eq_right (by decide), h1 FP.RN.r (by decide) (by decide), hr]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro y hy1 hy2; simp [hy1, hy2, h1]
        · intro a; simp [h2]
        · simp
        · have hdv : (q : ℤ) ∣ DescCtx.hy ι.other Hl[n] := Int.dvd_of_emod_eq_zero hc
          rw [Frame.getSc_setSc, ite_eq_right (by decide), Frame.getSc_setSc, ite_eq_left rfl]
          constructor
          · intro h; exact absurd rfl h
          · rintro ⟨-, h⟩
            exact absurd hdv (h Hl[n] (by
              rw [htake]; exact List.mem_append_right _ (List.mem_singleton_self _)))
    · have hcond : evalE g (.eq (.mod (FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t))
          (.add (FP.C 2) (FP.V FP.RN.other)))) (FP.V FP.RN.q)) (FP.C 0)) = 0 := by
        have key : evalE g (.eq (.mod (FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t))
            (.add (FP.C 2) (FP.V FP.RN.other)))) (FP.V FP.RN.q)) (FP.C 0)) =
            if evalE g (.mod (FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t))
            (.add (FP.C 2) (FP.V FP.RN.other)))) (FP.V FP.RN.q)) = 0 then 1 else 0 := rfl
        rw [key]; simp only [e1, hc]; simp
      refine ⟨_, DetE.when_neg hcond, ?_, ?_, ?_⟩
      · exact h3
      · simp only [evalE]
        rw [h1 FP.RN.r (by decide) (by decide), hr]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro y hy1 hy2; simp [hy1, hy2, h1]
        · intro a; simp [h2]
        · simp
        · have hnd : ¬ (q : ℤ) ∣ DescCtx.hy ι.other Hl[n] :=
            fun h => hc (Int.emod_eq_zero_of_dvd h)
          rw [Frame.getSc_setSc, ite_eq_right (by decide), h4]
          constructor
          · rintro ⟨a, b⟩
            refine ⟨a, fun e he => ?_⟩
            rw [htake] at he
            rcases List.mem_append.1 he with he | he
            · exact b e he
            · simp only [List.mem_singleton] at he; subst he; exact hnd
          · rintro ⟨a, b⟩
            exact ⟨a, fun e he => b e (by rw [htake]; exact List.mem_append_left _ he)⟩
  obtain ⟨f', hd, hI⟩ := DetE.for_ (procs := procs) (v := FP.RN.t) (lo := FP.C 0)
    (hi := FP.V FP.RN.r) (body := FP.when (.eq (.mod (FP.ix FP.RN.H (.add (.mul (FP.C 4)
      (FP.V FP.RN.t)) (.add (FP.C 2) (FP.V FP.RN.other)))) (FP.V FP.RN.q)) (FP.C 0))
      (.assign FP.RN.ok (FP.C 0))) I 0 Hl.length (Nat.zero_le _) f (by simp [evalE]) hI0 hv hbody
  obtain ⟨h1, h2, -, h4⟩ := hI
  refine ⟨f', hd, ?_, h1, h2⟩
  rw [h4, List.take_length]

open FP FP.RN in
/-- The inner statement of the second check loop. -/
def chkBody : Stmt :=
  let h (o : Expr) (tt : ℕ) : Expr := ix H (.add (.mul (C 4) (V tt)) o)
  seqs [
      .assign X (.sub (.mul (h (C 1) t) (h (C 0) t2)) (.mul (h (C 0) t) (h (C 1) t2))),
      when (.eq (.mod (V X) (V q)) (C 0)) (.assign ok (C 0))]

/-- The cross term `b*_i a*_j − a*_i b*_j`. -/
def xx (Hl : List HEntry) (i j : ℕ) (hi : i < Hl.length) (hj : j < Hl.length) : ℤ :=
  (Hl[i]).1.2 * (Hl[j]).1.1 - (Hl[i]).1.1 * (Hl[j]).1.2

theorem chk_inner {procs : List Stmt} (ι : Side) (q : ℕ) (Hl : List HEntry) (g : Frame)
    (hb : ChkBase ι q Hl g) (i : ℕ) (hi : i < Hl.length) (hti : g.getSc FP.RN.t = i) :
    ∃ g', DetE procs (forS FP.RN.t2 (.add (FP.V FP.RN.t) (FP.C 1)) (FP.V FP.RN.r) chkBody) g g' ∧
      (g'.getSc FP.RN.ok ≠ 0 ↔ g.getSc FP.RN.ok ≠ 0 ∧
        ∀ j (hj : j < Hl.length), i < j → ¬ (q : ℤ) ∣ xx Hl i j hi hj) ∧
      (∀ y, y ≠ FP.RN.ok → y ≠ FP.RN.t2 → y ≠ FP.RN.X → g'.getSc y = g.getSc y) ∧
      ∀ a, g'.getAr a = g.getAr a := by
  classical
  obtain ⟨hH, hq, ho, hr⟩ := hb
  let I : ℕ → Frame → Prop := fun m g' =>
    (∀ y, y ≠ FP.RN.ok → y ≠ FP.RN.t2 → y ≠ FP.RN.X → g'.getSc y = g.getSc y) ∧
    (∀ a, g'.getAr a = g.getAr a) ∧ g'.getSc FP.RN.t2 = m ∧
    (g'.getSc FP.RN.ok ≠ 0 ↔ g.getSc FP.RN.ok ≠ 0 ∧
      ∀ j (hj : j < Hl.length), i < j → j < m → ¬ (q : ℤ) ∣ xx Hl i j hi hj)
  have hI0 : I (i + 1) (g.setSc FP.RN.t2 ((i + 1 : ℕ) : ℤ)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y h1 h2 h3; simp [h2]
    · intro a; simp
    · simp
    · rw [Frame.getSc_setSc, ite_eq_right (by decide)]
      constructor
      · intro h; exact ⟨h, fun j hj h1 h2 => absurd h2 (by omega)⟩
      · exact fun h => h.1
  have hlo : evalE g (.add (FP.V FP.RN.t) (FP.C 1)) = ((i + 1 : ℕ) : ℤ) := by
    simp [evalE, hti]
  have hv : ∀ (m : ℕ) (g' : Frame), I m g' → g'.getSc FP.RN.t2 = m ∧
      evalE g' (FP.V FP.RN.r) = (Hl.length : ℤ) := by
    rintro m g' ⟨h1, -, h3, -⟩
    refine ⟨h3, ?_⟩
    simp only [evalE]
    rw [h1 FP.RN.r (by decide) (by decide) (by decide), hr]
  have hbody : ∀ (m : ℕ) (g' : Frame), i + 1 ≤ m → m < Hl.length → I m g' →
      ∃ g₁, DetE procs chkBody g' g₁ ∧ g₁.getSc FP.RN.t2 = m ∧
        evalE g₁ (FP.V FP.RN.r) = (Hl.length : ℤ) ∧
        I (m + 1) (g₁.setSc FP.RN.t2 ((m + 1 : ℕ) : ℤ)) := by
    intro m g' hm hmn hIg
    obtain ⟨h1, h2, h3, h4⟩ := hIg
    obtain ⟨a0, a1, -, -⟩ := hist_getD Hl i hi
    obtain ⟨b0, b1, -, -⟩ := hist_getD Hl m hmn
    set xv := xx Hl i m hi hmn with hxv
    have ht' : g'.getSc FP.RN.t = i := by rw [h1 FP.RN.t (by decide) (by decide) (by decide), hti]
    have eX : evalE g' (.sub (.mul (FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t)) (FP.C 1)))
        (FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t2)) (FP.C 0))))
        (.mul (FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t)) (FP.C 0)))
        (FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t2)) (FP.C 1))))) = xv := by
      have e1 : (4 * (i : ℤ) + 1).toNat = 4 * i + 1 := by omega
      have e2 : (4 * (m : ℤ) + 0).toNat = 4 * m + 0 := by omega
      have e3 : (4 * (i : ℤ) + 0).toNat = 4 * i + 0 := by omega
      have e4 : (4 * (m : ℤ) + 1).toNat = 4 * m + 1 := by omega
      simp only [evalE, h2, hH, ht', h3, e1, e2, e3, e4]
      simp only [Nat.add_zero]
      rw [b0, a1, a0, b1]; rfl
    have hX := DetE.assign (procs := procs) FP.RN.X (.sub (.mul (FP.ix FP.RN.H (.add (.mul (FP.C 4)
      (FP.V FP.RN.t)) (FP.C 1))) (FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t2)) (FP.C 0))))
      (.mul (FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t)) (FP.C 0)))
      (FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t2)) (FP.C 1))))) g'
    rw [eX] at hX
    set g₂ := g'.setSc FP.RN.X xv with hg₂
    have hgX : g₂.getSc FP.RN.X = xv := by simp [hg₂]
    have hgq : g₂.getSc FP.RN.q = q := by
      rw [hg₂, Frame.getSc_setSc, ite_eq_right (by decide),
        h1 FP.RN.q (by decide) (by decide) (by decide), hq]
    have key : evalE g₂ (.eq (.mod (FP.V FP.RN.X) (FP.V FP.RN.q)) (FP.C 0)) =
        if xv % (q : ℤ) = 0 then 1 else 0 := by
      simp only [evalE, hgX, hgq]
    have hagree : ∀ y, y ≠ FP.RN.ok → y ≠ FP.RN.t2 → y ≠ FP.RN.X →
        g₂.getSc y = g.getSc y := by
      intro y hy1 hy2 hy3
      rw [hg₂, Frame.getSc_setSc, ite_eq_right hy3, h1 y hy1 hy2 hy3]
    have htlt : ∀ j, j < m + 1 ↔ j < m ∨ j = m := fun j => by omega
    have hgr : g₂.getSc FP.RN.r = Hl.length := by
      rw [hagree FP.RN.r (by decide) (by decide) (by decide), hr]
    by_cases hc : xv % (q : ℤ) = 0
    · have hcond : evalE g₂ (.eq (.mod (FP.V FP.RN.X) (FP.V FP.RN.q)) (FP.C 0)) ≠ 0 := by
        rw [key]; simp [hc]
      have hdv : (q : ℤ) ∣ xv := Int.dvd_of_emod_eq_zero hc
      refine ⟨_, DetE.seqs_cons (by simp) hX (DetE.when_pos hcond (DetE.assign _ _ _)), ?_, ?_, ?_⟩
      · simp [hg₂, h3]
      · simp only [evalE]
        rw [Frame.getSc_setSc, ite_eq_right (by decide), hgr]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro y hy1 hy2 hy3
          simp only [Frame.getSc_setSc, ite_eq_right hy1, ite_eq_right hy2]
          exact hagree y hy1 hy2 hy3
        · intro a; simp [hg₂, h2]
        · simp
        · simp only [Frame.getSc_setSc, ite_eq_right (show ¬ FP.RN.ok = FP.RN.t2 by decide),
            ite_eq_left (show FP.RN.ok = FP.RN.ok from rfl), evalE]
          constructor
          · intro h; exact absurd rfl h
          · rintro ⟨-, h⟩
            exact absurd hdv (h m hmn (by omega) (by omega))
    · have hcond : evalE g₂ (.eq (.mod (FP.V FP.RN.X) (FP.V FP.RN.q)) (FP.C 0)) = 0 := by
        rw [key]; simp [hc]
      have hnd : ¬ (q : ℤ) ∣ xv := fun h => hc (Int.emod_eq_zero_of_dvd h)
      refine ⟨_, DetE.seqs_cons (by simp) hX (DetE.when_neg hcond), ?_, ?_, ?_⟩
      · simp [hg₂, h3]
      · simp only [evalE]; exact hgr
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro y hy1 hy2 hy3
          simp only [Frame.getSc_setSc, ite_eq_right hy2]
          exact hagree y hy1 hy2 hy3
        · intro a; simp [hg₂, h2]
        · simp
        · simp only [Frame.getSc_setSc, ite_eq_right (show ¬ FP.RN.ok = FP.RN.t2 by decide),
            hg₂, ite_eq_right (show ¬ FP.RN.ok = FP.RN.X by decide)]
          rw [h4]
          constructor
          · rintro ⟨a, b⟩
            refine ⟨a, fun j hj h1' h2' => ?_⟩
            rcases (htlt j).1 h2' with h | h
            · exact b j hj h1' h
            · subst h; exact hnd
          · rintro ⟨a, b⟩
            exact ⟨a, fun j hj h1' h2' => b j hj h1' (by omega)⟩
  obtain ⟨g', hd, hI⟩ := DetE.for_ (procs := procs) (v := FP.RN.t2)
    (lo := .add (FP.V FP.RN.t) (FP.C 1)) (hi := FP.V FP.RN.r) (body := chkBody) I (i + 1)
    Hl.length (by omega) g hlo hI0 hv hbody
  obtain ⟨h1, h2, -, h4⟩ := hI
  refine ⟨g', hd, ?_, h1, h2⟩
  rw [h4]
  constructor
  · rintro ⟨a, b⟩; exact ⟨a, fun j hj hij => b j hj hij hj⟩
  · rintro ⟨a, b⟩; exact ⟨a, fun j hj hij _ => b j hj hij⟩

theorem chk_loop2 {procs : List Stmt} (ι : Side) (q : ℕ) (Hl : List HEntry) (f : Frame)
    (hb : ChkBase ι q Hl f) :
    ∃ f', DetE procs (forS FP.RN.t (FP.C 0) (FP.V FP.RN.r)
      (forS FP.RN.t2 (.add (FP.V FP.RN.t) (FP.C 1)) (FP.V FP.RN.r) chkBody)) f f' ∧
      (f'.getSc FP.RN.ok ≠ 0 ↔ f.getSc FP.RN.ok ≠ 0 ∧
        ∀ i j (hi : i < Hl.length) (hj : j < Hl.length), i < j → ¬ (q : ℤ) ∣ xx Hl i j hi hj) ∧
      (∀ y, y ≠ FP.RN.ok → y ≠ FP.RN.t → y ≠ FP.RN.t2 → y ≠ FP.RN.X →
        f'.getSc y = f.getSc y) ∧ ∀ a, f'.getAr a = f.getAr a := by
  classical
  obtain ⟨hH, hq, ho, hr⟩ := hb
  let I : ℕ → Frame → Prop := fun n g =>
    (∀ y, y ≠ FP.RN.ok → y ≠ FP.RN.t → y ≠ FP.RN.t2 → y ≠ FP.RN.X → g.getSc y = f.getSc y) ∧
    (∀ a, g.getAr a = f.getAr a) ∧ g.getSc FP.RN.t = n ∧
    (g.getSc FP.RN.ok ≠ 0 ↔ f.getSc FP.RN.ok ≠ 0 ∧
      ∀ i j (hi : i < Hl.length) (hj : j < Hl.length), i < n → i < j → ¬ (q : ℤ) ∣ xx Hl i j hi hj)
  have hI0 : I 0 (f.setSc FP.RN.t ((0 : ℕ) : ℤ)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y h1 h2 h3 h4; simp [h2]
    · intro a; simp
    · simp
    · rw [Frame.getSc_setSc, ite_eq_right (by decide)]
      constructor
      · intro h; exact ⟨h, fun i j _ _ h => absurd h (by omega)⟩
      · exact fun h => h.1
  have hv : ∀ (n : ℕ) (g : Frame), I n g → g.getSc FP.RN.t = n ∧
      evalE g (FP.V FP.RN.r) = (Hl.length : ℤ) := by
    rintro n g ⟨h1, -, h3, -⟩
    refine ⟨h3, ?_⟩
    simp only [evalE]
    rw [h1 FP.RN.r (by decide) (by decide) (by decide) (by decide), hr]
  have hbody : ∀ (n : ℕ) (g : Frame), 0 ≤ n → n < Hl.length → I n g →
      ∃ g₁, DetE procs (forS FP.RN.t2 (.add (FP.V FP.RN.t) (FP.C 1)) (FP.V FP.RN.r) chkBody)
        g g₁ ∧ g₁.getSc FP.RN.t = n ∧ evalE g₁ (FP.V FP.RN.r) = (Hl.length : ℤ) ∧
        I (n + 1) (g₁.setSc FP.RN.t ((n + 1 : ℕ) : ℤ)) := by
    intro n g _ hn hIg
    obtain ⟨h1, h2, h3, h4⟩ := hIg
    have hbg : ChkBase ι q Hl g := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h2]; exact hH
      · rw [h1 FP.RN.q (by decide) (by decide) (by decide) (by decide)]; exact hq
      · rw [h1 FP.RN.other (by decide) (by decide) (by decide) (by decide)]; exact ho
      · rw [h1 FP.RN.r (by decide) (by decide) (by decide) (by decide)]; exact hr
    obtain ⟨g', hd, hi1, hi2, hi3⟩ := chk_inner (procs := procs) ι q Hl g hbg n hn h3
    have ht' : g'.getSc FP.RN.t = n := by
      rw [hi2 FP.RN.t (by decide) (by decide) (by decide), h3]
    refine ⟨g', hd, ht', ?_, ?_, ?_, ?_, ?_⟩
    · simp only [evalE]
      rw [hi2 FP.RN.r (by decide) (by decide) (by decide),
        h1 FP.RN.r (by decide) (by decide) (by decide) (by decide), hr]
    · intro y hy1 hy2 hy3 hy4
      rw [Frame.getSc_setSc, ite_eq_right hy2, hi2 y hy1 hy3 hy4,
        h1 y hy1 hy2 hy3 hy4]
    · intro a; rw [Frame.getAr_setSc, hi3, h2]
    · simp
    · rw [Frame.getSc_setSc, ite_eq_right (by decide), hi1, h4]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩
        refine ⟨a, fun i j hi hj hin hij => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hin with h | h
        · exact b i j hi hj h hij
        · subst h; exact c j hj hij
      · rintro ⟨a, b⟩
        exact ⟨⟨a, fun i j hi hj hin hij => b i j hi hj (by omega) hij⟩,
          fun j hj hij => b n j hn hj (by omega) hij⟩
  obtain ⟨f', hd, hI⟩ := DetE.for_ (procs := procs) (v := FP.RN.t) (lo := FP.C 0)
    (hi := FP.V FP.RN.r) (body := forS FP.RN.t2 (.add (FP.V FP.RN.t) (FP.C 1)) (FP.V FP.RN.r)
      chkBody) I 0 Hl.length (Nat.zero_le _) f (by simp [evalE]) hI0 hv hbody
  obtain ⟨h1, h2, -, h4⟩ := hI
  refine ⟨f', hd, ?_, h1, h2⟩
  rw [h4]
  constructor
  · rintro ⟨a, b⟩; exact ⟨a, fun i j hi hj hij => b i j hi hj hi hij⟩
  · rintro ⟨a, b⟩; exact ⟨a, fun i j hi hj _ hij => b i j hi hj hij⟩

theorem loadRegs_ne : ∀ y ∈ loadRegs, y ≠ FP.RN.ok ∧ y ≠ FP.RN.r ∧ y ≠ FP.RN.t ∧
    y ≠ FP.RN.t2 ∧ y ≠ FP.RN.X ∧ y ≠ FP.RN.g := by
  unfold loadRegs; decide

open Classical in
theorem nodeChecks_gen (pp : ParamProgs) (C : PolyCtx) (q₀ : ℕ) (c₁ c₂ : C.Vec) (ι : Side)
    (q rq : ℕ) (H : List HEntry) (σ : ℤ) (fuel : ℕ)
    (hns : ∃ T0 S0 : ℝ, (FP.stdLib pp).nonSkew.DetFr
      ⟨[(q : ℤ), (rq : ℤ), (C.P.Sskew : ℤ)], []⟩ [if C.P.NonSkewed q rq then 1 else 0] T0 S0)
    (f : Frame) (hf : LoadD C q₀ c₁ c₂ ι q rq H σ fuel f) :
    ∃ f', DetE (factorProgram pp).prog.procs (FP.nodeChecksS (FP.entries pp (FP.stdLib pp))) f f' ∧
      LoadD C q₀ c₁ c₂ ι q rq H σ fuel f' ∧ f'.getSc FP.RN.g = f.getSc FP.RN.g ∧
      (f'.getSc FP.RN.ok ≠ 0 ↔ DescCtx.nodeChecks ⟨C, c₁, c₂⟩ ι q rq H) ∧
      f'.getSc FP.RN.r = H.length := by
  classical
  obtain ⟨T0, S0, hd⟩ := hns
  set procs := (factorProgram pp).prog.procs with hprocs
  set L := FP.entries pp (FP.stdLib pp) with hL
  have hf' := hf
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18,
    l19, l20, l21, l22⟩ := hf'
  have hcallee : calleeFrame f [FP.RN.q, FP.RN.rq, FP.RN.Sk] [] =
      ⟨[(q : ℤ), (rq : ℤ), (C.P.Sskew : ℤ)], []⟩ := by
    simp [calleeFrame, l1, l2, l13]
  have hcall : DetE procs (FP.callA L.nonSkew [FP.RN.q, FP.RN.rq, FP.RN.Sk] FP.RN.tmp) f
      (f.setAr FP.RN.tmp [if C.P.NonSkewed q rq then 1 else 0]) := by
    have hi : 11 < ((FP.stdLib pp).progs pp).length := by simp [FP.FactorLib.progs]
    exact lawEx_leafDet pp 11 hi (args := [FP.RN.q, FP.RN.rq, FP.RN.Sk]) (arrArgs := [])
      (o := FP.RN.tmp) (fr := f) (out := [if C.P.NonSkewed q rq then 1 else 0]) (T0 := T0)
      (S0 := S0) (by rw [hcallee]; exact hd)
  set f1 := f.setAr FP.RN.tmp [if C.P.NonSkewed q rq then 1 else 0] with hf1
  have hA : evalE f1 (FP.ix FP.RN.tmp (FP.C 0)) = if C.P.NonSkewed q rq then 1 else 0 := by
    simp [evalE, hf1]
  have hA' := DetE.assign (procs := procs) FP.RN.ok (FP.ix FP.RN.tmp (FP.C 0)) f1
  rw [hA] at hA'
  set f2 := f1.setSc FP.RN.ok (if C.P.NonSkewed q rq then 1 else 0) with hf2
  have hB : evalE f2 (.div (.len FP.RN.H) (FP.C 4)) = (H.length : ℤ) := by
    have : f2.getAr FP.RN.H = FP.histWord H := by
      simp only [hf2, hf1, Frame.getAr_setSc, Frame.getAr_setAr,
        ite_eq_right (show ¬ FP.RN.H = FP.RN.tmp by decide)]
      exact l21
    simp only [evalE, this, histWord_length]
    omega
  have hB' := DetE.assign (procs := procs) FP.RN.r (.div (.len FP.RN.H) (FP.C 4)) f2
  rw [hB] at hB'
  set f3 := f2.setSc FP.RN.r (H.length : ℤ) with hf3
  have hbase : ChkBase ι q H f3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [hf3, hf2, hf1, Frame.getAr_setSc, Frame.getAr_setAr,
        ite_eq_right (show ¬ FP.RN.H = FP.RN.tmp by decide)]
      exact l21
    · simp only [hf3, hf2, hf1, Frame.getSc_setSc, Frame.getSc_setAr,
        ite_eq_right (show ¬ FP.RN.q = FP.RN.r by decide),
        ite_eq_right (show ¬ FP.RN.q = FP.RN.ok by decide)]
      exact l1
    · simp only [hf3, hf2, hf1, Frame.getSc_setSc, Frame.getSc_setAr,
        ite_eq_right (show ¬ FP.RN.other = FP.RN.r by decide),
        ite_eq_right (show ¬ FP.RN.other = FP.RN.ok by decide)]
      exact l19
    · simp [hf3]
  obtain ⟨f4, d4, ok4, ag4, ar4⟩ := chk_loop1 (procs := procs) ι q H f3 hbase
  have hbase4 : ChkBase ι q H f4 := by
    obtain ⟨b1, b2, b3, b4⟩ := hbase
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ar4]; exact b1
    · rw [ag4 _ (by decide) (by decide)]; exact b2
    · rw [ag4 _ (by decide) (by decide)]; exact b3
    · rw [ag4 _ (by decide) (by decide)]; exact b4
  obtain ⟨f5, d5, ok5, ag5, ar5⟩ := chk_loop2 (procs := procs) ι q H f4 hbase4
  have hagg : ∀ y, y ≠ FP.RN.ok → y ≠ FP.RN.r → y ≠ FP.RN.t → y ≠ FP.RN.t2 → y ≠ FP.RN.X →
      f5.getSc y = f.getSc y := by
    intro y h1 h2 h3 h4 h5
    rw [ag5 y h1 h3 h4 h5, ag4 y h1 h3, hf3, hf2, hf1]
    simp only [Frame.getSc_setSc, Frame.getSc_setAr, ite_eq_right h2, ite_eq_right h1]
  refine ⟨f5, ?_, ?_, ?_, ?_, ?_⟩
  · exact DetE.seqs_cons (by simp) hcall (DetE.seqs_cons (by simp) hA' (DetE.seqs_cons (by simp)
      hB' (DetE.seqs_cons (by simp) d4 d5)))
  · refine LoadD.congr hf ?_ ?_
    · intro y hy
      obtain ⟨h1, h2, h3, h4, h5, -⟩ := loadRegs_ne y hy
      exact hagg y h1 h2 h3 h4 h5
    · intro a ha
      rw [ar5, ar4]
      simp only [hf3, hf2, hf1, Frame.getAr_setSc, Frame.getAr_setAr]
      rcases ha with rfl | rfl | rfl <;> simp (config := {decide := true})
  · exact hagg _ (by decide) (by decide) (by decide) (by decide) (by decide)
  swap
  · rw [ag5 _ (by decide) (by decide) (by decide) (by decide), ag4 _ (by decide) (by decide)]
    simp [hf3]
  · rw [ok5, ok4]
    simp only [hf3, hf2, hf1, Frame.getSc_setSc, Frame.getSc_setAr,
      ite_eq_right (show ¬ FP.RN.ok = FP.RN.r by decide)]
    unfold DescCtx.nodeChecks
    have hns' : ((if C.P.NonSkewed q rq then (1 : ℤ) else 0) ≠ 0) ↔ C.P.NonSkewed q rq := by
      by_cases h : C.P.NonSkewed q rq <;> simp [h]
    simp only [↓reduceIte, hns']
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, fun t1 t2 h => c t1 t2 t1.2 t2.2 h⟩,
      fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, fun i j hi hj h => c ⟨i, hi⟩ ⟨j, hj⟩ h⟩⟩

end IntegerFactorization
