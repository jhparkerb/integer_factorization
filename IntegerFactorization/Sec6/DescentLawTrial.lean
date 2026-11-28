import IntegerFactorization.Sec6.DescentLawNodeBase
import IntegerFactorization.Sec6.DescentLawLeafProb

/-!
# The trial body of `AlgNode` (program-semantics work, Sec. 6)

`nodeTrialS` (Sec6/FactorProgramProcs.lean) is split into the tiers `pT1 … pT8` (definitional
unfolding, `nodeTrialS_eq`), matched with the tiers `nt0 … nt6` of the model `nodeTrialCap`
(`nodeTrialCap_eq`):

```
nodeTrialS = drawS; if got = 0 then res := 2 else pT1
pT1  gcd(a, b) = 1                                  nt1  (gcd w ≠ 1 → skip)
pT2  X := a g₁ - b g₀; g := gcd(X, N); split / skip   nt2  (g)
pT3  aalg mode 0 (range, M_wed checks)                nt3  (D.Δ range ∧ Aalg, first half)
pT4  facs := FactorPos(Δ′_t); aalg mode 1             nt3  (second half)
pT5  f_ι(a), q ∣ f_ι(a)                               nt4
pT6  C_ι, C_ι′ in range                               nt5
pT7  FactorPos(C), tuned ×2, `2^100 ≤ y`              nt6
pT8  wt ×2, bern                                      nt7  (coin)
```
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

/-! ### The tiers of the model -/

namespace DescCtx

open Classical in
/-- The last tier: the coin `pacc` (capped). -/
noncomputable def nt6 (X : DescCtx) (cp : Caps) (ι : Side) (j q rq : ℕ)
    (H : List HEntry) (w : ℤ × ℤ) : Dist (TrialStep (ℤ × ℤ)) :=
  let t := X.tunedNode j q w
  let Cι := X.fs ι w / q
  let Cι' := X.fs ι.other w
  let pacc : ℝ := (wt t.1.2 t.1.1 Cι : ℝ) * (wt t.2.2 t.2.1 Cι' : ℝ)
  Dist.bindCap (cp.bern ((wt t.1.2 t.1.1 Cι).den * (wt t.2.2 t.2.1 Cι').den)) (coin pacc)
    (Dist.pure .fail) fun b => Dist.pure (if b then .accept w else .skip)

open Classical in
/-- Tier 5: the `tuned` parameters are `≥ 2^100`. -/
noncomputable def nt5 (X : DescCtx) (cp : Caps) (ι : Side) (j q rq : ℕ)
    (H : List HEntry) (w : ℤ × ℤ) : Dist (TrialStep (ℤ × ℤ)) :=
  let t := X.tunedNode j q w
  if t.1.2 < 2 ^ 100 ∨ t.2.2 < 2 ^ 100 then Dist.pure .skip else nt6 X cp ι j q rq H w

open Classical in
/-- Tier 4: `C_ι`, `C_ι′` in range. -/
noncomputable def nt4 (X : DescCtx) (cp : Caps) (ι : Side) (j q rq : ℕ)
    (H : List HEntry) (w : ℤ × ℤ) : Dist (TrialStep (ℤ × ℤ)) :=
  let Cι := X.fs ι w / q
  let Cι' := X.fs ι.other w
  if ¬ (1 ≤ Cι ∧ Cι ≤ X.C.P.sqrtHalf ∧ 1 ≤ Cι' ∧ Cι' ≤ X.C.P.sqrtHalf) then Dist.pure .skip
  else nt5 X cp ι j q rq H w

open Classical in
/-- Tier 3: `q ∣ f_ι(a)`. -/
noncomputable def nt3 (X : DescCtx) (cp : Caps) (ι : Side) (j q rq : ℕ)
    (H : List HEntry) (w : ℤ × ℤ) : Dist (TrialStep (ℤ × ℤ)) :=
  if ¬ (q : ℤ) ∣ X.fs ι w then Dist.pure .skip else nt4 X cp ι j q rq H w

open Classical in
/-- Tier 2: the range checks and `A_alg`. -/
noncomputable def nt2 (X : DescCtx) (cp : Caps) (ι : Side) (j q rq : ℕ)
    (H : List HEntry) (w : ℤ × ℤ) : Dist (TrialStep (ℤ × ℤ)) :=
  let D := ancData q rq H
  if ¬ ((∀ t, 1 ≤ D.Δ t w ∧ D.Δ t w ≤ X.C.P.sqrtHalf) ∧ w ∈ X.C.P.Aalg X.C.g₀ X.C.g₁ D) then
    Dist.pure .skip else nt3 X cp ι j q rq H w

open Classical in
/-- Tier 1: the `gcd` with `N`. -/
noncomputable def nt1 (X : DescCtx) (cp : Caps) (ι : Side) (j q rq : ℕ)
    (H : List HEntry) (w : ℤ × ℤ) : Dist (TrialStep (ℤ × ℤ)) :=
  let g := Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) X.C.P.N
  if 1 < g ∧ g < X.C.P.N then Dist.pure (.split g) else
  if g = X.C.P.N then Dist.pure .skip else nt2 X cp ι j q rq H w

open Classical in
/-- Tier 0: `gcd(a, b) = 1`. -/
noncomputable def nt0 (X : DescCtx) (cp : Caps) (ι : Side) (j q rq : ℕ)
    (H : List HEntry) (w : ℤ × ℤ) : Dist (TrialStep (ℤ × ℤ)) :=
  if Int.gcd w.1 w.2 ≠ 1 then Dist.pure .skip else nt1 X cp ι j q rq H w

open Classical in
theorem nodeTrialCap_eq (X : DescCtx) (cp : Caps) (ι : Side) (j q rq : ℕ)
    (H : List HEntry) :
    X.nodeTrialCap cp ι j q rq H =
      if ¬ (X.C.P.latBox q rq).Nonempty then Dist.pure .fail else
      Dist.bindCap (cp.box q rq) (Dist.uniform (X.C.P.latBox q rq)) (Dist.pure .fail)
        (nt0 X cp ι j q rq H) := rfl

end DescCtx

/-! ### The tiers of the program -/

namespace FP
open RN

/-- Tier 8 of `nodeTrialS`: the two `wt` evaluations and the coin. -/
def pT8 (L : LibIx) : Stmt :=
  seqs [wtS L y1 u1 facC num1 den1, wtS L y2 u2 facC2 num2 den2,
    .assign num (.mul (V num1) (V num2)), .assign den (.mul (V den1) (V den2)),
    callA Idx.bern [num, den, dcap] tmp,
    .ite (.eq (.len tmp) (C 0)) (.assign res (C 2))
      (when (.eq (ix tmp (C 0)) (C 1)) (.assign res (C 1)))]

/-- Tier 7: `FactorPos(C_ι)`, `FactorPos(C_ι′)`, `X := M a^d`, the two `tuned` calls. -/
def pT7 (L : LibIx) : Stmt :=
  seqs [callA Idx.factorPos [Ci] facC, callA Idx.factorPos [Ci2] facC2,
    powMS,
    callA L.tuned [N, X, q, kk] tmp,
    .assign u1 (ix tmp (C 0)), .assign y1 (ix tmp (C 1)),
    callA L.tuned [N, X, one, kk] tmp,
    .assign u2 (ix tmp (C 0)), .assign y2 (ix tmp (C 1)),
    when (andE (le (V big) (V y1)) (le (V big) (V y2))) (pT8 L)]

/-- Tier 6: `C_ι = f_ι/q`, `C_ι′ = f_ι′`, the range checks. -/
def pT6 (L : LibIx) : Stmt :=
  seqs [.assign Ci (.div (V fi) (V q)), formEvalS L (V other) Ci2,
    when (andE (inRange Ci) (inRange Ci2)) (pT7 L)]

/-- Tier 5: `f_ι(a)` and `q ∣ f_ι(a)`. -/
def pT5 (L : LibIx) : Stmt :=
  seqs [formEvalS L (V side) fi, when (.eq (.mod (V fi) (V q)) (C 0)) (pT6 L)]

/-- Tier 4: the `Δ′_t` factorizations and `aalg` mode 1. -/
def pT4 (L : LibIx) : Stmt :=
  let h (o : Expr) : Expr := ix H (.add (.mul (C 4) (V t)) o)
  seqs [
    forS t (C 0) (V r) (seqs [
      assignAbs dl (.sub (.mul (h (C 1)) (V a)) (.mul (h (C 0)) (V b))),
      .assign dp (V dl),
      when (andE (neE (V dp) (C 0)) (.lt (C 1) (V q)))
        (.while (.eq (.mod (V dp) (V q)) (C 0)) (.assign dp (.div (V dp) (V q)))),
      callA Idx.factorPos [dp] tmp, .push facs (.len tmp), appendA facs tmp i]),
    .clear aIn, .push aIn (C 1), .push aIn (V N), .push aIn (V g0), .push aIn (V g1),
    .push aIn (V q), .push aIn (V rq), .push aIn (V a), .push aIn (V b), .push aIn (V r),
    appendA aIn H i, appendA aIn facs i,
    callB L.aalg aIn tmp,
    when (.eq (ix tmp (C 0)) (C 1)) (pT5 L)]

/-- Tier 3: `aalg` mode 0. -/
def pT3 (L : LibIx) : Stmt :=
  seqs [
    .clear facs,
    .clear aIn, .push aIn (C 0), .push aIn (V N), .push aIn (V g0), .push aIn (V g1),
    .push aIn (V q), .push aIn (V rq), .push aIn (V a), .push aIn (V b), .push aIn (V r),
    appendA aIn H i,
    callB L.aalg aIn tmp,
    when (.eq (ix tmp (C 0)) (C 1)) (pT4 L)]

/-- Tier 2: `g = gcd(a g₁ - b g₀, N)`. -/
def pT2 (L : LibIx) : Stmt :=
  seqs [
    .assign X (.sub (.mul (V a) (V g1)) (.mul (V b) (V g0))),
    callA Idx.gcd [X, N] tmp, .assign g (ix tmp (C 0)),
    .ite (btw (C 1) (V g) (V N)) (.assign res (C 3))
    (when (neE (V g) (V N)) (pT3 L))]

/-- Tier 1: `gcd(a, b) = 1`. -/
def pT1 (L : LibIx) : Stmt :=
  seqs [callA Idx.gcd [a, b] tmp, when (.eq (ix tmp (C 0)) (C 1)) (pT2 L)]

theorem nodeTrialS_eq (L : LibIx) :
    nodeTrialS L = seqs [drawS L, .ite (.eq (V got) (C 0)) (.assign res (C 2)) (pT1 L)] := rfl

theorem nodeTrialS_eq' (L : LibIx) :
    nodeTrialS L = .seq (drawS L) (.ite (.eq (V got) (C 0)) (.assign res (C 2)) (pT1 L)) := rfl

end FP

/-! ### Views and invariants of one trial -/

open FP.RN in
/-- The outcome of a trial read off a frame (`res = 0`: skip). -/
def tview (f : Frame) : TrialStep (ℤ × ℤ) :=
  if f.getSc res = 0 then .skip
  else if f.getSc res = 1 then .accept (f.getSc a, f.getSc b)
  else if f.getSc res = 3 then .split (f.getSc g).toNat
  else .fail

/-- The invariant of the trial body: `LoopInv` and the counter fixed at `k0`. -/
def TJ (n : NC) (cp : Caps) (k0 : ℤ) (f : Frame) : Prop :=
  n.LoopInv cp f ∧ f.getSc FP.RN.k = k0

/-- Start of a trial after the draw: `res = 0` and `(a, b) = w`. -/
def TB (n : NC) (cp : Caps) (k0 : ℤ) (w : ℤ × ℤ) (f : Frame) : Prop :=
  TJ n cp k0 f ∧ f.getSc FP.RN.res = 0 ∧ f.getSc FP.RN.a = w.1 ∧ f.getSc FP.RN.b = w.2

/-- The registers pinned by `LoopInv` and not written by the trial body (except `g`, whose
nonnegativity is a separate hypothesis). -/
def keySc : List ℕ := loadScs ++ [FP.RN.T, FP.RN.E, FP.RN.j, FP.RN.kk, FP.RN.k, FP.RN.res, FP.RN.r]

/-- A frame agreeing with a `res = 0` frame of `LoopInv` outside the scratch registers is a
`LoopInv` frame with `res = 0` and the same counter, provided `0 ≤ g`. -/
theorem LoopInv.of_pres {n : NC} {cp : Caps} {f f' : Frame} {ss as : List ℕ}
    (h : n.LoopInv cp f) (hres : f.getSc FP.RN.res = 0) (hp : Pres ss as f f')
    (hss : ∀ y ∈ keySc, y ∉ ss) (has : ∀ a ∈ arrs, a ∉ as) (hg : 0 ≤ f'.getSc FP.RN.g) :
    n.LoopInv cp f' ∧ f'.getSc FP.RN.res = 0 ∧ f'.getSc FP.RN.k = f.getSc FP.RN.k := by
  have key : ∀ y ∈ keySc, f'.getSc y = f.getSc y := fun y hy => hp.1 y (hss y hy)
  have hkey : ∀ y, y ∈ loadScs → f'.getSc y = f.getSc y := fun y hy =>
    key y (List.mem_append_left _ hy)
  have kT := key FP.RN.T (by simp [keySc])
  have kE := key FP.RN.E (by simp [keySc])
  have kj := key FP.RN.j (by simp [keySc])
  have kkk := key FP.RN.kk (by simp [keySc])
  have kk' := key FP.RN.k (by simp [keySc])
  have kres := key FP.RN.res (by simp [keySc])
  have kr := key FP.RN.r (by simp [keySc])
  obtain ⟨hl, hT, hEr, hj, hkk, hk0, hg0, -, -, -, hr⟩ := h
  have hl' : n.Load f' := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23⟩ := hl
    have ka := fun a (ha : a ∈ arrs) => hp.2 a (has a ha)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    all_goals first
      | (rw [hkey _ (by simp [loadScs])]; assumption)
      | (rw [ka _ (by simp [arrs])]; assumption)
  refine ⟨⟨hl', ?_, ?_, ?_, ?_, ?_, hg, Or.inl ?_, fun h => ?_, fun h => ?_, ?_⟩, ?_, ?_⟩
  · rw [kT]; exact hT
  · rw [kE]; exact hEr
  · rw [kj]; exact hj
  · rw [kkk]; exact hkk
  · rw [kk']; exact hk0
  · rw [kres]; exact hres
  · rw [kres, hres] at h; exact absurd h (by decide)
  · rw [kres, hres] at h; exact absurd h (by decide)
  · rw [kr]; exact hr
  · rw [kres]; exact hres
  · rw [kk']

/-- `res := 2` (the trial fails) preserves `LoopInv`. -/
theorem LoopInv.setRes2 {n : NC} {cp : Caps} {f : Frame} (h : n.LoopInv cp f) :
    n.LoopInv cp (f.setSc FP.RN.res 2) := by
  obtain ⟨hl, hT, hEr, hj, hkk, hk0, hg0, -, -, -, hr⟩ := h
  have hne : ∀ x, x ≠ FP.RN.res → (f.setSc FP.RN.res 2).getSc x = f.getSc x :=
    fun x hx => by simp [Frame.getSc_setSc, hx]
  refine ⟨NC.Load_setSc _ (by decide) hl, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr (Or.inr (Or.inl ?_)),
    fun h => ?_, fun h => ?_, ?_⟩
  · rw [hne _ (by decide)]; exact hT
  · rw [hne _ (by decide)]; exact hEr
  · rw [hne _ (by decide)]; exact hj
  · rw [hne _ (by decide)]; exact hkk
  · rw [hne _ (by decide)]; exact hk0
  · rw [hne _ (by decide)]; exact hg0
  · simp [Frame.getSc_setSc]
  · simp [Frame.getSc_setSc] at h
  · simp [Frame.getSc_setSc] at h
  · rw [hne _ (by decide)]; exact hr

/-- `k := v` (`v ≥ 0`) preserves `LoopInv`. -/
theorem LoopInv.setK {n : NC} {cp : Caps} {f : Frame} (h : n.LoopInv cp f) (v : ℤ)
    (hv : 0 ≤ v) : n.LoopInv cp (f.setSc FP.RN.k v) := by
  obtain ⟨hl, hT, hEr, hj, hkk, hk0, hg0, hr0, hacc, hspl, hr⟩ := h
  have hne : ∀ x, x ≠ FP.RN.k → (f.setSc FP.RN.k v).getSc x = f.getSc x :=
    fun x hx => by simp [Frame.getSc_setSc, hx]
  have hl' : n.Load (f.setSc FP.RN.k v) := NC.Load_setSc _ (by decide) hl
  refine ⟨hl', ?_, ?_, ?_, ?_, by simpa using hv, ?_, ?_, fun h => ?_, fun h => ?_, ?_⟩
  · rw [hne _ (by decide)]; exact hT
  · rw [hne _ (by decide)]; exact hEr
  · rw [hne _ (by decide)]; exact hj
  · rw [hne _ (by decide)]; exact hkk
  · rw [hne _ (by decide)]; exact hg0
  · simpa [Frame.getSc_setSc] using hr0
  · have h' : f.getSc FP.RN.res = 1 := by simpa [Frame.getSc_setSc] using h
    have hA := hacc h'
    obtain ⟨-, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hA
    refine ⟨hl', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Frame.getSc_setSc] using a1
    · simpa [Frame.getSc_setSc] using a2
    · simpa [Frame.getSc_setSc] using a3
    · simpa [Frame.getSc_setSc] using a4
    · simpa [Frame.getSc_setSc] using a5
    · simpa [Frame.getSc_setSc] using a6
    · simpa using a7
    · simpa using a8
  · exact hspl (by simpa [Frame.getSc_setSc] using h) |>.imp (by simpa [Frame.getSc_setSc])
      (by simpa [Frame.getSc_setSc])
  · rw [hne _ (by decide)]; exact hr

/-- `res := 3` with `1 < g < N` (the trial splits) preserves `LoopInv`. -/
theorem LoopInv.setRes3 {n : NC} {cp : Caps} {f : Frame} (h : n.LoopInv cp f)
    (hg : 1 < f.getSc FP.RN.g ∧ f.getSc FP.RN.g < n.C.P.N) :
    n.LoopInv cp (f.setSc FP.RN.res 3) := by
  obtain ⟨hl, hT, hEr, hj, hkk, hk0, hg0, -, -, -, hr⟩ := h
  have hne : ∀ x, x ≠ FP.RN.res → (f.setSc FP.RN.res 3).getSc x = f.getSc x :=
    fun x hx => by simp [Frame.getSc_setSc, hx]
  refine ⟨NC.Load_setSc _ (by decide) hl, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr (Or.inr (Or.inr ?_)),
    fun h => ?_, fun _ => ?_, ?_⟩
  · rw [hne _ (by decide)]; exact hT
  · rw [hne _ (by decide)]; exact hEr
  · rw [hne _ (by decide)]; exact hj
  · rw [hne _ (by decide)]; exact hkk
  · rw [hne _ (by decide)]; exact hk0
  · rw [hne _ (by decide)]; exact hg0
  · simp [Frame.getSc_setSc]
  · simp [Frame.getSc_setSc] at h
  · rw [hne _ (by decide)]; exact hg
  · rw [hne _ (by decide)]; exact hr

theorem lsView_succ (n : NC) (cp : Caps) (f : Frame) (hf : n.LoopInv cp f) :
    lsView (f.setSc FP.RN.k (f.getSc FP.RN.k + 1)) =
      lsOfStep (f.getSc FP.RN.k).toNat (tview f) := by
  have hk0 : 0 ≤ f.getSc FP.RN.k := hf.2.2.2.2.2.1
  have e : ((f.getSc FP.RN.k + 1).toNat) = (f.getSc FP.RN.k).toNat + 1 := by omega
  have hne : ∀ x, x ≠ FP.RN.k → (f.setSc FP.RN.k (f.getSc FP.RN.k + 1)).getSc x = f.getSc x :=
    fun x hx => by simp [Frame.getSc_setSc, hx]
  unfold lsView tview
  rw [hne FP.RN.res (by decide), hne FP.RN.a (by decide), hne FP.RN.b (by decide),
    hne FP.RN.g (by decide)]
  simp only [Frame.getSc_setSc, ite_true, e]
  split_ifs <;> simp [lsOfStep]

theorem lsView_of_res0 (f : Frame) (h : f.getSc FP.RN.res = 0) :
    lsView f = ((f.getSc FP.RN.k).toNat, none) := by
  simp [lsView, h]

section Trial

variable (pp : ParamProgs)

/-- The cap on proposals of the draw (the value of register `pcap`). -/
noncomputable def drawPcap (n : NC) : ℕ := ⌈10 ^ 4 * ((n.C.P.L1h : ℝ) + 1) ^ 3⌉₊

/-- The invariant of the draw loop: the trial invariant, `res = 0`, a drawn pair lies in the box,
and `0 ≤ att ≤ pcap`. -/
def DrawInv (n : NC) (cp : Caps) (k0 : ℤ) (f : Frame) : Prop :=
  TJ n cp k0 f ∧ f.getSc FP.RN.res = 0 ∧
    (f.getSc FP.RN.got ≠ 0 → (f.getSc FP.RN.a, f.getSc FP.RN.b) ∈ n.C.P.latBox n.q n.rq) ∧
    0 ≤ f.getSc FP.RN.att ∧ f.getSc FP.RN.att ≤ (drawPcap n : ℤ)

/-- The view of the draw loop: the pair drawn so far (`none` while `got = 0`) and the number of
proposals left. -/
noncomputable def drawView (n : NC) (f : Frame) : Option (ℤ × ℤ) × ℕ :=
  ((if f.getSc FP.RN.got = 0 then none else some (f.getSc FP.RN.a, f.getSc FP.RN.b)),
    drawPcap n - (f.getSc FP.RN.att).toNat)

/-- One proposal: with timeout probability `τ` nothing is drawn; one proposal fewer is left. -/
noncomputable def drawStep (τ : ℝ) (U : Dist (ℤ × ℤ)) :
    Option (ℤ × ℤ) × ℕ → Dist (Option (ℤ × ℤ) × ℕ) :=
  fun v => (Dist.timeout τ U).map fun o => (o, v.2 - 1)

theorem Stage.map_view {V W : Type} {procs : List Stmt} {s : Stmt} {fr : Frame}
    {J : Frame → Prop} {view : Frame → V} {L : Dist V} (h : Stage procs s fr J view L)
    (g : V → W) : Stage procs s fr J (fun f => g (view f)) (L.map g) := by
  obtain ⟨d, hd, hA, hv, he⟩ := h
  refine ⟨d, hd, hA, Dist.valid_map g hv, fun φ => ?_⟩
  have := he (φ ∘ g)
  rw [Dist.expect_map] at this
  rw [Dist.expect_map, Dist.expect_map]
  exact this

/-- `m` proposals left, none drawn: the iterate of one proposal is the timeout `τ^m`. -/
theorem timeout_iter_eq {α : Type} (τ : ℝ) (U : Dist α) :
    ∀ m : ℕ, Dist.EqE
      ((Dist.iter (fun v : Option α × ℕ => (Dist.timeout τ U).map fun o => (o, v.2 - 1))
        (fun v => v.1 = none ∧ 0 < v.2) m (none, m)).map Prod.fst) (Dist.timeout (τ ^ m) U) := by
  intro m
  induction m with
  | zero =>
    intro φ
    simp [Dist.expect_timeout, Dist.expect_map]
  | succ m ih =>
    intro φ
    set step : Option α × ℕ → Dist (Option α × ℕ) :=
      fun v => (Dist.timeout τ U).map fun o => (o, v.2 - 1) with hstep
    set cont : Option α × ℕ → Prop := fun v => v.1 = none ∧ 0 < v.2 with hcont
    have hc : cont (none, m + 1) := ⟨rfl, by omega⟩
    rw [Dist.iter_succ_of_cont hc m, Dist.expect_map, Dist.expect_bind, Dist.expect_map,
      Dist.expect_timeout, Dist.expect_timeout]
    have h1 := ih φ
    rw [Dist.expect_map, Dist.expect_timeout] at h1
    simp only [Function.comp_def, Nat.add_sub_cancel] at h1 ⊢
    have h2 : ∀ a : α, (Dist.iter step cont m (some a, m)).expect (fun x => φ x.1) =
        φ (some a) := by
      intro a
      rw [Dist.iter_of_not_cont (by simp [hcont])]
      simp
    simp only [h2]
    rw [h1]
    ring

section DrawBody

variable (pp : ParamProgs)

/-- **One iteration of the draw loop**: the leaf `boxProp` proposes (`NodeEnv.box`: the law of one
proposal is `timeout (1 - s)` of the uniform law, `s` the acceptance probability), `(a, b)` and
`got` are set on success, `att` is incremented. -/
theorem draw_body {P : Params} (hE : NodeEnv pp P) (hpp : P = pp.toParams P.N)
    (n : NC) (hP : n.C.P = P) (hQ : QOK P n.q n.rq) (hns : P.NonSkewed n.q n.rq) (k0 : ℤ)
    (f : Frame) (hf : DrawInv n (Caps.prog pp P.N) k0 f)
    (hc : evalE f (FP.andE (.eq (FP.V FP.RN.got) (FP.C 0))
      (.lt (FP.V FP.RN.att) (FP.V FP.RN.pcap))) ≠ 0) :
    Stage (PR pp) (FP.seqs [FP.callA (LIx pp).boxProp [FP.RN.q, FP.RN.rq, FP.RN.E] FP.RN.tmp,
      FP.when (.lt (FP.C 0) (.len FP.RN.tmp))
        (FP.seqs [.assign FP.RN.a (FP.ix FP.RN.tmp (FP.C 0)),
          .assign FP.RN.b (FP.ix FP.RN.tmp (FP.C 1)), .assign FP.RN.got (FP.C 1)]),
      .assign FP.RN.att (.add (FP.V FP.RN.att) (FP.C 1))]) f
      (fun f' => DrawInv n (Caps.prog pp P.N) k0 f' ∧
        drawPcap n - (f'.getSc FP.RN.att).toNat < drawPcap n - (f.getSc FP.RN.att).toNat)
      (drawView n)
      (drawStep (1 - ((FP.stdLib pp).boxProp.probFr
          ⟨[(n.q : ℤ), (n.rq : ℤ), (P.Efun n.q : ℤ)], []⟩ {o | o ≠ []}).toReal)
        (Dist.uniform (P.latBox n.q n.rq)) (drawView n f)) := by
  classical
  subst hP
  obtain ⟨hne, hh, ⟨Tq, Sq, hSq, hT, hS⟩, hprob⟩ := hE.box n.q n.rq hQ hns
  set s : ℝ := ((FP.stdLib pp).boxProp.probFr
    ⟨[(n.q : ℤ), (n.rq : ℤ), (n.C.P.Efun n.q : ℤ)], []⟩ {o | o ≠ []}).toReal with hs
  have hle : (FP.stdLib pp).boxProp.probFr
      ⟨[(n.q : ℤ), (n.rq : ℤ), (n.C.P.Efun n.q : ℤ)], []⟩ {o | o ≠ []} ≤ 1 := by
    have : MeasureTheory.IsProbabilityMeasure coinMeasure := by
      unfold coinMeasure; infer_instance
    exact MeasureTheory.prob_le_one
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hs1 : s ≤ 1 := (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
  set U := Dist.uniform (n.C.P.latBox n.q n.rq) with hU
  have hUv : U.Valid := Dist.valid_uniform hne
  set mk : Option (ℤ × ℤ) → List ℤ := fun o => o.elim [] fun w => [w.1, w.2] with hmk
  set d1 : Dist (List ℤ) := (Dist.timeout (1 - s) U).map mk with hd1
  have hT1 : (Dist.timeout (1 - s) U).Valid :=
    Dist.valid_timeout (by linarith) (by linarith) hUv
  have hd1v : d1.Valid := Dist.valid_map _ hT1
  -- facts about the guard
  have hp : f.getSc FP.RN.pcap = drawPcap n := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hp, -⟩ := hf.1.1.1
    exact hp
  have hguard : f.getSc FP.RN.got = 0 ∧ f.getSc FP.RN.att < (drawPcap n : ℤ) := by
    simp only [FP.andE, evalE, hp] at hc
    by_cases h1 : f.getSc FP.RN.got = 0
    · by_cases h2 : f.getSc FP.RN.att < (drawPcap n : ℤ)
      · exact ⟨h1, h2⟩
      · simp [h1, h2] at hc
    · simp [h1] at hc
  obtain ⟨hguard1, hguard2⟩ := hguard
  have hatt0 : 0 ≤ f.getSc FP.RN.att := hf.2.2.2.1
  -- the call
  have hlq : f.getSc FP.RN.q = n.q := hf.1.1.1.2.1
  have hlrq : f.getSc FP.RN.rq = n.rq := hf.1.1.1.2.2.1
  have hlE : f.getSc FP.RN.E = n.C.P.Efun n.q := hf.1.1.2.2.1
  have hcf : calleeFrame f [FP.RN.q, FP.RN.rq, FP.RN.E] [] =
      ⟨[(n.q : ℤ), (n.rq : ℤ), (n.C.P.Efun n.q : ℤ)], []⟩ := by
    simp [calleeFrame, hlq, hlrq, hlE]
  have hcall : LawEx (PR pp)
      (FP.callA (LIx pp).boxProp [FP.RN.q, FP.RN.rq, FP.RN.E] FP.RN.tmp) f (fun o => o.fr)
      (d1.map fun l => f.setAr FP.RN.tmp l) := by
    have hi : 12 < ((FP.stdLib pp).progs pp).length := by simp [FP.FactorLib.progs]
    exact lawEx_leafProb pp 12 hi (args := [FP.RN.q, FP.RN.rq, FP.RN.E]) (arrArgs := [])
      (o := FP.RN.tmp) (fr := f) (d := d1) (Tq := Tq) (Sq := Sq) hSq hd1v
      (by rw [hcf]; exact hh) (by rw [hcf]; exact hprob) (by rw [hcf]; exact hT)
      (by rw [hcf]; exact hS)
  -- the support of one proposal
  have hsupp : ∀ l, d1.Supp l → l = [] ∨ ∃ w ∈ n.C.P.latBox n.q n.rq, l = [w.1, w.2] := by
    rintro l ⟨c, hcl⟩
    simp only [hd1, hU, Dist.map, Dist.timeout, Dist.uniform, List.map_cons, List.map_map,
      List.mem_cons, List.mem_map, Function.comp_def, Prod.mk.injEq] at hcl
    rcases hcl with ⟨-, rfl⟩ | ⟨a, ha, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨a, Finset.mem_toList.1 ha, rfl⟩
  -- the frame bookkeeping
  have hstep : ∀ f'', Pres [FP.RN.got, FP.RN.att, FP.RN.a, FP.RN.b] [FP.RN.tmp] f f'' →
      f''.getSc FP.RN.att = f.getSc FP.RN.att + 1 →
      (f''.getSc FP.RN.got ≠ 0 → (f''.getSc FP.RN.a, f''.getSc FP.RN.b) ∈ n.C.P.latBox n.q n.rq) →
      DrawInv n (Caps.prog pp n.C.P.N) k0 f'' ∧
        drawPcap n - (f''.getSc FP.RN.att).toNat < drawPcap n - (f.getSc FP.RN.att).toNat := by
    intro f'' hp'' hatt hbx
    obtain ⟨hJ3, hr3, hk3⟩ := LoopInv.of_pres hf.1.1 hf.2.1 hp'' (by simp [keySc, loadScs])
      (by simp [arrs]) (by rw [hp''.1 _ (by simp)]; exact hf.1.1.2.2.2.2.2.2.1)
    refine ⟨⟨⟨hJ3, by rw [hk3]; exact hf.1.2⟩, hr3, hbx, by rw [hatt]; omega,
      by rw [hatt]; omega⟩, ?_⟩
    rw [hatt]; omega
  set m : ℕ := (drawView n f).2 with hm
  have hm' : m = drawPcap n - (f.getSc FP.RN.att).toNat := rfl
  let g : List ℤ → Option (ℤ × ℤ) × ℕ := fun l =>
    ((if l = [] then none else some (l.getD 0 0, l.getD 1 0)), m - 1)
  have hcs : Stage (PR pp)
      (FP.callA (LIx pp).boxProp [FP.RN.q, FP.RN.rq, FP.RN.E] FP.RN.tmp) f
      (fun f' => ∃ l, (l = [] ∨ ∃ w ∈ n.C.P.latBox n.q n.rq, l = [w.1, w.2]) ∧
        f' = f.setAr FP.RN.tmp l) (fun f' => f'.getAr FP.RN.tmp) d1 := by
    refine ⟨d1.map (fun l => f.setAr FP.RN.tmp l), hcall, ?_, hd1v, ?_⟩
    · intro z hz
      simp only [Dist.map, List.mem_map] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨x.2, hsupp x.2 ⟨x.1, hx⟩, rfl⟩
    · intro φ
      rw [Dist.expect_map, Dist.expect_map]
      simp [Function.comp_def]
  have hseq : FP.seqs [FP.callA (LIx pp).boxProp [FP.RN.q, FP.RN.rq, FP.RN.E] FP.RN.tmp,
      FP.when (.lt (FP.C 0) (.len FP.RN.tmp))
        (FP.seqs [.assign FP.RN.a (FP.ix FP.RN.tmp (FP.C 0)),
          .assign FP.RN.b (FP.ix FP.RN.tmp (FP.C 1)), .assign FP.RN.got (FP.C 1)]),
      .assign FP.RN.att (.add (FP.V FP.RN.att) (FP.C 1))] =
      .seq (FP.callA (LIx pp).boxProp [FP.RN.q, FP.RN.rq, FP.RN.E] FP.RN.tmp)
        (.seq (FP.when (.lt (FP.C 0) (.len FP.RN.tmp))
        (FP.seqs [.assign FP.RN.a (FP.ix FP.RN.tmp (FP.C 0)),
          .assign FP.RN.b (FP.ix FP.RN.tmp (FP.C 1)), .assign FP.RN.got (FP.C 1)]))
      (.assign FP.RN.att (.add (FP.V FP.RN.att) (FP.C 1)))) := rfl
  rw [hseq]
  refine Stage.congr (Stage.seq (procs := PR pp) (K := fun l => Dist.pure (g l))
    (view₂ := drawView n) (J₂ := fun f' => DrawInv n (Caps.prog pp n.C.P.N) k0 f' ∧
        drawPcap n - (f'.getSc FP.RN.att).toNat < drawPcap n - (f.getSc FP.RN.att).toNat)
    (fun _ => Dist.valid_pure _) hcs ?_) (Dist.valid_map _ hT1) ?_
  · rintro f' ⟨l, hl, rfl⟩
    simp only [Frame.getAr_setAr, ite_true]
    set fa := f.setAr FP.RN.tmp l with hfa
    have hattA : fa.getSc FP.RN.att = f.getSc FP.RN.att := by simp [hfa]
    have hgotA : fa.getSc FP.RN.got = 0 := by simp [hfa, hguard1]
    rcases hl with rfl | ⟨w, hw, rfl⟩
    · have hc0 : evalE fa (.lt (FP.C 0) (.len FP.RN.tmp)) = 0 := by simp [evalE, hfa]
      have hd := (DetE.when_neg (procs := PR pp)
        (s := FP.seqs [.assign FP.RN.a (FP.ix FP.RN.tmp (FP.C 0)),
          .assign FP.RN.b (FP.ix FP.RN.tmp (FP.C 1)), .assign FP.RN.got (FP.C 1)]) hc0).seq
        (DetE.assign FP.RN.att (.add (FP.V FP.RN.att) (FP.C 1)) fa)
      set f'' := fa.setSc FP.RN.att (evalE fa (.add (FP.V FP.RN.att) (FP.C 1))) with hf''
      have hattB : f''.getSc FP.RN.att = f.getSc FP.RN.att + 1 := by
        simp [hf'', evalE, hattA]
      have hgotB : f''.getSc FP.RN.got = 0 := by simp [hf'', hgotA]
      have hp1 : Pres [FP.RN.got, FP.RN.att, FP.RN.a, FP.RN.b] [FP.RN.tmp] f f'' := by
        have h1 : Pres [] [FP.RN.tmp] f fa := Pres.setAr _ _ _
        have h2 : Pres [FP.RN.att] [] fa f'' := Pres.setSc _ _ _
        exact (h1.trans h2).mono (by decide) (by decide)
      have hJ := hstep f'' hp1 hattB (fun h => absurd hgotB h)
      have hv : drawView n f'' = g [] := by
        simp only [drawView, hgotB, ite_true, hattB, g]
        refine Prod.ext rfl ?_
        simp only [hm']
        omega
      have := Stage.det (procs := PR pp) (J := fun f' => DrawInv n (Caps.prog pp n.C.P.N) k0 f' ∧
        drawPcap n - (f'.getSc FP.RN.att).toNat < drawPcap n - (f.getSc FP.RN.att).toNat)
        (drawView n) hd hJ
      rw [hv] at this
      exact this
    · have hc1 : evalE fa (.lt (FP.C 0) (.len FP.RN.tmp)) ≠ 0 := by simp [evalE, hfa]
      have hd1' := DetE.assign (procs := PR pp) FP.RN.a (FP.ix FP.RN.tmp (FP.C 0)) fa
      set f1 := fa.setSc FP.RN.a (evalE fa (FP.ix FP.RN.tmp (FP.C 0))) with hf1
      have hd2' := DetE.assign (procs := PR pp) FP.RN.b (FP.ix FP.RN.tmp (FP.C 1)) f1
      set f2 := f1.setSc FP.RN.b (evalE f1 (FP.ix FP.RN.tmp (FP.C 1))) with hf2
      have hd3' := DetE.assign (procs := PR pp) FP.RN.got (FP.C 1) f2
      set f3 := f2.setSc FP.RN.got (evalE f2 (FP.C 1)) with hf3
      have hbody : DetE (PR pp) (FP.seqs [.assign FP.RN.a (FP.ix FP.RN.tmp (FP.C 0)),
          .assign FP.RN.b (FP.ix FP.RN.tmp (FP.C 1)), .assign FP.RN.got (FP.C 1)]) fa f3 :=
        DetE.seqs_cons (by simp) hd1' (DetE.seqs_cons (by simp) hd2' hd3')
      have hd := (DetE.when_pos (procs := PR pp) hc1 hbody).seq
        (DetE.assign FP.RN.att (.add (FP.V FP.RN.att) (FP.C 1)) f3)
      set f'' := f3.setSc FP.RN.att (evalE f3 (.add (FP.V FP.RN.att) (FP.C 1))) with hf''
      have hgotB : f''.getSc FP.RN.got = 1 := by simp [hf'', hf3, evalE]
      have haB : f''.getSc FP.RN.a = w.1 := by
        simp [hf'', hf3, hf2, hf1, evalE, hfa, FP.ix]
      have hbB : f''.getSc FP.RN.b = w.2 := by
        simp [hf'', hf3, hf2, hf1, evalE, hfa, FP.ix]
      have hattB : f''.getSc FP.RN.att = f.getSc FP.RN.att + 1 := by
        simp [hf'', hf3, hf2, hf1, evalE, hfa]
      have hp1 : Pres [FP.RN.got, FP.RN.att, FP.RN.a, FP.RN.b] [FP.RN.tmp] f f'' := by
        have h1 : Pres [] [FP.RN.tmp] f fa := Pres.setAr _ _ _
        have h2 : Pres [FP.RN.a] [] fa f1 := Pres.setSc _ _ _
        have h3 : Pres [FP.RN.b] [] f1 f2 := Pres.setSc _ _ _
        have h4 : Pres [FP.RN.got] [] f2 f3 := Pres.setSc _ _ _
        have h5 : Pres [FP.RN.att] [] f3 f'' := Pres.setSc _ _ _
        exact ((((h1.trans h2).trans h3).trans h4).trans h5).mono (by decide) (by decide)
      have hJ := hstep f'' hp1 hattB (fun _ => by rw [haB, hbB]; exact hw)
      have hv : drawView n f'' = g [w.1, w.2] := by
        simp only [drawView, hgotB, haB, hbB, hattB, g]
        refine Prod.ext ?_ ?_
        · simp
        · simp only [hm']
          omega
      have := Stage.det (procs := PR pp) (J := fun f' => DrawInv n (Caps.prog pp n.C.P.N) k0 f' ∧
        drawPcap n - (f'.getSc FP.RN.att).toNat < drawPcap n - (f.getSc FP.RN.att).toNat)
        (drawView n) hd hJ
      rw [hv] at this
      exact this
  · intro φ
    rw [Dist.expect_bind]
    show _ = ((Dist.timeout (1 - s) U).map _).expect φ
    simp only [hd1, Dist.expect_map, Dist.expect_pure, Function.comp_def]
    refine Dist.expect_congr fun o _ => ?_
    cases o <;> simp [g, hmk, hm]

end DrawBody

/-- **The draw** (`drawS`): the capped uniform draw on the box, `Dist.timeout` of the uniform
law with the timeout `cp.box q rq` of `Caps.prog` (leaf `boxProp`, `NodeEnv.box`: one proposal
succeeds with probability `s`, the loop makes `pcap` proposals, so it times out with probability
`(1 - s)^pcap`). Only `got, att, a, b, tmp` change. (`hpp : P = pp.toParams P.N` is needed to
identify the registers `E`, `pcap` (from `P`) with the arguments of `Caps.prog` (from
`pp.toParams P.N`); `stage_core` has it.) -/
theorem stage_draw {P : Params} (hE : NodeEnv pp P) (hpp : P = pp.toParams P.N)
    (n : NC) (hP : n.C.P = P)
    (hQ : QOK P n.q n.rq) (hns : P.NonSkewed n.q n.rq) (k0 : ℤ) (f : Frame)
    (hf : TJ n (Caps.prog pp P.N) k0 f) (hres : f.getSc FP.RN.res = 0) :
    Stage (PR pp) (FP.drawS (LIx pp)) f
      (fun f' => TJ n (Caps.prog pp P.N) k0 f' ∧ f'.getSc FP.RN.res = 0 ∧
        (f'.getSc FP.RN.got ≠ 0 → (f'.getSc FP.RN.a, f'.getSc FP.RN.b) ∈ P.latBox n.q n.rq))
      (fun f' => if f'.getSc FP.RN.got = 0 then none
        else some (f'.getSc FP.RN.a, f'.getSc FP.RN.b))
      (Dist.timeout ((Caps.prog pp P.N).box n.q n.rq) (Dist.uniform (P.latBox n.q n.rq))) := by
  classical
  subst hP
  obtain ⟨hne, -⟩ := hE.box n.q n.rq hQ hns
  set s : ℝ := ((FP.stdLib pp).boxProp.probFr
    ⟨[(n.q : ℤ), (n.rq : ℤ), (n.C.P.Efun n.q : ℤ)], []⟩ {o | o ≠ []}).toReal with hs
  have hle : (FP.stdLib pp).boxProp.probFr
      ⟨[(n.q : ℤ), (n.rq : ℤ), (n.C.P.Efun n.q : ℤ)], []⟩ {o | o ≠ []} ≤ 1 := by
    have : MeasureTheory.IsProbabilityMeasure coinMeasure := by
      unfold coinMeasure; infer_instance
    exact MeasureTheory.prob_le_one
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hs1 : s ≤ 1 := (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
  have hbox : (Caps.prog pp n.C.P.N).box n.q n.rq = (1 - s) ^ drawPcap n := by
    simp only [Caps.prog, drawPcap, hs]
    rw [← hpp]
  set U := Dist.uniform (n.C.P.latBox n.q n.rq) with hU
  have hUv : U.Valid := Dist.valid_uniform hne
  let cont : Option (ℤ × ℤ) × ℕ → Prop := fun v => v.1 = none ∧ 0 < v.2
  -- the initial frame
  have hseq : FP.drawS (LIx pp) = .seq (.assign FP.RN.got (FP.C 0)) (.seq
      (.assign FP.RN.att (FP.C 0)) (.while (FP.andE (.eq (FP.V FP.RN.got) (FP.C 0))
        (.lt (FP.V FP.RN.att) (FP.V FP.RN.pcap))) (FP.seqs [
        FP.callA (LIx pp).boxProp [FP.RN.q, FP.RN.rq, FP.RN.E] FP.RN.tmp,
        FP.when (.lt (FP.C 0) (.len FP.RN.tmp))
          (FP.seqs [.assign FP.RN.a (FP.ix FP.RN.tmp (FP.C 0)),
            .assign FP.RN.b (FP.ix FP.RN.tmp (FP.C 1)), .assign FP.RN.got (FP.C 1)]),
        .assign FP.RN.att (.add (FP.V FP.RN.att) (FP.C 1))]))) := rfl
  rw [hseq]
  refine Stage.seq_det (lawEx_assign (PR pp) FP.RN.got _ f) ?_
  set f1 := f.setSc FP.RN.got (evalE f (FP.C 0)) with hf1
  refine Stage.seq_det (lawEx_assign (PR pp) FP.RN.att _ f1) ?_
  set f2 := f1.setSc FP.RN.att (evalE f1 (FP.C 0)) with hf2
  have hpres : Pres [FP.RN.got, FP.RN.att] [] f f2 := by
    have h1 : Pres [FP.RN.got] [] f f1 := Pres.setSc _ _ _
    have h2 : Pres [FP.RN.att] [] f1 f2 := Pres.setSc _ _ _
    simpa using h1.trans h2
  obtain ⟨hJ3, hr3, hk3⟩ := LoopInv.of_pres hf.1 hres hpres (by simp [keySc, loadScs])
    (by simp [arrs]) (by rw [hpres.1 _ (by simp)]; exact hf.1.2.2.2.2.2.2.1)
  have hgot2 : f2.getSc FP.RN.got = 0 := by simp [hf2, hf1, Frame.getSc_setSc, evalE]
  have hatt2 : f2.getSc FP.RN.att = 0 := by simp [hf2, Frame.getSc_setSc, evalE]
  have hJ2 : DrawInv n (Caps.prog pp n.C.P.N) k0 f2 :=
    ⟨⟨hJ3, by rw [hk3]; exact hf.2⟩, hr3, fun h => absurd hgot2 h, by rw [hatt2],
      by rw [hatt2]; positivity⟩
  have hv2 : drawView n f2 = (none, drawPcap n) := by simp [drawView, hgot2, hatt2]
  have hpc : ∀ f', DrawInv n (Caps.prog pp n.C.P.N) k0 f' → f'.getSc FP.RN.pcap = drawPcap n :=
    fun f' h => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hp, -⟩ := h.1.1.1
      exact hp
  have hguard : ∀ f', DrawInv n (Caps.prog pp n.C.P.N) k0 f' →
      (evalE f' (FP.andE (.eq (FP.V FP.RN.got) (FP.C 0))
        (.lt (FP.V FP.RN.att) (FP.V FP.RN.pcap))) ≠ 0 ↔ cont (drawView n f')) := by
    intro f' hJ'
    have hp := hpc f' hJ'
    have hatt0 := hJ'.2.2.2.1
    have hattle := hJ'.2.2.2.2
    simp only [FP.andE, evalE, hp]
    show _ ↔ (_ = none) ∧ 0 < drawPcap n - (f'.getSc FP.RN.att).toNat
    by_cases h1 : f'.getSc FP.RN.got = 0 <;> by_cases h2 : f'.getSc FP.RN.att < (drawPcap n : ℤ) <;>
      simp [drawView, h1, h2] <;> omega
  have hμ0 : ∀ f', DrawInv n (Caps.prog pp n.C.P.N) k0 f' →
      drawPcap n - (f'.getSc FP.RN.att).toNat = 0 →
      evalE f' (FP.andE (.eq (FP.V FP.RN.got) (FP.C 0))
        (.lt (FP.V FP.RN.att) (FP.V FP.RN.pcap))) = 0 := by
    intro f' hJ' h0
    by_contra hne'
    have hp := hpc f' hJ'
    have hatt0 := hJ'.2.2.2.1
    simp only [FP.andE, evalE, hp] at hne'
    by_cases h1 : f'.getSc FP.RN.got = 0 <;> by_cases h2 : f'.getSc FP.RN.att < (drawPcap n : ℤ) <;>
      simp [h1, h2] at hne' <;> omega
  have hmain := Stage.while_ind (procs := PR pp)
    (c := FP.andE (.eq (FP.V FP.RN.got) (FP.C 0)) (.lt (FP.V FP.RN.att) (FP.V FP.RN.pcap)))
    (body := FP.seqs [
        FP.callA (LIx pp).boxProp [FP.RN.q, FP.RN.rq, FP.RN.E] FP.RN.tmp,
        FP.when (.lt (FP.C 0) (.len FP.RN.tmp))
          (FP.seqs [.assign FP.RN.a (FP.ix FP.RN.tmp (FP.C 0)),
            .assign FP.RN.b (FP.ix FP.RN.tmp (FP.C 1)), .assign FP.RN.got (FP.C 1)]),
        .assign FP.RN.att (.add (FP.V FP.RN.att) (FP.C 1))])
    (J := DrawInv n (Caps.prog pp n.C.P.N) k0) (view := drawView n)
    (fun f' => drawPcap n - (f'.getSc FP.RN.att).toNat) (drawStep (1 - s) U) cont
    (fun v _ => Dist.valid_map _ (Dist.valid_timeout (by linarith) (by linarith) hUv))
    hguard hμ0
    (fun f' hJ' hc => draw_body pp hE hpp n rfl hQ hns k0 f' hJ' hc)
    (drawPcap n) f2 hJ2 (by rw [hatt2]; simp)
  rw [hv2] at hmain
  refine Stage.congr (Stage.mono (Stage.map_view hmain Prod.fst) ?_) ?_ ?_
  · exact fun f' h => ⟨h.1, h.2.1, h.2.2.1⟩
  · rw [hbox]
    exact Dist.valid_timeout (pow_nonneg (by linarith) _) (pow_le_one₀ (by linarith)
      (by linarith)) hUv
  · rw [hbox]
    exact timeout_iter_eq (1 - s) U (drawPcap n)

/-- **Tiers 3 to 8** (`pT3`): the `A_alg` checks (`pT3`, `pT4`: leaf `aalg`, modes 0 and 1, the
`Δ′_t` factorizations by `hF`), `f_ι(a)` (`pT5`, `det_formEval`), `C_ι, C_ι′` (`pT6`), the
`tuned` parameters (`pT7`: `FactorPos` by `hF`, leaf `tuned` with `1 ≤ M a^d` by `M_pos` and
`a ≥ 1`), and `wt` and the coin (`pT8`: leaf `wt`, `bernP_lawSpec`, `bernOut ↔ coin`). -/
theorem stage_T3 {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (n : NC) (hP : n.C.P = P) (hQ : QOK P n.q n.rq) (hchk : n.X.nodeChecks n.ι n.q n.rq n.H)
    (k0 : ℤ) (w : ℤ × ℤ) (hw : w ∈ P.latBox n.q n.rq) (hg1 : Int.gcd w.1 w.2 = 1)
    (f : Frame) (hf : TB n (Caps.prog pp P.N) k0 w f) :
    Stage (PR pp) (FP.pT3 (LIx pp)) f (TJ n (Caps.prog pp P.N) k0) tview
      (DescCtx.nt2 n.X (Caps.prog pp P.N) n.ι (P.bucket n.q) n.q n.rq n.H w) := by
  sorry

/-- **Tier 2** (`pT2`): `g = gcd(a g₁ - b g₀, N)`: split, or skip if `g = N`, else `pT3`. -/
theorem stage_T2 {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (n : NC) (hP : n.C.P = P) (hQ : QOK P n.q n.rq) (hchk : n.X.nodeChecks n.ι n.q n.rq n.H)
    (k0 : ℤ) (w : ℤ × ℤ) (hw : w ∈ P.latBox n.q n.rq) (hg1 : Int.gcd w.1 w.2 = 1)
    (f : Frame) (hf : TB n (Caps.prog pp P.N) k0 w f) :
    Stage (PR pp) (FP.pT2 (LIx pp)) f (TJ n (Caps.prog pp P.N) k0) tview
      (DescCtx.nt1 n.X (Caps.prog pp P.N) n.ι (P.bucket n.q) n.q n.rq n.H w) := by
  subst hP
  obtain ⟨⟨hJ, hk⟩, hres, ha, hb⟩ := hf
  have hL := hJ.1
  obtain ⟨-, -, -, -, -, hN, hg0, hg1', -⟩ := hL
  set Xv : ℤ := f.getSc FP.RN.a * f.getSc FP.RN.g1 - f.getSc FP.RN.b * f.getSc FP.RN.g0 with hXv
  have hXw : Xv = w.1 * n.C.g₁ - w.2 * n.C.g₀ := by rw [hXv, ha, hb, hg1', hg0]
  have hseq : FP.pT2 (LIx pp) = .seq (.assign FP.RN.X (.sub (.mul (FP.V FP.RN.a) (FP.V FP.RN.g1))
      (.mul (FP.V FP.RN.b) (FP.V FP.RN.g0)))) (.seq (FP.callA FP.Idx.gcd [FP.RN.X, FP.RN.N]
      FP.RN.tmp) (.seq (.assign FP.RN.g (FP.ix FP.RN.tmp (FP.C 0)))
      (.ite (FP.btw (FP.C 1) (FP.V FP.RN.g) (FP.V FP.RN.N)) (.assign FP.RN.res (FP.C 3))
        (FP.when (FP.neE (FP.V FP.RN.g) (FP.V FP.RN.N)) (FP.pT3 (LIx pp)))))) := rfl
  rw [hseq]
  refine Stage.seq_det (lawEx_assign (PR pp) FP.RN.X _ f) ?_
  set f1 := f.setSc FP.RN.X (evalE f (.sub (.mul (FP.V FP.RN.a) (FP.V FP.RN.g1))
    (.mul (FP.V FP.RN.b) (FP.V FP.RN.g0)))) with hf1
  have hX1 : f1.getSc FP.RN.X = Xv := by simp [hf1, hXv, evalE]
  have hN1 : f1.getSc FP.RN.N = n.C.P.N := by
    simp only [hf1, Frame.getSc_setSc]; rw [if_neg (by decide)]; exact hN
  refine Stage.seq_det (lawEx_gcdCall pp f1 FP.RN.X FP.RN.N FP.RN.tmp) ?_
  set f2 := f1.setAr FP.RN.tmp [((Int.gcd (f1.getSc FP.RN.X) (f1.getSc FP.RN.N) : ℕ) : ℤ)]
    with hf2
  refine Stage.seq_det (lawEx_assign (PR pp) FP.RN.g _ f2) ?_
  set f3 := f2.setSc FP.RN.g (evalE f2 (FP.ix FP.RN.tmp (FP.C 0))) with hf3
  have hG : f3.getSc FP.RN.g = ((Int.gcd (w.1 * n.C.g₁ - w.2 * n.C.g₀) n.C.P.N : ℕ) : ℤ) := by
    simp [hf3, hf2, evalE, hX1, hN1, hXw]
  have hN3 : f3.getSc FP.RN.N = n.C.P.N := by
    simp only [hf3, hf2, Frame.getSc_setSc, Frame.getSc_setAr]
    rw [if_neg (by decide)]; exact hN1
  have hpres : Pres [FP.RN.X, FP.RN.g] [FP.RN.tmp] f f3 := by
    have h1 : Pres [FP.RN.X] [] f f1 := Pres.setSc _ _ _
    have h2 : Pres [] [FP.RN.tmp] f1 f2 := Pres.setAr _ _ _
    have h3 : Pres [FP.RN.g] [] f2 f3 := Pres.setSc _ _ _
    simpa using (h1.trans h2).trans h3
  obtain ⟨hJ3, hr3, hk3⟩ := LoopInv.of_pres hJ hres hpres (by simp [keySc, loadScs])
    (by simp [arrs]) (by rw [hG]; positivity)
  have hT3 : TB n (Caps.prog pp n.C.P.N) k0 w f3 := ⟨⟨hJ3, by rw [hk3]; exact hk⟩, hr3, by
    rw [hpres.1 _ (by simp [FP.RN.a]) ]; exact ha, by rw [hpres.1 _ (by simp)]; exact hb⟩
  refine Stage.ite ?_
  unfold DescCtx.nt1
  set G : ℕ := Int.gcd (w.1 * n.X.C.g₁ - w.2 * n.X.C.g₀) n.X.C.P.N with hGd
  set NN : ℕ := n.X.C.P.N with hNN
  have hG' : f3.getSc FP.RN.g = (G : ℤ) := hG
  have hN3' : f3.getSc FP.RN.N = (NN : ℤ) := hN3
  by_cases h1 : 1 < G ∧ G < NN
  · have hc : evalE f3 (FP.btw (.const 1) (.var FP.RN.g) (.var FP.RN.N)) ≠ 0 := by
      rw [evalE_btwA, hG', hN3']; exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    rw [ite_eq_left hc]
    rw [ite_eq_left h1]
    have hJ' : TJ n (Caps.prog pp n.C.P.N) k0 (f3.setSc FP.RN.res 3) :=
      ⟨LoopInv.setRes3 hJ3 (by rw [hG']; exact ⟨by exact_mod_cast h1.1,
        by exact_mod_cast h1.2⟩), by simp [Frame.getSc_setSc, hk3, hk]⟩
    have := Stage.det (procs := PR pp) tview (lawEx_assign (PR pp) FP.RN.res (FP.C 3) f3) hJ'
    have ht : tview (f3.setSc FP.RN.res (evalE f3 (FP.C 3))) = .split G := by
      simp [tview, Frame.getSc_setSc, evalE, hG']
    rw [ht] at this
    exact this
  · have hc : ¬ evalE f3 (FP.btw (.const 1) (.var FP.RN.g) (.var FP.RN.N)) ≠ 0 := by
      rw [evalE_btwA, hG', hN3']
      rintro ⟨a1, a2⟩
      exact h1 ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
    rw [ite_eq_right hc, ite_eq_right h1]
    refine Stage.ite ?_
    by_cases h2 : G = NN
    · have hc2 : ¬ evalE f3 (FP.neE (.var FP.RN.g) (.var FP.RN.N)) ≠ 0 := by
        simp only [FP.neE, FP.notE, evalE, hG', hN3']; simp [h2]
      rw [ite_eq_right hc2, ite_eq_left h2]
      have := Stage.det (procs := PR pp) (J := TJ n (Caps.prog pp n.C.P.N) k0) tview
        (lawEx_skip (PR pp) f3) hT3.1
      have ht : tview f3 = .skip := by simp [tview, hr3]
      rwa [ht] at this
    · have hc2 : evalE f3 (FP.neE (.var FP.RN.g) (.var FP.RN.N)) ≠ 0 := by
        simp only [FP.neE, FP.notE, evalE, hG', hN3']; simp [h2]
      rw [ite_eq_left hc2, ite_eq_right h2]
      exact stage_T3 pp hE hF hpp n rfl hQ hchk k0 w hw hg1 f3 hT3

/-- **After the draw** (`pT1`): the `gcd(a, b) = 1` test, then `stage_T2`. -/
theorem stage_afterDraw {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (n : NC) (hP : n.C.P = P) (hQ : QOK P n.q n.rq) (hchk : n.X.nodeChecks n.ι n.q n.rq n.H)
    (k0 : ℤ) (w : ℤ × ℤ) (hw : w ∈ P.latBox n.q n.rq) (f : Frame)
    (hf : TB n (Caps.prog pp P.N) k0 w f) :
    Stage (PR pp) (FP.pT1 (LIx pp)) f (TJ n (Caps.prog pp P.N) k0) tview
      (DescCtx.nt0 n.X (Caps.prog pp P.N) n.ι (P.bucket n.q) n.q n.rq n.H w) := by
  obtain ⟨⟨hJ, hk⟩, hres, ha, hb⟩ := hf
  have hgcd := lawEx_gcdCall pp f FP.RN.a FP.RN.b FP.RN.tmp
  set f1 := f.setAr FP.RN.tmp [((Int.gcd (f.getSc FP.RN.a) (f.getSc FP.RN.b) : ℕ) : ℤ)] with hf1
  have hpres : Pres [] [FP.RN.tmp] f f1 := Pres.setAr _ _ _
  obtain ⟨hJ1, hr1, hk1⟩ := LoopInv.of_pres hJ hres hpres (by simp [keySc, loadScs])
    (by simp [arrs]) hJ.2.2.2.2.2.2.1
  have hT1 : TB n (Caps.prog pp P.N) k0 w f1 := ⟨⟨hJ1, by rw [hk1]; exact hk⟩, hr1, by
    simpa [hf1, Frame.getSc_setAr] using ha, by simpa [hf1, Frame.getSc_setAr] using hb⟩
  have hseq : FP.pT1 (LIx pp) = .seq (FP.callA FP.Idx.gcd [FP.RN.a, FP.RN.b] FP.RN.tmp)
      (FP.when (.eq (FP.ix FP.RN.tmp (FP.C 0)) (FP.C 1)) (FP.pT2 (LIx pp))) := rfl
  rw [hseq]
  refine Stage.seq_det hgcd ?_
  refine Stage.ite ?_
  have hgw : Int.gcd (f.getSc FP.RN.a) (f.getSc FP.RN.b) = Int.gcd w.1 w.2 := by rw [ha, hb]
  have hev : evalE f1 (.eq (FP.ix FP.RN.tmp (FP.C 0)) (FP.C 1)) ≠ 0 ↔ Int.gcd w.1 w.2 = 1 := by
    simp only [evalE, hf1, hgw]
    simp [Frame.getAr_setAr]
  by_cases hg1 : Int.gcd w.1 w.2 = 1
  · rw [ite_eq_left (hev.2 hg1)]
    unfold DescCtx.nt0
    rw [ite_eq_right (not_not.2 hg1)]
    exact stage_T2 pp hE hF hpp n hP hQ hchk k0 w hw hg1 f1 hT1
  · rw [ite_eq_right (fun h => hg1 (hev.1 h))]
    unfold DescCtx.nt0
    rw [ite_eq_left hg1]
    have := Stage.det (procs := PR pp) (J := TJ n (Caps.prog pp P.N) k0) tview
      (lawEx_skip (PR pp) f1) hT1.1
    have ht : tview f1 = .skip := by simp [tview, hr1]
    rwa [ht] at this

theorem valid_nt0 {P : Params} (hE : NodeEnv pp P) (n : NC) (hP : n.C.P = P) (w : ℤ × ℤ) :
    (DescCtx.nt0 n.X (Caps.prog pp P.N) n.ι (P.bucket n.q) n.q n.rq n.H w).Valid := by
  classical
  have h2 := hE.capsRange.2
  unfold DescCtx.nt0 DescCtx.nt1 DescCtx.nt2 DescCtx.nt3 DescCtx.nt4 DescCtx.nt5 DescCtx.nt6
  repeat valid_cap_step

/-- **The trial** (`nodeTrialS`) realizes `nodeTrialCap`, with the outcome view `tview`. -/
theorem stage_core {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (n : NC) (hP : n.C.P = P) (hQ : QOK P n.q n.rq) (hchk : n.X.nodeChecks n.ι n.q n.rq n.H)
    (f : Frame) (hf : n.LoopInv (Caps.prog pp P.N) f) (hres : f.getSc FP.RN.res = 0) :
    Stage (PR pp) (FP.nodeTrialS (LIx pp)) f (TJ n (Caps.prog pp P.N) (f.getSc FP.RN.k)) tview
      (n.X.nodeTrialCap (Caps.prog pp P.N) n.ι (P.bucket n.q) n.q n.rq n.H) := by
  subst hP
  have hns : n.C.P.NonSkewed n.q n.rq := hchk.1
  obtain ⟨hne, -⟩ := hE.box n.q n.rq hQ hns
  have hne' : (n.X.C.P.latBox n.q n.rq).Nonempty := hne
  rw [FP.nodeTrialS_eq', DescCtx.nodeTrialCap_eq, ite_eq_right (not_not.2 hne')]
  have hd := stage_draw pp hE hpp n rfl hQ hns _ f ⟨hf, rfl⟩ hres
  have hK : ∀ o : Option (ℤ × ℤ), (o.elim (Dist.pure TrialStep.fail)
      (DescCtx.nt0 n.X (Caps.prog pp n.C.P.N) n.ι (n.C.P.bucket n.q) n.q n.rq n.H)).Valid := by
    intro o
    cases o with
    | none => exact Dist.valid_pure _
    | some w => exact valid_nt0 pp hE n rfl w
  have key := Stage.seq (procs := PR pp)
    (s := FP.drawS (LIx pp))
    (t := .ite (.eq (FP.V FP.RN.got) (FP.C 0)) (.assign FP.RN.res (FP.C 2)) (FP.pT1 (LIx pp)))
    (K := fun o : Option (ℤ × ℤ) => o.elim (Dist.pure TrialStep.fail)
      (DescCtx.nt0 n.X (Caps.prog pp n.C.P.N) n.ι (n.C.P.bucket n.q) n.q n.rq n.H))
    (view₂ := tview) hK hd (J₂ := TJ n (Caps.prog pp n.C.P.N) (f.getSc FP.RN.k)) ?_
  · exact key
  · rintro f₁ ⟨hJ, hr1, hbox⟩
    refine Stage.ite ?_
    by_cases hg : f₁.getSc FP.RN.got = 0
    · have hc : evalE f₁ (.eq (FP.V FP.RN.got) (FP.C 0)) ≠ 0 := by simp [evalE, hg]
      rw [ite_eq_left hc]
      simp only [hg, ↓reduceIte, Option.elim]
      have hJ' : TJ n (Caps.prog pp n.C.P.N) (f.getSc FP.RN.k) (f₁.setSc FP.RN.res 2) :=
        ⟨LoopInv.setRes2 hJ.1, by simp [Frame.getSc_setSc, hJ.2]⟩
      have := Stage.det (procs := PR pp) tview (lawEx_assign (PR pp) FP.RN.res (FP.C 2) f₁) hJ'
      have ht : tview (f₁.setSc FP.RN.res (evalE f₁ (FP.C 2))) = .fail := by
        simp [tview, Frame.getSc_setSc, evalE]
      rw [ht] at this
      exact this
    · have hc : ¬ evalE f₁ (.eq (FP.V FP.RN.got) (FP.C 0)) ≠ 0 := by simp [evalE, hg]
      rw [ite_eq_right hc]
      simp only [hg, ↓reduceIte, Option.elim]
      exact stage_afterDraw pp hE hF hpp n rfl hQ hchk _ _ (hbox hg) f₁
        ⟨hJ, hr1, rfl, rfl⟩

/-- **One trial of the trial loop** (`nodeTrialS; k := k + 1`), the statement of
`stage_trialBody` (Sec6/DescentLawNode.lean). -/
theorem stage_trial {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (n : NC) (hP : n.C.P = P) (hQ : QOK P n.q n.rq)
    (hchk : n.X.nodeChecks n.ι n.q n.rq n.H)
    (f : Frame) (hf : n.LoopInv (Caps.prog pp P.N) f) (hres : f.getSc FP.RN.res = 0)
    (hk : f.getSc FP.RN.k < f.getSc FP.RN.T) :
    Stage (PR pp)
      (.seq (FP.nodeTrialS (LIx pp)) (.assign FP.RN.k (.add (.var FP.RN.k) (.const 1)))) f
      (fun f' => n.LoopInv (Caps.prog pp P.N) f' ∧ f'.getSc FP.RN.k = f.getSc FP.RN.k + 1)
      lsView
      (lsStep (n.X.nodeTrialCap (Caps.prog pp P.N) n.ι (P.bucket n.q) n.q n.rq n.H)
        (lsView f)) := by
  have hcore := stage_core pp hE hF hpp n hP hQ hchk f hf hres
  have hK : ∀ v : TrialStep (ℤ × ℤ),
      (Dist.pure (lsOfStep (f.getSc FP.RN.k).toNat v)).Valid := fun v => Dist.valid_pure _
  have hk0 : 0 ≤ f.getSc FP.RN.k := hf.2.2.2.2.2.1
  have key := Stage.seq (procs := PR pp)
    (t := .assign FP.RN.k (.add (.var FP.RN.k) (.const 1)))
    (K := fun v : TrialStep (ℤ × ℤ) => Dist.pure (lsOfStep (f.getSc FP.RN.k).toNat v))
    (view₂ := lsView)
    (J₂ := fun f' => n.LoopInv (Caps.prog pp P.N) f' ∧ f'.getSc FP.RN.k = f.getSc FP.RN.k + 1)
    hK hcore ?_
  · refine key.congr ?_ ?_
    · rw [lsView_of_res0 f hres]
      subst hP
      exact Dist.valid_map _ (n.X.valid_nodeTrialCap _ hE.capsRange.1 hE.capsRange.2 _ _ _ _ _)
    · intro φ
      rw [lsView_of_res0 f hres]
      show _ = (Dist.map _ _).expect φ
      rw [Dist.expect_bind, Dist.expect_map]
      simp [Dist.expect_pure, Function.comp_def]
  · rintro f₁ ⟨hJ, hk1⟩
    have hJ' : n.LoopInv (Caps.prog pp P.N) (f₁.setSc FP.RN.k (f₁.getSc FP.RN.k + 1)) :=
      LoopInv.setK hJ _ (by rw [hk1]; omega)
    have hview := lsView_succ n _ f₁ hJ
    have := Stage.det (procs := PR pp) lsView
      (lawEx_assign (PR pp) FP.RN.k (.add (.var FP.RN.k) (.const 1)) f₁) (J := fun f' =>
        n.LoopInv (Caps.prog pp P.N) f' ∧ f'.getSc FP.RN.k = f.getSc FP.RN.k + 1) (by
        refine ⟨?_, by simp [Frame.getSc_setSc, evalE, hk1]⟩
        simpa [evalE] using hJ')
    simp only [evalE] at this hview ⊢
    rw [hview, ← hk1] at *
    exact this

end Trial

end IntegerFactorization
