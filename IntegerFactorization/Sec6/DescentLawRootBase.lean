import IntegerFactorization.Sec6.DescentLawNodeBase

/-!
# `DescentTree`: data of the root call, the loop invariant, the leaf facts (Sec. 6)

Root-level analogues of `NC`, `NC.Load`, `NC.LoopInv`, `NodeEnv` (Sec6/DescentLawNodeBase.lean)
for `descentS` (Sec6/FactorProgramProcs.lean), and the trial loop `trialLoop` as a bounded
iterate for an arbitrary outcome type (the root accepts `((a, b), n_rat)`).
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

/-! ### The trial loop for an arbitrary outcome type -/

/-- State of the trial loop: the trial counter and the outcome (`none`: still running). -/
abbrev LSg (α : Type) : Type := ℕ × Option (DOut α)

/-- The state after one trial with outcome `ts`, the counter being `k` before. -/
def lsOfStepG {α : Type} (k : ℕ) : TrialStep α → LSg α
  | .skip => (k + 1, none)
  | .fail => (k + 1, some .fail)
  | .split g => (k + 1, some (.split g))
  | .accept w => (k + 1, some (.ok w))

/-- One step of the trial loop: a trial if running, the identity once stopped. -/
noncomputable def lsStepG {α : Type} (tr : Dist (TrialStep α)) : LSg α → Dist (LSg α)
  | (k, none) => tr.map (lsOfStepG k)
  | (k, some o) => Dist.pure (k, some o)

/-- The loop guard `res = 0 ∧ k < T`. -/
def lsContG {α : Type} (T : ℕ) : LSg α → Prop := fun s => s.2 = none ∧ s.1 < T

/-- The loop's output: `FAIL` if no trial accepted. -/
def lsOutG {α : Type} (s : LSg α) : DOut α := s.2.getD .fail

theorem valid_lsStepG {α : Type} {tr : Dist (TrialStep α)} (h : tr.Valid) :
    ∀ s, (lsStepG tr s).Valid := by
  rintro ⟨k, _ | o⟩
  · exact Dist.valid_map _ h
  · exact Dist.valid_pure _

/-- **`trialLoop` is the bounded iterate of the one-trial law** (from `(0, running)`, `T`
iterations). -/
theorem trialLoop_eq_iterG {α : Type} (tr : Dist (TrialStep α)) (T : ℕ) :
    ∀ (n k : ℕ), k + n = T → Dist.EqE
      ((Dist.iter (lsStepG tr) (lsContG T) n (k, none)).map lsOutG) (trialLoop n tr) := by
  intro n
  induction n with
  | zero => intro k _; intro φ; simp [lsOutG, trialLoop]
  | succ n ih =>
    intro k hk φ
    have hcont : lsContG T (k, (none : Option (DOut α))) := ⟨rfl, by omega⟩
    rw [Dist.iter_succ_of_cont hcont, Dist.map_bind]
    simp only [lsStepG]
    rw [Dist.expect_bind, Dist.expect_map]
    show _ = (Dist.bind tr _).expect φ
    rw [Dist.expect_bind]
    refine Dist.expect_congr fun ts _ => ?_
    cases ts with
    | skip =>
      have := ih (k + 1) (by omega) φ
      simpa [lsOfStepG, Function.comp_def] using this
    | fail =>
      simp [lsOfStepG, lsContG, Dist.iter_of_not_cont, lsOutG]
    | split g =>
      simp [lsOfStepG, lsContG, Dist.iter_of_not_cont, lsOutG]
    | accept w =>
      simp [lsOfStepG, lsContG, Dist.iter_of_not_cont, lsOutG]

/-! ### The data of the root call and the loop invariant -/

/-- The data of the call of `DescentTree(q₀)`. -/
structure RC where
  C : PolyCtx
  c₁ : C.Vec
  c₂ : C.Vec
  q₀ : ℕ

namespace RC

/-- The descent context. -/
def X (r : RC) : DescCtx := ⟨r.C, r.c₁, r.c₂⟩

/-- The start frame of the call (`descentFrame`: array `0` = the descent input). -/
noncomputable def frame (r : RC) : Frame := FactorProgram.descentFrame r.C r.q₀ r.c₁ r.c₂

/-- The residue `r^{rat}_{q₀} = g₀ g₁⁻¹ mod q₀`. -/
def rq (r : RC) : ℕ := Params.rrat r.C.g₀ r.C.g₁ r.q₀

/-- The law of the call (capped, on the output word). -/
noncomputable def law (r : RC) (cp : Caps) : Dist (List ℤ) :=
  (r.X.descentTreeCap cp r.q₀).map encodeDOut

/-- The registers of `descentS` fixed by its prologue (`copyA ctx 0 i; clear 0; loadCtxS;
q := ctx[d+3]; rq := g₀ g₁⁻¹ mod q`), and the arrays that stay unchanged. -/
def Load (r : RC) (fr : Frame) : Prop :=
  fr.getSc FP.RN.q = r.q₀ ∧ fr.getSc FP.RN.rq = r.rq ∧
  fr.getSc FP.RN.N = r.C.P.N ∧ fr.getSc FP.RN.g0 = r.C.g₀ ∧ fr.getSc FP.RN.g1 = r.C.g₁ ∧
  fr.getSc FP.RN.d = r.C.P.d ∧ fr.getSc FP.RN.J = r.C.P.J ∧ fr.getSc FP.RN.M = r.C.P.M ∧
  fr.getSc FP.RN.W = r.C.P.W ∧ fr.getSc FP.RN.B = r.C.P.B ∧ fr.getSc FP.RN.Sk = r.C.P.Sskew ∧
  fr.getSc FP.RN.sh = r.C.P.sqrtHalf ∧
  fr.getSc FP.RN.pcap = ⌈10 ^ 4 * ((r.C.P.L1h : ℝ) + 1) ^ 3⌉₊ ∧
  fr.getSc FP.RN.dcap = ⌈10 * ((r.C.P.L1h : ℝ) + 1) ^ 2⌉₊ ∧
  fr.getSc FP.RN.one = 1 ∧ fr.getSc FP.RN.big = 2 ^ 100 ∧
  fr.getAr FP.RN.ctx = FactorProgram.descentInput r.C r.q₀ r.c₁ r.c₂ ∧
  fr.getAr FP.RN.prm = FP.paramWord r.C.P

/-- The scalar registers of `RC.Load`. -/
def loadScs : List ℕ := [FP.RN.q, FP.RN.rq, FP.RN.N, FP.RN.g0, FP.RN.g1, FP.RN.d, FP.RN.J,
  FP.RN.M, FP.RN.W, FP.RN.B, FP.RN.Sk, FP.RN.sh, FP.RN.pcap, FP.RN.dcap, FP.RN.one, FP.RN.big]

/-- The array registers of `RC.Load`. -/
def loadArs : List ℕ := [FP.RN.ctx, FP.RN.prm]

theorem Load.of_pres {r : RC} {f f' : Frame} {ss as : List ℕ} (h : r.Load f)
    (hp : Pres ss as f f') (hs : ∀ x ∈ loadScs, x ∉ ss) (ha : ∀ a ∈ loadArs, a ∉ as) :
    r.Load f' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  have s : ∀ x ∈ loadScs, f'.getSc x = f.getSc x := fun x hx => hp.1 x (hs x hx)
  have a : ∀ x ∈ loadArs, f'.getAr x = f.getAr x := fun x hx => hp.2 x (ha x hx)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s _ (by simp [loadScs])]; exact h1
  · rw [s _ (by simp [loadScs])]; exact h2
  · rw [s _ (by simp [loadScs])]; exact h3
  · rw [s _ (by simp [loadScs])]; exact h4
  · rw [s _ (by simp [loadScs])]; exact h5
  · rw [s _ (by simp [loadScs])]; exact h6
  · rw [s _ (by simp [loadScs])]; exact h7
  · rw [s _ (by simp [loadScs])]; exact h8
  · rw [s _ (by simp [loadScs])]; exact h9
  · rw [s _ (by simp [loadScs])]; exact h10
  · rw [s _ (by simp [loadScs])]; exact h11
  · rw [s _ (by simp [loadScs])]; exact h12
  · rw [s _ (by simp [loadScs])]; exact h13
  · rw [s _ (by simp [loadScs])]; exact h14
  · rw [s _ (by simp [loadScs])]; exact h15
  · rw [s _ (by simp [loadScs])]; exact h16
  · rw [a _ (by simp [loadArs])]; exact h17
  · rw [a _ (by simp [loadArs])]; exact h18

/-- The registers after the accepted root trial `x = ((a, b), n_rat)` (read by `rootAcceptS`):
the pair, `n_rat`, `n_alg = f₁(a, b)`, `n′_alg = f₂(a, b)` (with `1 ≤ n_alg`, `1 ≤ n′_alg ≤ ⌊½√N⌋`,
so that they are factored), and the factorization of `n_alg`. -/
def Acc (r : RC) (x : (ℤ × ℤ) × ℤ) (fr : Frame) : Prop :=
  r.Load fr ∧ fr.getSc FP.RN.a = x.1.1 ∧ fr.getSc FP.RN.b = x.1.2 ∧ fr.getSc FP.RN.nrat = x.2 ∧
  fr.getSc FP.RN.nalg = r.X.fs .one x.1 ∧ fr.getSc FP.RN.nalg2 = r.X.fs .two x.1 ∧
  1 ≤ r.X.fs .one x.1 ∧ 1 ≤ r.X.fs .two x.1 ∧ r.X.fs .two x.1 ≤ r.C.P.sqrtHalf ∧
  fr.getAr FP.RN.facC = FP.facWord (r.X.fs .one x.1).toNat

/-- The loop invariant of the root trial loop of `descentS`. -/
def LoopInv (r : RC) (cp : Caps) (fr : Frame) : Prop :=
  r.Load fr ∧ fr.getSc FP.RN.T = (cp.Tn r.q₀ 2.75 : ℕ) ∧ fr.getSc FP.RN.E = r.C.P.Efun r.q₀ ∧
  0 ≤ fr.getSc FP.RN.k ∧ 0 ≤ fr.getSc FP.RN.g ∧
  (fr.getSc FP.RN.res = 0 ∨ fr.getSc FP.RN.res = 1 ∨ fr.getSc FP.RN.res = 2 ∨
    fr.getSc FP.RN.res = 3) ∧
  (fr.getSc FP.RN.res = 1 →
    r.Acc ((fr.getSc FP.RN.a, fr.getSc FP.RN.b), fr.getSc FP.RN.nrat) fr) ∧
  (fr.getSc FP.RN.res = 3 → 1 < fr.getSc FP.RN.g ∧ fr.getSc FP.RN.g < r.C.P.N)

end RC

/-- The view of a frame of the root trial loop: the counter and the outcome. -/
def rlsView (f : Frame) : LSg ((ℤ × ℤ) × ℤ) :=
  ((f.getSc FP.RN.k).toNat,
    if f.getSc FP.RN.res = 0 then none
    else if f.getSc FP.RN.res = 1 then
      some (.ok ((f.getSc FP.RN.a, f.getSc FP.RN.b), f.getSc FP.RN.nrat))
    else if f.getSc FP.RN.res = 3 then some (.split (f.getSc FP.RN.g).toNat)
    else some .fail)

/-- The outcome of a root trial read off a frame (`res = 0`: skip). -/
def rtview (f : Frame) : TrialStep ((ℤ × ℤ) × ℤ) :=
  if f.getSc FP.RN.res = 0 then .skip
  else if f.getSc FP.RN.res = 1 then
    .accept ((f.getSc FP.RN.a, f.getSc FP.RN.b), f.getSc FP.RN.nrat)
  else if f.getSc FP.RN.res = 3 then .split (f.getSc FP.RN.g).toNat
  else .fail

/-! ### The leaf facts used by `descentS` beyond `NodeEnv` -/

/-- The program's trial counts `Caps.prog.Tn` are `Params.Ttry` (leaf `ttry`, `ttry_spec`), for
`κ ∈ {2, 2.75}` and `B < q ≤ Q₀`. -/
theorem caps_prog_tn (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    EvParams fun P => P = pp.toParams P.N → ∀ q κ, (κ = 2 ∨ κ = 2.75) → P.B < q → q ≤ P.Q0 →
      (Caps.prog pp P.N).Tn q κ = P.Ttry q κ := by
  obtain ⟨K', hK'⟩ := (Classical.choose_spec (ttry_spec pp)).2 K hpp
  refine ⟨0, fun P hP _ hPe q κ hκ h1 h2 => ?_⟩
  have hPe' : pp.toParams P.N = P := hPe.symm
  have hd := hK' P.N hP.N_gt
  simp only [hPe'] at hd
  obtain ⟨hd0, hd1⟩ := hd q h1 h2
  rcases hκ with rfl | rfl
  · obtain ⟨r, hr, ho, -⟩ := hd1 (fun _ => false)
    simp only [Caps.prog, FP.stdLib]
    rw [ite_eq_right (by norm_num), hr]
    simp [ho]
  · obtain ⟨r, hr, ho, -⟩ := hd0 (fun _ => false)
    simp only [Caps.prog, FP.stdLib]
    simp only [ite_true]
    rw [hr]
    simp [ho]

open Classical in
/-- **The leaf facts used by `descentS`, besides those of `NodeEnv`** (`params`, `nonSkew`,
`efun`, `boxProp`, `formEval`, `tuned`, `wt`, ... are the node's, at `(q₀, r^{rat}_{q₀})`).
The one new fact is the root's call of the leaf `ttry` with `κ = 0` (exponent `2.75`):
`ttry_spec` (Sec6/LeafSpecs.lean) gives `DetFr ⟨[N, q, 0], []⟩ [Ttry q 2.75]` for `B < q ≤ Q₀`, and
`Caps.prog.Tn q 2.75 = Ttry q 2.75` there (`caps_prog_tn`, Sec6/DescentLawProg.lean). -/
structure RootEnv (pp : ParamProgs) (P : Params) : Prop where
  ttry0 : ∀ q rq, QOK P q rq → ∃ T0 S0 : ℝ, (FP.stdLib pp).ttry.DetFr
    ⟨[(P.N : ℤ), (q : ℤ), 0], []⟩ [(((Caps.prog pp P.N).Tn q 2.75 : ℕ) : ℤ)] T0 S0
  /-- The root's children are `p ∈ (B, Y₂]`, `Y₂ ≤ Q₀` (`Params.Y_le_Q0`, for `N` large). -/
  Y2 : P.Y 2 ≤ P.Q0

/-- The root leaf facts hold for large `N`. Sources: `ttry_spec` (`κ = 0`), `caps_prog_tn`
(`Sec6/DescentLawProg.lean`: `Caps.prog.Tn q 2.75 = Params.Ttry q 2.75` for `B < q ≤ Q₀`, with
`QOK` giving `B < q ≤ Q₀`), `Params.Y_le_Q0` with `Params.evLargeN` (`Y2`). TRUE; sorried (a leaf
fact, as `nodeEnv_ev`). -/
theorem rootEnv_ev (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    EvParams fun P => P = pp.toParams P.N → RootEnv pp P := by
  have hLN : EvParams fun P => LargeN P.N := Params.evLargeN
  refine ((caps_prog_tn pp K hpp).and hLN).mono fun P hP ⟨hTn, hL⟩ hPe => ?_
  refine ⟨fun q rq hq => ?_, Params.Y_le_Q0 hP hL 2⟩
  obtain ⟨hpq, hBq, hqQ, -⟩ := hq
  obtain ⟨K', hK'⟩ := (Classical.choose_spec (ttry_spec pp)).2 K hpp
  have hPe' : pp.toParams P.N = P := hPe.symm
  have hd := hK' P.N hP.N_gt
  simp only [hPe'] at hd
  rw [hTn hPe q 2.75 (Or.inr rfl) hBq hqQ]
  exact ⟨_, _, hd q hBq hqQ |>.1⟩

end IntegerFactorization
