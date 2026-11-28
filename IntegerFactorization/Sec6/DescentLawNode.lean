import IntegerFactorization.Sec6.DescentLawProg
import IntegerFactorization.Sec6.DescentLawStage

/-!
# The program law of `AlgNode` (program-semantics work, Sec. 6): skeleton

Proof of `algNodeP_lawSpec` (Sec6/DescentLawProg.lean) in the `Stage` calculus
(Sec6/DescentLawStage.lean). The proof is by induction on `fuel` of the *stronger* statement
`NodeStage` (the `LawEx` form: finite space bound, needed for the recursive calls).

Layout of `algNodeS` (Sec6/FactorProgramProcs.lean) and the stage lemmas:

```
algNodeS = clear 0; loadCtxS; other := 1 - side;                       -- stage_prologue
           if fuel = 0 then setOut [0]                                  -- fuel 0
           else  g := gcd(q, N);                                        -- stage_gcdQN
                 if 1 < g < N then setOut [1, g] else if g = N then setOut [0] else
                 nodeChecksS; if ¬ok then setOut [0] else               -- stage_nodeChecks
                 bucketS; T, E, kk; res := 0; k := 0;                   -- stage_setup
                 while (res = 0 ∧ k < T) (nodeTrialS; k++)              -- stage_trialBody, loop
                 if res = 1 then nodeAcceptS                            -- stage_accept
                 else if res = 3 then setOut [1, g] else setOut [0]
```

The leaf facts used are collected in `NodeEnv` (all of them are instances of the leaf
specifications in Sec6/LeafSpecs.lean, `lemma_3_6_2_alg`, `lemma_3_5_1_eval`).
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

/-- The procedures of `factorProgram pp`. -/
noncomputable abbrev PR (pp : ParamProgs) : List Stmt := (factorProgram pp).prog.procs

/-- The leaf entries of `factorProgram pp`. -/
noncomputable abbrev LIx (pp : ParamProgs) : FP.LibIx := FP.entries pp (FP.stdLib pp)

theorem procs_algNode (pp : ParamProgs) :
    (PR pp).getD FP.Idx.algNode .skip = FP.algNodeS (LIx pp) := by
  show (FP.table pp (FP.stdLib pp)).getD 4 .skip = _
  rw [FP.table_getD_main pp _ (by decide)]
  rfl

theorem procs_gcd (pp : ParamProgs) : (PR pp).getD FP.Idx.gcd .skip = FP.gcdS := by
  show (FP.table pp (FP.stdLib pp)).getD 5 .skip = _
  rw [FP.table_getD_main pp _ (by decide)]
  rfl

theorem procs_modInv (pp : ParamProgs) : (PR pp).getD FP.Idx.modInv .skip = FP.modInvS := by
  show (FP.table pp (FP.stdLib pp)).getD 6 .skip = _
  rw [FP.table_getD_main pp _ (by decide)]
  rfl

theorem procs_childPrimes (pp : ParamProgs) :
    (PR pp).getD FP.Idx.childPrimes .skip = FP.childPrimesS := by
  show (FP.table pp (FP.stdLib pp)).getD 12 .skip = _
  rw [FP.table_getD_main pp _ (by decide)]
  rfl

/-! ### The trial loop: `trialLoop` as a bounded iterate -/

/-- State of the trial loop: the trial counter and the outcome (`none`: still running). -/
abbrev LS : Type := ℕ × Option (DOut (ℤ × ℤ))

/-- The state after one trial with outcome `ts`, the counter being `k` before. -/
def lsOfStep (k : ℕ) : TrialStep (ℤ × ℤ) → LS
  | .skip => (k + 1, none)
  | .fail => (k + 1, some .fail)
  | .split g => (k + 1, some (.split g))
  | .accept w => (k + 1, some (.ok w))

/-- One step of the trial loop: a trial if running, the identity once stopped. -/
noncomputable def lsStep (tr : Dist (TrialStep (ℤ × ℤ))) : LS → Dist LS
  | (k, none) => tr.map (lsOfStep k)
  | (k, some o) => Dist.pure (k, some o)

/-- The loop guard `res = 0 ∧ k < T`. -/
def lsCont (T : ℕ) : LS → Prop := fun s => s.2 = none ∧ s.1 < T

/-- The loop's output: `FAIL` if no trial accepted. -/
def lsOut (s : LS) : DOut (ℤ × ℤ) := s.2.getD .fail

theorem valid_lsStep {tr : Dist (TrialStep (ℤ × ℤ))} (h : tr.Valid) : ∀ s, (lsStep tr s).Valid := by
  rintro ⟨k, _ | o⟩
  · exact Dist.valid_map _ h
  · exact Dist.valid_pure _

/-- **`trialLoop` is the bounded iterate of the one-trial law** (from `(0, running)`, `T`
iterations). -/
theorem trialLoop_eq_iter (tr : Dist (TrialStep (ℤ × ℤ))) (T : ℕ) :
    ∀ (n k : ℕ), k + n = T → Dist.EqE
      ((Dist.iter (lsStep tr) (lsCont T) n (k, none)).map lsOut) (trialLoop n tr) := by
  intro n
  induction n with
  | zero => intro k _; intro φ; simp [lsOut, trialLoop]
  | succ n ih =>
    intro k hk φ
    have hcont : lsCont T (k, none) := ⟨rfl, by omega⟩
    rw [Dist.iter_succ_of_cont hcont, Dist.map_bind]
    simp only [lsStep]
    rw [Dist.expect_bind, Dist.expect_map]
    show _ = (Dist.bind tr _).expect φ
    rw [Dist.expect_bind]
    refine Dist.expect_congr fun ts _ => ?_
    cases ts with
    | skip =>
      have := ih (k + 1) (by omega) φ
      simpa [lsOfStep, Function.comp_def] using this
    | fail =>
      simp [lsOfStep, lsCont, Dist.iter_of_not_cont, lsOut, trialLoop]
    | split g =>
      simp [lsOfStep, lsCont, Dist.iter_of_not_cont, lsOut, trialLoop]
    | accept w =>
      simp [lsOfStep, lsCont, Dist.iter_of_not_cont, lsOut, trialLoop]


/-! ### The data of a call and the leaf facts -/

/-- The data of one call of `AlgNode(ι, q, r_q; H)` with sign `σ` and fuel, inside the descent
rooted at `q₀`. -/
structure NC where
  C : PolyCtx
  c₁ : C.Vec
  c₂ : C.Vec
  q₀ : ℕ
  ι : Side
  q : ℕ
  rq : ℕ
  H : List HEntry
  σ : ℤ
  fuel : ℕ

namespace NC

/-- The descent context. -/
def X (n : NC) : DescCtx := ⟨n.C, n.c₁, n.c₂⟩

/-- The start frame of the call. -/
noncomputable def frame (n : NC) : Frame :=
  algFrame n.C n.q₀ n.c₁ n.c₂ n.ι n.q n.rq n.H n.σ n.fuel

/-- The law of the call (capped, on the output word). -/
noncomputable def law (n : NC) (cp : Caps) : Dist (List ℤ) :=
  (n.X.algNodeCap cp n.fuel n.ι n.q n.rq n.H n.σ).map encodeAlgOut

/-- The same call at the child `(ι', q', r', H', σ')` with fuel `fuel`. -/
def child (n : NC) (ι' : Side) (q' rq' : ℕ) (H' : List HEntry) (σ' : ℤ) (fuel : ℕ) : NC :=
  ⟨n.C, n.c₁, n.c₂, n.q₀, ι', q', rq', H', σ', fuel⟩

/-- The registers of `algNodeS` fixed by its prologue (`clear 0; loadCtxS; other := 1 - side`),
and the arrays that stay unchanged. -/
def Load (n : NC) (fr : Frame) : Prop :=
  fr.getSc FP.RN.side = encodeSide n.ι ∧ fr.getSc FP.RN.q = n.q ∧ fr.getSc FP.RN.rq = n.rq ∧
  fr.getSc FP.RN.sig = n.σ ∧ fr.getSc FP.RN.fuel = n.fuel ∧
  fr.getSc FP.RN.N = n.C.P.N ∧ fr.getSc FP.RN.g0 = n.C.g₀ ∧ fr.getSc FP.RN.g1 = n.C.g₁ ∧
  fr.getSc FP.RN.d = n.C.P.d ∧ fr.getSc FP.RN.J = n.C.P.J ∧ fr.getSc FP.RN.M = n.C.P.M ∧
  fr.getSc FP.RN.W = n.C.P.W ∧ fr.getSc FP.RN.B = n.C.P.B ∧ fr.getSc FP.RN.Sk = n.C.P.Sskew ∧
  fr.getSc FP.RN.sh = n.C.P.sqrtHalf ∧
  fr.getSc FP.RN.pcap = ⌈10 ^ 4 * ((n.C.P.L1h : ℝ) + 1) ^ 3⌉₊ ∧
  fr.getSc FP.RN.dcap = ⌈10 * ((n.C.P.L1h : ℝ) + 1) ^ 2⌉₊ ∧
  fr.getSc FP.RN.one = 1 ∧ fr.getSc FP.RN.big = 2 ^ 100 ∧
  fr.getSc FP.RN.other = 1 - encodeSide n.ι ∧
  fr.getAr FP.RN.ctx = FactorProgram.descentInput n.C n.q₀ n.c₁ n.c₂ ∧
  fr.getAr FP.RN.H = FP.histWord n.H ∧ fr.getAr FP.RN.prm = FP.paramWord n.C.P

/-- The registers after the accepted trial `w` of the trial loop (read by `nodeAcceptS`):
the pair, the bucket, `kk = min(j + 2, J)`, the factorizations of `C_ι`, `C_ι′`, and
`1 ≤ C_ι, C_ι′` (so they are factored). -/
def Acc (n : NC) (w : ℤ × ℤ) (fr : Frame) : Prop :=
  n.Load fr ∧ fr.getSc FP.RN.a = w.1 ∧ fr.getSc FP.RN.b = w.2 ∧
  fr.getSc FP.RN.j = n.C.P.bucket n.q ∧
  fr.getSc FP.RN.kk = min (n.C.P.bucket n.q + 2) n.C.P.J ∧
  1 ≤ n.X.fs n.ι w / n.q ∧ 1 ≤ n.X.fs n.ι.other w ∧
  fr.getAr FP.RN.facC = FP.facWord (n.X.fs n.ι w / n.q).toNat ∧
  fr.getAr FP.RN.facC2 = FP.facWord (n.X.fs n.ι.other w).toNat

/-- The loop invariant of the trial loop of `algNodeS`. -/
def LoopInv (n : NC) (cp : Caps) (fr : Frame) : Prop :=
  n.Load fr ∧ fr.getSc FP.RN.T = (cp.Tn n.q 2 : ℕ) ∧ fr.getSc FP.RN.E = n.C.P.Efun n.q ∧
  fr.getSc FP.RN.j = n.C.P.bucket n.q ∧
  fr.getSc FP.RN.kk = min (n.C.P.bucket n.q + 2) n.C.P.J ∧
  0 ≤ fr.getSc FP.RN.k ∧ 0 ≤ fr.getSc FP.RN.g ∧
  (fr.getSc FP.RN.res = 0 ∨ fr.getSc FP.RN.res = 1 ∨ fr.getSc FP.RN.res = 2 ∨
    fr.getSc FP.RN.res = 3) ∧
  (fr.getSc FP.RN.res = 1 → n.Acc (fr.getSc FP.RN.a, fr.getSc FP.RN.b) fr) ∧
  (fr.getSc FP.RN.res = 3 → 1 < fr.getSc FP.RN.g ∧ fr.getSc FP.RN.g < n.C.P.N)

end NC

/-- `QOK` for the child primes: a child prime `p ∈ (B, y(j)]` is `≤ Q₀`. -/
def YcapLe (P : Params) : Prop := ∀ j, P.ycap j ≤ P.Q0

open Classical in
/-- **The leaf facts used by `algNodeS`** (all instances of the leaf specifications of
Sec6/LeafSpecs.lean, `lemma_3_6_2_alg`, `lemma_3_5_1_eval` and `ParamProgs.Good`, for `P =
pp.toParams P.N`, `N` large). -/
structure NodeEnv (pp : ParamProgs) (P : Params) : Prop where
  params : ∃ T0 S0 : ℝ, (FP.stdLib pp).params.DetFr ⟨[(P.N : ℤ)], []⟩ (FP.paramWord P) T0 S0
  nonSkew : ∀ q rq, QOK P q rq → ∃ T0 S0 : ℝ, (FP.stdLib pp).nonSkew.DetFr
    ⟨[(q : ℤ), (rq : ℤ), (P.Sskew : ℤ)], []⟩ [if P.NonSkewed q rq then 1 else 0] T0 S0
  efun : ∀ q rq, QOK P q rq → ∃ T0 S0 : ℝ, pp.Ef.DetFr ⟨[(P.N : ℤ), (q : ℤ)], []⟩
    [(P.Efun q : ℤ)] T0 S0
  ttry : ∀ q rq, QOK P q rq → ∃ T0 S0 : ℝ, (FP.stdLib pp).ttry.DetFr
    ⟨[(P.N : ℤ), (q : ℤ), 1], []⟩ [(((Caps.prog pp P.N).Tn q 2 : ℕ) : ℤ)] T0 S0
  /-- A non-skewed `(q, r_q)` has a nonempty box, and one proposal of `boxProp` is the capped
  uniform draw with success probability `s`. -/
  box : ∀ q rq, QOK P q rq → P.NonSkewed q rq → (P.latBox q rq).Nonempty ∧
    let fr : Frame := ⟨[(q : ℤ), (rq : ℤ), (P.Efun q : ℤ)], []⟩
    (∀ ω, (FP.stdLib pp).boxProp.HaltsFr fr ω) ∧
    (∃ Tq Sq : ℝ≥0∞, Sq ≠ ⊤ ∧ (FP.stdLib pp).boxProp.expTimeFr fr ≤ Tq ∧
      ((FP.stdLib pp).boxProp.worstSpaceFr fr : ℝ≥0∞) ≤ Sq) ∧
    ∀ A : Set (List ℤ), (FP.stdLib pp).boxProp.probFr fr A = ENNReal.ofReal
      (((Dist.timeout (1 - ((FP.stdLib pp).boxProp.probFr fr {o | o ≠ []}).toReal)
        (Dist.uniform (P.latBox q rq))).map
          (fun o => o.elim [] fun w => [w.1, w.2])).prob (· ∈ A))
  formEval : ∀ C : PolyCtx, C.P = P → ∀ (c : C.Vec) (a b : ℤ), ∃ T0 S0 : ℝ,
    (FP.stdLib pp).formEval.DetFr ⟨[], [C.input ++ C.encVec c ++ [a, b]]⟩ [C.f c a b] T0 S0
  aalg : ∀ (g₀ g₁ q rq : ℕ) (w : ℤ × ℤ) (H : List HEntry), QOK P q rq → w ∈ P.latBox q rq →
    let D := DescCtx.ancData q rq H
    (∃ T0 S0 : ℝ, (FP.stdLib pp).aalg.DetFr ⟨[], [FP.aalgIn 0 P.N g₀ g₁ q rq w H]⟩
      [if ∀ t : Fin D.r, 1 ≤ D.Δ t w ∧ D.Δ t w ≤ P.sqrtHalf ∧
          (D.astar t).1 * P.Efun q ≤ P.Mwed * D.Δ t w then 1 else 0] T0 S0) ∧
    (∃ T0 S0 : ℝ, (FP.stdLib pp).aalg.DetFr
      ⟨[], [FP.aalgIn 1 P.N g₀ g₁ q rq w H ++ FP.facsWord D w]⟩
      [if (∀ t : Fin D.r, 1 ≤ D.Δ t w ∧ D.Δ t w ≤ P.sqrtHalf) ∧ w ∈ P.Aalg g₀ g₁ D
        then 1 else 0] T0 S0)
  tuned : ∀ x y k : ℕ, 1 ≤ x → 1 ≤ y → y ≤ P.N → ∃ T0 S0 : ℝ, (FP.stdLib pp).tuned.DetFr
    ⟨[(P.N : ℤ), (x : ℤ), (y : ℤ), (k : ℤ)], []⟩
    [((P.tuned ((x : ℚ) / (y : ℚ)) k).1 : ℤ), ((P.tuned ((x : ℚ) / (y : ℚ)) k).2 : ℤ)] T0 S0
  wt : ∀ (y₁ u₀ : ℕ) (fac : List ℤ), 2 ^ 100 ≤ y₁ → 10 ≤ u₀ → Even fac.length →
    (∀ i, 2 * i < fac.length → (fac.getD (2 * i) 0).toNat.Prime) → 1 ≤ decodeFactored fac →
    ∃ T0 S0 : ℝ, (FP.stdLib pp).wt.DetFr ⟨[(y₁ : ℤ), (u₀ : ℤ)], [fac]⟩
      [(wt y₁ u₀ (decodeFactored fac)).num, (wt y₁ u₀ (decodeFactored fac)).den] T0 S0
  ycap : YcapLe P

/-- The leaf facts hold for large `N`. (Instances of the leaf specifications.) -/
theorem nodeEnv_ev (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    EvParams fun P => P = pp.toParams P.N → NodeEnv pp P := by
  sorry


/-! ### Procedure laws of the helpers `gcd`, `modInv`, `childPrimes` -/

/-- `setOut` of constants and registers. -/
theorem lawEx_setOut_cv (procs : List Stmt) (fr : Frame) (xs : List Expr)
    (hx : ∀ e ∈ xs, (∃ z, e = .const z) ∨ ∃ x, e = .var x) :
    LawEx procs (FP.setOut xs) fr (fun o => o.fr) (Dist.pure (fr.setAr 0 (xs.map (evalE fr)))) := by
  sorry

/-- **Procedure `gcd` (5).** `[a, b] ↦ [gcd(|a|, |b|)]` (Euclid). -/
theorem lawEx_gcdCall (pp : ParamProgs) (fr : Frame) (x y o : ℕ) :
    LawEx (PR pp) (FP.callA FP.Idx.gcd [x, y] o) fr (fun o' => o'.fr)
      (Dist.pure (fr.setAr o [((Int.gcd (fr.getSc x) (fr.getSc y) : ℕ) : ℤ)])) := by
  sorry

/-- **Procedure `modInv` (6).** For `m ≥ 1` and `gcd(a, m) = 1`: `[a, m] ↦ [a⁻¹ mod m]`. -/
theorem lawEx_modInvCall (pp : ParamProgs) (fr : Frame) (x y o : ℕ) (hm : 1 ≤ fr.getSc y)
    (hg : Int.gcd (fr.getSc x) (fr.getSc y) = 1) :
    LawEx (PR pp) (FP.callA FP.Idx.modInv [x, y] o) fr (fun o' => o'.fr)
      (Dist.pure (fr.setAr o
        [((((fr.getSc x : ℤ) : ZMod (fr.getSc y).toNat)⁻¹).val : ℤ)])) := by
  sorry

/-- **Procedure `childPrimes` (12).** `[lo, hi, c]`, array `1` = `facWord n` (`n ≥ 1`), array `0`
empty `↦` the list of `DescCtx.childPrimes n lo hi c`. -/
theorem lawEx_childPrimesCall (pp : ParamProgs) (fr : Frame) (lo hi c arr o : ℕ) (n : ℕ)
    (hn : 1 ≤ n) (hfac : fr.getAr arr = FP.facWord n) (hnil : fr.getAr FP.RN.nil = []) :
    LawEx (PR pp) (.call FP.Idx.childPrimes [lo, hi, c] [FP.RN.nil, arr] [] [o]) fr
      (fun o' => o'.fr)
      (Dist.pure (fr.setAr o
        ((DescCtx.childPrimes (n : ℤ) (fr.getSc lo).toNat (fr.getSc hi).toNat (fr.getSc c)).map
          fun p : ℕ => (p : ℤ)))) := by
  sorry

/-! ### The statements of `algNodeS`, split along its structure -/

open FP FP.RN in
/-- The trial loop of `algNodeS`. -/
def nodeLoopS (L : LibIx) : Stmt :=
  .while (andE (.eq (V res) (C 0)) (.lt (V k) (V T)))
    (.seq (nodeTrialS L) (.assign k (.add (V k) (C 1))))

open FP FP.RN in
/-- What `algNodeS` does after the loop. -/
def nodeFinalS (L : LibIx) : Stmt :=
  .ite (.eq (V res) (C 1)) (nodeAcceptS L)
    (.ite (.eq (V res) (C 3)) (setOut [C 1, V g]) (setOut [C 0]))

open FP FP.RN in
/-- The deterministic setup of the trial loop. -/
def nodeSetupS (L : LibIx) : List Stmt :=
  [bucketS,
    .assign kap (C 1), callA L.ttry [N, q, kap] tmp, .assign T (ix tmp (C 0)),
    callA L.efun [N, q] tmp, .assign E (ix tmp (C 0)),
    .assign kk (.add (V j) (C 2)), when (.lt (V J) (V kk)) (.assign kk (V J)),
    .assign res (C 0), .assign k (C 0)]

open FP FP.RN in
/-- The part of `algNodeS` after the checks. -/
def nodeAfterS (L : LibIx) : Stmt := seqs (nodeSetupS L ++ [nodeLoopS L, nodeFinalS L])

open FP FP.RN in
/-- The part of `algNodeS` after the prologue. -/
def algBodyS (L : LibIx) : Stmt :=
  .ite (.eq (V fuel) (C 0)) (setOut [C 0])
    (seqs [
      callA Idx.gcd [q, N] tmp, .assign g (ix tmp (C 0)),
      .ite (btw (C 1) (V g) (V N)) (setOut [C 1, V g])
      (.ite (.eq (V g) (V N)) (setOut [C 0])
      (seqs [
        nodeChecksS L,
        .ite (notE (V ok)) (setOut [C 0]) (nodeAfterS L)]))])

open FP FP.RN in
theorem algNodeS_eq (L : LibIx) :
    algNodeS L = .seq (.clear 0) (.seq (loadCtxS L)
      (.seq (.assign other (.sub (C 1) (V side))) (algBodyS L))) := rfl

/-! ### Stage lemmas (skeleton) -/

section Stages

variable (pp : ParamProgs)

/-- The prologue (`clear 0; loadCtxS; other := 1 - side`): from the start frame `n.frame`,
deterministically, to a frame with `n.Load` (the leaf `params` gives the parameter word). -/
theorem lawEx_prologue {P : Params} (hE : NodeEnv pp P) (n : NC) (hP : n.C.P = P) :
    ∃ f₁, LawEx (PR pp) (.seq (.clear 0) (.seq (FP.loadCtxS (LIx pp))
      (.assign FP.RN.other (.sub (.const 1) (.var FP.RN.side))))) n.frame (fun o => o.fr)
        (Dist.pure f₁) ∧ n.Load f₁ := by
  sorry

/-- The checks of `AlgNode` (`nodeChecksS`): deterministic, `ok ≠ 0 ↔ nodeChecks` (leaf `nonSkew`
and two loops over the history). Only `ok` and scratch registers change. -/
theorem lawEx_nodeChecks {P : Params} (hE : NodeEnv pp P) (n : NC) (hP : n.C.P = P)
    (hQ : QOK P n.q n.rq) (f : Frame) (hf : n.Load f) :
    ∃ f', LawEx (PR pp) (FP.nodeChecksS (LIx pp)) f (fun o => o.fr) (Dist.pure f') ∧
      n.Load f' ∧ f'.getSc FP.RN.g = f.getSc FP.RN.g ∧
      (f'.getSc FP.RN.ok ≠ 0 ↔ n.X.nodeChecks n.ι n.q n.rq n.H) := by
  sorry

/-- The setup of the trial loop (`nodeSetupS`): the bucket loop (`Params.bucket`), `T = T_try`
(leaf `ttry`), `E = E_q` (leaf `efun`), `kk = min(j + 2, J)`, `res = k = 0`. -/
theorem detRun_setup {P : Params} (hE : NodeEnv pp P) (n : NC) (hP : n.C.P = P)
    (hQ : QOK P n.q n.rq) (f : Frame) (hf : n.Load f) (hg : 0 ≤ f.getSc FP.RN.g) :
    ∃ f', DetRun (PR pp) (nodeSetupS (LIx pp)) f f' ∧
      n.LoopInv (Caps.prog pp P.N) f' ∧ f'.getSc FP.RN.res = 0 ∧ f'.getSc FP.RN.k = 0 := by
  sorry

end Stages

end IntegerFactorization
