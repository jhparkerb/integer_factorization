import IntegerFactorization.Sec6.DescentLawProgBase
import IntegerFactorization.Sec6.DescentLawStage
import IntegerFactorization.Sec6.DescentLawProcs
import IntegerFactorization.Sec6.DescentLawNodeCalls
import IntegerFactorization.Sec6.DescentLawSetup
import IntegerFactorization.Sec6.DescentLawAccept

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

/-- The loop invariant of the trial loop of `algNodeS`. The scalar `r = |H|` is set by
`nodeChecksS` (`r := |H|/4` on the raw word of length `4|H|`) and read by `nodeTrialS` (the bound of
the `Δ′_t` loop and the `aalg` input). -/
def LoopInv (n : NC) (cp : Caps) (fr : Frame) : Prop :=
  n.Load fr ∧ fr.getSc FP.RN.T = (cp.Tn n.q 2 : ℕ) ∧ fr.getSc FP.RN.E = n.C.P.Efun n.q ∧
  fr.getSc FP.RN.j = n.C.P.bucket n.q ∧
  fr.getSc FP.RN.kk = min (n.C.P.bucket n.q + 2) n.C.P.J ∧
  0 ≤ fr.getSc FP.RN.k ∧ 0 ≤ fr.getSc FP.RN.g ∧
  (fr.getSc FP.RN.res = 0 ∨ fr.getSc FP.RN.res = 1 ∨ fr.getSc FP.RN.res = 2 ∨
    fr.getSc FP.RN.res = 3) ∧
  (fr.getSc FP.RN.res = 1 → n.Acc (fr.getSc FP.RN.a, fr.getSc FP.RN.b) fr) ∧
  (fr.getSc FP.RN.res = 3 → 1 < fr.getSc FP.RN.g ∧ fr.getSc FP.RN.g < n.C.P.N) ∧
  fr.getSc FP.RN.r = n.H.length

end NC

/-- `QOK` for the child primes: a child prime `p ∈ (B, y(j)]` is `≤ Q₀`. -/
def YcapLe (P : Params) : Prop := ∀ j, P.ycap j ≤ P.Q0

open Classical in
/-- **The leaf facts used by `algNodeS`** (all instances of the leaf specifications of
Sec6/LeafSpecs.lean, `lemma_3_6_2_alg`, `lemma_3_5_1_eval` and `ParamProgs.Good`, for `P =
pp.toParams P.N`, `N` large). -/
structure NodeEnv (pp : ParamProgs) (P : Params) : Prop where
  /-- `0 < M` (`Params/Cases.lean`, `hMn`): with `a ≥ 1` (from `latBox` and `gcd(a, b) = 1`) this
  gives `1 ≤ x = M·a^d`, the hypothesis of the `tuned` leaf. -/
  M_pos : 0 < P.M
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
  /-- The timeouts of the program's capped draws are probabilities (`caps_prog_good`). -/
  capsRange : (∀ q rq, 0 ≤ (Caps.prog pp P.N).box q rq ∧ (Caps.prog pp P.N).box q rq ≤ 1) ∧
    ∀ den, 0 ≤ (Caps.prog pp P.N).bern den ∧ (Caps.prog pp P.N).bern den ≤ 1

/-- The leaf facts hold for large `N`. (Instances of the leaf specifications; `M_pos` is
`hMn : 0 < P.M` of `Params/Cases.lean`.) -/
theorem nodeEnv_ev (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    EvParams fun P => P = pp.toParams P.N → NodeEnv pp P := by
  sorry


/-! ### Procedure laws of the helpers `gcd`, `modInv`, `childPrimes` -/

theorem evalE_setAr_cv (f : Frame) (a : ℕ) (l : List ℤ) (e : Expr)
    (he : (∃ z, e = .const z) ∨ ∃ x, e = .var x) : evalE (f.setAr a l) e = evalE f e := by
  rcases he with ⟨z, rfl⟩ | ⟨x, rfl⟩ <;> simp [evalE]

theorem lawEx_pushes (procs : List Stmt) :
    ∀ (xs : List Expr), (∀ e ∈ xs, (∃ z, e = .const z) ∨ ∃ x, e = .var x) → xs ≠ [] →
    ∀ f : Frame, ∃ f', LawEx procs (FP.seqs (xs.map (.push 0))) f (fun o => o.fr) (Dist.pure f') ∧
      f'.getAr 0 = f.getAr 0 ++ xs.map (evalE f) := by
  intro xs
  induction xs with
  | nil => intro _ h; exact absurd rfl h
  | cons e rest ih =>
    intro hx _ f
    have hec := hx e (by simp)
    by_cases hr : rest = []
    · subst hr
      exact ⟨_, lawEx_push procs 0 e f, by simp⟩
    · obtain ⟨f', hf', hg⟩ := ih (fun e' he' => hx e' (by simp [he'])) hr
        (f.setAr 0 (f.getAr 0 ++ [evalE f e]))
      refine ⟨f', ?_, ?_⟩
      · have : FP.seqs (List.map (Stmt.push 0) (e :: rest)) =
            .seq (.push 0 e) (FP.seqs (List.map (Stmt.push 0) rest)) := by
          cases rest with
          | nil => exact absurd rfl hr
          | cons r rs => rfl
        rw [this]
        exact lawEx_seq_dl frameProj_fr (lawEx_push procs 0 e f) hf'
      · rw [hg]
        have hmap : rest.map (evalE (f.setAr 0 (f.getAr 0 ++ [evalE f e]))) = rest.map (evalE f) :=
          List.map_congr_left fun e' he' =>
            evalE_setAr_cv f 0 _ e' (hx e' (by simp [he']))
        simp [hmap]

/-- `setOut` of constants and registers. -/
theorem lawEx_setOut_cv (procs : List Stmt) (fr : Frame) (xs : List Expr)
    (hx : ∀ e ∈ xs, (∃ z, e = .const z) ∨ ∃ x, e = .var x) :
    ∃ f', LawEx procs (FP.setOut xs) fr (fun o => o.fr) (Dist.pure f') ∧
      f'.getAr 0 = xs.map (evalE fr) := by
  by_cases h : xs = []
  · subst h
    exact ⟨_, lawEx_seq_dl frameProj_fr (lawEx_clear procs 0 fr)
      (lawEx_skip procs (fr.setAr 0 []) : LawEx procs (FP.seqs []) _ _ _), by simp⟩
  · obtain ⟨f', hf', hg⟩ := lawEx_pushes procs xs hx h (fr.setAr 0 [])
    refine ⟨f', ?_, ?_⟩
    · exact lawEx_seq_dl frameProj_fr (lawEx_clear procs 0 fr) hf'
    · rw [hg]
      have hmap : xs.map (evalE (fr.setAr 0 [])) = xs.map (evalE fr) :=
        List.map_congr_left fun e' he' => evalE_setAr_cv fr 0 _ e' (hx e' he')
      simp [hmap]

/-- **Procedure `gcd` (5).** `[a, b] ↦ [gcd(|a|, |b|)]` (Euclid). -/
theorem lawEx_gcdCall (pp : ParamProgs) (fr : Frame) (x y o : ℕ) :
    LawEx (PR pp) (FP.callA FP.Idx.gcd [x, y] o) fr (fun o' => o'.fr)
      (Dist.pure (fr.setAr o [((Int.gcd (fr.getSc x) (fr.getSc y) : ℕ) : ℤ)])) :=
  gcdCall_law (procs_gcd pp) fr x y o

/-- **Procedure `modInv` (6).** For `m ≥ 1` and `gcd(a, m) = 1`: `[a, m] ↦ [a⁻¹ mod m]`. -/
theorem lawEx_modInvCall (pp : ParamProgs) (fr : Frame) (x y o : ℕ) (hm : 1 ≤ fr.getSc y)
    (hg : Int.gcd (fr.getSc x) (fr.getSc y) = 1) :
    LawEx (PR pp) (FP.callA FP.Idx.modInv [x, y] o) fr (fun o' => o'.fr)
      (Dist.pure (fr.setAr o
        [((((fr.getSc x : ℤ) : ZMod (fr.getSc y).toNat)⁻¹).val : ℤ)])) :=
  modInvCall_law (procs_modInv pp) fr x y o hm hg

/-- **Procedure `childPrimes` (12).** `[lo, hi, c]`, array `1` = `facWord n` (`n ≥ 1`), array `0`
empty `↦` the list of `DescCtx.childPrimes n lo hi c`. -/
theorem lawEx_childPrimesCall (pp : ParamProgs) (fr : Frame) (lo hi c arr o : ℕ) (n : ℕ)
    (hn : 1 ≤ n) (hfac : fr.getAr arr = FP.facWord n) (hnil : fr.getAr FP.RN.nil = []) :
    LawEx (PR pp) (.call FP.Idx.childPrimes [lo, hi, c] [FP.RN.nil, arr] [] [o]) fr
      (fun o' => o'.fr)
      (Dist.pure (fr.setAr o
        ((DescCtx.childPrimes (n : ℤ) (fr.getSc lo).toNat (fr.getSc hi).toNat (fr.getSc c)).map
          fun p : ℕ => (p : ℤ)))) :=
  childPrimesCall_law (procs_childPrimes pp) fr lo hi c arr o n hn hfac hnil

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
theorem prologue_det {P : Params} (hE : NodeEnv pp P) (n : NC) (hP : n.C.P = P)
    (Y : List ℤ) :
    ∃ f₁, DetRun (PR pp) [.clear 0, FP.loadCtxS (LIx pp),
      .assign FP.RN.other (.sub (.const 1) (.var FP.RN.side))] (n.frame.setAr 0 Y) f₁ ∧
      n.Load f₁ := by
  subst hP
  exact prologue_gen pp n.C n.q₀ n.c₁ n.c₂ n.ι n.q n.rq n.H n.σ n.fuel hE.params Y

/-- The checks of `AlgNode` (`nodeChecksS`): deterministic, `ok ≠ 0 ↔ nodeChecks` (leaf `nonSkew`
and two loops over the history). Only `ok` and scratch registers change. -/
theorem lawEx_nodeChecks {P : Params} (hE : NodeEnv pp P) (n : NC) (hP : n.C.P = P)
    (hQ : QOK P n.q n.rq) (f : Frame) (hf : n.Load f) :
    ∃ f', LawEx (PR pp) (FP.nodeChecksS (LIx pp)) f (fun o => o.fr) (Dist.pure f') ∧
      n.Load f' ∧ f'.getSc FP.RN.g = f.getSc FP.RN.g ∧
      (f'.getSc FP.RN.ok ≠ 0 ↔ n.X.nodeChecks n.ι n.q n.rq n.H) ∧
      f'.getSc FP.RN.r = n.H.length := by
  subst hP
  obtain ⟨f', hd, hL, hg, hok, hr⟩ := nodeChecks_gen pp n.C n.q₀ n.c₁ n.c₂ n.ι n.q n.rq n.H n.σ
    n.fuel (hE.nonSkew n.q n.rq hQ) f hf
  exact ⟨f', hd, hL, hg, hok, hr⟩

/-- The setup of the trial loop (`nodeSetupS`): the bucket loop (`Params.bucket`), `T = T_try`
(leaf `ttry`), `E = E_q` (leaf `efun`), `kk = min(j + 2, J)`, `res = k = 0`. -/
theorem detRun_setup {P : Params} (hE : NodeEnv pp P) (n : NC) (hP : n.C.P = P)
    (hQ : QOK P n.q n.rq) (f : Frame) (hf : n.Load f) (hg : 0 ≤ f.getSc FP.RN.g)
    (hr : f.getSc FP.RN.r = n.H.length) :
    ∃ f', DetRun (PR pp) (nodeSetupS (LIx pp)) f f' ∧
      n.LoopInv (Caps.prog pp P.N) f' ∧ f'.getSc FP.RN.res = 0 ∧ f'.getSc FP.RN.k = 0 := by
  subst hP
  obtain ⟨f', hd, hL, hT', hE', hj, hkk, hres, hk, hg', hr'⟩ := setup_gen pp n.C n.q₀ n.c₁ n.c₂ n.ι
    n.q n.rq n.H n.σ n.fuel ((Caps.prog pp n.C.P.N).Tn n.q 2) (n.C.P.Efun n.q)
    (hE.ttry n.q n.rq hQ) (hE.efun n.q n.rq hQ) f hf
  refine ⟨f', hd, ⟨hL, hT', hE', hj, ?_, ?_, ?_, Or.inl hres, ?_, ?_, ?_⟩, hres, hk⟩
  · rw [hkk]
  · rw [hk]
  · rw [hg']; exact hg
  · intro h; rw [hres] at h; exact absurd h (by decide)
  · intro h; rw [hres] at h; exact absurd h (by decide)
  · rw [hr']; exact hr

end Stages

/-! ### The trial loop, the accepting branch, and the induction -/

/-- The view of a frame of the trial loop: the counter and the outcome. -/
def lsView (f : Frame) : LS :=
  ((f.getSc FP.RN.k).toNat,
    if f.getSc FP.RN.res = 0 then none
    else if f.getSc FP.RN.res = 1 then some (.ok (f.getSc FP.RN.a, f.getSc FP.RN.b))
    else if f.getSc FP.RN.res = 3 then some (.split (f.getSc FP.RN.g).toNat)
    else some .fail)

/-- The call `n` is realized by `algNodeS`: the strong (finite-space, `Stage`) form of the
program law. The start frame has an arbitrary array `0` (the callee frame of a `call` carries the
caller's `nil` array there; `algNodeS` starts with `clear 0`). -/
def NodeStage (pp : ParamProgs) (n : NC) : Prop :=
  ∀ Y : List ℤ, Stage (PR pp) ((PR pp).getD FP.Idx.algNode .skip) (n.frame.setAr 0 Y)
    (fun _ => True) (fun f => f.getAr 0) (n.law (Caps.prog pp n.C.P.N))

section Stages2

variable (pp : ParamProgs)

/-- **One trial of the trial loop** (`nodeTrialS; k := k + 1`) realizes `nodeTrialCap`:
`drawS` (the capped draw: `Dist.timeout` of the uniform law on the box, by the leaf `boxProp`),
`gcd`, `formEval`, `aalg` (modes 0 and 1), the `Δ′_t` factorizations (`factorPos`, by `hF`: the
arguments are `≤ ⌊½√N⌋` by the mode-0 check, resp. `1 ≤ C_ι, C_ι′ ≤ ⌊½√N⌋`), `tuned`, `wt`, and
`bern` (`bernP_lawSpec`, matched to `coin`). Only the trial registers change; `LoopInv` is
preserved, `res = 1` establishes `Acc`. -/
theorem stage_trialBody {P : Params} (hE : NodeEnv pp P)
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
  sorry

/-- **The accepting branch** (`nodeAcceptS`): after the accepted trial `w`, the children loop
realizes `algAcceptG`, with the recursive calls of `algNodeS` by the induction hypothesis `IH`
(the same data at the children, fuel `fuel`): `childPrimesS` (twice), the copy loops of `H`, the
gate `childCallS` (`gcd`, `modInv`) and the recursive `call`. -/
theorem stage_accept {P : Params} (hE : NodeEnv pp P) (hpp : P = pp.toParams P.N)
    (n : NC) (hP : n.C.P = P) (fuel : ℕ) (hn : n.fuel = fuel + 1) (hQ : QOK P n.q n.rq)
    (IH : ∀ ι' q' rq' H' σ', QOK P q' rq' → NodeStage pp (n.child ι' q' rq' H' σ' fuel))
    (w : ℤ × ℤ) (f : Frame) (hf : n.Acc w f) :
    Stage (PR pp) (FP.nodeAcceptS (LIx pp)) f (fun _ => True) (fun f => f.getAr 0)
      ((n.X.algAcceptG (n.X.algNodeCap (Caps.prog pp P.N) fuel) n.ι n.q (P.bucket n.q) n.H n.σ
        w).map encodeAlgOut) := by
  obtain ⟨C, c₁, c₂, q₀, ι, q, rq, H, σ, nf⟩ := n
  simp only at hn hP
  subst hn
  subst hP
  have hrecV := (NC.X ⟨C, c₁, c₂, q₀, ι, q, rq, H, σ, fuel + 1⟩).valid_algNodeCap _
    hE.capsRange.1 hE.capsRange.2 fuel
  refine accept_stage pp ⟨C, c₁, c₂⟩ q₀ ι q rq H σ fuel w (Caps.prog pp C.P.N)
    (fun c a b => hE.formEval C rfl c a b) hE.ycap (procs_childPrimes pp) (procs_gcd pp)
    (procs_modInv pp) hrecV ?_ f hf
  intro ι' q' rq' H'' σ' hq Y
  have := IH ι' q' rq' H'' σ' hq
  unfold NodeStage at this
  exact this Y



theorem lsView_snd_none (f : Frame) : (lsView f).2 = none ↔ f.getSc FP.RN.res = 0 := by
  unfold lsView
  split_ifs <;> simp_all

theorem evalE_loopGuard (f : Frame) :
    evalE f (FP.andE (.eq (.var FP.RN.res) (.const 0)) (.lt (.var FP.RN.k) (.var FP.RN.T))) ≠ 0 ↔
      f.getSc FP.RN.res = 0 ∧ f.getSc FP.RN.k < f.getSc FP.RN.T := by
  simp only [FP.andE, evalE]
  by_cases h1 : f.getSc FP.RN.res = 0 <;> by_cases h2 : f.getSc FP.RN.k < f.getSc FP.RN.T <;>
    simp [h1, h2]

/-- **The trial loop** realizes the bounded iterate of the one-trial law (`while_ind` on the
variant `T - k`). -/
theorem stage_trialLoop {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (n : NC) (hP : n.C.P = P) (hQ : QOK P n.q n.rq) (hchk : n.X.nodeChecks n.ι n.q n.rq n.H)
    (f : Frame) (hf : n.LoopInv (Caps.prog pp P.N) f) (hres : f.getSc FP.RN.res = 0)
    (hk : f.getSc FP.RN.k = 0) :
    Stage (PR pp) (nodeLoopS (LIx pp)) f (n.LoopInv (Caps.prog pp P.N)) lsView
      (Dist.iter (lsStep (n.X.nodeTrialCap (Caps.prog pp P.N) n.ι (P.bucket n.q) n.q n.rq n.H))
        (lsCont ((Caps.prog pp P.N).Tn n.q 2)) ((Caps.prog pp P.N).Tn n.q 2) (lsView f)) := by
  classical
  set cp := Caps.prog pp P.N with hcp
  set tr := n.X.nodeTrialCap cp n.ι (P.bucket n.q) n.q n.rq n.H with htr
  set Tn := cp.Tn n.q 2 with hTn
  let J : Frame → Prop := fun f' => n.LoopInv cp f' ∧ f'.getSc FP.RN.k ≤ f'.getSc FP.RN.T
  have hTreg : ∀ f', n.LoopInv cp f' → f'.getSc FP.RN.T = (Tn : ℤ) := fun f' h => h.2.1
  have hguard : ∀ f', J f' → (evalE f' (FP.andE (.eq (.var FP.RN.res) (.const 0))
      (.lt (.var FP.RN.k) (.var FP.RN.T))) ≠ 0 ↔ lsCont Tn (lsView f')) := by
    rintro f' ⟨hl, -⟩
    have hT' := hTreg f' hl
    have hk0 : 0 ≤ f'.getSc FP.RN.k := hl.2.2.2.2.2.1
    rw [evalE_loopGuard]
    simp only [lsCont, lsView_snd_none, hT']
    show _ ↔ _ ∧ (f'.getSc FP.RN.k).toNat < Tn
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hvalid : ∀ s, lsCont Tn s → (lsStep tr s).Valid := by
    rintro ⟨k', o⟩ ⟨ho, hlt⟩
    simp only at ho hlt
    subst ho
    have hkf : f.getSc FP.RN.k < f.getSc FP.RN.T := by
      rw [hTreg f hf, hk]; exact_mod_cast (by omega : 0 < Tn)
    obtain ⟨d, -, -, hv, -⟩ := stage_trialBody pp hE hF hpp n hP hQ hchk f hf hres hkf
    have hlv : lsView f = (0, none) := by simp [lsView, hres, hk]
    rw [hlv] at hv
    simp only [lsStep] at hv ⊢
    exact Dist.valid_map _ (Dist.valid_of_valid_map hv)
  have hμ0 : ∀ f', J f' → (f'.getSc FP.RN.T).toNat - (f'.getSc FP.RN.k).toNat = 0 →
      evalE f' (FP.andE (.eq (.var FP.RN.res) (.const 0))
        (.lt (.var FP.RN.k) (.var FP.RN.T))) = 0 := by
    intro f' hJ' h0
    by_contra hne
    have := ((evalE_loopGuard f').1 hne).2
    have hk0 : 0 ≤ f'.getSc FP.RN.k := hJ'.1.2.2.2.2.2.1
    omega
  have hbody : ∀ f', J f' → evalE f' (FP.andE (.eq (.var FP.RN.res) (.const 0))
        (.lt (.var FP.RN.k) (.var FP.RN.T))) ≠ 0 →
      Stage (PR pp) (.seq (FP.nodeTrialS (LIx pp))
          (.assign FP.RN.k (.add (.var FP.RN.k) (.const 1)))) f'
        (fun f'' => J f'' ∧ (f''.getSc FP.RN.T).toNat - (f''.getSc FP.RN.k).toNat <
          (f'.getSc FP.RN.T).toNat - (f'.getSc FP.RN.k).toNat) lsView (lsStep tr (lsView f')) := by
    intro f' hJ' hne
    obtain ⟨hres', hlt⟩ := (evalE_loopGuard f').1 hne
    have hl := hJ'.1
    have hT' := hTreg f' hl
    have hk0 : 0 ≤ f'.getSc FP.RN.k := hl.2.2.2.2.2.1
    refine (stage_trialBody pp hE hF hpp n hP hQ hchk f' hl hres' hlt).mono ?_
    rintro f'' ⟨hl'', hk''⟩
    have hT'' := hTreg f'' hl''
    refine ⟨⟨hl'', ?_⟩, ?_⟩
    · rw [hT'', hk'']; rw [hT'] at hlt; omega
    · rw [hT'', hk'', hT']; rw [hT'] at hlt; omega
  have hmain := Stage.while_ind (procs := PR pp) (c := FP.andE (.eq (.var FP.RN.res) (.const 0))
      (.lt (.var FP.RN.k) (.var FP.RN.T)))
    (body := .seq (FP.nodeTrialS (LIx pp)) (.assign FP.RN.k (.add (.var FP.RN.k) (.const 1))))
    (J := J) (view := lsView) (fun f' => (f'.getSc FP.RN.T).toNat - (f'.getSc FP.RN.k).toNat)
    (lsStep tr) (lsCont Tn) hvalid hguard hμ0 hbody Tn f
    ⟨hf, by rw [hTreg f hf, hk]; omega⟩ (by rw [hTreg f hf, hk]; simp)
  exact hmain.mono fun f' h => h.1


/-- The law after the trial loop, as a function of the loop's outcome. -/
noncomputable def finK (n : NC) (cp : Caps) (fuel : ℕ) : DOut (ℤ × ℤ) → Dist (List ℤ)
  | .fail => Dist.pure [0]
  | .split g => Dist.pure [1, (g : ℤ)]
  | .ok w => (n.X.algAcceptG (n.X.algNodeCap cp fuel) n.ι n.q (n.C.P.bucket n.q) n.H n.σ w).map
      encodeAlgOut

@[simp] theorem NC.X_C (n : NC) : n.X.C = n.C := rfl

theorem NC.law_zero (n : NC) (cp : Caps) (hn : n.fuel = 0) : n.law cp = Dist.pure [0] := by
  simp [NC.law, hn, DescCtx.algNodeCap, encodeAlgOut]

theorem NC.law_split (n : NC) (cp : Caps) (fuel : ℕ) (hn : n.fuel = fuel + 1)
    (h : 1 < Nat.gcd n.q n.C.P.N ∧ Nat.gcd n.q n.C.P.N < n.C.P.N) :
    n.law cp = Dist.pure [1, ((Nat.gcd n.q n.C.P.N : ℕ) : ℤ)] := by
  simp [NC.law, hn, DescCtx.algNodeCap, encodeAlgOut, NC.X, h]

theorem NC.law_failN (n : NC) (cp : Caps) (fuel : ℕ) (hn : n.fuel = fuel + 1)
    (h : Nat.gcd n.q n.C.P.N = n.C.P.N) : n.law cp = Dist.pure [0] := by
  have h' : ¬ (1 < Nat.gcd n.q n.C.P.N ∧ Nat.gcd n.q n.C.P.N < n.C.P.N) := fun hh => by omega
  simp [NC.law, hn, DescCtx.algNodeCap, encodeAlgOut, NC.X, h, h']

theorem NC.law_failChk (n : NC) (cp : Caps) (fuel : ℕ) (hn : n.fuel = fuel + 1)
    (h : ¬ (1 < Nat.gcd n.q n.C.P.N ∧ Nat.gcd n.q n.C.P.N < n.C.P.N))
    (h' : Nat.gcd n.q n.C.P.N ≠ n.C.P.N) (hc : ¬ n.X.nodeChecks n.ι n.q n.rq n.H) :
    n.law cp = Dist.pure [0] := by
  simp [NC.law, hn, DescCtx.algNodeCap, encodeAlgOut, h, h', hc]

theorem NC.law_main (n : NC) (cp : Caps) (fuel : ℕ) (hn : n.fuel = fuel + 1)
    (h : ¬ (1 < Nat.gcd n.q n.C.P.N ∧ Nat.gcd n.q n.C.P.N < n.C.P.N))
    (h' : Nat.gcd n.q n.C.P.N ≠ n.C.P.N) (hc : n.X.nodeChecks n.ι n.q n.rq n.H) :
    n.law cp = (trialLoop (cp.Tn n.q 2)
      (n.X.nodeTrialCap cp n.ι (n.C.P.bucket n.q) n.q n.rq n.H)).bind (finK n cp fuel) := by
  simp only [NC.law, hn, DescCtx.algNodeCap, NC.X_C, h, h', hc, if_true, not_true_eq_false,
    if_false, ite_false]
  unfold DOut.bindD
  rw [Dist.map_bind]
  congr 1
  funext o
  cases o <;> rfl

/-- The scalar registers of `NC.Load`. -/
def loadScs : List ℕ := [FP.RN.side, FP.RN.q, FP.RN.rq, FP.RN.sig, FP.RN.fuel, FP.RN.N, FP.RN.g0,
  FP.RN.g1, FP.RN.d, FP.RN.J, FP.RN.M, FP.RN.W, FP.RN.B, FP.RN.Sk, FP.RN.sh, FP.RN.pcap, FP.RN.dcap,
  FP.RN.one, FP.RN.big, FP.RN.other]

/-- The array registers of `NC.Load`. -/
def arrs : List ℕ := [FP.RN.ctx, FP.RN.H, FP.RN.prm]

theorem NC.Load_setSc {n : NC} {f : Frame} {x : ℕ} (v : ℤ) (hx : x ∉ loadScs)
    (h : n.Load f) : n.Load (f.setSc x v) := by
  have hx' : ∀ y ∈ loadScs, y ≠ x := fun y hy hyx => hx (hyx ▸ hy)
  have key : ∀ y, y ∈ loadScs → (f.setSc x v).getSc y = f.getSc y := fun y hy => by
    rw [Frame.getSc_setSc, if_neg (hx' y hy)]
  unfold NC.Load at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23⟩ := h
  exact ⟨(by rw [key _ (by simp [loadScs])]; exact h1),
    (by rw [key _ (by simp [loadScs])]; exact h2), (by rw [key _ (by simp [loadScs])]; exact h3),
    (by rw [key _ (by simp [loadScs])]; exact h4), (by rw [key _ (by simp [loadScs])]; exact h5),
    (by rw [key _ (by simp [loadScs])]; exact h6), (by rw [key _ (by simp [loadScs])]; exact h7),
    (by rw [key _ (by simp [loadScs])]; exact h8), (by rw [key _ (by simp [loadScs])]; exact h9),
    (by rw [key _ (by simp [loadScs])]; exact h10), (by rw [key _ (by simp [loadScs])]; exact h11),
    (by rw [key _ (by simp [loadScs])]; exact h12), (by rw [key _ (by simp [loadScs])]; exact h13),
    (by rw [key _ (by simp [loadScs])]; exact h14), (by rw [key _ (by simp [loadScs])]; exact h15),
    (by rw [key _ (by simp [loadScs])]; exact h16), (by rw [key _ (by simp [loadScs])]; exact h17),
    (by rw [key _ (by simp [loadScs])]; exact h18), (by rw [key _ (by simp [loadScs])]; exact h19),
    (by rw [key _ (by simp [loadScs])]; exact h20), (by simpa using h21), (by simpa using h22),
    (by simpa using h23)⟩

theorem NC.Load_setAr {n : NC} {f : Frame} {a : ℕ} (l : List ℤ) (ha : a ∉ arrs)
    (h : n.Load f) : n.Load (f.setAr a l) := by
  have ha' : ∀ y ∈ arrs, y ≠ a := fun y hy hya => ha (hya ▸ hy)
  have key : ∀ y, y ∈ arrs → (f.setAr a l).getAr y = f.getAr y := fun y hy => by
    rw [Frame.getAr_setAr, if_neg (ha' y hy)]
  unfold NC.Load at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23⟩ := h
  exact ⟨(by simpa using h1), (by simpa using h2), (by simpa using h3), (by simpa using h4),
    (by simpa using h5), (by simpa using h6), (by simpa using h7), (by simpa using h8),
    (by simpa using h9), (by simpa using h10), (by simpa using h11), (by simpa using h12),
    (by simpa using h13), (by simpa using h14), (by simpa using h15), (by simpa using h16),
    (by simpa using h17), (by simpa using h18), (by simpa using h19), (by simpa using h20),
    (by rw [key _ (by simp [arrs])]; exact h21), (by rw [key _ (by simp [arrs])]; exact h22),
    (by rw [key _ (by simp [arrs])]; exact h23)⟩

/-- `setOut` of constants and registers: a `Stage` with the law `pure`. -/
theorem stage_setOut (pp : ParamProgs) (f : Frame) (xs : List Expr)
    (hx : ∀ e ∈ xs, (∃ z, e = .const z) ∨ ∃ x, e = .var x) :
    Stage (PR pp) (FP.setOut xs) f (fun _ => True) (fun f => f.getAr 0)
      (Dist.pure (xs.map (evalE f))) := by
  obtain ⟨f', hf', hg⟩ := lawEx_setOut_cv (PR pp) f xs hx
  have := Stage.det (procs := PR pp) (J := fun _ => True) (fun f => f.getAr 0) hf' trivial
  rwa [hg] at this

theorem valid_finK (pp : ParamProgs) {P : Params} (hE : NodeEnv pp P) (n : NC)
    (hP : n.C.P = P) (fuel : ℕ) :
    ∀ o, (finK n (Caps.prog pp P.N) fuel o).Valid := by
  subst hP
  intro o
  cases o with
  | fail => exact Dist.valid_pure _
  | split g => exact Dist.valid_pure _
  | ok w =>
    exact Dist.valid_map _ (n.X.valid_algAcceptG
      (n.X.valid_algNodeCap _ hE.capsRange.1 hE.capsRange.2 fuel) _ _ _ _ _ _)

/-- **After the loop** (`nodeFinalS`): `nodeAcceptS` on acceptance, `[1, g]` on a split, `[0]`. -/
theorem stage_final {P : Params} (hE : NodeEnv pp P) (hpp : P = pp.toParams P.N)
    (n : NC) (hP : n.C.P = P) (fuel : ℕ) (hn : n.fuel = fuel + 1) (hQ : QOK P n.q n.rq)
    (IH : ∀ ι' q' rq' H' σ', QOK P q' rq' → NodeStage pp (n.child ι' q' rq' H' σ' fuel))
    (f : Frame) (hf : n.LoopInv (Caps.prog pp P.N) f) :
    Stage (PR pp) (nodeFinalS (LIx pp)) f (fun _ => True) (fun f => f.getAr 0)
      (finK n (Caps.prog pp P.N) fuel (lsOut (lsView f))) := by
  subst hP
  obtain ⟨hl, hT, hEr, hj, hkk, hk0, hg0, hres, hacc, hspl⟩ := hf
  unfold nodeFinalS
  refine Stage.ite ?_
  rcases hres with h0 | h1 | h2 | h3
  · have hc1 : ¬ evalE f (.eq (.var FP.RN.res) (.const 1)) ≠ 0 := by simp [evalE, h0]
    have hc3 : ¬ evalE f (.eq (.var FP.RN.res) (.const 3)) ≠ 0 := by simp [evalE, h0]
    rw [ite_eq_right hc1]
    refine Stage.ite ?_
    rw [ite_eq_right hc3]
    have hlo : lsOut (lsView f) = .fail := by simp [lsOut, lsView, h0]
    rw [hlo]
    have := stage_setOut pp f [.const 0] (by simp)
    simpa [evalE, finK] using this
  · have hc1 : evalE f (.eq (.var FP.RN.res) (.const 1)) ≠ 0 := by simp [evalE, h1]
    rw [ite_eq_left hc1]
    have hlo : lsOut (lsView f) = .ok (f.getSc FP.RN.a, f.getSc FP.RN.b) := by
      simp [lsOut, lsView, h1]
    rw [hlo]
    exact stage_accept pp hE hpp n rfl fuel hn hQ IH _ f (hacc h1)
  · have hc1 : ¬ evalE f (.eq (.var FP.RN.res) (.const 1)) ≠ 0 := by simp [evalE, h2]
    have hc3 : ¬ evalE f (.eq (.var FP.RN.res) (.const 3)) ≠ 0 := by simp [evalE, h2]
    rw [ite_eq_right hc1]
    refine Stage.ite ?_
    rw [ite_eq_right hc3]
    have hlo : lsOut (lsView f) = .fail := by simp [lsOut, lsView, h2]
    rw [hlo]
    have := stage_setOut pp f [.const 0] (by simp)
    simpa [evalE, finK] using this
  · have hc1 : ¬ evalE f (.eq (.var FP.RN.res) (.const 1)) ≠ 0 := by simp [evalE, h3]
    have hc3 : evalE f (.eq (.var FP.RN.res) (.const 3)) ≠ 0 := by simp [evalE, h3]
    rw [ite_eq_right hc1]
    refine Stage.ite ?_
    rw [ite_eq_left hc3]
    have hlo : lsOut (lsView f) = .split (f.getSc FP.RN.g).toNat := by
      simp [lsOut, lsView, h3]
    rw [hlo]
    have := stage_setOut pp f [.const 1, .var FP.RN.g] (by simp)
    simpa [evalE, finK, Int.toNat_of_nonneg hg0] using this

/-- **Everything after the checks** (`nodeAfterS`): setup, loop, final. -/
theorem stage_after {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (n : NC) (hP : n.C.P = P) (fuel : ℕ) (hn : n.fuel = fuel + 1) (hQ : QOK P n.q n.rq)
    (hchk : n.X.nodeChecks n.ι n.q n.rq n.H)
    (IH : ∀ ι' q' rq' H' σ', QOK P q' rq' → NodeStage pp (n.child ι' q' rq' H' σ' fuel))
    (f : Frame) (hf : n.Load f) (hg : 0 ≤ f.getSc FP.RN.g)
    (hr : f.getSc FP.RN.r = n.H.length) :
    Stage (PR pp) (nodeAfterS (LIx pp)) f (fun _ => True) (fun f => f.getAr 0)
      ((trialLoop ((Caps.prog pp P.N).Tn n.q 2)
        (n.X.nodeTrialCap (Caps.prog pp P.N) n.ι (P.bucket n.q) n.q n.rq n.H)).bind
        (finK n (Caps.prog pp P.N) fuel)) := by
  obtain ⟨f', hdet, hl', hres, hk⟩ := detRun_setup pp hE n hP hQ f hf hg hr
  have hloop := stage_trialLoop pp hE hF hpp n hP hQ hchk f' hl' hres hk
  have hseq := Stage.seq (K := fun s => finK n (Caps.prog pp P.N) fuel (lsOut s))
    (fun s => valid_finK pp hE n hP fuel _) hloop
    (fun f'' hf'' => stage_final pp hE hpp n hP fuel hn hQ IH f'' hf'')
  have hfull := Stage.seqs_det [nodeLoopS (LIx pp), nodeFinalS (LIx pp)] (by simp)
    (nodeSetupS (LIx pp)) hdet hseq
  unfold nodeAfterS
  refine hfull.congr ?_ ?_
  · subst hP
    refine Dist.valid_bind ?_ fun a _ => valid_finK pp hE n rfl fuel a
    exact valid_trialLoop _ (n.X.valid_nodeTrialCap _ hE.capsRange.1 hE.capsRange.2 _ _ _ _ _)
  · intro φ
    have hk' : f'.getSc FP.RN.k = 0 := hk
    have hlv : lsView f' = (0, none) := by simp [lsView, hres, hk]
    have := trialLoop_eq_iter (n.X.nodeTrialCap (Caps.prog pp P.N) n.ι (P.bucket n.q) n.q n.rq n.H)
      ((Caps.prog pp P.N).Tn n.q 2) ((Caps.prog pp P.N).Tn n.q 2) 0 (by simp)
    rw [hlv]
    rw [Dist.expect_bind, Dist.expect_bind]
    have h2 := this (fun o => (finK n (Caps.prog pp P.N) fuel o).expect φ)
    rw [Dist.expect_map] at h2
    exact h2

theorem evalE_btw1 (f : Frame) (x y : ℕ) :
    evalE f (FP.btw (.const 1) (.var x) (.var y)) ≠ 0 ↔ 1 < f.getSc x ∧ f.getSc x < f.getSc y := by
  simp only [FP.btw, FP.andE, evalE]
  by_cases h1 : 1 < f.getSc x <;> by_cases h2 : f.getSc x < f.getSc y <;> simp [h1, h2]

theorem evalE_eqv (f : Frame) (x y : ℕ) :
    evalE f (.eq (.var x) (.var y)) ≠ 0 ↔ f.getSc x = f.getSc y := by
  simp only [evalE]
  by_cases h : f.getSc x = f.getSc y <;> simp [h]

/-- **The body of `algNodeS` at fuel `0`.** -/
theorem stage_core_zero {P : Params} (n : NC) (hn : n.fuel = 0) (f : Frame) (hf : n.Load f) :
    Stage (PR pp) (algBodyS (LIx pp)) f (fun _ => True) (fun f => f.getAr 0)
      (n.law (Caps.prog pp P.N)) := by
  have hfuel : f.getSc FP.RN.fuel = 0 := by rw [hf.2.2.2.2.1, hn]; rfl
  unfold algBodyS
  refine Stage.ite ?_
  have hc : evalE f (.eq (.var FP.RN.fuel) (.const 0)) ≠ 0 := by simp [evalE, hfuel]
  rw [ite_eq_left hc, NC.law_zero n _ hn]
  have := stage_setOut pp f [.const 0] (by simp)
  simpa [evalE] using this

theorem evalE_notE (f : Frame) (x : ℕ) :
    evalE f (FP.notE (.var x)) ≠ 0 ↔ f.getSc x = 0 := by
  simp only [FP.notE, evalE]
  by_cases h : f.getSc x = 0 <;> simp [h]

/-- **The body of `algNodeS` at fuel `fuel + 1`.** -/
theorem stage_core_succ {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (n : NC) (hP : n.C.P = P) (fuel : ℕ) (hn : n.fuel = fuel + 1) (hQ : QOK P n.q n.rq)
    (IH : ∀ ι' q' rq' H' σ', QOK P q' rq' → NodeStage pp (n.child ι' q' rq' H' σ' fuel))
    (f : Frame) (hf : n.Load f) :
    Stage (PR pp) (algBodyS (LIx pp)) f (fun _ => True) (fun f => f.getAr 0)
      (n.law (Caps.prog pp P.N)) := by
  subst hP
  have hfuel : f.getSc FP.RN.fuel = ((fuel + 1 : ℕ) : ℤ) := by rw [hf.2.2.2.2.1, hn]
  have hqf : f.getSc FP.RN.q = (n.q : ℤ) := hf.2.1
  have hNf : f.getSc FP.RN.N = (n.C.P.N : ℤ) := hf.2.2.2.2.2.1
  unfold algBodyS
  refine Stage.ite ?_
  have hc : ¬ (evalE f (.eq (.var FP.RN.fuel) (.const 0)) ≠ 0) := by
    simp [evalE, hfuel]; omega
  rw [ite_eq_right hc]
  refine Stage.seq_det (lawEx_gcdCall pp f FP.RN.q FP.RN.N FP.RN.tmp) ?_
  refine Stage.seq_det (lawEx_assign (PR pp) FP.RN.g (FP.ix FP.RN.tmp (.const 0)) _) ?_
  set f₁ := f.setAr FP.RN.tmp [((Int.gcd (f.getSc FP.RN.q) (f.getSc FP.RN.N) : ℕ) : ℤ)] with hf₁
  set f₂ := f₁.setSc FP.RN.g (evalE f₁ (FP.ix FP.RN.tmp (.const 0))) with hf₂
  have hgcd : Int.gcd (f.getSc FP.RN.q) (f.getSc FP.RN.N) = Nat.gcd n.q n.C.P.N := by
    rw [hqf, hNf]; exact Int.gcd_natCast_natCast _ _
  have hg2 : f₂.getSc FP.RN.g = ((Nat.gcd n.q n.C.P.N : ℕ) : ℤ) := by
    simp [hf₂, hf₁, evalE, hgcd]
  have hN2 : f₂.getSc FP.RN.N = (n.C.P.N : ℤ) := by
    have : FP.RN.N ≠ FP.RN.g := by decide
    simp [hf₂, hf₁, this, hNf]
  have hl2 : n.Load f₂ :=
    NC.Load_setSc _ (by decide) (NC.Load_setAr _ (by decide) hf)
  have hbt : evalE f₂ (FP.btw (.const 1) (.var FP.RN.g) (.var FP.RN.N)) ≠ 0 ↔
      1 < Nat.gcd n.q n.C.P.N ∧ Nat.gcd n.q n.C.P.N < n.C.P.N := by
    rw [evalE_btw1, hg2, hN2]
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  refine Stage.ite ?_
  by_cases h1 : 1 < Nat.gcd n.q n.C.P.N ∧ Nat.gcd n.q n.C.P.N < n.C.P.N
  · rw [ite_eq_left (hbt.2 h1), NC.law_split n _ fuel hn h1]
    have := stage_setOut pp f₂ [.const 1, .var FP.RN.g] (by simp)
    simpa [evalE, hg2] using this
  rw [ite_eq_right (fun h => h1 (hbt.1 h))]
  refine Stage.ite ?_
  have hb2 : evalE f₂ (.eq (.var FP.RN.g) (.var FP.RN.N)) ≠ 0 ↔ Nat.gcd n.q n.C.P.N = n.C.P.N := by
    rw [evalE_eqv, hg2, hN2]
    constructor <;> intro h <;> exact_mod_cast h
  by_cases h2 : Nat.gcd n.q n.C.P.N = n.C.P.N
  · rw [ite_eq_left (hb2.2 h2), NC.law_failN n _ fuel hn h2]
    have := stage_setOut pp f₂ [.const 0] (by simp)
    simpa [evalE] using this
  rw [ite_eq_right (fun h => h2 (hb2.1 h))]
  obtain ⟨f₃, hdet3, hl3, hg3, hok3, hr3⟩ := lawEx_nodeChecks pp hE n rfl hQ f₂ hl2
  refine Stage.seq_det hdet3 ?_
  refine Stage.ite ?_
  have hg3' : 0 ≤ f₃.getSc FP.RN.g := by rw [hg3, hg2]; positivity
  by_cases hchk : n.X.nodeChecks n.ι n.q n.rq n.H
  · have hne : ¬ (evalE f₃ (FP.notE (.var FP.RN.ok)) ≠ 0) := fun h =>
      (hok3.2 hchk) ((evalE_notE f₃ _).1 h)
    rw [ite_eq_right hne, NC.law_main n _ fuel hn h1 h2 hchk]
    exact stage_after pp hE hF hpp n rfl fuel hn hQ hchk IH f₃ hl3 hg3' hr3
  · have hok : evalE f₃ (FP.notE (.var FP.RN.ok)) ≠ 0 := by
      rw [evalE_notE]; by_contra h; exact hchk (hok3.1 h)
    rw [ite_eq_left hok, NC.law_failChk n _ fuel hn h1 h2 hchk]
    have := stage_setOut pp f₃ [.const 0] (by simp)
    simpa [evalE] using this

/-- **The program law of `AlgNode`, by induction on the fuel** (strong form). -/
theorem nodeStage_all {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N) :
    ∀ (fuel : ℕ) (n : NC), n.fuel = fuel → n.C.P = P → QOK P n.q n.rq → NodeStage pp n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn hP hQ
    unfold NodeStage
    intro Y
    obtain ⟨f₁, hdet, hl⟩ := prologue_det pp hE n hP Y
    have hcore := stage_core_zero pp (P := P) n hn f₁ hl
    subst hP
    rw [procs_algNode, algNodeS_eq]
    exact Stage.seqs_det [algBodyS (LIx pp)] (by simp) _ hdet hcore
  | succ fuel ih =>
    intro n hn hP hQ
    have hcore0 := stage_core_succ pp hE hF hpp n hP fuel hn hQ
      (fun ι' q' rq' H' σ' hQ' => ih _ rfl hP hQ')
    unfold NodeStage
    intro Y
    obtain ⟨f₁, hdet, hl⟩ := prologue_det pp hE n hP Y
    have hcore := hcore0 f₁ hl
    subst hP
    rw [procs_algNode, algNodeS_eq]
    exact Stage.seqs_det [algBodyS (LIx pp)] (by simp) _ hdet hcore

end Stages2

end IntegerFactorization
