import IntegerFactorization.Sec6.DescentLawProgBase
import IntegerFactorization.Sec6.DescentLawStage
import IntegerFactorization.Sec6.DescentLawProcs
import IntegerFactorization.Sec6.DescentLawNodeCalls
import IntegerFactorization.Sec6.DescentLawSetup
import IntegerFactorization.Sec6.DescentLawAccept

/-!
# `AlgNode`: data of a call, the loop invariant, the leaf facts (Sec. 6)

The definitions of Sec6/DescentLawNode.lean that the trial-body lemmas
(Sec6/DescentLawTrial.lean) also need: `NC`, `NC.Load`, `NC.LoopInv`, `NodeEnv`, the trial-loop
state `LS`/`lsStep`/`lsView`, and the helper procedure laws.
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


/-- The view of a frame of the trial loop: the counter and the outcome. -/
def lsView (f : Frame) : LS :=
  ((f.getSc FP.RN.k).toNat,
    if f.getSc FP.RN.res = 0 then none
    else if f.getSc FP.RN.res = 1 then some (.ok (f.getSc FP.RN.a, f.getSc FP.RN.b))
    else if f.getSc FP.RN.res = 3 then some (.split (f.getSc FP.RN.g).toNat)
    else some .fail)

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

end IntegerFactorization
