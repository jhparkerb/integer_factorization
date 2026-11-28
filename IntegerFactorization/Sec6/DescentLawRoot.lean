import IntegerFactorization.Sec6.DescentLawRootBase
import IntegerFactorization.Sec6.DescentLawNode
import IntegerFactorization.Sec6.DescentLawRootAccept
import IntegerFactorization.Sec6.DescentLawRootDraw
import IntegerFactorization.Sec6.DescentLawRootForm
import IntegerFactorization.Sec6.DescentLawRootLoop

/-!
# The program law of `DescentTree` (program-semantics work, Sec. 6): skeleton

Proof of `descentP_lawSpec_cap` (Sec6/DescentLawProg.lean) in the `Stage` calculus
(Sec6/DescentLawStage.lean), mirroring `Sec6/DescentLawNode.lean`. Layout of `descentS`
(Sec6/FactorProgramProcs.lean) and the stage lemmas:

```
descentS = copyA ctx 0; clear 0; loadCtxS; q := ctx[d+3]; r_q := g₀ g₁⁻¹ mod q   -- root_prologue
           nonSkew(q, r_q);  if ¬ok then setOut [0]                              -- root_nonskew
           else  kap := 0; T := ttry; E := efun; res := 0; k := 0;              -- root_setup
                 while (res = 0 ∧ k < T) (rootTrialS; k++)       -- stage_rootTrial, loop
                 if res = 1 then rootAcceptS                                    -- stage_rootAccept
                 else if res = 3 then setOut [1, g] else setOut [0]
```
The recursive calls of `rootAcceptS` are by `nodeStage_all` (the strong form of
`algNodeP_lawSpec`, Sec6/DescentLawNode.lean).
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

/-! ### The program text, split -/

open FP FP.RN in
/-- The prologue of `descentS`. -/
def rootPreS (L : LibIx) : List Stmt :=
  [copyA ctx 0 i, .clear 0, loadCtxS L,
    .assign q (ix ctx (.add (V d) (C 3))),
    callA Idx.modInv [g1, q] tmp,
    .assign rq (.mod (.mul (.mod (V g0) (V q)) (ix tmp (C 0))) (V q))]

open FP FP.RN in
/-- The skew check. -/
def rootCheckS (L : LibIx) : Stmt := callA L.nonSkew [q, rq, Sk] tmp

open FP FP.RN in
/-- The deterministic setup of the root trial loop. -/
def rootSetupS (L : LibIx) : List Stmt :=
  [.assign kap (C 0), callA L.ttry [N, q, kap] tmp, .assign T (ix tmp (C 0)),
    callA L.efun [N, q] tmp, .assign E (ix tmp (C 0)), .assign res (C 0), .assign k (C 0)]

open FP FP.RN in
/-- The root trial loop. -/
def rootLoopS (L : LibIx) : Stmt :=
  .while (andE (.eq (V res) (C 0)) (.lt (V k) (V T)))
    (.seq (rootTrialS L) (.assign k (.add (V k) (C 1))))

open FP FP.RN in
/-- What `descentS` does after the loop. -/
def rootFinalS : Stmt :=
  .ite (.eq (V res) (C 1)) rootAcceptS
    (.ite (.eq (V res) (C 3)) (setOut [C 1, V g]) (setOut [C 0]))

open FP FP.RN in
/-- The part of `descentS` after the skew check. -/
def rootAfterS (L : LibIx) : Stmt := seqs (rootSetupS L ++ [rootLoopS L, rootFinalS])

open FP FP.RN in
/-- The branch on the skew check. -/
def rootBodyS (L : LibIx) : Stmt := .ite (notE (ix tmp (C 0))) (setOut [C 0]) (rootAfterS L)

theorem descentS_eq (L : FP.LibIx) :
    FP.descentS L = FP.seqs (rootPreS L ++ [rootCheckS L, rootBodyS L]) := rfl

theorem procs_descent (pp : ParamProgs) :
    (PR pp).getD FP.Idx.descent .skip = FP.descentS (LIx pp) := by
  show (FP.table pp (FP.stdLib pp)).getD 3 .skip = _
  rw [FP.table_getD_main pp _ (by decide)]
  rfl

/-! ### The model: the law of the call after the skew check -/

theorem RC.law_skew (r : RC) (cp : Caps) (h : ¬ r.C.P.NonSkewed r.q₀ r.rq) :
    r.law cp = Dist.pure [0] := by
  classical
  have h' : ¬ r.C.P.NonSkewed r.q₀ (Params.rrat r.C.g₀ r.C.g₁ r.q₀) := h
  simp only [RC.law, DescCtx.descentTreeCap, RC.X, h', not_false_eq_true, if_true, ite_true,
    Dist.map_pure, encodeDOut]

theorem RC.law_main (r : RC) (cp : Caps) (h : r.C.P.NonSkewed r.q₀ r.rq) :
    r.law cp = (trialLoop (cp.Tn r.q₀ 2.75) (r.X.rootTrialCap cp r.q₀)).bind (finKR r cp) := by
  classical
  have h' : r.C.P.NonSkewed r.q₀ (Params.rrat r.C.g₀ r.C.g₁ r.q₀) := h
  simp only [RC.law, DescCtx.descentTreeCap, RC.X, h', not_true_eq_false, if_false, ite_false]
  unfold DOut.bindD
  rw [Dist.map_bind]
  congr 1
  funext o
  cases o <;> rfl

/-! ### The root trial: tiers of the model -/

namespace DescCtx

open Classical in
/-- Root tier 3: after the range checks, `tuned`, `wt`, the dyadic-prime test, and the coin. -/
noncomputable def rt3 (X : DescCtx) (cp : Caps) (q₀ : ℕ) (w : ℤ × ℤ) :
    Dist (TrialStep ((ℤ × ℤ) × ℤ)) :=
  let P := X.C.P
  let nrat := (w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀
  let nalg := X.fs .one w
  let tr := P.tuned (nrat : ℚ) P.J
  let ta := X.C.tuned0 w
  if tr.2 < 2 ^ 100 ∨ ta.2 < 2 ^ 100 then Dist.pure .skip else
  if ¬ (0 < wt tr.2 tr.1 nrat ∧ ∀ p ∈ dyadicPrimes tr.2, nrat.toNat.factorization p ≤ 1) then
    Dist.pure .skip else
  Dist.bindCap (cp.bern (wt ta.2 ta.1 nalg).den) (coin (wt ta.2 ta.1 nalg : ℝ)) (Dist.pure .fail)
    fun b => Dist.pure (if b then .accept (w, nrat) else .skip)

open Classical in
/-- Root tier 2: the range checks. -/
noncomputable def rt2 (X : DescCtx) (cp : Caps) (q₀ : ℕ) (w : ℤ × ℤ) :
    Dist (TrialStep ((ℤ × ℤ) × ℤ)) :=
  let P := X.C.P
  let nrat := (w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀
  let nalg := X.fs .one w
  let nalg' := X.fs .two w
  if ¬ (1 ≤ nrat ∧ nrat ≤ P.sqrtHalf ∧ 1 ≤ nalg ∧ nalg ≤ P.sqrtHalf ∧ 1 ≤ nalg' ∧
    nalg' ≤ P.sqrtHalf) then Dist.pure .skip else rt3 X cp q₀ w

open Classical in
/-- Root tier 1: the `gcd` with `N`. -/
noncomputable def rt1 (X : DescCtx) (cp : Caps) (q₀ : ℕ) (w : ℤ × ℤ) :
    Dist (TrialStep ((ℤ × ℤ) × ℤ)) :=
  let g := Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) X.C.P.N
  if 1 < g ∧ g < X.C.P.N then Dist.pure (.split g) else
  if g = X.C.P.N then Dist.pure .skip else rt2 X cp q₀ w

open Classical in
/-- Root tier 0: `gcd(a, b) = 1`. -/
noncomputable def rt0 (X : DescCtx) (cp : Caps) (q₀ : ℕ) (w : ℤ × ℤ) :
    Dist (TrialStep ((ℤ × ℤ) × ℤ)) :=
  if Int.gcd w.1 w.2 ≠ 1 then Dist.pure .skip else rt1 X cp q₀ w

open Classical in
theorem rootTrialCap_eq (X : DescCtx) (cp : Caps) (q₀ : ℕ) :
    X.rootTrialCap cp q₀ =
      if ¬ (X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)).Nonempty then Dist.pure .fail else
      Dist.bindCap (cp.box q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀))
        (Dist.uniform (X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀))) (Dist.pure .fail)
        (rt0 X cp q₀) := rfl

end DescCtx

/-! ### The root trial: tiers of the program -/

namespace FP
open RN

/-- The statements of root tier 3 before the `2^100` check: `FactorPos(n_rat)`,
`FactorPos(n_alg)`, `tuned` for `n_rat` and for `M a^d`. -/
def pR3Pre (L : LibIx) : List Stmt := [
    callA Idx.factorPos [nrat] facs, callA Idx.factorPos [nalg] facC,
    callA L.tuned [N, nrat, one, J] tmp,
    .assign u1 (ix tmp (C 0)), .assign y1 (ix tmp (C 1)),
    powMS, .assign kk (C 2), callA L.tuned [N, X, one, kk] tmp,
    .assign u2 (ix tmp (C 0)), .assign y2 (ix tmp (C 1))]

/-- The rest of root tier 3: the check `2^100 ≤ y₁, y₂`, `wt` ×2, the dyadic-prime test, the
coin. -/
def pR3Rest (L : LibIx) : Stmt :=
  when (andE (le (V big) (V y1)) (le (V big) (V y2))) (seqs [
    wtS L y1 u1 facs num1 den1,
    .assign ok (.lt (C 0) (V num1)),
    forS i (C 0) (.div (.len facs) (C 2)) (seqs [
      .assign p (ix facs (.mul (C 2) (V i))),
      .assign ex (ix facs (.add (.mul (C 2) (V i)) (C 1))),
      when (andE (andE (.lt (.div (V y1) (C 2)) (V p)) (le (V p) (V y1)))
          (.lt (C 1) (V ex))) (.assign ok (C 0))]),
    when (V ok) (seqs [
      wtS L y2 u2 facC num den,
      callA Idx.bern [num, den, dcap] tmp,
      .ite (.eq (.len tmp) (C 0)) (.assign res (C 2))
        (when (.eq (ix tmp (C 0)) (C 1)) (.assign res (C 1)))])])

/-- Root tier 3: after the range checks (`FactorPos`, `tuned`, `wt`, the dyadic-prime test, the
coin). -/
def pR3 (L : LibIx) : Stmt := seqs (pR3Pre L ++ [pR3Rest L])

/-- Root tier 2 (after `g`): `n_rat`, `f₁(a, b)`, `f₂(a, b)`, then the range checks and `pR3`. -/
def pR2 (L : LibIx) : Stmt :=
  seqs [
    .assign nrat (.div (V X) (V q)),
    formEvalS L (C 0) nalg, formEvalS L (C 1) nalg2,
    when (andE (andE (inRange nrat) (inRange nalg)) (inRange nalg2)) (pR3 L)]

/-- Root tier 1: `g = gcd(a g₁ - b g₀, N)`: split, or skip if `g = N`, else `pR2`. -/
def pR1 (L : LibIx) : Stmt :=
  seqs [
    .assign X (.sub (.mul (V a) (V g1)) (.mul (V b) (V g0))),
    callA Idx.gcd [X, N] tmp, .assign g (ix tmp (C 0)),
    .ite (btw (C 1) (V g) (V N)) (.assign res (C 3))
    (when (neE (V g) (V N)) (pR2 L))]

/-- Root tier 0: `gcd(a, b) = 1`. -/
def pR0 (L : LibIx) : Stmt :=
  seqs [callA Idx.gcd [a, b] tmp, when (.eq (ix tmp (C 0)) (C 1)) (pR1 L)]

theorem rootTrialS_eq' (L : LibIx) :
    rootTrialS L = .seq (drawS L) (.ite (.eq (V got) (C 0)) (.assign res (C 2)) (pR0 L)) := rfl

end FP

/-! ### The root trial -/

section Trial

variable (pp : ParamProgs)

theorem evalE_andE_ne (f : Frame) (a b : Expr) :
    evalE f (FP.andE a b) ≠ 0 ↔ evalE f a ≠ 0 ∧ evalE f b ≠ 0 := by
  simp only [FP.andE, evalE]; exact mul_ne_zero_iff

theorem evalE_le_ne (f : Frame) (a b : Expr) :
    evalE f (FP.le a b) ≠ 0 ↔ evalE f a ≤ evalE f b := by
  simp only [FP.le, evalE]
  by_cases h : evalE f b < evalE f a <;> simp [h] <;> omega

/-- A root trial frame stays one under a `Pres` that avoids the pinned registers. -/
theorem TBr.pres {r : RC} {cp : Caps} {k0 : ℤ} {w : ℤ × ℤ} {f f' : Frame} {ss as : List ℕ}
    (hf : TBr r cp k0 w f) (hp : Pres ss as f f')
    (hss : ∀ y ∈ keyScR ++ [FP.RN.a, FP.RN.b, FP.RN.g], y ∉ ss) (has : ∀ x ∈ RC.loadArs, x ∉ as) :
    TBr r cp k0 w f' := by
  obtain ⟨⟨hJ, hk⟩, hres, ha, hb⟩ := hf
  obtain ⟨hJ', hr', hk'⟩ := RC.LoopInv.of_pres hJ hres hp
    (fun y hy => hss y (List.mem_append_left _ hy)) has
    (by rw [hp.1 _ (hss FP.RN.g (by simp))]; exact hJ.2.2.2.2.1)
  exact ⟨⟨hJ', by rw [hk', hk]⟩, hr',
    by rw [hp.1 _ (hss _ (by simp))]; exact ha, by rw [hp.1 _ (hss _ (by simp))]; exact hb⟩

/-- **Root tier 3, the deterministic prefix** (`pR3Pre`): `FactorPos(n_rat)`, `FactorPos(n_alg)`
(by `hF`: the arguments are `≤ ⌊½√N⌋ < N`, `facWord`s), `tuned` ×2 (leaf `tuned` of `NodeEnv`:
`x = n_rat ≥ 1`, `y = 1`; resp. `x = M a^d ≥ 1` by `M_pos` and `a ≥ 1`, `y = 1`, `k = 2`;
`tuned0 w = P.tuned (M a^d) 2`), `powMS` (the loop `X := M a^d`). TRUE; sorried. -/
theorem rt3_pre {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (r : RC) (hP : r.C.P = P) (hQ : QOK P r.q₀ r.rq) (hns : P.NonSkewed r.q₀ r.rq)
    (k0 : ℤ) (w : ℤ × ℤ) (hw : w ∈ P.latBox r.q₀ r.rq) (hg1 : Int.gcd w.1 w.2 = 1)
    (f : Frame) (hf : TBr r (Caps.prog pp P.N) k0 w f)
    (hX : f.getSc FP.RN.X = w.1 * r.C.g₁ - w.2 * r.C.g₀)
    (hnrat : f.getSc FP.RN.nrat = (w.1 * r.C.g₁ - w.2 * r.C.g₀) / r.q₀)
    (hnalg : f.getSc FP.RN.nalg = r.X.fs .one w) (hnalg2 : f.getSc FP.RN.nalg2 = r.X.fs .two w)
    (hrng : 1 ≤ (w.1 * r.C.g₁ - w.2 * r.C.g₀) / r.q₀ ∧
      (w.1 * r.C.g₁ - w.2 * r.C.g₀) / r.q₀ ≤ P.sqrtHalf ∧ 1 ≤ r.X.fs .one w ∧
      r.X.fs .one w ≤ P.sqrtHalf ∧ 1 ≤ r.X.fs .two w ∧ r.X.fs .two w ≤ P.sqrtHalf) :
    ∃ f', DetRun (PR pp) (FP.pR3Pre (LIx pp)) f f' ∧ TBr r (Caps.prog pp P.N) k0 w f' ∧
      f'.getSc FP.RN.nrat = (w.1 * r.C.g₁ - w.2 * r.C.g₀) / r.q₀ ∧
      f'.getSc FP.RN.nalg = r.X.fs .one w ∧ f'.getSc FP.RN.nalg2 = r.X.fs .two w ∧
      f'.getSc FP.RN.u1 = ((P.tuned (((w.1 * r.C.g₁ - w.2 * r.C.g₀) / r.q₀ : ℤ) : ℚ) P.J).1 : ℤ) ∧
      f'.getSc FP.RN.y1 = ((P.tuned (((w.1 * r.C.g₁ - w.2 * r.C.g₀) / r.q₀ : ℤ) : ℚ) P.J).2 : ℤ) ∧
      f'.getSc FP.RN.u2 = ((r.C.tuned0 w).1 : ℤ) ∧ f'.getSc FP.RN.y2 = ((r.C.tuned0 w).2 : ℤ) ∧
      f'.getAr FP.RN.facs = FP.facWord ((w.1 * r.C.g₁ - w.2 * r.C.g₀) / r.q₀).toNat ∧
      f'.getAr FP.RN.facC = FP.facWord (r.X.fs .one w).toNat := by
  subst hP
  have hL := hf.1.1.1
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18⟩ := hL
  have ha : f.getSc FP.RN.a = w.1 := hf.2.2.1
  have hq2 : 2 ≤ r.q₀ := hQ.1.two_le
  have hqN : r.q₀ ≤ r.C.P.N := hQ.2.2.1.trans Params.Q0_le_N
  have hlt : r.C.P.sqrtHalf < r.C.P.N := by
    have h1 : Nat.sqrt r.C.P.N ≤ r.C.P.N := Nat.sqrt_le_self _
    unfold Params.sqrtHalf; omega
  have ha1 : 1 ≤ w.1 := latBox_a_pos hw hg1
  set Rv : ℤ := (w.1 * r.C.g₁ - w.2 * r.C.g₀) / r.q₀ with hRv
  set Av : ℤ := r.X.fs .one w with hAv
  obtain ⟨hR1, hR2, hA1, hA2, -, -⟩ := hrng
  have hRnat : (Rv.toNat : ℤ) = Rv := Int.toNat_of_nonneg (by omega)
  -- step 1, 2: the factorizations
  have hF1 : 2 ≤ f.getSc FP.RN.nrat → FactorLawAt pp (f.getSc FP.RN.nrat).toNat := fun h => by
    rw [hnrat] at h ⊢
    exact hF _ (by omega) (by omega)
  have d1 := det_factorPos (pp := pp) f FP.RN.nrat FP.RN.facs hF1
  rw [hnrat, facWord_if_one _ hR1] at d1
  set f1 := f.setAr FP.RN.facs (FP.facWord Rv.toNat) with hf1
  have hnalg1 : f1.getSc FP.RN.nalg = Av := by simpa [hf1] using hnalg
  have hF2 : 2 ≤ f1.getSc FP.RN.nalg → FactorLawAt pp (f1.getSc FP.RN.nalg).toNat := fun h => by
    rw [hnalg1] at h ⊢
    exact hF _ (by omega) (by omega)
  have d2 := det_factorPos (pp := pp) f1 FP.RN.nalg FP.RN.facC hF2
  rw [hnalg1, facWord_if_one _ hA1] at d2
  set f2 := f1.setAr FP.RN.facC (FP.facWord Av.toNat) with hf2
  -- step 3: `tuned(n_rat, 1, J)`
  have hN2 : f2.getSc FP.RN.N = r.C.P.N := by simpa [hf2, hf1] using l3
  have hnr2 : f2.getSc FP.RN.nrat = ((Rv.toNat : ℕ) : ℤ) := by
    rw [hRnat]; simpa [hf2, hf1] using hnrat
  have hone2 : f2.getSc FP.RN.one = ((1 : ℕ) : ℤ) := by simpa [hf2, hf1] using l15
  have hJ2 : f2.getSc FP.RN.J = ((r.C.P.J : ℕ) : ℤ) := by simpa [hf2, hf1] using l7
  have d3 := det_tunedCallE hE f2 FP.RN.nrat FP.RN.one FP.RN.J Rv.toNat 1 r.C.P.J hN2 hnr2 hone2
    hJ2 (by omega) le_rfl (by omega)
  set f3 := f2.setAr FP.RN.tmp [((r.C.P.tuned ((Rv.toNat : ℚ) / ((1 : ℕ) : ℚ)) r.C.P.J).1 : ℤ),
    ((r.C.P.tuned ((Rv.toNat : ℚ) / ((1 : ℕ) : ℚ)) r.C.P.J).2 : ℤ)] with hf3
  have ht1 : r.C.P.tuned ((Rv.toNat : ℚ) / ((1 : ℕ) : ℚ)) r.C.P.J =
      r.C.P.tuned (Rv : ℚ) r.C.P.J := by
    have : ((Rv.toNat : ℕ) : ℚ) = (Rv : ℚ) := by exact_mod_cast hRnat
    rw [this]; simp
  rw [ht1] at hf3
  set f4 := f3.setSc FP.RN.u1 (evalE f3 (FP.ix FP.RN.tmp (FP.C 0))) with hf4
  set f5 := f4.setSc FP.RN.y1 (evalE f4 (FP.ix FP.RN.tmp (FP.C 1))) with hf5
  have d4 := DetE.assign (procs := PR pp) FP.RN.u1 (FP.ix FP.RN.tmp (FP.C 0)) f3
  have d5 := DetE.assign (procs := PR pp) FP.RN.y1 (FP.ix FP.RN.tmp (FP.C 1)) f4
  -- step 6: `X := M a^d`
  have P12 : Pres [] [FP.RN.facs, FP.RN.facC] f f2 :=
    (Pres.setAr (f := f) FP.RN.facs _).trans (Pres.setAr (f := f1) FP.RN.facC _)
  have P25 : Pres [FP.RN.u1, FP.RN.y1] [FP.RN.tmp] f2 f5 :=
    ((Pres.setAr (f := f2) FP.RN.tmp _).trans (Pres.setSc (f := f3) FP.RN.u1 _)).trans
      (Pres.setSc (f := f4) FP.RN.y1 _) |>.mono (by decide) (by decide)
  have g5 : ∀ x, x ∉ [FP.RN.u1, FP.RN.y1] → x ∉ [FP.RN.facs, FP.RN.facC, FP.RN.tmp] →
      f5.getSc x = f.getSc x := fun x h1 h2 => by
    rw [P25.1 x h1, P12.1 x (by simp)]
  have hM5 : f5.getSc FP.RN.M = ((r.C.P.M : ℕ) : ℤ) := by
    rw [g5 _ (by decide) (by decide)]; exact l8
  have hd5 : f5.getSc FP.RN.d = ((r.C.P.d : ℕ) : ℤ) := by
    rw [g5 _ (by decide) (by decide)]; exact l6
  have ha5 : f5.getSc FP.RN.a = w.1 := by rw [g5 _ (by decide) (by decide)]; exact ha
  obtain ⟨f6, d6, hX6, p6⟩ := det_powM (pp := pp) f5 r.C.P.M w.1 r.C.P.d hM5 ha5 hd5
    (by positivity)
  set xv : ℕ := r.C.P.M * w.1.toNat ^ r.C.P.d with hxv
  have hxw : (w.1.toNat : ℤ) = w.1 := Int.toNat_of_nonneg (by omega)
  have hX6' : f6.getSc FP.RN.X = (xv : ℤ) := by
    rw [hX6, hxv]; push_cast; rw [hxw]; simp
  have hx1 : 1 ≤ xv := Nat.mul_pos hE.M_pos (pow_pos (by omega) _)
  set f7 := f6.setSc FP.RN.kk (evalE f6 (FP.C 2)) with hf7
  have d7 := DetE.assign (procs := PR pp) FP.RN.kk (FP.C 2) f6
  have g6 : ∀ x, x ∉ [FP.RN.X, FP.RN.i] → f6.getSc x = f5.getSc x := fun x hx =>
    p6.1 x (by simpa using hx)
  have hN7 : f7.getSc FP.RN.N = r.C.P.N := by
    simp only [hf7, Frame.getSc_setSc]
    rw [if_neg (by decide), g6 _ (by decide), g5 _ (by decide) (by decide)]; exact l3
  have hX7 : f7.getSc FP.RN.X = (xv : ℤ) := by
    simp only [hf7, Frame.getSc_setSc]; rw [if_neg (by decide)]; exact hX6'
  have hone7 : f7.getSc FP.RN.one = ((1 : ℕ) : ℤ) := by
    simp only [hf7, Frame.getSc_setSc]
    rw [if_neg (by decide), g6 _ (by decide), g5 _ (by decide) (by decide)]; exact l15
  have hk7 : f7.getSc FP.RN.kk = ((2 : ℕ) : ℤ) := by simp [hf7, Frame.getSc_setSc, evalE, FP.C]
  have d8 := det_tunedCallE hE f7 FP.RN.X FP.RN.one FP.RN.kk xv 1 2 hN7 hX7 hone7 hk7 hx1 le_rfl
    (by omega)
  set f8 := f7.setAr FP.RN.tmp [((r.C.P.tuned ((xv : ℚ) / ((1 : ℕ) : ℚ)) 2).1 : ℤ),
    ((r.C.P.tuned ((xv : ℚ) / ((1 : ℕ) : ℚ)) 2).2 : ℤ)] with hf8
  have hxq : (xv : ℚ) = (r.C.P.M : ℚ) * (w.1 : ℚ) ^ r.C.P.d := by
    have h1 : ((w.1.toNat : ℕ) : ℚ) = (w.1 : ℚ) := by exact_mod_cast hxw
    rw [hxv]; push_cast; rw [h1]
  have ht2 : r.C.P.tuned ((xv : ℚ) / ((1 : ℕ) : ℚ)) 2 = r.C.tuned0 w := by
    rw [hxq]; simp [PolyCtx.tuned0]
  rw [ht2] at hf8
  set f9 := f8.setSc FP.RN.u2 (evalE f8 (FP.ix FP.RN.tmp (FP.C 0))) with hf9
  set f10 := f9.setSc FP.RN.y2 (evalE f9 (FP.ix FP.RN.tmp (FP.C 1))) with hf10
  have d9 := DetE.assign (procs := PR pp) FP.RN.u2 (FP.ix FP.RN.tmp (FP.C 0)) f8
  have d10 := DetE.assign (procs := PR pp) FP.RN.y2 (FP.ix FP.RN.tmp (FP.C 1)) f9
  have P510 : Pres [FP.RN.X, FP.RN.i, FP.RN.kk, FP.RN.u2, FP.RN.y2] [FP.RN.tmp] f5 f10 :=
    ((((p6.trans (Pres.setSc (f := f6) FP.RN.kk _)).trans (Pres.setAr (f := f7) FP.RN.tmp _)).trans
      (Pres.setSc (f := f8) FP.RN.u2 _)).trans (Pres.setSc (f := f9) FP.RN.y2 _)).mono
      (by decide) (by decide)
  have P210 : Pres [FP.RN.u1, FP.RN.y1, FP.RN.X, FP.RN.i, FP.RN.kk, FP.RN.u2, FP.RN.y2]
      [FP.RN.tmp] f2 f10 :=
    (P25.trans P510).mono (by decide) (by decide)
  have P10 : Pres [FP.RN.u1, FP.RN.y1, FP.RN.X, FP.RN.i, FP.RN.kk, FP.RN.u2, FP.RN.y2]
      [FP.RN.facs, FP.RN.facC, FP.RN.tmp] f f10 :=
    (P12.trans P210).mono (by decide) (by decide)
  refine ⟨f10, ⟨f1, d1, f2, d2, f3, d3, f4, d4, f5, d5, f6, d6, f7, d7, f8, d8, f9, d9, f10, d10,
    rfl⟩, hf.pres P10 (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [P10.1 _ (by decide)]; exact hnrat
  · rw [P10.1 _ (by decide)]; exact hnalg
  · rw [P10.1 _ (by decide)]; exact hnalg2
  · rw [P510.1 _ (by decide)]
    simp [hf5, hf4, hf3, Frame.getSc_setSc, evalE, FP.ix, FP.C, FP.RN.u1, FP.RN.y1]
  · rw [P510.1 _ (by decide)]
    simp [hf5, hf4, hf3, Frame.getSc_setSc, evalE, FP.ix, FP.C, FP.RN.u1, FP.RN.y1]
  · simp [hf10, hf9, hf8, Frame.getSc_setSc, evalE, FP.ix, FP.C, FP.RN.u2, FP.RN.y2]
  · simp [hf10, hf9, hf8, Frame.getSc_setSc, evalE, FP.ix, FP.C, FP.RN.u2, FP.RN.y2]
  · rw [P210.2 _ (by decide)]; simp [hf2, hf1, Frame.getAr_setAr]
  · rw [P210.2 _ (by decide)]; simp [hf2, hf1, Frame.getAr_setAr]

/-- The tail of root tier 3: `res := 2` on a timeout, `res := 1` on a success. -/
theorem stage_RT3_tail {r : RC} {k0 : ℤ} {w : ℤ × ℤ} {g : Frame} (nr : ℤ)
    (hg : TBr r (Caps.prog pp r.C.P.N) k0 w g) (hnr : g.getSc FP.RN.nrat = nr)
    (hacc : r.Acc (w, nr) g) :
    Stage (PR pp) (.ite (.eq (.len FP.RN.tmp) (FP.C 0)) (.assign FP.RN.res (FP.C 2))
      (FP.when (.eq (FP.ix FP.RN.tmp (FP.C 0)) (FP.C 1)) (.assign FP.RN.res (FP.C 1)))) g
      (TJr r (Caps.prog pp r.C.P.N) k0) rtview (coinKG (w, nr) (g.getAr FP.RN.tmp)) := by
  have hw' : (g.getSc FP.RN.a, g.getSc FP.RN.b) = w := Prod.ext hg.2.2.1 hg.2.2.2
  have hacc' : r.Acc ((g.getSc FP.RN.a, g.getSc FP.RN.b), g.getSc FP.RN.nrat) g := by
    rw [hw', hnr]; exact hacc
  unfold coinKG
  refine Stage.ite ?_
  by_cases hl : (g.getAr FP.RN.tmp).length = 0
  · have hc : evalE g (.eq (.len FP.RN.tmp) (FP.C 0)) ≠ 0 := by simp [evalE, FP.C, hl]
    rw [ite_eq_left hc, ite_eq_left hl]
    have hJ' : TJr r (Caps.prog pp r.C.P.N) k0 (g.setSc FP.RN.res (evalE g (FP.C 2))) :=
      ⟨by simpa [evalE, FP.C] using RC.LoopInv.setRes2 hg.1.1, by simp [Frame.getSc_setSc, hg.1.2]⟩
    have := Stage.det (procs := PR pp) rtview (lawEx_assign (PR pp) FP.RN.res (FP.C 2) g) hJ'
    have ht : rtview (g.setSc FP.RN.res (evalE g (FP.C 2))) = .fail := by
      simp [rtview, Frame.getSc_setSc, evalE, FP.C]
    rwa [ht] at this
  · have hc : ¬ evalE g (.eq (.len FP.RN.tmp) (FP.C 0)) ≠ 0 := by simp [evalE, FP.C, hl]
    rw [ite_eq_right hc, ite_eq_right hl]
    refine Stage.ite ?_
    by_cases h1 : (g.getAr FP.RN.tmp).getD 0 0 = 1
    · have hc1 : evalE g (.eq (FP.ix FP.RN.tmp (FP.C 0)) (FP.C 1)) ≠ 0 := by
        simp [evalE, FP.ix, FP.C]
        simpa [List.getD_eq_getElem?_getD] using h1
      rw [ite_eq_left hc1, ite_eq_left h1]
      have hJ' : TJr r (Caps.prog pp r.C.P.N) k0 (g.setSc FP.RN.res (evalE g (FP.C 1))) :=
        ⟨by simpa [evalE, FP.C] using RC.LoopInv.setRes1 hg.1.1 hacc',
          by simp [Frame.getSc_setSc, hg.1.2]⟩
      have := Stage.det (procs := PR pp) rtview (lawEx_assign (PR pp) FP.RN.res (FP.C 1) g) hJ'
      have ht : rtview (g.setSc FP.RN.res (evalE g (FP.C 1))) = .accept (w, nr) := by
        simp [rtview, Frame.getSc_setSc, evalE, FP.C, ← hw', hnr]
      rwa [ht] at this
    · have hc1 : ¬ evalE g (.eq (FP.ix FP.RN.tmp (FP.C 0)) (FP.C 1)) ≠ 0 := by
        simp [evalE, FP.ix, FP.C]
        simpa [List.getD_eq_getElem?_getD] using h1
      rw [ite_eq_right hc1, ite_eq_right h1]
      have := Stage.det (procs := PR pp) (J := TJr r (Caps.prog pp r.C.P.N) k0) rtview
        (lawEx_skip (PR pp) g) hg.1
      have ht : rtview g = .skip := by simp [rtview, hg.2.1]
      rwa [ht] at this

/-- **Root tier 3, the rest** (`pR3Rest`): from the frame after `rt3_pre`: the check
`2^100 ≤ y₁, y₂`, `wt` ×2 (leaf `wt`: `10 ≤ u₀` since `Params.tuned` returns `u₀ ≥ 10`, the
factorization words are `facWord`s), the loop over the factorization of `n_rat` (primes in
`(y₁/2, y₁]` with exponent `> 1` clear `ok`: `dyadicPrimes`), and the coin (`bernP_lawSpec`,
matched to `coin`).

Hypotheses `hnalg2` and the bounds on `n′_alg` (`hrng`, last two conjuncts) added to the sorried
statement: `res := 1` must establish `RC.Acc`, which records `n′_alg`. -/
theorem stage_RT3rest {P : Params} (hE : NodeEnv pp P) (hpp : P = pp.toParams P.N)
    (r : RC) (hP : r.C.P = P)
    (k0 : ℤ) (w : ℤ × ℤ) (f : Frame) (hf : TBr r (Caps.prog pp P.N) k0 w f)
    (hnrat : f.getSc FP.RN.nrat = (w.1 * r.C.g₁ - w.2 * r.C.g₀) / r.q₀)
    (hnalg : f.getSc FP.RN.nalg = r.X.fs .one w) (hnalg2 : f.getSc FP.RN.nalg2 = r.X.fs .two w)
    (hu1 : f.getSc FP.RN.u1 =
      ((P.tuned (((w.1 * r.C.g₁ - w.2 * r.C.g₀) / r.q₀ : ℤ) : ℚ) P.J).1 : ℤ))
    (hy1 : f.getSc FP.RN.y1 =
      ((P.tuned (((w.1 * r.C.g₁ - w.2 * r.C.g₀) / r.q₀ : ℤ) : ℚ) P.J).2 : ℤ))
    (hu2 : f.getSc FP.RN.u2 = ((r.C.tuned0 w).1 : ℤ))
    (hy2 : f.getSc FP.RN.y2 = ((r.C.tuned0 w).2 : ℤ))
    (hfacs : f.getAr FP.RN.facs = FP.facWord ((w.1 * r.C.g₁ - w.2 * r.C.g₀) / r.q₀).toNat)
    (hfacC : f.getAr FP.RN.facC = FP.facWord (r.X.fs .one w).toNat)
    (hrng : 1 ≤ (w.1 * r.C.g₁ - w.2 * r.C.g₀) / r.q₀ ∧
      (w.1 * r.C.g₁ - w.2 * r.C.g₀) / r.q₀ ≤ P.sqrtHalf ∧ 1 ≤ r.X.fs .one w ∧
      r.X.fs .one w ≤ P.sqrtHalf ∧ 1 ≤ r.X.fs .two w ∧ r.X.fs .two w ≤ P.sqrtHalf) :
    Stage (PR pp) (FP.pR3Rest (LIx pp)) f (TJr r (Caps.prog pp P.N) k0) rtview
      (DescCtx.rt3 r.X (Caps.prog pp P.N) r.q₀ w) := by
  subst hP
  classical
  have hf0 := hf
  obtain ⟨⟨hJ, hk⟩, hres, ha, hb⟩ := hf
  have hL := hJ.1
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18⟩ := hL
  set Rv : ℤ := (w.1 * r.C.g₁ - w.2 * r.C.g₀) / r.q₀ with hRv
  set Av : ℤ := r.X.fs .one w with hAv
  set tr := r.C.P.tuned (Rv : ℚ) r.C.P.J with htr
  set ta := r.C.tuned0 w with hta
  obtain ⟨hR1, hR2, hA1, hA2, hB1, hB2⟩ := hrng
  have hRnat : (Rv.toNat : ℤ) = Rv := Int.toNat_of_nonneg (by omega)
  have hAnat : (Av.toNat : ℤ) = Av := Int.toNat_of_nonneg (by omega)
  have hcond : evalE f (FP.andE (FP.le (FP.V FP.RN.big) (FP.V FP.RN.y1))
      (FP.le (FP.V FP.RN.big) (FP.V FP.RN.y2))) ≠ 0 ↔ 2 ^ 100 ≤ tr.2 ∧ 2 ^ 100 ≤ ta.2 := by
    have h100 : ∀ a : ℕ, (2 : ℤ) ^ 100 ≤ (a : ℤ) ↔ 2 ^ 100 ≤ a := fun a => by
      exact_mod_cast Iff.rfl
    rw [evalE_andE, evalE_le, evalE_le]
    simp only [evalE, FP.V, l16, hy1, hy2, h100]
  refine Stage.ite ?_
  unfold DescCtx.rt3
  dsimp only
  change Stage (PR pp) _ f _ _ (if tr.2 < 2 ^ 100 ∨ ta.2 < 2 ^ 100 then
      Dist.pure TrialStep.skip else
      if ¬ (0 < wt tr.2 tr.1 Rv ∧ ∀ q ∈ dyadicPrimes tr.2, Rv.toNat.factorization q ≤ 1) then
        Dist.pure TrialStep.skip else
      Dist.bindCap ((Caps.prog pp r.C.P.N).bern (wt ta.2 ta.1 Av).den)
        (coin (wt ta.2 ta.1 Av : ℝ)) (Dist.pure TrialStep.fail)
        fun b => Dist.pure (if b then TrialStep.accept (w, Rv) else TrialStep.skip))
  have hskip : ∀ g : Frame, TBr r (Caps.prog pp r.C.P.N) k0 w g →
      Stage (PR pp) .skip g (TJr r (Caps.prog pp r.C.P.N) k0) rtview (Dist.pure .skip) :=
    fun g hg => by
      have := Stage.det (procs := PR pp) (J := TJr r (Caps.prog pp r.C.P.N) k0) rtview
        (lawEx_skip (PR pp) g) hg.1
      have ht : rtview g = .skip := by simp [rtview, hg.2.1]
      rwa [ht] at this
  by_cases hb : tr.2 < 2 ^ 100 ∨ ta.2 < 2 ^ 100
  · have hn : ¬ (evalE f (FP.andE (FP.le (FP.V FP.RN.big) (FP.V FP.RN.y1))
        (FP.le (FP.V FP.RN.big) (FP.V FP.RN.y2))) ≠ 0) := by
      rw [hcond]; omega
    rw [ite_eq_right hn, ite_eq_left hb]
    exact hskip f hf0
  · have hp : evalE f (FP.andE (FP.le (FP.V FP.RN.big) (FP.V FP.RN.y1))
        (FP.le (FP.V FP.RN.big) (FP.V FP.RN.y2))) ≠ 0 := by
      rw [hcond]; omega
    rw [ite_eq_left hp, ite_eq_right hb]
    rw [not_or, not_lt, not_lt] at hb
    -- the first `wt` call, `ok := 0 < num₁`, the dyadic-prime loop
    obtain ⟨g1, d1, hn1, hd1, p1⟩ := det_wtSE hE f FP.RN.y1 FP.RN.u1 FP.RN.facs FP.RN.num1
      FP.RN.den1 Rv.toNat tr.2 tr.1 (by omega) hy1 hu1 hfacs hb.1 (tuned_ten_le _ _ _ hb.1)
      (by decide)
    rw [hRnat] at hn1 hd1
    have hT1 : TBr r (Caps.prog pp r.C.P.N) k0 w g1 := hf0.pres p1 (by decide) (by decide)
    have d2 := DetE.assign (procs := PR pp) FP.RN.ok (.lt (FP.C 0) (FP.V FP.RN.num1)) g1
    set g2 := g1.setSc FP.RN.ok (evalE g1 (.lt (FP.C 0) (FP.V FP.RN.num1))) with hg2
    have hT2 : TBr r (Caps.prog pp r.C.P.N) k0 w g2 :=
      hT1.pres (Pres.setSc _ _ _) (by decide) (by decide)
    have hok2 : g2.getSc FP.RN.ok ≠ 0 ↔ 0 < wt tr.2 tr.1 Rv := by
      simp only [hg2, Frame.getSc_setSc, ite_true, evalE, FP.C, FP.V, hn1]
      rw [← Rat.num_pos]
      by_cases h : 0 < (wt tr.2 tr.1 Rv).num <;> simp [h]
    have pf2 : Pres [FP.RN.num1, FP.RN.den1, FP.RN.ok] [FP.RN.tmp] f g2 :=
      (p1.trans (Pres.setSc (f := g1) FP.RN.ok _)).mono (by decide) (by decide)
    obtain ⟨g3, d3, hok3, -, p3⟩ := det_okLoop (pp := pp) g2 Rv.toNat tr.2 (by omega)
      (by rw [pf2.2 _ (by decide)]; exact hfacs) (by rw [pf2.1 _ (by decide)]; exact hy1)
    have hT3 : TBr r (Caps.prog pp r.C.P.N) k0 w g3 := hT2.pres p3 (by decide) (by decide)
    have pf3 : Pres [FP.RN.num1, FP.RN.den1, FP.RN.ok, FP.RN.i, FP.RN.p, FP.RN.ex] [FP.RN.tmp]
        f g3 := (pf2.trans p3).mono (by decide) (by decide)
    show Stage (PR pp) (.seq (FP.wtS (LIx pp) FP.RN.y1 FP.RN.u1 FP.RN.facs FP.RN.num1 FP.RN.den1)
      (.seq (.assign FP.RN.ok (.lt (FP.C 0) (FP.V FP.RN.num1)))
      (.seq FP.okLoopS (FP.when (FP.V FP.RN.ok) (FP.seqs [
        FP.wtS (LIx pp) FP.RN.y2 FP.RN.u2 FP.RN.facC FP.RN.num FP.RN.den,
        FP.callA FP.Idx.bern [FP.RN.num, FP.RN.den, FP.RN.dcap] FP.RN.tmp,
        .ite (.eq (.len FP.RN.tmp) (FP.C 0)) (.assign FP.RN.res (FP.C 2))
          (FP.when (.eq (FP.ix FP.RN.tmp (FP.C 0)) (FP.C 1)) (.assign FP.RN.res (FP.C 1)))]))))) f
      _ _ _
    refine Stage.seq_det d1 (Stage.seq_det d2 (Stage.seq_det d3 ?_))
    refine Stage.ite ?_
    have hev3 : evalE g3 (FP.V FP.RN.ok) = g3.getSc FP.RN.ok := rfl
    by_cases hok : 0 < wt tr.2 tr.1 Rv ∧ ∀ q ∈ dyadicPrimes tr.2, Rv.toNat.factorization q ≤ 1
    · have hc : evalE g3 (FP.V FP.RN.ok) ≠ 0 := by
        rw [hev3, hok3, hok2]; exact hok
      rw [ite_eq_left hc, ite_eq_right (not_not.2 hok)]
      -- the second `wt` call and the coin
      obtain ⟨g4, d4, hn4, hd4, p4⟩ := det_wtSE hE g3 FP.RN.y2 FP.RN.u2 FP.RN.facC FP.RN.num
        FP.RN.den Av.toNat ta.2 ta.1 (by omega) (by rw [pf3.1 _ (by decide)]; exact hy2)
        (by rw [pf3.1 _ (by decide)]; exact hu2) (by rw [pf3.2 _ (by decide)]; exact hfacC)
        hb.2 (tuned_ten_le _ _ _ hb.2) (by decide)
      rw [hAnat] at hn4 hd4
      have hT4 : TBr r (Caps.prog pp r.C.P.N) k0 w g4 := hT3.pres p4 (by decide) (by decide)
      have pf4 : Pres [FP.RN.num1, FP.RN.den1, FP.RN.ok, FP.RN.i, FP.RN.p, FP.RN.ex,
          FP.RN.num, FP.RN.den] [FP.RN.tmp] f g4 := (pf3.trans p4).mono (by decide) (by decide)
      have hden : 1 ≤ g4.getSc FP.RN.den := by
        rw [hd4]; exact_mod_cast Rat.den_pos _
      have hdcap : g4.getSc FP.RN.dcap = ((⌈10 * ((r.C.P.L1h : ℝ) + 1) ^ 2⌉₊ : ℕ) : ℤ) := by
        rw [pf4.1 _ (by decide)]; exact l14
      have hcapv : (g4.getSc FP.RN.dcap).toNat = ⌈10 * ((r.C.P.L1h : ℝ) + 1) ^ 2⌉₊ := by
        rw [hdcap]; simp
      have hcall := lawEx_bernCall (pp := pp) g4 FP.RN.num FP.RN.den FP.RN.dcap FP.RN.tmp hden
        (by rw [hdcap]; exact Int.natCast_nonneg _)
      rw [hn4, hd4, hcapv] at hcall
      let J1 : Frame → Prop := fun g => TBr r (Caps.prog pp r.C.P.N) k0 w g ∧
        g.getSc FP.RN.nrat = Rv ∧ g.getSc FP.RN.nalg = Av ∧ g.getSc FP.RN.nalg2 = r.X.fs .two w ∧
        g.getAr FP.RN.facC = FP.facWord Av.toNat
      have hJ4 : ∀ l, J1 (g4.setAr FP.RN.tmp l) := fun l => by
        refine ⟨hT4.pres (Pres.setAr FP.RN.tmp l g4) (by decide) (by decide), ?_, ?_, ?_, ?_⟩
        · simp only [Frame.getSc_setAr]; rw [pf4.1 _ (by decide)]; exact hnrat
        · simp only [Frame.getSc_setAr]; rw [pf4.1 _ (by decide)]; exact hnalg
        · simp only [Frame.getSc_setAr]; rw [pf4.1 _ (by decide)]; exact hnalg2
        · simp only [Frame.getAr_setAr]; rw [if_neg (by decide), p4.2 _ (by decide),
            pf3.2 _ (by decide)]; exact hfacC
      have hS1 : Stage (PR pp) (FP.callA FP.Idx.bern [FP.RN.num, FP.RN.den, FP.RN.dcap]
          FP.RN.tmp) g4 J1 (fun g => g.getAr FP.RN.tmp)
          (bernOut (wt ta.2 ta.1 Av).num ((wt ta.2 ta.1 Av).den : ℤ)
            ⌈10 * ((r.C.P.L1h : ℝ) + 1) ^ 2⌉₊) := by
        refine ⟨_, hcall, Dist.all_map fun l => hJ4 l, ?_, ?_⟩
        · exact valid_bernOut _ _ (by exact_mod_cast Rat.den_pos _) _
        · intro φ
          simp [Dist.expect_map, Function.comp_def]
      have hfin := Stage.seq (procs := PR pp) (J₂ := TJr r (Caps.prog pp r.C.P.N) k0)
        (view₂ := rtview) (K := coinKG (w, Rv)) (fun _ => Dist.valid_pure _) hS1
        (fun g hg => stage_RT3_tail pp Rv hg.1 hg.2.1
          ⟨hg.1.1.1.1, hg.1.2.2.1, hg.1.2.2.2, hg.2.1, hg.2.2.1, hg.2.2.2.1, hA1, hB1, hB2,
            hg.2.2.2.2⟩)
      have hbb := bern_bindG pp r.C.P.N (wt ta.2 ta.1 Av) (w, Rv)
      rw [← hpp] at hbb
      rw [hbb] at hfin
      exact Stage.seq_det d4 hfin
    · have hc : ¬ evalE g3 (FP.V FP.RN.ok) ≠ 0 := by
        rw [hev3, hok3, hok2]; exact hok
      rw [ite_eq_right hc, ite_eq_left hok]
      exact hskip g3 hT3

/-- **Root tier 3** (`pR3`): from the frame after the range checks (`n_rat`, `n_alg`,
`n′_alg` in `[1, ⌊½√N⌋]`, registers `nrat`, `nalg`, `nalg2`, `X = a g₁ - b g₀`):
`FactorPos(n_rat)`, `FactorPos(n_alg)` (by `hF`: the arguments are `≤ ⌊½√N⌋ < N`), `tuned` ×2
(leaf `tuned`: `x = n_rat ≥ 1`, `y = 1`; resp. `x = M a^d ≥ 1` by `M_pos` and `a ≥ 1`), the
check `2^100 ≤ y₁, y₂`, `wt` ×2 (leaf `wt`; `10 ≤ u₀` since `tuned` returns `u₀ ≥ 10`), the loop
over the factorization of `n_rat` (primes in `(y₁/2, y₁]` with exponent `> 1` clear `ok`:
`dyadicPrimes`), and the coin (`bernP_lawSpec`, matched to `coin`). -/
theorem stage_RT3 {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (r : RC) (hP : r.C.P = P) (hQ : QOK P r.q₀ r.rq) (hns : P.NonSkewed r.q₀ r.rq)
    (k0 : ℤ) (w : ℤ × ℤ) (hw : w ∈ P.latBox r.q₀ r.rq) (hg1 : Int.gcd w.1 w.2 = 1)
    (f : Frame) (hf : TBr r (Caps.prog pp P.N) k0 w f)
    (hX : f.getSc FP.RN.X = w.1 * r.C.g₁ - w.2 * r.C.g₀)
    (hnrat : f.getSc FP.RN.nrat = (w.1 * r.C.g₁ - w.2 * r.C.g₀) / r.q₀)
    (hnalg : f.getSc FP.RN.nalg = r.X.fs .one w) (hnalg2 : f.getSc FP.RN.nalg2 = r.X.fs .two w)
    (hrng : 1 ≤ (w.1 * r.C.g₁ - w.2 * r.C.g₀) / r.q₀ ∧
      (w.1 * r.C.g₁ - w.2 * r.C.g₀) / r.q₀ ≤ P.sqrtHalf ∧ 1 ≤ r.X.fs .one w ∧
      r.X.fs .one w ≤ P.sqrtHalf ∧ 1 ≤ r.X.fs .two w ∧ r.X.fs .two w ≤ P.sqrtHalf) :
    Stage (PR pp) (FP.pR3 (LIx pp)) f (TJr r (Caps.prog pp P.N) k0) rtview
      (DescCtx.rt3 r.X (Caps.prog pp P.N) r.q₀ w) := by
  obtain ⟨f', hdet, hT, hn1, hn2, hn3, hu1, hy1, hu2, hy2, hfs, hfc⟩ :=
    rt3_pre pp hE hF hpp r hP hQ hns k0 w hw hg1 f hf hX hnrat hnalg hnalg2 hrng
  have hrest := stage_RT3rest pp hE hpp r hP k0 w f' hT hn1 hn2 hn3 hu1 hy1 hu2 hy2 hfs hfc
    hrng
  exact Stage.seqs_det (procs := PR pp) [FP.pR3Rest (LIx pp)] (by simp) _ hdet hrest

/-- **Root tier 2** (`pR2`): `n_rat = X / q₀`, `n_alg = f₁(a, b)`, `n′_alg = f₂(a, b)` (leaf
`formEval`, `det_formEvalN1`, `det_formEvalN2`), the range checks, then `stage_RT3`. `hX` records
that `X = a g₁ - b g₀` (set by tier 1). -/
theorem stage_RT2 {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (r : RC) (hP : r.C.P = P) (hQ : QOK P r.q₀ r.rq) (hns : P.NonSkewed r.q₀ r.rq)
    (k0 : ℤ) (w : ℤ × ℤ) (hw : w ∈ P.latBox r.q₀ r.rq) (hg1 : Int.gcd w.1 w.2 = 1)
    (f : Frame) (hf : TBr r (Caps.prog pp P.N) k0 w f)
    (hX : f.getSc FP.RN.X = w.1 * r.C.g₁ - w.2 * r.C.g₀) :
    Stage (PR pp) (FP.pR2 (LIx pp)) f (TJr r (Caps.prog pp P.N) k0) rtview
      (DescCtx.rt2 r.X (Caps.prog pp P.N) r.q₀ w) := by
  classical
  subst hP
  obtain ⟨⟨hJ, hk⟩, hres, ha, hb⟩ := hf
  have hL := hJ.1
  have hL' := hL
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18⟩ := hL'
  have hseq : FP.pR2 (LIx pp) = .seq (.assign FP.RN.nrat (.div (FP.V FP.RN.X) (FP.V FP.RN.q)))
      (.seq (FP.formEvalS (LIx pp) (FP.C 0) FP.RN.nalg)
        (.seq (FP.formEvalS (LIx pp) (FP.C 1) FP.RN.nalg2)
          (FP.when (FP.andE (FP.andE (FP.inRange FP.RN.nrat) (FP.inRange FP.RN.nalg))
            (FP.inRange FP.RN.nalg2)) (FP.pR3 (LIx pp))))) := rfl
  rw [hseq]
  -- nrat := X / q
  refine Stage.seq_det (lawEx_assign (PR pp) FP.RN.nrat _ f) ?_
  set f1 := f.setSc FP.RN.nrat (evalE f (.div (FP.V FP.RN.X) (FP.V FP.RN.q))) with hf1
  have hnr1 : f1.getSc FP.RN.nrat = (w.1 * r.C.g₁ - w.2 * r.C.g₀) / r.q₀ := by
    simp [hf1, evalE, hX, l1]
  have P1 : Pres [FP.RN.nrat] [] f f1 := Pres.setSc _ _ _
  -- formEval
  have hform := hE.formEval r.C rfl
  obtain ⟨f2, d2, hv2, p2⟩ := det_formEvalN1 pp r.X r.q₀ w hform .one f1
    (by rw [P1.1 _ (by decide)]; exact l6) (by rw [P1.1 _ (by decide)]; exact ha)
    (by rw [P1.1 _ (by decide)]; exact hb) (by rw [P1.2 _ (by decide)]; exact l17)
  refine Stage.seq_det d2 ?_
  obtain ⟨f3, d3, hv3, p3⟩ := det_formEvalN2 pp r.X r.q₀ w hform .two f2
    (by rw [p2.1 _ (by decide), P1.1 _ (by decide)]; exact l6)
    (by rw [p2.1 _ (by decide), P1.1 _ (by decide)]; exact ha)
    (by rw [p2.1 _ (by decide), P1.1 _ (by decide)]; exact hb)
    (by rw [p2.2 _ (by decide), P1.2 _ (by decide)]; exact l17)
  refine Stage.seq_det d3 ?_
  have Pt : Pres [FP.RN.nrat, FP.RN.i, FP.RN.nalg, FP.RN.i, FP.RN.nalg2]
      [FP.RN.fin, FP.RN.tmp, FP.RN.fin, FP.RN.tmp] f f3 := (P1.trans p2).trans p3
  obtain ⟨hJ3, hr3, hk3⟩ := RC.LoopInv.of_pres hJ hres Pt (by decide) (by decide)
    (by rw [Pt.1 _ (by decide)]; exact hJ.2.2.2.2.1)
  have hT3 : TBr r (Caps.prog pp r.C.P.N) k0 w f3 := ⟨⟨hJ3, by rw [hk3]; exact hk⟩, hr3, by
    rw [Pt.1 _ (by decide)]; exact ha, by rw [Pt.1 _ (by decide)]; exact hb⟩
  have hnr3 : f3.getSc FP.RN.nrat = (w.1 * r.C.g₁ - w.2 * r.C.g₀) / r.q₀ := by
    rw [p3.1 _ (by decide), p2.1 _ (by decide)]; exact hnr1
  have hna3 : f3.getSc FP.RN.nalg = r.X.fs .one w := by
    rw [p3.1 _ (by decide)]; exact hv2
  have hnb3 : f3.getSc FP.RN.nalg2 = r.X.fs .two w := hv3
  have hsh3 : f3.getSc FP.RN.sh = r.C.P.sqrtHalf := by
    rw [Pt.1 _ (by decide)]; exact l12
  have hX3 : f3.getSc FP.RN.X = w.1 * r.C.g₁ - w.2 * r.C.g₀ := by
    rw [Pt.1 _ (by decide)]; exact hX
  refine Stage.ite ?_
  unfold DescCtx.rt2
  by_cases hr : 1 ≤ (w.1 * r.X.C.g₁ - w.2 * r.X.C.g₀) / (r.q₀ : ℤ) ∧
      (w.1 * r.X.C.g₁ - w.2 * r.X.C.g₀) / (r.q₀ : ℤ) ≤ (r.X.C.P.sqrtHalf : ℤ) ∧
      1 ≤ r.X.fs .one w ∧ r.X.fs .one w ≤ (r.X.C.P.sqrtHalf : ℤ) ∧ 1 ≤ r.X.fs .two w ∧
      r.X.fs .two w ≤ (r.X.C.P.sqrtHalf : ℤ)
  · have hc : evalE f3 (FP.andE (FP.andE (FP.inRange FP.RN.nrat) (FP.inRange FP.RN.nalg))
        (FP.inRange FP.RN.nalg2)) ≠ 0 := by
      simp only [evalE_andE_ne, evalE_inRange, hnr3, hna3, hnb3, hsh3]
      exact ⟨⟨⟨hr.1, hr.2.1⟩, hr.2.2.1, hr.2.2.2.1⟩, hr.2.2.2.2.1, hr.2.2.2.2.2⟩
    rw [ite_eq_left hc, ite_eq_right (not_not.2 hr)]
    exact stage_RT3 pp hE hF hpp r rfl hQ hns k0 w hw hg1 f3 hT3 hX3 hnr3 hna3 hnb3 hr
  · have hc : ¬ evalE f3 (FP.andE (FP.andE (FP.inRange FP.RN.nrat) (FP.inRange FP.RN.nalg))
        (FP.inRange FP.RN.nalg2)) ≠ 0 := by
      simp only [evalE_andE_ne, evalE_inRange, hnr3, hna3, hnb3, hsh3]
      rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
      exact hr ⟨h1, h2, h3, h4, h5, h6⟩
    rw [ite_eq_right hc, ite_eq_left hr]
    have := Stage.det (procs := PR pp) (J := TJr r (Caps.prog pp r.C.P.N) k0) rtview
      (lawEx_skip (PR pp) f3) hT3.1
    have ht : rtview f3 = .skip := by simp [rtview, hr3]
    rwa [ht] at this

/-- **Root tier 1** (`pR1`): `g = gcd(a g₁ - b g₀, N)`: split, or skip if `g = N`, else
`stage_RT2`. -/
theorem stage_RT1 {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (r : RC) (hP : r.C.P = P) (hQ : QOK P r.q₀ r.rq) (hns : P.NonSkewed r.q₀ r.rq)
    (k0 : ℤ) (w : ℤ × ℤ) (hw : w ∈ P.latBox r.q₀ r.rq) (hg1 : Int.gcd w.1 w.2 = 1)
    (f : Frame) (hf : TBr r (Caps.prog pp P.N) k0 w f) :
    Stage (PR pp) (FP.pR1 (LIx pp)) f (TJr r (Caps.prog pp P.N) k0) rtview
      (DescCtx.rt1 r.X (Caps.prog pp P.N) r.q₀ w) := by
  subst hP
  obtain ⟨⟨hJ, hk⟩, hres, ha, hb⟩ := hf
  have hL := hJ.1
  obtain ⟨-, -, hN, hg0, hg1', -⟩ := hL
  set Xv : ℤ := f.getSc FP.RN.a * f.getSc FP.RN.g1 - f.getSc FP.RN.b * f.getSc FP.RN.g0 with hXv
  have hXw : Xv = w.1 * r.C.g₁ - w.2 * r.C.g₀ := by rw [hXv, ha, hb, hg1', hg0]
  have hseq : FP.pR1 (LIx pp) = .seq (.assign FP.RN.X (.sub (.mul (FP.V FP.RN.a) (FP.V FP.RN.g1))
      (.mul (FP.V FP.RN.b) (FP.V FP.RN.g0)))) (.seq (FP.callA FP.Idx.gcd [FP.RN.X, FP.RN.N]
      FP.RN.tmp) (.seq (.assign FP.RN.g (FP.ix FP.RN.tmp (.const 0)))
      (.ite (FP.btw (FP.C 1) (FP.V FP.RN.g) (FP.V FP.RN.N)) (.assign FP.RN.res (FP.C 3))
        (FP.when (FP.neE (FP.V FP.RN.g) (FP.V FP.RN.N)) (FP.pR2 (LIx pp)))))) := rfl
  rw [hseq]
  refine Stage.seq_det (lawEx_assign (PR pp) FP.RN.X _ f) ?_
  set f1 := f.setSc FP.RN.X (evalE f (.sub (.mul (FP.V FP.RN.a) (FP.V FP.RN.g1))
    (.mul (FP.V FP.RN.b) (FP.V FP.RN.g0)))) with hf1
  have hX1 : f1.getSc FP.RN.X = Xv := by simp [hf1, hXv, evalE]
  have hN1 : f1.getSc FP.RN.N = r.C.P.N := by
    simp only [hf1, Frame.getSc_setSc]; rw [if_neg (by decide)]; exact hN
  refine Stage.seq_det (lawEx_gcdCall pp f1 FP.RN.X FP.RN.N FP.RN.tmp) ?_
  set f2 := f1.setAr FP.RN.tmp [((Int.gcd (f1.getSc FP.RN.X) (f1.getSc FP.RN.N) : ℕ) : ℤ)]
    with hf2
  refine Stage.seq_det (lawEx_assign (PR pp) FP.RN.g _ f2) ?_
  set f3 := f2.setSc FP.RN.g (evalE f2 (FP.ix FP.RN.tmp (FP.C 0))) with hf3
  have hG : f3.getSc FP.RN.g = ((Int.gcd (w.1 * r.C.g₁ - w.2 * r.C.g₀) r.C.P.N : ℕ) : ℤ) := by
    simp [hf3, hf2, evalE, hX1, hN1, hXw]
  have hN3 : f3.getSc FP.RN.N = r.C.P.N := by
    simp only [hf3, hf2, Frame.getSc_setSc, Frame.getSc_setAr]
    rw [if_neg (by decide)]; exact hN1
  have hX3 : f3.getSc FP.RN.X = w.1 * r.C.g₁ - w.2 * r.C.g₀ := by
    simp only [hf3, hf2, Frame.getSc_setSc, Frame.getSc_setAr]
    rw [if_neg (by decide)]; rw [hX1, hXw]
  have hpres : Pres [FP.RN.X, FP.RN.g] [FP.RN.tmp] f f3 := by
    have h1 : Pres [FP.RN.X] [] f f1 := Pres.setSc _ _ _
    have h2 : Pres [] [FP.RN.tmp] f1 f2 := Pres.setAr _ _ _
    have h3 : Pres [FP.RN.g] [] f2 f3 := Pres.setSc _ _ _
    simpa using (h1.trans h2).trans h3
  obtain ⟨hJ3, hr3, hk3⟩ := RC.LoopInv.of_pres hJ hres hpres (by decide) (by decide)
    (by rw [hG]; positivity)
  have hT3 : TBr r (Caps.prog pp r.C.P.N) k0 w f3 := ⟨⟨hJ3, by rw [hk3]; exact hk⟩, hr3, by
    rw [hpres.1 _ (by simp [FP.RN.a]) ]; exact ha, by rw [hpres.1 _ (by simp)]; exact hb⟩
  refine Stage.ite ?_
  unfold DescCtx.rt1
  set G : ℕ := Int.gcd (w.1 * r.X.C.g₁ - w.2 * r.X.C.g₀) r.X.C.P.N with hGd
  set NN : ℕ := r.X.C.P.N with hNN
  have hG' : f3.getSc FP.RN.g = (G : ℤ) := hG
  have hN3' : f3.getSc FP.RN.N = (NN : ℤ) := hN3
  by_cases h1 : 1 < G ∧ G < NN
  · have hc : evalE f3 (FP.btw (.const 1) (.var FP.RN.g) (.var FP.RN.N)) ≠ 0 := by
      rw [evalE_btwA, hG', hN3']; exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    rw [ite_eq_left hc]
    rw [ite_eq_left h1]
    have hJ' : TJr r (Caps.prog pp r.C.P.N) k0 (f3.setSc FP.RN.res 3) :=
      ⟨RC.LoopInv.setRes3 hJ3 (by rw [hG']; exact ⟨by exact_mod_cast h1.1,
        by exact_mod_cast h1.2⟩), by simp [Frame.getSc_setSc, hk3, hk]⟩
    have := Stage.det (procs := PR pp) rtview (lawEx_assign (PR pp) FP.RN.res (FP.C 3) f3) hJ'
    have ht : rtview (f3.setSc FP.RN.res (evalE f3 (FP.C 3))) = .split G := by
      simp [rtview, Frame.getSc_setSc, evalE, hG']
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
      have := Stage.det (procs := PR pp) (J := TJr r (Caps.prog pp r.C.P.N) k0) rtview
        (lawEx_skip (PR pp) f3) hT3.1
      have ht : rtview f3 = .skip := by simp [rtview, hr3]
      rwa [ht] at this
    · have hc2 : evalE f3 (FP.neE (.var FP.RN.g) (.var FP.RN.N)) ≠ 0 := by
        simp only [FP.neE, FP.notE, evalE, hG', hN3']; simp [h2]
      rw [ite_eq_left hc2, ite_eq_right h2]
      exact stage_RT2 pp hE hF hpp r rfl hQ hns k0 w hw hg1 f3 hT3 hX3


/-- **After the draw** (`pR0`): the `gcd(a, b) = 1` test, then `stage_RT1`. -/
theorem stage_RT0 {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (r : RC) (hP : r.C.P = P) (hQ : QOK P r.q₀ r.rq) (hns : P.NonSkewed r.q₀ r.rq)
    (k0 : ℤ) (w : ℤ × ℤ) (hw : w ∈ P.latBox r.q₀ r.rq) (f : Frame)
    (hf : TBr r (Caps.prog pp P.N) k0 w f) :
    Stage (PR pp) (FP.pR0 (LIx pp)) f (TJr r (Caps.prog pp P.N) k0) rtview
      (DescCtx.rt0 r.X (Caps.prog pp P.N) r.q₀ w) := by
  obtain ⟨⟨hJ, hk⟩, hres, ha, hb⟩ := hf
  have hgcd := lawEx_gcdCall pp f FP.RN.a FP.RN.b FP.RN.tmp
  set f1 := f.setAr FP.RN.tmp [((Int.gcd (f.getSc FP.RN.a) (f.getSc FP.RN.b) : ℕ) : ℤ)] with hf1
  have hpres : Pres [] [FP.RN.tmp] f f1 := Pres.setAr _ _ _
  obtain ⟨hJ1, hr1, hk1⟩ := RC.LoopInv.of_pres hJ hres hpres (fun y _ => List.not_mem_nil)
    (by decide) hJ.2.2.2.2.1
  have hT1 : TBr r (Caps.prog pp P.N) k0 w f1 := ⟨⟨hJ1, by rw [hk1]; exact hk⟩, hr1, by
    simpa [hf1, Frame.getSc_setAr] using ha, by simpa [hf1, Frame.getSc_setAr] using hb⟩
  have hseq : FP.pR0 (LIx pp) = .seq (FP.callA FP.Idx.gcd [FP.RN.a, FP.RN.b] FP.RN.tmp)
      (FP.when (.eq (FP.ix FP.RN.tmp (FP.C 0)) (FP.C 1)) (FP.pR1 (LIx pp))) := rfl
  rw [hseq]
  refine Stage.seq_det hgcd ?_
  refine Stage.ite ?_
  have hgw : Int.gcd (f.getSc FP.RN.a) (f.getSc FP.RN.b) = Int.gcd w.1 w.2 := by rw [ha, hb]
  have hev : evalE f1 (.eq (FP.ix FP.RN.tmp (FP.C 0)) (FP.C 1)) ≠ 0 ↔ Int.gcd w.1 w.2 = 1 := by
    simp only [evalE, hf1, hgw]
    simp [Frame.getAr_setAr]
  by_cases hg1 : Int.gcd w.1 w.2 = 1
  · rw [ite_eq_left (hev.2 hg1)]
    unfold DescCtx.rt0
    rw [ite_eq_right (not_not.2 hg1)]
    exact stage_RT1 pp hE hF hpp r hP hQ hns k0 w hw hg1 f1 hT1
  · rw [ite_eq_right (fun h => hg1 (hev.1 h))]
    unfold DescCtx.rt0
    rw [ite_eq_left hg1]
    have := Stage.det (procs := PR pp) (J := TJr r (Caps.prog pp P.N) k0) rtview
      (lawEx_skip (PR pp) f1) hT1.1
    have ht : rtview f1 = .skip := by simp [rtview, hr1]
    rwa [ht] at this


theorem valid_rt0 {P : Params} (hE : NodeEnv pp P) (r : RC) (hP : r.C.P = P) (w : ℤ × ℤ) :
    (DescCtx.rt0 r.X (Caps.prog pp P.N) r.q₀ w).Valid := by
  classical
  have h2 := hE.capsRange.2
  unfold DescCtx.rt0 DescCtx.rt1 DescCtx.rt2 DescCtx.rt3
  repeat valid_cap_step

/-- **The root trial** (`rootTrialS`) realizes `rootTrialCap`, with the outcome view `rtview`. -/
theorem stage_rcore {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (r : RC) (hP : r.C.P = P) (hQ : QOK P r.q₀ r.rq) (hns : P.NonSkewed r.q₀ r.rq)
    (f : Frame) (hf : r.LoopInv (Caps.prog pp P.N) f) (hres : f.getSc FP.RN.res = 0) :
    Stage (PR pp) (FP.rootTrialS (LIx pp)) f (TJr r (Caps.prog pp P.N) (f.getSc FP.RN.k)) rtview
      (r.X.rootTrialCap (Caps.prog pp P.N) r.q₀) := by
  subst hP
  obtain ⟨hne, -⟩ := hE.box r.q₀ r.rq hQ hns
  have hne' : (r.X.C.P.latBox r.q₀ (Params.rrat r.X.C.g₀ r.X.C.g₁ r.q₀)).Nonempty := hne
  rw [FP.rootTrialS_eq', DescCtx.rootTrialCap_eq, ite_eq_right (not_not.2 hne')]
  have hd := stage_rdraw pp hE hpp r rfl hQ hns _ f ⟨hf, rfl⟩ hres
  have hK : ∀ o : Option (ℤ × ℤ), (o.elim (Dist.pure TrialStep.fail)
      (DescCtx.rt0 r.X (Caps.prog pp r.C.P.N) r.q₀)).Valid := by
    intro o
    cases o with
    | none => exact Dist.valid_pure _
    | some w => exact valid_rt0 pp hE r rfl w
  have key := Stage.seq (procs := PR pp)
    (s := FP.drawS (LIx pp))
    (t := .ite (.eq (FP.V FP.RN.got) (FP.C 0)) (.assign FP.RN.res (FP.C 2)) (FP.pR0 (LIx pp)))
    (K := fun o : Option (ℤ × ℤ) => o.elim (Dist.pure TrialStep.fail)
      (DescCtx.rt0 r.X (Caps.prog pp r.C.P.N) r.q₀))
    (view₂ := rtview) hK hd (J₂ := TJr r (Caps.prog pp r.C.P.N) (f.getSc FP.RN.k)) ?_
  · exact key
  · rintro f₁ ⟨hJ, hr1, hbox⟩
    refine Stage.ite ?_
    by_cases hg : f₁.getSc FP.RN.got = 0
    · have hc : evalE f₁ (.eq (FP.V FP.RN.got) (FP.C 0)) ≠ 0 := by simp [evalE, hg]
      rw [ite_eq_left hc]
      simp only [hg, ↓reduceIte, Option.elim]
      have hJ' : TJr r (Caps.prog pp r.C.P.N) (f.getSc FP.RN.k) (f₁.setSc FP.RN.res 2) :=
        ⟨RC.LoopInv.setRes2 hJ.1, by simp [Frame.getSc_setSc, hJ.2]⟩
      have := Stage.det (procs := PR pp) rtview (lawEx_assign (PR pp) FP.RN.res (FP.C 2) f₁) hJ'
      have ht : rtview (f₁.setSc FP.RN.res (evalE f₁ (FP.C 2))) = .fail := by
        simp [rtview, Frame.getSc_setSc, evalE]
      rw [ht] at this
      exact this
    · have hc : ¬ evalE f₁ (.eq (FP.V FP.RN.got) (FP.C 0)) ≠ 0 := by simp [evalE, hg]
      rw [ite_eq_right hc]
      simp only [hg, ↓reduceIte, Option.elim]
      exact stage_RT0 pp hE hF hpp r rfl hQ hns _ _ (hbox hg) f₁ ⟨hJ, hr1, rfl, rfl⟩

/-- **One trial of the root trial loop** (`rootTrialS; k := k + 1`). -/
theorem stage_rootTrial {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (r : RC) (hP : r.C.P = P) (hQ : QOK P r.q₀ r.rq) (hns : P.NonSkewed r.q₀ r.rq)
    (f : Frame) (hf : r.LoopInv (Caps.prog pp P.N) f) (hres : f.getSc FP.RN.res = 0)
    (hk : f.getSc FP.RN.k < f.getSc FP.RN.T) :
    Stage (PR pp)
      (.seq (FP.rootTrialS (LIx pp)) (.assign FP.RN.k (.add (.var FP.RN.k) (.const 1)))) f
      (fun f' => r.LoopInv (Caps.prog pp P.N) f' ∧ f'.getSc FP.RN.k = f.getSc FP.RN.k + 1)
      rlsView
      (lsStepG (r.X.rootTrialCap (Caps.prog pp P.N) r.q₀) (rlsView f)) := by
  have hcore := stage_rcore pp hE hF hpp r hP hQ hns f hf hres
  have hK : ∀ v : TrialStep ((ℤ × ℤ) × ℤ),
      (Dist.pure (lsOfStepG (f.getSc FP.RN.k).toNat v)).Valid := fun v => Dist.valid_pure _
  have hk0 : 0 ≤ f.getSc FP.RN.k := hf.2.2.2.1
  have key := Stage.seq (procs := PR pp)
    (t := .assign FP.RN.k (.add (.var FP.RN.k) (.const 1)))
    (K := fun v : TrialStep ((ℤ × ℤ) × ℤ) => Dist.pure (lsOfStepG (f.getSc FP.RN.k).toNat v))
    (view₂ := rlsView)
    (J₂ := fun f' => r.LoopInv (Caps.prog pp P.N) f' ∧ f'.getSc FP.RN.k = f.getSc FP.RN.k + 1)
    hK hcore ?_
  · refine key.congr ?_ ?_
    · rw [rlsView_of_res0 f hres]
      subst hP
      exact Dist.valid_map _ (r.X.valid_rootTrialCap _ hE.capsRange.1 hE.capsRange.2 _)
    · intro φ
      rw [rlsView_of_res0 f hres]
      show _ = (Dist.map _ _).expect φ
      rw [Dist.expect_bind, Dist.expect_map]
      simp [Dist.expect_pure, Function.comp_def]
  · rintro f₁ ⟨hJ, hk1⟩
    have hJ' : r.LoopInv (Caps.prog pp P.N) (f₁.setSc FP.RN.k (f₁.getSc FP.RN.k + 1)) :=
      RC.LoopInv.setK hJ _ (by rw [hk1]; omega)
    have hview := rlsView_succ r _ f₁ hJ
    have := Stage.det (procs := PR pp) rlsView
      (lawEx_assign (PR pp) FP.RN.k (.add (.var FP.RN.k) (.const 1)) f₁) (J := fun f' =>
        r.LoopInv (Caps.prog pp P.N) f' ∧ f'.getSc FP.RN.k = f.getSc FP.RN.k + 1) (by
        refine ⟨?_, by simp [Frame.getSc_setSc, evalE, hk1]⟩
        simpa [evalE] using hJ')
    simp only [evalE] at this hview ⊢
    rw [hview, ← hk1] at *
    exact this

end Trial

end IntegerFactorization
