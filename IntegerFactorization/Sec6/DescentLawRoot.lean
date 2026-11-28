import IntegerFactorization.Sec6.DescentLawRootBase
import IntegerFactorization.Sec6.DescentLawNode
import IntegerFactorization.Sec6.DescentLawRootAccept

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

/-! ### Invariant lemmas -/

/-- The registers pinned by `LoopInv` and not written by the trial body. -/
def keyScR : List ℕ := RC.loadScs ++ [FP.RN.T, FP.RN.E, FP.RN.k, FP.RN.res]

/-- A frame agreeing with a `res = 0` frame of `LoopInv` outside the scratch registers is a
`LoopInv` frame with `res = 0` and the same counter, provided `0 ≤ g`. -/
theorem RC.LoopInv.of_pres {r : RC} {cp : Caps} {f f' : Frame} {ss as : List ℕ}
    (h : r.LoopInv cp f) (hres : f.getSc FP.RN.res = 0) (hp : Pres ss as f f')
    (hss : ∀ y ∈ keyScR, y ∉ ss) (has : ∀ a ∈ RC.loadArs, a ∉ as)
    (hg : 0 ≤ f'.getSc FP.RN.g) :
    r.LoopInv cp f' ∧ f'.getSc FP.RN.res = 0 ∧ f'.getSc FP.RN.k = f.getSc FP.RN.k := by
  have key : ∀ y ∈ keyScR, f'.getSc y = f.getSc y := fun y hy => hp.1 y (hss y hy)
  have kT := key FP.RN.T (by simp [keyScR])
  have kE := key FP.RN.E (by simp [keyScR])
  have kk' := key FP.RN.k (by simp [keyScR])
  have kres := key FP.RN.res (by simp [keyScR])
  obtain ⟨hl, hT, hEr, hk0, hg0, -, -, -⟩ := h
  have hl' : r.Load f' :=
    RC.Load.of_pres hl hp (fun x hx => hss x (List.mem_append_left _ hx)) has
  refine ⟨⟨hl', ?_, ?_, ?_, hg, Or.inl ?_, fun h => ?_, fun h => ?_⟩, ?_, ?_⟩
  · rw [kT]; exact hT
  · rw [kE]; exact hEr
  · rw [kk']; exact hk0
  · rw [kres]; exact hres
  · rw [kres, hres] at h; exact absurd h (by decide)
  · rw [kres, hres] at h; exact absurd h (by decide)
  · rw [kres]; exact hres
  · rw [kk']

theorem RC.Load.setSc {r : RC} {f : Frame} {x : ℕ} (v : ℤ) (hx : x ∉ RC.loadScs)
    (h : r.Load f) : r.Load (f.setSc x v) :=
  RC.Load.of_pres h (Pres.setSc x v f)
    (fun y hy hyx => hx (by rw [List.mem_singleton] at hyx; subst hyx; exact hy))
    (fun a _ => by simp)

/-- `res := 2` (the trial fails) preserves `LoopInv`. -/
theorem RC.LoopInv.setRes2 {r : RC} {cp : Caps} {f : Frame} (h : r.LoopInv cp f) :
    r.LoopInv cp (f.setSc FP.RN.res 2) := by
  obtain ⟨hl, hT, hEr, hk0, hg0, -, -, -⟩ := h
  have hne : ∀ x, x ≠ FP.RN.res → (f.setSc FP.RN.res 2).getSc x = f.getSc x :=
    fun x hx => by simp [Frame.getSc_setSc, hx]
  refine ⟨RC.Load.setSc _ (by decide) hl, ?_, ?_, ?_, ?_, Or.inr (Or.inr (Or.inl ?_)),
    fun h => ?_, fun h => ?_⟩
  · rw [hne _ (by decide)]; exact hT
  · rw [hne _ (by decide)]; exact hEr
  · rw [hne _ (by decide)]; exact hk0
  · rw [hne _ (by decide)]; exact hg0
  · simp [Frame.getSc_setSc]
  · simp [Frame.getSc_setSc] at h
  · simp [Frame.getSc_setSc] at h

/-- `res := 3` with `1 < g < N` (the trial splits) preserves `LoopInv`. -/
theorem RC.LoopInv.setRes3 {r : RC} {cp : Caps} {f : Frame} (h : r.LoopInv cp f)
    (hg : 1 < f.getSc FP.RN.g ∧ f.getSc FP.RN.g < r.C.P.N) :
    r.LoopInv cp (f.setSc FP.RN.res 3) := by
  obtain ⟨hl, hT, hEr, hk0, hg0, -, -, -⟩ := h
  have hne : ∀ x, x ≠ FP.RN.res → (f.setSc FP.RN.res 3).getSc x = f.getSc x :=
    fun x hx => by simp [Frame.getSc_setSc, hx]
  refine ⟨RC.Load.setSc _ (by decide) hl, ?_, ?_, ?_, ?_, Or.inr (Or.inr (Or.inr ?_)),
    fun h => ?_, fun _ => ?_⟩
  · rw [hne _ (by decide)]; exact hT
  · rw [hne _ (by decide)]; exact hEr
  · rw [hne _ (by decide)]; exact hk0
  · rw [hne _ (by decide)]; exact hg0
  · simp [Frame.getSc_setSc]
  · simp [Frame.getSc_setSc] at h
  · rw [hne _ (by decide)]; exact hg

/-- `k := v` (`v ≥ 0`) preserves `LoopInv`. -/
theorem RC.LoopInv.setK {r : RC} {cp : Caps} {f : Frame} (h : r.LoopInv cp f) (v : ℤ)
    (hv : 0 ≤ v) : r.LoopInv cp (f.setSc FP.RN.k v) := by
  obtain ⟨hl, hT, hEr, hk0, hg0, hr0, hacc, hspl⟩ := h
  have hne : ∀ x, x ≠ FP.RN.k → (f.setSc FP.RN.k v).getSc x = f.getSc x :=
    fun x hx => by simp [Frame.getSc_setSc, hx]
  have hl' : r.Load (f.setSc FP.RN.k v) := RC.Load.setSc _ (by decide) hl
  refine ⟨hl', ?_, ?_, by simpa using hv, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [hne _ (by decide)]; exact hT
  · rw [hne _ (by decide)]; exact hEr
  · rw [hne _ (by decide)]; exact hg0
  · simpa [Frame.getSc_setSc] using hr0
  · have h' : f.getSc FP.RN.res = 1 := by simpa [Frame.getSc_setSc] using h
    have hA := hacc h'
    obtain ⟨-, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hA
    refine ⟨hl', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Frame.getSc_setSc] using a1
    · simpa [Frame.getSc_setSc] using a2
    · simpa [Frame.getSc_setSc] using a3
    · simpa [Frame.getSc_setSc] using a4
    · simpa [Frame.getSc_setSc] using a5
    · simpa [Frame.getSc_setSc] using a6
    · simpa [Frame.getSc_setSc] using a7
    · simpa [Frame.getSc_setSc] using a8
    · simpa using a9
  · have h' : f.getSc FP.RN.res = 3 := by simpa [Frame.getSc_setSc] using h
    simpa [Frame.getSc_setSc] using hspl h'

theorem rlsView_succ (r : RC) (cp : Caps) (f : Frame) (hf : r.LoopInv cp f) :
    rlsView (f.setSc FP.RN.k (f.getSc FP.RN.k + 1)) =
      lsOfStepG (f.getSc FP.RN.k).toNat (rtview f) := by
  have hk0 : 0 ≤ f.getSc FP.RN.k := hf.2.2.2.1
  have e : ((f.getSc FP.RN.k + 1).toNat) = (f.getSc FP.RN.k).toNat + 1 := by omega
  have hne : ∀ x, x ≠ FP.RN.k → (f.setSc FP.RN.k (f.getSc FP.RN.k + 1)).getSc x = f.getSc x :=
    fun x hx => by simp [Frame.getSc_setSc, hx]
  unfold rlsView rtview
  rw [hne FP.RN.res (by decide), hne FP.RN.a (by decide), hne FP.RN.b (by decide),
    hne FP.RN.g (by decide), hne FP.RN.nrat (by decide)]
  simp only [Frame.getSc_setSc, ite_true, e]
  split_ifs <;> simp [lsOfStepG]

theorem rlsView_of_res0 (f : Frame) (h : f.getSc FP.RN.res = 0) :
    rlsView f = ((f.getSc FP.RN.k).toNat, none) := by
  simp [rlsView, h]

theorem rlsView_snd_none (f : Frame) : (rlsView f).2 = none ↔ f.getSc FP.RN.res = 0 := by
  unfold rlsView
  split_ifs <;> simp_all

/-! ### The root trial: tiers of the model -/

namespace DescCtx

open Classical in
/-- Root tier 2: the range checks, `tuned`, `wt`, the dyadic-prime test, and the coin. -/
noncomputable def rt2 (X : DescCtx) (cp : Caps) (q₀ : ℕ) (w : ℤ × ℤ) :
    Dist (TrialStep ((ℤ × ℤ) × ℤ)) :=
  let P := X.C.P
  let nrat := (w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀
  let nalg := X.fs .one w
  let nalg' := X.fs .two w
  if ¬ (1 ≤ nrat ∧ nrat ≤ P.sqrtHalf ∧ 1 ≤ nalg ∧ nalg ≤ P.sqrtHalf ∧ 1 ≤ nalg' ∧
    nalg' ≤ P.sqrtHalf) then Dist.pure .skip else
  let tr := P.tuned (nrat : ℚ) P.J
  let ta := X.C.tuned0 w
  if tr.2 < 2 ^ 100 ∨ ta.2 < 2 ^ 100 then Dist.pure .skip else
  if ¬ (0 < wt tr.2 tr.1 nrat ∧ ∀ p ∈ dyadicPrimes tr.2, nrat.toNat.factorization p ≤ 1) then
    Dist.pure .skip else
  Dist.bindCap (cp.bern (wt ta.2 ta.1 nalg).den) (coin (wt ta.2 ta.1 nalg : ℝ)) (Dist.pure .fail)
    fun b => Dist.pure (if b then .accept (w, nrat) else .skip)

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

/-- Root tier 2 (after `g`): `n_rat`, `f₁(a, b)`, `f₂(a, b)`, the range checks, `FactorPos`,
`tuned`, `wt`, the dyadic-prime test, and the coin. -/
def pR2 (L : LibIx) : Stmt :=
  seqs [
    .assign nrat (.div (V X) (V q)),
    formEvalS L (C 0) nalg, formEvalS L (C 1) nalg2,
    when (andE (andE (inRange nrat) (inRange nalg)) (inRange nalg2)) (seqs [
      callA Idx.factorPos [nrat] facs, callA Idx.factorPos [nalg] facC,
      callA L.tuned [N, nrat, one, J] tmp,
      .assign u1 (ix tmp (C 0)), .assign y1 (ix tmp (C 1)),
      powMS, .assign kk (C 2), callA L.tuned [N, X, one, kk] tmp,
      .assign u2 (ix tmp (C 0)), .assign y2 (ix tmp (C 1)),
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
            (when (.eq (ix tmp (C 0)) (C 1)) (.assign res (C 1)))])])])]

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

/-- The invariant of the root trial body: `LoopInv` and the counter fixed at `k0`. -/
def TJr (r : RC) (cp : Caps) (k0 : ℤ) (f : Frame) : Prop :=
  r.LoopInv cp f ∧ f.getSc FP.RN.k = k0

/-- Start of a root trial after the draw: `res = 0` and `(a, b) = w`. -/
def TBr (r : RC) (cp : Caps) (k0 : ℤ) (w : ℤ × ℤ) (f : Frame) : Prop :=
  TJr r cp k0 f ∧ f.getSc FP.RN.res = 0 ∧ f.getSc FP.RN.a = w.1 ∧ f.getSc FP.RN.b = w.2

/-- **The root draw** (`drawS`): the capped uniform draw on the box `Λ_{q₀, r^{rat}} ∩ B_{q₀}`,
`Dist.timeout` of the uniform law with the timeout `cp.box q₀ r^{rat}` of `Caps.prog` (leaf
`boxProp`, `NodeEnv.box`). Only `got, att, a, b, tmp` change. The root analogue of `stage_draw`
(Sec6/DescentLawTrial.lean, `draw_body` + `stage_draw`, ~300 lines, with `n.q ↦ r.q₀`,
`n.rq ↦ r.rq`, `TJ n ↦ TJr r`, `LoopInv.of_pres ↦ RC.LoopInv.of_pres`). -/
theorem stage_rdraw {P : Params} (hE : NodeEnv pp P) (hpp : P = pp.toParams P.N)
    (r : RC) (hP : r.C.P = P) (hQ : QOK P r.q₀ r.rq) (hns : P.NonSkewed r.q₀ r.rq) (k0 : ℤ)
    (f : Frame) (hf : TJr r (Caps.prog pp P.N) k0 f) (hres : f.getSc FP.RN.res = 0) :
    Stage (PR pp) (FP.drawS (LIx pp)) f
      (fun f' => TJr r (Caps.prog pp P.N) k0 f' ∧ f'.getSc FP.RN.res = 0 ∧
        (f'.getSc FP.RN.got ≠ 0 → (f'.getSc FP.RN.a, f'.getSc FP.RN.b) ∈ P.latBox r.q₀ r.rq))
      (fun f' => if f'.getSc FP.RN.got = 0 then none
        else some (f'.getSc FP.RN.a, f'.getSc FP.RN.b))
      (Dist.timeout ((Caps.prog pp P.N).box r.q₀ r.rq) (Dist.uniform (P.latBox r.q₀ r.rq))) := by
  sorry

/-- **Root tier 2** (`pR2`): `n_rat = X / q₀`, `n_alg = f₁(a, b)`, `n′_alg = f₂(a, b)` (leaf
`formEval`, `det_formEval`), the range checks, `FactorPos(n_rat)`, `FactorPos(n_alg)` (by `hF`:
the arguments are `≤ ⌊½√N⌋ < N`), `tuned` ×2 (leaf `tuned` with `x = n_rat ≥ 1`, `y = 1`, resp.
`x = M a^d ≥ 1` by `M_pos` and `a ≥ 1`), `wt` ×2 (leaf `wt`), the loop over the factorization of
`n_rat` (primes in `(y₁/2, y₁]` with exponent `> 1` clear `ok`: `dyadicPrimes`), and the coin
(`bernP_lawSpec`, matched to `coin`). `hX` records that `X = a g₁ - b g₀` (set by tier 1). -/
theorem stage_RT2 {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (r : RC) (hP : r.C.P = P) (hQ : QOK P r.q₀ r.rq) (hns : P.NonSkewed r.q₀ r.rq)
    (k0 : ℤ) (w : ℤ × ℤ) (hw : w ∈ P.latBox r.q₀ r.rq) (hg1 : Int.gcd w.1 w.2 = 1)
    (f : Frame) (hf : TBr r (Caps.prog pp P.N) k0 w f)
    (hX : f.getSc FP.RN.X = w.1 * r.C.g₁ - w.2 * r.C.g₀) :
    Stage (PR pp) (FP.pR2 (LIx pp)) f (TJr r (Caps.prog pp P.N) k0) rtview
      (DescCtx.rt2 r.X (Caps.prog pp P.N) r.q₀ w) := by
  sorry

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
  unfold DescCtx.rt0 DescCtx.rt1 DescCtx.rt2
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
