import IntegerFactorization.Sec6.Descent
import IntegerFactorization.Model.Prob

/-!
# The capped descent law (program-semantics work, Sec. 6)

`DescCtx.descentTree` draws `a ∼ Unif(Λ_{q,r_q} ∩ B_q)` exactly and flips exact `Bernoulli(p_acc)`
coins. The program caps every elementary draw (Def. 4.5, Def. 6.1: `⌈10⁴(L̂₁+1)³⌉` proposals per
box draw, `⌈10(L̂₁+1)²⌉` attempts per Bernoulli coin); a draw that times out makes the trial `FAIL`.
This file defines the law `descentTreeCap` of that capped descent, step by step as `descentTree`,
with the timeouts as parameters (`Caps`), and bounds its distance to `descentTree`
(`descentTreeCap_close`): the program law is the image of `descentTreeCap`
(`Sec6/DescentLawProg.lean`).
-/

namespace IntegerFactorization

open Real Polynomial

/-- The timeout budget of one `DescentTree` call: `exp(−(ln N)²)`. Each capped elementary draw
times out with probability `≤ 2^{−10(ln N)²}` and a call makes at most
`exp((ln ln N)²) · L_N(1/3, 2.06) · (ln N)^{O(1)}` draws. -/
noncomputable def descentCapLoss (N : ℕ) : ℝ := exp (-(log N) ^ 2)

/-- A draw that times out (`none`) with probability `τ`, and otherwise follows `d`. -/
def Dist.timeout {α : Type} (τ : ℝ) (d : Dist α) : Dist (Option α) :=
  ⟨(τ, none) :: d.atoms.map fun x => ((1 - τ) * x.1, some x.2)⟩

/-- Timeout probabilities of the capped draws of the program: `box q rq` for the capped draw
`a ∼ Unif(Λ_{q,r_q} ∩ B_q)`, `bern den` for the capped coin `Bernoulli(num/den)`. -/
structure Caps where
  box : ℕ → ℕ → ℝ
  bern : ℕ → ℝ
  /-- The number of trials of the window loop at `(q, κ)` chosen by the program (the output of the
  leaf `ttry`; a window value, see `CapData.tn`). -/
  Tn : ℕ → ℝ → ℕ

/-- A capped draw from `d` followed by `F`: with probability `τ` the draw times out and the
result is `dflt`. -/
noncomputable def Dist.bindCap {α β : Type} (τ : ℝ) (d : Dist α) (dflt : Dist β) (F : α → Dist β) :
    Dist β :=
  (Dist.timeout τ d).bind fun o => o.elim dflt F

/-- The invariant of the special prime `q` of a node and its residue `r_q`: a prime in
`(B, Q₀]` with `r_q < q`. -/
def QOK (P : Params) (q rq : ℕ) : Prop := q.Prime ∧ P.B < q ∧ q ≤ P.Q0 ∧ rq < q

/-- `cp` has all timeout probabilities in `[0, 1]`, those of the box draws at most `δ` at nodes
`(q, r_q)` with `QOK` and non-skewed (where the proposal accepts with probability `≥ 1/825`), and
those of the coins at most `δ` (for `den ≥ 1`: at `den = 0` the program's coin never
terminates; Generalised (2026-11-27, `1 ≤ den →` added) — the original was false at `den = 0`,
which is never used). -/
def Caps.Good (P : Params) (cp : Caps) (δ : ℝ) : Prop :=
  (∀ q rq, 0 ≤ cp.box q rq ∧ cp.box q rq ≤ 1) ∧ (∀ den, 0 ≤ cp.bern den ∧ cp.bern den ≤ 1) ∧
  (∀ q rq, QOK P q rq → P.NonSkewed q rq → cp.box q rq ≤ δ) ∧ ∀ den, 1 ≤ den → cp.bern den ≤ δ

namespace DescCtx

variable (X : DescCtx)

/-- The children `(side, p)` of an accepted node, in the order `algNode` visits them. -/
noncomputable def kidsOf (ι : Side) (q j : ℕ) (w : ℤ × ℤ) : List (Side × ℕ) :=
  ((childPrimes (X.Cside ι q w ι) X.C.P.B (X.C.P.ycap j) (X.cds ι)).map fun p => (ι, p)) ++
  ((childPrimes (X.Cside ι q w ι.other) X.C.P.B (X.C.P.ycap j) (X.cds ι.other)).map
    fun p => (ι.other, p))

open Classical in
/-- One trial of `AlgNode(ι, q, r_q; H)` in bucket `j` (Definition 4.5(2), the three bullets). -/
noncomputable def nodeTrialCap (cp : Caps) (ι : Side) (j q rq : ℕ) (H : List HEntry) :
    Dist (TrialStep (ℤ × ℤ)) :=
  let P := X.C.P
  let box := P.latBox q rq
  if ¬ box.Nonempty then Dist.pure .fail else
  Dist.bindCap (cp.box q rq) (Dist.uniform box) (Dist.pure .fail) fun w =>
    if Int.gcd w.1 w.2 ≠ 1 then Dist.pure .skip else
    let g := Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) P.N
    if 1 < g ∧ g < P.N then Dist.pure (.split g) else
    if g = P.N then Dist.pure .skip else
    let D := ancData q rq H
    if ¬ ((∀ t, 1 ≤ D.Δ t w ∧ D.Δ t w ≤ P.sqrtHalf) ∧ w ∈ P.Aalg X.C.g₀ X.C.g₁ D) then
      Dist.pure .skip else
    if ¬ (q : ℤ) ∣ X.fs ι w then Dist.pure .skip else
    let Cι := X.fs ι w / q
    let Cι' := X.fs ι.other w
    if ¬ (1 ≤ Cι ∧ Cι ≤ P.sqrtHalf ∧ 1 ≤ Cι' ∧ Cι' ≤ P.sqrtHalf) then Dist.pure .skip else
    let t := X.tunedNode j q w
    if t.1.2 < 2 ^ 100 ∨ t.2.2 < 2 ^ 100 then Dist.pure .skip else
    let pacc : ℝ := (wt t.1.2 t.1.1 Cι : ℝ) * (wt t.2.2 t.2.1 Cι' : ℝ)
    Dist.bindCap (cp.bern ((wt t.1.2 t.1.1 Cι).den * (wt t.2.2 t.2.1 Cι').den)) (coin pacc)
      (Dist.pure .fail) fun b => Dist.pure (if b then .accept w else .skip)


open Classical in
/-- The part of `AlgNode` after an accepted trial `w` (Definition 4.5(2), last bullets), with the
recursive call `rec` of the children as a parameter. -/
noncomputable def algAcceptG (rec : Side → ℕ → ℕ → List HEntry → ℤ → Dist (DOut (List NodeRec)))
    (ι : Side) (q j : ℕ) (H : List HEntry) (σ : ℤ) (w : ℤ × ℤ) : Dist (DOut (List NodeRec)) :=
  if j + 3 ≤ X.C.P.J then
    DOut.bindD (DOut.seqList (X.kidsOf ι q j w) fun k =>
        X.childGate k.2 w (rec k.1 k.2 (childRes k.2 w)
          (H ++ [(w, X.fs .one w, X.fs .two w)]) (if k.1 = ι then -σ else σ)))
      fun rs => Dist.pure (.ok (⟨ι, w, σ⟩ :: rs))
  else Dist.pure (.ok [⟨ι, w, σ⟩])

open Classical in
/-- **`AlgNode(ι, q, r_q; H)`** with sign `σ_par` (Definition 4.5(2)); `fuel` bounds the depth. -/
noncomputable def algNodeCap (cp : Caps) :
    ℕ → Side → ℕ → ℕ → List HEntry → ℤ → Dist (DOut (List NodeRec))
  | 0, _, _, _, _, _ => Dist.pure .fail
  | fuel + 1, ι, q, rq, H, σ =>
    let P := X.C.P
    let g := Nat.gcd q P.N
    if 1 < g ∧ g < P.N then Dist.pure (.split g) else
    if g = P.N then Dist.pure .fail else
    if ¬ X.nodeChecks ι q rq H then Dist.pure .fail else
    let j := P.bucket q
    DOut.bindD (trialLoop (cp.Tn q 2) (X.nodeTrialCap cp ι j q rq H))
      (X.algAcceptG (algNodeCap cp fuel) ι q j H σ)

open Classical in
/-- One trial of the root step (Definition 4.5(1)); accepts `(a₀, n_rat)`. -/
noncomputable def rootTrialCap (cp : Caps) (q₀ : ℕ) : Dist (TrialStep ((ℤ × ℤ) × ℤ)) :=
  let P := X.C.P
  let box := P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)
  if ¬ box.Nonempty then Dist.pure .fail else
  Dist.bindCap (cp.box q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)) (Dist.uniform box) (Dist.pure .fail)
    fun w =>
    if Int.gcd w.1 w.2 ≠ 1 then Dist.pure .skip else
    let g := Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) P.N
    if 1 < g ∧ g < P.N then Dist.pure (.split g) else
    if g = P.N then Dist.pure .skip else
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
/-- The part of `DescentTree` after an accepted root trial `x`, with the call of `AlgNode` at the
root's children (fuel `J`) as a parameter. -/
noncomputable def rootAcceptG (rec : Side → ℕ → ℕ → List HEntry → ℤ → Dist (DOut (List NodeRec)))
    (x : (ℤ × ℤ) × ℤ) : Dist (DOut DescRel) :=
  DOut.bindD (DOut.seqList (childPrimes (X.fs .one x.1) X.C.P.B (X.C.P.Y 2) (X.cds .one)) fun p =>
      X.childGate p x.1 (rec .one p (childRes p x.1) [(x.1, X.fs .one x.1, X.fs .two x.1)] 1))
    fun rs => Dist.pure (.ok ⟨x.1, x.2, rs⟩)

open Classical in
/-- **`DescentTree(q₀)`** (Definition 4.5(1)). Preconditions (not checked):
`gcd(c_{1,d} c_{2,d}, N) = 1`, `q₀ ∈ P₀(g₀, g₁)`, `q₀ ∤ c_{1,d} c_{2,d}`. -/
noncomputable def descentTreeCap (cp : Caps) (q₀ : ℕ) : Dist (DOut DescRel) :=
  let P := X.C.P
  if ¬ P.NonSkewed q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀) then Dist.pure .fail else
  DOut.bindD (trialLoop (cp.Tn q₀ 2.75) (X.rootTrialCap cp q₀))
    (X.rootAcceptG (X.algNodeCap cp P.J))

end DescCtx

end IntegerFactorization
