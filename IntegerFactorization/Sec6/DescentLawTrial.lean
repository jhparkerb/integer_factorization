import IntegerFactorization.Sec6.DescentLawNodeBase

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

end FP

end IntegerFactorization
