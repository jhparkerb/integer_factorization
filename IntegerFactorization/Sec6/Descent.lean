import IntegerFactorization.Sec6.Dist
import IntegerFactorization.Sec4.Concentration

/-!
# Definition 4.5 — `DescentTree` and `AlgNode`, abstract version (PDF pp. 38–39), item D4.5

The bounded-budget randomized descent tree, written as a probabilistic program in the monad
`Dist` (`Sec6/Dist.lean`), step by step as in Definition 4.5. It is the object of Lemma 4.6(2)
and of the abstract outer phase (`Sec6/Phase.lean`); the capped algorithm over `Comp`
(`DescCtx.descentTreeC`, Sec6/DescentTreeComp.lean) is compared with it trial by trial
(`nodeTrialC_trialLE`, Sec6/NodeTrialC.lean).

Modelling choices (deviations from the paper's text):
* **Exact draws.** `a ∼ Unif(Λ_{q,r_q} ∩ B_q)` is an exact uniform draw (`FAIL` if the set is
  empty); the paper's cap of `⌈10⁴(L̂₁+1)³⌉` proposals and of `⌈10(L̂₁+1)²⌉` attempts per
  elementary draw only adds a timeout probability `o(1)` that belongs to the refinement step.
  `Bernoulli(p_acc)` is exact (`p_acc ∈ [0,1]` by Lemma 3.5(1); the coin clamps `p` to `[0,1]`;
  for `p ≤ 0` it has the single atom `false`, so that every `true` atom has positive mass: the
  collector `Blind.ofDist` also indexes zero-weight atoms, and `Dist.All` is over all atoms).
* **`FactorPos`.** `Factor` is zero-error, so its output is the true factorization; the abstract
  descent reads factorizations directly. Costs are not modelled here (Lemma 4.6(1) is a cost
  statement about the program).
* **Signs.** Each visited `AlgNode` records `(ι, a, σ_par)`, where `σ_par` is the sign carried by
  the parent's side-`ι` factor relative to the root (root sign `+1`); Step 3(c) of
  Definition 6.1 multiplies by the root's sign `±1` and appends `(a, −σ_par)` to side `ι` and
  `(a, +σ_par)` to side `ι′`.
* **Recursion.** `AlgNode` carries a fuel `J` (each level raises the bucket index by `≥ 2`,
  so the depth is `≤ ⌈J/2⌉` and the fuel never runs out under `ParamsValid`; out of fuel
  returns `FAIL`). Children are visited side `ι` first, then `ι′`, primes in increasing order.
-/

namespace IntegerFactorization

open Real Polynomial

/-- `f̃_{c̃}(X) = X^d + ∑_{i<d} cᵢ c_d^{d−1−i} Xⁱ`. -/
noncomputable def PolyCtx.ftil (C : PolyCtx) (c : C.Vec) : ℤ[X] :=
  X ^ C.d + ∑ i : Fin (C.d + 1), if (i : ℕ) < C.d then
    Polynomial.C (C.coeff c i * C.coeff c (Fin.last _) ^ (C.d - 1 - i)) * X ^ (i : ℕ) else 0

/-- `c_{ι,d}`. -/
def PolyCtx.cd (C : PolyCtx) (c : C.Vec) : ℤ := C.coeff c (Fin.last _)

/-- The two sides `ι ∈ {1, 2}`. -/
inductive Side
  | one
  | two
  deriving DecidableEq

/-- `ι′ = 3 − ι`. -/
def Side.other : Side → Side
  | .one => .two
  | .two => .one

/-- Outcome of `DescentTree` / `AlgNode`: `FAIL`, `SPLIT(g)`, or success with data. -/
inductive DOut (α : Type)
  | fail
  | split (g : ℕ)
  | ok (a : α)

/-- Outcome of one trial of a trial loop. -/
inductive TrialStep (α : Type)
  | skip
  | fail
  | split (g : ℕ)
  | accept (a : α)

namespace DOut

variable {α β : Type}

/-- Continue on success; propagate `FAIL` and `SPLIT` immediately. -/
def bindD (d : Dist (DOut α)) (f : α → Dist (DOut β)) : Dist (DOut β) :=
  Dist.bind d fun
    | .fail => Dist.pure .fail
    | .split g => Dist.pure (.split g)
    | .ok a => f a

/-- Run `f` on the elements of `l` in order, concatenating the results; stop at the first
`FAIL` or `SPLIT`. -/
def seqList {γ : Type} (l : List γ) (f : γ → Dist (DOut (List β))) : Dist (DOut (List β)) :=
  match l with
  | [] => Dist.pure (.ok [])
  | x :: xs => bindD (f x) fun r => bindD (seqList xs f) fun rs => Dist.pure (.ok (r ++ rs))

end DOut

/-- "Repeat up to `T` independent trials": exit on the first accept (or `FAIL`/`SPLIT`);
`FAIL` if no trial accepts. -/
def trialLoop {α : Type} : ℕ → Dist (TrialStep α) → Dist (DOut α)
  | 0, _ => Dist.pure .fail
  | T + 1, tr => Dist.bind tr fun
    | .skip => trialLoop T tr
    | .fail => Dist.pure .fail
    | .split g => Dist.pure (.split g)
    | .accept a => Dist.pure (.ok a)

/-- An exact `Bernoulli(p)` coin (`p` clamped to `[0, 1]`). -/
noncomputable def coin (p : ℝ) : Dist Bool :=
  if 0 < p then Dist.bernoulli (min 1 p) else Dist.pure false

/-- History entry `(a*_t, y*_{t,1}, y*_{t,2})`. -/
abbrev HEntry := (ℤ × ℤ) × ℤ × ℤ

/-- A visited algebraic node: side `ι`, accepted pair `a`, and the sign `σ_par` of the parent's
side-`ι` factor relative to the root. -/
structure NodeRec where
  side : Side
  a : ℤ × ℤ
  σ : ℤ
  deriving DecidableEq

/-- Output of a successful `DescentTree(q₀)`: the root pair `a₀`, `n_rat = (a₀g₁ − b₀g₀)/q₀`, and
the visited algebraic nodes. -/
structure DescRel where
  a0 : ℤ × ℤ
  nrat : ℤ
  nodes : List NodeRec
  deriving DecidableEq

/-- The data of a descent: the §4 context and the two polynomials `c̃⁽¹⁾, c̃⁽²⁾`. -/
structure DescCtx where
  C : PolyCtx
  c₁ : C.Vec
  c₂ : C.Vec

namespace Params

variable (P : Params)

open Classical in
/-- The bucket index `j` with `q ∈ I_j` (`J` if there is none). -/
noncomputable def bucket (q : ℕ) : ℕ :=
  if h : ∃ j, j < P.J ∧ P.InBucket j q then Nat.find h else P.J

/-- `T_try(q, κ)` (`κ = 2.75` at the root, `2.00` at algebraic nodes): the computed trial-loop
length, any value in the window `[TtryLo, 2·TtryLo]` (`Params.Spec.Ttry_win`; deviation (g) of
`docs/DEVIATIONS.md`: the exact ceiling of a real involving `exp` of a rational is not
computable). -/
def Ttry (q : ℕ) (κ : ℝ) : ℕ := P.Tfun q κ

/-- `⌊½√N⌋`. -/
def sqrtHalf : ℕ := Nat.sqrt P.N / 2

end Params

namespace DescCtx

variable (X : DescCtx)

/-- `c̃⁽ι⁾`. -/
def vec : Side → X.C.Vec
  | .one => X.c₁
  | .two => X.c₂

/-- `f_ι(a) = f_{c̃⁽ι⁾}(a, b)`. -/
def fs (ι : Side) (w : ℤ × ℤ) : ℤ := X.C.f (X.vec ι) w.1 w.2

/-- `c_{ι,d}`. -/
def cds (ι : Side) : ℤ := X.C.cd (X.vec ι)

open Classical in
/-- Primes `p ∈ (lo, hi]` with `p ∣ n`, `p ∤ c` and `v_p(n)` odd, in increasing order. -/
noncomputable def childPrimes (n : ℤ) (lo hi : ℕ) (c : ℤ) : List ℕ :=
  ((Finset.Ioc lo hi : Finset ℕ).filter fun p : ℕ =>
    p.Prime ∧ (p : ℤ) ∣ n ∧ ¬ (p : ℤ) ∣ c ∧ Odd (n.natAbs.factorization p)).sort (· ≤ ·)

/-- The residue `a b⁻¹ mod p` of a child. -/
def childRes (p : ℕ) (w : ℤ × ℤ) : ℕ := ((w.1 : ZMod p) * (w.2 : ZMod p)⁻¹).val

/-- Gate before a child call: `g* = gcd(p, N)` (`SPLIT` if proper, `FAIL` if `N`), then
`p ∤ b` (else `FAIL`), then `call`. -/
noncomputable def childGate {β : Type} (p : ℕ) (w : ℤ × ℤ) (call : Dist (DOut β)) :
    Dist (DOut β) :=
  let g := Nat.gcd p X.C.N
  if 1 < g ∧ g < X.C.N then Dist.pure (.split g)
  else if g = X.C.N then Dist.pure .fail
  else if (p : ℤ) ∣ w.2 then Dist.pure .fail
  else call

/-- The ancestor data of a node (`y*_t = y*_{t,1} y*_{t,2}`). -/
def ancData (q rq : ℕ) (H : List HEntry) : AncestorData :=
  ⟨q, rq, H.length, fun t => (H[t]).1, fun t => ((H[t]).2.1 * (H[t]).2.2).toNat⟩

/-- `y*_{t,ι}`. -/
def hy (ι : Side) (e : HEntry) : ℤ :=
  match ι with
  | .one => e.2.1
  | .two => e.2.2

/-- The checks of `AlgNode` before its trials: `(q, r_q)` non-skewed, `q ∤ y*_{t,ι′}`, and
`q ∤ |b*_{t₁} a*_{t₂} − a*_{t₁} b*_{t₂}|` (`t₁ < t₂`). -/
def nodeChecks (ι : Side) (q rq : ℕ) (H : List HEntry) : Prop :=
  X.C.P.NonSkewed q rq ∧ (∀ e ∈ H, ¬ (q : ℤ) ∣ hy ι.other e) ∧
    ∀ t₁ t₂ : Fin H.length, t₁ < t₂ →
      ¬ (q : ℤ) ∣ ((H[t₁]).1.2 * (H[t₂]).1.1 - (H[t₁]).1.1 * (H[t₂]).1.2)

/-- `C_s` at a node on side `ι` with special prime `q`: `f_ι(a)/q` for `s = ι`, `f_{ι′}(a)`
for `s = ι′`. -/
def Cside (ι : Side) (q : ℕ) (w : ℤ × ℤ) (s : Side) : ℤ :=
  if s = ι then X.fs ι w / q else X.fs s w

/-- Tuned parameters `(u_{s,a}, y_{s,a})` at a node in bucket `j` (as in Lemma 4.4(1)):
`s = 1` for `(M a^d / q, y(j))`, `s = 2` for `(M a^d, y(j))`. -/
noncomputable def tunedNode (j q : ℕ) (w : ℤ × ℤ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (X.C.P.tuned ((X.C.P.M : ℚ) * (w.1 : ℚ) ^ X.C.d / q) (min (j + 2) X.C.P.J),
    X.C.P.tuned ((X.C.P.M : ℚ) * (w.1 : ℚ) ^ X.C.d) (min (j + 2) X.C.P.J))

open Classical in
/-- One trial of `AlgNode(ι, q, r_q; H)` in bucket `j` (Definition 4.5(2), the three bullets). -/
noncomputable def nodeTrial (ι : Side) (j q rq : ℕ) (H : List HEntry) :
    Dist (TrialStep (ℤ × ℤ)) :=
  let P := X.C.P
  let box := P.latBox q rq
  if ¬ box.Nonempty then Dist.pure .fail else
  Dist.bind (Dist.uniform box) fun w =>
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
    Dist.map (fun b => if b then .accept w else .skip) (coin pacc)

open Classical in
/-- **`AlgNode(ι, q, r_q; H)`** with sign `σ_par` (Definition 4.5(2)); `fuel` bounds the depth. -/
noncomputable def algNode : ℕ → Side → ℕ → ℕ → List HEntry → ℤ → Dist (DOut (List NodeRec))
  | 0, _, _, _, _, _ => Dist.pure .fail
  | fuel + 1, ι, q, rq, H, σ =>
    let P := X.C.P
    let g := Nat.gcd q P.N
    if 1 < g ∧ g < P.N then Dist.pure (.split g) else
    if g = P.N then Dist.pure .fail else
    if ¬ X.nodeChecks ι q rq H then Dist.pure .fail else
    let j := P.bucket q
    DOut.bindD (trialLoop (P.Ttry q 2) (X.nodeTrial ι j q rq H)) fun w =>
      let me : NodeRec := ⟨ι, w, σ⟩
      if j + 3 ≤ P.J then
        let kids : List (Side × ℕ) :=
          ((childPrimes (X.Cside ι q w ι) P.B (P.ycap j) (X.cds ι)).map fun p => (ι, p)) ++
          ((childPrimes (X.Cside ι q w ι.other) P.B (P.ycap j) (X.cds ι.other)).map
            fun p => (ι.other, p))
        DOut.bindD (DOut.seqList kids fun k =>
            X.childGate k.2 w (algNode fuel k.1 k.2 (childRes k.2 w)
              (H ++ [(w, X.fs .one w, X.fs .two w)]) (if k.1 = ι then -σ else σ)))
          fun rs => Dist.pure (.ok (me :: rs))
      else Dist.pure (.ok [me])

open Classical in
/-- One trial of the root step (Definition 4.5(1)); accepts `(a₀, n_rat)`. -/
noncomputable def rootTrial (q₀ : ℕ) : Dist (TrialStep ((ℤ × ℤ) × ℤ)) :=
  let P := X.C.P
  let box := P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)
  if ¬ box.Nonempty then Dist.pure .fail else
  Dist.bind (Dist.uniform box) fun w =>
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
    Dist.map (fun b => if b then .accept (w, nrat) else .skip) (coin (wt ta.2 ta.1 nalg : ℝ))

open Classical in
/-- **`DescentTree(q₀)`** (Definition 4.5(1)). Preconditions (not checked):
`gcd(c_{1,d} c_{2,d}, N) = 1`, `q₀ ∈ P₀(g₀, g₁)`, `q₀ ∤ c_{1,d} c_{2,d}`. -/
noncomputable def descentTree (q₀ : ℕ) : Dist (DOut DescRel) :=
  let P := X.C.P
  if ¬ P.NonSkewed q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀) then Dist.pure .fail else
  DOut.bindD (trialLoop (P.Ttry q₀ 2.75) (X.rootTrial q₀)) fun x =>
    let w := x.1
    let nalg := X.fs .one w
    let kids := childPrimes nalg P.B (P.Y 2) (X.cds .one)
    DOut.bindD (DOut.seqList kids fun p =>
        X.childGate p w (X.algNode P.J .one p (childRes p w) [(w, nalg, X.fs .two w)] 1))
      fun rs => Dist.pure (.ok ⟨w, x.2, rs⟩)

/-- `DescentTree(q₀)` does not fail. -/
def NotFail : DOut DescRel → Prop
  | .fail => False
  | _ => True

end DescCtx

end IntegerFactorization

/-! ### The descent laws are probability distributions -/

namespace IntegerFactorization

open Dist

theorem DOut.valid_bindD {α β : Type} {d : Dist (DOut α)} {f : α → Dist (DOut β)}
    (hd : d.Valid) (hf : ∀ a, (f a).Valid) : (DOut.bindD d f).Valid := by
  unfold DOut.bindD
  refine valid_bind hd fun x _ => ?_
  cases x with
  | fail => exact valid_pure _
  | split g => exact valid_pure _
  | ok a => exact hf a

theorem DOut.valid_seqList {β γ : Type} (l : List γ) {f : γ → Dist (DOut (List β))}
    (hf : ∀ x, (f x).Valid) : (DOut.seqList l f).Valid := by
  induction l with
  | nil => exact valid_pure _
  | cons x xs ih =>
    exact DOut.valid_bindD (hf x) fun _ => DOut.valid_bindD ih fun _ => valid_pure _

theorem valid_trialLoop {α : Type} (T : ℕ) {tr : Dist (TrialStep α)} (h : tr.Valid) :
    (trialLoop T tr).Valid := by
  induction T with
  | zero => exact valid_pure _
  | succ T ih =>
    refine valid_bind h fun x _ => ?_
    cases x with
    | skip => exact ih
    | fail => exact valid_pure _
    | split g => exact valid_pure _
    | accept a => exact valid_pure _

theorem valid_coin (p : ℝ) : (coin p).Valid := by
  unfold coin
  split_ifs with hp
  · exact valid_bernoulli (le_min zero_le_one hp.le) (min_le_left _ _)
  · exact valid_pure _

/-- One step of the validity proofs of the abstract laws. -/
macro "valid_step" : tactic => `(tactic| first
  | (with_reducible apply Dist.valid_ite <;> intro _)
  | (with_reducible apply Dist.valid_bind_all (Dist.valid_uniform (not_not.1 ‹_›)); intro _)
  | (with_reducible apply Dist.valid_bind_all (Dist.valid_uniform ‹_›); intro _)
  | (with_reducible apply DOut.valid_bindD; rotate_left; intro _)
  | (with_reducible apply valid_trialLoop)
  | (with_reducible apply DOut.valid_seqList; intro _)
  | with_reducible exact Dist.valid_map _ (valid_coin _)
  | with_reducible exact valid_coin _
  | with_reducible exact Dist.valid_pure _
  | dsimp only)

namespace DescCtx

variable (X : DescCtx)

theorem valid_childGate {β : Type} (p : ℕ) (w : ℤ × ℤ) {call : Dist (DOut β)} (h : call.Valid) :
    (X.childGate p w call).Valid := by
  classical
  unfold childGate; repeat valid_step
  exact h

theorem valid_nodeTrial (ι : Side) (j q rq : ℕ) (H : List HEntry) :
    (X.nodeTrial ι j q rq H).Valid := by
  classical
  unfold nodeTrial; repeat valid_step

theorem valid_algNode (fuel : ℕ) : ∀ ι q rq H σ, (X.algNode fuel ι q rq H σ).Valid := by
  induction fuel with
  | zero => intro _ _ _ _ _; exact valid_pure _
  | succ fuel ih =>
    intro ι q rq H σ
    classical
    unfold algNode
    repeat valid_step
    all_goals first
      | exact X.valid_nodeTrial _ _ _ _ _
      | exact DOut.valid_seqList _ fun _ => X.valid_childGate _ _ (ih _ _ _ _ _)

theorem valid_rootTrial (q₀ : ℕ) : (X.rootTrial q₀).Valid := by
  classical
  unfold rootTrial; repeat valid_step

theorem valid_descentTree (q₀ : ℕ) : (X.descentTree q₀).Valid := by
  classical
  unfold descentTree
  repeat valid_step
  all_goals first
    | exact X.valid_rootTrial _
    | exact DOut.valid_seqList _ fun _ => X.valid_childGate _ _ (X.valid_algNode _ _ _ _ _ _)

end DescCtx

end IntegerFactorization
