module

public import IntegerFactorization.Sec6.Dist
public import IntegerFactorization.Sec4.Concentration

@[expose] public section

/-!
# Definition 4.5, one trial: the exact trial laws (PDF pp. 38–39), item D4.5

Each trial of `AlgNode` and of the root step of Definition 4.5 is written as a law in the monad
`Dist` (`Sec6/Dist.lean`): `DescCtx.nodeTrial` and `DescCtx.rootTrial`, with the trial loop
`trialLoop`, and the types the descent uses (`Side`, `DOut`, `TrialStep`, `NodeRec`, `DescRel`,
`DescCtx`). The capped trials of Sec6/DescentTreeComp.lean, over `Comp`, are compared with these
laws trial by trial (`nodeTrialC_trialLE`, Sec6/NodeTrialC.lean; `rootTrialC_trialLE`,
Sec6/RootTrialC.lean); the proof of Lemma 4.6(2) (`lemma_4_6_2C_palg`, Sec6/Lemma46C.lean) uses
them through the relaxed tree of `Sec6/Lemma46Tree.lean`.

Modelling choices:
* **Exact draws.** `a ∼ Unif(Λ_{q,r_q} ∩ B_q)` is an exact uniform draw (`FAIL` if the set is
  empty); the paper's caps on proposals and attempts are those of the capped trials, and the
  comparison is `TrialLE` (Sec6/TrialCompare.lean). `Bernoulli(p_acc)` is exact
  (`p_acc ∈ [0,1]` by Lemma 3.5(1); the coin clamps `p` to `[0,1]`; for `p ≤ 0` it has the single
  atom `false`, so that every `true` atom has positive mass and `Dist.All` ranges over all atoms).
* **Signs.** `NodeRec` records `(ι, a, σ_par)`, where `σ_par` is the sign carried by the parent's
  side-`ι` factor relative to the root (root sign `+1`).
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
length `Params.Tfun` (`ttryVal`), in the window `[TtryLo, 2·TtryLo]` (`Params.Spec.Ttry_win`;
deviation (ttry-window) of `docs/DEVIATIONS.md`: the exact ceiling of a real involving `exp`
of a rational is not computable). -/
noncomputable def Ttry (q : ℕ) (κ : ℝ) : ℕ := P.Tfun q κ

/-- `T_try(q, κ)` at the **rational** `κ` the algorithm passes: `ttryVal` with no `kappaQ`, so
the step `DescCtx.eqTtryC` that returns it decides no equation on a real it never computed
(`docs/known-defects.md` F1). At `κ ∈ {2, 11/4}` this is `Params.Ttry` of Definition 4.5
(`Ttry_eq_TtryQ`), so the window `Params.Spec.Ttry_win` carries over unchanged.

`irreducible`, as `Params.Ttry` is in effect (its `kappaQ` is a classical decision, which no
reduction gets past): the cost proofs reduce the step's returned pair to its two components, and
must not reduce into the trial count itself. -/
@[irreducible] def TtryQ (q : ℕ) (κ : ℚ) : ℕ := ttryVal P.L1h P.Λ13h (P.Efun q) q κ

/-- `T_try` at a real `κ ∈ {2, 11/4}` is `T_try` at that rational: `kappaQ` returns it. -/
theorem Ttry_eq_TtryQ (q : ℕ) {κ : ℚ} (h : κ = 2 ∨ κ = 11 / 4) :
    P.Ttry q ((κ : ℚ) : ℝ) = P.TtryQ q κ := by
  have hk : kappaQ ((κ : ℚ) : ℝ) = κ := by
    unfold kappaQ
    rcases h with rfl | rfl
    · exact ite_eq_left (by norm_num)
    · exact ite_eq_right (by norm_num)
  show P.Tfun q ((κ : ℚ) : ℝ) = _
  unfold Params.Tfun TtryQ
  rw [hk]

/-- `T_try(q, 2.00)` (algebraic nodes), as the algorithm computes it. -/
theorem Ttry_two (q : ℕ) : P.Ttry q 2 = P.TtryQ q 2 := by
  have h := P.Ttry_eq_TtryQ q (κ := 2) (Or.inl rfl)
  rwa [show (((2 : ℚ) : ℝ)) = (2 : ℝ) by norm_num] at h

/-- `T_try(q₀, 2.75)` (the root), as the algorithm computes it. -/
theorem Ttry_root (q : ℕ) : P.Ttry q 2.75 = P.TtryQ q 2.75 := by
  have h := P.Ttry_eq_TtryQ q (κ := 11 / 4) (Or.inr rfl)
  rw [show (((11 / 4 : ℚ) : ℝ)) = (2.75 : ℝ) by norm_num] at h
  rw [h, show (2.75 : ℚ) = 11 / 4 by norm_num]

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

end DescCtx

end IntegerFactorization

/-! ### The descent laws are probability distributions -/

namespace IntegerFactorization

open _root_.IntegerFactorization.Dist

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

theorem valid_nodeTrial (ι : Side) (j q rq : ℕ) (H : List HEntry) :
    (X.nodeTrial ι j q rq H).Valid := by
  classical
  unfold nodeTrial; repeat valid_step

theorem valid_rootTrial (q₀ : ℕ) : (X.rootTrial q₀).Valid := by
  classical
  unfold rootTrial; repeat valid_step

end DescCtx

end IntegerFactorization
