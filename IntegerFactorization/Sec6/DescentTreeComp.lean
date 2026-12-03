import IntegerFactorization.Sec6.Descent
import IntegerFactorization.Sec6.LatticeDraw
import IntegerFactorization.Sec6.LapSampler

/-!
# Definition 4.5 — `DescentTree` with the paper's caps, over `Comp` (PDF pp. 38–39)

Definition 4.5 (PDF p. 38): "Given `(N, g₀, g₁, f₁, f₂)` with `ParamsValid(N)` holding and
`gcd(c_{1,d} c_{2,d}, N) = 1`, and a prime `q₀ ∈ P₀(g₀, g₁)` with `q₀ ∤ c_{1,d} c_{2,d}`, define
`DescentTree(q₀)` recursively. Every internal coordinate or Bernoulli uniform draw is capped at
`⌈10(L̂₁+1)²⌉` attempts, returning `FAIL` on timeout."

Every step is written as in the paper, over the cost-and-coins monad `Comp`:
* the §2.1 primitives (`add`, `mul`, `divmod`, `xgcd`) are charged their §2.1 costs (§2.1,
  PDF p. 7) where they compute a value the algorithm uses; comparisons, equality and zero tests,
  signs, negations, loop counters and Boolean connectives are not charged (the paper charges
  none of them), and neither is linear arithmetic done only to feed a comparison (a product
  fed to a comparison is a §2.1 `mul`, charged);
* steps whose cost the paper states are charged a cost within that bound, given by one field
  each of the hypothesis `StatedStepCosts`:
  - the non-skewness test together with the reduced basis it computes, "A deterministic
    algorithm tests non-skewness in `O((ln N)³)` time and `O(ln N)` space" (Lemma 3.6(2), PDF
    p. 24; proof p. 25: "Apply Proposition 2.3(1) to the basis `(q, 0), (r_q, 1)` … to obtain a
    reduced basis `(v₁, v₂)` in deterministic `O((ln N)³)` time and `O(ln N)` space, and test
    non-skewness"): `nonSkewC`, one charge returning the bit and `(v₁, v₂)`;
  - one proposal of the box sampler, "taking `O((ln N)²)` time and deterministic `O(ln N)` space
    per proposal" (Lemma 3.6(2), PDF p. 24): `boxPtC` (the proposal's two coordinate draws are
    the §2.1 capped uniform primitive);
  - "evaluating `E_q`, `e_{H₀}(p)`, and `(y*(X*, Y_k), u₀(X*, Y_k))` on demand … in
    `(ln N)^{O(1)}` bit operations and `(ln N)^{O(1)}` space" (Lemma 2.8, PDF p. 12), and "given
    the complete prime factorization of `n ∈ [1, N]`, the exact reduced fraction `w̃_{y₁,u₀}(n)` is
    deterministically computable in `(ln N)^{O(1)}` bit operations and `(ln N)^{O(1)}` space"
    (Lemma 3.5(1), PDF p. 18): the named charges `eqTtryC` (`E_q`, with `T_try`), `eH0C`,
    `tunedC` and `wtC`, each `polyLogC` of its own field (`(ln N)^{O(1)}` read as
    `≤ C (lg N)^C`, with the one constant `C` of `Primitives`, as in `Sec6/RadiusDraw.lean`);
  - `T_try(q)` (Definition 4.5, PDF p. 38) is the arithmetic expression
    `⌈8(L̂₁+1)³⌈E_q²/(31q)⌉/exp(κ Λ̂_{1/3})⌉` in `E_q` and Definition 2.7 quantities; the paper
    states no separate cost for it. It is evaluated on demand together with `E_q` and charged
    like it (`polyLogC`), with the computed value `Params.Ttry` (the window of `Params.Spec`).
    **This is the one charge not stated by the paper; it is reported.**
* the draws: `a ∼ Unif(Λ_{q,r_q} ∩ B_q)` by the exact rejection sampler of Lemma 3.6(2) (proof,
  PDF p. 25: "putting `K_i := ⌊2E_q/‖v_i‖₂⌋ ≥ 1` … Drawing `(x₁, x₂) ∼ Unif([−K₁, K₁] × [−K₂, K₂])`
  and accepting iff `x₁v₁ + x₂v₂ ∈ B_q` yields the exact rejection sampler", `(v₁, v₂)` the
  Lagrange–Gauss reduced basis of `(q, 0), (r_q, 1)`, Proposition 2.3(1)), each coordinate draw
  capped at `⌈10(L̂₁+1)²⌉` attempts and the proposals capped at `⌈10⁴(L̂₁+1)³⌉` ("capped at
  `⌈10⁴(L̂₁+1)³⌉` proposals; output `FAIL` if exceeded"); the exact `Bernoulli(p_acc)` coin by
  the capped §2.1 Bernoulli primitive (cap `⌈10(L̂₁+1)²⌉`).
* `FactorPos(m)` (PDF p. 38: "the trivial empty factorization if `m = 1`, and a recursive call to
  our main procedure `Factor(m)` (Definition 6.1) if `m ≥ 2`") takes the recursive `Factor` as
  the parameter `fac` (the phase is built the same way; Theorem 1.1's induction supplies it).

Values the phase has already computed and stored (`N`, `g₀`, `g₁`, the coefficient vectors of
`f₁, f₂` set in Definition 6.1 Step 1, and the Definition 2.7 parameters `B`, `J`, `Y_j`, `M`,
`M_wed`, `E_gcd`, `H₀`, `K₀`) are read, not recomputed (passing a stored value is free).

The signs: as in Definition 6.1 Step 3(c) (PDF p. 46), each visited node carries the sign of its
parent's side-`ι` factor relative to the root, `−σ_par` to children on side `ι` (the negation
is not charged) and `+σ_par` on side `ι′`.

`AlgNode`'s recursion carries a natural-number bound `fuel` (`J` at the root) only so that Lean
accepts it as terminating; the bucket index rises by at least `2` per level (Lemma 4.6(1),
PDF p. 39), so the bound is never reached. The `Δ'_t` loop carries `fuel = Δ_t` for the same
reason (each pass divides by `q ≥ 2`).

## Statements
* `ok_descentTreeC`: the capped `DescentTree` is measurable and returns a value on every coin
  sequence (given that `Factor` does on every input it is called on).
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp

/-! ### Bit sizes of the stored values -/

instance {α : Type} [Sized α] : Sized (DOut α) :=
  ⟨fun o => match o with
    | .fail => 1
    | .split g => 1 + Sized.bits g
    | .ok a => 1 + Sized.bits a⟩

instance {α : Type} [Sized α] : Sized (TrialStep α) :=
  ⟨fun o => match o with
    | .skip => 1
    | .fail => 1
    | .split g => 1 + Sized.bits g
    | .accept a => 1 + Sized.bits a⟩

/-- The output of a trial loop read off its final state (Definition 4.5, PDF p. 38): an accepted
payload is the output, `FAIL` and `SPLIT` are passed on, and "If no trial accepts, output `FAIL`"
(a state still `skip`). -/
def TrialStep.toDOut {α : Type} : TrialStep α → DOut α
  | .skip => .fail
  | .fail => .fail
  | .split g => .split g
  | .accept a => .ok a

/-- A visited algebraic node: side `ι`, accepted pair `a`, the sign `σ_par` of the parent's
side-`ι` factor relative to the root, and the factorizations of `C_ι` and `C_{ι′}` returned by
`FactorPos` (Definition 4.5(2)). -/
structure NodeOut where
  side : Side
  a : ℤ × ℤ
  σ : ℤ
  facS : List (ℕ × ℕ)
  facO : List (ℕ × ℕ)

instance : Sized NodeOut :=
  ⟨fun r => 1 + Sized.bits r.a + Sized.bits r.σ + Sized.bits r.facS + Sized.bits r.facO⟩

/-- Output of a successful `DescentTree(q₀)`: the root pair `a₀`, `n_rat`, the factorizations of
`n_rat`, `n_alg`, `n′_alg`, and the visited algebraic nodes. -/
structure TreeOut where
  a0 : ℤ × ℤ
  nrat : ℤ
  facRat : List (ℕ × ℕ)
  facAlg : List (ℕ × ℕ)
  facAlg' : List (ℕ × ℕ)
  nodes : List NodeOut

instance : Sized TreeOut :=
  ⟨fun r => Sized.bits r.a0 + Sized.bits r.nrat + Sized.bits r.facRat + Sized.bits r.facAlg +
    Sized.bits r.facAlg' + Sized.bits r.nodes⟩

namespace Params

/-- The cap `⌈10⁴(L̂₁ + 1)³⌉` on the proposals of each `Unif(Λ_{q,r_q} ∩ B_q)` draw
(Definition 4.5, PDF p. 38). -/
noncomputable def Tbox (P : Params) : ℕ := ⌈10 ^ 4 * ((P.L1h : ℝ) + 1) ^ 3⌉₊

end Params

/-! ### `Ok`: measurable and returning a value -/

namespace Comp

/-- A computation that is measurable and returns a value on every coin sequence. -/
def Ok {α : Type} (c : Comp α) : Prop := c.Meas ∧ c.Returns

theorem Ok.meas {α : Type} {c : Comp α} (h : c.Ok) : c.Meas := h.1

theorem ok_pure {α : Type} (a : α) : (Comp.pure a).Ok := ⟨meas_pure a, fun _ => rfl⟩

theorem ok_charge {α : Type} (t s : ℕ∞) (a : α) : (Comp.charge t s a).Ok :=
  ⟨meas_charge _ _ _, fun _ => rfl⟩

theorem ok_bind {α β : Type} [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.Ok)
    (hf : ∀ x, (f x).Ok) : (c >>=ᶜ f).Ok :=
  ⟨meas_bind hc.1 fun x => (hf x).1, returns_bind hc.2 fun x => (hf x).2⟩

end Comp

theorem DetCost.ok_run {α : Type} [Sized α] {v : α} {t s : ℕ} (k : DetCost v t s) : k.run.Ok :=
  ⟨k.meas_run, k.returns_run⟩

/-! ### Uncharged helpers

The paper charges no comparison, equality or zero test, sign test, negation, loop counter or
Boolean connective (§2.1, PDF p. 7, lists the charged primitives; Definition 4.5, PDF pp. 38–39,
states no other cost), so these helpers read no coins and cost nothing beyond what their
arguments charge. -/

namespace Comp

/-- `|x|` (not charged: the paper charges no sign test or negation). -/
def absC (x : ℤ) : Comp ℤ := Comp.pure |x|

theorem ok_absC (x : ℤ) : (absC x).Ok := ok_pure _

theorem out_absC (x : ℤ) (ω : ℕ → Bool) : (absC x).out ω = some |x| := rfl

/-! #### The loops: overwrite loops (`Comp.iterate`)

Every loop of `DescentTree` is the overwrite loop `Comp.iterate` (`Capped.lean`), as the paper's
machine overwrites a loop's state: "by overwriting `u`" (§2.1, PDF p. 8); "Each iteration of the
outer-phase loop overwrites its phase workspace" (Definition 6.1, PDF p. 45). Time is the sum of
the passes; space is the maximum over the passes of the state read plus the pass's space. A loop
that stops early (at the first failed test, the first passed test, the first trial that ends the
loop, the first `FAIL` or `SPLIT`) keeps its final state through the remaining passes, which
return it unchanged at no cost. Each pass is charged what one step of the loop is charged (the
loop counter and the reading of the state's tag are not charged: the paper charges neither). -/

theorem ok_iterate {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ} (h : ∀ x s, (step x s).Ok)
    (l : List γ) (s : σ) : (iterate step l s).Ok :=
  ⟨meas_iterate step (fun x s => (h x s).1) l s, returns_iterate step (fun x s => (h x s).2) l s⟩

/-- A loop's final state read off at no cost. -/
theorem ok_bind_pure {α β : Type} [Sized α] {c : Comp α} (hc : c.Ok) (f : α → β) :
    (c >>=ᶜ fun a => Comp.pure (f a)).Ok :=
  ok_bind hc fun _ => ok_pure _

/-- One pass of `allC` on the bit "every test so far passed": while it is `true`, test `x`; after
a failed test the state `false` is kept. -/
noncomputable def allPass {γ : Type} (test : γ → Comp Bool) (x : γ) (b : Bool) : Comp Bool :=
  if b then test x else Comp.pure false

/-- Over a list, stopping at the first element whose test fails: `true` iff every test passes
(the overwrite loop `allPass` from `true`; the loop counter is not charged). -/
noncomputable def allC {γ : Type} (test : γ → Comp Bool) (l : List γ) : Comp Bool :=
  iterate (allPass test) l true

theorem ok_allPass {γ : Type} {test : γ → Comp Bool} (h : ∀ x, (test x).Ok) (x : γ) (b : Bool) :
    (allPass test x b).Ok := by
  unfold allPass
  split
  · exact h x
  · exact ok_pure _

theorem ok_allC {γ : Type} {test : γ → Comp Bool} (h : ∀ x, (test x).Ok) :
    ∀ l, (allC test l).Ok :=
  fun l => ok_iterate (ok_allPass h) l true

/-- One pass of `anyC` on the bit "some test so far passed": while it is `false`, test `x`; after
a passed test the state `true` is kept. -/
noncomputable def anyPass {γ : Type} (test : γ → Comp Bool) (x : γ) (b : Bool) : Comp Bool :=
  if b then Comp.pure true else test x

/-- Over a list, stopping at the first element whose test passes: `true` iff some test passes
(the overwrite loop `anyPass` from `false`; the loop counter is not charged). -/
noncomputable def anyC {γ : Type} (test : γ → Comp Bool) (l : List γ) : Comp Bool :=
  iterate (anyPass test) l false

theorem ok_anyPass {γ : Type} {test : γ → Comp Bool} (h : ∀ x, (test x).Ok) (x : γ) (b : Bool) :
    (anyPass test x b).Ok := by
  unfold anyPass
  split
  · exact ok_pure _
  · exact h x

theorem ok_anyC {γ : Type} {test : γ → Comp Bool} (h : ∀ x, (test x).Ok) :
    ∀ l, (anyC test l).Ok :=
  fun l => ok_iterate (ok_anyPass h) l false

/-- One pass of the outer loop of `anyPairC`, at the position `t₁` (the tail `x_{t₁} :: rest` of
the list): while no pair has passed, the inner loop `anyC` over `x_{t₂}`, `t₂ > t₁`; after a
passed pair the state `true` is kept. -/
noncomputable def anyPairPass {γ : Type} (test : γ → γ → Comp Bool) (t : List γ) (b : Bool) :
    Comp Bool :=
  if b then Comp.pure true else
    match t with
    | [] => Comp.pure false
    | x :: xs => anyC (test x) xs

/-- Over the pairs `x_{t₁}, x_{t₂}` (`t₁ < t₂`) of a list, stopping at the first pair whose test
passes: `true` iff some pair's test passes (the overwrite loop `anyPairPass` over the positions
`t₁`, from `false`; the loop counters are not charged). -/
noncomputable def anyPairC {γ : Type} (test : γ → γ → Comp Bool) (l : List γ) : Comp Bool :=
  iterate (anyPairPass test) l.tails false

theorem ok_anyPairPass {γ : Type} {test : γ → γ → Comp Bool} (h : ∀ x y, (test x y).Ok)
    (t : List γ) (b : Bool) : (anyPairPass test t b).Ok := by
  unfold anyPairPass
  split
  · exact ok_pure _
  · rcases t with _ | ⟨x, xs⟩
    · exact ok_pure _
    · exact ok_anyC (h x) xs

theorem ok_anyPairC {γ : Type} {test : γ → γ → Comp Bool} (h : ∀ x y, (test x y).Ok) :
    ∀ l, (anyPairC test l).Ok :=
  fun l => ok_iterate (ok_anyPairPass h) l.tails false

/-- The `gcd` gate of Definition 4.5 (PDF pp. 38–39): "if `1 < g* < N`, output `SPLIT(g*)`; if
`g* = N`, …" (the comparisons are not charged). -/
def gateC {γ : Type} (N g : ℕ) (mkSplit : ℕ → γ) (onN : γ) (k : Comp γ) : Comp γ :=
  if 1 < g ∧ g < N then Comp.pure (mkSplit g) else if g = N then Comp.pure onN else k

theorem ok_gateC {γ : Type} (N g : ℕ) (mkSplit : ℕ → γ) (onN : γ) {k : Comp γ} (hk : k.Ok) :
    (gateC N g mkSplit onN k).Ok := by
  unfold gateC
  split_ifs
  · exact ok_pure _
  · exact ok_pure _
  · exact hk

/-- One trial of `trialLoopC` from the loop's state: while no trial has ended the loop (`skip`),
run the next trial; a `FAIL` (a capped draw timed out), a `SPLIT` or an accept is kept, at no
cost. -/
noncomputable def trialPass {α : Type} (trial : Comp (TrialStep α)) (_ : Unit) :
    TrialStep α → Comp (TrialStep α)
  | .skip => trial
  | s => Comp.pure s

/-- "Repeat up to `T` independent trials" (Definition 4.5, PDF p. 38): the overwrite loop
`trialPass` over `T` trials, the state being the last trial's outcome. A skip runs the next
trial; `FAIL` and `SPLIT` are output; an accept exits the loop; "If no trial accepts, output
`FAIL`" (a state still `skip` after `T` trials, `TrialStep.toDOut`). The trial counter and the
reading of the final state are not charged. -/
noncomputable def trialLoopC {α : Type} [Sized α] (trial : Comp (TrialStep α)) (T : ℕ) :
    Comp (DOut α) :=
  iterate (trialPass trial) (List.replicate T ()) .skip >>=ᶜ fun s => Comp.pure s.toDOut

theorem ok_trialPass {α : Type} {trial : Comp (TrialStep α)} (h : trial.Ok) (u : Unit)
    (s : TrialStep α) : (trialPass trial u s).Ok := by
  rcases s with _ | _ | g | a
  · exact h
  · exact ok_pure _
  · exact ok_pure _
  · exact ok_pure _

theorem ok_trialLoopC {α : Type} [Sized α] {trial : Comp (TrialStep α)} (h : trial.Ok) :
    ∀ T, (trialLoopC trial T).Ok :=
  fun _ => ok_bind_pure (ok_iterate (ok_trialPass h) _ _) _

/-- Continue on success; propagate `FAIL` and `SPLIT` immediately (reading the tag is free). -/
noncomputable def bindDC {α β : Type} [Sized α] (c : Comp (DOut α)) (f : α → Comp (DOut β)) :
    Comp (DOut β) :=
  c >>=ᶜ fun o => match o with
    | .fail => Comp.pure .fail
    | .split g => Comp.pure (.split g)
    | .ok a => f a

theorem ok_bindDC {α β : Type} [Sized α] {c : Comp (DOut α)} {f : α → Comp (DOut β)}
    (hc : c.Ok) (hf : ∀ a, (f a).Ok) : (bindDC c f).Ok :=
  ok_bind hc fun o => by
    rcases o with _ | g | a
    · exact ok_pure _
    · exact ok_pure _
    · exact hf a

/-- One pass of `seqC` from the loop's state: while every earlier `body` succeeded (`ok acc`,
`acc` the results so far), run `body x` and append its result; a `FAIL` or `SPLIT` is kept, at no
cost. -/
noncomputable def seqPass {γ β : Type} [Sized β] (body : γ → Comp (DOut (List β))) (x : γ) :
    DOut (List β) → Comp (DOut (List β))
  | .ok acc => bindDC (body x) fun r => Comp.pure (.ok (acc ++ r))
  | s => Comp.pure s

/-- Run `body` on the elements of a list in order, concatenating the results and stopping at the
first `FAIL` or `SPLIT` (the overwrite loop `seqPass` from `ok []`; the loop counter is not
charged). -/
noncomputable def seqC {γ β : Type} [Sized β] (body : γ → Comp (DOut (List β))) (l : List γ) :
    Comp (DOut (List β)) :=
  iterate (seqPass body) l (.ok [])

theorem ok_seqPass {γ β : Type} [Sized β] {body : γ → Comp (DOut (List β))}
    (h : ∀ x, (body x).Ok) (x : γ) (s : DOut (List β)) : (seqPass body x s).Ok := by
  rcases s with _ | g | acc
  · exact ok_pure _
  · exact ok_pure _
  · exact ok_bindDC (h x) fun _ => ok_pure _

theorem ok_seqC {γ β : Type} [Sized β] {body : γ → Comp (DOut (List β))}
    (h : ∀ x, (body x).Ok) : ∀ l, (seqC body l).Ok :=
  fun l => ok_iterate (ok_seqPass h) l _

end Comp

/-! ### Helpers built from the §2.1 primitives -/

namespace Primitives

variable (prim : Primitives)

theorem ok_subC (a b : ℤ) : (prim.subC a b).Ok := DetCost.ok_run _

theorem ok_drawU (K T : ℕ) : (prim.drawU K T).Ok := ⟨prim.meas_drawU K T, prim.returns_drawU K T⟩

theorem ok_powC (a : ℤ) (k : ℕ) : (prim.powC a k).Ok := ⟨prim.meas_powC a k, prim.returns_powC a k⟩

/-- The one reading of the paper's "`(ln N)^{O(1)}` bit operations and `(ln N)^{O(1)}` space"
(Lemma 2.8, PDF p. 12; Lemma 3.5(1), PDF p. 18): a step returning its value `v`, charged a cost
`k` within `C (lg N)^C` time and space. It is used only by the six named charges, each one paper
quantity from the paper's inputs and each with its own field of `StatedStepCosts` as `k`: `wtC`,
`tunedC`, `eqTtryC`, `eH0C` (this file), `paramsC`, `paramBC` (`Sec6/FactorC.lean`);
`#audit_polylog` (`scripts/Audit.lean`) fails on any other use. -/
noncomputable def polyLogC {α : Type} {N : ℕ}
    (k : StatedCost (prim.C * lg N ^ prim.C) (prim.C * lg N ^ prim.C)) (v : α) : Comp α :=
  Comp.charge k.time k.space v

theorem ok_polyLogC {α : Type} {N : ℕ}
    (k : StatedCost (prim.C * lg N ^ prim.C) (prim.C * lg N ^ prim.C)) (v : α) :
    (prim.polyLogC k v).Ok := Comp.ok_charge _ _ _

/-- `(a div b, a mod b)` (`Int.ediv`, `Int.emod`) by the §2.1 `divmod` (§2.1, PDF p. 7:
"division with remainder … in `O(n²)` bit operations and `O(n)` space"); `b = 0` returns
`(0, a)` (Lean's `a / 0`, `a % 0`). The zero test of `b` is not charged. -/
noncomputable def divC (a b : ℤ) : Comp (ℤ × ℤ) :=
  if h : b = 0 then Comp.pure (0, a) else (prim.divmod a b h).run

theorem ok_divC (a b : ℤ) : (prim.divC a b).Ok := by
  unfold divC
  split
  · exact Comp.ok_pure _
  · exact DetCost.ok_run _

theorem out_divC (a b : ℤ) (ω : ℕ → Bool) : (prim.divC a b).out ω = some (a / b, a % b) := by
  unfold divC
  by_cases h : b = 0
  · subst h; simp [Comp.out, Comp.pure]
  · simp [h, DetCost.out_run]

/-- `p ∣ n`: `n mod p` by `divC`, then the (uncharged) zero test of the remainder. -/
noncomputable def dvdC (p n : ℤ) : Comp Bool :=
  prim.divC n p >>=ᶜ fun qr => Comp.pure (decide (qr.2 = 0))

theorem ok_dvdC (p n : ℤ) : (prim.dvdC p n).Ok :=
  Comp.ok_bind (prim.ok_divC _ _) fun _ => Comp.ok_pure _

/-- The value of `dvdC`: `p ∣ n`. -/
theorem out_dvdC (p n : ℤ) (ω : ℕ → Bool) : (prim.dvdC p n).out ω = some (decide (p ∣ n)) := by
  unfold dvdC
  rw [Comp.out_bind, prim.out_divC, Option.bind_some]
  show some (decide (n % p = 0)) = some (decide (p ∣ n))
  exact congrArg some (decide_eq_decide.2 Int.dvd_iff_emod_eq_zero.symm)

/-- `gcd(a, b)` by the §2.1 extended Euclidean primitive. -/
noncomputable def gcdC (a b : ℤ) : Comp ℕ :=
  (prim.xgcd a b).run >>=ᶜ fun v => Comp.pure v.1

theorem ok_gcdC (a b : ℤ) : (prim.gcdC a b).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _

theorem out_gcdC (a b : ℤ) (ω : ℕ → Bool) : (prim.gcdC a b).out ω = some (Int.gcd a b) := by
  simp only [gcdC, Comp.out_bind, DetPrim.run, DetCost.out_run, Option.bind_some]
  have h := (prim.xgcd a b).spec.1
  simp only [Comp.out, Comp.pure, Option.map_some, h]

/-- `a b⁻¹ mod p`: `xgcd(b, p)` gives `s` with `s b + t p = gcd(b, p)`; then `a s` (`mul`) and
its residue mod `p` (`divC`). -/
noncomputable def resC (a b : ℤ) (p : ℕ) : Comp ℕ :=
  (prim.xgcd b p).run >>=ᶜ fun v => (prim.mul a v.2.1).run >>=ᶜ fun x =>
    prim.divC x p >>=ᶜ fun qr => Comp.pure qr.2.toNat

theorem ok_resC (a b : ℤ) (p : ℕ) : (prim.resC a b p).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (prim.ok_divC _ _) fun _ => Comp.ok_pure _

/-- `⌊√X⌋` for `X ≥ 1`: `c = ⌈√X⌉` by the binary search `csqrtC` (lower end `0`), then `c²`
(`mul`) and, if `c² > X`, `c − 1` (subtraction); `X ≤ 0` gives `0`. The comparisons are not
charged. The paper states no cost for this step. -/
noncomputable def fsqrtC (X : ℤ) : Comp ℤ :=
  if X ≤ 0 then Comp.pure 0 else
    prim.csqrtC X X.toNat 0 X >>=ᶜ fun c => (prim.mul c c).run >>=ᶜ fun c2 =>
      if c2 ≤ X then Comp.pure c else prim.subC c 1

theorem ok_fsqrtC (X : ℤ) : (prim.fsqrtC X).Ok := by
  unfold fsqrtC
  split
  · exact Comp.ok_pure _
  · refine Comp.ok_bind ⟨prim.meas_csqrtC _ _ _ _,
      Comp.returns_of_out (prim.out_csqrtC _ _ _ _)⟩ fun _ => ?_
    refine Comp.ok_bind (DetCost.ok_run _) fun _ => ?_
    split
    · exact Comp.ok_pure _
    · exact prim.ok_subC _ _

/-- A capped `Bernoulli(P/Q)` coin (§2.1, cap `T`). The `dite` only supplies `P ≤ Q`, `1 ≤ Q`,
`1 ≤ T` to the primitive. -/
noncomputable def drawB (P Q T : ℕ) : Comp (Option Bool) :=
  if h : P ≤ Q ∧ 1 ≤ Q ∧ 1 ≤ T then (prim.bernoulli P Q T h.1 h.2.1 h.2.2).1 else Comp.pure none

theorem ok_drawB (P Q T : ℕ) : (prim.drawB P Q T).Ok := by
  unfold drawB
  split
  · next h =>
    obtain ⟨⟨hm, -, hv⟩, -⟩ := (prim.bernoulli P Q T h.1 h.2.1 h.2.2).2
    refine ⟨hm, fun ω => ?_⟩
    obtain ⟨v, hv, -⟩ := hv ω
    simp only [Comp.out, Option.map_eq_some_iff] at hv
    obtain ⟨p, hp, -⟩ := hv
    rw [hp]; rfl
  · exact Comp.ok_pure _

/-- One pass of `prodC`: `acc ← acc · term(x)` (one `mul`). -/
noncomputable def prodPass {γ : Type} (term : γ → Comp ℤ) (x : γ) (acc : ℤ) : Comp ℤ :=
  term x >>=ᶜ fun t => (prim.mul acc t).run

/-- `acc · ∏_{x ∈ l} term(x)`: the overwrite loop `prodPass` on the running product (one `mul`
per element; the loop counter is not charged). -/
noncomputable def prodC {γ : Type} (term : γ → Comp ℤ) (l : List γ) (acc : ℤ) : Comp ℤ :=
  Comp.iterate (prim.prodPass term) l acc

theorem ok_prodC {γ : Type} {term : γ → Comp ℤ} (h : ∀ x, (term x).Ok) :
    ∀ l acc, (prim.prodC term l acc).Ok :=
  fun l acc => Comp.ok_iterate (fun x _ => Comp.ok_bind (h x) fun _ => DetCost.ok_run _) l acc

/-- One pass of `vcapC` on the state `(Y, m, done)`: unless done, `divC Y p`; if `p ∣ Y`, the
state becomes `(Y/p, m + 1, false)`, else `done` is set. -/
noncomputable def vcapPass (p : ℤ) (_ : Unit) (s : ℤ × ℕ × Bool) : Comp (ℤ × ℕ × Bool) :=
  if s.2.2 then Comp.pure s else
    prim.divC s.1 p >>=ᶜ fun qr =>
      if qr.2 = 0 then Comp.pure (qr.1, s.2.1 + 1, false) else Comp.pure (s.1, s.2.1, true)

/-- `min(e, v_p(Y))`: the overwrite loop `vcapPass` over `e` passes from `(Y, 0, false)`, each
pass one `divC Y p`; the zero test of the remainder, the multiplicity counter `m` and the loop
counter are not charged (the paper charges none). The result is the counter of the final state. -/
noncomputable def vcapC (p : ℤ) (k : ℕ) (Y : ℤ) (m : ℕ) : Comp ℕ :=
  Comp.iterate (prim.vcapPass p) (List.replicate k ()) (Y, m, false) >>=ᶜ fun s =>
    Comp.pure s.2.1

theorem ok_vcapPass (p : ℤ) (u : Unit) (s : ℤ × ℕ × Bool) : (prim.vcapPass p u s).Ok := by
  unfold vcapPass
  split
  · exact Comp.ok_pure _
  · refine Comp.ok_bind (prim.ok_divC _ _) fun _ => ?_
    split
    · exact Comp.ok_pure _
    · exact Comp.ok_pure _

theorem ok_vcapC (p : ℤ) : ∀ k Y m, (prim.vcapC p k Y m).Ok :=
  fun _ _ _ => Comp.ok_bind_pure (Comp.ok_iterate (prim.ok_vcapPass p) _ _) _

/-- One pass of `stripC` on the state `(x, done)`: unless done, `divC x q`; if `q ∣ x`, the state
becomes `(x/q, false)`, else `done` is set. -/
noncomputable def stripPass (q : ℤ) (_ : Unit) (s : ℤ × Bool) : Comp (ℤ × Bool) :=
  if s.2 then Comp.pure s else
    prim.divC s.1 q >>=ᶜ fun qr =>
      if qr.2 = 0 then Comp.pure (qr.1, false) else Comp.pure (s.1, true)

/-- `Δ / q^{v_q(Δ)}`: divide by `q` while divisible (the overwrite loop `stripPass` from
`(Δ, false)`, each pass one `divC`; the zero test of the remainder is not charged). `f` passes
only bound the loop for Lean (each pass divides by `q ≥ 2`, so `f = Δ` is never reached). -/
noncomputable def stripC (q : ℤ) (f : ℕ) (x : ℤ) : Comp ℤ :=
  Comp.iterate (prim.stripPass q) (List.replicate f ()) (x, false) >>=ᶜ fun s => Comp.pure s.1

theorem ok_stripPass (q : ℤ) (u : Unit) (s : ℤ × Bool) : (prim.stripPass q u s).Ok := by
  unfold stripPass
  split
  · exact Comp.ok_pure _
  · refine Comp.ok_bind (prim.ok_divC _ _) fun _ => ?_
    split
    · exact Comp.ok_pure _
    · exact Comp.ok_pure _

theorem ok_stripC (q : ℤ) : ∀ f x, (prim.stripC q f x).Ok :=
  fun _ _ => Comp.ok_bind_pure (Comp.ok_iterate (prim.ok_stripPass q) _ _) _

/-- One pass of `hornerC` for the coefficient `cf(i)` on the state `(acc, bp)`: `bp ← bp · b` and
`acc ← acc · a + cf(i) · bp` (three `mul`, one `add`). -/
noncomputable def hornerPass (cf : ℕ → ℤ) (a b : ℤ) (i : ℕ) (s : ℤ × ℤ) : Comp (ℤ × ℤ) :=
  (prim.mul s.2 b).run >>=ᶜ fun bp' => (prim.mul s.1 a).run >>=ᶜ fun x =>
    (prim.mul (cf i) bp').run >>=ᶜ fun y => (prim.add x y).run >>=ᶜ fun acc' =>
      Comp.pure (acc', bp')

/-- Homogeneous Horner for `f(a, b) = ∑ᵢ cf(i) aⁱ b^{d−i}`, from the top coefficient down: the
overwrite loop `hornerPass` over `i = k − 1, …, 0` on the state `(acc, bp)` (the loop counter is
not charged); the result is `acc` of the final state. Start: `hornerC cf a b d (cf d) 1`. -/
noncomputable def hornerC (cf : ℕ → ℤ) (a b : ℤ) (k : ℕ) (acc bp : ℤ) : Comp ℤ :=
  Comp.iterate (prim.hornerPass cf a b) (List.range k).reverse (acc, bp) >>=ᶜ fun s =>
    Comp.pure s.1

theorem ok_hornerPass (cf : ℕ → ℤ) (a b : ℤ) (i : ℕ) (s : ℤ × ℤ) :
    (prim.hornerPass cf a b i s).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_pure _

theorem ok_hornerC (cf : ℕ → ℤ) (a b : ℤ) : ∀ k acc bp, (prim.hornerC cf a b k acc bp).Ok :=
  fun _ _ _ => Comp.ok_bind_pure (Comp.ok_iterate (prim.ok_hornerPass cf a b) _ _) _

end Primitives

/-! ### The steps of Definition 4.5 -/

namespace DescCtx

variable (X : DescCtx) (prim : Primitives) (fac : ℕ → Comp (List (ℕ × ℕ)))

open Primitives

/-- The stored coefficients `c_i` of `f_ι` (Definition 6.1 Step 1 sets `f_ι := f_{c̃^{(ι)}}`),
indexed by `ℕ` (`0` past `d`). -/
def cf (ι : Side) (i : ℕ) : ℤ :=
  if h : i < X.C.d + 1 then X.C.coeff (X.vec ι) ⟨i, h⟩ else 0

/-- `f_ι(a, b)` by homogeneous Horner from the stored coefficients. -/
noncomputable def fC (ι : Side) (w : ℤ × ℤ) : Comp ℤ :=
  prim.hornerC (X.cf ι) w.1 w.2 X.C.d (X.cf ι X.C.d) 1

theorem ok_fC (ι : Side) (w : ℤ × ℤ) : (X.fC prim ι w).Ok := prim.ok_hornerC _ _ _ _ _ _

/-- `FactorPos(m)` (PDF p. 38): "the trivial empty factorization if `m = 1`, and a recursive call
to our main procedure `Factor(m)` (Definition 6.1) if `m ≥ 2`" (the test `m = 1` is not
charged). -/
noncomputable def factorPosC (m : ℤ) : Comp (List (ℕ × ℕ)) :=
  if m = 1 then Comp.pure [] else fac m.toNat

theorem ok_factorPosC (hfac : ∀ m, (fac m).Ok) (m : ℤ) : (factorPosC fac m).Ok := by
  unfold factorPosC
  split
  · exact Comp.ok_pure _
  · exact hfac _

/-- The non-skewness test of Lemma 3.6(2) together with the reduced basis it computes, at the
cost the paper states. Lemma 3.6(2) (PDF p. 24): "A deterministic algorithm tests non-skewness in
`O((ln N)³)` time and `O(ln N)` space." Its proof (PDF p. 25): "Apply Proposition 2.3(1) to the
basis `(q, 0), (r_q, 1)` of `Λ_{q,r_q}` to obtain a reduced basis `(v₁, v₂)` in deterministic
`O((ln N)³)` time and `O(ln N)` space, and test non-skewness by checking
`‖v₁‖₂² S_skew² ≥ q`." One charge, the field `nonSkew` of `StatedStepCosts` (within
`C · (lg N)³` time and `C · lg N` space), returns the test's bit and the reduced basis `(v₁, v₂)`
(reused by the sampler, as in the proof). -/
noncomputable def nonSkewC [sc : StatedStepCosts prim.C] (q rq : ℕ) :
    Comp (Bool × ((ℤ × ℤ) × (ℤ × ℤ))) :=
  haveI := Classical.dec (X.C.P.NonSkewed q rq)
  Comp.charge (sc.nonSkew X.C.N).time (sc.nonSkew X.C.N).space
    (decide (X.C.P.NonSkewed q rq), lagrangeGauss ((q : ℤ), 0) ((rq : ℤ), 1))

theorem ok_nonSkewC [StatedStepCosts prim.C]
    (q rq : ℕ) : (X.nonSkewC prim q rq).Ok := Comp.ok_charge _ _ _

/-- `⌊½√N⌋`: `⌊√N⌋` (`fsqrtC`) then `divC` by `2`. -/
noncomputable def sqrtHalfC : Comp ℤ :=
  prim.fsqrtC X.C.N >>=ᶜ fun s => prim.divC s 2 >>=ᶜ fun qr => Comp.pure qr.1

theorem ok_sqrtHalfC : (X.sqrtHalfC prim).Ok :=
  Comp.ok_bind (prim.ok_fsqrtC _) fun _ => Comp.ok_bind (prim.ok_divC _ _) fun _ =>
    Comp.ok_pure _

/-! #### The draw `a ∼ Unif(Λ_{q,r_q} ∩ B_q)` (Lemma 3.6(2), PDF pp. 24–25) -/

/-- The sampler's data: the reduced basis `(v₁, v₂)` and `(K₁, K₂)`. -/
abbrev BoxData := ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ)

/-- `K = ⌊2E_q/‖v‖₂⌋ = ⌊√⌊4E_q²/‖v‖²⌋⌋` (proof of Lemma 3.6(2), PDF p. 25: "putting
`K_i := ⌊2E_q/‖v_i‖₂⌋ ≥ 1`"). The paper states no cost for this step, so its §2.1 arithmetic is
charged at §2.1 cost: `‖v‖²` (two `mul`, one `add`), `4E_q²` (two `mul`), the quotient (`divC`),
the integer square root (`fsqrtC`). -/
noncomputable def kC (E : ℤ) (v : ℤ × ℤ) : Comp ℤ :=
  (prim.mul v.1 v.1).run >>=ᶜ fun a => (prim.mul v.2 v.2).run >>=ᶜ fun b =>
  (prim.add a b).run >>=ᶜ fun n => (prim.mul 4 E).run >>=ᶜ fun e4 =>
  (prim.mul e4 E).run >>=ᶜ fun e2 => prim.divC e2 n >>=ᶜ fun qr => prim.fsqrtC qr.1

theorem ok_kC (E : ℤ) (v : ℤ × ℤ) : (kC prim E v).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_divC _ _) fun _ =>
    prim.ok_fsqrtC _

/-- The sampler's setup from the reduced basis `v = (v₁, v₂)` that `nonSkewC` returned (no
second reduction: the proof of Lemma 3.6(2), PDF p. 25, reuses it): `K₁, K₂`. -/
noncomputable def boxSetupC (v : (ℤ × ℤ) × (ℤ × ℤ)) (E : ℤ) : Comp BoxData :=
  kC prim E v.1 >>=ᶜ fun K₁ => kC prim E v.2 >>=ᶜ fun K₂ => Comp.pure (v, (K₁, K₂))

theorem ok_boxSetupC (v : (ℤ × ℤ) × (ℤ × ℤ)) (E : ℤ) : (boxSetupC prim v E).Ok :=
  Comp.ok_bind (ok_kC prim _ _) fun _ => Comp.ok_bind (ok_kC prim _ _) fun _ => Comp.ok_pure _

/-- The deterministic part of one proposal, within the cost the paper states per proposal. Lemma
3.6(2) (PDF p. 24): "an exact rejection sampler draws from `Unif(Λ_{q,r_q} ∩ B_q)` with
per-proposal acceptance probability `≥ 1/825`, taking `O((ln N)²)` time and deterministic
`O(ln N)` space per proposal." From the draws `u₁, u₂`: `x_i = u_i − K_i`, the point
`(a, b) = x₁v₁ + x₂v₂`, accepted iff `(a, b) ∈ B_q = (ℤ ∩ [¾E_q, E_q]) × (ℤ ∩ [⅛E_q, ¼E_q])`
(Definition 2.7(4), PDF p. 11). One charge, the field `boxPoint` of `StatedStepCosts` (within
`C · (lg N)²` time and `C · lg N` space). -/
noncomputable def boxPtC [sc : StatedStepCosts prim.C] (E : ℤ) (bd : BoxData) (u₁ u₂ : ℕ) :
    Comp (Option (Option (ℤ × ℤ))) :=
  let x₁ : ℤ := (u₁ : ℤ) - bd.2.1
  let x₂ : ℤ := (u₂ : ℤ) - bd.2.2
  let a : ℤ := x₁ * bd.1.1.1 + x₂ * bd.1.2.1
  let b : ℤ := x₁ * bd.1.1.2 + x₂ * bd.1.2.2
  Comp.charge (sc.boxPoint X.C.N).time (sc.boxPoint X.C.N).space
    (if 3 * E ≤ 4 * a ∧ a ≤ E ∧ E ≤ 8 * b ∧ 4 * b ≤ E then some (some (a, b)) else some none)

theorem ok_boxPtC [StatedStepCosts prim.C] (E : ℤ) (bd : BoxData)
    (u₁ u₂ : ℕ) : (X.boxPtC prim E bd u₁ u₂).Ok :=
  Comp.ok_charge _ _ _

/-- One proposal (proof of Lemma 3.6(2), PDF p. 25: "Drawing `(x₁, x₂) ∼ Unif([−K₁, K₁] ×
[−K₂, K₂])` and accepting iff `x₁v₁ + x₂v₂ ∈ B_q` yields the exact rejection sampler"): the two
coordinate draws `u_i` uniform on `{0, …, 2K_i}` are the §2.1 capped uniform primitive (cap
`⌈10(L̂₁+1)²⌉`; a timeout is `none`); the rest of the proposal is `boxPtC`, within the stated
per-proposal cost. -/
noncomputable def boxPropC [StatedStepCosts prim.C] (E : ℤ)
    (bd : BoxData) (k₁ k₂ : ℕ) : Comp (Option (Option (ℤ × ℤ))) :=
  prim.drawU k₁ X.C.P.Tel >>=ᶜ fun o₁ => match o₁ with
  | none => Comp.pure none
  | some u₁ => prim.drawU k₂ X.C.P.Tel >>=ᶜ fun o₂ => match o₂ with
    | none => Comp.pure none
    | some u₂ => X.boxPtC prim E bd u₁ u₂

/-- The proposal at the draw bounds `2K_i + 1` that `boxDrawC` computes. -/
noncomputable abbrev boxPropAt [StatedStepCosts prim.C] (E : ℤ)
    (bd : BoxData) : Comp (Option (Option (ℤ × ℤ))) :=
  X.boxPropC prim E bd (2 * bd.2.1.toNat + 1) (2 * bd.2.2.toNat + 1)

theorem ok_boxPropC [StatedStepCosts prim.C] (E : ℤ)
    (bd : BoxData) (k₁ k₂ : ℕ) : (X.boxPropC prim E bd k₁ k₂).Ok := by
  unfold boxPropC
  refine Comp.ok_bind (prim.ok_drawU _ _) fun o₁ => ?_
  rcases o₁ with _ | u₁
  · exact Comp.ok_pure _
  · refine Comp.ok_bind (prim.ok_drawU _ _) fun o₂ => ?_
    rcases o₂ with _ | u₂
    · exact Comp.ok_pure _
    · exact X.ok_boxPtC prim _ _ _ _

/-- The draw bound `2K + 1` (`K ≥ 0` read as a natural number) by two §2.1 operations, `mul` and
`add`; the paper states no cost for it, so it is charged at §2.1 cost. -/
noncomputable def boxBoundC (K : ℤ) : Comp ℕ :=
  (prim.mul 2 (K.toNat : ℤ)).run >>=ᶜ fun t => (prim.add t 1).run >>=ᶜ fun k => Comp.pure k.toNat

theorem ok_boxBoundC (K : ℤ) : (boxBoundC prim K).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_pure _

theorem out_boxBoundC (K : ℤ) (ω : ℕ → Bool) :
    (boxBoundC prim K).out ω = some (2 * K.toNat + 1) := by
  simp only [boxBoundC, Comp.out_bind, DetCost.out_run, Option.bind_some]
  have : ((2 : ℤ) * (K.toNat : ℤ) + 1).toNat = 2 * K.toNat + 1 := by omega
  rw [this]; rfl

/-- **The capped draw `a ∼ Unif(Λ_{q,r_q} ∩ B_q)`** ("capped at `⌈10⁴(L̂₁+1)³⌉` proposals; output
`FAIL` if exceeded", PDF p. 38): `none` on timeout. The two draw bounds `2K_i + 1` are computed
once (`boxBoundC`), before the capped loop of proposals. -/
noncomputable def boxDrawC [StatedStepCosts prim.C] (E : ℤ)
    (bd : BoxData) : Comp (Option (ℤ × ℤ)) :=
  boxBoundC prim bd.2.1 >>=ᶜ fun k₁ => boxBoundC prim bd.2.2 >>=ᶜ fun k₂ =>
    Comp.capLoop X.C.P.Tbox (X.boxPropC prim E bd k₁ k₂)

theorem ok_boxDrawC [StatedStepCosts prim.C] (E : ℤ) (bd : BoxData) : (X.boxDrawC prim E bd).Ok :=
  Comp.ok_bind (ok_boxBoundC prim _) fun _ => Comp.ok_bind (ok_boxBoundC prim _) fun _ =>
    ⟨Comp.meas_capLoop (X.ok_boxPropC prim E bd _ _).1 _,
      Comp.returns_capLoop (X.ok_boxPropC prim E bd _ _).2 _⟩

/-- The bounds are deterministic: the draw's law is the capped loop's on the bounds `2K_i + 1`. -/
theorem outProb_boxDrawC [StatedStepCosts prim.C] (E : ℤ) (bd : BoxData)
    (Q : Option (ℤ × ℤ) → Prop) :
    (X.boxDrawC prim E bd).outProb Q =
      (Comp.capLoop X.C.P.Tbox (X.boxPropAt prim E bd)).outProb Q := by
  unfold boxDrawC
  rw [Comp.outProb_det_bind (ok_boxBoundC prim _).1 (out_boxBoundC prim _)
    (fun _ => Comp.meas_bind (ok_boxBoundC prim _).1 fun _ =>
      Comp.meas_capLoop (X.ok_boxPropC prim E bd _ _).1 _),
    Comp.outProb_det_bind (ok_boxBoundC prim _).1 (out_boxBoundC prim _)
    (fun _ => Comp.meas_capLoop (X.ok_boxPropC prim E bd _ _).1 _)]

/-! #### Checks read from a prime factorization (uncharged comparisons) -/

/-- "`v_p(n) ≤ 1` for all `p ∈ P(y)`" (`P(y) = {p prime : y/2 < p ≤ y}`), over the
factorization of `n`: comparisons only, not charged (the paper charges no comparison). -/
noncomputable def sqfreeDyC (y : ℤ) (fac' : List (ℕ × ℕ)) : Comp Bool :=
  Comp.pure (decide (∀ pe ∈ fac', y / 2 < (pe.1 : ℤ) → (pe.1 : ℤ) ≤ y → (pe.2 : ℤ) ≤ 1))

theorem ok_sqfreeDyC (y : ℤ) (fac' : List (ℕ × ℕ)) : (sqfreeDyC y fac').Ok := Comp.ok_pure _

/-- The integer `∏ p^e` whose prime factorization is the list `fl` of pairs `(p, e)`. -/
def facVal (fl : List (ℕ × ℕ)) : ℤ := ((fl.map fun pe => pe.1 ^ pe.2).prod : ℕ)

/-- `w̃_{y,u}(n)` as a reduced fraction `(numerator, denominator)`, computed from the prime
factorization `fl` of `n` (`n = facVal fl`): "Given the complete prime factorization of
`n ∈ [1, N]`, the exact reduced fraction `w̃_{y₁,u₀}(n)` is deterministically computable in
`(ln N)^{O(1)}` bit operations and `(ln N)^{O(1)}` space (and this holds for all `y₁ ≥ 2^{100}`
and `10 ≤ u₀ ≤ u_cap`)" (Lemma 3.5(1), PDF p. 18). The step reads only `y`, `u` and the
factorization; it is charged `(ln N)^{O(1)}`, the field `wTilde` of `StatedStepCosts`. For
`N ≥ N₀` every call gets `y ≥ 2^{100}`, `10 ≤ u ≤ u_cap` (`wtC_range_node`, `wtC_range_root`,
from Lemma 2.8(4)); below `N₀` that range is not known to hold, and the call is made as the paper
makes it, with no test (`Sec6/WtCostRange.lean`). -/
noncomputable def wtC [sc : StatedStepCosts prim.C] (y u : ℕ) (fl : List (ℕ × ℕ)) :
    Comp (ℕ × ℕ) :=
  prim.polyLogC (sc.wTilde X.C.N) ((wt y u (facVal fl)).num.toNat, (wt y u (facVal fl)).den)

/-- `(y*(X*, Y_k), u₀(X*, Y_k))` for the rational scale `X* = num/den` (Definition 2.7(3),
Lemma 2.8, PDF pp. 11–12): charged `(ln N)^{O(1)}`, the field `tuned` of `StatedStepCosts`;
returned as `(u₀, y*)`. -/
noncomputable def tunedC [sc : StatedStepCosts prim.C] (num den : ℤ) (k : ℕ) : Comp (ℕ × ℕ) :=
  prim.polyLogC (sc.tuned X.C.N) (X.C.P.tuned ((num : ℚ) / den) k)

/-- `E_q` (Definition 2.7(4)) and `T_try(q, κ)` (Definition 4.5), evaluated on demand: charged
`(ln N)^{O(1)}`, the field `eqTtry` of `StatedStepCosts` (Lemma 2.8; `T_try` see the module
docstring). -/
noncomputable def eqTtryC [sc : StatedStepCosts prim.C] (q : ℕ) (κ : ℝ) : Comp (ℕ × ℕ) :=
  prim.polyLogC (sc.eqTtry X.C.N) (X.C.P.Efun q, X.C.P.Ttry q κ)

/-- `e_{H₀}(p) = max{e : p^e ≤ H₀}` (Definition 2.7(4)), evaluated on demand: "evaluating `E_q`,
`e_{H₀}(p)`, and `(y*(X*, Y_k), u₀(X*, Y_k))` on demand … in `(ln N)^{O(1)}` bit operations and
`(ln N)^{O(1)}` space" (Lemma 2.8, PDF p. 12; the proof, p. 13: "Binary search and
multiplication compute … `e_{H₀}(p)`"). Charged `(ln N)^{O(1)}`, the field `eH0` of
`StatedStepCosts`. -/
noncomputable def eH0C [sc : StatedStepCosts prim.C] (p : ℕ) : Comp ℕ :=
  prim.polyLogC (sc.eH0 X.C.N) (X.C.P.eH0 p)

/-! #### The root step (Definition 4.5(1), PDF p. 38) -/

/-- What an accepted root trial carries: `a₀`, `n_rat`, `n_alg`, `n′_alg` and the factorizations
of `n_rat`, `n_alg`. -/
abbrev RootAccTuple := ((ℤ × ℤ) × ℤ) × (ℤ × ℤ) × List (ℕ × ℕ) × List (ℕ × ℕ)

/-- "Check `n ∈ ℤ ∩ [1, ⌊½√N⌋]`" (comparisons, not charged). -/
noncomputable def rangeC (s n : ℤ) : Comp Bool := Comp.pure (decide (1 ≤ n ∧ n ≤ s))

theorem ok_rangeC (s n : ℤ) : (rangeC s n).Ok := Comp.ok_pure _

theorem out_rangeC (s n : ℤ) (ω : ℕ → Bool) :
    (rangeC s n).out ω = some (decide (1 ≤ n ∧ n ≤ s)) := rfl

/-- One trial of the root step (the two bullets of Definition 4.5(1)):
* draw `a₀` (capped; `FAIL` on timeout); check `gcd(a₀, b₀) = 1` (else skip); `g* = gcd(a₀g₁ −
  b₀g₀, N)` (`SPLIT` if proper, skip if `N`);
* `n_rat = (a₀g₁ − b₀g₀)/q₀` (`divC`; "`∈ ℤ`" is the zero test of the remainder), `n_alg = f₁(a₀)`,
  `n′_alg = f₂(a₀)`; the range checks; `FactorPos(n_rat)`, `FactorPos(n_alg)`;
  `(y_r, u_r) = (y*(n_rat, B), u₀(n_rat, B))`, `(y_a, u_a) = (y*(M a₀ᵈ, Y₂), u₀(M a₀ᵈ, Y₂))`;
  `y_r, y_a ≥ 2¹⁰⁰`; `w̃_{y_r,u_r}(n_rat) > 0` and `v_p(n_rat) ≤ 1` for `p ∈ P(y_r)`;
  `p_acc = w̃_{y_a,u_a}(n_alg)` and the capped exact `Bernoulli(p_acc)` coin (`FAIL` on timeout).
The tests and comparisons are not charged (the paper charges none). -/
noncomputable def rootTrialC [StatedStepCosts prim.C] (s : ℤ) (q₀ : ℕ) (E : ℤ) (bd : BoxData) :
    Comp (TrialStep RootAccTuple) :=
  let P := X.C.P
  X.boxDrawC prim E bd >>=ᶜ fun o => match o with
  | none => Comp.pure .fail
  | some w =>
  prim.gcdC w.1 w.2 >>=ᶜ fun g₁ => if g₁ = 1 then
  (prim.mul w.1 X.C.g₁).run >>=ᶜ fun x₁ => (prim.mul w.2 X.C.g₀).run >>=ᶜ fun x₂ =>
  prim.subC x₁ x₂ >>=ᶜ fun x => prim.gcdC x P.N >>=ᶜ fun g =>
  Comp.gateC P.N g TrialStep.split .skip (
  prim.divC x q₀ >>=ᶜ fun qr => if qr.2 = 0 then
  X.fC prim .one w >>=ᶜ fun na => X.fC prim .two w >>=ᶜ fun na' =>
  rangeC s qr.1 >>=ᶜ fun r₁ => if r₁ then rangeC s na >>=ᶜ fun r₂ => if r₂ then
  rangeC s na' >>=ᶜ fun r₃ => if r₃ then
  factorPosC fac qr.1 >>=ᶜ fun fr => factorPosC fac na >>=ᶜ fun fa =>
  X.tunedC prim qr.1 1 P.J >>=ᶜ fun tr =>
  prim.powC w.1 X.C.d >>=ᶜ fun ad => (prim.mul P.M ad).run >>=ᶜ fun Mad =>
  X.tunedC prim Mad 1 2 >>=ᶜ fun ta =>
  if (2 : ℤ) ^ 100 ≤ (tr.2 : ℤ) ∧ (2 : ℤ) ^ 100 ≤ (ta.2 : ℤ) then
  X.wtC prim tr.2 tr.1 fr >>=ᶜ fun wr => if (0 : ℤ) < (wr.1 : ℤ) then
  sqfreeDyC tr.2 fr >>=ᶜ fun sq => if sq then
  X.wtC prim ta.2 ta.1 fa >>=ᶜ fun pa =>
  prim.drawB pa.1 pa.2 P.Tel >>=ᶜ fun c => match c with
    | none => Comp.pure .fail
    | some true => Comp.pure (.accept ((w, qr.1), (na, na'), fr, fa))
    | some false => Comp.pure .skip
  else Comp.pure .skip else Comp.pure .skip
  else Comp.pure .skip
  else Comp.pure .skip else Comp.pure .skip else Comp.pure .skip
  else Comp.pure .skip)
  else Comp.pure .skip

/-! #### `AlgNode` (Definition 4.5(2), PDF pp. 38–39) -/

/-- What an accepted node trial carries: `a`, `f_ι(a)`, `C_{ι′} = f_{ι′}(a)`, `C_ι = f_ι(a)/q`,
and the factorizations of `C_ι`, `C_{ι′}`. -/
abbrev NodeAccTuple := ((ℤ × ℤ) × ℤ × ℤ × ℤ) × List (ℕ × ℕ) × List (ℕ × ℕ)

/-- `y*_{t,ι}`. -/
def hyS (ι : Side) (e : HEntry) : ℤ := DescCtx.hy ι e

/-- `b*_{t₁} a*_{t₂} − a*_{t₁} b*_{t₂}` (two `mul`, one subtraction). -/
noncomputable def crossC (e₁ e₂ : HEntry) : Comp ℤ :=
  (prim.mul e₁.1.2 e₂.1.1).run >>=ᶜ fun x => (prim.mul e₁.1.1 e₂.1.2).run >>=ᶜ fun y =>
    prim.subC x y

theorem ok_crossC (e₁ e₂ : HEntry) : (crossC prim e₁ e₂).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    prim.ok_subC _ _

/-- The three checks "from its prime factorization" on `Δ′_t` (Definition 4.5(2), second
bullet): `gcd(Δ′_t, y*_{t,1}y*_{t,2}) = ∏_{(p,e)} p^{min(e, v_p(y*_{t,1}y*_{t,2}))} ≤ E_gcd`;
`∏_{p ∣ Δ′_t : ∃ t₁<t₂<r, p ∣ (b*_{t₁}a*_{t₂} − a*_{t₁}b*_{t₂})} p ≤ E_gcd`;
`∏_{p ∣ Δ′_t : p² ≤ H₀, v_p(Δ′_t) ≥ 2} p^{min(v_p(Δ′_t), e_{H₀}(p))} ≤ K₀`. The products,
powers and squares `p²` are §2.1 `mul`; the comparisons with `E_gcd`, `H₀`, `K₀` are not
charged. -/
noncomputable def facChecksC [StatedStepCosts prim.C] (H : List HEntry) (e : HEntry)
    (fd : List (ℕ × ℕ)) : Comp Bool :=
  let P := X.C.P
  (prim.mul e.2.1 e.2.2).run >>=ᶜ fun Y =>
  prim.prodC (fun pe : ℕ × ℕ => prim.vcapC pe.1 pe.2 Y 0 >>=ᶜ fun m => prim.powC pe.1 m) fd 1
    >>=ᶜ fun G => if G ≤ (P.Egcd : ℤ) then
  prim.prodC (fun pe : ℕ × ℕ =>
      Comp.anyPairC (fun e₁ e₂ => crossC prim e₁ e₂ >>=ᶜ fun D => prim.dvdC pe.1 D) H
        >>=ᶜ fun t => if t then Comp.pure (pe.1 : ℤ) else Comp.pure 1) fd 1
    >>=ᶜ fun R => if R ≤ (P.Egcd : ℤ) then
  prim.prodC (fun pe : ℕ × ℕ => (prim.mul pe.1 pe.1).run >>=ᶜ fun p2 =>
      if p2 ≤ (P.H0 : ℤ) ∧ (2 : ℤ) ≤ (pe.2 : ℤ) then
          X.eH0C prim pe.1 >>=ᶜ fun eh =>
            prim.powC pe.1 (if (pe.2 : ℤ) ≤ (eh : ℤ) then pe.2 else eh)
      else Comp.pure 1) fd 1
    >>=ᶜ fun K => Comp.pure (decide (K ≤ (P.K0 : ℤ)))
  else Comp.pure false else Comp.pure false

/-- The per-ancestor checks of the second bullet for one `t`: `Δ_t = |b*_t a − a*_t b|`,
`1 ≤ Δ_t ≤ ⌊½√N⌋`, `M_wed Δ_t ≥ a*_t E_q`, `Δ′_t = Δ_t/q^{v_q(Δ_t)}`, `FactorPos(Δ′_t)` and the
checks from its factorization. The products `a*_t E_q` and `M_wed Δ_t` are §2.1 `mul`; the
comparisons are not charged. -/
noncomputable def ancCheckC [StatedStepCosts prim.C] (s : ℤ) (q : ℕ) (E : ℤ) (H : List HEntry)
    (w : ℤ × ℤ) (e : HEntry) :
    Comp Bool :=
  (prim.mul e.1.2 w.1).run >>=ᶜ fun x => (prim.mul e.1.1 w.2).run >>=ᶜ fun y =>
  prim.subC x y >>=ᶜ fun D => Comp.absC D >>=ᶜ fun Δ =>
  rangeC s Δ >>=ᶜ fun r => if r then
  (prim.mul e.1.1 E).run >>=ᶜ fun aE => (prim.mul (X.C.P.Mwed : ℤ) Δ).run >>=ᶜ fun mΔ =>
  if aE ≤ mΔ then
  prim.stripC q Δ.toNat Δ >>=ᶜ fun Δ' => factorPosC fac Δ' >>=ᶜ fun fd =>
    X.facChecksC prim H e fd
  else Comp.pure false else Comp.pure false

/-- One trial of `AlgNode(ι, q, r_q; H)` in bucket `j` (the three bullets of Definition 4.5(2)).
The tests and comparisons are not charged (the paper charges none). -/
noncomputable def nodeTrialC [StatedStepCosts prim.C] (s : ℤ) (ι : Side) (j q : ℕ) (E : ℤ)
    (bd : BoxData)
    (H : List HEntry) : Comp (TrialStep NodeAccTuple) :=
  let P := X.C.P
  X.boxDrawC prim E bd >>=ᶜ fun o => match o with
  | none => Comp.pure .fail
  | some w =>
  prim.gcdC w.1 w.2 >>=ᶜ fun g₁ => if g₁ = 1 then
  (prim.mul w.1 X.C.g₁).run >>=ᶜ fun x₁ => (prim.mul w.2 X.C.g₀).run >>=ᶜ fun x₂ =>
  prim.subC x₁ x₂ >>=ᶜ fun x => prim.gcdC x P.N >>=ᶜ fun g =>
  Comp.gateC P.N g TrialStep.split .skip (
  Comp.allC (X.ancCheckC prim fac s q E H w) H >>=ᶜ fun anc => if anc then
  X.fC prim ι w >>=ᶜ fun fι => prim.divC fι q >>=ᶜ fun qr =>
  if qr.2 = 0 then X.fC prim ι.other w >>=ᶜ fun Co =>
  rangeC s qr.1 >>=ᶜ fun r₁ => if r₁ then rangeC s Co >>=ᶜ fun r₂ => if r₂ then
  prim.powC w.1 X.C.d >>=ᶜ fun ad => (prim.mul P.M ad).run >>=ᶜ fun Mad =>
  X.tunedC prim Mad q (if j + 2 ≤ P.J then j + 2 else P.J) >>=ᶜ fun t₁ =>
  X.tunedC prim Mad 1 (if j + 2 ≤ P.J then j + 2 else P.J) >>=ᶜ fun t₂ =>
  if (2 : ℤ) ^ 100 ≤ (t₁.2 : ℤ) ∧ (2 : ℤ) ^ 100 ≤ (t₂.2 : ℤ) then
  factorPosC fac qr.1 >>=ᶜ fun fS => factorPosC fac Co >>=ᶜ fun fO =>
  X.wtC prim t₁.2 t₁.1 fS >>=ᶜ fun w₁ => X.wtC prim t₂.2 t₂.1 fO >>=ᶜ fun w₂ =>
  (prim.mul w₁.1 w₂.1).run >>=ᶜ fun pn => (prim.mul w₁.2 w₂.2).run >>=ᶜ fun pd =>
  prim.drawB pn.toNat pd.toNat P.Tel >>=ᶜ fun c => match c with
    | none => Comp.pure .fail
    | some true => Comp.pure (.accept ((w, fι, Co, qr.1), fS, fO))
    | some false => Comp.pure .skip
  else Comp.pure .skip
  else Comp.pure .skip else Comp.pure .skip
  else Comp.pure .skip else Comp.pure .skip)
  else Comp.pure .skip

/-- One pass of `bucketC` on the state `(j, found)`: unless found, `j` is the bucket if
`Y_{j+1} < q`, else the state becomes `(j + 1, false)` (comparisons, not charged). -/
noncomputable def bucketPass (q : ℕ) (_ : Unit) (s : ℕ × Bool) : Comp (ℕ × Bool) :=
  Comp.pure (if s.2 then s else
    if (X.C.P.Y (s.1 + 1) : ℤ) < (q : ℤ) then (s.1, true) else (s.1 + 1, false))

/-- The bucket index `j` with `q ∈ I_j = (Y_{j+1}, Y_j]`: the first `j = 0, 1, …` with
`Y_{j+1} < q`, by the overwrite loop `bucketPass` over `k` passes from `(j, false)` (the `Y_j` are
stored Definition 2.7 parameters; the comparisons and the loop counter are not charged). -/
noncomputable def bucketC (q k j : ℕ) : Comp ℕ :=
  Comp.iterate (X.bucketPass q) (List.replicate k ()) (j, false) >>=ᶜ fun s => Comp.pure s.1

theorem ok_bucketC (q : ℕ) : ∀ k j, (X.bucketC q k j).Ok :=
  fun _ _ => Comp.ok_bind_pure (Comp.ok_iterate (fun _ _ => Comp.ok_pure _) _ _) _

/-- The gate before a child call: `g* = gcd(p, N)` (`SPLIT` if proper, `FAIL` if `N`), then
`p ∤ b` (else `FAIL`), then `call`. -/
noncomputable def childGateC {β : Type} (p : ℕ) (w : ℤ × ℤ) (call : Comp (DOut β)) :
    Comp (DOut β) :=
  prim.gcdC p X.C.N >>=ᶜ fun g => Comp.gateC X.C.N g DOut.split .fail (
    prim.dvdC p w.2 >>=ᶜ fun t => if t then Comp.pure .fail else call)

theorem ok_childGateC {β : Type} (p : ℕ) (w : ℤ × ℤ) {call : Comp (DOut β)} (h : call.Ok) :
    (X.childGateC prim p w call).Ok :=
  Comp.ok_bind (prim.ok_gcdC _ _) fun _ => Comp.ok_gateC _ _ _ _ (Comp.ok_bind (prim.ok_dvdC _ _)
    fun t => by
      split
      · exact Comp.ok_pure _
      · exact h)

/-- The child filter on a factorization entry `(p, e)` of `C_s` (Definition 4.5(2), PDF p. 39:
"each prime `p′ ∈ (B, y(j)]` dividing `C_s` with `p′ ∤ c_{s,d}` and `v_{p′}(C_s)` odd"):
`B < p ≤ y` and `e` odd are uncharged tests; `p ∤ c_{s,d}` by `dvdC` (a §2.1 division). -/
noncomputable def childOkC (y : ℕ) (cd : ℤ) (pe : ℕ × ℕ) : Comp Bool :=
  if (X.C.P.B : ℤ) < (pe.1 : ℤ) ∧ (pe.1 : ℤ) ≤ (y : ℤ) then
    prim.dvdC pe.1 cd >>=ᶜ fun t₃ => if t₃ then Comp.pure false else
      Comp.pure (decide (pe.2 % 2 = 1))
  else Comp.pure false

theorem ok_childOkC (y : ℕ) (cd : ℤ) (pe : ℕ × ℕ) : (X.childOkC prim y cd pe).Ok := by
  unfold childOkC
  split
  · refine Comp.ok_bind (prim.ok_dvdC _ _) fun t₃ => ?_
    split
    · exact Comp.ok_pure _
    · exact Comp.ok_pure _
  · exact Comp.ok_pure _

/-- The children of a node: for each factorization entry `(p, e)` of `C_s` in order, the child
filter, the gate, and `call p (a b⁻¹ mod p)` (`resC`). -/
noncomputable def kidsC {β : Type} [Sized β] (y : ℕ) (cd : ℤ) (w : ℤ × ℤ) (fs : List (ℕ × ℕ))
    (call : ℕ → ℕ → Comp (DOut (List β))) : Comp (DOut (List β)) :=
  Comp.seqC (fun pe : ℕ × ℕ => X.childOkC prim y cd pe >>=ᶜ fun t => if t then
      X.childGateC prim pe.1 w (prim.resC w.1 w.2 pe.1 >>=ᶜ fun r => call pe.1 r)
    else Comp.pure (.ok [])) fs

theorem ok_kidsC {β : Type} [Sized β] (y : ℕ) (cd : ℤ) (w : ℤ × ℤ) (fs : List (ℕ × ℕ))
    {call : ℕ → ℕ → Comp (DOut (List β))} (h : ∀ p r, (call p r).Ok) :
    (X.kidsC prim y cd w fs call).Ok :=
  Comp.ok_seqC (fun pe => Comp.ok_bind (X.ok_childOkC prim _ _ _) fun t => by
    split
    · exact X.ok_childGateC prim _ _ (Comp.ok_bind (prim.ok_resC _ _ _) fun _ => h _ _)
    · exact Comp.ok_pure _) fs

/-- **`AlgNode(ι, q, r_q; H)`** with sign `σ_par` (Definition 4.5(2)): the gate `gcd(q, N)`;
non-skewness (with the reduced basis, `nonSkewC`), `q ∤ y*_{t,ι′}`,
`q ∤ |b*_{t₁}a*_{t₂} − a*_{t₁}b*_{t₂}|` ("if any check fails, output `FAIL`"); `E_q`, `T_try(q)`;
the trials; on acceptance, if `j ≤ J − 3`, the children on side `ι` (sign `−σ_par`, not charged)
then side `ι′` (sign `σ_par`), primes in the order of the factorization. `fuel` bounds the depth
for Lean only. -/
noncomputable def algNodeC [StatedStepCosts prim.C] (s : ℤ) : ℕ → Side → ℕ → ℕ → List HEntry → ℤ →
    Comp (DOut (List NodeOut))
  | 0, _, _, _, _, _ => Comp.pure .fail
  | fuel + 1, ι, q, rq, H, σ =>
    let P := X.C.P
    prim.gcdC q P.N >>=ᶜ fun g => Comp.gateC P.N g DOut.split .fail (
    X.nonSkewC prim q rq >>=ᶜ fun ns => if ns.1 then
    Comp.anyC (fun e => prim.dvdC q (hyS ι.other e)) H >>=ᶜ fun b₁ => if b₁ then Comp.pure .fail
    else
    Comp.anyPairC (fun e₁ e₂ => crossC prim e₁ e₂ >>=ᶜ fun D => Comp.absC D >>=ᶜ fun aD =>
      prim.dvdC q aD) H >>=ᶜ fun b₂ => if b₂ then Comp.pure .fail else
    X.bucketC q P.J 0 >>=ᶜ fun j =>
    X.eqTtryC prim q 2 >>=ᶜ fun ET =>
    boxSetupC prim ns.2 ET.1 >>=ᶜ fun bd =>
    Comp.bindDC (Comp.trialLoopC (X.nodeTrialC prim fac s ι j q ET.1 bd H) ET.2) fun acc =>
    let w := acc.1.1
    let me : NodeOut := ⟨ι, w, σ, acc.2.1, acc.2.2⟩
    if j + 3 ≤ P.J then
      let H' := H ++ [(w, if ι = .one then acc.1.2.1 else acc.1.2.2.1,
        if ι = .one then acc.1.2.2.1 else acc.1.2.1)]
      Comp.bindDC (X.kidsC prim (P.ycap j) (X.cds ι) w acc.2.1 fun p r =>
          algNodeC s fuel ι p r H' (-σ)) fun rs₁ =>
      Comp.bindDC (X.kidsC prim (P.ycap j) (X.cds ι.other) w acc.2.2 fun p r =>
          algNodeC s fuel ι.other p r H' σ) fun rs₂ =>
      Comp.pure (.ok (me :: (rs₁ ++ rs₂)))
    else Comp.pure (.ok [me])
    else Comp.pure .fail)

/-- **`DescentTree(q₀)`** with the paper's caps (Definition 4.5(1)). Preconditions (not checked,
as in the paper): `gcd(c_{1,d} c_{2,d}, N) = 1`, `q₀ ∈ P₀(g₀, g₁)`, `q₀ ∤ c_{1,d} c_{2,d}`. -/
noncomputable def descentTreeC [StatedStepCosts prim.C] (q₀ : ℕ) : Comp (DOut TreeOut) :=
  let P := X.C.P
  X.sqrtHalfC prim >>=ᶜ fun s =>
  prim.resC X.C.g₀ X.C.g₁ q₀ >>=ᶜ fun rr =>
  X.nonSkewC prim q₀ rr >>=ᶜ fun ns => if ns.1 then
  X.eqTtryC prim q₀ 2.75 >>=ᶜ fun ET =>
  boxSetupC prim ns.2 ET.1 >>=ᶜ fun bd =>
  Comp.bindDC (Comp.trialLoopC (X.rootTrialC prim fac s q₀ ET.1 bd) ET.2) fun acc =>
    let w := acc.1.1
    factorPosC fac acc.2.1.2 >>=ᶜ fun fa' =>
    Comp.bindDC (X.kidsC prim (P.Y 2) (X.cds .one) w acc.2.2.2 fun p r =>
        X.algNodeC prim fac s P.J .one p r [(w, acc.2.1.1, acc.2.1.2)] 1) fun rs =>
    Comp.pure (.ok ⟨w, acc.1.2, acc.2.2.1, acc.2.2.2, fa', rs⟩)
  else Comp.pure .fail

/-! ### The capped `DescentTree` returns a value on every coin sequence and is measurable -/

variable {fac}

theorem ok_rootTrialC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok) (s : ℤ) (q₀ : ℕ) (E : ℤ)
    (bd : BoxData) :
    (X.rootTrialC prim fac s q₀ E bd).Ok := by
  unfold rootTrialC
  refine Comp.ok_bind (X.ok_boxDrawC prim E bd) fun o => ?_
  rcases o with _ | w
  · exact Comp.ok_pure _
  dsimp only
  refine Comp.ok_bind (prim.ok_gcdC _ _) fun _ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (prim.ok_subC _ _) fun _ => Comp.ok_bind (prim.ok_gcdC _ _) fun _ =>
    Comp.ok_gateC _ _ _ _ ?_
  refine Comp.ok_bind (prim.ok_divC _ _) fun _ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (X.ok_fC prim _ _) fun _ => Comp.ok_bind (X.ok_fC prim _ _) fun _ =>
    Comp.ok_bind (ok_rangeC _ _) fun r₁ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (ok_rangeC _ _) fun r₂ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (ok_rangeC _ _) fun r₃ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (ok_factorPosC fac hfac _) fun _ =>
    Comp.ok_bind (ok_factorPosC fac hfac _) fun _ =>
    Comp.ok_bind (prim.ok_polyLogC _ _) fun _ => Comp.ok_bind (prim.ok_powC _ _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_polyLogC _ _) fun _ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (prim.ok_polyLogC _ _) fun _ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (ok_sqfreeDyC _ _) fun sq => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (prim.ok_polyLogC _ _) fun _ => Comp.ok_bind (prim.ok_drawB _ _ _) fun c => ?_
  rcases c with _ | _ | _ <;> exact Comp.ok_pure _

theorem ok_facChecksC [StatedStepCosts prim.C] (H : List HEntry) (e : HEntry)
    (fd : List (ℕ × ℕ)) : (X.facChecksC prim H e fd).Ok := by
  unfold facChecksC
  refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_prodC (fun _ =>
    Comp.ok_bind (prim.ok_vcapC _ _ _ _) fun _ => prim.ok_powC _ _) _ _) fun _ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (prim.ok_prodC (fun _ => Comp.ok_bind (Comp.ok_anyPairC (fun _ _ =>
    Comp.ok_bind (ok_crossC prim _ _) fun _ => prim.ok_dvdC _ _) _) fun t => ?_) _ _) fun _ => ?_
  · split
    · exact Comp.ok_pure _
    · exact Comp.ok_pure _
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (prim.ok_prodC (fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ => ?_) _ _)
    fun _ => Comp.ok_pure _
  split
  · exact Comp.ok_bind (prim.ok_polyLogC _ _) fun _ => prim.ok_powC _ _
  · exact Comp.ok_pure _

theorem ok_ancCheckC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok) (s : ℤ) (q : ℕ) (E : ℤ)
    (H : List HEntry)
    (w : ℤ × ℤ) (e : HEntry) : (X.ancCheckC prim fac s q E H w e).Ok := by
  unfold ancCheckC
  refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (prim.ok_subC _ _) fun _ => Comp.ok_bind (Comp.ok_absC _) fun _ =>
    Comp.ok_bind (ok_rangeC _ _) fun r => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ => ?_
  split
  swap; · exact Comp.ok_pure _
  exact Comp.ok_bind (prim.ok_stripC _ _ _) fun _ => Comp.ok_bind (ok_factorPosC fac hfac _)
    fun _ => X.ok_facChecksC prim _ _ _

theorem ok_nodeTrialC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok) (s : ℤ) (ι : Side)
    (j q : ℕ) (E : ℤ)
    (bd : BoxData) (H : List HEntry) : (X.nodeTrialC prim fac s ι j q E bd H).Ok := by
  unfold nodeTrialC
  refine Comp.ok_bind (X.ok_boxDrawC prim E bd) fun o => ?_
  rcases o with _ | w
  · exact Comp.ok_pure _
  dsimp only
  refine Comp.ok_bind (prim.ok_gcdC _ _) fun _ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (prim.ok_subC _ _) fun _ => Comp.ok_bind (prim.ok_gcdC _ _) fun _ =>
    Comp.ok_gateC _ _ _ _ ?_
  refine Comp.ok_bind (Comp.ok_allC (X.ok_ancCheckC prim hfac s q E H w) _) fun anc => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (X.ok_fC prim _ _) fun _ => Comp.ok_bind (prim.ok_divC _ _) fun _ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (X.ok_fC prim _ _) fun _ => Comp.ok_bind (ok_rangeC _ _) fun r₁ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (ok_rangeC _ _) fun r₂ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (prim.ok_powC _ _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (prim.ok_polyLogC _ _) fun _ => Comp.ok_bind (prim.ok_polyLogC _ _) fun _ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (ok_factorPosC fac hfac _) fun _ =>
    Comp.ok_bind (ok_factorPosC fac hfac _) fun _ =>
    Comp.ok_bind (prim.ok_polyLogC _ _) fun _ => Comp.ok_bind (prim.ok_polyLogC _ _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (prim.ok_drawB _ _ _) fun c => ?_
  rcases c with _ | _ | _ <;> exact Comp.ok_pure _

theorem ok_algNodeC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok) (s : ℤ) :
    ∀ fuel ι q rq H σ, (X.algNodeC prim fac s fuel ι q rq H σ).Ok
  | 0, _, _, _, _, _ => Comp.ok_pure _
  | fuel + 1, ι, q, rq, H, σ => by
    unfold algNodeC
    refine Comp.ok_bind (prim.ok_gcdC _ _) fun _ => Comp.ok_gateC _ _ _ _ ?_
    refine Comp.ok_bind (X.ok_nonSkewC prim _ _) fun ns => ?_
    split
    swap; · exact Comp.ok_pure _
    refine Comp.ok_bind (Comp.ok_anyC (fun _ => prim.ok_dvdC _ _) _) fun b₁ => ?_
    split
    · exact Comp.ok_pure _
    refine Comp.ok_bind (Comp.ok_anyPairC (fun _ _ => Comp.ok_bind (ok_crossC prim _ _) fun _ =>
      Comp.ok_bind (Comp.ok_absC _) fun _ => prim.ok_dvdC _ _) _) fun b₂ => ?_
    split
    · exact Comp.ok_pure _
    refine Comp.ok_bind (X.ok_bucketC _ _ _) fun j => Comp.ok_bind (prim.ok_polyLogC _ _)
      fun ET => Comp.ok_bind (ok_boxSetupC prim _ _) fun bd =>
      Comp.ok_bindDC (Comp.ok_trialLoopC (X.ok_nodeTrialC prim hfac s ι j q _ bd H) _)
        fun acc => ?_
    split
    swap; · exact Comp.ok_pure _
    exact Comp.ok_bindDC (X.ok_kidsC prim _ _ _ _
      fun p r => ok_algNodeC hfac s fuel _ _ _ _ _) fun _ => Comp.ok_bindDC (X.ok_kidsC prim
        _ _ _ _ fun p r => ok_algNodeC hfac s fuel _ _ _ _ _) fun _ => Comp.ok_pure _

/-- **The capped `DescentTree` is measurable and returns a value on every coin sequence** (given
that the recursive `Factor` calls are). -/
theorem ok_descentTreeC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok)
    (q₀ : ℕ) : (X.descentTreeC prim fac q₀).Ok := by
  unfold descentTreeC
  refine Comp.ok_bind (X.ok_sqrtHalfC prim) fun s => Comp.ok_bind (prim.ok_resC _ _ _) fun rr =>
    Comp.ok_bind (X.ok_nonSkewC prim _ _) fun ns => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (prim.ok_polyLogC _ _) fun ET => Comp.ok_bind (ok_boxSetupC prim _ _)
    fun bd =>
    Comp.ok_bindDC (Comp.ok_trialLoopC (X.ok_rootTrialC prim hfac s q₀ _ bd) _) fun acc => ?_
  exact Comp.ok_bind (ok_factorPosC fac hfac _) fun _ => Comp.ok_bindDC (X.ok_kidsC prim _ _
    _ _ fun p r => X.ok_algNodeC prim hfac s _ _ _ _ _ _) fun _ => Comp.ok_pure _

end DescCtx

/-! ### `Q_good` for the algorithm actually run (Lemma 4.6(2), PDF p. 39) -/

/-- `DescentTree(q₀) ≠ FAIL`. -/
def DOut.NotFail {α : Type} : DOut α → Prop
  | .fail => False
  | _ => True

namespace PolyCtx

open Real

/-- `Q_good` (Lemma 4.6(2), PDF p. 39) for the capped `DescentTree` (`descentTreeC`):
"`Q_good := {q₀ ∈ Q₀(g₀, g₁) : q₀ ∤ c_{1,d} c_{2,d}, Pr_{ω_tree}[DescentTree(q₀) ≠ FAIL] ≥
1 − (ln N)^{−2}}`". The probability is over the coins of the whole call (the recursive `Factor`
calls included; `Factor` has zero error, so their outputs do not depend on their coins). -/
noncomputable def QgoodC (C : PolyCtx) (prim : Primitives) [StatedStepCosts prim.C]
    (fac : ℕ → Comp (List (ℕ × ℕ)))
    (c₁ c₂ : C.Vec) : Finset ℕ := by
  classical exact (C.P.goodRootPrimes C.g₀ C.g₁).filter fun (q₀ : ℕ) =>
    ¬ (q₀ : ℤ) ∣ C.cd c₁ * C.cd c₂ ∧
      ENNReal.ofReal (1 - (log C.N) ^ (-(2 : ℝ))) ≤
        ((DescCtx.mk C c₁ c₂).descentTreeC prim fac q₀).outProb DOut.NotFail

/-- The conclusion of Lemma 4.6(2) (PDF p. 39) for a pair `(c̃⁽¹⁾, c̃⁽²⁾)`, with `Q_good` for the
capped `DescentTree`: "`gcd(c_{1,d} c_{2,d}, N) = 1`, `gcd(g₁^{d−1} f̃′_ι(c_{ι,d} m_N), N) = 1`
(`ι = 1, 2`), and the subset `Q_good` … satisfies `|Q_good| ≥ ¾|P₀(g₀, g₁)|`". -/
def DescentReadyC (C : PolyCtx) (prim : Primitives) [StatedStepCosts prim.C]
    (fac : ℕ → Comp (List (ℕ × ℕ)))
    (c₁ c₂ : C.Vec) : Prop :=
  Int.gcd (C.cd c₁ * C.cd c₂) C.N = 1 ∧
    Int.gcd (C.g₁ ^ (C.d - 1) * (Polynomial.derivative (C.ftil c₁)).eval (C.cd c₁ * C.mN)) C.N = 1 ∧
    Int.gcd (C.g₁ ^ (C.d - 1) * (Polynomial.derivative (C.ftil c₂)).eval (C.cd c₂ * C.mN)) C.N = 1 ∧
    3 * (C.P.rootPrimes C.g₀ C.g₁).card ≤ 4 * (C.QgoodC prim fac c₁ c₂).card

end PolyCtx

end IntegerFactorization
