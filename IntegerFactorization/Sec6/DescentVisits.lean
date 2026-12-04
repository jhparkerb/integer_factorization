module

public import IntegerFactorization.Sec6.DescentCostTree

@[expose] public section

/-!
# The nodes an execution of `DescentTree(q₀)` visits (Lemma 4.6(1), PDF p. 39)

Lemma 4.6(1): "Every execution of `DescentTree(q₀)` visits at most `(log₂ N)^{⌈J/2⌉+1}` nodes in
total". An execution may end in `FAIL` or `SPLIT` after visiting nodes, so the count is that of
the run, whatever it outputs. A run of `Comp` reports its value and cost only, so the count is
read off an instrumented copy of the program:

* `DescCtx.algNodeV`, `DescCtx.descentTreeV`: Definition 4.5's capped `AlgNode` and
  `DescentTree` (`algNodeC`, `descentTreeC`), the same steps on the same coins, returning with the
  outcome the number of calls of `DescentTree` and `AlgNode` the run made (the root and every
  `AlgNode` called, whatever it returned). The loops over the children (`kidsV`, `seqPassV`, after
  `kidsC`, `Comp.seqC`) add the counts of the children they called.
* `Comp.Proj`: on every coin sequence one computation returns the image of what the other
  returns. `proj_algNodeV`, `proj_descentTreeV`: the instrumented copy projects onto the program,
  so `descentVisits q₀ ω`, the count of the run on the coin sequence `ω`, is defined exactly when
  the run of `descentTreeC` returns (`descentVisits_eq_none_iff`).
* `allOut_algNodeV`, `allOut_descentTreeV`: the paper's count (PDF p. 39). Children of `q ∈ I_j`
  lie in `I_{j'}`, `j' ≥ j + 2` (Lemma 2.8(3), `Num.ladder`), and a node has at most `⌊log₂ N⌋`
  children (`children_len_le`), so `AlgNode` at potential `ρ = ⌊(J − j(q))/2⌋` makes at most
  `nodeCnt ⌊log₂ N⌋ ρ` calls on every coin sequence, and `DescentTree` at most
  `nodeCnt ⌊log₂ N⌋ ⌊J/2⌋`. A run that returns a tree has visited exactly its root and its
  `nodes`.

The count needs `Factor` with zero error on `[2, ⌊½√N⌋]` (the children are read off the
factorizations of `C_ι, C_{ι′} ∈ [1, ⌊½√N⌋]`) and the numbers of `DescCtx.Num`; nothing of the
coins.
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp

namespace Comp

variable {α β : Type}

/-- `c` projects onto `c'` along `f`: on every coin sequence, `c'` returns `f` of what `c`
returns, and returns exactly when `c` does (costs are not compared). -/
def Proj (f : α → β) (c : Comp α) (c' : Comp β) : Prop := ∀ ω, (c.out ω).map f = c'.out ω

theorem proj_pure (f : α → β) (a : α) : Proj f (Comp.pure a) (Comp.pure (f a)) := fun _ => rfl

theorem proj_id (c : Comp α) : Proj id c c := fun ω => by simp

theorem proj_bind {γ δ : Type} [Sized γ] [Sized δ] {c : Comp γ} {c' : Comp δ} {g : γ → δ}
    {k : γ → Comp α} {k' : δ → Comp β} {f : α → β} (hc : Proj g c c')
    (hk : ∀ x, Proj f (k x) (k' (g x))) : Proj f (c >>=ᶜ k) (c' >>=ᶜ k') := by
  intro ω
  rw [Comp.out_bind, Comp.out_bind, ← hc (evens ω)]
  cases c.out (evens ω) with
  | none => rfl
  | some x => exact hk x _

theorem proj_bind_same {γ : Type} [Sized γ] {c : Comp γ} {k : γ → Comp α} {k' : γ → Comp β}
    {f : α → β} (hk : ∀ x, Proj f (k x) (k' x)) : Proj f (c >>=ᶜ k) (c >>=ᶜ k') :=
  proj_bind (proj_id c) hk

theorem proj_ite {p : Prop} [Decidable p] {a b : Comp α} {a' b' : Comp β} {f : α → β}
    (ha : p → Proj f a a') (hb : ¬ p → Proj f b b') :
    Proj f (if p then a else b) (if p then a' else b') := by
  by_cases h : p
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem proj_gateC {N g : ℕ} {mk : ℕ → α} {onN : α} {k : Comp α} {mk' : ℕ → β} {onN' : β}
    {k' : Comp β} {f : α → β} (h1 : f (mk g) = mk' g) (h2 : f onN = onN') (hk : Proj f k k') :
    Proj f (gateC N g mk onN k) (gateC N g mk' onN' k') := by
  unfold gateC
  refine proj_ite (fun _ => ?_) fun _ => proj_ite (fun _ => ?_) fun _ => hk
  · rw [← h1]; exact proj_pure f _
  · rw [← h2]; exact proj_pure f _

theorem proj_iterate {γ σ τ : Type} [Sized σ] [Sized τ] {step : γ → σ → Comp σ}
    {step' : γ → τ → Comp τ} {g : σ → τ} (h : ∀ x s, Proj g (step x s) (step' x (g s))) :
    ∀ (l : List γ) (s : σ), Proj g (iterate step l s) (iterate step' l (g s))
  | [], s => proj_pure g s
  | x :: xs, s => fun ω => by
    rw [out_iterate_cons, out_iterate_cons, ← h x s (evens ω)]
    cases (step x s).out (evens ω) with
    | none => rfl
    | some s' => exact proj_iterate h xs s' _

end Comp

namespace DescCtx

open _root_.IntegerFactorization.Comp

variable (X : DescCtx) (prim : Primitives) (fac : ℕ → Comp (List (ℕ × ℕ)))

/-! ### The instrumented program -/

/-- The state of a loop over the children after one more child: the child's outcome appended as
in `Comp.seqPass`, its count added. -/
def catV {β : Type} (acc : List β) (n : ℕ) : DOut (List β) × ℕ → DOut (List β) × ℕ
  | (.ok r, m) => (.ok (acc ++ r), n + m)
  | (.fail, m) => (.fail, n + m)
  | (.split g, m) => (.split g, n + m)

/-- `Comp.seqPass` with the count: while every earlier child succeeded, run the next and add its
count; after a `FAIL` or `SPLIT` the state is kept. -/
noncomputable def seqPassV {γ β : Type} [Sized β] (body : γ → Comp (DOut (List β) × ℕ))
    (x : γ) : DOut (List β) × ℕ → Comp (DOut (List β) × ℕ)
  | (.ok acc, n) => body x >>=ᶜ fun v => Comp.pure (catV acc n v)
  | s => Comp.pure s

/-- `childGateC` with the count: a gate that stops the child calls nothing (count `0`). -/
noncomputable def childGateV {β : Type} (p : ℕ) (w : ℤ × ℤ) (call : Comp (DOut β × ℕ)) :
    Comp (DOut β × ℕ) :=
  prim.gcdC p X.C.N >>=ᶜ fun g => Comp.gateC X.C.N g (fun g => (DOut.split g, 0)) (.fail, 0) (
    prim.dvdC p w.2 >>=ᶜ fun t => if t then Comp.pure (.fail, 0) else call)

/-- `kidsC` with the count: the sum of the counts of the children called. -/
noncomputable def kidsV {β : Type} [Sized β] (y : ℕ) (cd : ℤ) (w : ℤ × ℤ) (fs : List (ℕ × ℕ))
    (call : ℕ → ℕ → Comp (DOut (List β) × ℕ)) : Comp (DOut (List β) × ℕ) :=
  Comp.iterate (seqPassV fun pe : ℕ × ℕ => X.childOkC prim y cd pe >>=ᶜ fun t => if t then
      X.childGateV prim pe.1 w (prim.resC w.1 w.2 pe.1 >>=ᶜ fun r => call pe.1 r)
    else Comp.pure (.ok [], 0)) fs (.ok [], 0)

/-- **`AlgNode` with the count of the nodes it visits**: `algNodeC` (Definition 4.5(2)) step by
step on the same coins, returning with the outcome `1` (this call) plus the counts of the
children it called, whatever the outcome. -/
noncomputable def algNodeV [StatedStepCosts prim.C] (s : ℤ) : ℕ → Side → ℕ → ℕ → List HEntry →
    ℤ → Comp (DOut (List NodeOut) × ℕ)
  | 0, _, _, _, _, _ => Comp.pure (.fail, 1)
  | fuel + 1, ι, q, rq, H, σ =>
    let P := X.C.P
    prim.gcdC q P.N >>=ᶜ fun g => Comp.gateC P.N g (fun g => (DOut.split g, 1)) (.fail, 1) (
    X.nonSkewC prim q rq >>=ᶜ fun ns => if ns.1 then
    Comp.anyC (fun e => prim.dvdC q (hyS ι.other e)) H >>=ᶜ fun b₁ => if b₁ then
      Comp.pure (.fail, 1)
    else
    Comp.anyPairC (fun e₁ e₂ => crossC prim e₁ e₂ >>=ᶜ fun D => Comp.absC D >>=ᶜ fun aD =>
      prim.dvdC q aD) H >>=ᶜ fun b₂ => if b₂ then Comp.pure (.fail, 1) else
    X.bucketC q P.J 0 >>=ᶜ fun j =>
    X.eqTtryC prim q 2 >>=ᶜ fun ET =>
    boxSetupC prim ns.2 ET.1 >>=ᶜ fun bd =>
    Comp.trialLoopC (X.nodeTrialC prim fac s ι j q ET.1 bd H) ET.2 >>=ᶜ fun o => match o with
    | .fail => Comp.pure (.fail, 1)
    | .split g => Comp.pure (.split g, 1)
    | .ok acc =>
      let w := acc.1.1
      let me : NodeOut := ⟨ι, w, σ, acc.2.1, acc.2.2⟩
      if j + 3 ≤ P.J then
        let H' := H ++ [(w, if ι = .one then acc.1.2.1 else acc.1.2.2.1,
          if ι = .one then acc.1.2.2.1 else acc.1.2.1)]
        X.kidsV prim (P.ycap j) (X.cds ι) w acc.2.1 (fun p r =>
            algNodeV s fuel ι p r H' (-σ)) >>=ᶜ fun v₁ => match v₁ with
        | (.fail, n₁) => Comp.pure (.fail, 1 + n₁)
        | (.split g, n₁) => Comp.pure (.split g, 1 + n₁)
        | (.ok rs₁, n₁) =>
          X.kidsV prim (P.ycap j) (X.cds ι.other) w acc.2.2 (fun p r =>
              algNodeV s fuel ι.other p r H' σ) >>=ᶜ fun v₂ => match v₂ with
          | (.fail, n₂) => Comp.pure (.fail, 1 + n₁ + n₂)
          | (.split g, n₂) => Comp.pure (.split g, 1 + n₁ + n₂)
          | (.ok rs₂, n₂) => Comp.pure (.ok (me :: (rs₁ ++ rs₂)), 1 + n₁ + n₂)
      else Comp.pure (.ok [me], 1)
    else Comp.pure (.fail, 1))

/-- **`DescentTree(q₀)` with the count of the nodes it visits**: `descentTreeC` (Definition
4.5(1)) step by step on the same coins, returning with the outcome `1` (the root) plus the counts
of the `AlgNode` calls on the root's children, whatever the outcome. -/
noncomputable def descentTreeV [StatedStepCosts prim.C] (q₀ : ℕ) : Comp (DOut TreeOut × ℕ) :=
  let P := X.C.P
  X.sqrtHalfC prim >>=ᶜ fun s =>
  prim.resC X.C.g₀ X.C.g₁ q₀ >>=ᶜ fun rr =>
  X.nonSkewC prim q₀ rr >>=ᶜ fun ns => if ns.1 then
  X.eqTtryC prim q₀ 2.75 >>=ᶜ fun ET =>
  boxSetupC prim ns.2 ET.1 >>=ᶜ fun bd =>
  Comp.trialLoopC (X.rootTrialC prim fac s q₀ ET.1 bd) ET.2 >>=ᶜ fun o => match o with
  | .fail => Comp.pure (.fail, 1)
  | .split g => Comp.pure (.split g, 1)
  | .ok acc =>
    let w := acc.1.1
    factorPosC fac acc.2.1.2 >>=ᶜ fun fa' =>
    X.kidsV prim (P.Y 2) (X.cds .one) w acc.2.2.2 (fun p r =>
        X.algNodeV prim fac s P.J .one p r [(w, acc.2.1.1, acc.2.1.2)] 1) >>=ᶜ fun v =>
    match v with
    | (.fail, n) => Comp.pure (.fail, 1 + n)
    | (.split g, n) => Comp.pure (.split g, 1 + n)
    | (.ok rs, n) => Comp.pure (.ok ⟨w, acc.1.2, acc.2.2.1, acc.2.2.2, fa', rs⟩, 1 + n)
  else Comp.pure (.fail, 1)

/-- **The number of nodes the execution of `DescentTree(q₀)` on the coin sequence `ω` visits**
(the root and every `AlgNode` called), `none` if the execution does not return
(`descentVisits_eq_none_iff`). -/
noncomputable def descentVisits [StatedStepCosts prim.C] (q₀ : ℕ) (ω : ℕ → Bool) : Option ℕ :=
  ((X.descentTreeV prim fac q₀).out ω).map Prod.snd

/-! ### The instrumented program is the program -/

variable {X prim fac}

theorem proj_kidsV {β : Type} [Sized β] (y : ℕ) (cd : ℤ) (w : ℤ × ℤ) (fs : List (ℕ × ℕ))
    {call : ℕ → ℕ → Comp (DOut (List β) × ℕ)} {call' : ℕ → ℕ → Comp (DOut (List β))}
    (h : ∀ p r, Comp.Proj Prod.fst (call p r) (call' p r)) :
    Comp.Proj Prod.fst (X.kidsV prim y cd w fs call) (X.kidsC prim y cd w fs call') := by
  unfold kidsV kidsC Comp.seqC
  refine Comp.proj_iterate (g := Prod.fst) (fun pe st => ?_) fs
    ((DOut.ok [] : DOut (List β)), 0)
  rcases st with ⟨_ | g | acc, n⟩
  · exact Comp.proj_pure _ _
  · exact Comp.proj_pure _ _
  · show Comp.Proj Prod.fst (_ >>=ᶜ fun v => Comp.pure (catV acc n v)) (Comp.bindDC _ _)
    unfold Comp.bindDC
    refine Comp.proj_bind (g := Prod.fst) ?_ fun v => ?_
    · refine Comp.proj_bind_same fun t => Comp.proj_ite (fun _ => ?_) fun _ => Comp.proj_pure _ _
      unfold childGateV childGateC
      refine Comp.proj_bind_same fun g => Comp.proj_gateC rfl rfl ?_
      refine Comp.proj_bind_same fun t => Comp.proj_ite (fun _ => Comp.proj_pure _ _) fun _ => ?_
      exact Comp.proj_bind_same fun r => h _ _
    · rcases v with ⟨_ | g | r, m⟩ <;> exact Comp.proj_pure _ _

/-- `algNodeV` projects onto `algNodeC`. -/
theorem proj_algNodeV [StatedStepCosts prim.C] (s : ℤ) : ∀ (fuel : ℕ) (ι : Side) (q rq : ℕ)
    (H : List HEntry) (σ : ℤ),
    Comp.Proj Prod.fst (X.algNodeV prim fac s fuel ι q rq H σ)
      (X.algNodeC prim fac s fuel ι q rq H σ)
  | 0, _, _, _, _, _ => by unfold algNodeV algNodeC; exact Comp.proj_pure _ _
  | fuel + 1, ι, q, rq, H, σ => by
    unfold algNodeV algNodeC Comp.bindDC
    refine Comp.proj_bind_same fun g => Comp.proj_gateC rfl rfl ?_
    refine Comp.proj_bind_same fun ns => Comp.proj_ite (fun _ => ?_) fun _ => Comp.proj_pure _ _
    refine Comp.proj_bind_same fun b₁ =>
      Comp.proj_ite (fun _ => Comp.proj_pure _ _) fun _ => ?_
    refine Comp.proj_bind_same fun b₂ =>
      Comp.proj_ite (fun _ => Comp.proj_pure _ _) fun _ => ?_
    refine Comp.proj_bind_same fun j => Comp.proj_bind_same fun ET =>
      Comp.proj_bind_same fun bd => Comp.proj_bind_same fun o => ?_
    rcases o with _ | g | acc
    · exact Comp.proj_pure _ _
    · exact Comp.proj_pure _ _
    refine Comp.proj_ite (fun _ => ?_) fun _ => Comp.proj_pure _ _
    refine Comp.proj_bind (proj_kidsV _ _ _ _ fun p r => proj_algNodeV s fuel _ _ _ _ _)
      fun v => ?_
    rcases v with ⟨_ | g | rs₁, n₁⟩
    · exact Comp.proj_pure _ _
    · exact Comp.proj_pure _ _
    refine Comp.proj_bind (proj_kidsV _ _ _ _ fun p r => proj_algNodeV s fuel _ _ _ _ _)
      fun v => ?_
    rcases v with ⟨_ | g | rs₂, n₂⟩ <;> exact Comp.proj_pure _ _

/-- `descentTreeV` projects onto `descentTreeC`: the count is that of the program's run. -/
theorem proj_descentTreeV [StatedStepCosts prim.C] (q₀ : ℕ) :
    Comp.Proj Prod.fst (X.descentTreeV prim fac q₀) (X.descentTreeC prim fac q₀) := by
  unfold descentTreeV descentTreeC Comp.bindDC
  refine Comp.proj_bind_same fun s => Comp.proj_bind_same fun rr => Comp.proj_bind_same fun ns =>
    Comp.proj_ite (fun _ => ?_) fun _ => Comp.proj_pure _ _
  refine Comp.proj_bind_same fun ET => Comp.proj_bind_same fun bd =>
    Comp.proj_bind_same fun o => ?_
  rcases o with _ | g | acc
  · exact Comp.proj_pure _ _
  · exact Comp.proj_pure _ _
  refine Comp.proj_bind_same fun fa' => ?_
  refine Comp.proj_bind (proj_kidsV _ _ _ _ fun p r => proj_algNodeV s _ _ _ _ _ _) fun v => ?_
  rcases v with ⟨_ | g | rs, n⟩ <;> exact Comp.proj_pure _ _

/-- The count of a run is defined exactly when the run of `descentTreeC` returns. -/
theorem descentVisits_eq_none_iff [StatedStepCosts prim.C] (q₀ : ℕ) (ω : ℕ → Bool) :
    X.descentVisits prim fac q₀ ω = none ↔ (X.descentTreeC prim fac q₀).out ω = none := by
  rw [descentVisits, ← proj_descentTreeV q₀ ω, Option.map_eq_none_iff, Option.map_eq_none_iff]

/-! ### The count -/

/-- A result of the instrumented `AlgNode` (or of a loop of children): the count is at most `K`,
and a successful list has as many entries as the count. -/
def VisitOK {β : Type} (K : ℕ) (v : DOut (List β) × ℕ) : Prop :=
  v.2 ≤ K ∧ ∀ l, v.1 = .ok l → l.length = v.2

/-- `Factor` has zero error on `[2, s]`. -/
def FacTo (fac : ℕ → Comp (List (ℕ × ℕ))) (s : ℤ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → (m : ℤ) ≤ s → (fac m).AllOut (· = facList m)

theorem allOut_factorPosC {s m : ℤ} (hfac : FacTo fac s) (h1 : 1 ≤ m) (h2 : m ≤ s) :
    (factorPosC fac m).AllOut (· = facList m.toNat) := by
  unfold factorPosC
  by_cases hm : m = 1
  · subst hm; simp only [↓reduceIte]; exact Comp.allOut_pure (by simp [facList_one])
  · simp only [hm, ↓reduceIte]; exact hfac _ (by omega) (by omega)

variable (X prim) in
/-- The cofactors of an accepted node trial: `C_ι, C_{ι′} ∈ [1, s]` and their factorizations. -/
def NodeCof (s : ℤ) (a : NodeAccTuple) : Prop :=
  (1 ≤ a.1.2.2.2 ∧ a.1.2.2.2 ≤ s) ∧ (1 ≤ a.1.2.2.1 ∧ a.1.2.2.1 ≤ s) ∧
    a.2.1 = facList a.1.2.2.2.toNat ∧ a.2.2 = facList a.1.2.2.1.toNat

/-- An accepted node trial carries `NodeCof` (for any `E`, box data and ancestors). -/
theorem allOut_nodeTrialC_cof [StatedStepCosts prim.C] {s : ℤ} (hfac : FacTo fac s) (ι : Side)
    (j q : ℕ) (E : ℤ) (bd : BoxData) (H : List HEntry) :
    (X.nodeTrialC prim fac s ι j q E bd H).AllOut fun o => ∀ a, o = .accept a → NodeCof s a := by
  unfold nodeTrialC
  refine Comp.allOut_bind_any fun o => ?_
  rcases o with _ | w
  · exact Comp.allOut_pure (by intro a ha; cases ha)
  refine Comp.allOut_bind_any fun g₁ => ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ =>
    Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun g => ?_
  refine Comp.allOut_gateC (by intro a ha; cases ha) (by intro a ha; cases ha) ?_
  refine Comp.allOut_bind_any fun anc => ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_bind_any fun fι => Comp.allOut_bind_any fun qr => ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_bind_any fun Co => ?_
  refine Comp.allOut_det_bind (out_rangeC _ _) ?_
  refine Comp.allOut_ite (fun h3 => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_det_bind (out_rangeC _ _) ?_
  refine Comp.allOut_ite (fun h4 => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  have h3' := of_decide_eq_true h3
  have h4' := of_decide_eq_true h4
  refine Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ =>
    Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ => ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_bind (allOut_factorPosC hfac h3'.1 h3'.2) fun fS hfS => ?_
  refine Comp.allOut_bind (allOut_factorPosC hfac h4'.1 h4'.2) fun fO hfO => ?_
  refine Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ =>
    Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ =>
    Comp.allOut_bind_any fun c => ?_
  rcases c with _ | _ | _
  · exact Comp.allOut_pure (by intro a ha; cases ha)
  · exact Comp.allOut_pure (by intro a ha; cases ha)
  · refine Comp.allOut_pure ?_
    intro a ha
    cases ha
    exact ⟨h3', h4', hfS, hfO⟩

/-- The cofactor of an accepted root trial: `n_alg ∈ [1, s]` and its factorization. -/
def RootCof (s : ℤ) (a : RootAccTuple) : Prop :=
  (1 ≤ a.2.1.1 ∧ a.2.1.1 ≤ s) ∧ a.2.2.2 = facList a.2.1.1.toNat

/-- An accepted root trial carries `RootCof` (for any `E` and box data). -/
theorem allOut_rootTrialC_cof [StatedStepCosts prim.C] {s : ℤ} (hfac : FacTo fac s) (q₀ : ℕ)
    (E : ℤ) (bd : BoxData) :
    (X.rootTrialC prim fac s q₀ E bd).AllOut fun o => ∀ a, o = .accept a → RootCof s a := by
  unfold rootTrialC
  refine Comp.allOut_bind_any fun o => ?_
  rcases o with _ | w
  · exact Comp.allOut_pure (by intro a ha; cases ha)
  refine Comp.allOut_bind_any fun g₁ => ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ =>
    Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun g => ?_
  refine Comp.allOut_gateC (by intro a ha; cases ha) (by intro a ha; cases ha) ?_
  refine Comp.allOut_bind_any fun qr => ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_bind_any fun na => Comp.allOut_bind_any fun na' => ?_
  refine Comp.allOut_det_bind (out_rangeC _ _) ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_det_bind (out_rangeC _ _) ?_
  refine Comp.allOut_ite (fun h4 => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_det_bind (out_rangeC _ _) ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  have h4' := of_decide_eq_true h4
  refine Comp.allOut_bind_any fun _ => ?_
  refine Comp.allOut_bind (allOut_factorPosC hfac h4'.1 h4'.2) fun fa hfa => ?_
  refine Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ =>
    Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ => ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_bind_any fun _ => ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_bind_any fun _ => ?_
  refine Comp.allOut_ite (fun _ => ?_) (fun _ => Comp.allOut_pure (by intro a ha; cases ha))
  refine Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun c => ?_
  rcases c with _ | _ | _
  · exact Comp.allOut_pure (by intro a ha; cases ha)
  · exact Comp.allOut_pure (by intro a ha; cases ha)
  · refine Comp.allOut_pure ?_
    intro a ha
    cases ha
    exact ⟨h4', hfa⟩

/-- The bucket search returns `j(q)` for `q ∈ I_j`, `j < J`. -/
theorem allOut_bucketC (hX : X.Num) {q : ℕ} (hq : ∃ j, j < X.C.P.J ∧ X.C.P.InBucket j q) :
    (X.bucketC q X.C.P.J 0).AllOut (· = X.C.P.bucket q) := by
  obtain ⟨j, hj, hjb⟩ := hq
  refine Comp.allOut_of_out fun ω => ?_
  rw [hX.bucket_eq j q hj hjb]
  refine X.out_bucketC_aux q j (by exact_mod_cast hjb.1) X.C.P.J 0 (Nat.zero_le _) (by omega)
    (fun i _ hi => ?_) ω
  have h1 := hX.Y_anti (i + 1) j (by omega) hj
  have h2 := hjb.2
  exact_mod_cast (show q ≤ X.C.P.Y (i + 1) by omega)

/-- **The children of a node, with the count**: if each child called (`B < p ≤ y`) makes at most
`M` calls, the loop over `fs` makes at most `|fs| · M`. -/
theorem allOut_kidsV {β : Type} [Sized β] {y : ℕ} {cd : ℤ} {w : ℤ × ℤ} {M : ℕ}
    {call : ℕ → ℕ → Comp (DOut (List β) × ℕ)}
    (h : ∀ p r, X.C.P.B < p → p ≤ y → (call p r).AllOut (VisitOK M)) (fs : List (ℕ × ℕ)) :
    (X.kidsV prim y cd w fs call).AllOut (VisitOK (fs.length * M)) := by
  set body := fun pe : ℕ × ℕ => X.childOkC prim y cd pe >>=ᶜ fun t => if t then
      X.childGateV prim pe.1 w (prim.resC w.1 w.2 pe.1 >>=ᶜ fun r => call pe.1 r)
    else Comp.pure ((DOut.ok [] : DOut (List β)), 0) with hbody
  have hb : ∀ pe, (body pe).AllOut (VisitOK M) := fun pe => by
    rw [hbody]
    refine Comp.allOut_det_bind (X.out_childOkC prim y cd pe) ?_
    refine Comp.allOut_ite (fun ht => ?_) fun _ =>
      Comp.allOut_pure ⟨Nat.zero_le _, fun l hl => by cases hl; rfl⟩
    have ht' := (of_decide_eq_true ht).1
    unfold childGateV
    refine Comp.allOut_bind_any fun g => Comp.allOut_gateC ⟨Nat.zero_le _, fun l hl => by
      cases hl⟩ ⟨Nat.zero_le _, fun l hl => by cases hl⟩ ?_
    refine Comp.allOut_bind_any fun t => Comp.allOut_ite (fun _ =>
      Comp.allOut_pure ⟨Nat.zero_le _, fun l hl => by cases hl⟩) fun _ => ?_
    exact Comp.allOut_bind_any fun r => h _ _ (by omega) (by omega)
  have key : ∀ (l : List (ℕ × ℕ)) (st : DOut (List β) × ℕ),
      (∀ acc, st.1 = .ok acc → acc.length = st.2) →
      (Comp.iterate (seqPassV body) l st).AllOut fun v =>
        v.2 ≤ st.2 + l.length * M ∧ ∀ acc, v.1 = .ok acc → acc.length = v.2 := by
    intro l
    induction l with
    | nil => intro st hst; exact Comp.allOut_pure ⟨by simp, hst⟩
    | cons x xs ih =>
      intro st hst ω v hv
      rw [Comp.out_iterate_cons] at hv
      obtain ⟨s', hs', hv⟩ := Option.bind_eq_some_iff.1 hv
      have hstep : (seqPassV body x st).AllOut fun s' =>
          s'.2 ≤ st.2 + M ∧ ∀ acc, s'.1 = .ok acc → acc.length = s'.2 := by
        rcases st with ⟨_ | g | acc, n⟩
        · exact Comp.allOut_pure ⟨by simp, fun l hl => by cases hl⟩
        · exact Comp.allOut_pure ⟨by simp, fun l hl => by cases hl⟩
        · refine Comp.allOut_bind (hb x) fun v hv => Comp.allOut_pure ?_
          have hacc : acc.length = n := hst acc rfl
          rcases v with ⟨_ | g | r, m⟩
          · have hm : m ≤ M := hv.1
            exact ⟨show n + m ≤ n + M by omega, fun l hl => by cases hl⟩
          · have hm : m ≤ M := hv.1
            exact ⟨show n + m ≤ n + M by omega, fun l hl => by cases hl⟩
          · have hm : m ≤ M := hv.1
            have hr : r.length = m := hv.2 r rfl
            refine ⟨show n + m ≤ n + M by omega, fun l hl => ?_⟩
            simp only [catV, DOut.ok.injEq] at hl
            subst hl
            show (acc ++ r).length = n + m
            rw [List.length_append]; omega
      obtain ⟨h1, h2⟩ := hstep _ _ hs'
      obtain ⟨h3, h4⟩ := ih s' h2 _ _ hv
      refine ⟨?_, h4⟩
      simp only [List.length_cons, add_mul, one_mul]
      omega
  intro ω v hv
  obtain ⟨h1, h2⟩ := key fs (.ok [], 0) (fun acc hacc => by cases hacc; rfl) ω v hv
  exact ⟨by simpa using h1, h2⟩

/-- **`AlgNode` at potential `ρ = ⌊(J − j(q))/2⌋` visits at most `nodeCnt ⌊log₂ N⌋ ρ` nodes**, on
every coin sequence, whatever it outputs (Lemma 4.6(1), PDF p. 39); a successful run returns as
many nodes as it visited. -/
theorem allOut_algNodeV [StatedStepCosts prim.C] (hX : X.Num) {s : ℤ} (hs0 : 0 ≤ s)
    (hss : s * s ≤ X.C.N) (hfac : FacTo fac s) :
    ∀ (fuel : ℕ) (ι : Side) (q rq : ℕ) (H : List HEntry) (σ : ℤ), X.C.P.B < q →
      q ≤ X.C.P.Q0 → (∃ j, j < X.C.P.J ∧ X.C.P.InBucket j q) →
      (X.algNodeV prim fac s fuel ι q rq H σ).AllOut
        (VisitOK (nodeCnt (Nat.log 2 X.C.N) (X.pot q)))
  | 0, _, q, _, _, _, _, _, _ => by
    unfold algNodeV
    exact Comp.allOut_pure ⟨one_le_nodeCnt _ _, fun l hl => by cases hl⟩
  | fuel + 1, ι, q, rq, H, σ, hq, hqQ, hb => by
    set L := Nat.log 2 X.C.N with hLd
    have hNC := one_le_nodeCnt L (X.pot q)
    have h1 : VisitOK (nodeCnt L (X.pot q)) ((DOut.fail : DOut (List NodeOut)), 1) :=
      ⟨hNC, fun l hl => by cases hl⟩
    have hsp : ∀ g, VisitOK (nodeCnt L (X.pot q)) ((DOut.split g : DOut (List NodeOut)), 1) :=
      fun g => ⟨hNC, fun l hl => by cases hl⟩
    unfold algNodeV
    refine Comp.allOut_bind_any fun g => Comp.allOut_gateC (hsp g) h1 ?_
    refine Comp.allOut_bind_any fun ns => Comp.allOut_ite (fun _ => ?_) fun _ =>
      Comp.allOut_pure h1
    refine Comp.allOut_bind_any fun b₁ => Comp.allOut_ite (fun _ => Comp.allOut_pure h1)
      fun _ => ?_
    refine Comp.allOut_bind_any fun b₂ => Comp.allOut_ite (fun _ => Comp.allOut_pure h1)
      fun _ => ?_
    refine Comp.allOut_bind (X.allOut_bucketC hX hb) fun j hj => ?_
    subst hj
    refine Comp.allOut_bind_any fun ET => Comp.allOut_bind_any fun bd => ?_
    refine Comp.allOut_bind (Comp.allOut_trialLoopC
      (X.allOut_nodeTrialC_cof (prim := prim) hfac ι _ q _ bd H) _) fun o ho => ?_
    rcases o with _ | g | acc
    · exact Comp.allOut_pure h1
    · exact Comp.allOut_pure (hsp g)
    obtain ⟨⟨c1, c2⟩, ⟨o1, o2⟩, hfS, hfO⟩ := ho acc rfl
    dsimp only
    refine Comp.allOut_ite (fun hjJ => ?_) fun _ =>
      Comp.allOut_pure ⟨hNC, fun l hl => by cases hl; rfl⟩
    -- the children: potential `ρ − 1`, at most `⌊log₂ N⌋` of them
    obtain ⟨j₀, hj₀, hjb⟩ := hb
    have hbq := hX.bucket_eq j₀ q hj₀ hjb
    have hρ1 : 1 ≤ X.pot q := by unfold pot; omega
    set M := nodeCnt L (X.pot q - 1) with hM
    have hcall : ∀ ι' σ' H' p r, X.C.P.B < p → p ≤ X.C.P.ycap (X.C.P.bucket q) →
        (X.algNodeV prim fac s fuel ι' p r H' σ').AllOut (VisitOK M) := by
      intro ι' σ' H' p r hp1 hp2 ω v hv
      obtain ⟨j', hj'2, hj'J, hj'b⟩ := hX.ladder _ p (by omega) hp1 hp2
      have hpQ : p ≤ X.C.P.Q0 := hp2.trans (hX.ycap_le _)
      have hρ' : X.pot p ≤ X.pot q - 1 := by
        unfold pot; rw [hX.bucket_eq j' p hj'J hj'b]; omega
      have := allOut_algNodeV hX hs0 hss hfac fuel ι' p r H' σ' hp1 hpQ ⟨j', hj'J, hj'b⟩ ω v hv
      exact ⟨this.1.trans (nodeCnt_mono L hρ'), this.2⟩
    have hprod : (acc.1.2.2.2.toNat * acc.1.2.2.1.toNat : ℕ) ≤ X.C.N := by
      have e : ((acc.1.2.2.2.toNat * acc.1.2.2.1.toNat : ℕ) : ℤ) ≤ s * s := by
        push_cast
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
        exact mul_le_mul c2 o2 (by omega) hs0
      exact_mod_cast e.trans hss
    have hlen : acc.2.1.length + acc.2.2.length ≤ L := by
      rw [hfS, hfO]; exact children_len_le (by omega) (by omega) hprod
    have hLM : acc.2.1.length * M + acc.2.2.length * M ≤ L * M := by
      rw [← add_mul]; exact Nat.mul_le_mul_right _ hlen
    have he : nodeCnt L (X.pot q) = 1 + L * M := by
      rw [hM, show X.pot q = (X.pot q - 1) + 1 by omega]; rfl
    refine Comp.allOut_bind (X.allOut_kidsV (prim := prim) (fun p r => hcall _ _ _ p r) _)
      fun v₁ hv₁ => ?_
    rcases v₁ with ⟨_ | g | rs₁, n₁⟩
    · exact Comp.allOut_pure ⟨by have := hv₁.1; simp only at this ⊢; omega,
        fun l hl => by cases hl⟩
    · exact Comp.allOut_pure ⟨by have := hv₁.1; simp only at this ⊢; omega,
        fun l hl => by cases hl⟩
    refine Comp.allOut_bind (X.allOut_kidsV (prim := prim) (fun p r => hcall _ _ _ p r) _)
      fun v₂ hv₂ => ?_
    have e1 := hv₁.1
    simp only at e1
    rcases v₂ with ⟨_ | g | rs₂, n₂⟩
    · exact Comp.allOut_pure ⟨by have := hv₂.1; simp only at this ⊢; omega,
        fun l hl => by cases hl⟩
    · exact Comp.allOut_pure ⟨by have := hv₂.1; simp only at this ⊢; omega,
        fun l hl => by cases hl⟩
    · have l1 := hv₁.2 rs₁ rfl
      have l2 := hv₂.2 rs₂ rfl
      refine Comp.allOut_pure ⟨by have := hv₂.1; simp only at this ⊢; omega, fun l hl => ?_⟩
      simp only [DOut.ok.injEq] at hl
      subst hl
      simp only [List.length_cons, List.length_append] at l1 l2 ⊢
      omega

/-- A result of the instrumented `DescentTree`: the count is at most `K`, and a returned tree has
visited exactly its root and its `nodes`. -/
def VisitTreeOK (K : ℕ) (v : DOut TreeOut × ℕ) : Prop :=
  v.2 ≤ K ∧ ∀ t, v.1 = .ok t → t.nodes.length + 1 = v.2

/-- **`DescentTree(q₀)` visits at most `nodeCnt ⌊log₂ N⌋ ⌊J/2⌋` nodes**, on every coin sequence,
whatever it outputs (Lemma 4.6(1), PDF p. 39); a returned tree has visited exactly its root and
its `nodes`. -/
theorem allOut_descentTreeV [StatedStepCosts prim.C] (hX : X.Num)
    (hfac : FacTo fac (X.C.P.sqrtHalf : ℤ)) (q₀ : ℕ) :
    (X.descentTreeV prim fac q₀).AllOut
      (VisitTreeOK (nodeCnt (Nat.log 2 X.C.N) (X.C.P.J / 2))) := by
  set L := Nat.log 2 X.C.N with hLd
  have hJ := hX.four_le_J
  set K := nodeCnt L (X.C.P.J / 2) with hK
  have hK1 : 1 ≤ K := one_le_nodeCnt _ _
  have h1 : VisitTreeOK K ((DOut.fail : DOut TreeOut), 1) := ⟨hK1, fun t ht => by cases ht⟩
  have hsp : ∀ g, VisitTreeOK K ((DOut.split g : DOut TreeOut), 1) :=
    fun g => ⟨hK1, fun t ht => by cases ht⟩
  have hs0 : (0 : ℤ) ≤ X.C.P.sqrtHalf := Int.natCast_nonneg _
  have hss : (X.C.P.sqrtHalf : ℤ) * X.C.P.sqrtHalf ≤ X.C.N := by
    have : X.C.P.sqrtHalf * X.C.P.sqrtHalf ≤ X.C.N := by
      unfold Params.sqrtHalf
      exact (Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _)).trans
        (Nat.sqrt_le _)
    exact_mod_cast this
  unfold descentTreeV
  refine Comp.allOut_bind (Comp.allOut_of_out (X.out_sqrtHalfC prim)) fun s hs => ?_
  subst hs
  refine Comp.allOut_bind_any fun rr => Comp.allOut_bind_any fun ns =>
    Comp.allOut_ite (fun _ => ?_) fun _ => Comp.allOut_pure h1
  refine Comp.allOut_bind_any fun ET => Comp.allOut_bind_any fun bd => ?_
  refine Comp.allOut_bind (Comp.allOut_trialLoopC
    (X.allOut_rootTrialC_cof (prim := prim) hfac q₀ _ bd) _) fun o ho => ?_
  rcases o with _ | g | acc
  · exact Comp.allOut_pure h1
  · exact Comp.allOut_pure (hsp g)
  obtain ⟨⟨c1, c2⟩, hfa⟩ := ho acc rfl
  dsimp only
  refine Comp.allOut_bind_any fun fa' => ?_
  -- the root's children: potential `≤ (J − 2)/2`, at most `⌊log₂ N⌋` of them
  set M := nodeCnt L ((X.C.P.J - 2) / 2) with hM
  have hY2 : X.C.P.Y 2 = X.C.P.ycap 0 := by
    unfold Params.ycap; rw [show min (0 + 2) X.C.P.J = 2 by omega]
  have hcall : ∀ p r, X.C.P.B < p → p ≤ X.C.P.Y 2 →
      (X.algNodeV prim fac (X.C.P.sqrtHalf : ℤ) X.C.P.J .one p r
        [(acc.1.1, acc.2.1.1, acc.2.1.2)] 1).AllOut (VisitOK M) := by
    intro p r hp1 hp2 ω v hv
    obtain ⟨j', hj'2, hj'J, hj'b⟩ := hX.ladder 0 p (by omega) hp1 (hY2 ▸ hp2)
    have hpQ : p ≤ X.C.P.Q0 := (hY2 ▸ hp2).trans (hX.ycap_le _)
    have hρ' : X.pot p ≤ (X.C.P.J - 2) / 2 := by
      unfold pot; rw [hX.bucket_eq j' p hj'J hj'b]; omega
    have := allOut_algNodeV hX hs0 hss hfac X.C.P.J .one p r _ 1 hp1 hpQ ⟨j', hj'J, hj'b⟩ ω v hv
    exact ⟨this.1.trans (nodeCnt_mono L hρ'), this.2⟩
  have hlen : acc.2.2.2.length ≤ L := by
    rw [hfa]
    have hle : acc.2.1.1.toNat * 1 ≤ X.C.N := by
      have : (acc.2.1.1 : ℤ) ≤ X.C.N := by nlinarith
      omega
    simpa [facList_one] using children_len_le (N := X.C.N) (a := acc.2.1.1.toNat) (b := 1)
      (by omega) le_rfl hle
  have hLM : acc.2.2.2.length * M ≤ L * M := Nat.mul_le_mul_right _ hlen
  have he : K = 1 + L * M := by
    rw [hK, hM, show X.C.P.J / 2 = (X.C.P.J - 2) / 2 + 1 by omega]; rfl
  refine Comp.allOut_bind (X.allOut_kidsV (prim := prim) hcall _) fun v hv => ?_
  rcases v with ⟨_ | g | rs, n⟩
  · have e1 : n ≤ acc.2.2.2.length * M := hv.1
    exact Comp.allOut_pure ⟨show 1 + n ≤ K by omega, fun t ht => by cases ht⟩
  · have e1 : n ≤ acc.2.2.2.length * M := hv.1
    exact Comp.allOut_pure ⟨show 1 + n ≤ K by omega, fun t ht => by cases ht⟩
  · have e1 : n ≤ acc.2.2.2.length * M := hv.1
    have l1 : rs.length = n := hv.2 rs rfl
    refine Comp.allOut_pure ⟨show 1 + n ≤ K by omega, fun t ht => ?_⟩
    simp only [DOut.ok.injEq] at ht
    subst ht
    show rs.length + 1 = 1 + n
    omega

end DescCtx

end IntegerFactorization
