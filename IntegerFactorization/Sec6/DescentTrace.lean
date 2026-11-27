import IntegerFactorization.Sec6.Descent

/-!
# Lemma 4.6(1), tree half: the instrumented descent (PDF pp. 38–39)

Lemma 4.6(1) is a statement about **every execution** of `DescentTree(q₀)`: it visits at most
`(log₂ N)^{⌈J/2⌉+1} ≤ exp((ln ln N)²)` nodes in total, and every integer `m` passed to `Factor`
satisfies `2 ≤ m ≤ N^{1/10}`. It is deterministic — it holds on every outcome in the support,
including the runs that end in `FAIL` or `SPLIT` — and is neither an expectation nor a statement
about the node list of successful outputs only.

The abstract descent `DescCtx.descentTree` (`Sec6/Descent.lean`) returns only the relations of a
successful run and reads factorizations directly (`FactorPos` is not modelled), so the two
quantities of the lemma are not functions of its outcome. This file adds them as a *trace*:
`descentTreeT` is `descentTree` with every combinator replaced by its trace-carrying version
(`DistT`, a writer over `Dist`) and two kinds of log entries,

* `DTrace.node` — one node visited: the root step, and each `AlgNode` call that is entered;
* `DTrace.fpos m` — one `FactorPos(m)`: by the paper's convention (PDF p. 38) this is a call
  `Factor(m)` when `m ≥ 2` and nothing when `m = 1`, so only `m ≥ 2` is logged.

The `FactorPos` calls are placed where Definition 4.5 makes them: at the root, `n_rat` and
`n_alg` in every trial that reaches the range check, and `n′_alg` once after the accepting trial;
at an algebraic node, `Δ′_t` for the ancestors `t` in every trial that passes the range and
`M_wed` checks on all `Δ_t` (the checks come BEFORE the `Factor` calls, as in the paper), and
then `C_ι`, `C_ι′` in every trial that reaches the corresponding range check. (For the `Δ′_t`
the abstract trial checks all `t` at once, so the trace logs `Δ′_t` for every ancestor `t`; a
sequential implementation that stops at the first failing `t` makes a subset of these calls.)

Erasing the trace gives back `descentTree` (`descentTreeT_erase`), and the two halves of
Lemma 4.6(1) are `Dist.All` statements over the atoms of `descentTreeT`.
-/

namespace IntegerFactorization

open Real

/-- The trace of one execution of the descent: the number of nodes visited and the arguments
`m ≥ 2` passed to `Factor`, in order. -/
structure DTrace where
  nodes : ℕ
  fargs : List ℕ

namespace DTrace

/-- The empty trace. -/
def nil : DTrace := ⟨0, []⟩

/-- Concatenation of traces. -/
def app (s t : DTrace) : DTrace := ⟨s.nodes + t.nodes, s.fargs ++ t.fargs⟩

/-- One node visited. -/
def node : DTrace := ⟨1, []⟩

/-- `FactorPos(m)`: a call `Factor(m)` if `m ≥ 2`, nothing otherwise (PDF p. 38). -/
def fpos (m : ℤ) : DTrace := ⟨0, if 2 ≤ m then [m.toNat] else []⟩

/-- `FactorPos` on a list of integers, in order. -/
def fposList (l : List ℤ) : DTrace := l.foldr (fun m t => (fpos m).app t) nil

end DTrace

/-- Distributions of traced values (a writer monad over `Dist`). -/
abbrev DistT (α : Type) := Dist (α × DTrace)

namespace DistT

variable {α β : Type}

/-- Return with the empty trace. -/
def ret (a : α) : DistT α := Dist.pure (a, DTrace.nil)

/-- Prepend a log entry to every execution. -/
def log (t : DTrace) (d : DistT α) : DistT α := Dist.map (fun x => (x.1, t.app x.2)) d

/-- Sequencing, concatenating the traces. -/
def bind (d : DistT α) (f : α → DistT β) : DistT β := Dist.bind d fun x => log x.2 (f x.1)

/-- An untraced draw. -/
def lift (d : Dist α) : DistT α := Dist.map (fun a => (a, DTrace.nil)) d

/-- Forget the trace. -/
def erase (d : DistT α) : Dist α := Dist.map Prod.fst d

@[simp] theorem erase_ret (a : α) : (ret a).erase = Dist.pure a := rfl

@[simp] theorem erase_log (t : DTrace) (d : DistT α) : (log t d).erase = d.erase := by
  obtain ⟨l⟩ := d
  simp [erase, log, Dist.map, List.map_map, Function.comp_def]

@[simp] theorem erase_lift (d : Dist α) : (lift d).erase = d := by
  obtain ⟨l⟩ := d
  simp [erase, lift, Dist.map, List.map_map, Function.comp_def]

theorem erase_ite (c : Prop) [Decidable c] (a b : DistT α) :
    (if c then a else b).erase = if c then a.erase else b.erase := apply_ite _ _ _ _

theorem erase_bind (d : DistT α) (f : α → DistT β) :
    (bind d f).erase = Dist.bind d.erase fun a => (f a).erase := by
  obtain ⟨l⟩ := d
  simp only [erase, bind, Dist.bind, Dist.map, List.map_flatMap, List.flatMap_map, log,
    List.map_map, Function.comp_def]

end DistT

namespace DOut

variable {α β : Type}

/-- `DOut.bindD` with traces. -/
def bindDT (d : DistT (DOut α)) (f : α → DistT (DOut β)) : DistT (DOut β) :=
  DistT.bind d fun
    | .fail => DistT.ret .fail
    | .split g => DistT.ret (.split g)
    | .ok a => f a

/-- `DOut.seqList` with traces: later elements are not run (and leave no trace) after the first
`FAIL` or `SPLIT`. -/
def seqListT {γ : Type} (l : List γ) (f : γ → DistT (DOut (List β))) : DistT (DOut (List β)) :=
  match l with
  | [] => DistT.ret (.ok [])
  | x :: xs => bindDT (f x) fun r => bindDT (seqListT xs f) fun rs => DistT.ret (.ok (r ++ rs))

theorem erase_bindDT (d : DistT (DOut α)) (f : α → DistT (DOut β)) :
    (bindDT d f).erase = DOut.bindD d.erase fun a => (f a).erase := by
  unfold bindDT DOut.bindD
  rw [DistT.erase_bind]
  congr 1
  funext x
  cases x <;> simp

theorem erase_seqListT {γ : Type} (l : List γ) (f : γ → DistT (DOut (List β)))
    (g : γ → Dist (DOut (List β))) (hf : ∀ x, (f x).erase = g x) :
    (seqListT l f).erase = DOut.seqList l g := by
  induction l with
  | nil => simp [seqListT, DOut.seqList]
  | cons x xs ih =>
    simp only [seqListT, DOut.seqList, erase_bindDT, hf, ih, DistT.erase_ret]

end DOut

/-- `trialLoop` with traces: the trace is that of the trials actually run. -/
def trialLoopT {α : Type} : ℕ → DistT (TrialStep α) → DistT (DOut α)
  | 0, _ => DistT.ret .fail
  | T + 1, tr => DistT.bind tr fun
    | .skip => trialLoopT T tr
    | .fail => DistT.ret .fail
    | .split g => DistT.ret (.split g)
    | .accept a => DistT.ret (.ok a)

theorem erase_trialLoopT {α : Type} (T : ℕ) (tr : DistT (TrialStep α)) (tr' : Dist (TrialStep α))
    (h : tr.erase = tr') : (trialLoopT T tr).erase = trialLoop T tr' := by
  induction T with
  | zero => simp [trialLoopT, trialLoop]
  | succ T ih =>
    simp only [trialLoopT, trialLoop, DistT.erase_bind, h]
    congr 1
    funext x
    cases x <;> simp [ih]

namespace DescCtx

variable (X : DescCtx)

/-- `childGate` with traces (the gate itself makes no `Factor` call). -/
noncomputable def childGateT {β : Type} (p : ℕ) (w : ℤ × ℤ) (call : DistT (DOut β)) :
    DistT (DOut β) :=
  let g := Nat.gcd p X.C.N
  if 1 < g ∧ g < X.C.N then DistT.ret (.split g)
  else if g = X.C.N then DistT.ret .fail
  else if (p : ℤ) ∣ w.2 then DistT.ret .fail
  else call

open Classical in
/-- `nodeTrial` with traces: the range check `1 ≤ Δ_t ≤ ⌊½√N⌋` and the `M_wed`
check (i) `a*_t E_q ≤ M_wed Δ_t` come first (paper §4.5, PDF pp. 37–38); `FactorPos(Δ′_t)` is run
for the ancestors only once they pass; the remaining conditions of `A_alg` ((ii), (iii′), which
need the factorization of `Δ′_t`) follow; then `FactorPos(C_ι)`,
`FactorPos(C_ι′)` once their range check has passed. -/
noncomputable def nodeTrialT (ι : Side) (j q rq : ℕ) (H : List HEntry) :
    DistT (TrialStep (ℤ × ℤ)) :=
  let P := X.C.P
  let box := P.latBox q rq
  if ¬ box.Nonempty then DistT.ret .fail else
  DistT.bind (DistT.lift (Dist.uniform box)) fun w =>
    if Int.gcd w.1 w.2 ≠ 1 then DistT.ret .skip else
    let g := Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) P.N
    if 1 < g ∧ g < P.N then DistT.ret (.split g) else
    if g = P.N then DistT.ret .skip else
    let D := ancData q rq H
    if ¬ (∀ t, (1 ≤ D.Δ t w ∧ D.Δ t w ≤ P.sqrtHalf) ∧
        (D.astar t).1 * P.Efun D.q ≤ P.Mwed * D.Δ t w) then
      DistT.ret .skip else
    DistT.log (DTrace.fposList ((List.finRange D.r).map fun t => (D.Δ' t w : ℤ))) <|
    if ¬ w ∈ P.Aalg X.C.g₀ X.C.g₁ D then DistT.ret .skip else
    if ¬ (q : ℤ) ∣ X.fs ι w then DistT.ret .skip else
    let Cι := X.fs ι w / q
    let Cι' := X.fs ι.other w
    if ¬ (1 ≤ Cι ∧ Cι ≤ P.sqrtHalf ∧ 1 ≤ Cι' ∧ Cι' ≤ P.sqrtHalf) then DistT.ret .skip else
    DistT.log ((DTrace.fpos Cι).app (DTrace.fpos Cι')) <|
    let t := X.tunedNode j q w
    if t.1.2 < 2 ^ 100 ∨ t.2.2 < 2 ^ 100 then DistT.ret .skip else
    let pacc : ℝ := (wt t.1.2 t.1.1 Cι : ℝ) * (wt t.2.2 t.2.1 Cι' : ℝ)
    DistT.lift (Dist.map (fun b => if b then .accept w else .skip) (coin pacc))

open Classical in
/-- `algNode` with traces: one `node` entry per call that is entered. -/
noncomputable def algNodeT :
    ℕ → Side → ℕ → ℕ → List HEntry → ℤ → DistT (DOut (List NodeRec))
  | 0, _, _, _, _, _ => DistT.ret .fail
  | fuel + 1, ι, q, rq, H, σ =>
    DistT.log DTrace.node <|
    let P := X.C.P
    let g := Nat.gcd q P.N
    if 1 < g ∧ g < P.N then DistT.ret (.split g) else
    if g = P.N then DistT.ret .fail else
    if ¬ X.nodeChecks ι q rq H then DistT.ret .fail else
    let j := P.bucket q
    DOut.bindDT (trialLoopT (P.Ttry q 2) (X.nodeTrialT ι j q rq H)) fun w =>
      let me : NodeRec := ⟨ι, w, σ⟩
      if j + 3 ≤ P.J then
        let kids : List (Side × ℕ) :=
          ((childPrimes (X.Cside ι q w ι) P.B (P.ycap j) (X.cds ι)).map fun p => (ι, p)) ++
          ((childPrimes (X.Cside ι q w ι.other) P.B (P.ycap j) (X.cds ι.other)).map
            fun p => (ι.other, p))
        DOut.bindDT (DOut.seqListT kids fun k =>
            X.childGateT k.2 w (algNodeT fuel k.1 k.2 (childRes k.2 w)
              (H ++ [(w, X.fs .one w, X.fs .two w)]) (if k.1 = ι then -σ else σ)))
          fun rs => DistT.ret (.ok (me :: rs))
      else DistT.ret (.ok [me])

open Classical in
/-- `rootTrial` with traces: `FactorPos(n_rat)`, `FactorPos(n_alg)` once the range check has
passed. -/
noncomputable def rootTrialT (q₀ : ℕ) : DistT (TrialStep ((ℤ × ℤ) × ℤ)) :=
  let P := X.C.P
  let box := P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)
  if ¬ box.Nonempty then DistT.ret .fail else
  DistT.bind (DistT.lift (Dist.uniform box)) fun w =>
    if Int.gcd w.1 w.2 ≠ 1 then DistT.ret .skip else
    let g := Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) P.N
    if 1 < g ∧ g < P.N then DistT.ret (.split g) else
    if g = P.N then DistT.ret .skip else
    let nrat := (w.1 * X.C.g₁ - w.2 * X.C.g₀) / q₀
    let nalg := X.fs .one w
    let nalg' := X.fs .two w
    if ¬ (1 ≤ nrat ∧ nrat ≤ P.sqrtHalf ∧ 1 ≤ nalg ∧ nalg ≤ P.sqrtHalf ∧ 1 ≤ nalg' ∧
      nalg' ≤ P.sqrtHalf) then DistT.ret .skip else
    DistT.log ((DTrace.fpos nrat).app (DTrace.fpos nalg)) <|
    let tr := P.tuned (nrat : ℚ) P.J
    let ta := X.C.tuned0 w
    if tr.2 < 2 ^ 100 ∨ ta.2 < 2 ^ 100 then DistT.ret .skip else
    if ¬ (0 < wt tr.2 tr.1 nrat ∧ ∀ p ∈ dyadicPrimes tr.2, nrat.toNat.factorization p ≤ 1) then
      DistT.ret .skip else
    DistT.lift
      (Dist.map (fun b => if b then .accept (w, nrat) else .skip) (coin (wt ta.2 ta.1 nalg : ℝ)))

open Classical in
/-- **`DescentTree(q₀)` with its execution trace** (Definition 4.5(1)): the root counts as one
node; `FactorPos(n′_alg)` is run once after the accepting trial. -/
noncomputable def descentTreeT (q₀ : ℕ) : DistT (DOut DescRel) :=
  DistT.log DTrace.node <|
  let P := X.C.P
  if ¬ P.NonSkewed q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀) then DistT.ret .fail else
  DOut.bindDT (trialLoopT (P.Ttry q₀ 2.75) (X.rootTrialT q₀)) fun x =>
    let w := x.1
    let nalg := X.fs .one w
    DistT.log (DTrace.fpos (X.fs .two w)) <|
    let kids := childPrimes nalg P.B (P.Y 2) (X.cds .one)
    DOut.bindDT (DOut.seqListT kids fun p =>
        X.childGateT p w (X.algNodeT P.J .one p (childRes p w) [(w, nalg, X.fs .two w)] 1))
      fun rs => DistT.ret (.ok ⟨w, x.2, rs⟩)

theorem erase_childGateT {β : Type} (p : ℕ) (w : ℤ × ℤ) (call : DistT (DOut β))
    (call' : Dist (DOut β)) (h : call.erase = call') :
    (X.childGateT p w call).erase = X.childGate p w call' := by
  unfold childGateT childGate
  dsimp only
  simp only [DistT.erase_ite, DistT.erase_ret, h]

theorem Aalg_condI {P : Params} {g₀ g₁ : ℕ} {D : AncestorData} {w : ℤ × ℤ}
    (h : w ∈ P.Aalg g₀ g₁ D) : ∀ t, (D.astar t).1 * P.Efun D.q ≤ P.Mwed * D.Δ t w := by
  simp only [Params.Aalg, Finset.mem_filter] at h
  exact fun t => (h.2.2 t).1

theorem erase_nodeTrialT (ι : Side) (j q rq : ℕ) (H : List HEntry) :
    (X.nodeTrialT ι j q rq H).erase = X.nodeTrial ι j q rq H := by
  classical
  unfold nodeTrialT nodeTrial
  dsimp only
  simp only [DistT.erase_ite, DistT.erase_ret, DistT.erase_bind, DistT.erase_lift]
  refine if_congr Iff.rfl rfl ?_
  congr 1
  funext w
  simp only [DistT.erase_log, DistT.erase_ite, DistT.erase_ret, DistT.erase_lift]
  have hI := Aalg_condI (P := X.C.P) (g₀ := X.C.g₀) (g₁ := X.C.g₁) (D := ancData q rq H) (w := w)
  split_ifs <;> first | rfl | (exfalso; aesop)

open Classical in
theorem erase_algNodeT (fuel : ℕ) : ∀ ι q rq H σ,
    (X.algNodeT fuel ι q rq H σ).erase = X.algNode fuel ι q rq H σ := by
  induction fuel with
  | zero => intro ι q rq H σ; simp [algNodeT, algNode]
  | succ fuel ih =>
    intro ι q rq H σ
    unfold algNodeT algNode
    dsimp only
    simp only [DistT.erase_log, DistT.erase_ite, DistT.erase_ret]
    refine if_congr Iff.rfl rfl (if_congr Iff.rfl rfl (if_congr Iff.rfl rfl ?_))
    rw [DOut.erase_bindDT, erase_trialLoopT _ _ _ (X.erase_nodeTrialT _ _ _ _ _)]
    congr 1
    funext w
    simp only [DistT.erase_ite, DistT.erase_ret]
    refine if_congr Iff.rfl ?_ rfl
    rw [DOut.erase_bindDT, DOut.erase_seqListT _ _
      (fun k : Side × ℕ => X.childGate k.2 w (X.algNode fuel k.1 k.2 (childRes k.2 w)
        (H ++ [(w, X.fs .one w, X.fs .two w)]) (if k.1 = ι then -σ else σ)))
      fun k : Side × ℕ => X.erase_childGateT _ _ _ _ (ih _ _ _ _ _)]
    simp [DistT.erase_ret]

theorem erase_rootTrialT (q₀ : ℕ) : (X.rootTrialT q₀).erase = X.rootTrial q₀ := by
  classical
  unfold rootTrialT rootTrial
  dsimp only
  simp only [DistT.erase_ite, DistT.erase_ret, DistT.erase_bind, DistT.erase_lift]
  refine if_congr Iff.rfl rfl ?_
  congr 1
  funext w
  simp only [DistT.erase_log, DistT.erase_ite, DistT.erase_ret, DistT.erase_lift]

theorem erase_descentTreeT (q₀ : ℕ) : (X.descentTreeT q₀).erase = X.descentTree q₀ := by
  classical
  unfold descentTreeT descentTree
  dsimp only
  simp only [DistT.erase_log, DistT.erase_ite, DistT.erase_ret]
  refine if_congr Iff.rfl rfl ?_
  rw [DOut.erase_bindDT, erase_trialLoopT _ _ _ (X.erase_rootTrialT q₀)]
  congr 1
  funext x
  simp only [DistT.erase_log]
  rw [DOut.erase_bindDT, DOut.erase_seqListT _ _
      (fun p : ℕ => X.childGate p x.1 (X.algNode X.C.P.J .one p (childRes p x.1)
        [(x.1, X.fs .one x.1, X.fs .two x.1)] 1))
      fun p : ℕ => X.erase_childGateT _ _ _ _ (X.erase_algNodeT _ _ _ _ _ _)]
  simp [DistT.erase_ret]

/-- **Erasure.** Forgetting the trace of `descentTreeT` gives the law of `descentTree`: every
expectation (hence every probability) agrees. (The two definitions have the same shape, the
traced one only decorating atoms; the proof is a structural induction with the erasure lemmas
`erase (ret a) = pure a`, `erase (log t d) = erase d`, `erase (bind d f) = (erase d).bind …`.) -/
theorem descentTreeT_erase (q₀ : ℕ) (φ : DOut DescRel → ℝ) :
    (X.descentTreeT q₀).erase.expect φ = (X.descentTree q₀).expect φ := by
  rw [X.erase_descentTreeT]

end DescCtx

/-- The node bound of Lemma 4.6(1): `(log₂ N)^{⌈J/2⌉+1}`. -/
noncomputable def Params.descentNodes (P : Params) : ℝ := logb 2 P.N ^ ((P.J + 1) / 2 + 1)

/-- **L4.6(1), tree-size half** (PDF p. 39; deterministic, per execution). For large `N`, on
**every** execution of `DescentTree(q₀)` — every atom of the traced law, whether it ends in
success, `FAIL` or `SPLIT` — the number of nodes visited is at most `(log₂ N)^{⌈J/2⌉+1}`.

Paper proof: root children lie in buckets `≥ 2` and children of `q ∈ I_j` in buckets `≥ j + 2`
(empty for `j ≥ J − 2`), so the depth is `≤ ⌈J/2⌉`; a node has at most `ω(C_ι) + ω(C_ι′) ≤ log₂ N`
children since `C_ι C_ι′ ≤ N`; hence at most `∑_{r ≤ ⌈J/2⌉} (log₂ N)^r ≤ (log₂ N)^{⌈J/2⌉+1}`
nodes.

Stated for every root prime `q₀ ∈ P₀(g₀, g₁)` (`rootPrimes`): the paper's proof uses only
`q₀ ≤ Q₀` (the number), not rational goodness, and Definition 6.1 calls `DescentTree` on every
`q₀ ∈ A_m ∪ B_m ⊆ P₀(g₀, g₁)` (`Phase.trialLaw`). The good-root-prime case is
`descentTree_nodeCount_bound_good`. -/
theorem descentTree_nodeCount_bound : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ c₁ ∈ C.LNBt, ∀ c₂ ∈ C.LNBt, ∀ q₀ ∈ P.rootPrimes C.g₀ C.g₁,
      ((DescCtx.mk C c₁ c₂).descentTreeT q₀).All fun x => (x.2.nodes : ℝ) ≤ P.descentNodes := by
  sorry

/-- The numeric half of the node bound: `(log₂ N)^{⌈J/2⌉+1} ≤ exp((ln ln N)²)` for large `N`
(`⌈J/2⌉ + 1 ≤ 0.65 ln ln N`, PDF p. 39). -/
theorem descentNodes_le_exp : EvParams fun P => P.descentNodes ≤ exp (P.llN ^ 2) := by
  refine (lemma_2_8_3_ladder.and Params.evLargeN).mono fun P _ h => ?_
  obtain ⟨⟨-, hJ, -⟩, hL⟩ := h
  have hx : (105 : ℝ) ≤ P.llN := hL.loglog
  have hN : (0 : ℝ) < P.N := hL.N_pos
  have hlogN : 0 < log (P.N : ℝ) := by linarith [hL.logN]
  have hl2 := half_lt_log2
  have hl2' : log 2 ≤ 1 := by linarith only [log_two_lt_d9]
  set k := (P.J + 1) / 2 + 1 with hk
  have hkR : (k : ℝ) ≤ 0.6 * P.llN + 1.5 := by
    have : ((P.J + 1) / 2 : ℕ) ≤ ((P.J : ℝ) + 1) / 2 := by
      have := Nat.cast_div_le (α := ℝ) (m := P.J + 1) (n := 2)
      push_cast at this; linarith
    have hJ' : (P.J : ℝ) ≤ 1.2 * P.llN := hJ
    rw [hk]; push_cast; linarith
  have hb : logb 2 (P.N : ℝ) ≤ 2 * log P.N := by
    rw [logb, div_le_iff₀ (by linarith)]; nlinarith
  have hb0 : 0 < logb 2 (P.N : ℝ) := by
    rw [logb]; positivity
  unfold Params.descentNodes
  calc logb 2 (P.N : ℝ) ^ k ≤ (2 * log P.N) ^ k := pow_le_pow_left₀ hb0.le hb k
    _ = exp (k * (log 2 + P.llN)) := by
        rw [← exp_log (show (0 : ℝ) < 2 * log P.N by linarith), ← exp_nat_mul,
          log_mul (by norm_num) hlogN.ne']
        rfl
    _ ≤ exp (P.llN ^ 2) := by
        apply exp_le_exp.2
        have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have : (k : ℝ) * (log 2 + P.llN) ≤ (0.6 * P.llN + 1.5) * (1 + P.llN) :=
          mul_le_mul hkR (by linarith) (by linarith) (by linarith)
        nlinarith

/-- **L4.6(1), cofactor half** (PDF p. 39; deterministic, per execution). For large `N`, on
every execution of `DescentTree(q₀)`, every integer `m` passed to `Factor` satisfies
`2 ≤ m ≤ N^{1/10}`.

Paper proof: every evaluated integer obeys `1 ≤ f_ι(a) ≤ 2 M E_{Q₀}^d = N^{1/12+o(1)}`,
`1 ≤ n_rat ≤ 4 E_{Q₀} G / Q₀ ≤ L_N(2/3, 3)` and `1 ≤ Δ_t ≤ E_{Q₀}² ≤ L_N(2/3, 0.35)`, all
`≤ N^{1/10}`; `m ≥ 2` is the convention of `FactorPos`. The bounds use `(g₀, g₁) ∈ [G, 2G]²`
(`C.Hyp`), the coefficient box (`c̃ ∈ L̃_N ∩ B̃`) and `q₀ ≤ Q₀`. -/
theorem descentTree_cofactor_le : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ c₁ ∈ C.LNBt, ∀ c₂ ∈ C.LNBt, ∀ q₀ ∈ P.rootPrimes C.g₀ C.g₁,
      ((DescCtx.mk C c₁ c₂).descentTreeT q₀).All fun x =>
        ∀ m ∈ x.2.fargs, 2 ≤ m ∧ (m : ℝ) ≤ (P.N : ℝ) ^ ((1 : ℝ) / 10) := by
  sorry

/-- The tree-size half for good root primes `q₀ ∈ Q₀(g₀, g₁) ⊆ P₀(g₀, g₁)`, with the bound
`exp((ln ln N)²)` (the form consumed by the cost half `lemma_4_6_1`). -/
theorem descentTree_nodeCount_bound_good : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ c₁ ∈ C.LNBt, ∀ c₂ ∈ C.LNBt, ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁,
      ((DescCtx.mk C c₁ c₂).descentTreeT q₀).All fun x =>
        (x.2.nodes : ℝ) ≤ exp (P.llN ^ 2) := by
  classical
  refine (descentTree_nodeCount_bound.and descentNodes_le_exp).mono fun P _ ⟨h1, h2⟩ => ?_
  intro C hC hH c₁ hc₁ c₂ hc₂ q₀ hq x hx
  exact (h1 C hC hH c₁ hc₁ c₂ hc₂ q₀ (Finset.mem_of_mem_filter _ hq) x hx).trans h2

/-- The cofactor half for good root primes. -/
theorem descentTree_cofactor_le_good : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ c₁ ∈ C.LNBt, ∀ c₂ ∈ C.LNBt, ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁,
      ((DescCtx.mk C c₁ c₂).descentTreeT q₀).All fun x =>
        ∀ m ∈ x.2.fargs, 2 ≤ m ∧ (m : ℝ) ≤ (P.N : ℝ) ^ ((1 : ℝ) / 10) := by
  classical
  refine descentTree_cofactor_le.mono fun P _ h => ?_
  intro C hC hH c₁ hc₁ c₂ hc₂ q₀ hq
  exact h C hC hH c₁ hc₁ c₂ hc₂ q₀ (Finset.mem_of_mem_filter _ hq)

end IntegerFactorization
