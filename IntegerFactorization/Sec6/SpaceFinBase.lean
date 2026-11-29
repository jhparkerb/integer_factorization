import IntegerFactorization.Sec6.FactorC
import IntegerFactorization.Sec6.CostFrameC
import IntegerFactorization.Sec6.LapSamplerCost

/-!
# Bounded space with finitely many outputs (for Step 2 of Theorem 1.1, PDF p. 47)

Step 2 of the proof of Theorem 1.1 (PDF p. 47) sets "`C_sp := max(1, max_{2≤M≤N₀} S_M(M))`
(finite and effective by Step 1)". Finiteness comes from the caps: "capping every elementary
uniform-integer draw at `⌈10(L̂₁+1)²⌉` attempts" and the caps of Lemma 4.3, Definition 4.5 and
Lemma 5.1(3) (Definition 6.1, PDF p. 45), so every loop of `Factor(N)` runs a bounded number of
passes, and every §2.1 sampler runs in bounded space with an output of bounded size (§2.1, PDF
p. 8: "deterministic space").

`Comp.FinB c`: on every coin sequence `c` halts, in space `≤ B` (one `B` for all coin
sequences), with an output in one finite set `S`. It is closed under `pure`, `charge` with a
finite space, `bind`, the overwrite loop `iterate`, the capped loop `capLoop`, `bindDC`, the
race (`finB_race`), and holds for the §2.1 samplers (`finB_of_samplerSpec`). The space bound of a
`bind` is the maximum over the finitely many values of the first part, which is why the finite
output set is carried.
-/

namespace IntegerFactorization

open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Comp

variable {α β : Type}

/-- **Bounded space with finitely many outputs**: on every coin sequence, `c` halts in space
`≤ B` with an output in the finite set `S`. -/
def FinB (c : Comp α) : Prop := ∃ S : Set α, S.Finite ∧ ∃ B : ℕ, c.SB (B : ℕ∞) (· ∈ S)

theorem FinB.worstSpace_lt_top {c : Comp α} (h : c.FinB) : c.worstSpace < ⊤ := by
  obtain ⟨S, -, B, hB⟩ := h
  exact lt_of_le_of_lt hB.worstSpace_le (ENat.natCast_lt_top B)

theorem FinB.halts {c : Comp α} (h : c.FinB) : c.Halts := by
  obtain ⟨S, -, B, hB⟩ := h
  exact hB.halts

theorem FinB.space_le {c : Comp α} (h : c.FinB) : ∃ B : ℕ, ∀ ω, c.space ω ≤ B := by
  obtain ⟨S, -, B, hB⟩ := h
  exact ⟨B, hB.space_le⟩

/-- A computation that returns one value at one finite cost on every coin sequence. -/
theorem finB_of_const {c : Comp α} (v : α) (t : ℕ∞) (s : ℕ)
    (h : ∀ ω, c ω = some (v, ⟨t, s⟩)) : c.FinB :=
  ⟨{v}, Set.finite_singleton v, s, fun ω => ⟨v, ⟨t, s⟩, h ω, rfl, le_rfl⟩⟩

theorem finB_pure (a : α) : (Comp.pure a).FinB :=
  finB_of_const a 0 0 fun _ => rfl

theorem finB_charge (t : ℕ∞) (s : ℕ) (a : α) : (Comp.charge t (s : ℕ∞) a).FinB :=
  finB_of_const a t s fun _ => rfl

/-- A deterministic bound (`DetB`, Sec6/LapSamplerCost.lean) gives `FinB`. -/
theorem DetB.finB {c : Comp α} {v : α} {t s : ℕ} (h : DetB c v t s) : c.FinB := by
  refine ⟨{v}, Set.finite_singleton v, s, fun ω => ?_⟩
  obtain ⟨q, hq, -, hs⟩ := h.eq_some ω
  exact ⟨v, q, hq, rfl, hs⟩

theorem FinB.mono_set {c : Comp α} (h : c.FinB) : ∃ S : Set α, S.Finite ∧ c.AllOut (· ∈ S) := by
  obtain ⟨S, hS, B, hB⟩ := h
  exact ⟨S, hS, hB.allOut⟩

/-- **Sequencing** under a cost rule whose space is at most a value-dependent amount plus the two
parts' spaces, the continuation being bounded at the values satisfying `R` (every value of the
first part does). -/
theorem finB_seqWith_reach (k : α → Cost → Cost → Cost) (g : α → ℕ)
    (hk : ∀ x p q, (k x p q).space ≤ (g x : ℕ∞) + p.space + q.space) {c : Comp α}
    {f : α → Comp β} (R : α → Prop) (hc : c.FinB) (hR : c.AllOut R)
    (hf : ∀ x, R x → (f x).FinB) : (seqWith k c f).FinB := by
  classical
  obtain ⟨S, hS, B, hB⟩ := hc
  have hf' : ∀ x, ∃ T : Set β, T.Finite ∧ ∃ B' : ℕ, R x → (f x).SB (B' : ℕ∞) (· ∈ T) := by
    intro x
    by_cases h : R x
    · obtain ⟨T, hT, B', hB'⟩ := hf x h
      exact ⟨T, hT, B', fun _ => hB'⟩
    · exact ⟨∅, Set.finite_empty, 0, fun h' => absurd h' h⟩
  choose T hT B' hB' using hf'
  refine ⟨⋃ x ∈ S, T x, hS.biUnion fun x _ => hT x,
    B + hS.toFinset.sup (fun x => g x + B' x), fun ω => ?_⟩
  obtain ⟨x, p, h1, hx, hp⟩ := hB (evens ω)
  have hRx : R x := hR (evens ω) x (by simp [Comp.out, h1])
  obtain ⟨y, q, g1, hy, hq⟩ := hB' x hRx (odds ω)
  refine ⟨y, k x p q, by simp [seqWith, h1, g1], Set.mem_biUnion hx hy, ?_⟩
  have hle : g x + B' x ≤ hS.toFinset.sup (fun x => g x + B' x) :=
    Finset.le_sup (f := fun x => g x + B' x) (hS.mem_toFinset.2 hx)
  calc (k x p q).space ≤ (g x : ℕ∞) + p.space + q.space := hk x p q
    _ ≤ (g x : ℕ∞) + B + B' x := by gcongr
    _ = ((g x + B + B' x : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ _ := by exact_mod_cast (by omega)

theorem finB_seqWith (k : α → Cost → Cost → Cost) (g : α → ℕ)
    (hk : ∀ x p q, (k x p q).space ≤ (g x : ℕ∞) + p.space + q.space) {c : Comp α}
    {f : α → Comp β} (hc : c.FinB) (hf : ∀ x, (f x).FinB) : (seqWith k c f).FinB :=
  finB_seqWith_reach k g hk (fun _ => True) hc (fun _ _ _ => trivial) fun x _ => hf x

theorem bind_space_le [Sized α] (x : α) (p q : Cost) :
    max p.space (Sized.bits x + q.space) ≤ (Sized.bits x : ℕ∞) + p.space + q.space := by
  refine max_le ?_ ?_
  · calc p.space ≤ (Sized.bits x : ℕ∞) + p.space := le_add_self
      _ ≤ _ := le_self_add
  · rw [add_assoc, add_comm p.space, ← add_assoc]; exact le_self_add

/-- A bind whose continuation is bounded at the values satisfying `R`, which every value of the
first part satisfies. -/
theorem finB_bind_reach [Sized α] {c : Comp α} {f : α → Comp β} (R : α → Prop) (hc : c.FinB)
    (hR : c.AllOut R) (hf : ∀ x, R x → (f x).FinB) : (c >>=ᶜ f).FinB := by
  rw [bind_eq_seqWith]
  exact finB_seqWith_reach _ Sized.bits (fun x p q => bind_space_le x p q) R hc hR hf

theorem finB_bind [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.FinB) (hf : ∀ x, (f x).FinB) :
    (c >>=ᶜ f).FinB :=
  finB_bind_reach (fun _ => True) hc (fun _ _ _ => trivial) fun x _ => hf x

theorem finB_bind_pure [Sized α] {c : Comp α} (hc : c.FinB) (f : α → β) :
    (c >>=ᶜ fun a => Comp.pure (f a)).FinB :=
  finB_bind hc fun _ => finB_pure _

theorem finB_iterate {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ}
    (h : ∀ x s, (step x s).FinB) : ∀ (l : List γ) (s : σ), (iterate step l s).FinB
  | [], s => finB_pure s
  | x :: xs, s => by
    rw [iterate_cons]
    refine finB_seqWith _ (fun _ => Sized.bits s) (fun _ p q => ?_) (h x s)
      fun s' => finB_iterate h xs s'
    show max (Sized.bits s + p.space) q.space ≤ _
    exact max_le le_self_add le_add_self

theorem finB_capPass [Sized α] {prop : Comp (Option (Option α))} (hp : prop.FinB) (u : Unit)
    (s : Option (Option α)) : (capPass prop u s).FinB := by
  rcases s with _ | _ | a
  · exact finB_pure _
  · exact hp
  · exact finB_pure _

theorem finB_capLoop [Sized α] {prop : Comp (Option (Option α))} (hp : prop.FinB) (T : ℕ) :
    (capLoop T prop).FinB :=
  finB_bind (finB_iterate (finB_capPass hp) _ _) fun _ => finB_pure _

theorem finB_bindDC [Sized α] {c : Comp (DOut α)} {f : α → Comp (DOut β)} (hc : c.FinB)
    (hf : ∀ a, (f a).FinB) : (bindDC c f).FinB :=
  finB_bind hc fun o => by
    rcases o with _ | g | a
    · exact finB_pure _
    · exact finB_pure _
    · exact hf a

theorem finB_allC {γ : Type} {test : γ → Comp Bool} (h : ∀ x, (test x).FinB) (l : List γ) :
    (allC test l).FinB :=
  finB_iterate (fun x b => by unfold allPass; split; exacts [h x, finB_pure _]) l true

theorem finB_anyC {γ : Type} {test : γ → Comp Bool} (h : ∀ x, (test x).FinB) (l : List γ) :
    (anyC test l).FinB :=
  finB_iterate (fun x b => by unfold anyPass; split; exacts [finB_pure _, h x]) l false

theorem finB_anyPairC {γ : Type} {test : γ → γ → Comp Bool} (h : ∀ x y, (test x y).FinB)
    (l : List γ) : (anyPairC test l).FinB := by
  refine finB_iterate (fun t b => ?_) l.tails false
  unfold anyPairPass
  split
  · exact finB_pure _
  · rcases t with _ | ⟨x, xs⟩
    · exact finB_pure _
    · exact finB_anyC (h x) xs

theorem finB_gateC {γ : Type} (N g : ℕ) (mkSplit : ℕ → γ) (onN : γ) {k : Comp γ} (hk : k.FinB) :
    (gateC N g mkSplit onN k).FinB := by
  unfold gateC
  split_ifs
  · exact finB_pure _
  · exact finB_pure _
  · exact hk

theorem finB_trialLoopC {α : Type} [Sized α] {trial : Comp (TrialStep α)} (h : trial.FinB)
    (T : ℕ) : (trialLoopC trial T).FinB := by
  refine finB_bind_pure (finB_iterate (fun u s => ?_) _ _) _
  rcases s with _ | _ | g | a
  · exact h
  · exact finB_pure _
  · exact finB_pure _
  · exact finB_pure _

theorem finB_seqC {γ β : Type} [Sized β] {body : γ → Comp (DOut (List β))}
    (h : ∀ x, (body x).FinB) (l : List γ) : (seqC body l).FinB := by
  refine finB_iterate (fun x s => ?_) l _
  rcases s with _ | g | acc
  · exact finB_pure _
  · exact finB_pure _
  · exact finB_bindDC (h x) fun _ => finB_pure _

/-! ### Finitely many values of bounded size -/

theorem finite_bits_nat (s : ℕ) : {n : ℕ | Sized.bits n ≤ s}.Finite := by
  refine (Set.finite_Iio (2 ^ s)).subset fun n hn => ?_
  have hn : n.size + 1 ≤ s := hn
  exact lt_of_lt_of_le (Nat.lt_size_self n) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem finite_bits_option [Sized α] {s : ℕ} (h : {v : α | Sized.bits v ≤ s}.Finite) :
    {o : Option α | Sized.bits o ≤ s}.Finite := by
  refine ((h.image some).insert none).subset fun o ho => ?_
  rcases o with _ | v
  · exact Set.mem_insert _ _
  · have : 1 + Sized.bits v ≤ s := ho
    exact Set.mem_insert_of_mem _ ⟨v, by show Sized.bits v ≤ s; omega, rfl⟩

theorem finite_bits_bool (s : ℕ) : {b : Bool | Sized.bits b ≤ s}.Finite := Set.toFinite _

theorem finite_bits_polyF3 (s : ℕ) :
    {h : Polynomial (ZMod 3) | Sized.bits h ≤ s}.Finite := by
  classical
  refine (Set.finite_range fun c : Fin s → ZMod 3 =>
    ∑ i : Fin s, Polynomial.monomial i (c i)).subset fun h hh => ?_
  have hh : 2 * (h.natDegree + 1) ≤ s := hh
  refine ⟨fun i => h.coeff i, ?_⟩
  simp only
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.monomial i (h.coeff i)) s]
  exact (Polynomial.as_sum_range' h s (by omega)).symm

/-- **A §2.1 sampler** (`SamplerSpec`: on every coin sequence an output `v` with `bits v ≤ s` in
space `≤ s`) whose outputs of size `≤ s` are finitely many. -/
theorem finB_of_samplerSpec [Sized α] {c : Comp (Option α)} {t : ℝ≥0∞} {s : ℕ}
    (h : SamplerSpec c t s) (hfin : {o : Option α | Sized.bits o ≤ s}.Finite) : c.FinB := by
  refine ⟨_, hfin, s, fun ω => ?_⟩
  obtain ⟨v, hv, hbv, hsp⟩ := h.2.2 ω
  simp only [Comp.out, Option.map_eq_some_iff] at hv
  obtain ⟨p, hp, rfl⟩ := hv
  refine ⟨p.1, p.2, hp, hbv, ?_⟩
  simpa [Comp.space, hp] using hsp

end Comp

theorem DetCost.finB_run {α : Type} [Sized α] {v : α} {t s : ℕ} (k : DetCost v t s) :
    k.run.FinB := k.detB.finB

theorem DetPrim.finB_run {α : Type} [Sized α] {P : α → Prop} {t s : ℕ} (p : DetPrim P t s) :
    p.run.FinB := DetCost.finB_run _

theorem Comp.finB_coin : Comp.coin.FinB :=
  ⟨Set.univ, Set.finite_univ, 0, fun ω => ⟨ω 0, ⟨1, 0⟩, rfl, trivial, le_rfl⟩⟩

/-! ### A tactic for routines built from primitives, `pure`, `bind` and loops

`finB_step` is one step; each proved leaf adds a `macro_rules` alternative (the latest is tried
first). `finB_tac` repeats it on every goal. -/

/-- One step of `finB_tac`. -/
syntax "finB_step" : tactic

macro_rules | `(tactic| finB_step) => `(tactic| split)
macro_rules | `(tactic| finB_step) => `(tactic| intro _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible apply Comp.finB_iterate)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible apply Comp.finB_bind)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible apply Comp.finB_bindDC)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible apply Comp.finB_capLoop)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible apply Comp.finB_seqC)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible apply Comp.finB_trialLoopC)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible apply Comp.finB_anyC)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible apply Comp.finB_allC)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible apply Comp.finB_anyPairC)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible apply Comp.finB_gateC)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Comp.finB_coin)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Comp.finB_charge _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact DetCost.finB_run _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact DetPrim.finB_run _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Comp.finB_pure _)

open Lean Elab Tactic Meta in
/-- Close a `FinB` goal by a local hypothesis `∀ …, (c …).FinB` whose arguments unification
determines (reducible transparency). -/
elab "finB_hyp" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ok ← forallTelescopeReducing ldecl.type fun _ concl =>
      pure (concl.isAppOf ``Comp.FinB)
    if !ok then continue
    let s ← saveState
    try
      let gs ← withReducible (goal.apply ldecl.toExpr)
      if gs.isEmpty then
        replaceMainGoal []
        return
      s.restore
    catch _ => s.restore
  throwError "finB_hyp: no hypothesis applies"

macro_rules | `(tactic| finB_step) => `(tactic| finB_hyp)

/-- Close a `FinB` goal for a routine built from proved leaves, `pure`, `bind` and loops. -/
macro "finB_tac" : tactic => `(tactic| repeat' finB_step)

/-! ### The race -/

/-- **The race has bounded space and finitely many outputs** when the phase and the background
thread do: its space is at most the maximum of the phases' and the background thread's
(`RaceAdmissible`, PDF p. 45), and its answer is a phase's divisor or the background thread's
(`out_race`). -/
theorem finB_race {α : Type} {phase : Comp (Option α)} {b : Comp α} (hp : phase.FinB)
    (hb : b.FinB) : (race phase b).FinB := by
  obtain ⟨Sp, hSp, Bp, hBp⟩ := hp
  obtain ⟨Sb, hSb, Bb, hBb⟩ := hb
  refine ⟨(some ⁻¹' Sp) ∪ Sb, (hSp.preimage (Option.some_injective _).injOn).union hSb,
    max Bp Bb, fun ω => ?_⟩
  obtain ⟨⟨y, k⟩, hyk⟩ := Option.isSome_iff_exists.1 (halts_race phase b hBb.halts ω)
  have hout : (race phase b).out ω = some y := by simp [Comp.out, hyk]
  refine ⟨y, k, hyk, ?_, ?_⟩
  · rcases out_race phase b hout with ⟨j, hj⟩ | hj
    · exact Or.inl (show some y ∈ Sp from hBp.allOut _ _ hj)
    · exact Or.inr (hBb.allOut _ _ hj)
  · have hS := (raceAdmissible_race phase b ω).2.2
    have hk : (race phase b).space ω = k.space := by simp [Comp.space, hyk]
    rw [hk] at hS
    refine hS.trans (max_le ?_ ?_)
    · exact iSup_le fun j => (hBp.space_le _).trans (by exact_mod_cast le_max_left _ _)
    · exact (hBb.space_le ω).trans (by exact_mod_cast le_max_right _ _)

end IntegerFactorization

