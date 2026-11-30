import IntegerFactorization.Sec6.TreeLocalCBase

/-!
# Almost-sure output invariants of `Comp` computations

The §2.1 samplers are specified by their law only (`Primitives.uniform`, `Primitives.bernoulli`,
CostModel.lean): a capped `Bernoulli(P/Q)` coin with `P = 0` returns `true` with probability `0`,
which is not "never". So a fact that the algorithm learns from an accepted coin (for instance
`w̃_{y,u}(n) > 0` in `DescentTree`'s trials, Definition 4.5, PDF p. 38, hence the smoothness of
`n`, Lemma 3.5(1)) holds on the outputs **almost surely**. `Comp.AEOut c P` says that the outputs
of `c` satisfy `P` outside a null set of coin sequences; it composes along `bind` (the coin split
makes the parts independent, `Comp.outProb_bind_out`) and along the overwrite loop `iterate`. Every
probability in the proof of Theorem 1.1, Step 3 (PDF pp. 47–48) is unchanged by a null set.

* `AEOut`, `aeOut_of_allOut`, `AEOut.mono`, `AEOut.and`, `aeOut_bind`, `aeOut_bind_any`,
  `aeOut_det_bind`, `aeOut_ite`, `aeOut_gateC`, `aeOut_iterate`, `aeOut_trialLoopC`,
  `aeOut_bindDC`;
* `aeOut_drawB`: an accepted capped `Bernoulli(P/Q)` coin has `P > 0` almost surely.
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Comp

variable {α β : Type}

/-- The outputs of `c` satisfy `P` almost surely (the runs with an output violating `P` have
probability `0`). -/
def AEOut (c : Comp α) (P : α → Prop) : Prop := c.outProb (fun v => ¬ P v) = 0

theorem aeOut_of_allOut {c : Comp α} {P : α → Prop} (h : c.AllOut P) : c.AEOut P := by
  unfold AEOut Comp.outProb
  have : {ω | ∃ v, c.out ω = some v ∧ ¬ P v} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
      not_not]
    exact fun v hv => h ω v hv
  rw [this, measure_empty]

theorem aeOut_pure {a : α} {P : α → Prop} (h : P a) : (Comp.pure a).AEOut P :=
  aeOut_of_allOut (allOut_pure h)

theorem AEOut.mono {c : Comp α} {P Q : α → Prop} (h : c.AEOut P) (hPQ : ∀ v, P v → Q v) :
    c.AEOut Q := by
  unfold AEOut at *
  refine le_antisymm (le_trans (measure_mono ?_) h.le) bot_le
  rintro ω ⟨v, hv, hq⟩
  exact ⟨v, hv, fun hp => hq (hPQ v hp)⟩

theorem AEOut.and {c : Comp α} {P Q : α → Prop} (h1 : c.AEOut P) (h2 : c.AEOut Q) :
    c.AEOut fun v => P v ∧ Q v := by
  unfold AEOut Comp.outProb at *
  have hsub : {ω | ∃ v, c.out ω = some v ∧ ¬ (P v ∧ Q v)} ⊆
      {ω | ∃ v, c.out ω = some v ∧ ¬ P v} ∪ {ω | ∃ v, c.out ω = some v ∧ ¬ Q v} := by
    rintro ω ⟨v, hv, hpq⟩
    by_cases hp : P v
    · exact Or.inr ⟨v, hv, fun hq => hpq ⟨hp, hq⟩⟩
    · exact Or.inl ⟨v, hv, hp⟩
  refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) bot_le
  simp only at h1 h2
  rw [h1, h2, add_zero]

/-- **Almost-sure invariants compose along `bind`**: if `c`'s outputs satisfy `R` a.s. and from
every value satisfying `R` the continuation's outputs satisfy `P` a.s., so do the bind's (the
coin split makes the two parts independent; `c` has countably many outcomes). -/
theorem aeOut_bind [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.Meas)
    {R : α → Prop} {P : β → Prop} (h1 : c.AEOut R) (h2 : ∀ x, R x → (f x).AEOut P) :
    (c >>=ᶜ f).AEOut P := by
  classical
  unfold AEOut Comp.outProb at *
  let B : Option (α × Cost) → Set (ℕ → Bool) := fun o => match o with
    | none => ∅
    | some p => if R p.1 then {ω₂ | ∃ v, (f p.1).out ω₂ = some v ∧ ¬ P v} else Set.univ
  let U : Set ((ℕ → Bool) × (ℕ → Bool)) := ⋃ o ∈ Set.range c, (c ⁻¹' {o}) ×ˢ B o
  have hsub : {ω | ∃ v, (c >>=ᶜ f).out ω = some v ∧ ¬ P v} ⊆ coinSplit ⁻¹' U := by
    rintro ω ⟨v, hv, hP⟩
    rw [Comp.out_bind] at hv
    obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.1 hv
    simp only [Comp.out, Option.map_eq_some_iff] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    refine Set.mem_iUnion₂.2 ⟨some p, ⟨_, hp⟩, ?_, ?_⟩
    · exact hp
    · show odds ω ∈ B (some p)
      simp only [B]
      split_ifs
      · exact ⟨v, hv, hP⟩
      · trivial
  have hU : (coinMeasure.prod coinMeasure) U = 0 := by
    refine (measure_biUnion_null_iff hc.1).2 fun o _ => ?_
    rw [Measure.prod_prod]
    rcases o with _ | p
    · simp [B]
    · by_cases hR : R p.1
      · simp only [B, hR, ite_true]
        rw [h2 p.1 hR, mul_zero]
      · have : coinMeasure (c ⁻¹' {some p}) = 0 := by
          refine le_antisymm (le_trans (measure_mono fun ω hω => ?_) h1.le) bot_le
          exact ⟨p.1, by simp [Comp.out, show c ω = some p from hω], hR⟩
        rw [this, zero_mul]
  refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
  refine (Measure.le_map_apply measurePreserving_coinSplit.measurable.aemeasurable U).trans ?_
  rw [measurePreserving_coinSplit.map_eq, hU]

theorem aeOut_bind_any [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.Meas)
    {P : β → Prop} (h : ∀ x, (f x).AEOut P) : (c >>=ᶜ f).AEOut P :=
  aeOut_bind (R := fun _ => True) hc (aeOut_of_allOut fun _ _ _ => trivial) fun x' _ => h x'

theorem aeOut_det_bind [Sized α] {c : Comp α} {v : α} (hc : c.Meas) (hv : ∀ ω, c.out ω = some v)
    {f : α → Comp β} {P : β → Prop} (h : (f v).AEOut P) : (c >>=ᶜ f).AEOut P :=
  aeOut_bind hc (aeOut_of_allOut (allOut_of_out hv)) fun _ hx => hx ▸ h

theorem aeOut_ite {p : Prop} [Decidable p] {a b : Comp α} {P : α → Prop}
    (ha : p → a.AEOut P) (hb : ¬ p → b.AEOut P) : (if p then a else b).AEOut P := by
  by_cases h : p
  · simp only [h, ite_true]; exact ha h
  · simp only [h, ite_false]; exact hb h

theorem aeOut_gateC {N g : ℕ} {mk : ℕ → α} {onN : α} {k : Comp α} {P : α → Prop}
    (h1 : P (mk g)) (h2 : P onN) (hk : k.AEOut P) : (gateC N g mk onN k).AEOut P := by
  unfold gateC
  exact aeOut_ite (fun _ => aeOut_pure h1) fun _ =>
    aeOut_ite (fun _ => aeOut_pure h2) fun _ => hk

/-- **Almost-sure invariants of the overwrite loop.** -/
theorem aeOut_iterate {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ} {I : σ → Prop}
    (hs : ∀ x s, (step x s).Meas) (h : ∀ x s, I s → (step x s).AEOut I) :
    ∀ (l : List γ) (s : σ), I s → (iterate step l s).AEOut I
  | [], s, hI => aeOut_pure hI
  | x :: xs, s, hI => by
    have e : (iterate step (x :: xs) s).outProb (fun v => ¬ I v) =
        (step x s >>=ᶜ iterate step xs).outProb (fun v => ¬ I v) := by
      unfold outProb
      simp only [out_iterate_eq_bind]
    unfold AEOut
    rw [e]
    exact aeOut_bind (hs x s) (h x s hI) fun s' hs' => aeOut_iterate hs h xs s' hs'

/-- The trial loop returns only accepted payloads; a.s. version of `allOut_trialLoopC`. -/
theorem aeOut_trialLoopC [Sized α] {trial : Comp (TrialStep α)} (ht : trial.Meas) {Q : α → Prop}
    (h : trial.AEOut fun o => ∀ a, o = .accept a → Q a) :
    ∀ T, (trialLoopC trial T).AEOut fun o => ∀ a, o = .ok a → Q a := by
  intro T
  unfold trialLoopC
  have hm : ∀ (u : Unit) (s : TrialStep α), (trialPass trial u s).Meas := by
    intro u s
    rcases s with _ | _ | g | a
    · exact ht
    · exact meas_pure _
    · exact meas_pure _
    · exact meas_pure _
  refine aeOut_bind (R := fun s => ∀ a, s = .accept a → Q a)
    (meas_iterate _ hm _ _)
    (aeOut_iterate hm (fun u s hs => ?_) _ _ (by intro a ha; cases ha)) fun s hs => ?_
  · rcases s with _ | _ | g | a
    · exact h
    · exact aeOut_pure hs
    · exact aeOut_pure hs
    · exact aeOut_pure hs
  · refine aeOut_pure fun a ha => hs a ?_
    rcases s with _ | _ | g | b <;>
      simp only [TrialStep.toDOut, reduceCtorEq, DOut.ok.injEq] at ha
    exact ha ▸ rfl

/-- `bindDC` passes `fail` and `split`; a.s. invariants of the `ok` outputs compose. -/
theorem aeOut_bindDC [Sized α] {c : Comp (DOut α)} {f : α → Comp (DOut β)} (hc : c.Meas)
    {R : α → Prop} {P : DOut β → Prop}
    (hfail : P .fail) (hsplit : ∀ g, P (.split g))
    (h1 : c.AEOut fun o => ∀ a, o = .ok a → R a) (h2 : ∀ a, R a → (f a).AEOut P) :
    (bindDC c f).AEOut P := by
  unfold bindDC
  refine aeOut_bind hc h1 fun o ho => ?_
  rcases o with _ | g | a
  · exact aeOut_pure hfail
  · exact aeOut_pure (hsplit g)
  · exact h2 a (ho a rfl)

end Comp

namespace Primitives

variable (prim : Primitives)

/-- §2.1 (PDF p. 8): a capped `Bernoulli(P/Q)` coin is `true` with probability
`(1 − fail)·P/Q`; so when it returns `true`, `P > 0` almost surely. -/
theorem aeOut_drawB (P Q T : ℕ) : (prim.drawB P Q T).AEOut fun o => o = some true → 0 < P := by
  unfold drawB
  split
  · next h =>
    by_cases hP : 0 < P
    · exact Comp.aeOut_of_allOut fun _ _ _ _ => hP
    · have hP0 : P = 0 := by omega
      have hb := (prim.bernoulli P Q T h.1 h.2.1 h.2.2).2.2.2.1
      unfold Comp.AEOut
      refine le_antisymm ?_ bot_le
      calc (prim.bernoulli P Q T h.1 h.2.1 h.2.2).1.outProb
            (fun v => ¬ (v = some true → 0 < P))
          ≤ (prim.bernoulli P Q T h.1 h.2.1 h.2.2).1.outProb (· = some true) := by
            unfold Comp.outProb
            refine measure_mono fun ω hω => ?_
            obtain ⟨v, hv, hn⟩ := hω
            exact ⟨v, hv, not_imp.1 hn |>.1⟩
        _ = 0 := by
            rw [Comp.outProb_eq_sampleProb, hb]
            simp [hP0]
  · exact Comp.aeOut_pure (by intro h; cases h)

end Primitives

end IntegerFactorization
