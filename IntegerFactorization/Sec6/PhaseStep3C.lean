module

public import IntegerFactorization.Sec6.PhaseC

@[expose] public section

/-!
# Step 3 of the proof of Theorem 1.1: the product of the per-step bounds (PDF pp. 47–48)

Proof of Theorem 1.1, Step 3 (PDF pp. 47–48): "By Lemmas 4.2(2), 4.3, and 4.6(2), Step 1 finishes
without timeout and produces `(g₀, g₁, f₁, f₂)` satisfying `gcd(c_{ι,d} f̃′_ι(c_{ι,d} m_N), N) = 1`
and `|Q_good| ≥ ¾|P₀(g₀, g₁)|` with probability `≥ 9/10 · 9/10 − o(1) ≥ 3/4`. Condition on such a
tuple. By Lemma 5.1(3), Step 2 finishes without timeout and yields `dim_{𝔽₂}(E₁ × E₂) ≤ 2` with
probability `≥ 98/100`; condition on this event as well. … Thus, for every `u`, the conditional
split probability is at least `99/100 · 1/2`. Overall, each outer phase splits `N` independently
with probability at least `3/4 · 98/100 · 99/100 · 1/2 − o(1) > 1/3`".

This file proves the conditioning and the product: `phaseC_ge_of_parts` (the probability that the
phase returns a proper divisor is at least the product of a lower bound for Step 1's good event,
a lower bound for Step 2's good event given it, and a lower bound for the split probability of
Steps 3–5 given both), and `phaseC_one_third_of_parts` (the paper's numbers give `> 1/3`). The
three per-step bounds are its hypotheses; they are not proved here.
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp
open Phase

namespace PhaseC

/-- Conditioning on the first part of a bind: if the first part lands in `G` with probability
`≥ a` (as `outProb c G`) and, from every value in `G`, the continuation satisfies `Q` with
probability `≥ b`, the bind satisfies `Q` with probability `≥ a b`. -/
theorem outProb_bind_ge {α β : Type} [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.Meas)
    (hf : ∀ x, (f x).Meas) (G : α → Prop) (Q : β → Prop) (b : ℝ≥0∞)
    (hb : ∀ x, G x → b ≤ (f x).outProb Q) : c.outProb G * b ≤ (c >>=ᶜ f).outProb Q := by
  rw [Comp.outProb_bind_out hc hf]
  set S := {ω | ∃ v, c.out ω = some v ∧ G v}
  have hS : MeasurableSet S := hc.measurableSet_out G
  calc c.outProb G * b = (∫⁻ ω, S.indicator 1 ω ∂coinMeasure) * b := by
        rw [lintegral_indicator_one hS]; rfl
    _ = ∫⁻ ω, S.indicator 1 ω * b ∂coinMeasure :=
        (lintegral_mul_const _ (measurable_const.indicator hS)).symm
    _ ≤ _ := lintegral_mono fun ω => by
        by_cases h : ω ∈ S
        · rw [Set.indicator_of_mem h, Pi.one_apply, one_mul]
          obtain ⟨v, hv, hG⟩ := h
          rw [hv]
          exact hb v hG
        · rw [Set.indicator_of_notMem h, zero_mul]
          exact bot_le

/-- `outProb_bind_ge` for `bindDC`: condition on the first part returning `ok a` with `G a`. -/
theorem outProb_bindDC_ge {α β : Type} [Sized α] {c : Comp (DOut α)} {f : α → Comp (DOut β)}
    (hc : c.Meas) (hf : ∀ a, (f a).Meas) (G : α → Prop) (Q : DOut β → Prop) (b : ℝ≥0∞)
    (hb : ∀ a, G a → b ≤ (f a).outProb Q) :
    c.outProb (fun o => ∃ a, o = .ok a ∧ G a) * b ≤ (Comp.bindDC c f).outProb Q := by
  unfold Comp.bindDC
  refine outProb_bind_ge hc (fun o => ?_) _ Q b fun o ho => ?_
  · rcases o with _ | g | a
    · exact Comp.meas_pure _
    · exact Comp.meas_pure _
    · exact hf a
  · obtain ⟨a, rfl, ha⟩ := ho
    exact hb a ha

/-- `outProb` is monotone in the event, on the outputs of `c`. -/
theorem outProb_mono_of_allOut {α : Type} {c : Comp α} {R Q Q' : α → Prop} (hR : c.AllOut R)
    (h : ∀ v, R v → Q v → Q' v) : c.outProb Q ≤ c.outProb Q' := by
  unfold Comp.outProb
  refine measure_mono fun ω hω => ?_
  obtain ⟨v, hv, hQ⟩ := hω
  exact ⟨v, hv, h v (hR ω v hv) hQ⟩

variable (prim : Primitives) (P : Params) (fac : ℕ → Comp (List (ℕ × ℕ)))

/-- Steps 3–5 on the stored data `D` (the part of `phaseC` after Steps 1–2). -/
noncomputable def restC [StatedStepCosts prim.C] (D : SetupData P) : Comp (DOut Bool) :=
  Comp.bindDC (step3C prim fac D) fun za => step45C prim D za.1 za.2

theorem ok_restC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok)
    (D : SetupData P) : (restC prim P fac D).Ok :=
  Comp.ok_bindDC (ok_step3C prim fac hfac D) fun _ => ok_step45C prim D _ _

/-- **The product of the per-step bounds** (PDF pp. 47–48, Step 3 of the proof of Theorem 1.1):
if Step 1 produces a tuple with property `G₁` with probability `≥ a₁`, Step 2 from every such
tuple produces stored data with property `G₂` with probability `≥ a₂`, and Steps 3–5 from every
such data return a split with probability `≥ a₃`, then one outer phase returns a proper divisor
of `N` with probability `≥ a₁ a₂ a₃`. -/
theorem phaseC_ge_of_parts [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok) (G₁ : S1 P → Prop)
    (G₂ : SetupData P → Prop) (a₁ a₂ a₃ : ℝ≥0∞)
    (h₁ : a₁ ≤ (step1C prim P).outProb fun o => ∃ s, o = .ok s ∧ G₁ s)
    (h₂ : ∀ s, G₁ s → a₂ ≤ (step2C prim P s).outProb fun o => ∃ D, o = .ok D ∧ G₂ D)
    (h₃ : ∀ D, G₂ D → a₃ ≤ (restC prim P fac D).outProb fun o => ∃ d, o = .split d) :
    a₁ * a₂ * a₃ ≤ (phaseC prim P fac).outProb fun o => ∃ d, o = some d ∧ Proper P.N d := by
  have hset : a₁ * a₂ ≤ (setupC prim P).outProb fun o => ∃ D, o = .ok D ∧ G₂ D :=
    (mul_le_mul_left h₁ _).trans (outProb_bindDC_ge (ok_step1C prim P).1
      (fun s => (ok_step2C prim P s).1) G₁ _ a₂ h₂)
  have hmid : a₁ * a₂ * a₃ ≤ (Comp.bindDC (setupC prim P) (restC prim P fac)).outProb
      fun o => ∃ d, o = .split d :=
    (mul_le_mul_left hset _).trans (outProb_bindDC_ge (ok_setupC prim P).1
      (fun D => (ok_restC prim P fac hfac D).1) G₂ _ a₃ h₃)
  have hall : (Comp.bindDC (setupC prim P) (restC prim P fac)).AllOut (SplitOK P.N) :=
    allOut_bindDC (allOut_setupC prim P) fun D =>
      allOut_bindDC (allOut_step3C prim fac D) fun _ => allOut_step45C prim D _ _
  have hmeas : (Comp.bindDC (setupC prim P) (restC prim P fac)).Meas :=
    (Comp.ok_bindDC (ok_setupC prim P) (ok_restC prim P fac hfac)).1
  change a₁ * a₂ * a₃ ≤ ((Comp.bindDC (setupC prim P) (restC prim P fac)) >>=ᶜ _).outProb _
  rw [Comp.outProb_bind_pure hmeas]
  refine hmid.trans (outProb_mono_of_allOut hall fun o ho hs => ?_)
  obtain ⟨d, rfl⟩ := hs
  exact ⟨d, rfl, ho d rfl⟩

/-- **Step 3 of the proof of Theorem 1.1, the final count** (PDF p. 48): with Step 1's `3/4`,
Step 2's `98/100`, and Steps 3–5's `99/100 · 1/2 − ε` for `ε ≤ 1/100` (the `o(1)`: the `z`-draw
timeouts `M_cap 2^{−10(ln N)²}` and the like), one outer phase returns a proper divisor of `N`
with probability `> 1/3` (`3/4 · 98/100 · (99/200 − 1/100) = 0.3564…`). -/
theorem phaseC_one_third_of_parts [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok)
    (G₁ : S1 P → Prop)
    (G₂ : SetupData P → Prop) (ε : ℝ) (hε : ε ≤ 1 / 100)
    (h₁ : (3 / 4 : ℝ≥0∞) ≤ (step1C prim P).outProb fun o => ∃ s, o = .ok s ∧ G₁ s)
    (h₂ : ∀ s, G₁ s → (98 / 100 : ℝ≥0∞) ≤
      (step2C prim P s).outProb fun o => ∃ D, o = .ok D ∧ G₂ D)
    (h₃ : ∀ D, G₂ D → ENNReal.ofReal (99 / 100 * (1 / 2) - ε) ≤
      (restC prim P fac D).outProb fun o => ∃ d, o = .split d) :
    1 / 3 < (phaseC prim P fac).outProb fun o => ∃ d, o = some d ∧ Proper P.N d := by
  refine lt_of_lt_of_le ?_ (phaseC_ge_of_parts prim P fac hfac G₁ G₂ _ _ _ h₁ h₂ h₃)
  have e : (3 / 4 : ℝ≥0∞) * (98 / 100) * ENNReal.ofReal (99 / 100 * (1 / 2) - ε) =
      ENNReal.ofReal (3 / 4 * (98 / 100) * (99 / 100 * (1 / 2) - ε)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [e, show (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).2 (by nlinarith)

end PhaseC

end IntegerFactorization
