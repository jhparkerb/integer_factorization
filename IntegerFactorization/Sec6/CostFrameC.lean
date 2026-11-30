import IntegerFactorization.Sec6.AEOutC
import IntegerFactorization.Sec6.CharCost

/-!
# Expected-time and worst-space bounds of `Comp` computations (for Steps 2 and 4, PDF pp. 46–49)

The proof of Theorem 1.1 bounds the expected time (Step 4, PDF pp. 48–49) and the worst-case
workspace (Step 2, PDF pp. 46–47) of one outer phase by adding up the stated costs of its steps.
Two judgments carry those sums through `bind` and the overwrite loop `iterate`:

* `Comp.TB c e Q`: `c` is measurable, has expected time `≤ e`, and its outputs satisfy `Q`
  **almost surely** (`AEOut`). Expected time ignores null sets, and the paper's facts about the
  samplers' outputs are facts of their laws (§2.1, PDF p. 8), so the invariants used for time are
  almost-sure ones.
* `Comp.SB c s Q`: on **every** coin sequence `c` returns a value, in space `≤ s`, with an output
  satisfying `Q` (the worst-case workspace is a supremum over all coin sequences, Def. 2.1).

`FacB` bundles what the phase uses about the recursive `Factor` it calls: zero error (its
output is the sorted factorization `facList m`, PDF p. 46), and the induction hypotheses of
Steps 2 and 4 on the two ranges `2 ≤ m ≤ ⌊½√N⌋` and `2 ≤ m ≤ N^{1/10}` (Lemma 4.6(1), PDF p. 40).
-/

namespace IntegerFactorization

open MeasureTheory Real
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Comp

variable {α β : Type}

/-- **Time bound**: measurable, expected time `≤ e`, outputs satisfy `Q` almost surely. -/
def TB (c : Comp α) (e : ℝ≥0∞) (Q : α → Prop) : Prop := c.Meas ∧ c.expTime ≤ e ∧ c.AEOut Q

/-- **Space bound**: on every coin sequence, returns a value in space `≤ s` with an output
satisfying `Q`. -/
def SB (c : Comp α) (s : ℕ∞) (Q : α → Prop) : Prop :=
  ∀ ω, ∃ x k, c ω = some (x, k) ∧ Q x ∧ k.space ≤ s

theorem TB.mono {c : Comp α} {e e' : ℝ≥0∞} {Q Q' : α → Prop} (h : c.TB e Q) (he : e ≤ e')
    (hQ : ∀ x, Q x → Q' x) : c.TB e' Q' := ⟨h.1, h.2.1.trans he, h.2.2.mono hQ⟩

theorem SB.mono {c : Comp α} {s s' : ℕ∞} {Q Q' : α → Prop} (h : c.SB s Q) (hs : s ≤ s')
    (hQ : ∀ x, Q x → Q' x) : c.SB s' Q' := fun ω => by
  obtain ⟨x, k, h1, h2, h3⟩ := h ω
  exact ⟨x, k, h1, hQ x h2, h3.trans hs⟩

theorem SB.space_le {c : Comp α} {s : ℕ∞} {Q : α → Prop} (h : c.SB s Q) (ω : ℕ → Bool) :
    c.space ω ≤ s := by
  obtain ⟨x, k, h1, -, h3⟩ := h ω
  simp only [space, h1, Option.elim_some]; exact h3

theorem SB.worstSpace_le {c : Comp α} {s : ℕ∞} {Q : α → Prop} (h : c.SB s Q) :
    c.worstSpace ≤ s := iSup_le h.space_le

theorem SB.allOut {c : Comp α} {s : ℕ∞} {Q : α → Prop} (h : c.SB s Q) : c.AllOut Q := by
  intro ω v hv
  obtain ⟨x, k, h1, h2, -⟩ := h ω
  simp only [Comp.out, h1, Option.map_some, Option.some.injEq] at hv
  exact hv ▸ h2

theorem SB.returns {c : Comp α} {s : ℕ∞} {Q : α → Prop} (h : c.SB s Q) : c.Returns := fun ω => by
  obtain ⟨x, k, h1, -, -⟩ := h ω
  simp [h1]

/-- Add to `Q` a property every output has. -/
theorem SB.and_allOut {c : Comp α} {s : ℕ∞} {Q Q' : α → Prop} (h : c.SB s Q) (h' : c.AllOut Q') :
    c.SB s (fun x => Q x ∧ Q' x) := fun ω => by
  obtain ⟨x, k, h1, h2, h3⟩ := h ω
  exact ⟨x, k, h1, ⟨h2, h' ω x (by simp [Comp.out, h1])⟩, h3⟩

theorem TB.and_aeOut {c : Comp α} {e : ℝ≥0∞} {Q Q' : α → Prop} (h : c.TB e Q) (h' : c.AEOut Q') :
    c.TB e (fun x => Q x ∧ Q' x) := ⟨h.1, h.2.1, h.2.2.and h'⟩

theorem tb_pure {a : α} {Q : α → Prop} (h : Q a) : (Comp.pure a).TB 0 Q :=
  ⟨meas_pure a, by rw [expTime_pure], aeOut_pure h⟩

theorem sb_pure {a : α} {Q : α → Prop} (h : Q a) : (Comp.pure a).SB 0 Q :=
  fun _ => ⟨a, ⟨0, 0⟩, rfl, h, le_rfl⟩

theorem tb_charge (t s : ℕ∞) (a : α) : (Comp.charge t s a).TB (t : ℝ≥0∞) (· = a) := by
  refine ⟨meas_charge t s a, ?_, aeOut_of_allOut fun ω v hv => ?_⟩
  · simp [expTime, time, charge]
  · simp only [Comp.out, charge, Option.map_some, Option.some.injEq] at hv
    exact hv.symm

theorem sb_charge (t s : ℕ∞) (a : α) : (Comp.charge t s a).SB s (· = a) :=
  fun _ => ⟨a, ⟨t, s⟩, rfl, rfl, le_rfl⟩

/-- A step charged a cost `k` within the stated bound `t`; `s` has expected time `≤ t`. -/
theorem _root_.IntegerFactorization.StatedCost.tb_charge {t s : ℕ} (k : StatedCost t s) (a : α) :
    (Comp.charge k.time k.space a).TB ((t : ℕ∞) : ℝ≥0∞) (· = a) :=
  (Comp.tb_charge _ _ a).mono (by exact_mod_cast k.time_le) fun _ h => h

/-- A step charged a cost `k` within the stated bound `t`; `s` runs in space `≤ s`. -/
theorem _root_.IntegerFactorization.StatedCost.sb_charge {t s : ℕ} (k : StatedCost t s) (a : α) :
    (Comp.charge k.time k.space a).SB (s : ℕ∞) (· = a) :=
  (Comp.sb_charge _ _ a).mono (by exact_mod_cast k.space_le) fun _ h => h

theorem DetCost.tb_run [Sized α] {v : α} {t s : ℕ} (k : DetCost v t s) :
    k.run.TB (t : ℝ≥0∞) (· = v) :=
  ⟨DetCost.meas_run k, (expTime_le_of_time_le (DetCost.time_run k)).trans (by simp),
    aeOut_of_allOut fun ω x hx => by rw [DetCost.out_run] at hx; exact (Option.some.inj hx).symm⟩

theorem DetCost.sb_run [Sized α] {v : α} {t s : ℕ} (k : DetCost v t s) :
    k.run.SB (s : ℕ∞) (· = v) := fun ω =>
  ⟨v, ⟨k.time, k.space⟩, rfl, rfl, by show (k.space : ℕ∞) ≤ s; exact_mod_cast k.space_le⟩

theorem TB.expTime_le {c : Comp α} {e : ℝ≥0∞} {Q : α → Prop} (h : c.TB e Q) : c.expTime ≤ e :=
  h.2.1

/-- The integral of a continuation's bound over the first part's outputs, when the bound holds
at the outputs satisfying `Q` and `Q` holds almost surely. -/
theorem lintegral_elim_le_of_aeOut {c : Comp α} {Q : α → Prop} (hQ : c.AEOut Q)
    (g : α → ℝ≥0∞) {e : ℝ≥0∞} (hg : ∀ x, Q x → g x ≤ e) :
    ∫⁻ ω, (c ω).elim 0 (fun p => g p.1) ∂coinMeasure ≤ e := by
  have hnull : coinMeasure {ω | ∃ v, c.out ω = some v ∧ ¬ Q v} = 0 := hQ
  calc ∫⁻ ω, (c ω).elim 0 (fun p => g p.1) ∂coinMeasure
      ≤ ∫⁻ _ω, e ∂coinMeasure := by
        refine lintegral_mono_ae ?_
        rw [ae_iff]
        refine le_antisymm (le_trans (measure_mono fun ω hω => ?_) hnull.le) bot_le
        simp only [Set.mem_ofPred_eq, not_le] at hω
        rcases h : c ω with _ | ⟨x, k⟩
        · simp [h] at hω
        · rw [h, Option.elim_some] at hω
          exact ⟨x, by simp [Comp.out, h], fun hx => absurd (hg x hx) (not_le.2 hω)⟩
    _ = e := by simp

/-- **Expected time across a bind**, with the first part's outputs known almost surely. -/
theorem TB.bind [Sized α] {c : Comp α} {f : α → Comp β} {e₁ e₂ : ℝ≥0∞} {Q : α → Prop}
    {R : β → Prop} (hc : c.TB e₁ Q) (hfm : ∀ x, (f x).Meas)
    (hf : ∀ x, Q x → (f x).TB e₂ R) : (c >>=ᶜ f).TB (e₁ + e₂) R := by
  refine ⟨meas_bind hc.1 hfm, ?_, aeOut_bind hc.1 hc.2.2 fun x hx => (hf x hx).2.2⟩
  rw [expTime_bind hc.1 hfm]
  exact add_le_add hc.2.1
    (lintegral_elim_le_of_aeOut hc.2.2 (fun x => (f x).expTime) fun x hx => (hf x hx).2.1)

/-- **Space across a bind**: the value `x` is held while the continuation runs. -/
theorem SB.bind [Sized α] {c : Comp α} {f : α → Comp β} {s₁ S : ℕ∞} {Q : α → Prop}
    {R : β → Prop} (hc : c.SB s₁ Q) (hS : s₁ ≤ S)
    (hf : ∀ x, Q x → ∃ s₂ : ℕ∞, (Sized.bits x : ℕ∞) + s₂ ≤ S ∧ (f x).SB s₂ R) :
    (c >>=ᶜ f).SB S R := fun ω => by
  obtain ⟨x, k, h1, h2, h3⟩ := hc (evens ω)
  obtain ⟨s₂, hs₂, hf'⟩ := hf x h2
  obtain ⟨y, k', g1, g2, g4⟩ := hf' (odds ω)
  refine ⟨y, ⟨k.time + k'.time, max k.space (Sized.bits x + k'.space)⟩, ?_, g2, ?_⟩
  · simp [Comp.bind, h1, g1]
  · exact max_le (h3.trans hS) ((add_le_add le_rfl g4).trans hs₂)

/-- **The overwrite loop, time**: passes from states satisfying `I` keep `I` almost surely and
take expected time `≤ e x`; the loop takes `≤ ∑ e x`. -/
theorem tb_iterate {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ} (hs : ∀ x s, (step x s).Meas)
    (I : σ → Prop) (e : γ → ℝ≥0∞) (h : ∀ x s, I s → (step x s).TB (e x) I) :
    ∀ (xs : List γ) (s : σ), I s → (iterate step xs s).TB (xs.map e).sum I
  | [], s, hI => by rw [iterate_nil]; exact (tb_pure hI).mono (by simp) fun _ h => h
  | x :: xs, s, hI => by
    refine ⟨meas_iterate step hs _ _, ?_, aeOut_iterate hs (fun x s hs => (h x s hs).2.2) _ _ hI⟩
    rw [expTime_iterate_cons step hs, List.map_cons, List.sum_cons]
    exact add_le_add (h x s hI).2.1 (lintegral_elim_le_of_aeOut (h x s hI).2.2
      (fun s' => (iterate step xs s').expTime) fun s' hs' => (tb_iterate hs I e h xs s' hs').2.1)

/-- **The overwrite loop, space**: the maximum over the passes of state + pass. -/
theorem sb_iterate {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ} (I : σ → Prop) (S : ℕ∞)
    (h : ∀ x s, I s → ∃ sp : ℕ∞, (Sized.bits s : ℕ∞) + sp ≤ S ∧ (step x s).SB sp I) :
    ∀ (xs : List γ) (s : σ), I s → (iterate step xs s).SB S I
  | [], s, hI => by rw [iterate_nil]; exact (sb_pure hI).mono zero_le fun _ h => h
  | x :: xs, s, hI => fun ω => by
    obtain ⟨sp, hsp, hb⟩ := h x s hI
    obtain ⟨s', k, h1, h2, h3⟩ := hb (evens ω)
    obtain ⟨s'', k', g1, g2, g3⟩ := sb_iterate I S h xs s' h2 (odds ω)
    refine ⟨s'', overCost s s' k k', ?_, g2, ?_⟩
    · simp [iterate_cons, seqWith_eq, seqRest, h1, g1]
    · exact max_le ((add_le_add le_rfl h3).trans hsp) g3

/-- `bindDC`, time: `fail` and `split` stop at no cost. -/
theorem TB.bindDC [Sized α] {c : Comp (DOut α)} {f : α → Comp (DOut β)} {e₁ e₂ : ℝ≥0∞}
    {Q : α → Prop} {R : DOut β → Prop} (hfail : R .fail) (hsplit : ∀ g, R (.split g))
    (hc : c.TB e₁ fun o => ∀ a, o = .ok a → Q a) (hfm : ∀ x, (f x).Meas)
    (hf : ∀ x, Q x → (f x).TB e₂ R) : (Comp.bindDC c f).TB (e₁ + e₂) R := by
  unfold Comp.bindDC
  refine hc.bind (fun o => ?_) fun o ho => ?_
  · rcases o with _ | g | a
    · exact meas_pure _
    · exact meas_pure _
    · exact hfm a
  · rcases o with _ | g | a
    · exact (tb_pure hfail).mono zero_le fun _ h => h
    · exact (tb_pure (hsplit g)).mono zero_le fun _ h => h
    · exact hf a (ho a rfl)

/-- An `EBnd` (Sec6/CharCost.lean) is a time bound. -/
theorem EBnd.tb {c : Comp α} {e : ℝ≥0∞} {s : ℕ} {Q : α → Prop} (h : c.EBnd e s Q) : c.TB e Q :=
  ⟨h.1, h.2.1, aeOut_of_allOut fun ω x hx => h.out ω x hx⟩

/-- An `EBnd` is a space bound. -/
theorem EBnd.sb {c : Comp α} {e : ℝ≥0∞} {s : ℕ} {Q : α → Prop} (h : c.EBnd e s Q) :
    c.SB (s : ℕ∞) Q := fun ω => by
  obtain ⟨x, k, h1, h2, h3⟩ := h.2.2 ω
  exact ⟨x, k, h1, h2, by exact_mod_cast h3⟩

/-- A `Bnd` (Sec6/FlPolyCost.lean) is a space bound. -/
theorem Bnd.sb {c : Comp α} {t s : ℕ} {Q : α → Prop} (h : c.Bnd t s Q) : c.SB (s : ℕ∞) Q :=
  fun ω => by
  obtain ⟨x, k, h1, h2, -, h4⟩ := h ω
  exact ⟨x, k, h1, h2, by exact_mod_cast h4⟩

/-- A `Bnd` is a time bound (with its output property on every coin sequence). -/
theorem Bnd.tb {c : Comp α} {t s : ℕ} {Q : α → Prop} (h : c.Bnd t s Q) (hm : c.Meas) :
    c.TB (t : ℝ≥0∞) Q := (h.ebnd hm).tb

end Comp

/-- What one outer phase of `SingleSplit(N)` uses about the recursive `Factor` it calls
(PDF pp. 46–49): it returns a value and is measurable on every input; zero error on `2 ≤ m ≤ ⌊½√N⌋`
("Because `Factor` has zero error", p. 47); expected time `≤ S₁` on that range (Step 3's
smooth-ratio calls, p. 49) and `≤ S₂` on `2 ≤ m ≤ N^{1/10}` (the descent trees' calls, p. 49,
Lemma 4.6(1)); worst-case space `≤ T` on `2 ≤ m ≤ ⌊½√N⌋` (Step 2, p. 47). -/
structure FacB (fac : ℕ → Comp (List (ℕ × ℕ))) (N : ℕ) (S₁ S₂ : ℝ≥0∞) (T : ℕ∞) : Prop where
  ok : ∀ m, (fac m).Ok
  out : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ √(N : ℝ) / 2 → (fac m).AllOut (· = facList m)
  time₁ : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ √(N : ℝ) / 2 → (fac m).expTime ≤ S₁
  time₂ : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) → (fac m).expTime ≤ S₂
  space : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ √(N : ℝ) / 2 → (fac m).worstSpace ≤ T

/-- The inputs on which `Factor` calls `SingleSplit` above `N_alg` (Definition 6.1): odd,
composite, not a prime power, no prime factor `≤ B`. -/
def SSIn (N : ℕ) : Prop :=
  Nalg < N ∧ Odd N ∧ ¬ N.Prime ∧ ¬ IsPrimePow N ∧ ∀ p, p.Prime → p ∣ N → (Params.ofN N).B < p

end IntegerFactorization
