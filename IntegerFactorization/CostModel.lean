module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.ZMod.Basic
public import IntegerFactorization.Prop22LLL

@[expose] public section

/-!
# The cost model

The paper proves its bounds for algorithms whose §2.1 primitives (PDF pp. 7–8) have stated costs;
it builds no machine. We do the same. A computation `Comp α` reads fair coins and, on each coin
sequence, either diverges or returns a value together with the run's time and peak space (the
quantities of Def. 2.1, PDF p. 7). Only `coin` and the `Primitives` fields charge; steps between
primitive calls are free.

* `Comp.bind` passes the caller's even-indexed coins to the caller and the odd-indexed coins to
  the continuation (`evens`, `odds`). The split pushes the fair-coin law forward to the product of
  two fair-coin laws (`measurePreserving_coinSplit`), so the joint law is that of reading coins in
  order. `bind` charges the value it holds: on a run where `c` returns `x`, the space of
  `c.bind f` is `max (c.space) (bits x + (f x).space)` (stored data counts, Step 2, pp. 46–47).
* `expTime_bind`: expected time is additive across a bind, for measurable computations
  (`Comp.Meas`); `Meas` holds for `pure`, `coin`, `charge` and is preserved by `bind`.
* `Primitives`: the §2.1 primitives with the paper's cost bounds, taken as a hypothesis.
* `RaceAdmissible`: SingleSplit's step-for-step race (PDF p. 45) as a choice.
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal

/-! ### L-notation and the fair-coin law -/

section LNotationCoins

open Filter Real

/-- The law of the fair coin sequence `ω ∈ {0,1}^ℕ`. -/
noncomputable def coinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ =>
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

/-- `Λ_{1/3}(N) = (ln N)^{1/3} (ln ln N)^{2/3}`. -/
noncomputable def Lambda13 (x : ℝ) : ℝ := (log x) ^ ((1 : ℝ) / 3) * (log (log x)) ^ ((2 : ℝ) / 3)

/-- `f(N) ≤ L_N[1/3, c]` in the paper's square-bracket notation (abstract, PDF p. 1), which is a
`limsup` bound: `limsup_{N→∞} ln max(1, f N) / Λ_{1/3}(N) ≤ c` (`LeL13Paper`, Asymp/LNotation.lean).
It is phrased here as: for every `ε > 0`, eventually `f N ≤ exp((c + ε) Λ_{1/3}(N))`. For `c ≥ 0`
(the case of Theorem 1.1: `c = 105` and `c = 40`) the two are equivalent (`leL13_iff_paper`). For
`c < 0` they are not: the `limsup` form is then never satisfied, while this form holds whenever
`f N` tends to `0` fast enough (e.g. `f = 0`). -/
def LeL13 (f : ℕ → ℝ≥0∞) (c : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ N : ℕ in atTop, f N ≤ ENNReal.ofReal (exp ((c + ε) * Lambda13 N))

end LNotationCoins

instance : IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure; infer_instance

/-! ### The coin split -/

/-- The even-indexed coins `n ↦ ω (2n)`: the coins a bound computation's first part reads. -/
def evens (ω : ℕ → Bool) : ℕ → Bool := fun n => ω (2 * n)

/-- The odd-indexed coins `n ↦ ω (2n+1)`: the coins the continuation of a bind reads. -/
def odds (ω : ℕ → Bool) : ℕ → Bool := fun n => ω (2 * n + 1)

/-- The fixed split of the coin stream into two streams. -/
def coinSplit (ω : ℕ → Bool) : (ℕ → Bool) × (ℕ → Bool) := (evens ω, odds ω)

theorem measurable_evens : Measurable evens := by
  unfold evens; fun_prop

theorem measurable_odds : Measurable odds := by
  unfold odds; fun_prop

/-- The split pushes the fair-coin law forward to the product of two fair-coin laws. -/
theorem measurePreserving_coinSplit :
    MeasurePreserving coinSplit coinMeasure (coinMeasure.prod coinMeasure) := by
  set β := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  -- `ℕ ≃ Fin 2 × ℕ`, `m ↦ (m % 2, m / 2)`.
  let e : ℕ ≃ Fin 2 × ℕ := (Nat.divModEquiv 2).trans (Equiv.prodComm _ _)
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 × ℕ => Bool) e)
      coinMeasure (Measure.infinitePi fun _ : Fin 2 × ℕ => β) :=
    ⟨(MeasurableEquiv.piCongrLeft _ e).measurable,
      Measure.infinitePi_map_piCongrLeft (fun _ : Fin 2 × ℕ => β) e⟩
  have h2 : MeasurePreserving (MeasurableEquiv.curry (Fin 2) ℕ Bool)
      (Measure.infinitePi fun _ : Fin 2 × ℕ => β)
      (Measure.pi fun _ : Fin 2 => coinMeasure) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).measurable, ?_⟩
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_curry (fun (_ : Fin 2) (_ : ℕ) => β)
  have h3 := measurePreserving_piFinTwo (fun _ : Fin 2 => coinMeasure)
  convert h3.comp (h2.comp h1) using 1
  funext ω
  simp only [Function.comp_apply, coinSplit, MeasurableEquiv.piFinTwo_apply, Prod.mk.injEq]
  constructor <;> funext n <;>
    simp [evens, odds, MeasurableEquiv.curry, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e,
      Nat.divModEquiv, Function.curry] <;> ring_nf

/-! ### Sizes of stored values -/

/-- Bit size of a value: the length of its binary encoding. `Comp.bind` charges it for the value
held while the continuation runs. -/
class Sized (α : Type) where
  bits : α → ℕ

instance : Sized Bool := ⟨fun _ => 1⟩
instance : Sized ℕ := ⟨fun n => n.size + 1⟩
instance : Sized ℤ := ⟨fun a => a.natAbs.size + 1⟩
instance {α β : Type} [Sized α] [Sized β] : Sized (α × β) :=
  ⟨fun p => Sized.bits p.1 + Sized.bits p.2⟩
instance {α : Type} [Sized α] : Sized (Option α) := ⟨fun o => 1 + o.elim 0 Sized.bits⟩
instance {n : ℕ} {α : Type} [Sized α] : Sized (Fin n → α) := ⟨fun f => ∑ i, Sized.bits (f i)⟩
/-- A list is stored as its entries (and one cell for its end). -/
instance {α : Type} [Sized α] : Sized (List α) := ⟨fun l => (l.map Sized.bits).sum + 1⟩
noncomputable instance : Sized (Polynomial (ZMod 3)) := ⟨fun h => 2 * (h.natDegree + 1)⟩
/-- An element of `𝔽₂` is one bit. -/
instance : Sized (ZMod 2) := ⟨fun _ => 1⟩

/-! ### The cost-and-coins monad (follows Def. 2.1, PDF p. 7) -/

/-- Resources of one run that returns a value: `time` = number of unit charges (Def. 2.1
"transitions");
`space` = peak workspace (Def. 2.1 "cells visited across the input, work and output tapes,
excluding the coin tape"). -/
structure Cost where
  time : ℕ∞
  space : ℕ∞

/-- A computation of type `α`: on a coin sequence `ω ∈ {0,1}^ℕ` (the read-once fair coin tape,
Def. 2.1, PDF p. 7) it diverges (`none`) or returns a value with the run's resources. -/
def Comp (α : Type) : Type := (ℕ → Bool) → Option (α × Cost)

namespace Comp

/-- `pure a`: return `a` at zero cost on every `ω` (glue between primitives is free). -/
def pure {α : Type} (a : α) : Comp α := fun _ => some (a, ⟨0, 0⟩)

/-- Bind. The first computation reads the even-indexed coins, the continuation the odd-indexed
ones (`coinSplit`). Time adds; on a run where `c` returns `x`, space is
`max (c's space) (bits x + continuation's space)`: `x` is held while the continuation runs. -/
noncomputable def bind {α β : Type} [Sized α] (c : Comp α) (f : α → Comp β) : Comp β := fun ω =>
  (c (evens ω)).bind fun p => (f p.1 (odds ω)).map fun q =>
    (q.1, ⟨p.2.time + q.2.time, max p.2.space (Sized.bits p.1 + q.2.space)⟩)

/-- `c >>=ᶜ f` is `Comp.bind c f`. -/
scoped infixl:55 " >>=ᶜ " => Comp.bind

/-- Sequencing under the cost rule `k`: `c` reads the even-indexed coins, the continuation the
odd-indexed ones (as in `bind`), and the run's cost is `k x (c's cost) (continuation's cost)`,
`x` the value `c` returned. `bind` is the rule that holds `x` for the whole continuation
(`bind_eq_seqWith`); the overwrite loop `Comp.iterate` (`Capped.lean`) is the rule whose state is
replaced by the next pass's state. -/
noncomputable def seqWith {α β : Type} (k : α → Cost → Cost → Cost) (c : Comp α)
    (f : α → Comp β) : Comp β := fun ω =>
  (c (evens ω)).bind fun p => (f p.1 (odds ω)).map fun q => (q.1, k p.1 p.2 q.2)

/-- `bind` is sequencing under the rule "times add; `x` is held while the continuation runs". -/
theorem bind_eq_seqWith {α β : Type} [Sized α] (c : Comp α) (f : α → Comp β) :
    (c >>=ᶜ f) = seqWith (fun x p q => ⟨p.time + q.time, max p.space (Sized.bits x + q.space)⟩)
      c f := rfl

/-- One fair coin: time `1`, space `0` (Def. 2.1: unit cost per bit read; the coin tape is not
counted in the workspace), value the first coin of the stream it is given. -/
def coin : Comp Bool := fun ω => some (ω 0, ⟨1, 0⟩)

/-- `charge t s a`: return `a` at cost time `t`, space `s` (a primitive's stated cost). -/
def charge {α : Type} (t s : ℕ∞) (a : α) : Comp α := fun _ => some (a, ⟨t, s⟩)

/-! ### Observables (Def. 2.1's `T_M(N;ω)`, `S_M(N;ω)`, `S_M(N)`, PDF p. 7) -/

variable {α : Type} (c : Comp α)

/-- `T_M(N;ω)` (`⊤` if the run diverges). -/
noncomputable def time (ω : ℕ → Bool) : ℕ∞ := (c ω).elim ⊤ (·.2.time)

/-- `S_M(N;ω)` (`⊤` if the run diverges). -/
noncomputable def space (ω : ℕ → Bool) : ℕ∞ := (c ω).elim ⊤ (·.2.space)

/-- Value returned on `ω`, if any. -/
def out (ω : ℕ → Bool) : Option α := (c ω).map (·.1)

/-- Returns a value on every coin sequence (the run's time may still be `⊤`; `Halts` asks it to
be finite). -/
def Returns : Prop := ∀ ω, (c ω).isSome

/-- Halts on every coin sequence: every run returns a value after finitely many transitions
(`Comp.time < ⊤`; a diverging run has time `⊤`). -/
def Halts : Prop := ∀ ω, c.time ω < ⊤

/-- `E_ω[T_M(N;ω)]` over the fair-coin law. -/
noncomputable def expTime : ℝ≥0∞ := ∫⁻ ω, (c.time ω : ℝ≥0∞) ∂coinMeasure

/-- `S_M(N) = sup_ω S_M(N;ω)`. -/
noncomputable def worstSpace : ℕ∞ := ⨆ ω, c.space ω

/-! ### Measurability -/

/-- `c` takes countably many values and every preimage is measurable. Holds for any computation
built from `pure`, `coin`, `charge`, `bind`; needed for expected costs to add up. -/
def Meas : Prop := (Set.range c).Countable ∧ ∀ s, MeasurableSet (c ⁻¹' s)

theorem Meas.measurable_comp {c : Comp α} (hc : c.Meas) {γ : Type} [MeasurableSpace γ]
    (g : Option (α × Cost) → γ) : Measurable fun ω => g (c ω) :=
  fun U _ => hc.2 (g ⁻¹' U)

theorem Meas.measurable_time {c : Comp α} (hc : c.Meas) :
    Measurable fun ω => (c.time ω : ℝ≥0∞) :=
  hc.measurable_comp fun o => ((o.elim ⊤ (·.2.time) : ℕ∞) : ℝ≥0∞)

theorem meas_of_const (v : Option (α × Cost)) : Meas (fun _ => v : Comp α) := by
  refine ⟨(Set.countable_singleton v).mono ?_, fun s => ?_⟩
  · rintro _ ⟨_, rfl⟩; rfl
  · by_cases h : v ∈ s
    · simp [Set.preimage, h]
    · simp [Set.preimage, h]

theorem meas_pure (a : α) : (pure a).Meas := meas_of_const _

theorem meas_charge (t s : ℕ∞) (a : α) : (charge t s a).Meas := meas_of_const _

theorem meas_coin : coin.Meas := by
  refine ⟨(Set.countable_range fun b : Bool => some (b, (⟨1, 0⟩ : Cost))).mono ?_, fun s => ?_⟩
  · rintro _ ⟨ω, rfl⟩; exact ⟨ω 0, rfl⟩
  · have h0 : Measurable fun ω : ℕ → Bool => ω 0 := measurable_pi_apply 0
    exact h0 (MeasurableSet.of_discrete (s := (fun b : Bool => some (b, (⟨1, 0⟩ : Cost))) ⁻¹' s))

/-- The continuation of a bind, run on the odd coins, given the first part's result `v`. -/
noncomputable def bindRest {β : Type} [Sized α] (f : α → Comp β) (v : Option (α × Cost))
    (ω : ℕ → Bool) : Option (β × Cost) :=
  v.bind fun p => (f p.1 ω).map fun q =>
    (q.1, ⟨p.2.time + q.2.time, max p.2.space (Sized.bits p.1 + q.2.space)⟩)

theorem bind_eq {β : Type} [Sized α] (f : α → Comp β) (ω : ℕ → Bool) :
    (c >>=ᶜ f) ω = bindRest f (c (evens ω)) (odds ω) := rfl

/-- The continuation of a sequencing under the cost rule `k`, given the first part's result. -/
noncomputable def seqRest {β : Type} (k : α → Cost → Cost → Cost) (f : α → Comp β)
    (v : Option (α × Cost)) (ω : ℕ → Bool) : Option (β × Cost) :=
  v.bind fun p => (f p.1 ω).map fun q => (q.1, k p.1 p.2 q.2)

theorem seqWith_eq {β : Type} (k : α → Cost → Cost → Cost) (f : α → Comp β) (ω : ℕ → Bool) :
    seqWith k c f ω = seqRest k f (c (evens ω)) (odds ω) := rfl

theorem meas_seqRest {β : Type} (k : α → Cost → Cost → Cost) {f : α → Comp β}
    (hf : ∀ x, (f x).Meas) (v : Option (α × Cost)) : Meas (seqRest k f v) := by
  cases v with
  | none => exact meas_of_const none
  | some p =>
    let g : Option (β × Cost) → Option (β × Cost) := fun o => o.map fun q =>
      (q.1, k p.1 p.2 q.2)
    refine ⟨((hf p.1).1.image g).mono ?_, fun s => (hf p.1).2 (g ⁻¹' s)⟩
    rintro _ ⟨ω, rfl⟩
    exact ⟨f p.1 ω, ⟨ω, rfl⟩, rfl⟩

/-- Sequencing measurable computations under any cost rule is measurable. -/
theorem meas_seqWith {β : Type} (k : α → Cost → Cost → Cost) {c : Comp α} {f : α → Comp β}
    (hc : c.Meas) (hf : ∀ x, (f x).Meas) : (seqWith k c f).Meas := by
  refine ⟨(hc.1.biUnion fun v _ => (meas_seqRest k hf v).1).mono ?_, fun s => ?_⟩
  · rintro _ ⟨ω, rfl⟩
    exact Set.mem_biUnion ⟨evens ω, rfl⟩ ⟨odds ω, (seqWith_eq c k f ω).symm⟩
  · have : seqWith k c f ⁻¹' s =
        ⋃ v ∈ Set.range c, evens ⁻¹' (c ⁻¹' {v}) ∩ odds ⁻¹' (seqRest k f v ⁻¹' s) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      constructor
      · intro h; exact ⟨c (evens ω), ⟨evens ω, rfl⟩, rfl, h⟩
      · rintro ⟨v, -, hv, h⟩
        have hv' : c (evens ω) = v := hv
        show seqWith k c f ω ∈ s
        rw [seqWith_eq, hv']; exact h
    rw [this]
    exact MeasurableSet.biUnion hc.1 fun v _ =>
      (measurable_evens (hc.2 {v})).inter (measurable_odds ((meas_seqRest k hf v).2 s))

/-- Sequencing a computation that returns a value into continuations that each return a value, under
any cost rule. -/
theorem returns_seqWith {β : Type} (k : α → Cost → Cost → Cost) {c : Comp α} {f : α → Comp β}
    (hc : c.Returns) (hf : ∀ x, (f x).Returns) : (seqWith k c f).Returns := by
  intro ω
  rw [seqWith_eq]
  obtain ⟨⟨x, q⟩, hx⟩ := Option.isSome_iff_exists.1 (hc (evens ω))
  rw [hx]
  simp only [seqRest, Option.bind_some, Option.isSome_map]
  exact hf x (odds ω)

/-- The value of a sequencing does not depend on the cost rule. -/
theorem out_seqWith {β : Type} (k : α → Cost → Cost → Cost) (f : α → Comp β) (ω : ℕ → Bool) :
    (seqWith k c f).out ω = (c.out (evens ω)).bind fun x => (f x).out (odds ω) := by
  simp only [out, seqWith_eq, seqRest]
  rcases c (evens ω) with _ | ⟨x, q⟩
  · rfl
  · simp only [Option.bind_some, Option.map_some, Option.map_map]
    rfl

/-- Two sequencings of the same computations with rules of equal time have equal time. -/
theorem time_seqWith_eq {β : Type} (k k' : α → Cost → Cost → Cost)
    (hk : ∀ x p q, (k x p q).time = (k' x p q).time) (f : α → Comp β) (ω : ℕ → Bool) :
    (seqWith k c f).time ω = (seqWith k' c f).time ω := by
  simp only [time, seqWith_eq, seqRest]
  rcases c (evens ω) with _ | ⟨x, q⟩
  · rfl
  · simp only [Option.bind_some]
    rcases f x (odds ω) with _ | ⟨y, r⟩
    · rfl
    · simp [hk]

theorem meas_bind {β : Type} [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.Meas)
    (hf : ∀ x, (f x).Meas) : (c >>=ᶜ f).Meas := by
  rw [bind_eq_seqWith]; exact meas_seqWith _ hc hf

/-! ### Expected time -/

theorem expTime_pure (a : α) : (pure a).expTime = 0 := by
  simp [expTime, time, pure]

/-- Expected time is additive across a bind: the first part's expected time plus the expected
time of the continuation at the first part's result. -/
theorem expTime_bind {β : Type} [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.Meas)
    (hf : ∀ x, (f x).Meas) :
    (c >>=ᶜ f).expTime =
      c.expTime + ∫⁻ ω, (c ω).elim 0 (fun p => (f p.1).expTime) ∂coinMeasure := by
  -- The continuation's time as a function of the two coin streams.
  let h : (ℕ → Bool) × (ℕ → Bool) → ℝ≥0∞ := fun p =>
    (c p.1).elim 0 (fun q => ((f q.1).time p.2 : ℝ≥0∞))
  have hh : Measurable h := by
    intro U hU
    have : h ⁻¹' U = ⋃ v ∈ Set.range c, (c ⁻¹' {v}) ×ˢ
        ((fun ω₂ => v.elim 0 (fun q => ((f q.1).time ω₂ : ℝ≥0∞))) ⁻¹' U) := by
      ext ⟨ω₁, ω₂⟩
      simp only [h, Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, exists_prop]
      constructor
      · intro hp; exact ⟨c ω₁, ⟨ω₁, rfl⟩, rfl, hp⟩
      · rintro ⟨v, -, hv, hp⟩
        have hv' : c ω₁ = v := hv
        rw [hv']; exact hp
    rw [this]
    refine MeasurableSet.biUnion hc.1 fun v _ => (hc.2 {v}).prod ?_
    cases v with
    | none => exact measurable_const hU
    | some q => exact (hf q.1).measurable_time hU
  have hF : Measurable fun p : (ℕ → Bool) × (ℕ → Bool) => (c.time p.1 : ℝ≥0∞) + h p :=
    (hc.measurable_time.comp measurable_fst).add hh
  have hpt : ∀ ω, ((c >>=ᶜ f).time ω : ℝ≥0∞) =
      (fun p : (ℕ → Bool) × (ℕ → Bool) => (c.time p.1 : ℝ≥0∞) + h p) (coinSplit ω) := by
    intro ω
    simp only [time, bind_eq, coinSplit, h]
    rcases c (evens ω) with _ | ⟨x, k⟩
    · simp [bindRest]
    · simp only [bindRest, Option.bind_some]
      cases hq : f x (odds ω) <;> simp [hq]
  have hin : ∀ ω₁, ∫⁻ ω₂, h (ω₁, ω₂) ∂coinMeasure = (c ω₁).elim 0 (fun p => (f p.1).expTime) := by
    intro ω₁
    simp only [h]
    rcases c ω₁ with _ | ⟨x, k⟩ <;> simp [expTime]
  calc (c >>=ᶜ f).expTime
      = ∫⁻ ω, (fun p : (ℕ → Bool) × (ℕ → Bool) => (c.time p.1 : ℝ≥0∞) + h p) (coinSplit ω)
          ∂coinMeasure := lintegral_congr fun ω => hpt ω
    _ = ∫⁻ p, (c.time p.1 : ℝ≥0∞) + h p ∂(coinMeasure.prod coinMeasure) :=
        measurePreserving_coinSplit.lintegral_comp hF
    _ = ∫⁻ ω₁, ∫⁻ ω₂, (c.time ω₁ : ℝ≥0∞) + h (ω₁, ω₂) ∂coinMeasure ∂coinMeasure :=
        lintegral_prod _ hF.aemeasurable
    _ = ∫⁻ ω₁, (c.time ω₁ : ℝ≥0∞) + (c ω₁).elim 0 (fun p => (f p.1).expTime) ∂coinMeasure := by
        refine lintegral_congr fun ω₁ => ?_
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hin]
    _ = c.expTime + ∫⁻ ω, (c ω).elim 0 (fun p => (f p.1).expTime) ∂coinMeasure :=
        lintegral_add_left hc.measurable_time _

/-- Smoke test: one coin costs expected time `1`. -/
example : coin.expTime = 1 := by
  simp [expTime, time, coin]

/-- Smoke test: `pure` uses no space on any run. -/
example (a : α) : (pure a).worstSpace = 0 := by
  simp [worstSpace, space, pure]

end Comp

/-! ### The §2.1 primitives, as a hypothesis (PDF pp. 7–8) -/

/-- `lg n = max 1 ⌈log₂(n+1)⌉`, the bit length of `n`, at least `1`. For `n ≥ 2`,
`log₂ n ≤ lg n ≤ 2 log₂ n`, so `lg` and `log₂` give the same `O(·)` classes; the floor `1` avoids
bounds that force zero cost (e.g. the literal `log₂(e+1) = 0` at `e = 0`). -/
def lg (n : ℕ) : ℕ := max 1 n.size

/-- Bit length of an integer operand: `n` in "`n`-bit integers" (§2.1). -/
def ilg (a : ℤ) : ℕ := lg a.natAbs

theorem lg_mono {a b : ℕ} (h : a ≤ b) : lg a ≤ lg b := max_le_max le_rfl (Nat.size_le_size h)

theorem one_le_lg (n : ℕ) : 1 ≤ lg n := le_max_left _ _

theorem lg_sq_le (n : ℕ) : lg (n ^ 2) ≤ 2 * lg n := by
  have h3 : (n ^ 2).size ≤ 2 * n.size := by
    rw [Nat.size_le]
    have := Nat.lt_size_self n
    calc n ^ 2 < (2 ^ n.size) ^ 2 := Nat.pow_lt_pow_left this (by norm_num)
      _ = 2 ^ (2 * n.size) := by rw [← pow_mul, mul_comm]
  have := le_max_left 1 n.size
  have := le_max_right 1 n.size
  exact max_le (by unfold lg; omega) (by unfold lg; omega)

theorem ilg_natCast (n : ℕ) : ilg (n : ℤ) = lg n := by simp [ilg]

/-- `ln N ≤ lg N`: the paper's `(ln N)^{O(1)}` classes are bounded in bit lengths. -/
theorem log_le_lg (N : ℕ) : Real.log N ≤ lg N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  have hlt : (N : ℝ) < 2 ^ N.size := by exact_mod_cast Nat.lt_size_self N
  have h1 : Real.log N < N.size * Real.log 2 := by
    rw [← Real.log_pow]; exact Real.log_lt_log (by exact_mod_cast h) hlt
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h3 : (N.size : ℝ) ≤ lg N := by exact_mod_cast le_max_right 1 _
  have h4 : (0 : ℝ) ≤ N.size := by positivity
  nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]

/-- The cost of a deterministic primitive whose result is the value `v` (§2.1: these primitives
"run deterministically", PDF p. 7, so they read no coins): a time and a space within the stated
bounds `t`, `s`, and the result fits in `s` (it is written on the output tape, whose cells
Def. 2.1 counts). -/
structure DetCost {α : Type} [Sized α] (v : α) (t s : ℕ) : Type where
  time : ℕ
  space : ℕ
  time_le : time ≤ t
  space_le : space ≤ s
  fits : Sized.bits v ≤ s

/-- A deterministic primitive whose result is not unique (Bézout coefficients, a reduced basis, a
perfect-power witness): one fixed value `val` satisfying the spec `P`, with its cost. -/
structure DetPrim {α : Type} [Sized α] (P : α → Prop) (t s : ℕ) : Type where
  val : α
  spec : P val
  cost : DetCost val t s

namespace DetCost

variable {α : Type} [Sized α] {v : α} {t s : ℕ} (k : DetCost v t s)

/-- The primitive as a computation: charge its cost, return its value (no coins read). -/
def run : Comp α := Comp.charge k.time k.space v

theorem meas_run : k.run.Meas := Comp.meas_charge _ _ _

theorem returns_run : k.run.Returns := fun _ => rfl

theorem out_run (ω : ℕ → Bool) : k.run.out ω = some v := rfl

theorem time_run (ω : ℕ → Bool) : k.run.time ω ≤ t := by
  simp only [run, Comp.time, Comp.charge, Option.elim_some]
  exact_mod_cast k.time_le

theorem space_run (ω : ℕ → Bool) : k.run.space ω ≤ s := by
  simp only [run, Comp.space, Comp.charge, Option.elim_some]
  exact_mod_cast k.space_le

/-- A cost within `t`, `s` is a cost within any larger bounds, with the same `time` and `space`
(so `k.le ht hs` and `k` have the same `run`, up to unfolding). Loosening a charge to a bound the
paper or a caller states is this step. -/
def le {t' s' : ℕ} (ht : t ≤ t') (hs : s ≤ s') : DetCost v t' s' where
  time := k.time
  space := k.space
  time_le := k.time_le.trans ht
  space_le := k.space_le.trans hs
  fits := k.fits.trans hs

end DetCost

/-- A non-unique deterministic primitive as a computation. -/
def DetPrim.run {α : Type} [Sized α] {P : α → Prop} {t s : ℕ} (p : DetPrim P t s) : Comp α :=
  p.cost.run

/-- Probability that a capped sampler times out (returns `none`, the paper's FAIL). -/
noncomputable def failProb {α : Type} (c : Comp (Option α)) : ℝ≥0∞ :=
  coinMeasure {ω | c.out ω = some none}

/-- Probability that `c` returns a value satisfying `P` (diverging runs count as not satisfying
it). Used for the success probability of an outer phase, Step 3 of the proof of Theorem 1.1
(PDF pp. 47–48: "each outer phase splits `N` independently with probability at least
`3/4 · 98/100 · 99/100 · 1/2 − o(1) > 1/3`"). -/
noncomputable def Comp.outProb {α : Type} (c : Comp α) (P : α → Prop) : ℝ≥0∞ :=
  coinMeasure {ω | ∃ v, c.out ω = some v ∧ P v}

theorem Comp.outProb_ne_top {α : Type} (c : Comp α) (P : α → Prop) : c.outProb P ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one

/-- For a measurable computation, the event `outProb` measures is measurable. -/
theorem Comp.Meas.measurableSet_out {α : Type} {c : Comp α} (hc : c.Meas) (P : α → Prop) :
    MeasurableSet {ω | ∃ v, c.out ω = some v ∧ P v} :=
  hc.2 {o | ∃ v, o.map (·.1) = some v ∧ P v}

open scoped _root_.IntegerFactorization.Comp in
theorem Comp.out_bind {α β : Type} [Sized α] (c : Comp α) (f : α → Comp β) (ω : ℕ → Bool) :
    (c >>=ᶜ f).out ω = (c.out (evens ω)).bind fun x => (f x).out (odds ω) := by
  simp only [Comp.out, Comp.bind_eq, Comp.bindRest]
  rcases c (evens ω) with _ | ⟨x, k⟩
  · rfl
  · simp only [Option.bind_some, Option.map_some, Option.map_map]
    rfl

open scoped _root_.IntegerFactorization.Comp in
theorem Comp.time_bind_eq {α β : Type} [Sized α] (c : Comp α) (f : α → Comp β)
    (ω : ℕ → Bool) : (c >>=ᶜ f).time ω =
      (c (evens ω)).elim ⊤ fun p => p.2.time + (f p.1).time (odds ω) := by
  simp only [Comp.time, Comp.bind_eq, Comp.bindRest]
  rcases c (evens ω) with _ | ⟨x, k⟩
  · rfl
  · simp only [Option.bind_some, Option.elim_some]
    rcases f x (odds ω) with _ | ⟨y, q⟩ <;> simp

open scoped _root_.IntegerFactorization.Comp in
theorem Comp.space_bind_eq {α β : Type} [Sized α] (c : Comp α) (f : α → Comp β)
    (ω : ℕ → Bool) : (c >>=ᶜ f).space ω =
      (c (evens ω)).elim ⊤ fun p => max p.2.space (Sized.bits p.1 + (f p.1).space (odds ω)) := by
  simp only [Comp.space, Comp.bind_eq, Comp.bindRest]
  rcases c (evens ω) with _ | ⟨x, k⟩
  · rfl
  · simp only [Option.bind_some, Option.elim_some]
    rcases f x (odds ω) with _ | ⟨y, q⟩ <;> simp

open scoped _root_.IntegerFactorization.Comp in
/-- Time across a bind: `≤ t₁ + t₂` when the first part takes `≤ t₁` and the continuation, at
every value the first part returns, takes `≤ t₂`. -/
theorem Comp.time_bind_le {α β : Type} [Sized α] {c : Comp α} {f : α → Comp β} {t₁ t₂ : ℕ∞}
    (hc : ∀ ω, c.time ω ≤ t₁) (hf : ∀ ω x, c.out ω = some x → ∀ ω', (f x).time ω' ≤ t₂)
    (ω : ℕ → Bool) : (c >>=ᶜ f).time ω ≤ t₁ + t₂ := by
  rw [Comp.time_bind_eq]
  have h1 := hc (evens ω)
  rcases hp : c (evens ω) with _ | ⟨x, k⟩
  · simp only [Comp.time, hp, Option.elim_none, top_le_iff] at h1
    simp [h1]
  · simp only [Comp.time, hp, Option.elim_some] at h1
    exact add_le_add h1 (hf (evens ω) x (by simp [Comp.out, hp]) (odds ω))

open scoped _root_.IntegerFactorization.Comp in
/-- Space across a bind: `≤ S` when the first part runs in space `≤ S` and, at every value `x`
it returns, `bits x` plus the continuation's space is `≤ S`. -/
theorem Comp.space_bind_le {α β : Type} [Sized α] {c : Comp α} {f : α → Comp β} {S : ℕ∞}
    (hc : ∀ ω, c.space ω ≤ S)
    (hf : ∀ ω x, c.out ω = some x → ∀ ω', Sized.bits x + (f x).space ω' ≤ S)
    (ω : ℕ → Bool) : (c >>=ᶜ f).space ω ≤ S := by
  rw [Comp.space_bind_eq]
  have h1 := hc (evens ω)
  rcases hp : c (evens ω) with _ | ⟨x, k⟩
  · simp only [Comp.space, hp, Option.elim_none, top_le_iff] at h1
    simp [h1]
  · simp only [Comp.space, hp, Option.elim_some] at h1
    exact max_le h1 (hf (evens ω) x (by simp [Comp.out, hp]) (odds ω))

open scoped _root_.IntegerFactorization.Comp in
/-- Probability is computed across a bind by conditioning on the first part's result (the coin
split makes the two parts independent): the probability that the continuation's output satisfies
`Q`, averaged over the first part's runs. -/
theorem Comp.outProb_bind {α β : Type} [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.Meas)
    (hf : ∀ x, (f x).Meas) (Q : β → Prop) :
    (c >>=ᶜ f).outProb Q = ∫⁻ ω, (c ω).elim 0 (fun p => (f p.1).outProb Q) ∂coinMeasure := by
  classical
  let S : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    {q | ∃ x, c.out q.1 = some x ∧ ∃ v, (f x).out q.2 = some v ∧ Q v}
  have hS : MeasurableSet S := by
    have : S = ⋃ o ∈ Set.range c, (c ⁻¹' {o}) ×ˢ
        {ω₂ | ∃ x, o.map (·.1) = some x ∧ ∃ v, (f x).out ω₂ = some v ∧ Q v} := by
      ext ⟨ω₁, ω₂⟩
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, exists_prop]
      constructor
      · rintro h; exact ⟨c ω₁, ⟨ω₁, rfl⟩, rfl, h⟩
      · rintro ⟨o, -, ho, h⟩; rw [← ho] at h; exact h
    rw [this]
    refine MeasurableSet.biUnion hc.1 fun o _ => (hc.2 {o}).prod ?_
    rcases o with _ | ⟨x, k⟩
    · simp
    · simpa using (hf x).measurableSet_out Q
  have hpre : {ω | ∃ v, (c >>=ᶜ f).out ω = some v ∧ Q v} = coinSplit ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, coinSplit, Comp.out_bind]
    constructor
    · rintro ⟨v, hv, hQ⟩
      obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.1 hv
      exact ⟨x, hx, v, hv, hQ⟩
    · rintro ⟨x, hx, v, hv, hQ⟩
      exact ⟨v, by rw [hx]; exact hv, hQ⟩
  unfold Comp.outProb
  rw [hpre, measurePreserving_coinSplit.measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply hS]
  refine lintegral_congr fun ω₁ => ?_
  rcases h : c ω₁ with _ | ⟨x, k⟩
  · have : Prod.mk ω₁ ⁻¹' S = ∅ := by
      ext ω₂; simp [S, Comp.out, h]
    simp [this]
  · have : Prod.mk ω₁ ⁻¹' S = {ω₂ | ∃ v, (f x).out ω₂ = some v ∧ Q v} := by
      ext ω₂; simp [S, Comp.out, h]
    simp [this]

/-- Probability that a capped sampler returns the sample `a`. -/
noncomputable def sampleProb {α : Type} (c : Comp (Option α)) (a : α) : ℝ≥0∞ :=
  coinMeasure {ω | c.out ω = some (some a)}

/-- A capped sampler's resources: it is measurable (assumed), has
expected time `≤ t`, and on every coin sequence returns a result (a sample or `none` for
timeout) that fits in space `s`, within space `s` (§2.1 "deterministic space"). -/
def SamplerSpec {α : Type} [Sized α] (c : Comp (Option α)) (t : ℝ≥0∞) (s : ℕ) : Prop :=
  c.Meas ∧ c.expTime ≤ t ∧ ∀ ω, ∃ v, c.out ω = some v ∧ Sized.bits v ≤ s ∧ c.space ω ≤ s

/-- The `(3/4)`-LLL-reduced condition (`LLLReduced`, `Prop22LLL.lean`) for an integer basis of
`ℤⁿ`: `|μ_{j,m}| ≤ 1/2` and `‖b*_{j+1}‖² ≥ (3/4 − μ²_{j+1,j}) ‖b*_j‖²` (§2.1, PDF p. 7). -/
def ReducedBasis {n : ℕ} (b : Fin n → Fin n → ℤ) : Prop :=
  LLLReduced (fun j => (WithLp.toLp 2 (fun i => (b j i : ℝ)) : EuclideanSpace ℝ (Fin n)))

/-- Monic irreducible polynomials of degree `d` over `𝔽₃`. -/
def IrredF3 (d : ℕ) : Set (Polynomial (ZMod 3)) :=
  {h | h.Monic ∧ Irreducible h ∧ h.natDegree = d}

/-- The unbalanced schoolbook charge of `DetPrimitives.mul` is at most the balanced one of §2.1's
`O(n²)`: `C · ilg a · ilg b ≤ C · max (ilg a) (ilg b) ^ 2`. Every bound derived from the balanced
charge therefore still holds for the field (`DetPrimitives.mulSq` is the field loosened by this
lemma, so a repair is one step). -/
theorem mulCost_le_sq (C : ℕ) (a b : ℤ) :
    C * ilg a * ilg b ≤ C * max (ilg a) (ilg b) ^ 2 := by
  rw [mul_assoc, sq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))

/-- The linear charge of `DetPrimitives.add` is at most the balanced quadratic one of §2.1's
`O(n²)`: `C · max (ilg a) (ilg b) ≤ C · max (ilg a) (ilg b) ^ 2`. Every bound derived from the
quadratic charge therefore still holds for the field (`DetPrimitives.addSq` is the field loosened
by this lemma, so a repair is one step). -/
theorem addCost_le_sq (C : ℕ) (a b : ℤ) :
    C * max (ilg a) (ilg b) ≤ C * max (ilg a) (ilg b) ^ 2 :=
  Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _)

/-- The deterministic primitives of §2.1 (PDF pp. 7–8), the bitwise XOR of stored `𝔽₂` vectors
(`xorVec`: not in the §2.1 list, costed by Definition 2.1's transition count, PDF p. 7), and the
one constant `C` of every `O(·)` there: each returns the correct value within its stated cost
(for §2.1's primitives, the paper's); taken as a hypothesis, as
the paper cites them (Harvey–van der Hoeven, LLL [11, Prop. 1.26], AKS [1, Thm 5.1; 2]). Every
`O(·)` is `C · (…)` with the one constant `C` (the paper's `O(·)` read as "for some constant"; one
constant for all primitives loses nothing, take the maximum). Logarithms are `lg` (bit lengths).
These primitives "run deterministically" (PDF p. 7), so they are plain functions of their inputs:
where the result is unique the field is its cost (`DetCost` of that value), where it is not, one
fixed value meeting the spec with its cost (`DetPrim`); `DetCost.run` makes either a `Comp`. An
inhabitant is `detPrimitives` (`Model/PrimitivesWitness.lean`). -/
structure DetPrimitives where
  /-- The constant in every `O(·)` of §2.1. -/
  C : ℕ
  /-- Addition: `C · max (ilg a) (ilg b)` bit operations, `O(n)` space. The time is the
  **linear** schoolbook bound `O(len a + len b)` (V. Shoup, *A Computational Introduction to
  Number Theory and Algebra*, 2nd ed., Thm 3.3(i)), the reference `docs/costs.md` and
  `Model/PrimitivesWitness.lean` already cite for this field; one pass over the two operands with
  a carry, on a multitape machine. §2.1 (PDF p. 7) states one blanket `O(n²)` for addition,
  multiplication, division with remainder and gcd on `n`-bit integers; that is an **upper** bound,
  so the linear charge does not contradict the paper, and it stops the model being looser than the
  standard fact the paper's own reference for these primitives gives. It is at most the quadratic
  charge (`addCost_le_sq`: `C · max (ilg a) (ilg b) ≤ C · max (ilg a) (ilg b) ^ 2`, and
  `prim.addSq` is `prim.add` loosened to it), so this field is the stronger hypothesis and every
  bound derived from the quadratic charge still holds. The paper's own count needs it: p. 44
  (proof of Lemma 5.2) prices only the multiplications of each linear-factor update of `Γ̃(X)` in
  `ℤ[X]/(f̃_ι)`, "taking total time `O(d³B²_bit)`", because the `O(d)` long additions per update
  are linear on a multitape machine and so below the stated bound; charged `C · max²` those
  additions alone cost `Θ(m · d · C · B²_bit)` with `m = M_fac`, above `O(d³B²_bit)` whenever
  `m ≫ d²` — the same failure `mul`'s unbalanced charge removed from the products.
  `divmod` and `xgcd` keep the quadratic charge: no count of the paper this development
  reproduces needs them tighter (`docs/DEVIATIONS.md` (add-charge)). -/
  add : (a b : ℤ) → DetCost (a + b)
      (C * max (ilg a) (ilg b)) (C * max (ilg a) (ilg b))
  /-- Multiplication: `C · ilg a · ilg b` bit operations, `O(n)` space. The time is the
  **unbalanced** schoolbook bound `O(len a · len b)` (V. Shoup, *A Computational Introduction to
  Number Theory and Algebra*, 2nd ed., Thm 3.3(ii)), read from §2.1's "`O(n²)` on `n`-bit
  integers" (PDF p. 7), which states only the balanced case: `ilg a · ilg b` is the
  schoolbook count of digit products, and on operands of a common length `n` it is the `O(n²)`
  of §2.1. It is at most the balanced charge (`mulCost_le_sq`:
  `C · ilg a · ilg b ≤ C · max (ilg a) (ilg b) ^ 2`, and `prim.mulSq` is `prim.mul` loosened to
  it), so this field is the stronger hypothesis and every bound derived from the balanced charge
  still holds. The paper's own counts are unbalanced products: p. 44 (proof of Lemma 5.2) has
  each linear-factor update multiply `O(d)` coefficients of `O(B_bit)` bits by
  `O(ln N + d ln M)`-bit integers "taking total time `O(d³B²_bit)`", which needs a
  `B`-bit × `s`-bit product at `O(B · s)` and fails under the balanced charge.
  §2.1's parenthetical `O(n log n)` [8] is not needed, and the reason is this charge: the one
  count that the balanced charge could not reproduce (the `Γ̃` count above) is reproduced by the
  unbalanced schoolbook bound, so no count this development reproduces needs fast
  multiplication. -/
  mul : (a b : ℤ) → DetCost (a * b)
      (C * ilg a * ilg b) (C * max (ilg a) (ilg b))
  /-- Division with remainder (`Int.ediv`/`Int.emod`, `0 ≤ r < |b|`): `O(n²)`, `O(n)` space. -/
  divmod : (a b : ℤ) → b ≠ 0 → DetCost (a / b, a % b)
      (C * max (ilg a) (ilg b) ^ 2) (C * max (ilg a) (ilg b))
  /-- Extended Euclidean gcd: `(g, s, t)` with `g = gcd(a, b)` and `s a + t b = g`: `O(n²)`,
  `O(n)` space. -/
  xgcd : (a b : ℤ) →
      DetPrim (α := ℕ × ℤ × ℤ) (fun v => v.1 = Int.gcd a b ∧ v.2.1 * a + v.2.2 * b = v.1)
      (C * max (ilg a) (ilg b) ^ 2) (C * max (ilg a) (ilg b))
  /-- Modular exponentiation `aᵉ mod m`: `O(log₂(e+1) (log₂ m)²)` bit operations,
  `O(log₂ m)` space. -/
  modpow : (a e m : ℕ) → 2 ≤ m → a < m → DetCost (a ^ e % m)
      (C * lg e * lg m ^ 2) (C * lg m)
  /-- `(3/4)`-LLL reduction: from a basis `w` of a full-rank lattice in `ℤⁿ` with
  `max_j ‖w_j‖₂ ≤ B₀` (`B₀ ≥ 2`), a `(3/4)`-LLL-reduced basis of the same lattice, in
  `O(n⁶ (log₂ B₀)³)` bit operations and `O(n³ log₂ B₀)` space.
  The reduced rows are short: `‖b_j‖² ≤ n B₀²`, so every entry has `|b_{ji}| ≤ n B₀`
  (`lg n + lg B₀ + 1` bits). This is part of the standard LLL guarantee the paper cites
  ([11, Prop. 1.26]; the length bound comes with the reduction) and the integral LLL algorithm of
  `Lattice/LLLTerm.lean` proves it (`LLL.RowsInv`, through `Witness.lll`). Without it the only
  bound a caller has on the entries is the primitive's own *space* `C n³ lg B₀`, which is `n³`
  times too large and does not reproduce the `O(d³ ln N)` space the paper states for the step that
  consumes the reduced basis (PDF p. 30, `A_adj` by exact Gaussian elimination). -/
  lll : (n : ℕ) → 1 ≤ n → (w : Fin n → Fin n → ℤ) → LinearIndependent ℤ w →
      (B₀ : ℕ) → 2 ≤ B₀ → (∀ j, ∑ i, w j i ^ 2 ≤ (B₀ : ℤ) ^ 2) →
      DetPrim (α := Fin n → Fin n → ℤ)
        (fun b => Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range w) ∧
          ReducedBasis b ∧ ∀ j i, (b j i).natAbs ≤ n * B₀)
        (C * n ^ 6 * lg B₀ ^ 3) (C * n ^ 3 * lg B₀)
  /-- AKS primality test (C8): `n ≥ 2` is prime, in `O((log₂ n)¹¹)` bit operations and
  `O((log₂ n)⁷)` space. -/
  aks : (n : ℕ) → 2 ≤ n → DetCost (decide (Nat.Prime n))
      (C * lg n ^ 11) (C * lg n ^ 7)
  /-- Perfect-power check over all `2 ≤ k ≤ ⌊log₂ n⌋`: some `(m, k)` with `k ≥ 2`, `mᵏ = n`, or
  `none` exactly when `n` is not a perfect power; total `O((log₂ n)⁴)` time, `O(log₂ n)` space.
  (Iterating to `n = n₀^{k₀}` is done by the algorithm, which pays for each call.) -/
  perfectPower : (n : ℕ) → 2 ≤ n →
      DetPrim (α := Option (ℕ × ℕ)) (fun v => (v = none ↔ ¬ ∃ m k, 2 ≤ k ∧ m ^ k = n) ∧
          ∀ m k, v = some (m, k) → 2 ≤ k ∧ m ^ k = n)
      (C * lg n ^ 4) (C * lg n)
  /-- Bitwise XOR of two stored `n`-bit vectors over `𝔽₂` (their sum in `𝔽₂ⁿ`): `O(n)` transitions
  and `O(n)` space. It is not in the §2.1 list; its cost is Definition 2.1's count (PDF p. 7:
  `T_M(N; ω)` is "the total number of transitions before halting", `S_M(N; ω)` "the maximum number
  of tape cells visited"): a multitape machine XORs two `n`-bit strings in one pass over them,
  writing the `n` result cells (`docs/costs.md` §B). -/
  xorVec : {n : ℕ} → (u v : Fin n → ZMod 2) → DetCost (u + v) (C * n) (C * n)

/-- **Multiplication charged the balanced bound** `C · max (ilg a) (ilg b) ^ 2`: the field
`mul` (the unbalanced schoolbook charge `C · ilg a · ilg b`) loosened by `mulCost_le_sq`. Its
`time` and `space` are those of `mul`, so it runs the same computation (`DetCost.le`); it is what
every step whose operands share one bound `E` needs, and every such cost proof uses it in place of
`mul`. Only a count that multiplies a large operand by a small one (p. 44, the `Γ̃` count of
Lemma 5.2) needs the field itself. -/
def DetPrimitives.mulSq (prim : DetPrimitives) (a b : ℤ) :
    DetCost (a * b) (prim.C * max (ilg a) (ilg b) ^ 2) (prim.C * max (ilg a) (ilg b)) :=
  (prim.mul a b).le (mulCost_le_sq prim.C a b) le_rfl

/-- **Addition charged the quadratic bound** `C · max (ilg a) (ilg b) ^ 2`: the field `add` (the
linear schoolbook charge `C · max (ilg a) (ilg b)`) loosened by `addCost_le_sq`. Its `time` and
`space` are those of `add`, so it runs the same computation (`DetCost.le`); it is what a step whose
surrounding bound is quadratic needs, and every such cost proof uses it in place of `add`. Only a
count that performs many long additions inside a loop that is not polylog (p. 44, the `Γ̃` count of
Lemma 5.2) needs the field itself. -/
def DetPrimitives.addSq (prim : DetPrimitives) (a b : ℤ) :
    DetCost (a + b) (prim.C * max (ilg a) (ilg b) ^ 2) (prim.C * max (ilg a) (ilg b)) :=
  (prim.add a b).le (addCost_le_sq prim.C a b) le_rfl

/-- The §2.1 primitives (PDF pp. 7–8): the deterministic ones (`DetPrimitives`) and the three
samplers, each with the cost the paper states for it, with the same constant `C`. The samplers
are the **capped** forms the algorithm uses (p. 8 "Capping at T attempts…"; p. 45 caps every
draw): each takes a cap `T`, returns a value on every coin sequence, returns `none` on timeout, and
given success has the exact law. The uncapped uniform draw of §2.1 itself (`uniformUncapped`: halts
with probability `1`, exact law, expected time `O(log₂(K+1))`) is a field as well. -/
structure Primitives extends DetPrimitives where
  /-- Uniform sampling on `{0, …, K-1}` capped at `T ≥ 1` attempts: fails with probability
  `< 2⁻ᵀ`; given success the law is `Unif({0, …, K-1})`; expected time and deterministic space
  `O(log₂(K+1))`; on every coin sequence a returned `k` is `< K` (the draw accepts only `u < K`,
  p. 8: "repeat until `u < K`"), and the run takes time `≤ T · C lg K` (at most `T` attempts, each
  of `O(log₂(K+1))` bit operations). -/
  uniformCapped : (K T : ℕ) → 1 ≤ K → 1 ≤ T → {c : Comp (Option ℕ) //
      SamplerSpec c ((C * lg K : ℕ) : ℝ≥0∞) (C * lg K) ∧
      failProb c < 2⁻¹ ^ T ∧
      (∀ k < K, sampleProb c k = (1 - failProb c) / K) ∧
      (∀ ω k, c.out ω = some (some k) → k < K) ∧
      ∀ ω, c.time ω ≤ ((T * (C * lg K) : ℕ) : ℕ∞)}
  /-- **The uniform draw of §2.1** on `{0, …, K-1}` (PDF p. 8: "set `m := ⌈log₂ K⌉`, draw `m` fair
  bits as `u ∈ {0, …, 2ᵐ − 1}`, and repeat until `u < K`"), uncapped: it halts with probability `1`
  (a run on which no attempt accepts diverges, `none`), its law is `Unif({0, …, K-1})`, its expected
  time is `O(log₂(K+1))`, and a run that returns has returned some `k < K` in space
  `O(log₂(K+1))` (the cost model gives a diverging run space `⊤`). -/
  uniformUncapped : (K : ℕ) → 1 ≤ K → {c : Comp ℕ //
      c.Meas ∧ c.expTime ≤ ((C * lg K : ℕ) : ℝ≥0∞) ∧
      (∀ ω k, c.out ω = some k → k < K ∧ c.space ω ≤ ((C * lg K : ℕ) : ℕ∞)) ∧
      c.outProb (fun _ => True) = 1 ∧
      ∀ k < K, c.outProb (· = k) = (K : ℝ≥0∞)⁻¹}
  /-- Bernoulli(`P/Q`) (`0 ≤ P ≤ Q`, `Q ≥ 1`) by one capped uniform draw on `{0, …, Q-1}`: fails
  with probability `< 2⁻ᵀ`; given success it is `true` with probability `P/Q`; expected time and
  deterministic space `O(log₂(Q+1))`; on every coin sequence a returned `b` is `u < P` for some
  `u < Q` (the draw `u` read as `u < P`, p. 8), so `true` needs `P > 0` and `false` needs
  `P < Q`; the run takes time `≤ T · C lg Q` (one capped draw on `{0, …, Q−1}`). -/
  bernoulli : (P Q T : ℕ) → P ≤ Q → 1 ≤ Q → 1 ≤ T → {c : Comp (Option Bool) //
      SamplerSpec c ((C * lg Q : ℕ) : ℝ≥0∞) (C * lg Q) ∧
      failProb c < 2⁻¹ ^ T ∧
      sampleProb c true = (1 - failProb c) * P / Q ∧
      sampleProb c false = (1 - failProb c) * (Q - P : ℕ) / Q ∧
      (∀ ω b, c.out ω = some (some b) → ∃ u < Q, b = decide (u < P)) ∧
      ∀ ω, c.time ω ≤ ((T * (C * lg Q) : ℕ) : ℕ∞)}
  /-- Monic irreducible of odd degree `d ≥ 3` over `𝔽₃`, capped at `T` proposals: each proposal
  succeeds with probability `≥ 1/(2d)`, so it fails with probability `≤ (1 − 1/(2d))ᵀ`; given
  success the law is uniform on the monic irreducibles of degree `d`; expected `O(d⁵)` bit
  operations and deterministic `O(d²)` space; on every coin sequence a returned `h` is a monic
  irreducible of degree `d` (the sampler returns only proposals that pass its test, p. 8). -/
  irredF3 : (d T : ℕ) → 3 ≤ d → Odd d → {c : Comp (Option (Polynomial (ZMod 3))) //
      SamplerSpec c ((C * d ^ 5 : ℕ) : ℝ≥0∞) (C * d ^ 2) ∧
      failProb c ≤ (1 - (2 * d : ℝ≥0∞)⁻¹) ^ T ∧
      (∀ h ∈ IrredF3 d, sampleProb c h = (1 - failProb c) / Nat.card (IrredF3 d)) ∧
      ∀ ω h, c.out ω = some (some h) → h ∈ IrredF3 d}

/-! ### Subtraction

§2.1 (PDF p. 7): "Addition, multiplication, division with remainder, and extended Euclidean gcd
on `n`-bit integers run deterministically in `O(n²)` bit operations and `O(n)` space". A
subtraction `a − b` is the addition primitive on `a` and `−b` (`ilg (−b) = ilg b`), so it is
charged `add`'s linear time `C · max (ilg a) (ilg b)` (`docs/DEVIATIONS.md` (add-charge)); through
`DetPrimitives.addSq` it is charged the quadratic bound where that is what a step needs.

The paper charges no comparison, equality or zero test, negation, loop counter, Boolean
connective on single bits or normalisation test (`docs/costs.md` §A), so the algorithm performs
those as free steps between primitives. -/

namespace Primitives

open scoped _root_.IntegerFactorization.Comp

variable (prim : Primitives)

/-- The §2.1 subtraction `a − b` (the addition primitive on `a` and `−b`). -/
def subC (a b : ℤ) : Comp ℤ := (prim.add a (-b)).run

theorem out_subC (a b : ℤ) (ω : ℕ → Bool) : (prim.subC a b).out ω = some (a - b) := by
  simp [subC, DetCost.out_run, sub_eq_add_neg]

theorem meas_subC (a b : ℤ) : (prim.subC a b).Meas := DetCost.meas_run _

end Primitives

/-! ### The race (SingleSplit's step-for-step background thread, PDF p. 45) is a choice -/

/-- The coins of phase `j` of a phase loop built with `Comp.bind`: phase `0` reads `evens ω`,
and the rest of the loop reads `odds ω`, so phase `j` reads `evens (odds^[j] ω)`. -/
def phaseCoins (ω : ℕ → Bool) (j : ℕ) : ℕ → Bool := evens (odds^[j] ω)

/-- Phase `j` returns a divisor (`some d`; `none` means the phase restarts). -/
def PhaseSucceeds {α : Type} (phase : Comp (Option α)) (ω : ℕ → Bool) (j : ℕ) : Prop :=
  ∃ d, phase.out (phaseCoins ω j) = some (some d)

open Classical in
/-- The first phase that returns a divisor, if any. -/
noncomputable def firstSuccess {α : Type} (phase : Comp (Option α)) (ω : ℕ → Bool) :
    Option ℕ :=
  if h : ∃ j, PhaseSucceeds phase ω j then some (Nat.find h) else none

/-- The foreground's answer: the divisor of the first successful phase. -/
noncomputable def loopOut {α : Type} (phase : Comp (Option α)) (ω : ℕ → Bool) : Option α :=
  (firstSuccess phase ω).bind fun k => (phase.out (phaseCoins ω k)).join

/-- The foreground's time: `Σ_{j ≤ k} phase.time ωⱼ` with `k` the first successful phase, `⊤` if
no phase succeeds. -/
noncomputable def loopTime {α : Type} (phase : Comp (Option α)) (ω : ℕ → Bool) : ℕ∞ :=
  match firstSuccess phase ω with
  | some k => ∑ j ∈ Finset.range (k + 1), phase.time (phaseCoins ω j)
  | none => ⊤

/-- Step-for-step race of `SingleSplit` (PDF p. 45), as a choice. The foreground repeats the
outer-phase body `phase` (each iteration overwrites its phase workspace, p. 45; phase `j` reads
`phaseCoins ω j`); `b` is the deterministic background trial division. `r` is an admissible
race result when on every `ω`:
* `r` returns the first successful phase's divisor or `b`'s answer (either, when both exist), and
  diverges only when both do;
* `r.time ω = 2 · min (loopTime phase ω) (b.time ω)` ("× 2 for step-for-step", Step 4, p. 49);
* `r.space ω ≤ (⨆ j, phase.space (phaseCoins ω j)) + b.space ω`: the two threads run
  interleaved on one machine (p. 45), so both workspaces are held at once; the foreground's is
  the largest phase workspace, since each phase overwrites the previous one's (p. 45).
Every bound is proved for every admissible `r`. -/
def RaceAdmissible {α : Type} (phase : Comp (Option α)) (b r : Comp α) : Prop :=
  ∀ ω,
    (match loopOut phase ω, b.out ω with
      | some x, some y => r.out ω = some x ∨ r.out ω = some y
      | some x, none => r.out ω = some x
      | none, some y => r.out ω = some y
      | none, none => r.out ω = none) ∧
    r.time ω = 2 * min (loopTime phase ω) (b.time ω) ∧
    r.space ω ≤ (⨆ j, phase.space (phaseCoins ω j)) + b.space ω

end IntegerFactorization
