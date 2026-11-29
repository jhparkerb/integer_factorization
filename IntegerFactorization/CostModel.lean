import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Size
import Mathlib.Data.ZMod.Basic
import IntegerFactorization.Prop22LLL

/-!
# The cost model (version 0, `docs/plans/v0.md` §1)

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

/-! ### L-notation and the fair-coin law (moved verbatim from `Statement.lean`) -/

section Moved

open Filter Real

/-- The law of the fair coin sequence `ω ∈ {0,1}^ℕ`. -/
noncomputable def coinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ =>
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

/-- `Λ_{1/3}(N) = (ln N)^{1/3} (ln ln N)^{2/3}`. -/
noncomputable def Lambda13 (x : ℝ) : ℝ := (log x) ^ ((1 : ℝ) / 3) * (log (log x)) ^ ((2 : ℝ) / 3)

/-- `f(N) ≤ L_N[1/3, c]` in the paper's square-bracket notation (abstract, PDF p. 1), which is a
`limsup` bound: `limsup_{N→∞} ln max(1, f N) / Λ_{1/3}(N) ≤ c`. It is phrased here as: for every
`ε > 0`, eventually `f N ≤ exp((c + ε) Λ_{1/3}(N))`. For `c ≥ 0` (the case of Theorem 1.1:
`c = 105` and `c = 40`) the two are equivalent. For `c < 0` they are not: the `limsup` form is
then never satisfied (`ln max(1, ·) ≥ 0`), while this form holds whenever `f N` tends to `0`
fast enough. -/
def LeL13 (f : ℕ → ℝ≥0∞) (c : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ N : ℕ in atTop, f N ≤ ENNReal.ofReal (exp ((c + ε) * Lambda13 N))

end Moved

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

/-! ### The cost-and-coins monad (follows Def. 2.1, PDF p. 7) -/

/-- Resources of one halting run: `time` = number of unit charges (Def. 2.1 "transitions");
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

/-- Terminates on every coin sequence. -/
def Halts : Prop := ∀ ω, (c ω).isSome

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

theorem meas_bindRest {β : Type} [Sized α] {f : α → Comp β} (hf : ∀ x, (f x).Meas)
    (v : Option (α × Cost)) : Meas (bindRest f v) := by
  cases v with
  | none => exact meas_of_const none
  | some p =>
    let g : Option (β × Cost) → Option (β × Cost) := fun o => o.map fun q =>
      (q.1, ⟨p.2.time + q.2.time, max p.2.space (Sized.bits p.1 + q.2.space)⟩)
    refine ⟨((hf p.1).1.image g).mono ?_, fun s => (hf p.1).2 (g ⁻¹' s)⟩
    rintro _ ⟨ω, rfl⟩
    exact ⟨f p.1 ω, ⟨ω, rfl⟩, rfl⟩

theorem meas_bind {β : Type} [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.Meas)
    (hf : ∀ x, (f x).Meas) : (c >>=ᶜ f).Meas := by
  refine ⟨(hc.1.biUnion fun v _ => (meas_bindRest hf v).1).mono ?_, fun s => ?_⟩
  · rintro _ ⟨ω, rfl⟩
    exact Set.mem_biUnion ⟨evens ω, rfl⟩ ⟨odds ω, (bind_eq c f ω).symm⟩
  · have : (c >>=ᶜ f) ⁻¹' s =
        ⋃ v ∈ Set.range c, evens ⁻¹' (c ⁻¹' {v}) ∩ odds ⁻¹' (bindRest f v ⁻¹' s) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      constructor
      · intro h; exact ⟨c (evens ω), ⟨evens ω, rfl⟩, rfl, h⟩
      · rintro ⟨v, -, hv, h⟩
        have hv' : c (evens ω) = v := hv
        show (c >>=ᶜ f) ω ∈ s
        rw [bind_eq, hv']; exact h
    rw [this]
    exact MeasurableSet.biUnion hc.1 fun v _ =>
      (measurable_evens (hc.2 {v})).inter (measurable_odds ((meas_bindRest hf v).2 s))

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

theorem halts_run : k.run.Halts := fun _ => rfl

theorem out_run (ω : ℕ → Bool) : k.run.out ω = some v := rfl

theorem time_run (ω : ℕ → Bool) : k.run.time ω ≤ t := by
  simp only [run, Comp.time, Comp.charge, Option.elim_some]
  exact_mod_cast k.time_le

theorem space_run (ω : ℕ → Bool) : k.run.space ω ≤ s := by
  simp only [run, Comp.space, Comp.charge, Option.elim_some]
  exact_mod_cast k.space_le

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

/-- A capped sampler's resources: it is measurable (assumed, owner decision 2026-11-28), has
expected time `≤ t`, and on every coin sequence halts with a result (a sample or `none` for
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

/-- The standard primitives of §2.1 (PDF pp. 7–8), each returning the correct value within the
paper's stated cost; taken as a hypothesis, as the paper cites them (Harvey–van der
Hoeven, LLL [11, Prop. 1.26], AKS [1, Thm 5.1; 2]). Every `O(·)` is `C · (…)` with the one constant
`C` (the paper's `O(·)` read as "for some constant"; one constant for all primitives loses
nothing, take the maximum). Logarithms are `lg` (bit lengths). The samplers are the **capped**
forms the algorithm uses (p. 8 "Capping at T attempts…"; p. 45 caps every draw): each takes a
cap `T`, halts on every coin sequence, returns `none` on timeout, and given success has the exact
law. The deterministic primitives ("run deterministically", PDF p. 7) are plain functions of
their inputs: where the result is unique the field is its cost (`DetCost` of that value), where it
is not, one fixed value meeting the spec with its cost (`DetPrim`); `DetCost.run` makes either a
`Comp` (owner decision 2026-11-28). -/
structure Primitives where
  /-- The constant in every `O(·)` of §2.1. -/
  C : ℕ
  /-- Addition of `n`-bit integers: `O(n²)` bit operations, `O(n)` space. -/
  add : (a b : ℤ) → DetCost (a + b)
      (C * max (ilg a) (ilg b) ^ 2) (C * max (ilg a) (ilg b))
  /-- Multiplication of `n`-bit integers: `O(n²)` bit operations, `O(n)` space (the paper's
  bound; its parenthetical `O(n log n)` [8] is not needed). -/
  mul : (a b : ℤ) → DetCost (a * b)
      (C * max (ilg a) (ilg b) ^ 2) (C * max (ilg a) (ilg b))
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
  `O(n⁶ (log₂ B₀)³)` bit operations and `O(n³ log₂ B₀)` space. -/
  lll : (n : ℕ) → 1 ≤ n → (w : Fin n → Fin n → ℤ) → LinearIndependent ℤ w →
      (B₀ : ℕ) → 2 ≤ B₀ → (∀ j, ∑ i, w j i ^ 2 ≤ (B₀ : ℤ) ^ 2) →
      DetPrim (α := Fin n → Fin n → ℤ)
        (fun b => Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range w) ∧
          ReducedBasis b)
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
  /-- Uniform sampling on `{0, …, K-1}` capped at `T ≥ 1` attempts: fails with probability
  `< 2⁻ᵀ`; given success the law is `Unif({0, …, K-1})`; expected time and deterministic space
  `O(log₂(K+1))`. -/
  uniform : (K T : ℕ) → 1 ≤ K → 1 ≤ T → {c : Comp (Option ℕ) //
      SamplerSpec c ((C * lg K : ℕ) : ℝ≥0∞) (C * lg K) ∧
      failProb c < 2⁻¹ ^ T ∧
      ∀ k < K, sampleProb c k = (1 - failProb c) / K}
  /-- Bernoulli(`P/Q`) (`0 ≤ P ≤ Q`, `Q ≥ 1`) by one capped uniform draw on `{0, …, Q-1}`: fails
  with probability `< 2⁻ᵀ`; given success it is `true` with probability `P/Q`; expected time and
  deterministic space `O(log₂(Q+1))`. -/
  bernoulli : (P Q T : ℕ) → P ≤ Q → 1 ≤ Q → 1 ≤ T → {c : Comp (Option Bool) //
      SamplerSpec c ((C * lg Q : ℕ) : ℝ≥0∞) (C * lg Q) ∧
      failProb c < 2⁻¹ ^ T ∧
      sampleProb c true = (1 - failProb c) * P / Q ∧
      sampleProb c false = (1 - failProb c) * (Q - P : ℕ) / Q}
  /-- Monic irreducible of odd degree `d ≥ 3` over `𝔽₃`, capped at `T` proposals: each proposal
  succeeds with probability `≥ 1/(2d)`, so it fails with probability `≤ (1 − 1/(2d))ᵀ`; given
  success the law is uniform on the monic irreducibles of degree `d`; expected `O(d⁵)` bit
  operations and deterministic `O(d²)` space. -/
  irredF3 : (d T : ℕ) → 3 ≤ d → Odd d → {c : Comp (Option (Polynomial (ZMod 3))) //
      SamplerSpec c ((C * d ^ 5 : ℕ) : ℝ≥0∞) (C * d ^ 2) ∧
      failProb c ≤ (1 - (2 * d : ℝ≥0∞)⁻¹) ^ T ∧
      ∀ h ∈ IrredF3 d, sampleProb c h = (1 - failProb c) / Nat.card (IrredF3 d)}

/-! ### Comparisons, equality tests and negation are charged (owner rule, 2026-11-28)

The paper counts bit operations (§2.1, PDF p. 7), so no integer comparison, equality test or
negation is free. Each is charged as the §2.1 addition/subtraction on its operands
(`C · max(ilg a, ilg b)²` time, `C · max(ilg a, ilg b)` space): a comparison is a subtraction
and a read of the difference's sign; an equality test is a subtraction and a zero test of the
difference; `−a` is the subtraction `0 − a`. The subtraction `a − b` is the addition primitive on
`a` and `−b` (`ilg (−b) = ilg b`). Only passing an already-stored value is free. -/

namespace Primitives

open scoped _root_.IntegerFactorization.Comp

variable (prim : Primitives)

/-- The §2.1 subtraction `a − b` (the addition primitive on `a` and `−b`). -/
def subC (a b : ℤ) : Comp ℤ := (prim.add a (-b)).run

/-- The comparison `a ≤ b`: the subtraction `b − a` and a read of its sign. -/
noncomputable def leC (a b : ℤ) : Comp Bool :=
  prim.subC b a >>=ᶜ fun d => Comp.pure (decide (0 ≤ d))

/-- The comparison `a < b`: the subtraction `b − a` and a read of its sign. -/
noncomputable def ltC (a b : ℤ) : Comp Bool :=
  prim.subC b a >>=ᶜ fun d => Comp.pure (decide (0 < d))

/-- The equality test `a = b`: the subtraction `a − b` and a zero test. -/
noncomputable def eqC (a b : ℤ) : Comp Bool :=
  prim.subC a b >>=ᶜ fun d => Comp.pure (decide (d = 0))

/-- The negation `−a`: the subtraction `0 − a`. -/
def negC (a : ℤ) : Comp ℤ := prim.subC 0 a

theorem out_subC (a b : ℤ) (ω : ℕ → Bool) : (prim.subC a b).out ω = some (a - b) := by
  simp [subC, DetCost.out_run, sub_eq_add_neg]

theorem out_leC (a b : ℤ) (ω : ℕ → Bool) : (prim.leC a b).out ω = some (decide (a ≤ b)) := by
  rw [leC, Comp.out_bind, out_subC]
  simp [Comp.out, Comp.pure]

theorem out_ltC (a b : ℤ) (ω : ℕ → Bool) : (prim.ltC a b).out ω = some (decide (a < b)) := by
  rw [ltC, Comp.out_bind, out_subC]
  simp [Comp.out, Comp.pure]

theorem out_eqC (a b : ℤ) (ω : ℕ → Bool) : (prim.eqC a b).out ω = some (decide (a = b)) := by
  rw [eqC, Comp.out_bind, out_subC]
  simp [Comp.out, Comp.pure, sub_eq_zero]

theorem out_negC (a : ℤ) (ω : ℕ → Bool) : (prim.negC a).out ω = some (-a) := by
  simp [negC, out_subC]

theorem meas_subC (a b : ℤ) : (prim.subC a b).Meas := DetCost.meas_run _

theorem meas_leC (a b : ℤ) : (prim.leC a b).Meas :=
  Comp.meas_bind (prim.meas_subC _ _) fun _ => Comp.meas_pure _

theorem meas_ltC (a b : ℤ) : (prim.ltC a b).Meas :=
  Comp.meas_bind (prim.meas_subC _ _) fun _ => Comp.meas_pure _

theorem meas_eqC (a b : ℤ) : (prim.eqC a b).Meas :=
  Comp.meas_bind (prim.meas_subC _ _) fun _ => Comp.meas_pure _

theorem meas_negC (a : ℤ) : (prim.negC a).Meas := prim.meas_subC _ _

/-- A comparison costs exactly the subtraction. -/
theorem time_leC (a b : ℤ) (ω : ℕ → Bool) :
    (prim.leC a b).time ω = ((prim.add b (-a)).time : ℕ∞) := by
  simp [leC, subC, Comp.time, Comp.bind_eq, Comp.bindRest, DetCost.run, Comp.charge, Comp.pure]

theorem time_ltC (a b : ℤ) (ω : ℕ → Bool) :
    (prim.ltC a b).time ω = ((prim.add b (-a)).time : ℕ∞) := by
  simp [ltC, subC, Comp.time, Comp.bind_eq, Comp.bindRest, DetCost.run, Comp.charge, Comp.pure]

/-- An equality test costs exactly the subtraction. -/
theorem time_eqC (a b : ℤ) (ω : ℕ → Bool) :
    (prim.eqC a b).time ω = ((prim.add a (-b)).time : ℕ∞) := by
  simp [eqC, subC, Comp.time, Comp.bind_eq, Comp.bindRest, DetCost.run, Comp.charge, Comp.pure]

/-- A negation costs exactly the subtraction `0 − a`. -/
theorem time_negC (a : ℤ) (ω : ℕ → Bool) :
    (prim.negC a).time ω = ((prim.add 0 (-a)).time : ℕ∞) := rfl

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
* `r.space ω ≤ max (⨆ j, phase.space (phaseCoins ω j)) (b.space ω)` (phases overwrite their
  workspace, p. 45).
Every bound is proved for every admissible `r`. -/
def RaceAdmissible {α : Type} (phase : Comp (Option α)) (b r : Comp α) : Prop :=
  ∀ ω,
    (match loopOut phase ω, b.out ω with
      | some x, some y => r.out ω = some x ∨ r.out ω = some y
      | some x, none => r.out ω = some x
      | none, some y => r.out ω = some y
      | none, none => r.out ω = none) ∧
    r.time ω = 2 * min (loopTime phase ω) (b.time ω) ∧
    r.space ω ≤ max (⨆ j, phase.space (phaseCoins ω j)) (b.space ω)

end IntegerFactorization
