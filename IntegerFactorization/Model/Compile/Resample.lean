import IntegerFactorization.Statement

/-!
# Resampling of the fair coin sequence along predictable times (skeleton)

The compiled machine receives one coin per transition and uses only those that arrive at a
transition simulating a `coin` statement; the program reads coins on demand. So the machine run
on `ω` simulates the program run on the subsequence `j ↦ ω (τ ω j)`, where `τ ω j` is the time of
the `j`-th coin-reading transition. The times are *predictable*: whether `τ ω j = t` is decided
by the coins before `t`. This file states that such a subsequence of a fair coin sequence is
again fair (optional skipping), in the finite-prefix form needed by `Model.compile`.

Design note: `docs/design/compile.md`, §5.
-/

namespace IntegerFactorization.Model

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal NNReal

/-- The fair Bernoulli law on `Bool` (the factor of `coinMeasure`). -/
private noncomputable abbrev fairBool : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private lemma fairBool_eq :
    fairBool = (2⁻¹ : ℝ≥0) • Measure.dirac true + (2⁻¹ : ℝ≥0) • Measure.dirac false := by
  have h1 : toNNReal (⟨1 / 2, by norm_num, by norm_num⟩ : I) = 2⁻¹ := by
    ext; simp
  have h2 : toNNReal (σ (⟨1 / 2, by norm_num, by norm_num⟩ : I)) = 2⁻¹ := by
    ext; simp; norm_num
  simp only [fairBool, bernoulliMeasure_def, h1, h2]

private lemma fairBool_singleton (b : Bool) : fairBool {b} = 1 / 2 := by
  cases b <;> simp [fairBool_eq]

private lemma fairBool_map_not : fairBool.map (fun x : Bool => !x) = fairBool := by
  rw [fairBool_eq, Measure.map_add _ _ (by fun_prop), Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' (f := fun x : Bool => !x) (by fun_prop),
    Measure.map_dirac' (f := fun x : Bool => !x) (by fun_prop), add_comm]
  · rfl
  all_goals fun_prop

private lemma coinMeasure_eq : coinMeasure = Measure.infinitePi fun _ : ℕ => fairBool := rfl

/-- A selection rule: strictly increasing times, each determined by the earlier coins. -/
structure Selection (τ : (ℕ → Bool) → ℕ → ℕ) : Prop where
  /-- The selected times are strictly increasing. -/
  mono : ∀ ω, StrictMono (τ ω)
  /-- The `j`-th time is decided by the coins strictly before it. -/
  pred : ∀ ω ω' j, (∀ i < τ ω j, ω i = ω' i) → τ ω' j = τ ω j

/-- The coins selected by `τ`. -/
def select (τ : (ℕ → Bool) → ℕ → ℕ) (ω : ℕ → Bool) : ℕ → Bool := fun j => ω (τ ω j)

/-- Flipping one coin preserves the fair-coin law. -/
theorem coinMeasure_map_flip (k : ℕ) :
    Measure.map (fun ω : ℕ → Bool => Function.update ω k (!ω k)) coinMeasure = coinMeasure := by
  classical
  have hf : ∀ i : ℕ, Measurable (fun x : Bool => if i = k then !x else x) := fun i => by
    by_cases h : i = k <;> simp only [h, ite_true, ite_false] <;> fun_prop
  have h1 := Measure.infinitePi_map_pi (μ := fun _ : ℕ => fairBool)
    (f := fun i (x : Bool) => if i = k then !x else x) hf
  have hfun : (fun ω : ℕ → Bool => Function.update ω k (!ω k)) =
      fun x i => if i = k then !x i else x i := by
    funext ω i
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  have hmap : ∀ i : ℕ, fairBool.map (fun x : Bool => if i = k then !x else x) = fairBool := by
    intro i
    by_cases h : i = k
    · simp only [h, ite_true]; exact fairBool_map_not
    · simp only [h, ite_false]; exact Measure.map_id
  rw [coinMeasure_eq, hfun, h1]
  simp only [hmap]

/-- An event that does not depend on coin `k` is independent of it: the coin is `b` on exactly
half of the event. No measurability of `E` is needed (the flip is a measurable equivalence). -/
theorem coinMeasure_inter_coord (E : Set (ℕ → Bool)) (k : ℕ) (b : Bool)
    (hE : ∀ ω, ω ∈ E ↔ Function.update ω k (!ω k) ∈ E) :
    coinMeasure (E ∩ {ω | ω k = b}) = (1 / 2 : ℝ≥0∞) * coinMeasure E := by
  classical
  set F : (ℕ → Bool) → (ℕ → Bool) := fun ω => Function.update ω k (!ω k) with hF
  have hFF : ∀ ω, F (F ω) = ω := fun ω => by simp [hF]
  have hFm : Measurable F := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i = k
    · subst h
      simp only [hF, Function.update_self]
      exact (measurable_from_top (f := fun x : Bool => !x)).comp (measurable_pi_apply i)
    · simpa [hF, h] using measurable_pi_apply i
  let e : (ℕ → Bool) ≃ᵐ (ℕ → Bool) :=
    { toFun := F, invFun := F, left_inv := hFF, right_inv := hFF,
      measurable_toFun := hFm, measurable_invFun := hFm }
  have hmp : MeasurePreserving e coinMeasure coinMeasure := ⟨hFm, coinMeasure_map_flip k⟩
  have hk : MeasurableSet {ω : ℕ → Bool | ω k = b} :=
    show MeasurableSet ((fun f : ℕ → Bool => f k) ⁻¹' {b}) from
      (measurable_pi_apply k) (measurableSet_singleton b)
  have hpre : e ⁻¹' (E ∩ {ω | ω k = b}) = E ∩ {ω | ω k = !b} := by
    ext ω
    have : ω ∈ E ↔ F ω ∈ E := hE ω
    have hk' : F ω k = !ω k := by simp [hF]
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
    show F ω ∈ E ∧ F ω k = b ↔ ω ∈ E ∧ ω k = !b
    rw [← this, hk']
    cases b <;> cases h : ω k <;> simp
  have h1 : coinMeasure (E ∩ {ω | ω k = !b}) = coinMeasure (E ∩ {ω | ω k = b}) := by
    rw [← hpre, hmp.measure_preimage_equiv]
  have h2 : E \ {ω | ω k = b} = E ∩ {ω | ω k = !b} := by
    ext ω; cases b <;> cases h : ω k <;> simp [h]
  have h3 := measure_inter_add_sdiff (μ := coinMeasure) E hk
  rw [h2, h1] at h3
  have h4 : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
    rw [one_div]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  rw [← h3, ← two_mul, ← mul_assoc, h4, one_mul]

/-- A set decided by the first `n` coins is measurable. -/
theorem measurableSet_of_prefix (E : Set (ℕ → Bool)) (n : ℕ)
    (hE : ∀ ω ω' : ℕ → Bool, (∀ i < n, ω i = ω' i) → (ω ∈ E ↔ ω' ∈ E)) : MeasurableSet E := by
  let ext : (Fin n → Bool) → (ℕ → Bool) := fun b k => if h : k < n then b ⟨k, h⟩ else false
  have hE' : E = (fun ω (i : Fin n) => ω i) ⁻¹' {b | ext b ∈ E} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact hE _ _ fun i hi => by simp [ext, hi]
  rw [hE']
  exact (Measurable.of_eval fun i => measurable_pi_apply _) (Set.toFinite _).measurableSet

/-- The cylinder of a fixed `n`-coin prefix has measure `(1/2)^n`. A fact about `coinMeasure`
itself (the finite-dimensional marginals of `Measure.infinitePi`), not about reindexing: it is the
case `τ = id` of `coinMeasure_select_prefix`, and the base fact that the derivation below
transports along a selection. -/
theorem coinMeasure_prefix (n : ℕ) (b : Fin n → Bool) :
    coinMeasure {ω | ∀ j : Fin n, ω j = b j} = (1 / 2 : ℝ≥0∞) ^ n := by
  have hset : {ω : ℕ → Bool | ∀ j : Fin n, ω j = b j} = Set.pi (Finset.range n : Finset ℕ)
      (fun i => if h : i < n then {b ⟨i, h⟩} else Set.univ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro h i hi; simp [hi, h ⟨i, hi⟩]
    · intro h j; simpa using h j j.2
  rw [hset, coinMeasure_eq, Measure.infinitePi_pi]
  · rw [Finset.prod_congr rfl (g := fun _ => (1 / 2 : ℝ≥0∞))]
    · simp
    · intro i hi
      simp [Finset.mem_range.1 hi, fairBool_singleton]
  · intro i _
    split_ifs <;> simp

/-- **The single coin-reindexing primitive (optional skipping, map form).** The push-forward of
the fair-coin measure under the selection map `select τ` is again the fair-coin measure: the
selected sub-sequence of a fair coin stream is fair. Every finite-dimensional
(`coinMeasure_select_prefix`) and prefix-integral (`lintegral_select`) resampling fact is derived
from it below, and it is the one lemma that both the program bridge
(`Model.ProbHoare.coinMeasure_coinShift`, the constant-prefix drop) and the machine simulation
(`Model.compile`'s coin bookkeeping, §5 of `docs/design/compile.md`) consume.

Proof plan: both sides are finite measures on `ℕ → Bool`, so they agree as soon as they agree on
the π-system of prefix cylinders. For the cylinder of `b : Fin n → Bool`, induct on `n`: split the
event according to the value `t` of `τ ω n`; for each `t` the event "the first `n` selected coins
are `b₀ … b_{n-1}` and `τ ω n = t`" is decided by the coins before `t` (`Selection.pred`,
`Selection.mono`), so `coinMeasure_inter_coord` at `k = t` halves it. Measurability of `select τ`
comes from `measurableSet_of_prefix` applied to the sets `{ω | τ ω j = t}`.

Note that the statement includes (almost-everywhere) measurability of `select τ`: `Measure.map` of
a non-a.e.-measurable map is `0`, and `coinMeasure ≠ 0` (`aemeasurable_select`). -/
theorem coinMeasure_map_select {τ : (ℕ → Bool) → ℕ → ℕ} (hτ : Selection τ) :
    Measure.map (select τ) coinMeasure = coinMeasure := by
  sorry

instance : IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure; infer_instance

/-- `select τ` is a.e.-measurable: read off `coinMeasure_map_select`. (In Mathlib the
push-forward of a non-a.e.-measurable map is a Dirac mass, and `coinMeasure` is not one: by
`coinMeasure_prefix` the event "coin `0` differs from the Dirac point's" has measure `1/2`.) -/
theorem aemeasurable_select {τ : (ℕ → Bool) → ℕ → ℕ} (hτ : Selection τ) :
    AEMeasurable (select τ) coinMeasure := by
  by_contra h
  have h0 := Measure.map_of_not_aemeasurable_of_ne_zero h (IsProbabilityMeasure.ne_zero _)
  rw [coinMeasure_map_select hτ] at h0
  generalize (Classical.ofNonempty : ℕ → Bool) = x at h0
  set S : Set (ℕ → Bool) := {ω | ∀ j : Fin 1, ω j = !x 0} with hSdef
  have hS : MeasurableSet S :=
    measurableSet_of_prefix _ 1 fun ω ω' h => by
      simp only [hSdef, Set.mem_ofPred_eq]
      exact forall_congr' fun j => by rw [h j j.2]
  have h1 : coinMeasure S = (1 / 2 : ℝ≥0∞) ^ 1 := coinMeasure_prefix 1 fun _ => !x 0
  have hx : x ∉ S := fun hx => by simpa using hx 0
  rw [h0, Measure.dirac_apply' _ hS, Set.indicator_of_notMem hx] at h1
  exact absurd h1.symm (by simp)

/-- A function decided by the first `n` coins is measurable (it factors through the finite type
`Fin n → Bool`). -/
theorem measurable_of_prefix {β : Type*} [MeasurableSpace β] (f : (ℕ → Bool) → β) (n : ℕ)
    (hf : ∀ ω ω' : ℕ → Bool, (∀ i < n, ω i = ω' i) → f ω = f ω') : Measurable f := by
  let ext : (Fin n → Bool) → (ℕ → Bool) := fun b k => if h : k < n then b ⟨k, h⟩ else false
  have hfac : f = (fun b => f (ext b)) ∘ fun ω (i : Fin n) => ω i := by
    funext ω
    exact hf _ _ fun i hi => by simp [ext, hi]
  rw [hfac]
  exact (measurable_of_countable _).comp
    (Measurable.of_eval fun i => measurable_pi_apply _)

/-- **Resampling lemma, prefix form (derived).** The first `n` selected coins are uniform on
`{0,1}^n`: transport `coinMeasure_prefix` along `coinMeasure_map_select`. -/
theorem coinMeasure_select_prefix {τ : (ℕ → Bool) → ℕ → ℕ} (hτ : Selection τ) (n : ℕ)
    (b : Fin n → Bool) :
    coinMeasure {ω | ∀ j : Fin n, select τ ω j = b j} = (1 / 2 : ℝ≥0∞) ^ n := by
  have hS : MeasurableSet {ω : ℕ → Bool | ∀ j : Fin n, ω j = b j} :=
    measurableSet_of_prefix _ n fun ω ω' h => by
      simp only [Set.mem_ofPred_eq]
      exact forall_congr' fun j => by rw [h j j.2]
  have h := Measure.map_apply_of_aemeasurable (aemeasurable_select hτ) hS
  rw [coinMeasure_map_select hτ, coinMeasure_prefix] at h
  exact h.symm

/-- **Resampling lemma, integral form (derived).** A quantity that depends on a bounded prefix of
the coin sequence has the same expectation along the selected coins: change of variables along
`coinMeasure_map_select`. -/
theorem lintegral_select {τ : (ℕ → Bool) → ℕ → ℕ} (hτ : Selection τ)
    (f : (ℕ → Bool) → ℝ≥0∞) (n : ℕ) (hf : ∀ ω ω' : ℕ → Bool, (∀ i < n, ω i = ω' i) → f ω = f ω') :
    ∫⁻ ω, f (select τ ω) ∂coinMeasure = ∫⁻ ω, f ω ∂coinMeasure := by
  have h := lintegral_map' (measurable_of_prefix f n hf).aemeasurable (aemeasurable_select hτ)
  rw [coinMeasure_map_select hτ] at h
  exact h.symm

end IntegerFactorization.Model
