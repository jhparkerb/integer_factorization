import IntegerFactorization.Model.RunMeasure

/-!
# Decomposing a probability space by what a first phase did

For a sequential composition `s; t` the coins split into those `s` reads (a prefix of random
length `n`) and the rest, which is a fair stream independent of the prefix. These lemmas package
the resulting decomposition: events `E F n` ("the first phase ended in state `F` after exactly `n`
coins") are decided by the first `n` coins, and the second phase sees the shifted tail.
-/

namespace IntegerFactorization.Model

open MeasureTheory
open scoped ENNReal

variable {δ : Type}

/-- **Measure of a decomposed event.** `E F n` are pairwise disjoint events, `E F n` decided by the
first `n` coins; `G F` measurable events of the tail. Then the event "some `E F n` happens and the
tail after `n` coins is in `G F`" has measure `∑_F (∑_n μ (E F n)) μ (G F)`. -/
theorem measure_decomp [DecidableEq δ] (𝔽 : Finset δ) (E : δ → ℕ → Set (ℕ → Bool))
    (hdec : ∀ F n ω ω', (∀ i < n, ω i = ω' i) → (ω ∈ E F n ↔ ω' ∈ E F n))
    (hdis : ∀ F n F' n', (F ≠ F' ∨ n ≠ n') → Disjoint (E F n) (E F' n'))
    (G : δ → Set (ℕ → Bool)) (hG : ∀ F, MeasurableSet (G F)) :
    coinMeasure (⋃ F ∈ 𝔽, ⋃ n, E F n ∩ coinShift n ⁻¹' G F) =
      ∑ F ∈ 𝔽, (∑' n, coinMeasure (E F n)) * coinMeasure (G F) := by
  have hm : ∀ F n, MeasurableSet (E F n ∩ coinShift n ⁻¹' G F) := fun F n =>
    (measurableSet_of_prefix _ n (hdec F n)).inter ((measurable_coinShift n) (hG F))
  rw [measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun F _ => ?_
    rw [measure_iUnion, ← ENNReal.tsum_mul_right]
    · refine tsum_congr fun n => ?_
      rw [measure_prefix_inter_shift n (E F n) (hdec F n),
        ← Measure.map_apply (measurable_coinShift n) (hG F), coinMeasure_coinShift]
    · intro n n' hnn'
      exact (hdis F n F n' (Or.inr hnn')).mono Set.inter_subset_left Set.inter_subset_left
    · exact hm F
  · intro F _ F' _ hFF'
    refine Set.disjoint_iUnion_left.2 fun n => Set.disjoint_iUnion_right.2 fun n' => ?_
    exact (hdis F n F' n' (Or.inl hFF')).mono Set.inter_subset_left Set.inter_subset_left
  · exact fun F _ => MeasurableSet.iUnion fun n => hm F n

/-- **Integral of a decomposed function.** -/
theorem lintegral_decomp (𝔽 : Finset δ) (E : δ → ℕ → Set (ℕ → Bool))
    (hdec : ∀ F n ω ω', (∀ i < n, ω i = ω' i) → (ω ∈ E F n ↔ ω' ∈ E F n))
    (g : δ → (ℕ → Bool) → ℝ≥0∞) (hg : ∀ F, Measurable (g F)) :
    ∫⁻ ω, ∑ F ∈ 𝔽, ∑' n, (E F n).indicator (fun ω => g F (coinShift n ω)) ω ∂coinMeasure =
      ∑ F ∈ 𝔽, (∑' n, coinMeasure (E F n)) * ∫⁻ ω, g F ω ∂coinMeasure := by
  have hm : ∀ F n, MeasurableSet (E F n) := fun F n => measurableSet_of_prefix _ n (hdec F n)
  have hmeas : ∀ F n, Measurable ((E F n).indicator fun ω => g F (coinShift n ω)) :=
    fun F n => (hg F |>.comp (measurable_coinShift n)).indicator (hm F n)
  rw [lintegral_finsetSum _ fun F _ => Measurable.tsum fun n => hmeas F n]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [lintegral_tsum fun n => (hmeas F n).aemeasurable, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [lintegral_indicator (hm F n), lintegral_prefix_shift n (E F n) (hdec F n) (g F) (hg F)]

/-- Pointwise: at a point in `E F₀ n₀` (disjointness) the decomposed sum has one nonzero term. -/
theorem sum_indicator_eq [DecidableEq δ] (𝔽 : Finset δ) (E : δ → ℕ → Set (ℕ → Bool))
    (hdis : ∀ F n F' n', (F ≠ F' ∨ n ≠ n') → Disjoint (E F n) (E F' n'))
    (g : δ → (ℕ → Bool) → ℝ≥0∞) {ω : ℕ → Bool} {F₀ : δ} (hF₀ : F₀ ∈ 𝔽) {n₀ : ℕ}
    (hω : ω ∈ E F₀ n₀) :
    ∑ F ∈ 𝔽, ∑' n, (E F n).indicator (fun ω => g F (coinShift n ω)) ω =
      g F₀ (coinShift n₀ ω) := by
  rw [Finset.sum_eq_single F₀]
  · rw [tsum_eq_single n₀]
    · simp [Set.indicator_of_mem hω]
    · intro n hn
      exact Set.indicator_of_notMem (fun h => Set.disjoint_left.1 (hdis F₀ n₀ F₀ n (Or.inr
        (Ne.symm hn))) hω h) _
  · intro F _ hF
    refine tsum_eq_zero_iff.2 fun n => Set.indicator_of_notMem (fun h => ?_) _
    exact Set.disjoint_left.1 (hdis F n F₀ n₀ (Or.inl hF)) h hω
  · intro h; exact absurd hF₀ h

end IntegerFactorization.Model
