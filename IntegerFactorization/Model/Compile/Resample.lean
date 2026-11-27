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

open MeasureTheory
open scoped ENNReal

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
  sorry

/-- An event that does not depend on coin `k` is independent of it: the coin is `b` on exactly
half of the event. No measurability of `E` is needed (the flip is a measurable equivalence). -/
theorem coinMeasure_inter_coord (E : Set (ℕ → Bool)) (k : ℕ) (b : Bool)
    (hE : ∀ ω, ω ∈ E ↔ Function.update ω k (!ω k) ∈ E) :
    coinMeasure (E ∩ {ω | ω k = b}) = (1 / 2 : ℝ≥0∞) * coinMeasure E := by
  sorry

/-- A set decided by the first `n` coins is measurable. -/
theorem measurableSet_of_prefix (E : Set (ℕ → Bool)) (n : ℕ)
    (hE : ∀ ω ω' : ℕ → Bool, (∀ i < n, ω i = ω' i) → (ω ∈ E ↔ ω' ∈ E)) : MeasurableSet E := by
  sorry

/-- **Resampling lemma (optional skipping), prefix form.** The first `n` selected coins are
uniform on `{0,1}^n`. Induction on `n` (the depth of the coin tree): split the event for `n + 1`
according to the value `t` of `τ ω n`; for each `t` the event "the first `n` selected coins are
`b₀ … b_{n-1}` and `τ ω n = t`" is decided by the coins before `t` (`Selection.pred` and
`Selection.mono`), so `coinMeasure_inter_coord` at `k = t` halves it. -/
theorem coinMeasure_select_prefix {τ : (ℕ → Bool) → ℕ → ℕ} (hτ : Selection τ) (n : ℕ)
    (b : Fin n → Bool) :
    coinMeasure {ω | ∀ j : Fin n, select τ ω j = b j} = (1 / 2 : ℝ≥0∞) ^ n := by
  sorry

/-- **Resampling lemma, integral form.** A quantity that depends on a bounded prefix of the coin
sequence has the same expectation along the selected coins. -/
theorem lintegral_select {τ : (ℕ → Bool) → ℕ → ℕ} (hτ : Selection τ)
    (f : (ℕ → Bool) → ℝ≥0∞) (n : ℕ) (hf : ∀ ω ω' : ℕ → Bool, (∀ i < n, ω i = ω' i) → f ω = f ω') :
    ∫⁻ ω, f (select τ ω) ∂coinMeasure = ∫⁻ ω, f ω ∂coinMeasure := by
  sorry

/-- **The shared coin-reindexing lemma (optional skipping, map form).** The push-forward of the
fair-coin measure under the selection map `select τ` is again the fair-coin measure: the selected
sub-sequence of a fair coin stream is fair. Every finite-dimensional (`select_prefix`) and
prefix-integral (`lintegral_select`) resampling fact is a consequence, and it is *the* lemma that
both the program bridge (`Model.ProbHoare.coinMeasure_coinShift`, the constant-prefix drop) and the
machine simulation (`Model.compile`'s coin bookkeeping, §5 of `docs/design/compile.md`) consume.
Previously `ProbHoare` carried a separate `coinMeasure_coinShift` axiom; it is now derived from
this one, unifying the two obligations into a single measure-theoretic lemma. -/
theorem coinMeasure_map_select {τ : (ℕ → Bool) → ℕ → ℕ} (hτ : Selection τ) :
    Measure.map (select τ) coinMeasure = coinMeasure := by
  sorry

end IntegerFactorization.Model
