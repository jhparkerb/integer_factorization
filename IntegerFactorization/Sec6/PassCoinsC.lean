module

public import IntegerFactorization.Sec6.PhaseAccC

@[expose] public section

/-!
# The coins of the passes of an overwrite loop are independent (for Step 3's collection)

The proof of Theorem 1.1, Step 3 (PDF p. 47) treats the trials of Step 3 as independent: "View
the `M_cap` independent capped draws `z_1, …, z_{M_cap}` … as pre-sampled", "each trial `m`
succeeds … independently". In the cost model a loop is the overwrite loop `Comp.iterate`
(Capped.lean), whose pass `k` reads the coins `evens (odds^[k] ω)` (each `seqWith` gives the pass
the even coins and the rest of the loop the odd coins). Here:

* `passCoins M ω = (evens (odds^[k] ω))_{k < M}` is measure preserving from the coin measure to the
  product of `M` coin measures (`measurePreserving_passCoins`);
* `out_iterate_runSeq`: the loop's value is the passes run one after another, pass `k` on the
  coins `evens (odds^[k] ω)` (`runSeq`).
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Comp

/-- The coins read by the passes `0, …, M − 1` of an overwrite loop. -/
def passCoins (M : ℕ) (ω : ℕ → Bool) : Fin M → (ℕ → Bool) := fun k => evens (odds^[k] ω)

theorem passCoins_succ (M : ℕ) (ω : ℕ → Bool) :
    passCoins (M + 1) ω = Fin.cons (evens ω) (passCoins M (odds ω)) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · rfl
  · simp only [passCoins, Fin.cons_succ, Fin.val_succ]
    rw [Function.iterate_succ_apply]

theorem measurable_passCoins (M : ℕ) : Measurable (passCoins M) :=
  Measurable.of_eval fun k => measurable_evens.comp (measurable_odds_iterate k)

/-- **The passes' coins are independent fair coin sequences.** -/
theorem measurePreserving_passCoins :
    ∀ M : ℕ, MeasurePreserving (passCoins M) coinMeasure (Measure.pi fun _ : Fin M => coinMeasure)
  | 0 => by
    refine ⟨measurable_passCoins 0, ?_⟩
    rw [Measure.pi_of_empty (fun _ : Fin 0 => coinMeasure) (passCoins 0 fun _ => false)]
    ext s hs
    rw [Measure.map_apply (measurable_passCoins 0) hs, Measure.dirac_apply' _ hs]
    by_cases h : passCoins 0 (fun _ => false) ∈ s
    · have : passCoins 0 ⁻¹' s = Set.univ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        convert h using 1
      rw [this, measure_univ, Set.indicator_of_mem h]; rfl
    · have : passCoins 0 ⁻¹' s = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        convert h using 2
      rw [this, measure_empty, Set.indicator_of_notMem h]
  | M + 1 => by
    have hsplit := measurePreserving_coinSplit
    have hstep : MeasurePreserving (fun ω => (evens ω, passCoins M (odds ω))) coinMeasure
        (coinMeasure.prod (Measure.pi fun _ : Fin M => coinMeasure)) :=
      ((MeasurePreserving.id coinMeasure).prod (measurePreserving_passCoins M)).comp hsplit
    have hcons := (measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) => coinMeasure) 0).symm
    have e : passCoins (M + 1) = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) =>
        ℕ → Bool) 0).symm ∘ fun ω => (evens ω, passCoins M (odds ω)) := by
      funext ω
      rw [passCoins_succ]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [e]
    exact hcons.comp hstep

variable {γ σ : Type} [Sized σ]

/-- The passes run one after another, pass `k` on the coins `cs k`. -/
def runSeq (step : γ → σ → Comp σ) : List γ → σ → (ℕ → ℕ → Bool) → Option σ
  | [], s, _ => some s
  | x :: xs, s, cs => ((step x s).out (cs 0)).bind fun s' => runSeq step xs s' fun k => cs (k + 1)

/-- **The value of an overwrite loop** is its passes run one after another on the coins
`evens (odds^[k] ω)`. -/
theorem out_iterate_runSeq (step : γ → σ → Comp σ) :
    ∀ (xs : List γ) (s : σ) (ω : ℕ → Bool),
      (iterate step xs s).out ω = runSeq step xs s fun k => evens (odds^[k] ω)
  | [], s, ω => rfl
  | x :: xs, s, ω => by
    rw [out_iterate_cons, runSeq]
    congr 1
    funext s'
    rw [out_iterate_runSeq step xs s' (odds ω)]
    simp only [Function.iterate_succ_apply]

end Comp

end IntegerFactorization
