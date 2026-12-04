module

public import IntegerFactorization.Sec6.Binomial
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-!
# The count of hits of `M` independent trials, for trials on a measure space (PDF p. 47)

Proof of Theorem 1.1, Step 3 (PDF p. 47): "the trial indices `m` are independent and each is
accepted with probability at least `p`; with `M_cap ≥ 16 R_tot / p`, Chebyshev's inequality gives
`Pr[fewer than R_tot accepted] < 1/100`". `binomial_tail` (Sec6/Binomial.lean) is this count for
trials on a finite law. Over `Comp`, trial `m` reads fair coins (its tail coins) and its draw `z_m`,
so the trials live on a measure space `X` with law `μ`; here the count is transferred to
`Measure.pi (fun _ : Fin M => μ)` through the hit pattern `(1[x_m ∈ E])_m ∈ Bool^M`, whose law is
the product of Bernoulli(`μ E`) laws.

* `pi_pattern_eq`: the cylinder of a hit pattern has measure `∏_m μ(E or Eᶜ)`;
* `pi_count_ge`: if `μ E ≥ q`, `R ≥ 8` and `16 R ≤ M q`, at least `R` of the `M` trials hit with
  probability `≥ 99/100`.
-/

namespace IntegerFactorization

namespace Phase

open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The cylinder of the hit pattern `y`: trial `i` hits (`x i ∈ E`) exactly when `y i`. -/
def hitCyl (E : Set X) {M : ℕ} (y : Fin M → Bool) : Set (Fin M → X) :=
  Set.univ.pi fun i => if y i then E else Eᶜ

omit [MeasurableSpace X] in
theorem mem_hitCyl {E : Set X} {M : ℕ} {y : Fin M → Bool} {x : Fin M → X} :
    x ∈ hitCyl E y ↔ ∀ i, (x i ∈ E ↔ y i = true) := by
  simp only [hitCyl, Set.mem_pi, Set.mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  cases y i <;> simp

/-- **The law of the hit pattern** (independent trials): the cylinder of `y` has measure
`∏_i (μ E if y i, else μ Eᶜ)`. -/
theorem pi_pattern_eq (μ : Measure X) [IsProbabilityMeasure μ] (E : Set X) (M : ℕ)
    (y : Fin M → Bool) :
    Measure.pi (fun _ : Fin M => μ) (hitCyl E y) = ∏ i, (if y i then μ E else μ Eᶜ) := by
  rw [hitCyl, Measure.pi_pi]
  refine prod_congr rfl fun i _ => ?_
  split_ifs <;> rfl

open Classical in
/-- **Chebyshev for `M` independent trials on a measure space** (PDF p. 47): if each trial hits
with probability `μ E ≥ q`, `R ≥ 8` and `16 R ≤ M q`, then at least `R` trials hit with
probability `≥ 99/100` (`binomial_tail` on the hit pattern). -/
theorem pi_count_ge (μ : Measure X) [IsProbabilityMeasure μ] {E : Set X} (hE : MeasurableSet E)
    (q : ℝ) (hq : q ≤ (μ E).toReal) (M R : ℕ) (hR : 8 ≤ R) (hM : 16 * (R : ℝ) ≤ M * q) :
    ENNReal.ofReal (99 / 100) ≤
      Measure.pi (fun _ : Fin M => μ) {x | R ≤ (univ.filter fun i => x i ∈ E).card} := by
  classical
  set π : Bool → ℝ := fun b => if b then (μ E).toReal else (μ Eᶜ).toReal with hπdef
  have hπ0 : ∀ b, 0 ≤ π b := fun b => by cases b <;> simp [π]
  have hcompl : (μ Eᶜ).toReal = 1 - (μ E).toReal := by
    rw [measure_compl hE (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have hπ1 : ∑ b, π b = 1 := by simp [π, hcompl]
  have hbt := binomial_tail π hπ0 hπ1 (fun b => b = true) q (by simp [π, hq])
    M R hR hM
  set F := univ.filter fun y : Fin M → Bool => R ≤ (univ.filter fun i => y i = true).card
  have hS : {x : Fin M → X | R ≤ (univ.filter fun i => x i ∈ E).card} =
      ⋃ y ∈ F, hitCyl E y := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, F, mem_filter, mem_univ, true_and,
      exists_prop, mem_hitCyl]
    constructor
    · intro h
      exact ⟨fun i => decide (x i ∈ E), by simpa using h, fun i => by simp⟩
    · rintro ⟨y, hy, hxy⟩
      have e : (univ.filter fun i => x i ∈ E) = univ.filter fun i => y i = true := by
        ext i; simp [hxy i]
      rw [e]; exact hy
  have hdisj : Set.PairwiseDisjoint (↑F : Set (Fin M → Bool)) (hitCyl E) := by
    intro y _ y' _ hne
    refine Set.disjoint_left.2 fun x hx hx' => hne (funext fun i => ?_)
    have h1 := mem_hitCyl.1 hx i
    have h2 := mem_hitCyl.1 hx' i
    cases hy : y i <;> cases hy' : y' i <;> simp_all
  have hmeas : ∀ y ∈ F, MeasurableSet (hitCyl E y) := fun y _ =>
    MeasurableSet.univ_pi fun i => by split_ifs; exacts [hE, hE.compl]
  rw [hS, measure_biUnion_finset hdisj hmeas]
  simp only [pi_pattern_eq]
  have hsum : ∑ x : Fin M → Bool, (∏ i, π (x i)) *
      (if R ≤ (univ.filter fun i => x i = true).card then 1 else 0) = ∑ y ∈ F, ∏ i, π (y i) := by
    rw [sum_filter]
    exact sum_congr rfl fun y _ => by split_ifs <;> simp
  rw [hsum] at hbt
  refine (ENNReal.ofReal_le_ofReal hbt).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun y _ => prod_nonneg fun i _ => hπ0 _]
  refine sum_congr rfl fun y _ => ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => hπ0 _]
  refine prod_congr rfl fun i _ => ?_
  simp only [π]
  split_ifs <;> exact ENNReal.ofReal_toReal (measure_ne_top _ _)

end Phase

end IntegerFactorization
