import IntegerFactorization.Model.Prob

/-!
# Weighted-sum identities for `Dist`, in `ℝ≥0∞`

The bridge `LawSpec` (`Model/ProbHoare.lean`) compares measures (valued in `ℝ≥0∞`) with `Dist`
expectations (real-valued atom lists). These lemmas convert an expectation into a list sum of
`ENNReal.ofReal`s and regroup such a sum by the fibres of a map.
-/

namespace IntegerFactorization.Dist

open scoped ENNReal

variable {γ δ : Type}

/-- `ofReal` of an expectation of a nonnegative function is the `ℝ≥0∞`-valued weighted sum. -/
theorem ofReal_expect_eq (d : Dist γ) (hd : ∀ x ∈ d.atoms, 0 ≤ x.1) (g : γ → ℝ)
    (hg : ∀ x ∈ d.atoms, 0 ≤ g x.2) :
    ENNReal.ofReal (d.expect g) =
      (d.atoms.map fun x => ENNReal.ofReal x.1 * ENNReal.ofReal (g x.2)).sum := by
  obtain ⟨L⟩ := d
  simp only [Dist.expect] at hd hg ⊢
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx := hd x (by simp)
    have hgx := hg x (by simp)
    have hL : ∀ y ∈ L, 0 ≤ y.1 := fun y hy => hd y (by simp [hy])
    have hgL : ∀ y ∈ L, 0 ≤ g y.2 := fun y hy => hg y (by simp [hy])
    simp only [List.map_cons, List.sum_cons]
    rw [ENNReal.ofReal_add (mul_nonneg hx hgx)
      (List.sum_nonneg fun z hz => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
        exact mul_nonneg (hL y hy) (hgL y hy)),
      ENNReal.ofReal_mul hx, ih hL hgL]

/-- `ofReal` of the probability of a fibre of the image law. -/
theorem ofReal_prob_map_eq [DecidableEq δ] (d : Dist γ) (hd : ∀ x ∈ d.atoms, 0 ≤ x.1)
    (f : γ → δ) (F : δ) :
    ENNReal.ofReal ((d.map f).prob (fun a => a = F)) =
      (d.atoms.map fun x => if f x.2 = F then ENNReal.ofReal x.1 else 0).sum := by
  classical
  unfold Dist.prob
  rw [expect_map]
  rw [ofReal_expect_eq d hd _ (fun x _ => by simp only [Function.comp]; split_ifs <;> norm_num)]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp]
  split_ifs <;> simp

/-- Regroup a weighted sum by the fibres of `f`, given a finite set `𝔽` containing the image. -/
theorem fiber_sum_eq [DecidableEq δ] (L : List (ℝ × γ)) (f : γ → δ) (𝔽 : Finset δ)
    (c : δ → ℝ≥0∞) (hL : ∀ x ∈ L, f x.2 ∈ 𝔽) :
    ∑ F ∈ 𝔽, (L.map fun x => if f x.2 = F then ENNReal.ofReal x.1 else 0).sum * c F =
      (L.map fun x => ENNReal.ofReal x.1 * c (f x.2)).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    rw [ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))]
    congr 1
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp [hL x (by simp)]

end IntegerFactorization.Dist
