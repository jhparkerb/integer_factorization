module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

/-!
# Binomial tail by Chebyshev (used by Sec6/PiCountC.lean)

Product weights over `Fin M → α` factorize; first and second moments of the number of
coordinates in an event; Chebyshev gives `Pr[#hits ≥ R] ≥ 99/100` when `16R ≤ Mq`, `R ≥ 8`.
-/

open Finset

namespace IntegerFactorization

/-- Factorization of product weights: `∑_x ∏_i f_i(x_i) = ∏_i ∑_a f_i(a)`. -/
theorem sum_prod_pi {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ} (f : Fin M → α → ℝ) :
    ∑ x : Fin M → α, ∏ i, f i (x i) = ∏ i, ∑ a, f i a := by
  rw [Finset.prod_univ_sum]
  simp [Fintype.piFinset_univ]

theorem prod_ite_single {β : Type*} {M : ℕ} (m : Fin M) (g : β → ℝ) (f : Fin M → β → ℝ)
    (y : Fin M → β) :
    ∏ i, (if i = m then g else f i) (y i) = g (y m) * ∏ i ∈ univ.erase m, f i (y i) := by
  rw [← mul_prod_erase univ _ (mem_univ m)]
  simp only [↓reduceIte]
  congr 1
  exact prod_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi)]

theorem sum_P_mul_one {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ} (π g : α → ℝ)
    (hπ1 : ∑ a, π a = 1) (m : Fin M) :
    ∑ x : Fin M → α, (∏ i, π (x i)) * g (x m) = ∑ a, π a * g a := by
  have h : ∀ x : Fin M → α, (∏ i, π (x i)) * g (x m) =
      ∏ i, (if i = m then (fun a => π a * g a) else fun a => π a) (x i) := by
    intro x
    rw [prod_ite_single, ← mul_prod_erase univ (fun i => π (x i)) (mem_univ m)]; ring
  rw [sum_congr rfl fun x _ => h x,
    sum_prod_pi (fun i => if i = m then (fun a => π a * g a) else fun a => π a)]
  rw [← mul_prod_erase univ _ (mem_univ m)]
  simp only [↓reduceIte]
  rw [prod_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi)]]
  simp [hπ1]

theorem sum_P_mul_two {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ} (π g : α → ℝ)
    (hπ1 : ∑ a, π a = 1) (m m' : Fin M) (hmm : m ≠ m') :
    ∑ x : Fin M → α, (∏ i, π (x i)) * (g (x m) * g (x m')) = (∑ a, π a * g a) ^ 2 := by
  set F : Fin M → α → ℝ := fun i => if i = m' then (fun a => π a * g a) else fun a => π a
  have h : ∀ x : Fin M → α, (∏ i, π (x i)) * (g (x m) * g (x m')) =
      ∏ i, (if i = m then (fun a => π a * g a) else F i) (x i) := by
    intro x
    rw [prod_ite_single]
    have hm' : m' ∈ univ.erase m := mem_erase.2 ⟨hmm.symm, mem_univ _⟩
    rw [← mul_prod_erase (univ.erase m) (fun i => F i (x i)) hm',
      ← mul_prod_erase univ (fun i => π (x i)) (mem_univ m),
      ← mul_prod_erase (univ.erase m) (fun i => π (x i)) hm']
    have hrest : ∏ i ∈ (univ.erase m).erase m', F i (x i) =
        ∏ i ∈ (univ.erase m).erase m', π (x i) :=
      prod_congr rfl fun i hi => by simp only [F, ite_eq_right (ne_of_mem_erase hi)]
    rw [hrest]; simp only [F, ↓reduceIte]; ring
  rw [sum_congr rfl fun x _ => h x, sum_prod_pi]
  rw [← mul_prod_erase univ _ (mem_univ m)]
  have hm' : m' ∈ univ.erase m := mem_erase.2 ⟨hmm.symm, mem_univ _⟩
  rw [← mul_prod_erase (univ.erase m) _ hm']
  simp only [F, ↓reduceIte, ite_eq_right hmm.symm]
  rw [prod_congr rfl fun i hi => by
    rw [ite_eq_right (ne_of_mem_erase (mem_of_mem_erase hi)), ite_eq_right (ne_of_mem_erase hi)]]
  simp [hπ1]; ring

/-- **Binomial tail by Chebyshev**: `M` independent draws from `π`, each in `E` with probability
`≥ q`, `16R ≤ Mq`, `R ≥ 8`: at least `R` of them land in `E` with probability `≥ 99/100`. -/
theorem binomial_tail {α : Type*} [Fintype α] [DecidableEq α] (π : α → ℝ) (hπ0 : ∀ a, 0 ≤ π a)
    (hπ1 : ∑ a, π a = 1) (E : α → Prop) [DecidablePred E] (q : ℝ)
    (hq : q ≤ ∑ a, if E a then π a else 0) (M R : ℕ) (hR : 8 ≤ R) (hM : 16 * (R : ℝ) ≤ M * q) :
    (99 / 100 : ℝ) ≤ ∑ x : Fin M → α, (∏ i, π (x i)) *
      (if R ≤ (univ.filter fun i => E (x i)).card then 1 else 0) := by
  set ind : α → ℝ := fun a => if E a then 1 else 0 with hind
  set s := ∑ a, π a * ind a with hs
  have hs' : s = ∑ a, if E a then π a else 0 := by
    rw [hs]; exact sum_congr rfl fun a _ => by simp only [hind]; split_ifs <;> ring
  rw [← hs'] at hq
  set P : (Fin M → α) → ℝ := fun x => ∏ i, π (x i) with hP
  set X : (Fin M → α) → ℝ := fun x => ∑ i, ind (x i) with hX
  have hP0 : ∀ x, 0 ≤ P x := fun x => prod_nonneg fun i _ => hπ0 _
  have hcard : ∀ x : Fin M → α, ((univ.filter fun i => E (x i)).card : ℝ) = X x := by
    intro x; rw [card_filter]; push_cast; rfl
  have hind2 : ∀ a, ind a * ind a = ind a := fun a => by simp only [hind]; split_ifs <;> ring
  -- moments
  have hM0 : 0 < M := by
    by_contra h; push Not at h; interval_cases M
    have : (8 : ℝ) ≤ R := by exact_mod_cast hR
    simp at hM; linarith
  have hsum1 : ∑ x, P x = 1 := by
    have := sum_P_mul_one (M := M) π (fun _ => 1) hπ1 ⟨0, hM0⟩
    simpa [hπ1] using this
  have hEX : ∑ x, P x * X x = M * s := by
    simp only [hX, mul_sum]
    rw [sum_comm]
    simp only [hP]
    rw [sum_congr rfl fun i _ => sum_P_mul_one π ind hπ1 i]
    simp [hs]
  have hEX2 : ∑ x, P x * X x ^ 2 = M * s + M * (M - 1) * s ^ 2 := by
    have e : ∀ x, P x * X x ^ 2 = ∑ i, ∑ j, P x * (ind (x i) * ind (x j)) := by
      intro x; simp only [hX, sq, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul, mul_sum]; exact sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [sum_comm]
    rw [sum_congr rfl fun i _ => sum_comm]
    have hij : ∀ i j : Fin M, ∑ x, P x * (ind (x i) * ind (x j)) =
        s ^ 2 + if i = j then s - s ^ 2 else 0 := by
      intro i j
      by_cases h : i = j
      · subst h; simp only [hind2, ↓reduceIte, hP]
        rw [sum_P_mul_one π ind hπ1 i]; ring
      · simp only [h, ↓reduceIte, hP]
        rw [sum_P_mul_two π ind hπ1 i j h]; ring
    simp only [hij, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hvar : ∑ x, P x * (X x - M * s) ^ 2 ≤ M * s := by
    have e : ∀ x, P x * (X x - M * s) ^ 2 =
        P x * X x ^ 2 - 2 * (M * s) * (P x * X x) + (M * s) ^ 2 * P x := fun x => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hEX2, hEX, hsum1]
    have hs0 : 0 ≤ s := sum_nonneg fun a _ =>
        mul_nonneg (hπ0 a) (by simp only [hind]; split_ifs <;> norm_num)
    nlinarith [sq_nonneg s, (show (0 : ℝ) ≤ M by positivity)]
  -- Chebyshev
  set μ := (M : ℝ) * s with hμ
  have hR8 : (8 : ℝ) ≤ R := by exact_mod_cast hR
  have hμR : 16 * (R : ℝ) ≤ μ := by
    have : (M : ℝ) * q ≤ M * s := mul_le_mul_of_nonneg_left hq (by positivity)
    linarith
  have hμpos : 0 < μ - R := by linarith
  have hpt : ∀ x, P x * (if (R : ℝ) ≤ X x then 0 else 1) ≤ P x * (X x - μ) ^ 2 / (μ - R) ^ 2 := by
    intro x
    split_ifs with h
    · rw [mul_zero]; exact div_nonneg (mul_nonneg (hP0 x) (sq_nonneg _)) (sq_nonneg _)
    · push Not at h
      rw [mul_one, mul_div_assoc]
      refine le_mul_of_one_le_right (hP0 x) ?_
      rw [one_le_div (by positivity)]
      nlinarith
  have hbad : ∑ x, P x * (if (R : ℝ) ≤ X x then 0 else 1) ≤ μ / (μ - R) ^ 2 := by
    calc _ ≤ ∑ x, P x * (X x - μ) ^ 2 / (μ - R) ^ 2 := sum_le_sum fun x _ => hpt x
      _ = (∑ x, P x * (X x - μ) ^ 2) / (μ - R) ^ 2 := by rw [sum_div]
      _ ≤ μ / (μ - R) ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
  have hnum : μ / (μ - R) ^ 2 ≤ 1 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsplit : ∀ x, P x * (if R ≤ (univ.filter fun i => E (x i)).card then (1 : ℝ) else 0) =
      P x - P x * (if (R : ℝ) ≤ X x then 0 else 1) := by
    intro x
    rw [← hcard x]
    by_cases h : R ≤ (univ.filter fun i => E (x i)).card
    · have h' : (R : ℝ) ≤ ((univ.filter fun i => E (x i)).card : ℝ) := by exact_mod_cast h
      simp [h, h']
    · have h' : ¬ (R : ℝ) ≤ ((univ.filter fun i => E (x i)).card : ℝ) := by exact_mod_cast h
      simp [h, h']
  simp only [hP] at hsplit hsum1
  rw [sum_congr rfl fun x _ => hsplit x, sum_sub_distrib, hsum1]
  linarith

end IntegerFactorization
