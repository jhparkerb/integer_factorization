import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Counting the orderings of a list (multinomial coefficient)

`card_perms_toFinset`: a list `L` has `|L|! / ∏_a (count a L)!` distinct reorderings (for
Lemma 3.5(1), PDF p. 19: the representations of `n` are the orderings of the multiset of its
primes in `P(y₁)`). This module is not imported by the library root `IntegerFactorization`.
-/

namespace IntegerFactorization

open Equiv Finset Nat

namespace OrderCount

variable {α : Type*} [DecidableEq α] {n : ℕ}

/-- Two tuples with the same fibre sizes differ by a permutation of the indices. -/
theorem exists_perm_of_card_fiber_eq (f g : Fin n → α)
    (h : ∀ a, #{i | g i = a} = #{i | f i = a}) : ∃ σ : Perm (Fin n), g = f ∘ σ := by
  have e : ∀ a, {i // g i = a} ≃ {i // f i = a} := fun a =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]; exact h a)
  refine ⟨(Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f)), ?_⟩
  funext i
  simp only [Function.comp_apply, Equiv.trans_apply]
  exact ((e (g i) ⟨i, rfl⟩).2).symm

/-- The fibre of `σ ↦ f ∘ σ` over `f ∘ σ₀` has `|Stab f|` elements. -/
theorem card_fiber (f : Fin n → α) (σ₀ : Perm (Fin n)) :
    #{σ : Perm (Fin n) | f ∘ σ = f ∘ σ₀} =
      ∏ a ∈ univ.image f, (#{i | f i = a})! := by
  classical
  have h1 := DomMulAct.stabilizer_card' f
  simp only [Fintype.card_subtype] at h1
  rw [← h1]
  refine Finset.card_bij (fun σ _ => σ * σ₀⁻¹) ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    funext i
    have := congrFun hσ (σ₀⁻¹ i)
    simpa using this
  · intro a _ b _ hab; simpa using hab
  · intro τ hτ
    refine ⟨τ * σ₀, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    funext i
    have := congrFun hτ (σ₀ i)
    simpa using this

/-- Number of distinct reorderings of a tuple, times the product of fibre factorials. -/
theorem card_image_perm (f : Fin n → α) :
    (univ.image (fun σ : Perm (Fin n) => f ∘ σ)).card * ∏ a ∈ univ.image f, (#{i | f i = a})! =
      n ! := by
  classical
  have hc : (univ : Finset (Perm (Fin n))).card = n ! := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hc, Finset.card_eq_sum_card_image (fun σ : Perm (Fin n) => f ∘ σ) univ,
    Finset.sum_congr rfl (g := fun _ => ∏ a ∈ univ.image f, (#{i | f i = a})!), Finset.sum_const,
    smul_eq_mul]
  intro g hg
  obtain ⟨σ₀, -, rfl⟩ := Finset.mem_image.1 hg
  rw [← card_fiber f σ₀]

/-- The distinct reorderings of the list `ofFn f` are the `ofFn (f ∘ σ)`. -/
theorem permutations_toFinset_eq (f : Fin n → ℕ) :
    (List.ofFn f).permutations.toFinset = (univ.image (fun σ : Perm (Fin n) => f ∘ σ)).image
      List.ofFn := by
  classical
  ext l
  simp only [List.mem_toFinset, List.mem_permutations, Finset.mem_image, mem_univ, true_and]
  constructor
  · intro hl
    have hn : l.length = n := by rw [hl.length_eq, List.length_ofFn]
    set g : Fin n → ℕ := fun i => l.getD i 0 with hg
    have hgl : List.ofFn g = l := by
      apply List.ext_getElem
      · simp [hn]
      · intro j h1 h2; simp [g, List.getElem?_eq_getElem h2]
    obtain ⟨σ, hσ⟩ := exists_perm_of_card_fiber_eq f g (fun a => by
      rw [← List.count_ofFn, ← List.count_ofFn, hgl]; exact hl.count_eq a)
    exact ⟨f ∘ σ, ⟨σ, rfl⟩, by rw [← hσ, hgl]⟩
  · rintro ⟨-, ⟨σ, rfl⟩, rfl⟩
    exact σ.ofFn_comp_perm f

theorem card_perms_ofFn (f : Fin n → ℕ) :
    (List.ofFn f).permutations.toFinset.card * ∏ a ∈ (List.ofFn f).toFinset,
      ((List.ofFn f).count a)! = n ! := by
  classical
  rw [permutations_toFinset_eq, Finset.card_image_of_injective _ List.ofFn_injective]
  have := card_image_perm f
  convert this using 3
  · ext a; simp [List.mem_ofFn]
  · rw [List.count_ofFn]

/-- **Orderings of a list**: `|L|! = #(distinct reorderings) · ∏_a (count a L)!`. -/
theorem card_perms_toFinset (L : List ℕ) :
    L.permutations.toFinset.card * ∏ a ∈ L.toFinset, (L.count a)! = L.length ! := by
  have := card_perms_ofFn L.get
  rwa [List.ofFn_get] at this

end OrderCount

end IntegerFactorization
