import IntegerFactorization.Sec3.WeightDefs
import IntegerFactorization.Sec3.WeightCount

/-!
# Closed form of `w̃_{y₁,u₀}(n)` (Lemma 3.5(1), proof, PDF p. 19)

The representations `n = m₁ p₁ ⋯ p_{4u₀−1}` are the orderings of the multiset of primes of `n`
in `P(y₁)` (with `m₁` prime), or of the multiset of the `4u₀ − 1` primes together with
`m₁ = m` (with `m₁` composite). Count: multinomial.
-/

namespace IntegerFactorization

open Finset
open scoped Nat

namespace WF

variable {y u n : ℕ}

theorem mem_pPart {p : ℕ} : p ∈ pPart y n ↔ p ∈ n.primeFactors ∧ y < 2 * p ∧ p ≤ y := by
  unfold pPart; rw [Finset.mem_filter]

theorem n_eq (hn : n ≠ 0) : n = (∏ q ∈ pPart y n, q ^ n.factorization q) * offPart y n := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  unfold Finsupp.prod offPart
  have hsub : pPart y n ⊆ n.primeFactors := Finset.filter_subset _ _
  rw [Nat.support_factorization, ← Finset.prod_sdiff hsub]
  rw [mul_comm]

/-- The list of primes of `n` in `P(y)`, each repeated `v_q(n)` times. -/
noncomputable def Lst (y n : ℕ) : List ℕ :=
  (pPart y n).toList.flatMap fun q => List.replicate (n.factorization q) q

theorem count_Lst (a : ℕ) :
    (Lst y n).count a = if a ∈ pPart y n then n.factorization a else 0 := by
  unfold Lst
  rw [List.count_flatMap]
  simp only [Function.comp_def, List.count_replicate]
  have := Finset.sum_map_toList (pPart y n) (fun x : ℕ => if (x == a) = true then
    n.factorization x else 0)
  rw [this]
  simp [Finset.sum_ite_eq']

theorem length_Lst : (Lst y n).length = ∑ q ∈ pPart y n, n.factorization q := by
  unfold Lst
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  exact Finset.sum_map_toList (pPart y n) (fun x => n.factorization x)

theorem prod_Lst : (Lst y n).prod = ∏ q ∈ pPart y n, q ^ n.factorization q := by
  unfold Lst
  have h : ∀ l : List ℕ, (l.flatMap fun q => List.replicate (n.factorization q) q).prod =
      (l.map fun q => q ^ n.factorization q).prod := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]
  rw [h]
  exact Finset.prod_map_toList (pPart y n) (fun x => x ^ n.factorization x)

theorem mem_Lst {a : ℕ} : a ∈ Lst y n ↔ a ∈ pPart y n := by
  rw [← List.count_pos_iff, count_Lst]
  by_cases h : a ∈ pPart y n
  · rw [ite_eq_left h]
    have := (mem_pPart.1 h).1
    simp only [h, iff_true, Nat.pos_iff_ne_zero]
    exact (Nat.prime_of_mem_primeFactors this).factorization_pos_of_dvd
      (Nat.mem_primeFactors.1 this).2.2 (Nat.dvd_of_mem_primeFactors this) |>.ne'
  · simp [h]

theorem toFinset_Lst : (Lst y n).toFinset = pPart y n := by
  ext a; rw [List.mem_toFinset, mem_Lst]

theorem prod_count_Lst :
    ∏ a ∈ (Lst y n).toFinset, ((Lst y n).count a)! = ∏ q ∈ pPart y n, (n.factorization q)! := by
  rw [toFinset_Lst]
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [count_Lst, ite_eq_left ha]

/-! ### The weight as a number of orderings -/

open Weight in
/-- A reordering `l` of primes of `P(y)` of length `4u₀` with product `n` is `lst x`. -/
theorem mk_rep_prime (hu : 1 ≤ u) (l : List ℕ) (hlen : l.length = 4 * u)
    (hl : ∀ q ∈ l, q ∈ dyadicPrimes y) (hprod : l.prod = n) :
    ∃ x ∈ weightReps y u n, lst x = l := by
  set x : ℕ × (Fin (4 * u - 1) → ℕ) := (l.getD 0 0, fun i => l.getD (i + 1) 0)
  have hxl : lst x = l := list_eq_lst l hlen hu
  have hmem : ∀ q ∈ lst x, q ∈ dyadicPrimes y := by
    intro q hq; rw [hxl] at hq; exact hl q hq
  refine ⟨x, mem_reps.2 ⟨?_, fun i => ?_, ?_⟩, hxl⟩
  · obtain ⟨-, a, b⟩ := mem_primes.1 (hmem x.1 (by simp [lst]))
    exact mem_ints.2 ⟨a, b⟩
  · exact hmem _ (by simp [lst])
  · have : (lst x).prod = n := by rw [hxl, hprod]
    rwa [lst, List.prod_cons, List.prod_ofFn] at this

open Weight in
/-- Case `m₁` prime: the representations are the orderings of `l`. -/
theorem weight_prime (hy : 4 ≤ y) (hu : 1 ≤ u) (L : List ℕ) (hlen : L.length = 4 * u)
    (hL : ∀ q ∈ L, q ∈ dyadicPrimes y) (hprod : L.prod = n) :
    weight y u n = L.permutations.toFinset.card := by
  classical
  obtain ⟨x0, hx0, hx0L⟩ := mk_rep_prime hu L hlen hL hprod
  have hsub : L.permutations.toFinset ⊆ (weightReps y u n).image lst := by
    intro l hl
    rw [List.mem_toFinset, List.mem_permutations] at hl
    obtain ⟨x, hx, hxl⟩ := mk_rep_prime hu l (hl.length_eq.trans hlen)
      (fun q hq => hL q (hl.mem_iff.1 hq)) (by rw [hl.prod_eq, hprod])
    exact Finset.mem_image.2 ⟨x, hx, hxl⟩
  have hsup : (weightReps y u n).image lst ⊆ L.permutations.toFinset := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hl
    rw [List.mem_toFinset, List.mem_permutations, ← hx0L]; exact lst_perm hx hx0 hy
  unfold weight
  rw [← Finset.card_image_of_injective _ lst_injective, Finset.Subset.antisymm hsup hsub]

open Weight in
/-- Case `m₁` composite: the representations are the orderings of the `4u₀ − 1` primes. -/
theorem weight_comp (hy : 4 ≤ y) (hu : 1 ≤ u) {m : ℕ} (hm : m ∈ dyadicInts y)
    (hmp : ¬ m.Prime) (L : List ℕ) (hlen : L.length = 4 * u - 1)
    (hL : ∀ q ∈ L, q ∈ dyadicPrimes y) (hprod : m * L.prod = n) :
    weight y u n = L.permutations.toFinset.card := by
  classical
  have mk : ∀ l : List ℕ, l.length = 4 * u - 1 → (∀ q ∈ l, q ∈ dyadicPrimes y) →
      m * l.prod = n → ∃ x ∈ weightReps y u n, x.1 = m ∧ List.ofFn x.2 = l := by
    intro l hl1 hl2 hl3
    set x : ℕ × (Fin (4 * u - 1) → ℕ) := (m, fun i => l.getD i 0)
    have hxl : List.ofFn x.2 = l := ofFn_getD l hl1
    refine ⟨x, mem_reps.2 ⟨hm, fun i => ?_, ?_⟩, rfl, hxl⟩
    · apply hl2; rw [← hxl]; simp
    · have : (List.ofFn x.2).prod = l.prod := by rw [hxl]
      rw [List.prod_ofFn] at this
      simp only [x]; rw [this, hl3]
  obtain ⟨x0, hx0, hx0m, hx0L⟩ := mk L hlen hL hprod
  set g : ℕ × (Fin (4 * u - 1) → ℕ) → List ℕ := fun x => List.ofFn x.2
  have hinj : Set.InjOn g (weightReps y u n) := by
    intro a ha b hb hab
    have e1 := m1_eq_of_not_prime hx0 ha hy (by rw [hx0m]; exact hmp)
    have e2 := m1_eq_of_not_prime hx0 hb hy (by rw [hx0m]; exact hmp)
    exact Prod.ext (e1.trans e2.symm) (List.ofFn_injective hab)
  have hsup : (weightReps y u n).image g ⊆ L.permutations.toFinset := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hl
    rw [List.mem_toFinset, List.mem_permutations]
    have hp := lst_perm hx hx0 hy
    have e := m1_eq_of_not_prime hx0 hx hy (by rw [hx0m]; exact hmp)
    simp only [lst, e] at hp
    rw [← hx0L]
    exact hp.cons_inv
  have hsub : L.permutations.toFinset ⊆ (weightReps y u n).image g := by
    intro l hl
    rw [List.mem_toFinset, List.mem_permutations] at hl
    obtain ⟨x, hx, -, hxl⟩ := mk l (hl.length_eq.trans hlen)
      (fun q hq => hL q (hl.mem_iff.1 hq)) (by rw [hl.prod_eq, hprod])
    exact Finset.mem_image.2 ⟨x, hx, hxl⟩
  unfold weight
  rw [← Finset.card_image_of_injOn hinj, Finset.Subset.antisymm hsup hsub]

end WF

end IntegerFactorization
