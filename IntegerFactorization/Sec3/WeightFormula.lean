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

/-! ### Parameters of a representation -/

theorem fact_list (l : List ℕ) (hl : ∀ q ∈ l, q.Prime) (q : ℕ) :
    l.prod.factorization q = l.count q := by
  have h := Nat.primeFactorsList_unique (n := l.prod) rfl hl
  rw [← Nat.primeFactorsList_count_eq, h.count_eq]

theorem prod_ne_zero_of_prime (l : List ℕ) (hl : ∀ q ∈ l, q.Prime) : l.prod ≠ 0 := by
  rw [Ne, List.prod_eq_zero_iff]
  intro h; exact (hl 0 h).ne_zero rfl

/-- `n = a · ∏ l`, `l` a list of primes of `P(y)` and `a` with all primes `≤ y/2`. -/
theorem params_of_factor {a : ℕ} {l : List ℕ} (ha : a ≠ 0) (has : ∀ r ∈ a.primeFactors, 2 * r ≤ y)
    (hl : ∀ q ∈ l, q ∈ dyadicPrimes y) (hn : a * l.prod = n) :
    pPart y n = l.toFinset ∧ ∑ q ∈ pPart y n, n.factorization q = l.length ∧
      offPart y n = a := by
  classical
  have hlp : ∀ q ∈ l, q.Prime ∧ y < 2 * q ∧ q ≤ y := fun q hq => Weight.mem_primes.1 (hl q hq)
  have hQ := prod_ne_zero_of_prime l fun q hq => (hlp q hq).1
  have hn0 : n ≠ 0 := by rw [← hn]; exact mul_ne_zero ha hQ
  have fn : ∀ q, n.factorization q = a.factorization q + l.count q := by
    intro q
    rw [← hn, Nat.factorization_mul ha hQ, Finsupp.add_apply,
      fact_list l (fun q hq => (hlp q hq).1)]
  have hfa : ∀ q, y < 2 * q → a.factorization q = 0 := by
    intro q hq
    rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
    intro h; have := has q h; omega
  have hP : pPart y n = l.toFinset := by
    ext q
    rw [mem_pPart, List.mem_toFinset]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have : 0 < n.factorization q := by
        have hqp := Nat.prime_of_mem_primeFactors h1
        exact hqp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h1)
      rw [fn, hfa q h2, zero_add] at this
      exact List.count_pos_iff.1 this
    · intro hq
      obtain ⟨h1, h2, h3⟩ := hlp q hq
      refine ⟨?_, h2, h3⟩
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, fn, hfa q h2, zero_add]
      exact (List.count_pos_iff.2 hq).ne'
  refine ⟨hP, ?_, ?_⟩
  · rw [hP, ← List.sum_toFinset_count_eq_length]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [fn, hfa q (hlp q (List.mem_toFinset.1 hq)).2.1, zero_add]
  · unfold offPart
    rw [hP]
    have hset : n.primeFactors \ l.toFinset = a.primeFactors := by
      ext q
      simp only [Finset.mem_sdiff, List.mem_toFinset]
      constructor
      · rintro ⟨h1, h2⟩
        have hqp := Nat.prime_of_mem_primeFactors h1
        have : 0 < n.factorization q :=
          hqp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h1)
        rw [fn, List.count_eq_zero_of_not_mem h2, add_zero] at this
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact this.ne'
      · intro h1
        have hqp := Nat.prime_of_mem_primeFactors h1
        refine ⟨Nat.mem_primeFactors.2 ⟨hqp, ?_, hn0⟩, fun hq => ?_⟩
        · rw [← hn]; exact Dvd.dvd.mul_right (Nat.dvd_of_mem_primeFactors h1) _
        · have := has q h1; have := (hlp q hq).2.1; omega
    rw [hset]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self ha]
    unfold Finsupp.prod
    rw [Nat.support_factorization]
    refine Finset.prod_congr rfl fun q hq => ?_
    have : q ∉ l := fun h => by
      have := has q hq; have := (hlp q h).2.1; omega
    rw [fn, List.count_eq_zero_of_not_mem this, add_zero]

/-! ### Assembly -/

theorem offPart_not_prime (hm : y < 2 * offPart y n ∧ offPart y n ≤ y) :
    ¬ (offPart y n).Prime := by
  intro hp
  have hdvd : offPart y n ∣ ∏ q ∈ n.primeFactors \ pPart y n, q ^ n.factorization q := dvd_rfl
  obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
  have h1 : offPart y n ∣ q := hp.dvd_of_dvd_pow hdq
  rw [Finset.mem_sdiff] at hq
  have hqp := Nat.prime_of_mem_primeFactors hq.1
  have : offPart y n = q := (Nat.prime_dvd_prime_iff_eq hp hqp).1 h1
  apply hq.2
  rw [mem_pPart]
  exact ⟨hq.1, by rw [← this]; exact hm.1, by rw [← this]; exact hm.2⟩

theorem wt_eq (hu : 1 ≤ u) (hn : 1 ≤ n) :
    wt y u n = (weight y u n : ℚ) / (4 * u).factorial := by
  unfold wt
  rw [ite_eq_left (by exact_mod_cast hn : (0 : ℤ) < n)]
  simp

theorem weight_formula_aux (hy : 4 ≤ y) (hu : 1 ≤ u) (hn : 1 ≤ n) :
    wt y u n = wtFormula y u n := by
  classical
  have hn0 : n ≠ 0 := by omega
  rw [wt_eq hu hn]
  unfold wtFormula
  simp only
  set c := ∑ p ∈ pPart y n, n.factorization p with hc
  set F : ℚ := ∏ p ∈ pPart y n, ((n.factorization p).factorial : ℚ) with hF
  set m := offPart y n with hm
  have hFpos : (0 : ℚ) < F := Finset.prod_pos fun p _ => by exact_mod_cast Nat.factorial_pos _
  have hLP : ∀ q ∈ Lst y n, q ∈ dyadicPrimes y := by
    intro q hq
    obtain ⟨-, h2, h3⟩ := mem_pPart.1 (mem_Lst.1 hq)
    exact Weight.mem_primes.2 ⟨Nat.prime_of_mem_primeFactors (mem_pPart.1 (mem_Lst.1 hq)).1,
      h2, h3⟩
  have hperm := OrderCount.card_perms_toFinset (Lst y n)
  have hFn : F = ((∏ q ∈ pPart y n, (n.factorization q)! : ℕ) : ℚ) := by
    rw [hF]; push_cast; rfl
  have hperm' : ((Lst y n).permutations.toFinset.card : ℚ) * F = (((Lst y n).length)! : ℕ) := by
    rw [hFn, ← prod_count_Lst]
    exact_mod_cast hperm
  have hlen : (Lst y n).length = c := length_Lst
  have hnm : n = (∏ q ∈ pPart y n, q ^ n.factorization q) * m := n_eq hn0
  have hfac : (4 * u)! = 4 * u * (4 * u - 1)! := by
    conv_lhs => rw [show 4 * u = (4 * u - 1) + 1 by omega]
    rw [Nat.factorial_succ]; congr 1; omega
  by_cases hA : m = 1 ∧ c = 4 * u
  · have hB : ¬ (y < 2 * m ∧ m ≤ y ∧ c + 1 = 4 * u) := fun h => by omega
    rw [ite_eq_left hA, ite_eq_right hB, add_zero]
    have hprodL : (Lst y n).prod = n := by
      rw [hA.1, mul_one] at hnm; rw [prod_Lst]; exact hnm.symm
    have hw := weight_prime hy hu (Lst y n) (by rw [hlen]; exact hA.2) hLP hprodL
    rw [hw]
    rw [hlen, hA.2] at hperm'
    rw [div_eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero _) hFpos.ne']
    linarith
  · by_cases hB : y < 2 * m ∧ m ≤ y ∧ c + 1 = 4 * u
    · rw [ite_eq_right hA, ite_eq_left hB, zero_add]
      have hmI : m ∈ dyadicInts y := Weight.mem_ints.2 ⟨hB.1, hB.2.1⟩
      have hmp : ¬ m.Prime := offPart_not_prime ⟨hB.1, hB.2.1⟩
      have hprodL : m * (Lst y n).prod = n := by rw [prod_Lst, mul_comm]; exact hnm.symm
      have hw := weight_comp hy hu hmI hmp (Lst y n) (by rw [hlen]; omega) hLP hprodL
      rw [hw]
      rw [hlen, show c = 4 * u - 1 by omega] at hperm'
      have hu0 : (4 * (u : ℚ)) ≠ 0 := by positivity
      have hf0 : (((4 * u - 1) ! : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      rw [hfac]
      push_cast
      rw [div_eq_div_iff (mul_ne_zero hu0 hf0) (mul_ne_zero hu0 hFpos.ne')]
      linear_combination (4 * (u : ℚ)) * hperm'
    · rw [ite_eq_right hA, ite_eq_right hB, add_zero]
      have h0 : weight y u n = 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne)
        obtain ⟨h1, h2, h3⟩ := Weight.mem_reps.1 hx
        have hl : ∀ q ∈ List.ofFn x.2, q ∈ dyadicPrimes y := by
          intro q hq; rw [List.mem_ofFn] at hq; obtain ⟨i, rfl⟩ := hq; exact h2 i
        have hlen' : (List.ofFn x.2).length = 4 * u - 1 := List.length_ofFn
        have hn' : x.1 * (List.ofFn x.2).prod = n := by rw [List.prod_ofFn]; exact h3
        have hx0 : x.1 ≠ 0 := by have := Weight.mem_ints.1 h1; omega
        by_cases hp : x.1.Prime
        · have hx1 : x.1 ∈ dyadicPrimes y :=
            Weight.mem_primes.2 ⟨hp, (Weight.mem_ints.1 h1).1, (Weight.mem_ints.1 h1).2⟩
          obtain ⟨-, hc2, hm2⟩ := params_of_factor (n := n) (a := 1) (l := x.1 :: List.ofFn x.2)
            one_ne_zero (by simp) (by
              intro q hq; rcases List.mem_cons.1 hq with rfl | hq
              · exact hx1
              · exact hl q hq) (by simp [hn'.symm])
          have hm2' : m = 1 := hm2
          have hc2' : c = (x.1 :: List.ofFn x.2).length := hc2
          apply hA
          refine ⟨hm2', ?_⟩
          rw [hc2']; simp [hlen']; omega
        · have hs := (Weight.prime_or_small h1).resolve_left hp
          obtain ⟨-, hc2, hm2⟩ := params_of_factor (n := n) (a := x.1)
            (l := List.ofFn x.2) hx0 hs hl hn'
          have hm2' : m = x.1 := hm2
          have hc2' : c = (List.ofFn x.2).length := hc2
          apply hB
          have := Weight.mem_ints.1 h1
          refine ⟨by rw [hm2']; exact this.1, by rw [hm2']; exact this.2, ?_⟩
          rw [hc2', hlen']; omega
      rw [h0]; simp

end WF

end IntegerFactorization
