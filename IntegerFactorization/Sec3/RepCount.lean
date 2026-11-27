import IntegerFactorization.Sec3.Weight

/-!
# Representation counts for a prefix of the weight (proof of L3.5(4)(b), PDF p. 23)

The number of `(m₁, p₁, …, p_k) ∈ I(y) × P(y)^k` with product `M` is at most `(k+1)!`
(the argument of `Weight.weight_le`, for an arbitrary number `k` of primes).
-/

namespace IntegerFactorization

namespace Weight

namespace Head

variable {y k n : ℕ}

/-- The representations `n = m₁ p₁ ⋯ p_k` with `m₁ ∈ I(y)`, `pᵢ ∈ P(y)`. -/
def headReps (y k n : ℕ) : Finset (ℕ × (Fin k → ℕ)) :=
  (dyadicInts y ×ˢ Fintype.piFinset (fun _ => dyadicPrimes y)).filter
    (fun x => x.1 * ∏ i, x.2 i = n)

theorem mem_reps {x : ℕ × (Fin k → ℕ)} :
    x ∈ headReps y k n ↔ x.1 ∈ dyadicInts y ∧ (∀ i, x.2 i ∈ dyadicPrimes y) ∧
      x.1 * ∏ i, x.2 i = n := by
  unfold headReps
  rw [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, and_assoc]


/-- The list of factors of a representation. -/
def lst (x : ℕ × (Fin k → ℕ)) : List ℕ := x.1 :: List.ofFn x.2

theorem lst_prod {x : ℕ × (Fin k → ℕ)} (hx : x ∈ headReps y k n) :
    (lst x).prod = n := by
  rw [lst, List.prod_cons, List.prod_ofFn]; exact (mem_reps.1 hx).2.2

theorem lst_injective : Function.Injective (lst (k := k)) := by
  rintro ⟨a, p⟩ ⟨b, q⟩ h
  simp only [lst, List.cons.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1, List.ofFn_injective h2]

theorem lst_length (x : ℕ × (Fin k → ℕ)) : (lst x).length = k + 1 := by
  simp [lst]

/-- `v_r(n) = v_r(m₁)` for primes `r ≤ y/2`. -/
theorem fact_small {x : ℕ × (Fin k → ℕ)} (hx : x ∈ headReps y k n) {r : ℕ}
    (hr : r.Prime) (hry : 2 * r ≤ y) : n.factorization r = x.1.factorization r := by
  obtain ⟨h1, h2, h3⟩ := mem_reps.1 hx
  have hm0 : x.1 ≠ 0 := by have := (mem_ints.1 h1); omega
  have hp0 : ∀ i, x.2 i ≠ 0 := fun i => (mem_primes.1 (h2 i)).1.ne_zero
  rw [← h3, Nat.factorization_mul hm0 (Finset.prod_ne_zero_iff.2 fun i _ => hp0 i),
    Finsupp.add_apply, Nat.factorization_prod (fun i _ => hp0 i)]
  rw [Finset.sum_apply']
  have : ∀ i, (x.2 i).factorization r = 0 := by
    intro i
    obtain ⟨hp, hp2, -⟩ := mem_primes.1 (h2 i)
    rw [hp.factorization, Finsupp.single_apply, if_neg]
    omega
  simp [this]

theorem lst_perm {x x' : ℕ × (Fin k → ℕ)} (hx : x ∈ headReps y k n)
    (hx' : x' ∈ headReps y k n) (hy : 4 ≤ y) : (lst x).Perm (lst x') := by
  obtain ⟨h1, h2, h3⟩ := mem_reps.1 hx
  obtain ⟨h1', h2', h3'⟩ := mem_reps.1 hx'
  have hP : ∀ i, (x.2 i).Prime := fun i => (mem_primes.1 (h2 i)).1
  have hP' : ∀ i, (x'.2 i).Prime := fun i => (mem_primes.1 (h2' i)).1
  have hn0 : n ≠ 0 := by
    rw [← lst_prod hx, lst, List.prod_cons, List.prod_ofFn]
    exact mul_ne_zero (by have := mem_ints.1 h1; omega)
      (Finset.prod_ne_zero_iff.2 fun i _ => (hP i).ne_zero)
  rcases prime_or_small h1 with hm | hm <;> rcases prime_or_small h1' with hm' | hm'
  · -- both prime: both are prime factorizations of `n`
    have e1 := Nat.primeFactorsList_unique (lst_prod hx) (by
      intro p hp; simp only [lst, List.mem_cons, List.mem_ofFn] at hp
      rcases hp with rfl | ⟨i, rfl⟩; exacts [hm, hP i])
    have e2 := Nat.primeFactorsList_unique (lst_prod hx') (by
      intro p hp; simp only [lst, List.mem_cons, List.mem_ofFn] at hp
      rcases hp with rfl | ⟨i, rfl⟩; exacts [hm', hP' i])
    exact e1.trans e2.symm
  · -- `x.1` prime, `x'.1` composite: impossible
    exfalso
    have hm2 : 2 ≤ x'.1 := by have := mem_ints.1 h1'; omega
    obtain ⟨r, hr⟩ := Nat.nonempty_primeFactors.2 hm2
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hr2 := hm' r hr
    have a1 := fact_small hx' hrp hr2
    have a2 := fact_small hx hrp hr2
    have : x'.1.factorization r ≠ 0 :=
      (Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd (by omega)
        (Nat.dvd_of_mem_primeFactors hr) |>.ne'
    rw [hm.factorization, Finsupp.single_apply, if_neg (by have := mem_ints.1 h1; omega)] at a2
    omega
  · exfalso
    have hm2 : 2 ≤ x.1 := by have := mem_ints.1 h1; omega
    obtain ⟨r, hr⟩ := Nat.nonempty_primeFactors.2 hm2
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hr2 := hm r hr
    have a1 := fact_small hx hrp hr2
    have a2 := fact_small hx' hrp hr2
    have : x.1.factorization r ≠ 0 :=
      (Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd (by omega)
        (Nat.dvd_of_mem_primeFactors hr) |>.ne'
    rw [hm'.factorization, Finsupp.single_apply, if_neg (by have := mem_ints.1 h1'; omega)] at a2
    omega
  · -- both composite: `m₁ = m₁'`
    have hm0 : x.1 ≠ 0 := by have := mem_ints.1 h1; omega
    have hm0' : x'.1 ≠ 0 := by have := mem_ints.1 h1'; omega
    have heq : x.1 = x'.1 := by
      apply Nat.eq_of_factorization_eq hm0 hm0'
      intro r
      by_cases hrp : r.Prime
      · by_cases hr2 : 2 * r ≤ y
        · rw [← fact_small hx hrp hr2, ← fact_small hx' hrp hr2]
        · rw [Nat.factorization_eq_zero_of_not_dvd, Nat.factorization_eq_zero_of_not_dvd]
          · intro hd; exact hr2 (hm' r (Nat.mem_primeFactors.2 ⟨hrp, hd, hm0'⟩))
          · intro hd; exact hr2 (hm r (Nat.mem_primeFactors.2 ⟨hrp, hd, hm0⟩))
      · rw [Nat.factorization_eq_zero_of_not_prime _ hrp,
          Nat.factorization_eq_zero_of_not_prime _ hrp]
    have hprod : (List.ofFn x.2).prod = (List.ofFn x'.2).prod := by
      rw [List.prod_ofFn, List.prod_ofFn]
      have : x.1 * ∏ i, x.2 i = x.1 * ∏ i, x'.2 i := by rw [h3, heq, h3']
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have e1 := Nat.primeFactorsList_unique (l := List.ofFn x.2) rfl (by
      intro p hp; rw [List.mem_ofFn] at hp; obtain ⟨i, rfl⟩ := hp; exact hP i)
    have e2 := Nat.primeFactorsList_unique (l := List.ofFn x'.2) rfl (by
      intro p hp; rw [List.mem_ofFn] at hp; obtain ⟨i, rfl⟩ := hp; exact hP' i)
    rw [hprod] at e1
    unfold lst; rw [heq]
    exact (e1.trans e2.symm).cons _

theorem m1_eq_of_not_prime {x x' : ℕ × (Fin k → ℕ)} (hx : x ∈ headReps y k n)
    (hx' : x' ∈ headReps y k n) (hy : 4 ≤ y) (hm : ¬ x.1.Prime) : x'.1 = x.1 := by
  have hperm := lst_perm hx hx' hy
  obtain ⟨h1, h2, h3⟩ := mem_reps.1 hx
  obtain ⟨h1', h2', h3'⟩ := mem_reps.1 hx'
  have hsm := (prime_or_small h1).resolve_left hm
  have hm0 : x.1 ≠ 0 := by have := mem_ints.1 h1; omega
  have hm0' : x'.1 ≠ 0 := by have := mem_ints.1 h1'; omega
  rcases prime_or_small h1' with hp' | hsm'
  · exfalso
    have hm2 : 2 ≤ x.1 := by have := mem_ints.1 h1; omega
    obtain ⟨r, hr⟩ := Nat.nonempty_primeFactors.2 hm2
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hr2 := hsm r hr
    have a1 := fact_small hx hrp hr2
    have a2 := fact_small hx' hrp hr2
    have : x.1.factorization r ≠ 0 :=
      hrp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hr) |>.ne'
    rw [hp'.factorization, Finsupp.single_apply, if_neg (by have := mem_ints.1 h1'; omega)] at a2
    omega
  · apply Nat.eq_of_factorization_eq hm0' hm0
    intro r
    by_cases hrp : r.Prime
    · by_cases hr2 : 2 * r ≤ y
      · rw [← fact_small hx hrp hr2, ← fact_small hx' hrp hr2]
      · rw [Nat.factorization_eq_zero_of_not_dvd, Nat.factorization_eq_zero_of_not_dvd]
        · intro hd; exact hr2 (hsm r (Nat.mem_primeFactors.2 ⟨hrp, hd, hm0⟩))
        · intro hd; exact hr2 (hsm' r (Nat.mem_primeFactors.2 ⟨hrp, hd, hm0'⟩))
    · rw [Nat.factorization_eq_zero_of_not_prime _ hrp,
        Nat.factorization_eq_zero_of_not_prime _ hrp]

theorem headReps_card_le (hy : 4 ≤ y) : (headReps y k n).card ≤ (k + 1).factorial := by
  classical
  rcases (headReps y k n).eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · rw [h]; simp
  set L := lst x0
  calc (headReps y k n).card ≤ L.permutations.toFinset.card := by
        apply Finset.card_le_card_of_injOn lst
        · intro x hx
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_permutations]
          exact lst_perm hx hx0 hy
        · intro a _ b _ h; exact lst_injective h
    _ ≤ L.permutations.length := List.toFinset_card_le _
    _ = (k + 1).factorial := by rw [List.length_permutations, lst_length _]


end Head

end Weight

end IntegerFactorization
