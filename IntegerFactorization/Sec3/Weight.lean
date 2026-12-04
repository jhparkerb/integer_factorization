module

public import Mathlib.Data.Nat.Squarefree
public import IntegerFactorization.Params

@[expose] public section

/-!
# Definition 3.4 — single-integer hybrid smooth weight; Lemma 3.5(1) (PDF pp. 18–19)

Items D3.4 and L3.5(1). The computability half of L3.5(1) is the computation `Primitives.wtC`
(Sec6/WeightComp.lean), from the closed form of Sec3/WeightMultinomial.lean. -/

namespace IntegerFactorization

open Real

/-- `I(y₁) = (y₁/2, y₁] ∩ ℤ`. -/
def dyadicInts (y₁ : ℕ) : Finset ℕ := Finset.Ioc (y₁ / 2) y₁

/-- `P(y₁) = {p prime : y₁/2 < p ≤ y₁}`. -/
def dyadicPrimes (y₁ : ℕ) : Finset ℕ := (dyadicInts y₁).filter Nat.Prime

/-- The representations `n = m₁ p₁ ⋯ p_{4u₀−1}` with `m₁ ∈ I(y₁)`, `pᵢ ∈ P(y₁)`. -/
def weightReps (y₁ u₀ n : ℕ) : Finset (ℕ × (Fin (4 * u₀ - 1) → ℕ)) :=
  (dyadicInts y₁ ×ˢ Fintype.piFinset (fun _ => dyadicPrimes y₁)).filter
    (fun x => x.1 * ∏ i, x.2 i = n)

/-- `w_{y₁,u₀}(n) = (c₀ ∗ c₁ ∗ c₁ ∗ c₁)(n)`, the number of representations. -/
def weight (y₁ u₀ n : ℕ) : ℕ := (weightReps y₁ u₀ n).card

/-- `w̃_{y₁,u₀}(n) = w_{y₁,u₀}(n)/(4u₀)!` on `ℤ`, and `0` for `n ≤ 0`. -/
def wt (y₁ u₀ : ℕ) (n : ℤ) : ℚ :=
  if 0 < n then (weight y₁ u₀ n.toNat : ℚ) / (4 * u₀).factorial else 0

/-- `n` is `y`-smooth (`P⁺(|n|) ≤ y`). -/
def IsSmooth (y : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ≤ y

/-! ### Counting representations (proof of L3.5(1)) -/

namespace Weight

variable {y u₀ n : ℕ}

theorem mem_reps {x : ℕ × (Fin (4 * u₀ - 1) → ℕ)} :
    x ∈ weightReps y u₀ n ↔ x.1 ∈ dyadicInts y ∧ (∀ i, x.2 i ∈ dyadicPrimes y) ∧
      x.1 * ∏ i, x.2 i = n := by
  unfold weightReps
  rw [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, and_assoc]

theorem mem_ints {m : ℕ} : m ∈ dyadicInts y ↔ y < 2 * m ∧ m ≤ y := by
  unfold dyadicInts; rw [Finset.mem_Ioc]; omega

theorem mem_primes {p : ℕ} : p ∈ dyadicPrimes y ↔ p.Prime ∧ y < 2 * p ∧ p ≤ y := by
  unfold dyadicPrimes; rw [Finset.mem_filter, mem_ints]; tauto

/-- An element of `I(y)` is prime, or all its prime factors are `≤ y/2`. -/
theorem prime_or_small {m : ℕ} (hm : m ∈ dyadicInts y) :
    m.Prime ∨ ∀ r ∈ m.primeFactors, 2 * r ≤ y := by
  rw [mem_ints] at hm
  by_cases h : ∀ r ∈ m.primeFactors, 2 * r ≤ y
  · exact Or.inr h
  · push Not at h
    obtain ⟨r, hr, hr2⟩ := h
    left
    have hrp := Nat.prime_of_mem_primeFactors hr
    obtain ⟨k, hk⟩ := Nat.dvd_of_mem_primeFactors hr
    have hk1 : k = 1 := by
      rcases k with _ | _ | k
      · omega
      · rfl
      · exfalso; rw [hk] at hm; nlinarith
    rw [hk, hk1, mul_one]; exact hrp

/-! ### Representations by a prefix of `k` primes (the argument of `weight_le`, any `k`) -/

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
    (_hr : r.Prime) (hry : 2 * r ≤ y) : n.factorization r = x.1.factorization r := by
  obtain ⟨h1, h2, h3⟩ := mem_reps.1 hx
  have hm0 : x.1 ≠ 0 := by have := (mem_ints.1 h1); omega
  have hp0 : ∀ i, x.2 i ≠ 0 := fun i => (mem_primes.1 (h2 i)).1.ne_zero
  rw [← h3, Nat.factorization_mul hm0 (Finset.prod_ne_zero_iff.2 fun i _ => hp0 i),
    Finsupp.add_apply, Nat.factorization_prod (fun i _ => hp0 i)]
  rw [Finset.sum_apply']
  have : ∀ i, (x.2 i).factorization r = 0 := by
    intro i
    obtain ⟨hp, hp2, -⟩ := mem_primes.1 (h2 i)
    rw [hp.factorization, Finsupp.single_apply, ite_eq_right]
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
    rw [hm.factorization, Finsupp.single_apply,
      ite_eq_right (by have := mem_ints.1 h1; omega)] at a2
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
    rw [hm'.factorization, Finsupp.single_apply,
      ite_eq_right (by have := mem_ints.1 h1'; omega)] at a2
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
    rw [hp'.factorization, Finsupp.single_apply,
      ite_eq_right (by have := mem_ints.1 h1'; omega)] at a2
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

/-- The list of factors of a representation. -/
def lst (x : ℕ × (Fin (4 * u₀ - 1) → ℕ)) : List ℕ := x.1 :: List.ofFn x.2

theorem lst_prod {x : ℕ × (Fin (4 * u₀ - 1) → ℕ)} (hx : x ∈ weightReps y u₀ n) :
    (lst x).prod = n := by
  rw [lst, List.prod_cons, List.prod_ofFn]; exact (mem_reps.1 hx).2.2

theorem lst_injective : Function.Injective (lst (u₀ := u₀)) := by
  rintro ⟨a, p⟩ ⟨b, q⟩ h
  simp only [lst, List.cons.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1, List.ofFn_injective h2]

theorem lst_length (x : ℕ × (Fin (4 * u₀ - 1) → ℕ)) (hu : 1 ≤ u₀) :
    (lst x).length = 4 * u₀ := by
  simp [lst]; omega

theorem lst_perm {x x' : ℕ × (Fin (4 * u₀ - 1) → ℕ)} (hx : x ∈ weightReps y u₀ n)
    (hx' : x' ∈ weightReps y u₀ n) (hy : 4 ≤ y) : (lst x).Perm (lst x') :=
  Head.lst_perm hx hx' hy

theorem m1_eq_of_not_prime {x x' : ℕ × (Fin (4 * u₀ - 1) → ℕ)} (hx : x ∈ weightReps y u₀ n)
    (hx' : x' ∈ weightReps y u₀ n) (hy : 4 ≤ y) (hm : ¬ x.1.Prime) : x'.1 = x.1 :=
  Head.m1_eq_of_not_prime hx hx' hy hm

theorem weight_le (hy : 4 ≤ y) (hu : 1 ≤ u₀) : weight y u₀ n ≤ (4 * u₀).factorial := by
  have h := Head.headReps_card_le (y := y) (k := 4 * u₀ - 1) (n := n) hy
  rwa [show 4 * u₀ - 1 + 1 = 4 * u₀ by omega] at h

/-- A list of length `k + 1` is `a :: ofFn p`. -/
theorem list_eq_lst (l : List ℕ) (hl : l.length = 4 * u₀) (hu : 1 ≤ u₀) :
    lst ((l.getD 0 0, fun i : Fin (4 * u₀ - 1) => l.getD (i + 1) 0) :
      ℕ × (Fin (4 * u₀ - 1) → ℕ)) = l := by
  apply List.ext_getElem
  · simp [lst]; omega
  · intro j h1 h2
    rcases j with _ | j
    · simp [lst, List.getElem?_eq_getElem h2]
    · simp [lst, List.getElem?_eq_getElem h2]

theorem ofFn_getD (l : List ℕ) (hl : l.length = 4 * u₀ - 1) :
    List.ofFn (fun i : Fin (4 * u₀ - 1) => l.getD i 0) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro j h1 h2; simp [List.getElem?_eq_getElem h2]

/-- If a representation `x0` has `m₁` prime, the factor lists `m₁ :: (p₁, …)` of the
representations are exactly the permutations of `lst x0` (proof of L3.5(1), PDF p. 19: "if
`M_sm = 1`, then `m₁ > y₁/2 > 1` forces `m₁ ∈ P(y₁)`"). -/
theorem weight_eq_card_perms_of_prime (hy : 4 ≤ y) (hu : 1 ≤ u₀)
    {x0 : ℕ × (Fin (4 * u₀ - 1) → ℕ)} (hx0 : x0 ∈ weightReps y u₀ n) (hm : x0.1.Prime) :
    weight y u₀ n = (lst x0).permutations.toFinset.card := by
  obtain ⟨h1, h2, -⟩ := mem_reps.1 hx0
  have hLP : ∀ q ∈ lst x0, q ∈ dyadicPrimes y := by
    intro q hq; simp only [lst, List.mem_cons, List.mem_ofFn] at hq
    rcases hq with rfl | ⟨i, rfl⟩
    · exact mem_primes.2 ⟨hm, (mem_ints.1 h1).1, (mem_ints.1 h1).2⟩
    · exact h2 i
  have hsub : (lst x0).permutations.toFinset ⊆ (weightReps y u₀ n).image lst := by
    intro l hl
    rw [List.mem_toFinset, List.mem_permutations] at hl
    have hlen : l.length = 4 * u₀ := hl.length_eq.trans (lst_length x0 hu)
    set x : ℕ × (Fin (4 * u₀ - 1) → ℕ) := (l.getD 0 0, fun i => l.getD (i + 1) 0)
    have hxl : lst x = l := list_eq_lst l hlen hu
    have hmemL : ∀ q ∈ lst x, q ∈ dyadicPrimes y := by
      intro q hq; rw [hxl] at hq; exact hLP q (hl.mem_iff.1 hq)
    refine Finset.mem_image.2 ⟨x, mem_reps.2 ⟨?_, fun i => ?_, ?_⟩, hxl⟩
    · obtain ⟨-, a, b⟩ := mem_primes.1 (hmemL x.1 (by simp [lst]))
      exact mem_ints.2 ⟨a, b⟩
    · exact hmemL _ (by simp [lst])
    · have : (lst x).prod = n := by rw [hxl, hl.prod_eq, lst_prod hx0]
      rwa [lst, List.prod_cons, List.prod_ofFn] at this
  have hsup : (weightReps y u₀ n).image lst ⊆ (lst x0).permutations.toFinset := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hl
    rw [List.mem_toFinset, List.mem_permutations]; exact lst_perm hx hx0 hy
  unfold weight
  rw [← Finset.card_image_of_injective _ lst_injective, Finset.Subset.antisymm hsup hsub]

/-- If a representation `x0` has `m₁` not prime, every representation has the same `m₁`, and
their lists `(p₁, …, p_{4u₀−1})` are exactly the permutations of `x0`'s (proof of L3.5(1),
PDF p. 19: "if `M_sm > 1`, then `m₁ = M_sm` uniquely"). -/
theorem weight_eq_card_perms_of_not_prime (hy : 4 ≤ y)
    {x0 : ℕ × (Fin (4 * u₀ - 1) → ℕ)} (hx0 : x0 ∈ weightReps y u₀ n) (hm : ¬ x0.1.Prime) :
    weight y u₀ n = (List.ofFn x0.2).permutations.toFinset.card := by
  obtain ⟨h1, h2, h3⟩ := mem_reps.1 hx0
  set L := List.ofFn x0.2
  have hLP : ∀ q ∈ L, q ∈ dyadicPrimes y := by
    intro q hq; rw [List.mem_ofFn] at hq; obtain ⟨i, rfl⟩ := hq; exact h2 i
  set g : ℕ × (Fin (4 * u₀ - 1) → ℕ) → List ℕ := fun x => List.ofFn x.2
  have hinj : Set.InjOn g (weightReps y u₀ n) := by
    intro a ha b hb hab
    have e1 := m1_eq_of_not_prime hx0 ha hy hm
    have e2 := m1_eq_of_not_prime hx0 hb hy hm
    exact Prod.ext (e1.trans e2.symm) (List.ofFn_injective hab)
  have hsup : (weightReps y u₀ n).image g ⊆ L.permutations.toFinset := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hl
    rw [List.mem_toFinset, List.mem_permutations]
    have hp := lst_perm hx hx0 hy
    have e := m1_eq_of_not_prime hx0 hx hy hm
    simp only [lst, e] at hp
    exact hp.cons_inv
  have hsub : L.permutations.toFinset ⊆ (weightReps y u₀ n).image g := by
    intro l hl
    rw [List.mem_toFinset, List.mem_permutations] at hl
    have hlen : l.length = 4 * u₀ - 1 := by rw [hl.length_eq]; simp [L]
    set x : ℕ × (Fin (4 * u₀ - 1) → ℕ) := (x0.1, fun i => l.getD i 0)
    have hxl : g x = l := ofFn_getD l hlen
    refine Finset.mem_image.2 ⟨x, mem_reps.2 ⟨h1, fun i => ?_, ?_⟩, hxl⟩
    · apply hLP; rw [← hl.mem_iff, ← hxl]; simp [g]
    · have : (g x).prod = L.prod := by rw [hxl, hl.prod_eq]
      simp only [g, List.prod_ofFn] at this
      simp only [x]; rw [this, ← h3, List.prod_ofFn]
  unfold weight
  rw [← Finset.card_image_of_injOn hinj, Finset.Subset.antisymm hsup hsub]

theorem wt_values (hy : 4 ≤ y) (hu : 1 ≤ u₀) (hR : (weightReps y u₀ n).Nonempty)
    (hsq : ∀ q ∈ dyadicPrimes y, n.factorization q ≤ 1) :
    weight y u₀ n = (4 * u₀).factorial ∨ weight y u₀ n = (4 * u₀ - 1).factorial := by
  obtain ⟨x0, hx0⟩ := hR
  obtain ⟨h1, h2, h3⟩ := mem_reps.1 hx0
  have hP : ∀ i, x0.2 i ∈ dyadicPrimes y := h2
  have hn0 : n ≠ 0 := by
    rw [← h3]
    exact mul_ne_zero (by have := mem_ints.1 h1; omega)
      (Finset.prod_ne_zero_iff.2 fun i _ => (mem_primes.1 (h2 i)).1.ne_zero)
  by_cases hm : x0.1.Prime
  · -- case A: weight = (4u₀)!
    left
    rw [weight_eq_card_perms_of_prime hy hu hx0 hm]
    set L := lst x0
    have hLP : ∀ q ∈ L, q ∈ dyadicPrimes y := by
      intro q hq; simp only [L, lst, List.mem_cons, List.mem_ofFn] at hq
      rcases hq with rfl | ⟨i, rfl⟩
      · exact mem_primes.2 ⟨hm, (mem_ints.1 h1).1, (mem_ints.1 h1).2⟩
      · exact hP i
    have hLf := Nat.primeFactorsList_unique (lst_prod hx0) (fun q hq => (mem_primes.1 (hLP q hq)).1)
    have hnd : L.Nodup := by
      refine hLf.nodup_iff.2 ((Nat.squarefree_iff_nodup_primeFactorsList hn0).1 ?_)
      rw [Nat.squarefree_iff_factorization_le_one hn0]
      intro q
      by_cases hqp : q.Prime
      · by_cases hq : q ∈ dyadicPrimes y
        · exact hsq q hq
        · rw [Nat.factorization_eq_zero_of_not_dvd]; · omega
          intro hd
          exact hq (hLP q (hLf.mem_iff.2 ((Nat.mem_primeFactorsList hn0).2 ⟨hqp, hd⟩)))
      · rw [Nat.factorization_eq_zero_of_not_prime n hqp]; omega
    rw [List.toFinset_card_of_nodup (List.nodup_permutations _ hnd), List.length_permutations,
      lst_length _ hu]
  · -- case B: weight = (4u₀ − 1)!
    right
    rw [weight_eq_card_perms_of_not_prime hy hx0 hm]
    set L := List.ofFn x0.2
    have hLP : ∀ q ∈ L, q ∈ dyadicPrimes y := by
      intro q hq; rw [List.mem_ofFn] at hq; obtain ⟨i, rfl⟩ := hq; exact hP i
    have hLf := Nat.primeFactorsList_unique (l := L) rfl (fun q hq => (mem_primes.1 (hLP q hq)).1)
    have hQ0 : L.prod ≠ 0 := by
      rw [List.prod_ofFn]; exact Finset.prod_ne_zero_iff.2 fun i _ =>
          (mem_primes.1 (h2 i)).1.ne_zero
    have hQn : L.prod ∣ n := ⟨x0.1, by rw [List.prod_ofFn, ← h3, mul_comm]⟩
    have hnd : L.Nodup := by
      refine hLf.nodup_iff.2 ((Nat.squarefree_iff_nodup_primeFactorsList hQ0).1 ?_)
      rw [Nat.squarefree_iff_factorization_le_one hQ0]
      intro q
      by_cases hqp : q.Prime
      · by_cases hq : q ∈ dyadicPrimes y
        · exact ((Nat.factorization_le_iff_dvd hQ0 hn0).2 hQn q).trans (hsq q hq)
        · rw [Nat.factorization_eq_zero_of_not_dvd]; · omega
          intro hd
          exact hq (hLP q (hLf.mem_iff.2 ((Nat.mem_primeFactorsList hQ0).2 ⟨hqp, hd⟩)))
      · rw [Nat.factorization_eq_zero_of_not_prime _ hqp]; omega
    rw [List.toFinset_card_of_nodup (List.nodup_permutations _ hnd), List.length_permutations]
    simp [L]

end Weight

/-- **Lemma 3.5(1)** (PDF p. 18), support, range and evaluation of `w̃ = w̃_{y₁,u₀}`, for all
`y₁ ≥ 2^100` and `u₀ ≥ 10`: every `n` with `w̃(n) > 0` is `y₁`-smooth, lies in
`((y₁/2)^{4u₀}, y₁^{4u₀}]`, and has `w̃(n) ∈ (0, 1] ∩ ℚ` with denominator dividing `(4u₀)!`; if
moreover `v_q(n) ≤ 1` for every `q ∈ P(y₁)`, then `w̃(n) ∈ {1/(4u₀), 1}`. The clause "given the
complete prime factorization of `n ∈ [1, N]`, `w̃(n)` is deterministically computable in
`(ln N)^{O(1)}` bit operations and space" is the computation `Primitives.wtC` of its proof
(Sec6/WeightComp.lean): it returns `w̃(n)` from the factorization (`wtFrac_facList`,
`out_wtC_facList`) in time `≤ (3E+3) C W²` and space `≤ 7(W+1) + C W`, `W = E² + E + 2`, for
`n < 2^E` (`detB_wtC`). -/
theorem lemma_3_5_1 (y₁ u₀ n : ℕ) (hy : 2 ^ 100 ≤ y₁) (hu : 10 ≤ u₀)
    (hn : 0 < wt y₁ u₀ n) :
    IsSmooth y₁ n ∧ ((y₁ : ℚ) / 2) ^ (4 * u₀) < n ∧ n ≤ y₁ ^ (4 * u₀) ∧ wt y₁ u₀ n ≤ 1 ∧
      (∃ k : ℕ, wt y₁ u₀ n * (4 * u₀).factorial = k) ∧
      ((∀ q ∈ dyadicPrimes y₁, n.factorization q ≤ 1) →
        wt y₁ u₀ n = 1 / (4 * u₀) ∨ wt y₁ u₀ n = 1) := by
  have hy4 : 4 ≤ y₁ := le_trans (by norm_num) hy
  have hu1 : 1 ≤ u₀ := by omega
  unfold wt at hn ⊢
  have hn0 : (0 : ℤ) < n := by
    by_contra h; rw [ite_eq_right h] at hn; exact lt_irrefl _ hn
  rw [ite_eq_left hn0] at hn ⊢
  simp only [Int.toNat_natCast] at hn ⊢
  have hF : (0 : ℚ) < (4 * u₀).factorial := by exact_mod_cast Nat.factorial_pos _
  have hw : 0 < weight y₁ u₀ n := by
    have : (0 : ℚ) < weight y₁ u₀ n := by
      by_contra h; push Not at h
      have : (weight y₁ u₀ n : ℚ) / (4 * u₀).factorial ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg h hF.le
      linarith
    exact_mod_cast this
  have hR : (weightReps y₁ u₀ n).Nonempty := Finset.card_pos.1 hw
  obtain ⟨x0, hx0⟩ := hR
  obtain ⟨h1, h2, h3⟩ := Weight.mem_reps.1 hx0
  obtain ⟨hm1, hm2⟩ := Weight.mem_ints.1 h1
  have hp := fun i => Weight.mem_primes.1 (h2 i)
  have hK : 4 * u₀ = (4 * u₀ - 1) + 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ⟨weight y₁ u₀ n, by rw [div_mul_cancel₀ _ hF.ne']⟩, ?_⟩
  · -- smoothness
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    rw [← h3] at hqd
    rcases (Nat.Prime.dvd_mul hqp).1 hqd with h | h
    · exact (Nat.le_of_dvd (by omega) h).trans hm2
    · obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).1 h
      exact (Nat.le_of_dvd (hp i).1.pos hi).trans (hp i).2.2
  · -- lower size bound
    have hyq : (0 : ℚ) ≤ y₁ / 2 := by positivity
    have hlo : ((y₁ : ℚ) / 2) ^ (4 * u₀ - 1) ≤ ∏ i, (x0.2 i : ℚ) := by
      calc ((y₁ : ℚ) / 2) ^ (4 * u₀ - 1) = ∏ _i : Fin (4 * u₀ - 1), ((y₁ : ℚ) / 2) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i, (x0.2 i : ℚ) := by
            apply Finset.prod_le_prod₀ (fun _ _ => hyq)
            intro i _
            have : (y₁ : ℚ) < 2 * (x0.2 i) := by exact_mod_cast (hp i).2.1
            linarith
    have hpos : (0 : ℚ) < ∏ i, (x0.2 i : ℚ) :=
      Finset.prod_pos fun i _ => by exact_mod_cast (hp i).1.pos
    have hm : (y₁ : ℚ) / 2 < x0.1 := by
      have : (y₁ : ℚ) < 2 * x0.1 := by exact_mod_cast hm1
      linarith
    have hn : (n : ℚ) = x0.1 * ∏ i, (x0.2 i : ℚ) := by rw [← h3]; push_cast; rfl
    have hpw : ((y₁ : ℚ) / 2) ^ (4 * u₀) = (y₁ : ℚ) / 2 * ((y₁ : ℚ) / 2) ^ (4 * u₀ - 1) := by
      rw [← pow_succ']; congr 1
    rw [hn, hpw]
    calc (y₁ : ℚ) / 2 * ((y₁ : ℚ) / 2) ^ (4 * u₀ - 1) ≤ (y₁ : ℚ) / 2 * ∏ i, (x0.2 i : ℚ) :=
          mul_le_mul_of_nonneg_left hlo hyq
      _ < x0.1 * ∏ i, (x0.2 i : ℚ) := mul_lt_mul_of_pos_right hm hpos
  · -- upper size bound
    have hpw : y₁ ^ (4 * u₀) = y₁ * y₁ ^ (4 * u₀ - 1) := by
      rw [← pow_succ']; congr 1
    rw [← h3, hpw]
    apply Nat.mul_le_mul hm2
    calc ∏ i, x0.2 i ≤ ∏ _i : Fin (4 * u₀ - 1), y₁ := Finset.prod_le_prod fun i _ => (hp i).2.2
      _ = y₁ ^ (4 * u₀ - 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [div_le_one hF]; exact_mod_cast Weight.weight_le hy4 hu1
  · intro hsq
    rcases Weight.wt_values hy4 hu1 ⟨x0, hx0⟩ hsq with h | h
    · right; rw [h, div_self hF.ne']
    · left
      rw [h]
      have : (4 * u₀).factorial = 4 * u₀ * (4 * u₀ - 1).factorial := by
        rw [hK, Nat.factorial_succ]; congr 1
      rw [this]; push_cast
      have : (0 : ℚ) < (4 * u₀ - 1).factorial := by exact_mod_cast Nat.factorial_pos _
      field_simp

/-! ### `w̃ ∈ [0, 1]` for good tuned pairs -/

theorem wt_nonneg (y u : ℕ) (n : ℤ) : 0 ≤ wt y u n := by
  unfold wt; split_ifs <;> positivity

theorem wt_le_one {y u : ℕ} (hy : 2 ^ 100 ≤ y) (hu : 10 ≤ u) (n : ℤ) : wt y u n ≤ 1 := by
  rcases le_or_gt (wt y u n) 0 with h0 | h0
  · linarith
  have hn : 0 < n := by
    by_contra h; unfold wt at h0; rw [ite_eq_right h] at h0; exact lt_irrefl _ h0
  have e : n = ((n.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hn.le).symm
  rw [e] at h0 ⊢
  exact (lemma_3_5_1 y u n.toNat hy hu h0).2.2.2.1

/-- The tuned smoothness bound of a good tuned pair is `≥ 2^100`, its `u₀ ≥ 10`. -/
theorem Params.TunedGood.bounds {P : Params} (hP : P.Spec) (hL : LargeN P.N) {X : ℚ} {k : ℕ}
    {b : ℝ} (h : P.TunedGood X k b) : 2 ^ 100 ≤ (P.tuned X k).2 ∧ 10 ≤ (P.tuned X k).1 := by
  obtain ⟨hu, -, -, -, hyB, -⟩ := h
  constructor
  · obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
    have hl := hL.lam
    have h1 : (2 : ℝ) ^ 100 ≤ (P.B : ℝ) ^ (0.99 : ℝ) := by
      rw [rpow_def_of_pos hB0]
      have h2 : (2 : ℝ) ^ 100 ≤ exp 100 := by
        rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, ← exp_one_pow]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) _
      exact h2.trans (exp_le_exp.2 (by clear h2; linarith))
    have h3 : (2 : ℝ) ^ 100 ≤ ((P.tuned X k).2 : ℝ) := h1.trans hyB
    have h4 : (((2 : ℕ) ^ 100 : ℕ) : ℝ) = (2 : ℝ) ^ 100 := by push_cast; ring
    rw [← h4] at h3
    exact Nat.cast_le.1 h3
  · have : (10 : ℝ) ≤ (P.tuned X k).1 := le_trans (le_max_left _ _) hu
    exact_mod_cast this

end IntegerFactorization
