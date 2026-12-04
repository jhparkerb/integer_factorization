module

public import IntegerFactorization.Sec3.Weight
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-!
# The closed form of `w̃_{y₁,u₀}(n)` (proof of Lemma 3.5(1), PDF p. 19)

The proof of Lemma 3.5(1) (PDF p. 19): "If `P⁺(n) > y₁`, then `w_{y₁,u₀}(n) = 0`. Otherwise
write `n = M_sm ∏_{q∈P(y₁)} q^{e_q}` with `P⁺(M_sm) ≤ y₁/2`, and set `E := ∑_{q∈P(y₁)} e_q`. …
Therefore:
* if `M_sm = 1`, then `m₁ > y₁/2 > 1` forces `m₁ ∈ P(y₁)`, so
  `w̃_{y₁,u₀}(n) = 1_{E=4u₀}/∏_{q∈P(y₁)} (e_q!)`;
* if `M_sm > 1`, then `m₁ = M_sm` uniquely, so
  `w̃_{y₁,u₀}(n) = 1_{M_sm∈I(y₁)} 1_{E=4u₀−1}/(4u₀ ∏_{q∈P(y₁)} (e_q!))`."

Here `M_sm` is `smallPrimePart y n`, `E` is `dyadicExpSum y n` and `∏ (e_q!)` is
`dyadicFactProd y n`. The count behind the two bullets: the representations are the
permutations of one list of primes (`Weight.weight_eq_card_perms_of_prime`,
`Weight.weight_eq_card_perms_of_not_prime`), and a list `L` has `|L|!/∏_a (count a L)!` distinct
permutations (`card_perms_mul_prod_factorial`).

## Statements
* `weight_eq_multinomial`: `w_{y,u₀}(n)` is the multinomial coefficient of the exponents
  `(e_q)_{q∈P(y)}` when `n` is `y`-smooth and either `M_sm = 1`, `E = 4u₀` or `M_sm ∈ I(y)`,
  `E = 4u₀ − 1`, and `0` otherwise (`y ≥ 4`, `u₀ ≥ 1`).
* `wt_eq_inv_prod_factorial`: the two bullets of the paper, `w̃(n) = 1/∏(e_q!)` resp.
  `1/(4u₀ ∏(e_q!))`, and `0` otherwise.
-/

namespace IntegerFactorization

open Nat

/-- `M_sm`: the part of `n` made of its primes `p ≤ y/2` (`2p ≤ y`). -/
def smallPrimePart (y n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors with 2 * p ≤ y, p ^ n.factorization p

/-- `E = ∑_{q ∈ P(y)} e_q`, `e_q = v_q(n)`. -/
def dyadicExpSum (y n : ℕ) : ℕ := ∑ q ∈ dyadicPrimes y, n.factorization q

/-- `∏_{q ∈ P(y)} (e_q!)`, `e_q = v_q(n)`. -/
def dyadicFactProd (y n : ℕ) : ℕ := ∏ q ∈ dyadicPrimes y, (n.factorization q)!

instance (y n : ℕ) : Decidable (IsSmooth y n) :=
  inferInstanceAs (Decidable (∀ p ∈ n.primeFactors, p ≤ y))

namespace Weight

variable {y u₀ n : ℕ}

/-- `∑_{b ∈ T} count b L = |L|` for `T` containing the entries of `L`. -/
theorem sum_count_eq_length {L : List ℕ} {T : Finset ℕ} (hT : L.toFinset ⊆ T) :
    ∑ b ∈ T, L.count b = L.length := by
  rw [← List.sum_toFinset_count_eq_length]
  exact (Finset.sum_subset hT fun b _ hb =>
    List.count_eq_zero.2 fun h => hb (List.mem_toFinset.2 h)).symm

/-- The count of `q` in a list of primes is `v_q` of its product. -/
theorem count_eq_factorization {L : List ℕ} (hL : ∀ p ∈ L, p.Prime) (q : ℕ) :
    L.count q = L.prod.factorization q := by
  rw [← Nat.primeFactorsList_count_eq]
  exact (Nat.primeFactorsList_unique rfl hL).count_eq q

/-- The permutations of a nonempty list `L` are the lists `a :: l'`, `a ∈ L`, `l'` a permutation
of `L.erase a`. -/
theorem perms_toFinset_eq_biUnion (L : List ℕ) (hL : L ≠ []) :
    L.permutations.toFinset =
      L.toFinset.biUnion fun a => ((L.erase a).permutations.toFinset).image (List.cons a) := by
  ext l
  simp only [List.mem_toFinset, List.mem_permutations, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · intro h
    rcases l with _ | ⟨a, l'⟩
    · exact absurd (List.nil_perm.1 h) hL
    · have ha : a ∈ L := h.subset (List.mem_cons_self ..)
      exact ⟨a, ha, l', (h.trans (List.perm_cons_erase ha)).cons_inv, rfl⟩
  · rintro ⟨a, ha, l', hl', rfl⟩
    exact (hl'.cons a).trans (List.perm_cons_erase ha).symm

/-- A list `L` has `|L|! / ∏_a (count a L)!` distinct permutations: their number times
`∏_{a ∈ T} (count a L)!` is `|L|!`, for any `T` containing the entries of `L`. -/
theorem card_perms_mul_prod_factorial :
    ∀ (k : ℕ) (L : List ℕ), L.length = k → ∀ (T : Finset ℕ), L.toFinset ⊆ T →
      L.permutations.toFinset.card * ∏ b ∈ T, (L.count b)! = k !
  | 0, L, hL, T, _ => by
    rw [List.length_eq_zero_iff] at hL; subst hL; simp
  | k + 1, L, hL, T, hT => by
    have hne : L ≠ [] := by rintro rfl; simp at hL
    have key : ∀ a ∈ L.toFinset,
        (((L.erase a).permutations.toFinset).image (List.cons a)).card *
          ∏ b ∈ T, (L.count b)! = L.count a * k ! := by
      intro a ha
      rw [List.mem_toFinset] at ha
      rw [Finset.card_image_of_injective _ List.cons_injective]
      have hlen : (L.erase a).length = k := by rw [List.length_erase_of_mem ha, hL]; rfl
      have hT' : (L.erase a).toFinset ⊆ T := fun b hb =>
        hT (List.mem_toFinset.2 (List.mem_of_mem_erase (List.mem_toFinset.1 hb)))
      have ih := card_perms_mul_prod_factorial k (L.erase a) hlen T hT'
      have haT : a ∈ T := hT (List.mem_toFinset.2 ha)
      have hc : L.count a = (L.erase a).count a + 1 := by
        rw [List.count_erase_self]; have := List.count_pos_iff.2 ha; omega
      have e1 : (L.count a)! = L.count a * ((L.erase a).count a)! := by
        rw [hc, Nat.factorial_succ]
      have e2 : ∏ b ∈ T.erase a, (L.count b)! = ∏ b ∈ T.erase a, ((L.erase a).count b)! :=
        Finset.prod_congr rfl fun b hb => by
          rw [List.count_erase_of_ne (Finset.ne_of_mem_erase hb)]
      have hprod : ∏ b ∈ T, (L.count b)! = L.count a * ∏ b ∈ T, ((L.erase a).count b)! := by
        rw [← Finset.mul_prod_erase T (fun b => (L.count b)!) haT,
          ← Finset.mul_prod_erase T (fun b => ((L.erase a).count b)!) haT, e1, e2, mul_assoc]
      rw [hprod, mul_left_comm, ih]
    have hdisj : ∀ a ∈ L.toFinset, ∀ b ∈ L.toFinset, a ≠ b →
        Disjoint (((L.erase a).permutations.toFinset).image (List.cons a))
          (((L.erase b).permutations.toFinset).image (List.cons b)) := by
      intro a _ b _ hab
      rw [Finset.disjoint_left]
      intro l h1 h2
      obtain ⟨l1, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨l2, -, h⟩ := Finset.mem_image.1 h2
      exact hab (List.cons.inj h).1.symm
    rw [perms_toFinset_eq_biUnion L hne, Finset.card_biUnion hdisj, Finset.sum_mul,
      Finset.sum_congr rfl key, ← Finset.sum_mul, sum_count_eq_length (subset_refl _), hL,
      Nat.factorial_succ]

/-- Every `n` with a representation is `y`-smooth. -/
theorem isSmooth_of_mem_reps {x : ℕ × (Fin (4 * u₀ - 1) → ℕ)} (hx : x ∈ weightReps y u₀ n) :
    IsSmooth y n := by
  obtain ⟨h1, h2, h3⟩ := mem_reps.1 hx
  obtain ⟨hm1, hm2⟩ := mem_ints.1 h1
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  rw [← h3] at hqd
  rcases (Nat.Prime.dvd_mul hqp).1 hqd with h | h
  · exact (Nat.le_of_dvd (by omega) h).trans hm2
  · obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).1 h
    have hp := mem_primes.1 (h2 i)
    exact (Nat.le_of_dvd hp.1.pos hi).trans hp.2.2

/-- Case `m₁` prime (`M_sm = 1`): `w · ∏_{q∈P(y)} e_q! = (4u₀)!`, `E = 4u₀`, `M_sm = 1`. -/
theorem weight_mul_of_prime (hy : 4 ≤ y) (hu : 1 ≤ u₀) {x0 : ℕ × (Fin (4 * u₀ - 1) → ℕ)}
    (hx0 : x0 ∈ weightReps y u₀ n) (hm : x0.1.Prime) :
    weight y u₀ n * dyadicFactProd y n = (4 * u₀)! ∧ dyadicExpSum y n = 4 * u₀ ∧
      smallPrimePart y n = 1 := by
  obtain ⟨h1, h2, -⟩ := mem_reps.1 hx0
  set L := lst x0 with hLdef
  have hLP : ∀ q ∈ L, q ∈ dyadicPrimes y := by
    intro q hq; simp only [L, lst, List.mem_cons, List.mem_ofFn] at hq
    rcases hq with rfl | ⟨i, rfl⟩
    · exact mem_primes.2 ⟨hm, (mem_ints.1 h1).1, (mem_ints.1 h1).2⟩
    · exact h2 i
  have hcount : ∀ q, L.count q = n.factorization q := fun q => by
    rw [count_eq_factorization (fun p hp => (mem_primes.1 (hLP p hp)).1), lst_prod hx0]
  have hT : L.toFinset ⊆ dyadicPrimes y := fun q hq => hLP q (List.mem_toFinset.1 hq)
  refine ⟨?_, ?_, ?_⟩
  · have h := card_perms_mul_prod_factorial _ L rfl _ hT
    rw [lst_length _ hu] at h
    simp only [hcount] at h
    rw [weight_eq_card_perms_of_prime hy hu hx0 hm]
    exact h
  · unfold dyadicExpSum
    simp only [← hcount]
    rw [sum_count_eq_length hT, lst_length _ hu]
  · unfold smallPrimePart
    refine Finset.prod_eq_one fun p hp => ?_
    rw [Finset.mem_filter] at hp
    exfalso
    have hv : n.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.1 (by rw [Nat.support_factorization]; exact hp.1)
    have hpL : p ∈ L := List.count_pos_iff.1 (by rw [hcount]; omega)
    have := (mem_primes.1 (hLP p hpL)).2.1
    omega

/-- Case `m₁` not prime (`M_sm = m₁ > 1`): `w · ∏_{q∈P(y)} e_q! = (4u₀ − 1)!`, `E = 4u₀ − 1`,
`M_sm = m₁ ∈ I(y)`. -/
theorem weight_mul_of_not_prime (hy : 4 ≤ y) {x0 : ℕ × (Fin (4 * u₀ - 1) → ℕ)}
    (hx0 : x0 ∈ weightReps y u₀ n) (hm : ¬ x0.1.Prime) :
    weight y u₀ n * dyadicFactProd y n = (4 * u₀ - 1)! ∧ dyadicExpSum y n = 4 * u₀ - 1 ∧
      smallPrimePart y n = x0.1 := by
  obtain ⟨h1, h2, h3⟩ := mem_reps.1 hx0
  set L := List.ofFn x0.2 with hLdef
  have hLP : ∀ q ∈ L, q ∈ dyadicPrimes y := by
    intro q hq; rw [List.mem_ofFn] at hq; obtain ⟨i, rfl⟩ := hq; exact h2 i
  have hsm := (prime_or_small h1).resolve_left hm
  have hm0 : x0.1 ≠ 0 := by have := mem_ints.1 h1; omega
  have hL0 : L.prod ≠ 0 := by
    rw [List.prod_ofFn]
    exact Finset.prod_ne_zero_iff.2 fun i _ => (mem_primes.1 (h2 i)).1.ne_zero
  have hn : n = x0.1 * L.prod := by rw [List.prod_ofFn, h3]
  have hcount : ∀ q ∈ dyadicPrimes y, n.factorization q = L.count q := by
    intro q hq
    have hq' := mem_primes.1 hq
    rw [hn, Nat.factorization_mul hm0 hL0, Finsupp.add_apply,
      count_eq_factorization (fun p hp => (mem_primes.1 (hLP p hp)).1)]
    have : x0.1.factorization q = 0 := by
      by_contra hne
      have hmem : q ∈ x0.1.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 hne
      have := hsm q hmem
      omega
    rw [this, zero_add]
  have hT : L.toFinset ⊆ dyadicPrimes y := fun q hq => hLP q (List.mem_toFinset.1 hq)
  have hlen : L.length = 4 * u₀ - 1 := by simp [L]
  refine ⟨?_, ?_, ?_⟩
  · have h := card_perms_mul_prod_factorial _ L hlen _ hT
    rw [weight_eq_card_perms_of_not_prime hy hx0 hm]
    unfold dyadicFactProd
    rw [Finset.prod_congr rfl fun q hq => by rw [hcount q hq]]
    exact h
  · unfold dyadicExpSum
    rw [Finset.sum_congr rfl hcount, sum_count_eq_length hT, hlen]
  · unfold smallPrimePart
    have hn0 : n ≠ 0 := by rw [hn]; exact mul_ne_zero hm0 hL0
    have hsub : x0.1.primeFactors ⊆ n.primeFactors.filter fun p => 2 * p ≤ y := by
      intro p hp
      rw [Finset.mem_filter]
      exact ⟨Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.dvd_of_mem_primeFactors hp).trans ⟨L.prod, hn⟩, hn0⟩, hsm p hp⟩
    have hfs : ∀ p ∈ n.primeFactors.filter (fun p => 2 * p ≤ y),
        p ^ n.factorization p = p ^ x0.1.factorization p := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Head.fact_small hx0 (Nat.prime_of_mem_primeFactors hp.1) hp.2]
    rw [Finset.prod_congr rfl hfs, ← Finset.prod_subset hsub (fun p _ hp => by
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp; rw [hp, pow_zero])]
    exact (Nat.prod_primeFactors_pow_factorization hm0).symm

/-- The list of the primes of `n` in `P(y)`, with multiplicity. -/
def dyadicPrimeList (y n : ℕ) : List ℕ := n.primeFactorsList.filter fun p => y < 2 * p

/-- For `y`-smooth `n`: the entries of `dyadicPrimeList` lie in `P(y)`, its length is `E`, and
`n = M_sm · ∏ dyadicPrimeList`. -/
theorem dyadicPrimeList_spec (hn : 0 < n) (hs : IsSmooth y n) :
    (∀ q ∈ dyadicPrimeList y n, q ∈ dyadicPrimes y) ∧
      (dyadicPrimeList y n).length = dyadicExpSum y n ∧
      n = smallPrimePart y n * (dyadicPrimeList y n).prod := by
  set LP := dyadicPrimeList y n with hLP
  have hmem : ∀ q ∈ LP, q ∈ n.primeFactors ∧ y < 2 * q := by
    intro q hq
    rw [hLP, dyadicPrimeList, List.mem_filter, decide_eq_true_iff] at hq
    exact ⟨Nat.mem_primeFactors_iff_mem_primeFactorsList.2 hq.1, hq.2⟩
  have hP : ∀ q ∈ LP, q ∈ dyadicPrimes y := fun q hq => by
    obtain ⟨h1, h2⟩ := hmem q hq
    exact mem_primes.2 ⟨Nat.prime_of_mem_primeFactors h1, h2, hs q h1⟩
  have hcount : ∀ q, y < 2 * q → LP.count q = n.factorization q := fun q hq => by
    rw [hLP, dyadicPrimeList, List.count_filter (by simpa using hq),
      Nat.primeFactorsList_count_eq]
  have hT : LP.toFinset ⊆ dyadicPrimes y := fun q hq => hP q (List.mem_toFinset.1 hq)
  refine ⟨hP, ?_, ?_⟩
  · unfold dyadicExpSum
    rw [← sum_count_eq_length hT]
    exact Finset.sum_congr rfl fun q hq => hcount q (mem_primes.1 hq).2.1
  · have hsub : LP.toFinset ⊆ n.primeFactors.filter fun p => ¬ 2 * p ≤ y := fun q hq => by
      obtain ⟨h1, h2⟩ := hmem q (List.mem_toFinset.1 hq)
      exact Finset.mem_filter.2 ⟨h1, by omega⟩
    have hLPprod : LP.prod =
        ∏ q ∈ n.primeFactors.filter (fun p => ¬ 2 * p ≤ y), q ^ n.factorization q := by
      rw [Finset.prod_list_count_of_subset LP _ hsub]
      exact Finset.prod_congr rfl fun q hq => by
        rw [hcount q (by have := (Finset.mem_filter.1 hq).2; omega)]
    rw [hLPprod, smallPrimePart, Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_primeFactors_pow_factorization hn.ne'

/-- A representation exists when `n` is `y`-smooth and either `M_sm = 1`, `E = 4u₀` or
`M_sm ∈ I(y)`, `E = 4u₀ − 1`. -/
theorem reps_nonempty (hu : 1 ≤ u₀) (hn : 0 < n) (hs : IsSmooth y n)
    (hc : (smallPrimePart y n = 1 ∧ dyadicExpSum y n = 4 * u₀) ∨
      (smallPrimePart y n ∈ dyadicInts y ∧ dyadicExpSum y n + 1 = 4 * u₀)) :
    (weightReps y u₀ n).Nonempty := by
  obtain ⟨hP, hlen, hprod⟩ := dyadicPrimeList_spec hn hs
  set LP := dyadicPrimeList y n
  rcases hc with ⟨hM, hE⟩ | ⟨hM, hE⟩
  · have hl : LP.length = 4 * u₀ := hlen.trans hE
    set x : ℕ × (Fin (4 * u₀ - 1) → ℕ) := (LP.getD 0 0, fun i => LP.getD (i + 1) 0)
    have hxl : lst x = LP := list_eq_lst LP hl hu
    have hmemL : ∀ q ∈ lst x, q ∈ dyadicPrimes y := fun q hq => hP q (hxl ▸ hq)
    refine ⟨x, mem_reps.2 ⟨?_, fun i => hmemL _ (by simp [lst]), ?_⟩⟩
    · obtain ⟨-, a, b⟩ := mem_primes.1 (hmemL x.1 (by simp [lst]))
      exact mem_ints.2 ⟨a, b⟩
    · have : (lst x).prod = n := by rw [hxl, ← one_mul LP.prod, ← hM]; exact hprod.symm
      rwa [lst, List.prod_cons, List.prod_ofFn] at this
  · have hl : LP.length = 4 * u₀ - 1 := by omega
    set x : ℕ × (Fin (4 * u₀ - 1) → ℕ) := (smallPrimePart y n, fun i => LP.getD i 0)
    have hxl : List.ofFn x.2 = LP := ofFn_getD LP hl
    refine ⟨x, mem_reps.2 ⟨hM, fun i => hP _ (by rw [← hxl]; exact List.mem_ofFn.2 ⟨i, rfl⟩),
      ?_⟩⟩
    rw [← List.prod_ofFn, hxl]
    exact hprod.symm

end Weight

/-- **The closed form of `w_{y,u₀}(n)`** (proof of Lemma 3.5(1), PDF p. 19): for `y ≥ 4`,
`u₀ ≥ 1`, `n ≥ 1`, the number of representations `n = m₁ p₁ ⋯ p_{4u₀−1}` is the multinomial
coefficient `E!/∏_{q∈P(y)} (e_q!)` of the exponents `e_q = v_q(n)` when `n` is `y`-smooth and
either `M_sm = 1` and `E = 4u₀`, or `M_sm ∈ I(y)` and `E = 4u₀ − 1`; it is `0` otherwise. -/
theorem weight_eq_multinomial {y u₀ n : ℕ} (hy : 4 ≤ y) (hu : 1 ≤ u₀) (hn : 0 < n) :
    weight y u₀ n =
      if IsSmooth y n ∧ ((smallPrimePart y n = 1 ∧ dyadicExpSum y n = 4 * u₀) ∨
          (smallPrimePart y n ∈ dyadicInts y ∧ dyadicExpSum y n + 1 = 4 * u₀))
      then Nat.multinomial (dyadicPrimes y) n.factorization else 0 := by
  have hD : 0 < dyadicFactProd y n := Finset.prod_pos fun q _ => Nat.factorial_pos _
  have hspec : dyadicFactProd y n * Nat.multinomial (dyadicPrimes y) n.factorization =
      (dyadicExpSum y n)! := Nat.multinomial_spec _ _
  by_cases hR : (weightReps y u₀ n).Nonempty
  · obtain ⟨x0, hx0⟩ := hR
    have hs := Weight.isSmooth_of_mem_reps hx0
    by_cases hm : x0.1.Prime
    · obtain ⟨hw, hE, hM⟩ := Weight.weight_mul_of_prime hy hu hx0 hm
      rw [ite_eq_left ⟨hs, Or.inl ⟨hM, hE⟩⟩]
      rw [hE] at hspec
      exact Nat.eq_of_mul_eq_mul_left hD (by rw [hspec, mul_comm, hw])
    · obtain ⟨hw, hE, hM⟩ := Weight.weight_mul_of_not_prime hy hx0 hm
      rw [ite_eq_left ⟨hs, Or.inr ⟨hM ▸ (Weight.mem_reps.1 hx0).1, by omega⟩⟩]
      rw [hE] at hspec
      exact Nat.eq_of_mul_eq_mul_left hD (by rw [hspec, mul_comm, hw])
  · rw [Finset.not_nonempty_iff_eq_empty] at hR
    have hw0 : weight y u₀ n = 0 := by unfold weight; rw [hR]; rfl
    rw [hw0, ite_eq_right]
    rintro ⟨hs, hc⟩
    obtain ⟨x, hx⟩ := Weight.reps_nonempty hu hn hs hc
    rw [hR] at hx
    exact Finset.notMem_empty x hx

/-- **`w̃_{y,u₀}(n)` in closed form** (proof of Lemma 3.5(1), PDF p. 19), for `y ≥ 4`, `u₀ ≥ 1`,
`n ≥ 1`: `1_{E=4u₀}/∏_{q∈P(y)} (e_q!)` if `n` is `y`-smooth and `M_sm = 1`;
`1_{M_sm∈I(y)} 1_{E=4u₀−1}/(4u₀ ∏_{q∈P(y)} (e_q!))` if `n` is `y`-smooth and `M_sm ≠ 1`; `0` if
`P⁺(n) > y`. -/
theorem wt_eq_inv_prod_factorial {y u₀ n : ℕ} (hy : 4 ≤ y) (hu : 1 ≤ u₀) (hn : 0 < n) :
    wt y u₀ n =
      if IsSmooth y n then
        if smallPrimePart y n = 1 then
          if dyadicExpSum y n = 4 * u₀ then 1 / (dyadicFactProd y n : ℚ) else 0
        else if smallPrimePart y n ∈ dyadicInts y ∧ dyadicExpSum y n + 1 = 4 * u₀ then
          1 / (4 * u₀ * dyadicFactProd y n : ℚ)
        else 0
      else 0 := by
  have hw := weight_eq_multinomial hy hu hn
  have hD : (0 : ℚ) < dyadicFactProd y n := by
    exact_mod_cast Finset.prod_pos fun q _ => Nat.factorial_pos _
  have hspec : dyadicFactProd y n * Nat.multinomial (dyadicPrimes y) n.factorization =
      (dyadicExpSum y n)! := Nat.multinomial_spec _ _
  have hwt : wt y u₀ n = (weight y u₀ n : ℚ) / (4 * u₀)! := by
    unfold wt; rw [ite_eq_left (by exact_mod_cast hn)]; simp
  have h1I : 1 ∉ dyadicInts y := by rw [Weight.mem_ints]; omega
  have hF : (0 : ℚ) < (4 * u₀)! := by exact_mod_cast Nat.factorial_pos _
  have hK : (4 * u₀)! = 4 * u₀ * (4 * u₀ - 1)! := by
    conv_lhs => rw [show 4 * u₀ = (4 * u₀ - 1) + 1 by omega]
    rw [Nat.factorial_succ]; congr 1; omega
  rw [hwt, hw]
  by_cases hs : IsSmooth y n
  · by_cases hM : smallPrimePart y n = 1
    · by_cases hE : dyadicExpSum y n = 4 * u₀
      · rw [ite_eq_left ⟨hs, Or.inl ⟨hM, hE⟩⟩, ite_eq_left hs, ite_eq_left hM, ite_eq_left hE]
        rw [hE] at hspec
        rw [div_eq_div_iff hF.ne' hD.ne', one_mul]
        exact_mod_cast (mul_comm _ _).trans hspec
      · rw [ite_eq_right (by rintro ⟨-, h | h⟩; exacts [hE h.2, h1I (hM ▸ h.1)]), ite_eq_left hs,
          ite_eq_left hM,
          ite_eq_right hE]
        simp
    · by_cases hc : smallPrimePart y n ∈ dyadicInts y ∧ dyadicExpSum y n + 1 = 4 * u₀
      · rw [ite_eq_left ⟨hs, Or.inr hc⟩, ite_eq_left hs, ite_eq_right hM, ite_eq_left hc]
        have hE' : dyadicExpSum y n = 4 * u₀ - 1 := by omega
        rw [hE'] at hspec
        have h4 : (0 : ℚ) < 4 * u₀ * dyadicFactProd y n := by
          have : (0 : ℚ) < u₀ := by exact_mod_cast hu
          positivity
        have hq : (dyadicFactProd y n : ℚ) * Nat.multinomial (dyadicPrimes y) n.factorization =
            (4 * u₀ - 1)! := by exact_mod_cast hspec
        rw [div_eq_div_iff hF.ne' h4.ne', one_mul, hK]
        push_cast
        rw [← hq]
        ring
      · rw [ite_eq_right (by rintro ⟨-, h | h⟩; exacts [hM h.1, hc h]), ite_eq_left hs,
          ite_eq_right hM, ite_eq_right hc]
        simp
  · rw [ite_eq_right (fun h => hs h.1), ite_eq_right hs]
    simp

end IntegerFactorization
