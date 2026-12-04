module

public import IntegerFactorization.Sec3.APTail

@[expose] public section

/-!
# Summing the tail-fixed counts (proof of L3.5(4)(b) and L3.6(3), PDF pp. 23, 26)

Sums of `1/∏_T τ` over the tail boxes, and the two cases (A) `x.2 i ∈ S` and (B) `p ∣ x.1`.
-/

namespace IntegerFactorization

open Real

open Weight

/-- `∑_{τ} 1/∏_T τ` over the box with `τ_j ∈ D_j` for `j ∈ T` and `τ_j = 1` off `T`. -/
theorem tails_sum {u₀ : ℕ} (T : Finset (Fin (4 * u₀ - 1))) (D : Fin (4 * u₀ - 1) → Finset ℕ) :
    ∑ w ∈ Fintype.piFinset (fun j => if j ∈ T then D j else {1}),
        1 / ((∏ j ∈ T, w j : ℕ) : ℝ) = ∏ j ∈ T, ∑ a ∈ D j, (1 : ℝ) / a := by
  classical
  have h := Finset.prod_univ_sum (fun j : Fin (4 * u₀ - 1) => if j ∈ T then D j else {1})
    (fun j a => if j ∈ T then (1 : ℝ) / a else 1)
  have e1 : ∀ w : Fin (4 * u₀ - 1) → ℕ,
      ∏ j, (if j ∈ T then (1 : ℝ) / (w j) else 1) = 1 / ((∏ j ∈ T, w j : ℕ) : ℝ) := by
    intro w
    rw [Finset.prod_ite_mem, Finset.univ_inter, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    simp [one_div]
  have e2 : ∀ j : Fin (4 * u₀ - 1), ∑ a ∈ (if j ∈ T then D j else {1}),
      (if j ∈ T then (1 : ℝ) / a else 1) = if j ∈ T then ∑ a ∈ D j, (1 : ℝ) / a else 1 := by
    intro j
    by_cases hj : j ∈ T <;> simp [hj]
  simp only [e1, e2] at h
  rw [← h, Finset.prod_ite_mem, Finset.univ_inter]

/-- Fibre decomposition of a finite set along a map into a finite set of tails. -/
theorem card_le_sum_tails {X W : Type*} [DecidableEq X] (E : Finset X) (Tl : Finset W) (f : X → W)
    (hf : ∀ x ∈ E, f x ∈ Tl) (Q : W → X → Prop) [∀ w, DecidablePred (Q w)]
    (hQ : ∀ x ∈ E, Q (f x) x) : E.card ≤ ∑ w ∈ Tl, (E.filter (Q w)).card := by
  calc E.card ≤ (Tl.biUnion fun w => E.filter (Q w)).card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_biUnion]
        exact ⟨f x, hf x hx, Finset.mem_filter.2 ⟨hx, hQ x hx⟩⟩
    _ ≤ _ := Finset.card_biUnion_le

/-- The tail of `x` on `T` (padded by `1`). -/
def tailOf {u₀ : ℕ} (T : Finset (Fin (4 * u₀ - 1))) (x : ℕ × (Fin (4 * u₀ - 1) → ℕ)) :
    Fin (4 * u₀ - 1) → ℕ := fun j => if j ∈ T then x.2 j else 1

/-- Case (A): some tail prime lies in `S`. -/
theorem caseA_bound {y u₀ z₀ mAP R u' : ℕ} (hy : 4 ≤ y) (hgy : 2 * Nat.gcd z₀ mAP < y)
    (hm : 1 ≤ mAP) (hR : 1 ≤ R) (hH : (2 * mAP * R : ℝ) ≤ z₀ / 2)
    (hw : 6 * mAP * (z₀ / (2 * mAP * R : ℝ)) ≤ ((y : ℝ) / 2) ^ u')
    (hu' : u' ≤ 4 * u₀ - 1) (S : Finset ℕ) (i : Fin (4 * u₀ - 1))
    (T : Finset (Fin (4 * u₀ - 1))) (hiT : i ∈ T) (hT : T.card = 4 * u₀ - 1 - u') :
    (∑ t ∈ Finset.Icc (-(R : ℤ)) R,
      (((weightReps y u₀ ((z₀ : ℤ) + mAP * t).toNat).filter fun x => x.2 i ∈ S).card : ℝ)) ≤
      (u' + 1).factorial * (3 * R * (ZP y ^ (T.card - 1) * ∑ p ∈ S, (1 : ℝ) / p)) := by
  classical
  set D : Fin (4 * u₀ - 1) → Finset ℕ := fun j =>
    if j = i then (dyadicPrimes y).filter (· ∈ S) else dyadicPrimes y with hD
  set Tl := Fintype.piFinset (fun j : Fin (4 * u₀ - 1) => if j ∈ T then D j else {1}) with hTl
  have hmem : ∀ w ∈ Tl, ∀ j ∈ T, w j ∈ dyadicPrimes y := by
    intro w hwt j hj
    rw [hTl, Fintype.mem_piFinset] at hwt
    have := hwt j
    rw [ite_eq_left hj] at this
    by_cases hji : j = i
    · subst hji; rw [hD] at this; simp only [ite_true, Finset.mem_filter] at this; exact this.1
    · rw [hD] at this; simp only [hji, ite_false] at this; exact this
  have h1 : ∀ t ∈ Finset.Icc (-(R : ℤ)) R,
      (((weightReps y u₀ ((z₀ : ℤ) + mAP * t).toNat).filter fun x => x.2 i ∈ S).card : ℝ) ≤
      ∑ w ∈ Tl, ((((weightReps y u₀ ((z₀ : ℤ) + mAP * t).toNat).filter fun x => x.2 i ∈ S).filter
        fun x => (∀ j ∈ T, x.2 j = w j) ∧ 1 ∣ x.1).card : ℝ) := by
    intro t _
    have := card_le_sum_tails
      ((weightReps y u₀ ((z₀ : ℤ) + mAP * t).toNat).filter fun x => x.2 i ∈ S) Tl (tailOf T)
      (fun x hx => by
        rw [hTl, Fintype.mem_piFinset]
        intro j
        rw [Finset.mem_filter] at hx
        obtain ⟨h1, h2, -⟩ := Weight.mem_reps.1 hx.1
        unfold tailOf
        by_cases hj : j ∈ T
        · rw [ite_eq_left hj, ite_eq_left hj, hD]
          by_cases hji : j = i
          · simp only [hji, ite_true, Finset.mem_filter]; exact ⟨h2 i, hx.2⟩
          · simp only [hji, ite_false]; exact h2 j
        · simp [hj])
      (fun w x => (∀ j ∈ T, x.2 j = w j) ∧ 1 ∣ x.1)
      (fun x _ => ⟨fun j hj => by simp [tailOf, hj], one_dvd _⟩)
    exact_mod_cast this
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ w ∈ Tl, (∑ t ∈ Finset.Icc (-(R : ℤ)) R,
      ((((weightReps y u₀ ((z₀ : ℤ) + mAP * t).toNat).filter fun x => x.2 i ∈ S).filter
        fun x => (∀ j ∈ T, x.2 j = w j) ∧ 1 ∣ x.1).card : ℝ)) ≤
      (u' + 1).factorial * (3 * R / ((1 * ∏ j ∈ T, w j : ℕ) : ℝ)) := by
    intro w hwt
    refine le_trans (Finset.sum_le_sum fun t _ => ?_) (pair_count hy hgy hm hR hH hw hu' hT
      (hmem w hwt) le_rfl (by omega) (fun q hq hqd => absurd (Nat.le_of_dvd one_pos hqd)
        (by have := hq.two_le; omega)))
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  have h3 : ∏ j ∈ T, ∑ a ∈ D j, (1 : ℝ) / a ≤ ZP y ^ (T.card - 1) * ∑ p ∈ S, (1 : ℝ) / p := by
    rw [← Finset.mul_prod_erase T _ hiT]
    have e1 : ∏ j ∈ T.erase i, ∑ a ∈ D j, (1 : ℝ) / a = ZP y ^ (T.card - 1) := by
      rw [Finset.prod_congr rfl (g := fun _ => ZP y), Finset.prod_const,
        Finset.card_erase_of_mem hiT]
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp only [hD, hji, ite_false]; rfl
    rw [e1, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (ZP_nonneg y) _)
    simp only [hD, ite_true]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha; exact (Finset.mem_filter.1 ha).2
    · intros; positivity
  calc _ ≤ ∑ w ∈ Tl, ((u' + 1).factorial : ℝ) * (3 * R / ((1 * ∏ j ∈ T, w j : ℕ) : ℝ)) :=
        Finset.sum_le_sum h2
    _ = (u' + 1).factorial * (3 * R) * ∑ w ∈ Tl, 1 / ((∏ j ∈ T, w j : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [one_mul]; ring
    _ ≤ _ := by
        rw [hTl, tails_sum T D]
        calc (u' + 1).factorial * (3 * R) * ∏ j ∈ T, ∑ a ∈ D j, (1 : ℝ) / a
            ≤ (u' + 1).factorial * (3 * R) * (ZP y ^ (T.card - 1) * ∑ p ∈ S, (1 : ℝ) / p) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = _ := by ring

/-- Case (B): some prime of `S` divides `x.1`. -/
theorem caseB_bound {y u₀ z₀ mAP R u' : ℕ} (hy : 4 ≤ y) (hgy : 2 * Nat.gcd z₀ mAP < y)
    (hm : 1 ≤ mAP) (hR : 1 ≤ R) (hH : (2 * mAP * R : ℝ) ≤ z₀ / 2)
    (hw : 6 * mAP * (z₀ / (2 * mAP * R : ℝ)) ≤ ((y : ℝ) / 2) ^ u')
    (hu' : u' ≤ 4 * u₀ - 1) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ Nat.gcd z₀ mAP < p ∧ p ≤ y)
    (T : Finset (Fin (4 * u₀ - 1))) (hT : T.card = 4 * u₀ - 1 - u') :
    (∑ t ∈ Finset.Icc (-(R : ℤ)) R, ∑ p ∈ S,
      (((weightReps y u₀ ((z₀ : ℤ) + mAP * t).toNat).filter fun x => p ∣ x.1).card : ℝ)) ≤
      (u' + 1).factorial * (3 * R * (ZP y ^ T.card * ∑ p ∈ S, (1 : ℝ) / p)) := by
  classical
  set Tl := Fintype.piFinset (fun j : Fin (4 * u₀ - 1) => if j ∈ T then dyadicPrimes y else {1})
    with hTl
  have hmem : ∀ w ∈ Tl, ∀ j ∈ T, w j ∈ dyadicPrimes y := by
    intro w hwt j hj
    rw [hTl, Fintype.mem_piFinset] at hwt
    have := hwt j
    rwa [ite_eq_left hj] at this
  have hone : ∀ p ∈ S, ∀ t ∈ Finset.Icc (-(R : ℤ)) R,
      (((weightReps y u₀ ((z₀ : ℤ) + mAP * t).toNat).filter fun x => p ∣ x.1).card : ℝ) ≤
      ∑ w ∈ Tl, ((((weightReps y u₀ ((z₀ : ℤ) + mAP * t).toNat).filter fun x => p ∣ x.1).filter
        fun x => (∀ j ∈ T, x.2 j = w j) ∧ p ∣ x.1).card : ℝ) := by
    intro p _ t _
    have := card_le_sum_tails
      ((weightReps y u₀ ((z₀ : ℤ) + mAP * t).toNat).filter fun x => p ∣ x.1) Tl (tailOf T)
      (fun x hx => by
        rw [hTl, Fintype.mem_piFinset]
        intro j
        rw [Finset.mem_filter] at hx
        obtain ⟨h1, h2, -⟩ := Weight.mem_reps.1 hx.1
        unfold tailOf
        by_cases hj : j ∈ T
        · rw [ite_eq_left hj, ite_eq_left hj]; exact h2 j
        · simp [hj])
      (fun w x => (∀ j ∈ T, x.2 j = w j) ∧ p ∣ x.1)
      (fun x hx => ⟨fun j hj => by simp [tailOf, hj], (Finset.mem_filter.1 hx).2⟩)
    exact_mod_cast this
  have hper : ∀ p ∈ S, (∑ t ∈ Finset.Icc (-(R : ℤ)) R,
      (((weightReps y u₀ ((z₀ : ℤ) + mAP * t).toNat).filter fun x => p ∣ x.1).card : ℝ)) ≤
      (u' + 1).factorial * (3 * R * (ZP y ^ T.card * (1 / p))) := by
    intro p hp
    obtain ⟨hpp, hpg, hpy⟩ := hS p hp
    refine (Finset.sum_le_sum (hone p hp)).trans ?_
    rw [Finset.sum_comm]
    have h2 : ∀ w ∈ Tl, (∑ t ∈ Finset.Icc (-(R : ℤ)) R,
        ((((weightReps y u₀ ((z₀ : ℤ) + mAP * t).toNat).filter fun x => p ∣ x.1).filter
          fun x => (∀ j ∈ T, x.2 j = w j) ∧ p ∣ x.1).card : ℝ)) ≤
        (u' + 1).factorial * (3 * R / ((p * ∏ j ∈ T, w j : ℕ) : ℝ)) := by
      intro w hwt
      refine le_trans (Finset.sum_le_sum fun t _ => ?_) (pair_count hy hgy hm hR hH hw hu' hT
        (hmem w hwt) hpp.one_lt.le hpy (fun q hq hqd => by
          rw [(Nat.prime_dvd_prime_iff_eq hq hpp).1 hqd]; exact hpg))
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have hZ : ∑ w ∈ Tl, 1 / ((∏ j ∈ T, w j : ℕ) : ℝ) = ZP y ^ T.card := by
      rw [hTl, tails_sum T (fun _ => dyadicPrimes y), Finset.prod_const]
      rfl
    calc _ ≤ ∑ w ∈ Tl, ((u' + 1).factorial : ℝ) * (3 * R / ((p * ∏ j ∈ T, w j : ℕ) : ℝ)) :=
          Finset.sum_le_sum h2
      _ = (u' + 1).factorial * (3 * R * (1 / p)) * ∑ w ∈ Tl, 1 / ((∏ j ∈ T, w j : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Nat.cast_mul]
          field_simp
      _ = _ := by rw [hZ]; ring
  calc _ = ∑ p ∈ S, ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
        (((weightReps y u₀ ((z₀ : ℤ) + mAP * t).toNat).filter fun x => p ∣ x.1).card : ℝ) :=
        Finset.sum_comm
    _ ≤ ∑ p ∈ S, ((u' + 1).factorial : ℝ) * (3 * R * (ZP y ^ T.card * (1 / p))) :=
        Finset.sum_le_sum hper
    _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- If a prime of `S` divides `n`, every representation has it as a tail prime (A) or dividing
`x.1` (B). -/
theorem weight_le_cases {y u₀ n : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (h : ∃ p ∈ S, p ∣ n) :
    ((weightReps y u₀ n).card : ℝ) ≤
      ∑ i : Fin (4 * u₀ - 1), (((weightReps y u₀ n).filter fun x => x.2 i ∈ S).card : ℝ) +
      ∑ p ∈ S, (((weightReps y u₀ n).filter fun x => p ∣ x.1).card : ℝ) := by
  classical
  have hsub : weightReps y u₀ n ⊆
      (Finset.univ.biUnion fun i : Fin (4 * u₀ - 1) =>
        (weightReps y u₀ n).filter fun x => x.2 i ∈ S) ∪
      (S.biUnion fun p => (weightReps y u₀ n).filter fun x => p ∣ x.1) := by
    intro x hx
    obtain ⟨p, hpS, hpn⟩ := h
    obtain ⟨h1, h2, h3⟩ := Weight.mem_reps.1 hx
    rw [← h3] at hpn
    rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
    rcases (hS p hpS).dvd_mul.1 hpn with hd | hd
    · exact Or.inr ⟨p, hpS, Finset.mem_filter.2 ⟨hx, hd⟩⟩
    · obtain ⟨i, -, hi⟩ := (hS p hpS).prime.exists_mem_finset_dvd hd
      have hip : (x.2 i).Prime := (Weight.mem_primes.1 (h2 i)).1
      have : p = x.2 i := (Nat.prime_dvd_prime_iff_eq (hS p hpS) hip).1 hi
      exact Or.inl ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hx, this ▸ hpS⟩⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := h1.trans (add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
  exact_mod_cast h2

/-- The cast of `wt` for positive arguments. -/
theorem wt_cast {y u₀ : ℕ} {N : ℤ} (hN : 0 < N) :
    ((wt y u₀ N : ℚ) : ℝ) = (weight y u₀ N.toNat : ℝ) / (4 * u₀).factorial := by
  unfold wt
  rw [ite_eq_left hN]
  push_cast
  rfl

/-- **The count of L3.6(3)**: the `S`-restricted window sum of `w̃`, before the numerical
assembly (PDF p. 26, Cases (A) and (B)). -/
theorem core_sum {y u₀ z₀ mAP R u' : ℕ} (hy : 4 ≤ y) (hgy : 2 * Nat.gcd z₀ mAP < y)
    (hm : 1 ≤ mAP) (hR : 1 ≤ R) (hH : (2 * mAP * R : ℝ) ≤ z₀ / 2)
    (hw : 6 * mAP * (z₀ / (2 * mAP * R : ℝ)) ≤ ((y : ℝ) / 2) ^ u')
    (hu' : u' ≤ 2 * u₀) (hu₀ : 1 ≤ u₀) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ Nat.gcd z₀ mAP < p ∧ p ≤ y) :
    ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
        (if ∃ p ∈ S, (p : ℤ) ∣ z₀ + mAP * t then (wt y u₀ (z₀ + mAP * t) : ℝ) else 0) ≤
      (u' + 1).factorial / ((4 * u₀).factorial : ℝ) * (3 * R * (∑ p ∈ S, (1 : ℝ) / p) *
        ((4 * u₀ - 1 : ℕ) * ZP y ^ (4 * u₀ - 1 - u' - 1) + ZP y ^ (4 * u₀ - 1 - u'))) := by
  classical
  have hz4 : 4 * mAP * R ≤ z₀ := by
    have : (4 * mAP * R : ℝ) ≤ z₀ := by linarith
    exact_mod_cast this
  have hK : u' ≤ 4 * u₀ - 1 := by omega
  have hTex : ∀ i : Fin (4 * u₀ - 1), ∃ T : Finset (Fin (4 * u₀ - 1)),
      i ∈ T ∧ T.card = 4 * u₀ - 1 - u' := by
    intro i
    obtain ⟨T, h1, -, h3⟩ := Finset.exists_subsuperset_card_eq
      (s := {i}) (t := Finset.univ) (n := 4 * u₀ - 1 - u') (Finset.subset_univ _)
      (by simp; omega) (by simp)
    exact ⟨T, h1 (Finset.mem_singleton_self i), h3⟩
  choose Ti hTi1 hTi2 using hTex
  obtain ⟨T0, -, hT0⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (4 * u₀ - 1))))
    (n := 4 * u₀ - 1 - u') (by simp)
  have hpt : ∀ t ∈ Finset.Icc (-(R : ℤ)) R,
      (if ∃ p ∈ S, (p : ℤ) ∣ z₀ + mAP * t then (wt y u₀ (z₀ + mAP * t) : ℝ) else 0) ≤
      1 / ((4 * u₀).factorial : ℝ) *
        (∑ i : Fin (4 * u₀ - 1),
          (((weightReps y u₀ ((z₀ : ℤ) + mAP * t).toNat).filter fun x => x.2 i ∈ S).card : ℝ) +
        ∑ p ∈ S, (((weightReps y u₀ ((z₀ : ℤ) + mAP * t).toNat).filter
          fun x => p ∣ x.1).card : ℝ)) := by
    intro t ht
    have hN := N_bounds hz4 ht
    have hz0 : (0 : ℤ) < z₀ := by
      have : (0 : ℤ) < 4 * mAP * R := by
        have : (1 : ℤ) ≤ mAP := by exact_mod_cast hm
        have : (1 : ℤ) ≤ R := by exact_mod_cast hR
        positivity
      have : (4 * mAP * R : ℤ) ≤ z₀ := by exact_mod_cast hz4
      linarith
    have hNpos : (0 : ℤ) < (z₀ : ℤ) + mAP * t := by linarith [hN.1]
    have hfac : (0 : ℝ) < ((4 * u₀).factorial : ℝ) := by positivity
    split_ifs with hc
    · rw [wt_cast hNpos, show ∀ a : ℝ, a / ((4 * u₀).factorial : ℝ) =
          1 / ((4 * u₀).factorial : ℝ) * a
        from fun a => by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hc' : ∃ p ∈ S, p ∣ ((z₀ : ℤ) + mAP * t).toNat := by
        obtain ⟨p, hp, hd⟩ := hc
        refine ⟨p, hp, ?_⟩
        have := Int.natCast_dvd_natCast (m := p) (n := ((z₀ : ℤ) + mAP * t).toNat)
        rw [Int.toNat_of_nonneg hNpos.le] at this
        exact this.1 hd
      exact weight_le_cases S (fun p hp => (hS p hp).1) hc'
    · positivity
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm (s := Finset.Icc (-(R : ℤ)) R)]
  have hA : ∑ i : Fin (4 * u₀ - 1), ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
      (((weightReps y u₀ ((z₀ : ℤ) + mAP * t).toNat).filter fun x => x.2 i ∈ S).card : ℝ) ≤
      (4 * u₀ - 1 : ℕ) * ((u' + 1).factorial * (3 * R * (ZP y ^ (4 * u₀ - 1 - u' - 1) *
        ∑ p ∈ S, (1 : ℝ) / p))) := by
    calc _ ≤ ∑ _i : Fin (4 * u₀ - 1), ((u' + 1).factorial : ℝ) *
          (3 * R * (ZP y ^ (4 * u₀ - 1 - u' - 1) * ∑ p ∈ S, (1 : ℝ) / p)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := caseA_bound hy hgy hm hR hH hw hK S i (Ti i) (hTi1 i) (hTi2 i)
          rwa [hTi2 i] at this
      _ = _ := by simp
  have hB := caseB_bound hy hgy hm hR hH hw hK S hS T0 hT0
  rw [hT0] at hB
  have hfac : (0 : ℝ) < ((4 * u₀).factorial : ℝ) := by positivity
  calc 1 / ((4 * u₀).factorial : ℝ) * _ ≤ 1 / ((4 * u₀).factorial : ℝ) *
        ((4 * u₀ - 1 : ℕ) * ((u' + 1).factorial * (3 * R * (ZP y ^ (4 * u₀ - 1 - u' - 1) *
          ∑ p ∈ S, (1 : ℝ) / p))) +
        (u' + 1).factorial * (3 * R * (ZP y ^ (4 * u₀ - 1 - u') * ∑ p ∈ S, (1 : ℝ) / p))) :=
        mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)
    _ = _ := by field_simp

theorem factorial_succ_le_pow (n : ℕ) : (n + 1).factorial ≤ (n + 1) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc (k + 1 + 1).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ _
      _ ≤ (k + 2) * (k + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ ≤ (k + 2) * (k + 2) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (k + 1 + 1) ^ (k + 1) := by ring

/-- Numerical assembly of `core_sum` against the lower bound `ν ≥ Z^{4u₀−1}/(10 √u₀ (4u₀)!)`
and `Z ≥ 1/(3 ln y)`. -/
theorem core_numeric (u₀ u' : ℕ) (R Z L σ ν F lnN : ℝ) (hu₀ : 1 ≤ u₀) (hu' : u' ≤ 2 * u₀)
    (hR : 1 ≤ R) (hL : 1 ≤ L) (hZ : 1 / (3 * L) ≤ Z) (hF : 0 < F) (hσ : 0 ≤ σ)
    (hν : 1 / (10 * √u₀) * Z ^ (4 * u₀ - 1) / F ≤ ν) (hlog : 5 * u₀ * L ≤ lnN)
    (hlN : 10 ^ 4 ≤ lnN) :
    1 / (2 * R + 1) * ((u' + 1).factorial / F * (3 * R * σ *
        ((4 * u₀ - 1 : ℕ) * Z ^ (4 * u₀ - 1 - u' - 1) + Z ^ (4 * u₀ - 1 - u')))) ≤
      (3 * (u' + 1) * L) ^ u' * lnN ^ 3 * σ * ν := by
  have hZ0 : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  obtain ⟨m, hm⟩ : ∃ m, 4 * u₀ - 1 - u' = m + 1 := ⟨4 * u₀ - 1 - u' - 1, by omega⟩
  have hm2 : 4 * u₀ - 1 - u' - 1 = m := by omega
  have hm3 : 4 * u₀ - 1 = m + 1 + u' := by omega
  rw [hm2, hm]
  rw [hm3] at hν
  have hsq : (0 : ℝ) < √u₀ := Real.sqrt_pos.2 (by exact_mod_cast hu₀)
  have hK : ((4 * u₀ - 1 : ℕ) : ℝ) ≤ 4 * u₀ := by
    have : 4 * u₀ - 1 ≤ 4 * u₀ := Nat.sub_le _ _
    exact_mod_cast this
  have hK0 : (0 : ℝ) ≤ ((4 * u₀ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  -- `Z^m ≤ 3L Z^{m+1}`
  have h1 : Z ^ m ≤ 3 * L * Z ^ (m + 1) := by
    have : 1 ≤ 3 * L * Z := by
      rw [div_le_iff₀ (by positivity)] at hZ; linarith
    calc Z ^ m = 1 * Z ^ m := (one_mul _).symm
      _ ≤ (3 * L * Z) * Z ^ m := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  have h2 : Z ^ (m + 1) ≤ (3 * L) ^ u' * Z ^ (m + 1 + u') := by
    have : 1 ≤ ((3 * L) * Z) ^ u' := one_le_pow₀ (by
      rw [div_le_iff₀ (by positivity)] at hZ; linarith)
    calc Z ^ (m + 1) = 1 * Z ^ (m + 1) := (one_mul _).symm
      _ ≤ ((3 * L) * Z) ^ u' * Z ^ (m + 1) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have h3 : Z ^ (m + 1 + u') ≤ 10 * √u₀ * F * ν := by
    rw [div_le_iff₀ hF, one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)] at hν
    linarith
  have hE : (4 * u₀ - 1 : ℕ) * Z ^ m + Z ^ (m + 1) ≤
      (3 * L * (4 * u₀) + 1) * ((3 * L) ^ u' * (10 * √u₀ * F * ν)) := by
    have e1 : ((4 * u₀ - 1 : ℕ) : ℝ) * Z ^ m + Z ^ (m + 1) ≤
        (3 * L * ((4 * u₀ - 1 : ℕ) : ℝ) + 1) * Z ^ (m + 1) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hK0]
    refine e1.trans ?_
    have e2 : Z ^ (m + 1) ≤ (3 * L) ^ u' * (10 * √u₀ * F * ν) :=
      h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    have e3 : 3 * L * ((4 * u₀ - 1 : ℕ) : ℝ) + 1 ≤ 3 * L * (4 * u₀) + 1 := by
      nlinarith
    exact mul_le_mul e3 e2 (by positivity) (by positivity)
  have hfac : ((u' + 1).factorial : ℝ) ≤ ((u' + 1 : ℕ) : ℝ) ^ u' := by
    exact_mod_cast factorial_succ_le_pow u'
  have hR3 : 1 / (2 * R + 1) * (3 * R) ≤ 3 / 2 := by
    rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hnN : (0 : ℝ) ≤ ν := by
    have : 0 ≤ 1 / (10 * √u₀) * Z ^ (m + 1 + u') / F := by positivity
    linarith
  -- the final constant
  have hconst : 15 * √u₀ * (3 * L * (4 * u₀) + 1) ≤ lnN ^ 3 := by
    have hu0N : (u₀ : ℝ) ≤ lnN := by nlinarith
    have hsqu : √u₀ ≤ u₀ := by
      have h1u : (1 : ℝ) ≤ u₀ := by exact_mod_cast hu₀
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hLu : 3 * L * (4 * u₀) ≤ 3 * lnN := by nlinarith
    have h1u : (1 : ℝ) ≤ u₀ := by exact_mod_cast hu₀
    nlinarith [sq_nonneg lnN]
  have hpow : (3 * ((u' : ℝ) + 1) * L) ^ u' = ((u' : ℝ) + 1) ^ u' * (3 * L) ^ u' := by
    rw [show 3 * ((u' : ℝ) + 1) * L = ((u' : ℝ) + 1) * (3 * L) by ring, mul_pow]
  have hfac' : ((u' + 1).factorial : ℝ) ≤ ((u' : ℝ) + 1) ^ u' := by
    exact_mod_cast hfac
  set E : ℝ := ((4 * u₀ - 1 : ℕ) : ℝ) * Z ^ m + Z ^ (m + 1) with hEdef
  have hE0 : 0 ≤ E := by positivity
  have hmain : 1 / (2 * R + 1) * (((u' + 1).factorial : ℝ) / F * (3 * R * σ * E)) ≤
      (3 / 2) * (((u' : ℝ) + 1) ^ u' / F) * σ *
        ((3 * L * (4 * u₀) + 1) * ((3 * L) ^ u' * (10 * √u₀ * F * ν))) := by
    calc 1 / (2 * R + 1) * (((u' + 1).factorial : ℝ) / F * (3 * R * σ * E))
        = (1 / (2 * R + 1) * (3 * R)) * (((u' + 1).factorial : ℝ) / F) * σ * E := by ring
      _ ≤ (3 / 2) * (((u' : ℝ) + 1) ^ u' / F) * σ *
          ((3 * L * (4 * u₀) + 1) * ((3 * L) ^ u' * (10 * √u₀ * F * ν))) := by
        gcongr
  refine hmain.trans ?_
  have hrest : 0 ≤ (3 * ((u' : ℝ) + 1) * L) ^ u' * σ * ν := by positivity
  calc (3 / 2) * (((u' : ℝ) + 1) ^ u' / F) * σ *
        ((3 * L * (4 * u₀) + 1) * ((3 * L) ^ u' * (10 * √u₀ * F * ν)))
      = (15 * √u₀ * (3 * L * (4 * u₀) + 1)) *
          ((3 * ((u' : ℝ) + 1) * L) ^ u' * σ * ν) := by
        rw [hpow]; field_simp; ring
    _ ≤ lnN ^ 3 * ((3 * ((u' : ℝ) + 1) * L) ^ u' * σ * ν) :=
        mul_le_mul_of_nonneg_right hconst hrest
    _ = _ := by ring

end IntegerFactorization
