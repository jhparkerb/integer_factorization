import IntegerFactorization.Sec3.APTail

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
    rw [if_pos hj] at this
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
        · rw [if_pos hj, if_pos hj, hD]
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
    rwa [if_pos hj] at this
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
        · rw [if_pos hj, if_pos hj]; exact h2 j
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

end IntegerFactorization
