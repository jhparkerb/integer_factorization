module

public import IntegerFactorization.Sec3.APAsymptotic

@[expose] public section

/-!
# Counting lemmas for the tail-fixing argument of L3.5(4)(b) / L3.6(3) (PDF pp. 23, 26)

Representations `n = m₁ p₁ ⋯ p_{4u₀−1}` with the primes in a position set `T` fixed: there are at
most `(4u₀ − |T|)!` of them (they are rearrangements of one another); and `t ∈ [−R, R]` lying in
one residue class modulo `c` number at most `2R/c + 1`.
-/

namespace IntegerFactorization

open Real

namespace Weight

variable {u₀ : ℕ}

/-- The factor list of `x` with the positions in `T` deleted. -/
def restList (T : Finset (Fin (4 * u₀ - 1))) (x : ℕ × (Fin (4 * u₀ - 1) → ℕ)) : List ℕ :=
  x.1 :: ((Finset.univ \ T).sort (· ≤ ·)).map x.2

theorem ms_lst (T : Finset (Fin (4 * u₀ - 1))) (x : ℕ × (Fin (4 * u₀ - 1) → ℕ)) :
    (Multiset.ofList (lst x)) =
      Multiset.ofList (restList T x) + Multiset.map x.2 T.val := by
  have h1 : Multiset.ofList (List.ofFn x.2) = Multiset.map x.2 Finset.univ.val := by
    rw [Fin.univ_val_map]
  have h2 : (Finset.univ : Finset (Fin (4 * u₀ - 1))).val = (Finset.univ \ T).val + T.val := by
    rw [Finset.sdiff_val, Multiset.sub_add_cancel (Finset.val_le_iff.2 (Finset.subset_univ T))]
  have h3 : Multiset.ofList (((Finset.univ \ T).sort (· ≤ ·)).map x.2) =
      Multiset.map x.2 (Finset.univ \ T).val := by
    rw [← Multiset.map_coe, Finset.sort_eq]
  unfold lst restList
  rw [← Multiset.cons_coe, ← Multiset.cons_coe, h1, h2, Multiset.map_add, h3, Multiset.cons_add]

theorem restList_length (T : Finset (Fin (4 * u₀ - 1))) (x : ℕ × (Fin (4 * u₀ - 1) → ℕ)) :
    (restList T x).length = 4 * u₀ - 1 - T.card + 1 := by
  simp [restList, Finset.card_univ_sdiff]

/-- With the primes at positions `T` fixed, the representations of `n` are rearrangements of one
another: at most `(4u₀ − |T|)!` of them. -/
theorem fiber_card_le {y n : ℕ} (hy : 4 ≤ y) (T : Finset (Fin (4 * u₀ - 1)))
    (τ : Fin (4 * u₀ - 1) → ℕ) :
    ((weightReps y u₀ n).filter (fun x => ∀ j ∈ T, x.2 j = τ j)).card ≤
      (4 * u₀ - 1 - T.card + 1).factorial := by
  classical
  rcases ((weightReps y u₀ n).filter (fun x => ∀ j ∈ T, x.2 j = τ j)).eq_empty_or_nonempty with
    h | ⟨x0, hx0⟩
  · rw [h]; simp
  rw [Finset.mem_filter] at hx0
  calc ((weightReps y u₀ n).filter (fun x => ∀ j ∈ T, x.2 j = τ j)).card
      ≤ (restList T x0).permutations.toFinset.card := by
        apply Finset.card_le_card_of_injOn (restList T)
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_permutations]
          have hp := lst_perm hx.1 hx0.1 hy
          have hm := Multiset.coe_eq_coe.2 hp
          rw [ms_lst T x, ms_lst T x0] at hm
          have hT : Multiset.map x.2 T.val = Multiset.map x0.2 T.val := by
            apply Multiset.map_congr rfl
            intro j hj
            rw [hx.2 j hj, hx0.2 j hj]
          rw [hT] at hm
          exact Multiset.coe_eq_coe.1 (add_right_cancel hm)
        · intro x hx x' hx' hxx
          rw [Finset.mem_coe, Finset.mem_filter] at hx hx'
          simp only [restList, List.cons.injEq] at hxx
          obtain ⟨h1, h2⟩ := hxx
          refine Prod.ext h1 (funext fun j => ?_)
          by_cases hj : j ∈ T
          · rw [hx.2 j hj, hx'.2 j hj]
          · exact List.map_inj_left.1 h2 j (by simp [hj])
    _ ≤ (restList T x0).permutations.length := List.toFinset_card_le _
    _ = _ := by rw [List.length_permutations, restList_length]

theorem rep_split {y n : ℕ} {x : ℕ × (Fin (4 * u₀ - 1) → ℕ)} (hx : x ∈ weightReps y u₀ n)
    (T : Finset (Fin (4 * u₀ - 1))) :
    (∏ j ∈ T, x.2 j) * (x.1 * ∏ j ∈ Finset.univ \ T, x.2 j) = n := by
  have h := (mem_reps.1 hx).2.2
  rw [← h, ← Finset.prod_sdiff (Finset.subset_univ T) (f := x.2)]
  ring

theorem rep_lower {y n : ℕ} {x : ℕ × (Fin (4 * u₀ - 1) → ℕ)} (hx : x ∈ weightReps y u₀ n)
    (T : Finset (Fin (4 * u₀ - 1))) :
    ((y : ℝ) / 2) ^ ((Finset.univ \ T).card + 1) ≤
      (x.1 : ℝ) * ∏ j ∈ Finset.univ \ T, (x.2 j : ℝ) := by
  obtain ⟨h1, h2, -⟩ := mem_reps.1 hx
  have hm : (y : ℝ) / 2 ≤ x.1 := by
    have := (mem_ints.1 h1).1
    have : (y : ℝ) < 2 * x.1 := by exact_mod_cast this
    linarith
  have hp : ∀ j, (y : ℝ) / 2 ≤ x.2 j := by
    intro j
    have := (mem_primes.1 (h2 j)).2.1
    have : (y : ℝ) < 2 * x.2 j := by exact_mod_cast this
    linarith
  rw [pow_succ, mul_comm]
  apply mul_le_mul hm _ (by positivity) (by positivity)
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => hp j)

end Weight

/-- Integers of `[−R, R]` that are pairwise congruent mod `c` number at most `2R/c + 1`. -/
theorem card_pairwise_congr_le {R c : ℕ} (hc : 0 < c) (S : Finset ℤ)
    (hS : ∀ t ∈ S, -(R : ℤ) ≤ t ∧ t ≤ R) (hcl : ∀ a ∈ S, ∀ b ∈ S, (c : ℤ) ∣ a - b) :
    (S.card : ℝ) ≤ 2 * R / c + 1 := by
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  have hcard : S.card ≤ 2 * R / c + 1 := by
    have h := Finset.card_le_card_of_injOn (fun t : ℤ => ((t + R) / (c : ℤ)).toNat) (s := S)
      (t := Finset.range (2 * R / c + 1)) (by
        intro t ht
        have := hS t ht
        rw [Finset.mem_coe, Finset.mem_range]; beta_reduce
        have h1 : (t + R) / (c : ℤ) ≤ ((2 * R / c : ℕ) : ℤ) := by
          rw [show ((2 * R / c : ℕ) : ℤ) = (2 * R : ℤ) / (c : ℤ) by push_cast; rfl]
          exact Int.ediv_le_ediv hc' (by omega)
        have h2 := Int.toNat_le.2 h1
        omega) (by
        intro a ha b hb hab
        have haS := hS a ha
        have hbS := hS b hb
        have hA : 0 ≤ (a + R) / (c : ℤ) := Int.ediv_nonneg (by omega) hc'.le
        have hB : 0 ≤ (b + R) / (c : ℤ) := Int.ediv_nonneg (by omega) hc'.le
        have hq : (a + R) / (c : ℤ) = (b + R) / (c : ℤ) := by
          simpa only [Int.toNat_of_nonneg hA, Int.toNat_of_nonneg hB] using
            congrArg (fun k : ℕ => (k : ℤ)) hab
        have hm : (a + R) % (c : ℤ) = (b + R) % (c : ℤ) :=
          ((Int.modEq_iff_dvd.2 (by
            have := hcl b hb a ha
            have e : b + R - (a + R) = b - a := by ring
            rw [e]; exact this) : (a + R) ≡ (b + R) [ZMOD c])).symm.symm
        have e1 := Int.mul_ediv_add_emod (a + R) c
        have e2 := Int.mul_ediv_add_emod (b + R) c
        rw [hq, hm] at e1
        omega)
    simpa using h
  calc (S.card : ℝ) ≤ ((2 * R / c + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * R / c + 1 := by
        push_cast
        have := Nat.cast_div_le (α := ℝ) (m := 2 * R) (n := c)
        push_cast at this
        linarith

/-- Facts on `N_t = z₀ + mAP t` for `|t| ≤ R` when `4 mAP R ≤ z₀`. -/
theorem N_bounds {z₀ mAP R : ℕ} (hz : 4 * mAP * R ≤ z₀) {t : ℤ}
    (ht : t ∈ Finset.Icc (-(R : ℤ)) R) :
    3 * (z₀ : ℤ) ≤ 4 * ((z₀ : ℤ) + mAP * t) ∧ 4 * ((z₀ : ℤ) + mAP * t) ≤ 5 * z₀ := by
  rw [Finset.mem_Icc] at ht
  have h1 : (mAP : ℤ) * (-(R : ℤ)) ≤ mAP * t := mul_le_mul_of_nonneg_left ht.1 (by positivity)
  have h2 : (mAP : ℤ) * t ≤ mAP * R := mul_le_mul_of_nonneg_left ht.2 (by positivity)
  have h3 : (4 * mAP * R : ℤ) ≤ z₀ := by exact_mod_cast hz
  constructor <;> nlinarith

open Weight in
/-- A representation `x` of `N` with prescribed tail `τ` on `T` and `d ∣ x.1`: `d · ∏_T τ ∣ N`
and `∏_T τ · (y/2)^{|Tᶜ|+1} ≤ N`. -/
theorem rep_facts {y u₀ N d : ℕ} {T : Finset (Fin (4 * u₀ - 1))} {τ : Fin (4 * u₀ - 1) → ℕ}
    {x : ℕ × (Fin (4 * u₀ - 1) → ℕ)} (hx : x ∈ weightReps y u₀ N) (hτ : ∀ j ∈ T, x.2 j = τ j)
    (hd : d ∣ x.1) :
    d * ∏ j ∈ T, τ j ∣ N ∧
      (∏ j ∈ T, τ j : ℝ) * ((y : ℝ) / 2) ^ ((Finset.univ \ T).card + 1) ≤ N := by
  have hs := rep_split hx T
  have hp : ∏ j ∈ T, x.2 j = ∏ j ∈ T, τ j := Finset.prod_congr rfl hτ
  rw [hp] at hs
  constructor
  · obtain ⟨k, hk⟩ := hd
    exact ⟨k * ∏ j ∈ Finset.univ \ T, x.2 j, by rw [← hs, hk]; ring⟩
  · have hl := rep_lower hx T
    have hs' : ((∏ j ∈ T, τ j : ℕ) : ℝ) * ((x.1 : ℝ) * ∏ j ∈ Finset.univ \ T, (x.2 j : ℝ)) = N := by
      exact_mod_cast hs
    push_cast at hs'
    rw [← hs']
    exact mul_le_mul_of_nonneg_left hl (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)

open Weight in
/-- The `(t, x)` pairs with `x` a representation of `z₀ + mAP t`, tail `τ` on `T`, and `d ∣ x.1`
number at most `(u'+1)! · 3R/(d ∏_T τ)` (PDF p. 23 and p. 26: the integers `t` lie in one
residue class mod `d ∏_T τ`, and each `N_t` has at most `(u'+1)!` rearrangements). -/
theorem pair_count {y u₀ z₀ mAP R u' d : ℕ} {T : Finset (Fin (4 * u₀ - 1))}
    {τ : Fin (4 * u₀ - 1) → ℕ} (hy : 4 ≤ y) (hgy : 2 * Nat.gcd z₀ mAP < y) (hm : 1 ≤ mAP)
    (hR : 1 ≤ R) (hH : (2 * mAP * R : ℝ) ≤ z₀ / 2)
    (hw : 6 * mAP * (z₀ / (2 * mAP * R : ℝ)) ≤ ((y : ℝ) / 2) ^ u')
    (hu' : u' ≤ 4 * u₀ - 1) (hT : T.card = 4 * u₀ - 1 - u')
    (hτ : ∀ j ∈ T, τ j ∈ dyadicPrimes y) (hd1 : 1 ≤ d) (hdy : d ≤ y)
    (hdg : ∀ q : ℕ, q.Prime → q ∣ d → Nat.gcd z₀ mAP < q) :
    (∑ t ∈ Finset.Icc (-(R : ℤ)) R,
      (((weightReps y u₀ ((z₀ : ℤ) + mAP * t).toNat).filter
        fun x => (∀ j ∈ T, x.2 j = τ j) ∧ d ∣ x.1).card : ℝ)) ≤
      (u' + 1).factorial * (3 * R / ((d * ∏ j ∈ T, τ j : ℕ) : ℝ)) := by
  classical
  set c : ℕ := d * ∏ j ∈ T, τ j with hc
  have hτp : ∀ j ∈ T, (τ j).Prime := fun j hj => (mem_primes.1 (hτ j hj)).1
  have hc0 : 0 < c := Nat.mul_pos hd1 (Finset.prod_pos fun j hj => (hτp j hj).pos)
  have hz4 : 4 * mAP * R ≤ z₀ := by
    have : (4 * mAP * R : ℝ) ≤ z₀ := by linarith
    exact_mod_cast this
  set A : ℤ → Finset (ℕ × (Fin (4 * u₀ - 1) → ℕ)) := fun t =>
    (weightReps y u₀ ((z₀ : ℤ) + mAP * t).toNat).filter
      fun x => (∀ j ∈ T, x.2 j = τ j) ∧ d ∣ x.1 with hA
  set Ts : Finset ℤ := (Finset.Icc (-(R : ℤ)) R).filter fun t => (A t).Nonempty with hTs
  have hAle : ∀ t, ((A t).card : ℝ) ≤ if (A t).Nonempty then ((u' + 1).factorial : ℝ) else 0 := by
    intro t
    split_ifs with hne
    · have h1 : (A t).card ≤ ((weightReps y u₀ ((z₀ : ℤ) + mAP * t).toNat).filter
          (fun x : ℕ × (Fin (4 * u₀ - 1) → ℕ) => ∀ j ∈ T, x.2 j = τ j)).card := by
        apply Finset.card_le_card
        intro x hx
        rw [hA] at hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.1⟩
      have h2 := fiber_card_le (u₀ := u₀) (n := ((z₀ : ℤ) + mAP * t).toNat) hy T τ
      have h3 : 4 * u₀ - 1 - T.card + 1 = u' + 1 := by omega
      rw [h3] at h2
      exact_mod_cast h1.trans h2
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  have hsum : (∑ t ∈ Finset.Icc (-(R : ℤ)) R, ((A t).card : ℝ)) ≤
      (Ts.card : ℝ) * (u' + 1).factorial := by
    refine (Finset.sum_le_sum fun t _ => hAle t).trans ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hfac : (0 : ℝ) ≤ (u' + 1).factorial := Nat.cast_nonneg _
  refine hsum.trans ?_
  rcases Ts.eq_empty_or_nonempty with he | ⟨t0, ht0⟩
  · rw [he]; simp only [Finset.card_empty, Nat.cast_zero, zero_mul]; positivity
  rw [hTs, Finset.mem_filter] at ht0
  obtain ⟨ht0I, x0, hx0⟩ := ht0
  rw [hA] at hx0
  simp only [Finset.mem_filter] at hx0
  obtain ⟨hx0r, hx0τ, hx0d⟩ := hx0
  have hz0 : 0 < z₀ := by nlinarith
  have hNnn : ∀ t ∈ Finset.Icc (-(R : ℤ)) R, (0 : ℤ) ≤ (z₀ : ℤ) + mAP * t := by
    intro t ht
    have := (N_bounds hz4 ht).1
    have : (0 : ℤ) < z₀ := by exact_mod_cast hz0
    linarith [(N_bounds hz4 ht).1]
  -- divisibility
  have hdiv : ∀ t ∈ Ts, (c : ℤ) ∣ (z₀ : ℤ) + mAP * t := by
    intro t ht
    rw [hTs, Finset.mem_filter] at ht
    obtain ⟨htI, x, hx⟩ := ht
    rw [hA] at hx
    simp only [Finset.mem_filter] at hx
    obtain ⟨hxr, hxτ, hxd⟩ := hx
    have h1 := (rep_facts hxr hxτ hxd).1
    have h2 := Int.natCast_dvd_natCast.2 h1
    rwa [Int.toNat_of_nonneg (hNnn t htI)] at h2
  -- coprimality
  have hdiv0 := hdiv t0 (by rw [hTs, Finset.mem_filter]; exact ⟨ht0I, x0, by
    rw [hA]; simp only [Finset.mem_filter]; exact ⟨hx0r, hx0τ, hx0d⟩⟩)
  have hcop : Nat.Coprime c mAP := by
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqc : q ∣ c := hqd.trans (Nat.gcd_dvd_left _ _)
    have hqm : q ∣ mAP := hqd.trans (Nat.gcd_dvd_right _ _)
    have hqz : q ∣ z₀ := by
      have h1 : (q : ℤ) ∣ (z₀ : ℤ) + mAP * t0 :=
        (Int.natCast_dvd_natCast.2 hqc).trans hdiv0
      have h2 : (q : ℤ) ∣ (mAP : ℤ) * t0 := (Int.natCast_dvd_natCast.2 hqm).mul_right _
      have h3 := h1.sub h2
      rw [add_sub_cancel_right] at h3
      exact Int.natCast_dvd_natCast.1 h3
    have hqg : q ≤ Nat.gcd z₀ mAP :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hz0) (Nat.dvd_gcd hqz hqm)
    rcases (Nat.Prime.dvd_mul hq).1 hqc with h | h
    · exact absurd (hdg q hq h) (not_lt.2 hqg)
    · obtain ⟨j, hj, hqj⟩ := hq.prime.exists_mem_finset_dvd h
      have hqe : q = τ j := (Nat.prime_dvd_prime_iff_eq hq (hτp j hj)).1 hqj
      have := (mem_primes.1 (hτ j hj)).2.1
      rw [← hqe] at this
      omega
  -- spacing
  have hcl : ∀ a ∈ Ts, ∀ b ∈ Ts, (c : ℤ) ∣ a - b := by
    intro a ha b hb
    have hco : IsCoprime (c : ℤ) (mAP : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
    apply hco.dvd_of_dvd_mul_right
    have := (hdiv a ha).sub (hdiv b hb)
    have e : (z₀ : ℤ) + mAP * a - ((z₀ : ℤ) + mAP * b) = (a - b) * mAP := by ring
    rw [e] at this
    exact this
  -- size of `c`
  have hcR : (c : ℝ) ≤ R := by
    have hr := rep_facts hx0r hx0τ hx0d
    have hcard : (Finset.univ \ T).card = u' := by
      rw [Finset.card_univ_sdiff]; simp only [Fintype.card_fin]; omega
    rw [hcard] at hr
    have hNe : (((z₀ : ℤ) + mAP * t0).toNat : ℤ) = (z₀ : ℤ) + mAP * t0 :=
      Int.toNat_of_nonneg (hNnn t0 ht0I)
    have hN5 : 4 * (((z₀ : ℤ) + mAP * t0).toNat : ℝ) ≤ 5 * z₀ := by
      have := (N_bounds hz4 ht0I).2
      rw [← hNe] at this
      exact_mod_cast this
    have hy2 : (0 : ℝ) < (y : ℝ) / 2 := by
      have : (4 : ℝ) ≤ y := by exact_mod_cast hy
      linarith
    have hmR : (0 : ℝ) < mAP * R := by
      have h1 : (1 : ℝ) ≤ mAP := by exact_mod_cast hm
      have h2 : (1 : ℝ) ≤ R := by exact_mod_cast hR
      positivity
    have hw' : 3 * (z₀ : ℝ) ≤ R * ((y : ℝ) / 2) ^ u' := by
      have e : 6 * (mAP : ℝ) * (z₀ / (2 * mAP * R)) = 3 * z₀ / R := by
        have : (0 : ℝ) < R := by exact_mod_cast hR
        field_simp
        ring
      rw [e, div_le_iff₀ (by exact_mod_cast hR)] at hw
      linarith
    have hP0 : (0 : ℝ) ≤ ∏ j ∈ T, (τ j : ℝ) := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
    have hd' : (d : ℝ) ≤ y := by exact_mod_cast hdy
    have hcast : (c : ℝ) = d * ∏ j ∈ T, (τ j : ℝ) := by rw [hc]; push_cast; rfl
    have hz0r : (0 : ℝ) ≤ z₀ := Nat.cast_nonneg _
    have key : (c : ℝ) * ((y : ℝ) / 2) ^ u' ≤ R * ((y : ℝ) / 2) ^ u' := by
      have hpow : (0 : ℝ) < ((y : ℝ) / 2) ^ u' := pow_pos hy2 _
      calc (c : ℝ) * ((y : ℝ) / 2) ^ u'
          = d * ((∏ j ∈ T, (τ j : ℝ)) * ((y : ℝ) / 2) ^ u') := by rw [hcast]; ring
        _ ≤ y * ((∏ j ∈ T, (τ j : ℝ)) * ((y : ℝ) / 2) ^ u') :=
            mul_le_mul_of_nonneg_right hd' (by positivity)
        _ = 2 * ((∏ j ∈ T, (τ j : ℝ)) * ((y : ℝ) / 2) ^ (u' + 1)) := by ring
        _ ≤ 2 * (((z₀ : ℤ) + mAP * t0).toNat : ℝ) := by linarith [hr.2]
        _ ≤ 3 * z₀ := by linarith
        _ ≤ _ := hw'
    exact le_of_mul_le_mul_right key (pow_pos hy2 _)
  have hcard := card_pairwise_congr_le (R := R) hc0 Ts (by
    intro t ht
    rw [hTs, Finset.mem_filter, Finset.mem_Icc] at ht
    exact ht.1) hcl
  have hc0r : (0 : ℝ) < c := by exact_mod_cast hc0
  have : (Ts.card : ℝ) ≤ 3 * R / c := by
    refine hcard.trans ?_
    rw [div_add_one hc0r.ne', div_le_div_iff_of_pos_right hc0r]
    linarith
  calc (Ts.card : ℝ) * (u' + 1).factorial ≤ 3 * R / c * (u' + 1).factorial :=
        mul_le_mul_of_nonneg_right this hfac
    _ = _ := by ring

end IntegerFactorization
