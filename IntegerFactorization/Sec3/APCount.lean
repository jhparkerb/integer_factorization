module

public import IntegerFactorization.Sec3.Weight

@[expose] public section

/-!
# Counting `w` along an arithmetic progression (proof of L3.5(4)(b), PDF p. 23)

Pure counting: the sum of the weights `w_{y,u₀}(z + m t)`, `|t| ≤ R`, is bounded by
splitting each representation into a head `(m₁, p₁, …, p_{u'})` (at most `(u'+1)!` choices for a
given product) and a tail `(p_{u'+1}, …, p_{4u₀-1})` whose product `P'` must divide `z + m t`.
-/

namespace IntegerFactorization

open Finset

namespace APCount

/-- Integers `t ∈ [-R, R]` in one residue class mod `P'` (coprime to `m`): at most
`2R/P' + 1` of them. -/
theorem ap_card_aux (P' m z R : ℕ) (hP : 0 < P') (hcop : Nat.Coprime P' m) (A : Finset ℤ)
    (hA : ∀ t ∈ A, t ∈ Icc (-(R : ℤ)) R ∧ (P' : ℤ) ∣ (z : ℤ) + m * t) :
    (A.card : ℝ) ≤ 2 * R / P' + 1 := by
  rcases A.eq_empty_or_nonempty with he | hne
  · rw [he]; simp only [card_empty, Nat.cast_zero]; positivity
  set t0 := A.min' hne with ht0
  have h0 : t0 ∈ A := A.min'_mem hne
  have hdvd : ∀ t ∈ A, (P' : ℤ) ∣ t - t0 := by
    intro t ht
    have h1 := (hA t ht).2
    have h2 := (hA t0 h0).2
    have h3 : (P' : ℤ) ∣ (m : ℤ) * (t - t0) := by
      have := dvd_sub h1 h2
      convert this using 1; ring
    have hc : IsCoprime (P' : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
    exact hc.dvd_of_dvd_mul_left h3
  have hle : ∀ t ∈ A, t0 ≤ t := fun t ht => A.min'_le t ht
  have hPz : (0 : ℤ) < P' := by exact_mod_cast hP
  have hcard : A.card ≤ (Icc (0 : ℤ) (((2 * R / P' : ℕ)) : ℤ)).card := by
    refine card_le_card_of_injOn (fun t => (t - t0) / P') ?_ ?_
    · intro t ht
      have ht' : t ∈ A := ht
      rw [Finset.mem_coe, mem_Icc]
      refine ⟨Int.ediv_nonneg (by linarith [hle t ht']) hPz.le, ?_⟩
      have hb := (mem_Icc.1 (hA t ht').1).2
      have hb0 := (mem_Icc.1 (hA t0 h0).1).1
      have : (t - t0) / (P' : ℤ) ≤ ((2 * R : ℕ) : ℤ) / (P' : ℤ) :=
        Int.ediv_le_ediv hPz (by push_cast; linarith)
      rw [← Int.natCast_div] at this
      exact this
    · intro a ha b hb hab
      have e1 := Int.ediv_mul_cancel (hdvd a ha)
      have e2 := Int.ediv_mul_cancel (hdvd b hb)
      simp only at hab
      rw [hab] at e1
      linarith
  have hc2 : (Icc (0 : ℤ) (((2 * R / P' : ℕ)) : ℤ)).card = 2 * R / P' + 1 := by
    rw [Int.card_Icc]
    generalize 2 * R / P' = n
    omega
  rw [hc2] at hcard
  have : ((2 * R / P' : ℕ) : ℝ) ≤ 2 * R / P' := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 * R) (n := P')
    simpa using this
  calc (A.card : ℝ) ≤ ((2 * R / P' + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * R / P' + 1 := by push_cast; linarith


/-- The `t ∈ [-R, R]` for which the tail product `P'` divides `z + m t` and the head
`(z + m t)/P'` is large enough to have a representation. -/
def goodT (y u' P' m z R : ℕ) : Finset ℤ :=
  (Icc (-(R : ℤ)) R).filter fun t =>
    (P' : ℤ) ∣ (z : ℤ) + m * t ∧ (y : ℤ) ^ (u' + 1) * P' ≤ 2 ^ (u' + 1) * ((z : ℤ) + m * t)

theorem goodT_card (y u' P' m z R : ℕ) (hP : 0 < P') (_hm : 1 ≤ m) (hz : 0 < z)
    (hp : ∀ p : ℕ, p.Prime → p ∣ P' → ¬ (p ∣ m ∧ p ∣ z)) (hH : 4 * m * R ≤ z)
    (hcap : 3 * (z : ℝ) ≤ R * ((y : ℝ) / 2) ^ (u' + 1)) :
    ((goodT y u' P' m z R).card : ℝ) ≤ 4 * R / P' := by
  rcases (goodT y u' P' m z R).eq_empty_or_nonempty with he | ⟨t0, ht0⟩
  · rw [he]; simp only [card_empty, Nat.cast_zero]; positivity
  unfold goodT at ht0
  rw [mem_filter, mem_Icc] at ht0
  obtain ⟨⟨hl, hr⟩, hd, hlt⟩ := ht0
  have hcop : Nat.Coprime P' m := by
    refine Nat.coprime_of_dvd fun p hpp hpP hpm => hp p hpp hpP ⟨hpm, ?_⟩
    have h1 : (p : ℤ) ∣ (z : ℤ) + m * t0 := (Int.natCast_dvd_natCast.2 hpP).trans hd
    have h2 : (p : ℤ) ∣ (m : ℤ) * t0 := (Int.natCast_dvd_natCast.2 hpm).mul_right _
    have := dvd_sub h1 h2
    rw [add_sub_cancel_right] at this
    exact_mod_cast this
  have hcard := ap_card_aux P' m z R hP hcop (goodT y u' P' m z R) fun t ht => by
    unfold goodT at ht
    rw [mem_filter] at ht
    exact ⟨ht.1, ht.2.1⟩
  have hPr : (0 : ℝ) < P' := by exact_mod_cast hP
  have hR : (0 : ℝ) < R := by
    have : (0 : ℝ) < 3 * z := by exact_mod_cast (by omega : 0 < 3 * z)
    by_contra hneg
    have : (R : ℝ) = 0 := le_antisymm (not_lt.1 hneg) (Nat.cast_nonneg _)
    rw [this] at hcap; linarith
  have hz3 : (0 : ℝ) < 3 * z := by exact_mod_cast (by omega : 0 < 3 * z)
  have hy2 : (0 : ℝ) < ((y : ℝ) / 2) ^ (u' + 1) := by
    have h0 : (0 : ℝ) ≤ ((y : ℝ) / 2) ^ (u' + 1) := by positivity
    rcases h0.eq_or_lt with h | h
    · rw [← h] at hcap; linarith
    · exact h
  set Y : ℝ := ((y : ℝ) / 2) ^ (u' + 1) with hY
  have hlt' : (y : ℝ) ^ (u' + 1) * P' ≤ 2 ^ (u' + 1) * ((z : ℝ) + m * t0) := by
    exact_mod_cast hlt
  have hyY : (y : ℝ) ^ (u' + 1) = 2 ^ (u' + 1) * Y := by
    rw [hY, div_pow]; field_simp
  rw [hyY, mul_assoc] at hlt'
  have h2pos : (0 : ℝ) < 2 ^ (u' + 1) := by positivity
  have hlt2 := le_of_mul_le_mul_left hlt' h2pos
  have hmt : (m : ℝ) * t0 ≤ m * R := by
    have : (t0 : ℝ) ≤ R := by exact_mod_cast hr
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
  have hH' : 4 * (m : ℝ) * R ≤ z := by exact_mod_cast hH
  have hPR : (P' : ℝ) ≤ 5 * R / 12 := by
    have h5 : Y * P' ≤ 5 / 4 * z := by nlinarith only [hlt2, hmt, hH']
    have h6 : Y * P' ≤ 5 / 12 * R * Y := by nlinarith only [h5, hcap]
    have : (P' : ℝ) * Y ≤ (5 * R / 12) * Y := by nlinarith only [h6]
    exact le_of_mul_le_mul_right this hy2
  have h1 : 1 ≤ 2 * (R : ℝ) / P' := by
    rw [le_div_iff₀ hPr]; linarith
  calc ((goodT y u' P' m z R).card : ℝ) ≤ 2 * R / P' + 1 := hcard
    _ ≤ 4 * R / P' := by
      have : 4 * (R : ℝ) / P' = 2 * (2 * R / P') := by ring
      linarith

section split

variable {y N0 u' : ℕ}

/-- The first `u'` coordinates. -/
def idx1 (hu : u' ≤ N0) (i : Fin u') : Fin N0 := ⟨i, lt_of_lt_of_le i.2 hu⟩

/-- The last `N0 - u'` coordinates. -/
def idx2 (hu : u' ≤ N0) (j : Fin (N0 - u')) : Fin N0 := ⟨u' + j, by omega⟩

theorem prod_split (hu : u' ≤ N0) (f : Fin N0 → ℕ) :
    ∏ i, f i = (∏ i : Fin u', f (idx1 hu i)) * ∏ j : Fin (N0 - u'), f (idx2 hu j) := by
  set g : ℕ → ℕ := fun i => if h : i < N0 then f ⟨i, h⟩ else 1 with hg
  have e0 : ∏ i, f i = ∏ i ∈ range N0, g i := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact prod_congr rfl fun i _ => by simp [hg]
  have e1 : ∏ i : Fin u', f (idx1 hu i) = ∏ i ∈ range u', g i := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact prod_congr rfl fun i _ => by
      have : (i : ℕ) < N0 := lt_of_lt_of_le i.2 hu
      simp [hg, idx1, this]
  have e2 : ∏ j : Fin (N0 - u'), f (idx2 hu j) = ∏ j ∈ range (N0 - u'), g (u' + j) := by
    rw [← Fin.prod_univ_eq_prod_range (fun j => g (u' + j))]
    exact prod_congr rfl fun j _ => by
      have : u' + (j : ℕ) < N0 := by omega
      simp [hg, idx2, this]
  rw [e0, e1, e2, ← Finset.prod_range_add g u' (N0 - u')]
  rw [Nat.add_sub_cancel' hu]


open Weight in
theorem head_ineq (hu : u' ≤ N0) {n : ℕ} {x : ℕ × (Fin N0 → ℕ)} (hx : x ∈ Head.headReps y N0 n) :
    y ^ (u' + 1) ≤ 2 ^ (u' + 1) * (x.1 * ∏ i : Fin u', x.2 (idx1 hu i)) := by
  obtain ⟨h1, h2, -⟩ := Head.mem_reps.1 hx
  have hm := mem_ints.1 h1
  have hp : ∀ i : Fin u', y ≤ 2 * x.2 (idx1 hu i) := fun i => (mem_primes.1 (h2 _)).2.1.le
  have : y ^ u' ≤ 2 ^ u' * ∏ i : Fin u', x.2 (idx1 hu i) := by
    calc y ^ u' = ∏ _i : Fin u', y := by simp
      _ ≤ ∏ i : Fin u', (2 * x.2 (idx1 hu i)) := prod_le_prod fun i _ => hp i
      _ = 2 ^ u' * ∏ i : Fin u', x.2 (idx1 hu i) := by rw [prod_mul_distrib]; simp
  calc y ^ (u' + 1) = y * y ^ u' := pow_succ' _ _
    _ ≤ (2 * x.1) * (2 ^ u' * ∏ i : Fin u', x.2 (idx1 hu i)) :=
        Nat.mul_le_mul hm.1.le this
    _ = _ := by ring

open Weight in
theorem head_split_prod (hu : u' ≤ N0) {n : ℕ} {x : ℕ × (Fin N0 → ℕ)}
    (hx : x ∈ Head.headReps y N0 n) :
    n = (x.1 * ∏ i : Fin u', x.2 (idx1 hu i)) * ∏ j : Fin (N0 - u'), x.2 (idx2 hu j) := by
  obtain ⟨-, -, h3⟩ := Head.mem_reps.1 hx
  rw [← h3, prod_split hu, mul_assoc]

open Weight in
theorem headReps_split (hy : 4 ≤ y) (hu : u' ≤ N0) (n : ℕ) :
    (Head.headReps y N0 n).card ≤
      ∑ q ∈ Fintype.piFinset (fun _ : Fin (N0 - u') => dyadicPrimes y),
        if (∏ i, q i) ∣ n ∧ y ^ (u' + 1) * ∏ i, q i ≤ 2 ^ (u' + 1) * n
          then (u' + 1).factorial else 0 := by
  classical
  set τ : ℕ × (Fin N0 → ℕ) → (Fin (N0 - u') → ℕ) := fun x j => x.2 (idx2 hu j) with hτ
  rw [Finset.card_eq_sum_card_fiberwise (f := τ)
    (t := Fintype.piFinset (fun _ : Fin (N0 - u') => dyadicPrimes y)) ?_]
  · refine Finset.sum_le_sum fun q hq => ?_
    have hqp : ∀ j, q j ∈ dyadicPrimes y := Fintype.mem_piFinset.1 hq
    have hpos : 0 < ∏ i, q i := Finset.prod_pos fun i _ => (mem_primes.1 (hqp i)).1.pos
    split_ifs with hc
    · calc ((Head.headReps y N0 n).filter fun x => τ x = q).card
          ≤ (Head.headReps y u' (n / ∏ i, q i)).card := by
            refine card_le_card_of_injOn (fun x => (x.1, fun i => x.2 (idx1 hu i))) ?_ ?_
            · intro x hx
              rw [Finset.mem_coe, mem_filter] at hx
              obtain ⟨hx, hq⟩ := hx
              obtain ⟨h1, h2, -⟩ := Head.mem_reps.1 hx
              rw [Finset.mem_coe, Head.mem_reps]
              refine ⟨h1, fun i => h2 _, ?_⟩
              have e := head_split_prod hu hx
              have hq' : (∏ j : Fin (N0 - u'), x.2 (idx2 hu j)) = ∏ i, q i := by
                rw [← hq]
              rw [hq'] at e
              show x.1 * ∏ i : Fin u', x.2 (idx1 hu i) = n / ∏ i, q i
              rw [e, Nat.mul_div_cancel _ hpos]
            · intro x hx x' hx' hxx
              rw [Finset.mem_coe, mem_filter] at hx hx'
              have h1 : x.1 = x'.1 := (Prod.mk.inj hxx).1
              have h2 : ∀ i : Fin u', x.2 (idx1 hu i) = x'.2 (idx1 hu i) := fun i =>
                congrFun (Prod.mk.inj hxx).2 i
              have h3 : ∀ j : Fin (N0 - u'), x.2 (idx2 hu j) = x'.2 (idx2 hu j) := fun j =>
                (congrFun hx.2 j).trans (congrFun hx'.2 j).symm
              refine Prod.ext h1 (funext fun i => ?_)
              by_cases hi : (i : ℕ) < u'
              · exact h2 ⟨i, hi⟩
              · have := h3 ⟨i - u', by omega⟩
                have e : idx2 hu ⟨i - u', by omega⟩ = i := Fin.ext (by simp [idx2]; omega)
                rwa [e] at this
        _ ≤ _ := Head.headReps_card_le hy
    · refine Nat.le_zero.2 (Finset.card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx hxq => hc ?_))
      have e := head_split_prod hu hx
      have hq' : (∏ j : Fin (N0 - u'), x.2 (idx2 hu j)) = ∏ i, q i := by rw [← hxq]
      rw [hq'] at e
      refine ⟨Dvd.intro_left _ e.symm, ?_⟩
      calc y ^ (u' + 1) * ∏ i, q i
          ≤ (2 ^ (u' + 1) * (x.1 * ∏ i : Fin u', x.2 (idx1 hu i))) * ∏ i, q i :=
            Nat.mul_le_mul_right _ (head_ineq hu hx)
        _ = 2 ^ (u' + 1) * n := by rw [e]; ring
  · intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    exact (Head.mem_reps.1 (Finset.mem_coe.1 hx)).2.1 _

end split

open Weight in
/-- **L3.5(4)(b), counting step** (PDF p. 23): the weights summed along the progression
`z + m t`, `|t| ≤ R`. -/
theorem sum_weight_AP (y u0 u' m z R : ℕ) (hy : 4 ≤ y) (hu' : u' ≤ 4 * u0 - 1) (hm : 1 ≤ m)
    (hz : 0 < z) (hp : ∀ p : ℕ, p.Prime → y < 2 * p → ¬ (p ∣ m ∧ p ∣ z))
    (hH : 4 * m * R ≤ z) (hcap : 3 * (z : ℝ) ≤ R * ((y : ℝ) / 2) ^ (u' + 1)) :
    ∑ t ∈ Icc (-(R : ℤ)) R, ((weight y u0 ((z : ℤ) + m * t).toNat : ℕ) : ℝ) ≤
      (u' + 1).factorial * (4 * R) *
        ∑ q ∈ Fintype.piFinset (fun _ : Fin (4 * u0 - 1 - u') => dyadicPrimes y),
          (1 : ℝ) / ((∏ i, q i : ℕ) : ℝ) := by
  classical
  set Q := Fintype.piFinset (fun _ : Fin (4 * u0 - 1 - u') => dyadicPrimes y) with hQ
  have hpos : ∀ t ∈ Icc (-(R : ℤ)) R, 0 < (z : ℤ) + m * t := by
    intro t ht
    rw [mem_Icc] at ht
    have h1 : (4 : ℤ) * m * R ≤ z := by exact_mod_cast hH
    have h2 : (m : ℤ) * (-(R : ℤ)) ≤ m * t := mul_le_mul_of_nonneg_left ht.1 (by positivity)
    have hz' : (0 : ℤ) < z := by exact_mod_cast hz
    nlinarith only [h1, h2, hz']
  -- step 1: expand each weight
  have h1 : ∀ t ∈ Icc (-(R : ℤ)) R, ((weight y u0 ((z : ℤ) + m * t).toNat : ℕ) : ℝ) ≤
      ∑ q ∈ Q, if ((∏ i, q i : ℕ) : ℤ) ∣ (z : ℤ) + m * t ∧
          (y : ℤ) ^ (u' + 1) * (∏ i, q i : ℕ) ≤ 2 ^ (u' + 1) * ((z : ℤ) + m * t)
        then ((u' + 1).factorial : ℝ) else 0 := by
    intro t ht
    have hn := hpos t ht
    have := headReps_split (y := y) (N0 := 4 * u0 - 1) (u' := u') hy hu' ((z : ℤ) + m * t).toNat
    have h2 : ((weight y u0 ((z : ℤ) + m * t).toNat : ℕ) : ℝ) ≤ ((∑ q ∈ Q,
        if (∏ i, q i) ∣ ((z : ℤ) + m * t).toNat ∧
          y ^ (u' + 1) * ∏ i, q i ≤ 2 ^ (u' + 1) * ((z : ℤ) + m * t).toNat
          then (u' + 1).factorial else 0 : ℕ) : ℝ) := by
      exact_mod_cast this
    refine h2.trans (le_of_eq ?_)
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Nat.cast_ite, Nat.cast_zero]
    have e : (((z : ℤ) + m * t).toNat : ℤ) = (z : ℤ) + m * t := Int.toNat_of_nonneg hn.le
    have hiff : ((∏ i, q i) ∣ ((z : ℤ) + m * t).toNat ∧
          y ^ (u' + 1) * ∏ i, q i ≤ 2 ^ (u' + 1) * ((z : ℤ) + m * t).toNat) ↔
        ((∏ i, q i : ℕ) : ℤ) ∣ (z : ℤ) + m * t ∧
          (y : ℤ) ^ (u' + 1) * (∏ i, q i : ℕ) ≤ 2 ^ (u' + 1) * ((z : ℤ) + m * t) := by
      rw [← e]
      constructor
      · rintro ⟨a, b⟩; exact ⟨Int.natCast_dvd_natCast.2 a, by exact_mod_cast b⟩
      · rintro ⟨a, b⟩; exact ⟨Int.natCast_dvd_natCast.1 a, by exact_mod_cast b⟩
    by_cases hc : ((∏ i, q i : ℕ) : ℤ) ∣ (z : ℤ) + m * t ∧
          (y : ℤ) ^ (u' + 1) * (∏ i, q i : ℕ) ≤ 2 ^ (u' + 1) * ((z : ℤ) + m * t)
    · rw [ite_eq_left (hiff.2 hc), ite_eq_left hc]
    · rw [ite_eq_right (fun h => hc (hiff.1 h)), ite_eq_right hc]
  -- step 2: swap the sums
  have h3 : ∀ q ∈ Q, (∑ t ∈ Icc (-(R : ℤ)) R,
      if ((∏ i, q i : ℕ) : ℤ) ∣ (z : ℤ) + m * t ∧
          (y : ℤ) ^ (u' + 1) * (∏ i, q i : ℕ) ≤ 2 ^ (u' + 1) * ((z : ℤ) + m * t)
        then ((u' + 1).factorial : ℝ) else 0) ≤
      (u' + 1).factorial * (4 * R * ((1 : ℝ) / ((∏ i, q i : ℕ) : ℝ))) := by
    intro q hq
    have hqp : ∀ j, q j ∈ dyadicPrimes y := Fintype.mem_piFinset.1 hq
    have hP : 0 < ∏ i, q i := Finset.prod_pos fun i _ => (mem_primes.1 (hqp i)).1.pos
    have hgood := goodT_card y u' (∏ i, q i) m z R hP hm hz (by
      intro p hpp hpd
      obtain ⟨i, -, hi⟩ := hpp.prime.exists_mem_finset_dvd hpd
      have hqi := mem_primes.1 (hqp i)
      have : p = q i := (Nat.prime_dvd_prime_iff_eq hpp hqi.1).1 hi
      subst this
      exact hp _ hpp hqi.2.1) hH hcap
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hset : (Icc (-(R : ℤ)) R).filter (fun t =>
        ((∏ i, q i : ℕ) : ℤ) ∣ (z : ℤ) + m * t ∧
          (y : ℤ) ^ (u' + 1) * (∏ i, q i : ℕ) ≤ 2 ^ (u' + 1) * ((z : ℤ) + m * t)) =
        goodT y u' (∏ i, q i) m z R := rfl
    rw [hset]
    calc ((goodT y u' (∏ i, q i) m z R).card : ℝ) * (u' + 1).factorial
        = (u' + 1).factorial * ((goodT y u' (∏ i, q i) m z R).card : ℝ) := mul_comm _ _
      _ ≤ (u' + 1).factorial * (4 * R * ((1 : ℝ) / ((∏ i, q i : ℕ) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        calc _ ≤ 4 * (R : ℝ) / ((∏ i, q i : ℕ) : ℝ) := hgood
          _ = _ := by ring
  calc ∑ t ∈ Icc (-(R : ℤ)) R, ((weight y u0 ((z : ℤ) + m * t).toNat : ℕ) : ℝ)
      ≤ ∑ t ∈ Icc (-(R : ℤ)) R, ∑ q ∈ Q, if ((∏ i, q i : ℕ) : ℤ) ∣ (z : ℤ) + m * t ∧
          (y : ℤ) ^ (u' + 1) * (∏ i, q i : ℕ) ≤ 2 ^ (u' + 1) * ((z : ℤ) + m * t)
        then ((u' + 1).factorial : ℝ) else 0 := Finset.sum_le_sum h1
    _ = ∑ q ∈ Q, ∑ t ∈ Icc (-(R : ℤ)) R, if ((∏ i, q i : ℕ) : ℤ) ∣ (z : ℤ) + m * t ∧
          (y : ℤ) ^ (u' + 1) * (∏ i, q i : ℕ) ≤ 2 ^ (u' + 1) * ((z : ℤ) + m * t)
        then ((u' + 1).factorial : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ q ∈ Q, (u' + 1).factorial * (4 * R * ((1 : ℝ) / ((∏ i, q i : ℕ) : ℝ))) :=
        Finset.sum_le_sum h3
    _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]; ring

end APCount

end IntegerFactorization
