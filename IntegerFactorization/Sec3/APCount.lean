import IntegerFactorization.Sec3.RepCount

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

theorem goodT_card (y u' P' m z R : ℕ) (hP : 0 < P') (hm : 1 ≤ m) (hz : 0 < z)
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

end APCount

end IntegerFactorization
