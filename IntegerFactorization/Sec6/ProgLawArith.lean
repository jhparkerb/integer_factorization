import IntegerFactorization.Sec6.ProgLawProcs
import IntegerFactorization.Sec6.Phase
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Arithmetic of the `Factor` / `SingleSplit` programs (program-semantics work, Sec. 6)

Trial division on odd composites, and the worklist variant `Σ 3^{Ω(w)}`.
-/

namespace IntegerFactorization

open IntegerFactorization.Phase

theorem trialDivOut_cases {n lo hi step : ℤ} (hlo : 0 ≤ lo) (hstep : 0 ≤ step) :
    trialDivOut n lo hi step = [] ∨
      ∃ t : ℤ, trialDivOut n lo hi step = [t] ∧ lo ≤ t ∧ t ≤ hi ∧ t ∣ n := by
  classical
  unfold trialDivOut
  by_cases h : ∃ k : ℕ, lo + k * step ≤ hi ∧ (lo + k * step) ∣ n
  · right
    rw [dite_eq_left h]
    have := Nat.find_spec h
    refine ⟨_, rfl, ?_, this.1, this.2⟩
    have : (0 : ℤ) ≤ (Nat.find h : ℤ) * step := mul_nonneg (by positivity) hstep
    omega
  · left
    rw [dite_eq_right h]

theorem trialDivOut_le {n lo hi step : ℤ} (hstep : 0 ≤ step) (k0 : ℕ)
    (hk : lo + k0 * step ≤ hi) (hd : (lo + k0 * step) ∣ n) :
    ∃ t : ℤ, trialDivOut n lo hi step = [t] ∧ lo ≤ t ∧ t ≤ lo + k0 * step ∧ t ∣ n := by
  classical
  unfold trialDivOut
  have h : ∃ k : ℕ, lo + k * step ≤ hi ∧ (lo + k * step) ∣ n := ⟨k0, hk, hd⟩
  rw [dite_eq_left h]
  have hs := Nat.find_spec h
  have hmin : Nat.find h ≤ k0 := Nat.find_min' h ⟨hk, hd⟩
  refine ⟨_, rfl, ?_, ?_, hs.2⟩
  · have : (0 : ℤ) ≤ (Nat.find h : ℤ) * step := mul_nonneg (by positivity) hstep
    omega
  · have : (Nat.find h : ℤ) * step ≤ (k0 : ℤ) * step :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hmin) hstep
    omega

/-- The least prime factor `p` of an odd composite `m`: `3 ≤ p`, `p + 2 ≤ m`, `p ∣ m`, odd. -/
theorem odd_composite_minFac {m : ℕ} (hodd : Odd m) (hnp : ¬ m.Prime) (h2 : 2 ≤ m) :
    ∃ k0 : ℕ, ((3 : ℤ) + (k0 : ℤ) * 2) + 2 ≤ (m : ℤ) ∧ ((3 : ℤ) + (k0 : ℤ) * 2) ∣ (m : ℤ) := by
  set p := m.minFac with hp
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hlt : p < m := (Nat.not_prime_iff_minFac_lt h2).1 hnp
  have hpodd : Odd p := Odd.of_dvd_nat hodd hpm
  obtain ⟨q, hq⟩ := hpm
  have hqodd : Odd q := by
    rw [hq] at hodd
    exact (Nat.odd_mul.1 hodd).2
  have hq1 : q ≠ 1 := by
    rintro rfl
    omega
  obtain ⟨j, hj⟩ := hpodd
  obtain ⟨i, hi⟩ := hqodd
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      rw [hj] at hpp
      exact absurd hpp (by norm_num)
    · exact h
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; omega
    · exact h
  refine ⟨j - 1, ?_, ?_⟩
  · have : 3 * p ≤ m := by rw [hq]; nlinarith
    have h3 : (3 : ℤ) + ((j - 1 : ℕ) : ℤ) * 2 = (p : ℤ) := by omega
    rw [h3]
    omega
  · have h3 : (3 : ℤ) + ((j - 1 : ℕ) : ℤ) * 2 = (p : ℤ) := by omega
    rw [h3]
    exact ⟨q, by rw [hq]; push_cast; ring⟩

/-- Trial division by `3, 5, …` of an odd composite `m` up to `hi` outputs a proper divisor
(or nothing, if `hi < m - 2`). -/
theorem td_proper (m : ℕ) (hodd : Odd m) (hnp : ¬ m.Prime) (h2 : 2 ≤ m) (hi : ℤ) :
    (trialDivOut m 3 hi 2 = [] ∨ ∃ t : ℕ, trialDivOut m 3 hi 2 = [(t : ℤ)] ∧ Proper m t) ∧
    ((m : ℤ) - 2 ≤ hi → ∃ t : ℕ, trialDivOut m 3 hi 2 = [(t : ℤ)] ∧ Proper m t) := by
  have hb : (m : ℤ) - 2 ≤ hi → ∃ t : ℕ, trialDivOut m 3 hi 2 = [(t : ℤ)] ∧ Proper m t := by
    intro hh
    obtain ⟨k0, hk1, hk2⟩ := odd_composite_minFac hodd hnp h2
    obtain ⟨t, ht1, ht2, ht3, ht4⟩ := trialDivOut_le (n := (m : ℤ)) (lo := 3) (hi := hi)
      (step := 2) (by norm_num) k0 (by omega) hk2
    lift t to ℕ using (by omega)
    exact ⟨t, ht1, by omega, by omega, Int.natCast_dvd_natCast.1 ht4⟩
  refine ⟨?_, hb⟩
  by_cases hh : (m : ℤ) - 2 ≤ hi
  · exact Or.inr (hb hh)
  · rcases trialDivOut_cases (n := (m : ℤ)) (lo := 3) (hi := hi) (step := 2) (by norm_num)
      (by norm_num) with h | ⟨t, ht1, ht2, ht3, ht4⟩
    · exact Or.inl h
    · right
      lift t to ℕ using (by omega)
      exact ⟨t, ht1, by omega, by omega, Int.natCast_dvd_natCast.1 ht4⟩

/-- `m^k = w ≥ 2` forces `m ≥ 2`, `k ≥ 1`. -/
theorem perfPow_arith {m k w : ℕ} (h : m ^ k = w) (hw : 2 ≤ w) : 2 ≤ m ∧ 1 ≤ k := by
  refine ⟨?_, ?_⟩
  · by_contra hm
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h; omega
      · rw [zero_pow (by omega)] at h; omega
    · simp at h; omega
  · by_contra hk
    have : k = 0 := by omega
    subst this
    simp at h; omega

theorem pow_ge_mul {z k : ℕ} (hz : 2 ≤ z) (hk : 1 ≤ k) : k * z ≤ z ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [pow_succ]
    have h1 : k + 1 ≤ z ^ k := by nlinarith
    exact Nat.mul_le_mul_right z h1

/-- **The variant decreases**: replacing `m^k` by `k` copies of `d` and `q` (`m = d q`). -/
theorem variant_lt {d q k : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q) (hk : 1 ≤ k) :
    k * 3 ^ d.primeFactorsList.length + k * 3 ^ q.primeFactorsList.length <
      3 ^ ((d * q) ^ k).primeFactorsList.length := by
  have hΩ : ((d * q) ^ k).primeFactorsList.length =
      k * (d.primeFactorsList.length + q.primeFactorsList.length) := by
    have h1 := ArithmeticFunction.cardFactors_pow (m := d * q) (k := k)
    have h2 := ArithmeticFunction.cardFactors_mul (m := d) (n := q) (by omega) (by omega)
    simp only [ArithmeticFunction.cardFactors_apply] at h1 h2
    rw [h1, h2]
  rw [hΩ]
  set a := d.primeFactorsList.length
  set b := q.primeFactorsList.length
  have ha : 1 ≤ a := by
    have : d.primeFactorsList ≠ [] := by
      intro h; rw [Nat.primeFactorsList_eq_nil] at h; omega
    exact List.length_pos_iff.2 this
  have hb : 1 ≤ b := by
    have : q.primeFactorsList ≠ [] := by
      intro h; rw [Nat.primeFactorsList_eq_nil] at h; omega
    exact List.length_pos_iff.2 this
  have hx : 3 ≤ 3 ^ a := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hy : 3 ≤ 3 ^ b := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have hpow : 3 ^ (k * (a + b)) = (3 ^ a * 3 ^ b) ^ k := by
    rw [← pow_add, ← pow_mul, mul_comm]
  rw [hpow]
  have h1 : 3 ^ a + 3 ^ b < 3 ^ a * 3 ^ b := by nlinarith
  have h2 := pow_ge_mul (z := 3 ^ a * 3 ^ b) (k := k) (by nlinarith) hk
  nlinarith

end IntegerFactorization
