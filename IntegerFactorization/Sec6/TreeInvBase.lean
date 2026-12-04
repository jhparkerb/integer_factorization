module

public import IntegerFactorization.Sec6.Descent

@[expose] public section

/-!
# A gcd fact for the descent invariants

`int_gcd_eq_one_of`: a gcd with `N` that is neither proper nor `N` is `1`.
-/

namespace IntegerFactorization
open Real

theorem int_gcd_eq_one_of {x : ℤ} {N : ℕ} (hN : 0 < N)
    (h1 : ¬ (1 < Int.gcd x N ∧ Int.gcd x N < N)) (h2 : ¬ Int.gcd x N = N) :
    Int.gcd x N = 1 := by
  have hd : Int.gcd x N ∣ N := Int.ofNat_dvd.1 (Int.gcd_dvd_right _ _)
  have hle : Int.gcd x N ≤ N := Nat.le_of_dvd hN hd
  have hpos : 0 < Int.gcd x N := by
    rcases Nat.eq_zero_or_pos (Int.gcd x N) with h0 | h0
    · rw [h0] at hd; exact absurd (Nat.eq_zero_of_zero_dvd hd) (by omega)
    · exact h0
  omega

end IntegerFactorization
