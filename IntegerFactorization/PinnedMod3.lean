import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Pinning `f mod 3` (§1.2 item 2, §4)

The paper pins `f_c̃(X, 1) ≡ h₀(X) (mod 3)` with `h₀ ∈ 𝔽₃[X]` monic irreducible of degree
`d ≥ 2`, and claims that then `3 ∤ f(a, b)` for every primitive pair `(a, b)`.
We prove this (`three_not_dvd_homog`). Irreducibility over `ℚ` is the standard
`Polynomial.Monic.irreducible_of_irreducible_map`-type argument and is not repeated here.
-/

namespace IntegerFactorization

open Polynomial

/-- The binary form `f(a, b) = ∑_{i ≤ d} cᵢ aⁱ b^{d-i}`. -/
def homogEval (d : ℕ) (c : ℕ → ℤ) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (d + 1), c i * a ^ i * b ^ (d - i)

/-- The reduction `f(X, 1) mod 3`. -/
noncomputable def reduceMod3 (d : ℕ) (c : ℕ → ℤ) : (ZMod 3)[X] :=
  ∑ i ∈ Finset.range (d + 1), C (c i : ZMod 3) * X ^ i

theorem three_not_dvd_homog (d : ℕ) (c : ℕ → ℤ) (hd : 2 ≤ d)
    (hmonic : (c d : ZMod 3) = 1) (hirr : Irreducible (reduceMod3 d c))
    (a b : ℤ) (hab : IsCoprime a b) : ¬ (3 : ℤ) ∣ homogEval d c a b := by
  intro h3
  have h0 : ((homogEval d c a b : ℤ) : ZMod 3) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h3
  simp only [homogEval, Int.cast_sum, Int.cast_mul, Int.cast_pow] at h0
  by_cases hb : (b : ZMod 3) = 0
  · -- only the `i = d` term survives, giving `a^d ≡ 0`, so `3 ∣ a` and `3 ∣ b`.
    rw [Finset.sum_eq_single d] at h0
    · simp only [hmonic, one_mul, Nat.sub_self, pow_zero, mul_one] at h0
      have ha : (a : ZMod 3) = 0 := pow_eq_zero_iff (by omega) |>.1 h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb
      have := IsCoprime.isUnit_of_dvd' hab ha hb
      have : (3 : ℤ) ∣ 1 := isUnit_iff_dvd_one.1 this
      norm_num at this
    · intro i hi hid
      have : d - i ≠ 0 := by
        have := Finset.mem_range.1 hi; omega
      simp [hb, zero_pow this]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · -- `f(a,b) = b^d h₀(a/b)` and `h₀` has no roots.
    set r : ZMod 3 := (a : ZMod 3) * (b : ZMod 3)⁻¹
    have heval : (b : ZMod 3) ^ d * (reduceMod3 d c).eval r =
        ∑ i ∈ Finset.range (d + 1), (c i : ZMod 3) * (a : ZMod 3) ^ i * (b : ZMod 3) ^ (d - i) := by
      rw [reduceMod3, eval_finsetSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hid : i ≤ d := by have := Finset.mem_range.1 hi; omega
      simp only [eval_mul, eval_C, eval_pow, eval_X, r, mul_pow]
      have : (b : ZMod 3) ^ d = (b : ZMod 3) ^ (d - i) * (b : ZMod 3) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hid]
      rw [this, inv_pow]
      field_simp
    rw [← heval] at h0
    have hroot : (reduceMod3 d c).IsRoot r :=
      (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hb)
    have hdeg := Polynomial.degree_eq_one_of_irreducible_of_root hirr hroot
    -- but the degree is `d ≥ 2`
    have hnat : (reduceMod3 d c).natDegree = d := by
      rw [reduceMod3]
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · apply natDegree_sum_le_of_forall_le
        intro i hi
        exact (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.1 hi; omega)
      · rw [finsetSum_coeff, Finset.sum_eq_single d]
        · simp [hmonic]
        · intro i _ hid; simp [coeff_X_pow, Ne.symm hid]
        · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    rw [degree_eq_natDegree hirr.ne_zero, hnat] at hdeg
    have : d = 1 := by exact_mod_cast hdeg
    omega

end IntegerFactorization
