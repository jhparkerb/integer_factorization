import IntegerFactorization.Sec3.WeightProgSpec

/-!
# Polynomial bounds for the cost of the evaluator program

With `N = B + u₀ + 2`: `Fb ≤ 2^8 N⁴`, `Cs ≤ 2^30 N⁶`, `Ttot ≤ 2^36 N⁸`.
-/

namespace IntegerFactorization.WP

open Model

namespace Ctx

variable (cx : Ctx)

/-- `N = B + u₀ + 2`. -/
def N : ℕ := cx.B + cx.u + 2

theorem N_ge : 2 ≤ cx.N := by unfold N; omega

theorem W_eq : cx.W = 20 * cx.N ^ 3 := rfl

theorem size_Z : Nat.size cx.Z = cx.W + 1 := by unfold Z; exact Nat.size_pow

theorem wordW_le : wordW cx.Z ≤ 64 * cx.W + 65 := by
  unfold wordW
  rw [Nat.size_le]
  have h1 : cx.Z + 1 ≤ 2 ^ (cx.W + 1) := by
    unfold Z; rw [pow_succ]; have := Nat.one_le_two_pow (n := cx.W); omega
  calc (cx.Z + 1) ^ 64 ≤ (2 ^ (cx.W + 1)) ^ 64 := Nat.pow_le_pow_left h1 64
    _ = 2 ^ (64 * (cx.W + 1)) := by rw [← pow_mul]; ring_nf
    _ < 2 ^ (64 * cx.W + 65) := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem N3_ge : 8 ≤ cx.N ^ 3 := by
  have := cx.N_ge
  calc 8 = 2 ^ 3 := by norm_num
    _ ≤ cx.N ^ 3 := Nat.pow_le_pow_left this 3

theorem Fb_le : Fb cx.Z cx.La ≤ 256 * cx.N ^ 4 := by
  unfold Fb
  rw [cx.size_Z, W_eq]
  have hN := cx.N_ge
  have h3 := cx.N3_ge
  have hB : cx.B + 2 ≤ cx.N := by unfold N; omega
  unfold NR La
  have h4 : cx.N ^ 4 = cx.N * cx.N ^ 3 := by ring
  have h5 : (14 + (cx.B + 2)) * (20 * cx.N ^ 3 + 1 + 1) ≤ (8 * cx.N) * (21 * cx.N ^ 3) := by
    apply Nat.mul_le_mul <;> omega
  nlinarith

theorem Cs_le : Cs cx.Z cx.La ≤ 2 ^ 30 * cx.N ^ 6 := by
  have hF := cx.Fb_le
  have hW := cx.wordW_le
  have hN := cx.N_ge
  have h3 := cx.N3_ge
  unfold Cs
  rw [W_eq] at hW
  have h1 : wordW cx.Z + 1 ≤ 1300 * cx.N ^ 3 := by omega
  have h2 : (wordW cx.Z + 1) ^ 2 ≤ (1300 * cx.N ^ 3) ^ 2 := Nat.pow_le_pow_left h1 2
  have h6 : (1300 * cx.N ^ 3) ^ 2 = 1690000 * cx.N ^ 6 := by ring
  have h7 : cx.N ^ 4 ≤ cx.N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h8 : 1 ≤ cx.N ^ 6 := Nat.one_le_pow _ _ (by omega)
  nlinarith

theorem Ttot_le_c : Ttot cx ≤ Cs cx.Z cx.La * (40 * cx.N ^ 2) := by
  set c := Cs cx.Z cx.La with hc
  have hN := cx.N_ge
  have hK : cx.K ≤ cx.N := by have := cx.K_le; unfold N; omega
  have hu : cx.u ≤ cx.N := by unfold N; omega
  have hB : cx.B ≤ cx.N := by unfold N; omega
  have h1 : c * cx.K ≤ c * cx.N := Nat.mul_le_mul_left c hK
  have h2 : c * cx.u ≤ c * cx.N := Nat.mul_le_mul_left c hu
  have h3 : c * cx.B ≤ c * cx.N := Nat.mul_le_mul_left c hB
  have hTbody : Tbody cx ≤ c * (16 + 21 * cx.N) := by
    unfold Tbody Tin Tproc Tfac Tpow
    nlinarith
  have h4 : cx.K * (c + (Tbody cx + c)) ≤ cx.N * (c * (18 + 21 * cx.N)) := by
    apply Nat.mul_le_mul hK
    nlinarith
  unfold Ttot
  have h5 : c * cx.N ≤ c * cx.N ^ 2 := Nat.mul_le_mul_left c (by nlinarith)
  have h6 : c ≤ c * cx.N ^ 2 := by nlinarith
  nlinarith

theorem Ttot_le : Ttot cx ≤ 2 ^ 36 * cx.N ^ 8 := by
  have h := cx.Ttot_le_c
  have hC := cx.Cs_le
  calc Ttot cx ≤ Cs cx.Z cx.La * (40 * cx.N ^ 2) := h
    _ ≤ (2 ^ 30 * cx.N ^ 6) * (40 * cx.N ^ 2) := Nat.mul_le_mul_right _ hC
    _ ≤ 2 ^ 36 * cx.N ^ 8 := by
      have : (2 ^ 30 * cx.N ^ 6) * (40 * cx.N ^ 2) = 40 * 2 ^ 30 * cx.N ^ 8 := by ring
      rw [this]
      have : 40 * 2 ^ 30 ≤ 2 ^ 36 := by norm_num
      exact Nat.mul_le_mul_right _ this

end Ctx

end IntegerFactorization.WP
