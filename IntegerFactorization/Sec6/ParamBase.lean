module

public import IntegerFactorization.Sec6.TunedComp
import IntegerFactorization.AuditAttr

@[expose] public section

/-!
# The base quantities of `Params.ofN` from the §2.1 primitives (Lemma 2.8, PDF pp. 11-13)

`Sec6/ParamBComp.lean` computes `B(N₂)` and, on the way, `R₁ = ln̂ N₂`, `R₂ = ln̂ ln̂ N₂`,
`L̂₂` and `Λ̂_{1/3}`. This file computes the other base quantities of the Definition 2.7 record
that `StatedStepCosts.params` used to assert (`L̂₁`, `Λ̂_{2/3}`, `Υ̂`, `L̂₁^{1/4}`, `κ̂₀`), each
as a `Comp` that takes `R₁` and `R₂` as arguments (so a caller shares the one evaluation of
each), and proves that the integer it returns is the numerator of the field of `Params.ofN N₂`
on the grid `2^{-30}ℤ` (`2^{-P_log}ℤ` for `κ̂₀`).
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open _root_.IntegerFactorization.Comp LapCost
open Real FixedPoint ParamsVal

namespace ParamB

/-- The numerator of `L̂₁` on the grid `2^{−30}ℤ`. -/
def L1num (N : ℕ) : ℤ := (R1 N + 2 ^ (P0 N - 30 - 1)) / 2 ^ (P0 N - 30)

/-- `L̂₁ = L1num/2^30`. -/
theorem L1hVal_eq {N : ℕ} (hN : Nalg < N) : L1hVal N = ((L1num N : ℤ) : ℚ) / 2 ^ 30 := by
  have hN1 : 1 ≤ N := lt_of_le_of_lt (Nat.zero_le _) hN
  have hfl : ⌊lnNDy N * 2 ^ P0 N⌋ = R1 N := by
    rw [lnNDy_eq hN1, div_mul_cancel₀ _ (by positivity : ((2 : ℚ)) ^ P0 N ≠ 0)]
    exact Int.floor_intCast _
  rw [L1hVal, roundQ, hfl, roundDy_eq_div]
  rfl

theorem bok_lg {N : ℕ} (hN : Nalg < N) : BOK N (lg N) :=
  ⟨hN, one_le_lg N, lt_two_pow_lg N⟩

theorem R2_ge {N : ℕ} (hN : Nalg < N) : (2 : ℤ) ^ P0 N ≤ R2 N := by
  have h7 : (7 : ℚ) ≤ lnlnNDy N := by exact_mod_cast lnlnNDy_ge hN
  rw [lnlnNDy_eq hN, le_div_iff₀ (by positivity)] at h7
  have h1 : (2 : ℚ) ^ P0 N ≤ (R2 N : ℚ) := by
    have : (0 : ℚ) < 2 ^ P0 N := by positivity
    linarith
  exact_mod_cast h1

theorem R2_pos {N : ℕ} (hN : Nalg < N) : 0 < R2 N :=
  lt_of_lt_of_le (by positivity) (R2_ge hN)

/-- The numerator of `ln̂ N · ln̂ N · ln̂ ln̂ N` at scale `2^{3P₀}`, the argument of `Λ̂_{2/3}`'s
cube root. -/
def Anum23 (N : ℕ) : ℤ := R1 N * R1 N * R2 N

/-- The numerator of `Λ̂_{2/3}` on the grid `2^{−30}ℤ`. -/
def rt23 (N : ℕ) : ℕ := rootFloor 3 (Anum23 N / 2 ^ (3 * P0 N - 90)).toNat

theorem Anum23_nonneg (N : ℕ) : 0 ≤ Anum23 N := by
  have := R1_nonneg N
  have := R2_nonneg N
  unfold Anum23
  positivity

/-- `Λ̂_{2/3} = rt23/2^30`. -/
theorem Λ23hVal_eq {N : ℕ} (hN : Nalg < N) : Λ23hVal N = ((rt23 N : ℕ) : ℚ) / 2 ^ 30 := by
  have hN1 : 1 ≤ N := lt_of_le_of_lt (Nat.zero_le _) hN
  have harg : lnNDy N ^ 2 * lnlnNDy N = ((Anum23 N : ℤ) : ℚ) / 2 ^ (3 * P0 N) := by
    rw [lnNDy_eq hN1, lnlnNDy_eq hN]
    unfold Anum23
    push_cast
    rw [div_pow, div_mul_div_comm, ← pow_mul]
    congr 1
    · ring
    · ring
  have hs : 30 * 3 ≤ 3 * P0 N := by have := P0_ge N; omega
  rw [Λ23hVal, harg, rootDy_eq_num (Anum23_nonneg N) hs]
  rfl

set_option maxRecDepth 8000 in
theorem Anum23_le {N E : ℕ} (h : BOK N E) :
    Anum23 N ≤ 2 ^ (3 * P0 N + 3) *
      (((log2Floor N 1 + log2Floor (u1 N) (v1 N) + 4 : ℕ) : ℤ)) ^ 3 := by
  set m := ((log2Floor N 1 : ℕ) : ℤ) with hm
  set m2 := ((log2Floor (u1 N) (v1 N) : ℕ) : ℤ) with hm2
  have hKe : ((log2Floor N 1 + log2Floor (u1 N) (v1 N) + 4 : ℕ) : ℤ) = m + m2 + 4 := by
    rw [hm, hm2]; push_cast; ring
  rw [hKe]
  have hm0 : 0 ≤ m := by positivity
  have hm20 : 0 ≤ m2 := by positivity
  have h1 := R1_le_pow h
  have h2 := R2_le_pow h
  have h10 := R1_nonneg N
  have h20 := R2_nonneg N
  have hsq : R1 N * R1 N ≤ (2 ^ (P0 N + 1) * (m + 2)) * (2 ^ (P0 N + 1) * (m + 2)) :=
    mul_le_mul h1 h1 h10 (by positivity)
  have hstep : Anum23 N ≤
      ((2 ^ (P0 N + 1) * (m + 2)) * (2 ^ (P0 N + 1) * (m + 2))) * (2 ^ (P0 N + 1) * (m2 + 2)) := by
    unfold Anum23
    exact mul_le_mul hsq h2 h20 (by positivity)
  have hpow : ((2 ^ (P0 N + 1) * (m + 2)) * (2 ^ (P0 N + 1) * (m + 2)))
      * (2 ^ (P0 N + 1) * (m2 + 2)) = 2 ^ (3 * P0 N + 3) * ((m + 2) ^ 2 * (m2 + 2)) := by
    rw [show (3 * P0 N + 3) = (P0 N + 1) + ((P0 N + 1) + (P0 N + 1)) by omega, pow_add, pow_add]
    ring
  have hcube : (m + 2) ^ 2 * (m2 + 2) ≤ (m + m2 + 4) ^ 3 := by
    have ha : m + 2 ≤ m + m2 + 4 := by linarith
    have hb : m2 + 2 ≤ m + m2 + 4 := by linarith
    calc (m + 2) ^ 2 * (m2 + 2) ≤ (m + m2 + 4) ^ 2 * (m + m2 + 4) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) ha 2) hb (by linarith) (by positivity)
      _ = (m + m2 + 4) ^ 3 := by ring
  have hp3 : (0 : ℤ) ≤ 2 ^ (3 * P0 N + 3) := by positivity
  calc Anum23 N ≤ _ := hstep
    _ = 2 ^ (3 * P0 N + 3) * ((m + 2) ^ 2 * (m2 + 2)) := hpow
    _ ≤ 2 ^ (3 * P0 N + 3) * (m + m2 + 4) ^ 3 := mul_le_mul_of_nonneg_left hcube hp3

set_option maxRecDepth 8000 in
/-- The cube-root search of length `P₀ + 2 lg N₂ + 37` covers the operand of `Λ̂_{2/3}`. -/
theorem rootInput23_lt {N E : ℕ} (h : BOK N E) :
    Anum23 N / 2 ^ (3 * P0 N - 90) < 2 ^ ((P0 N + 2 * lg N + 37) * 3) := by
  set K := log2Floor N 1 + log2Floor (u1 N) (v1 N) + 4 with hKdef
  have hP := P0_ge N
  have hD : (0 : ℤ) < 2 ^ (3 * P0 N - 90) := by positivity
  have hA := Anum23_le h
  rw [← hKdef] at hA
  have he : (2 : ℤ) ^ (3 * P0 N + 3) = 2 ^ 93 * 2 ^ (3 * P0 N - 90) := by
    rw [← pow_add]; congr 1; omega
  have hdiv : Anum23 N / 2 ^ (3 * P0 N - 90) ≤ 2 ^ 93 * ((K : ℕ) : ℤ) ^ 3 := by
    have hkey : Anum23 N ≤ 2 ^ 93 * ((K : ℕ) : ℤ) ^ 3 * 2 ^ (3 * P0 N - 90) := by
      rw [show (2 : ℤ) ^ 93 * ((K : ℕ) : ℤ) ^ 3 * 2 ^ (3 * P0 N - 90)
        = 2 ^ (3 * P0 N + 3) * ((K : ℕ) : ℤ) ^ 3 by rw [he]; ring]
      exact hA
    calc Anum23 N / 2 ^ (3 * P0 N - 90)
        ≤ (2 ^ 93 * ((K : ℕ) : ℤ) ^ 3 * 2 ^ (3 * P0 N - 90)) / 2 ^ (3 * P0 N - 90) :=
          Int.ediv_le_ediv hD hkey
      _ = 2 ^ 93 * ((K : ℕ) : ℤ) ^ 3 := Int.mul_ediv_cancel _ (by positivity)
  have hm := m_lt_lgN h
  have hm2 := m2_lt_N h
  have hKle : K ≤ P0 N + 2 * lg N + 5 := by omega
  have hKp : K ^ 3 ≤ ((2 : ℕ) ^ (P0 N + 2 * lg N + 5)) ^ 3 :=
    Nat.pow_le_pow_left (le_trans hKle (le_two_pow _)) 3
  have he2 : ((2 : ℕ) ^ (P0 N + 2 * lg N + 5)) ^ 3 = 2 ^ (3 * P0 N + 6 * lg N + 15) := by
    rw [← pow_mul]; congr 1; ring
  have h1 : (2 : ℕ) ^ 93 * 2 ^ (3 * P0 N + 6 * lg N + 15) = 2 ^ (3 * P0 N + 6 * lg N + 108) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (2 : ℕ) ^ (3 * P0 N + 6 * lg N + 108) < 2 ^ ((P0 N + 2 * lg N + 37) * 3) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h3 : (2 : ℕ) ^ 93 * K ^ 3 ≤ 2 ^ 93 * 2 ^ (3 * P0 N + 6 * lg N + 15) :=
    Nat.mul_le_mul le_rfl (by omega)
  have hnat : (Anum23 N / 2 ^ (3 * P0 N - 90)).toNat < 2 ^ ((P0 N + 2 * lg N + 37) * 3) := by
    have : (Anum23 N / 2 ^ (3 * P0 N - 90)).toNat ≤ 2 ^ 93 * K ^ 3 := by
      rw [Int.toNat_le]; push_cast; exact hdiv
    omega
  have hq0 : 0 ≤ Anum23 N / 2 ^ (3 * P0 N - 90) :=
    Int.ediv_nonneg (Anum23_nonneg N) (by positivity)
  rw [← Int.toNat_of_nonneg hq0]
  exact_mod_cast hnat

/-- `R₁² R₂ < 2^{10 E + 252}`. -/
theorem Anum23_lt {N E : ℕ} (h : BOK N E) : Anum23 N < 2 ^ Xc E := by
  have h1 := mul_lt_pow_add (R1_nonneg N) (R1_nonneg N) (R1_lt_83 h) (R1_lt_83 h)
  have h2 := mul_lt_pow_add (mul_nonneg (R1_nonneg N) (R1_nonneg N)) (R2_nonneg N) h1
    (R2_lt_E h)
  unfold Anum23
  refine lt_of_lt_of_le h2 (two_pow_le ?_)
  unfold Xc; omega

theorem fits_Anum23 {N E : ℕ} (h : BOK N E) : (Anum23 N).natAbs < 2 ^ BE E :=
  fitsXc h.hE (Anum23_nonneg N) (Anum23_lt h)

/-- The integer `⌊R₁ 2^{90}/R₂⌋ = ⌊(ln̂ N₂/ln̂ ln̂ N₂) 2^{90}⌋`, the argument of `Υ̂`'s cube root
(`Υ̂ = rootDy 3 (ln̂ N₂ / ln̂ ln̂ N₂)`, the ratio of two dyadics of the same scale `2^{P₀}`). -/
def qUps (N : ℕ) : ℤ := R1 N * 2 ^ 90 / R2 N

/-- The numerator of `Υ̂` on the grid `2^{−30}ℤ`. -/
def rtU (N : ℕ) : ℕ := rootFloor 3 (qUps N / 2 ^ (90 - 30 * 3)).toNat

theorem qUps_nonneg (N : ℕ) : 0 ≤ qUps N := by
  have := R1_nonneg N
  have := R2_nonneg N
  unfold qUps
  positivity

/-- `Υ̂ = rtU/2^30`. -/
theorem ΥhVal_eq {N : ℕ} (hN : Nalg < N) : ΥhVal N = ((rtU N : ℕ) : ℚ) / 2 ^ 30 := by
  have hN1 : 1 ≤ N := lt_of_le_of_lt (Nat.zero_le _) hN
  have hR2 : (0 : ℤ) < R2 N := R2_pos hN
  have hR2q : (0 : ℚ) < (R2 N : ℚ) := by exact_mod_cast hR2
  have hratio : lnNDy N / lnlnNDy N = (R1 N : ℚ) / (R2 N : ℚ) := by
    rw [lnNDy_eq hN1, lnlnNDy_eq hN]
    field_simp
  have hfl : ⌊lnNDy N / lnlnNDy N * 2 ^ (30 * 3)⌋₊ = (qUps N).toNat := by
    rw [hratio, ← Int.floor_toNat]
    congr 1
    unfold qUps
    rw [Tuned.ediv_eq_rat_floor _ _ hR2]
    congr 1
    push_cast
    ring
  rw [ΥhVal, rootDy, hfl]
  unfold rtU
  rw [show 90 - 30 * 3 = 0 from rfl, pow_zero, Int.ediv_one]

/-- `R₂ ≥ 2^{P₀}` bounds the quotient: `q_U < 2^{lg N₂ + 92}`. -/
theorem qUps_lt {N E : ℕ} (h : BOK N E) : qUps N < 2 ^ (lg N + 92) := by
  have hN := h.hN
  have hR2 : (0 : ℤ) < R2 N := R2_pos hN
  have hge := R2_ge hN
  have hq0 := qUps_nonneg N
  have hmul : qUps N * R2 N ≤ R1 N * 2 ^ 90 := by
    unfold qUps; exact Int.ediv_mul_le _ hR2.ne'
  have hR1 := R1_lt_pow h
  have h1 : qUps N * 2 ^ P0 N ≤ qUps N * R2 N := mul_le_mul_of_nonneg_left hge hq0
  have h2 : R1 N * 2 ^ 90 < 2 ^ (P0 N + lg N + 2) * 2 ^ 90 :=
    mul_lt_mul_of_pos_right hR1 (by positivity)
  have h3 : (2 : ℤ) ^ (P0 N + lg N + 2) * 2 ^ 90 = 2 ^ (lg N + 92) * 2 ^ P0 N := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hp : (0 : ℤ) < 2 ^ P0 N := by positivity
  have : qUps N * 2 ^ P0 N < 2 ^ (lg N + 92) * 2 ^ P0 N := by
    calc qUps N * 2 ^ P0 N ≤ qUps N * R2 N := h1
      _ ≤ R1 N * 2 ^ 90 := hmul
      _ < _ := h2
      _ = _ := h3
  exact lt_of_mul_lt_mul_right this hp.le

/-- The cube-root search of length `lg N₂ + 31` covers the operand of `Υ̂`. -/
theorem rootInputU_lt {N E : ℕ} (h : BOK N E) :
    qUps N / 2 ^ (90 - 30 * 3) < 2 ^ ((lg N + 31) * 3) := by
  rw [show 90 - 30 * 3 = 0 from rfl, pow_zero, Int.ediv_one]
  exact lt_of_lt_of_le (qUps_lt h) (two_pow_le (by omega))

theorem fits_qUps {N E : ℕ} (h : BOK N E) : (qUps N).natAbs < 2 ^ BE E :=
  natAbs_lt_of_nonneg (qUps_nonneg N) (lt_of_lt_of_le (qUps_lt h)
    (two_pow_le (le_BE h.hE (a := 0) (b := 0) (c := 1) (d := 92) (by have := lgN_le h; omega)
      (by norm_num))))

/-- The integer `L̂₁ 2^{90} = L1num · 2^{90}`, the argument of the fourth root of `L̂₁^{1/4}`
(`L̂₁ = L1num/2^{120} · 2^{90}`). -/
def L1sc (N : ℕ) : ℤ := L1num N * 2 ^ 90

/-- The numerator of `L̂₁^{1/4}` on the grid `2^{−30}ℤ`. -/
def rtL1q (N : ℕ) : ℕ := rootFloor 4 (L1sc N / 2 ^ (120 - 30 * 4)).toNat

theorem L1num_nonneg (N : ℕ) : 0 ≤ L1num N := by
  unfold L1num
  exact Int.ediv_nonneg (by have := R1_nonneg N; positivity) (by positivity)

theorem L1sc_nonneg (N : ℕ) : 0 ≤ L1sc N := by
  have := L1num_nonneg N
  unfold L1sc; positivity

/-- `L̂₁^{1/4} = rtL1q/2^30`. -/
theorem L1qhVal_eq {N : ℕ} (hN : Nalg < N) : L1qhVal N = ((rtL1q N : ℕ) : ℚ) / 2 ^ 30 := by
  have hL : L1hVal N = ((L1sc N : ℤ) : ℚ) / 2 ^ 120 := by
    rw [L1hVal_eq hN]
    unfold L1sc
    push_cast
    field_simp
    ring
  rw [L1qhVal, hL, rootDy_eq_num (L1sc_nonneg N) (by norm_num : 30 * 4 ≤ 120)]
  rfl

/-- `L̂₁ ≤ (lg N₂ + 3) 2^{31}`-ish: `L1num < 2^{lg N₂ + 33}`. -/
theorem L1num_lt {N E : ℕ} (h : BOK N E) : L1num N < 2 ^ (lg N + 33) := by
  have hP := P0_ge N
  have hD : (0 : ℤ) < 2 ^ (P0 N - 30) := by positivity
  have hR := R1_le_pow h
  have hm := m_lt_lgN h
  have hsplit : (2 : ℤ) ^ (P0 N + 1) = 2 ^ 31 * 2 ^ (P0 N - 30) := by
    rw [← pow_add]; congr 1; omega
  have hhalf : (2 : ℤ) ^ (P0 N - 30 - 1) ≤ 2 ^ (P0 N - 30) :=
    two_pow_le (by omega)
  have hkey : R1 N + 2 ^ (P0 N - 30 - 1) ≤ (2 ^ 31 * (((log2Floor N 1 : ℕ) : ℤ) + 2) + 1)
      * 2 ^ (P0 N - 30) := by
    rw [hsplit] at hR
    nlinarith [hR, hhalf]
  have hle : L1num N ≤ 2 ^ 31 * (((log2Floor N 1 : ℕ) : ℤ) + 2) + 1 := by
    unfold L1num
    exact (Int.ediv_le_iff_le_mul hD).2 (by nlinarith [hkey])
  have hlg : (((log2Floor N 1 : ℕ) : ℤ) + 3) ≤ 2 ^ (lg N + 1) := by
    have : log2Floor N 1 + 3 ≤ 2 ^ (lg N + 1) := by
      have := (Nat.lt_two_pow_self : lg N + 1 < 2 ^ (lg N + 1)); omega
    exact_mod_cast this
  have h31 : (2 : ℤ) ^ (lg N + 33) = 2 ^ 31 * 2 ^ (lg N + 1) * 2 := by
    rw [show lg N + 33 = 31 + (lg N + 1) + 1 by omega, pow_add, pow_add]; ring
  have h2 : (0 : ℤ) < 2 ^ 31 * 2 ^ (lg N + 1) := by positivity
  nlinarith [hle, hlg]

theorem L1sc_lt {N E : ℕ} (h : BOK N E) : L1sc N < 2 ^ (lg N + 123) := by
  have := L1num_lt h
  unfold L1sc
  calc L1num N * 2 ^ 90 < 2 ^ (lg N + 33) * 2 ^ 90 :=
        mul_lt_mul_of_pos_right this (by positivity)
    _ = 2 ^ (lg N + 123) := by rw [← pow_add]

/-- The fourth-root search of length `lg N₂ + 31` covers the operand of `L̂₁^{1/4}`. -/
theorem rootInputL1q_lt {N E : ℕ} (h : BOK N E) :
    L1sc N / 2 ^ (120 - 30 * 4) < 2 ^ ((lg N + 31) * 4) := by
  rw [show 120 - 30 * 4 = 0 from rfl, pow_zero, Int.ediv_one]
  exact lt_of_lt_of_le (L1sc_lt h) (two_pow_le (by omega))

theorem fits_L1sc {N E : ℕ} (h : BOK N E) : (L1sc N).natAbs < 2 ^ BE E :=
  natAbs_lt_of_nonneg (L1sc_nonneg N) (lt_of_lt_of_le (L1sc_lt h)
    (two_pow_le (le_BE h.hE (a := 0) (b := 0) (c := 1) (d := 123) (by have := lgN_le h; omega)
      (by norm_num))))

end ParamB

namespace Primitives

variable (prim : Primitives)

open ParamB

/-- `L̂₁ = round_{2^{-30}}(ln̂ N₂)` from `R₁ = ln̂ N₂`'s numerator: the rounding `roundDyC 30 P₀`
(the same step `paramBCore` applies to `R₂` for `L̂₂`). -/
noncomputable def paramL1hC (N : ℕ) (R1 : ℤ) : Comp ℤ := prim.roundDyC 30 (P0 N) R1

/-- The rounding returns `⌊(R + 2^{W−P−1})/2^{W−P}⌋` on every coin sequence. -/
theorem out_roundDyC (P W : ℕ) (R : ℤ) (ω : ℕ → Bool) :
    (prim.roundDyC P W R).out ω = some ((R + 2 ^ (W - P - 1)) / 2 ^ (W - P)) := by
  have hD : ((2 : ℤ) ^ (W - P)) ≠ 0 := by positivity
  rw [roundDyC, Comp.out_bind, Primitives.out_pow2C prim, Option.bind_some, Comp.out_bind,
    DetCost.out_run, Option.bind_some, Comp.out_bind, Primitives.out_pow2C prim,
    Option.bind_some, dif_neg hD, Comp.out_bind, DetCost.out_run, Option.bind_some]
  rfl

theorem ok_paramL1hC (N : ℕ) (R1 : ℤ) : (prim.paramL1hC N R1).Ok := prim.ok_roundDyC _ _ _

/-- `paramL1hC` on `R₁ = ln̂ N₂`'s numerator returns the numerator of `L̂₁`. -/
theorem out_paramL1hC (N : ℕ) (ω : ℕ → Bool) :
    (prim.paramL1hC N (R1 N)).out ω = some (L1num N) :=
  out_roundDyC prim _ _ _ ω

/-- **`L̂₁` as computed**: the field of `Params.ofN N` is the returned numerator over `2^{30}`. -/
theorem paramL1hC_eq {N : ℕ} (hN : Nalg < N) :
    (Params.ofN N).L1h = ((L1num N : ℤ) : ℚ) / 2 ^ 30 := L1hVal_eq hN

/-- **`Λ̂_{2/3}` from `R₁`, `R₂`** (Definition 2.7; the proof of Lemma 2.8, PDF pp. 12-13): the
argument `R₁² R₂ / 2^{3P₀}` of the cube root, by two `mul`, then the binary search `rootDyC 3`
(the step `paramBCore` takes for `Λ̂_{1/3}` with `R₁ R₂²`). -/
@[glue_allow HAdd.hAdd@Nat rPrec, glue_allow HMul.hMul@Nat rPrec,
  glue_allow ParamsVal.P0 rPrec, glue_allow lg rPrec]
noncomputable def paramLam23C (N : ℕ) (R1 R2 : ℤ) : Comp ℤ :=
  (prim.mul R1 R1).run >>=ᶜ fun sq =>
  (prim.mul sq R2).run >>=ᶜ fun A =>
  prim.rootDyC 3 A (3 * P0 N) (P0 N + 2 * lg N + 37)

theorem ok_paramLam23C (N : ℕ) (R1 R2 : ℤ) : (prim.paramLam23C N R1 R2).Ok := by
  rw [paramLam23C]
  exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    prim.ok_rootDyC _ _ _ _

/-- `paramLam23C` on `R₁`, `R₂` returns the numerator of `Λ̂_{2/3}`. -/
theorem out_paramLam23C {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramLam23C N (R1 N) (R2 N)).out ω = some ((rt23 N : ℕ) : ℤ) := by
  have h := bok_lg hN
  have hE := h.hE
  have hroot : Comp.DetB (prim.rootDyC 3 (Anum23 N) (3 * P0 N) (P0 N + 2 * lg N + 37))
      ((rt23 N : ℕ) : ℤ) _ _ :=
    prim.detB_rootDyC (k := 3) (by norm_num) (Anum23_nonneg N) (s := 3 * P0 N)
    (L := P0 N + 2 * lg N + 37) (E := BE (lg N)) (by have := P0_ge N; omega)
    (le_BE hE (a := 0) (b := 0) (c := 6) (d := 242) (by have := P0_le h; omega) (by norm_num))
    (fits_Anum23 h) (rootInput23_lt h)
    (le_BE hE (a := 0) (b := 0) (c := 12) (d := 355)
      (by have := P0_le h; have := lgN_le h; omega) (by norm_num))
  rw [paramLam23C, Comp.out_bind, DetCost.out_run, Option.bind_some, Comp.out_bind,
    DetCost.out_run, Option.bind_some]
  exact hroot.out _

/-- **`Λ̂_{2/3}` as computed**. -/
theorem paramLam23C_eq {N : ℕ} (hN : Nalg < N) :
    (Params.ofN N).Λ23h = ((rt23 N : ℕ) : ℚ) / 2 ^ 30 := Λ23hVal_eq hN

/-- **`Υ̂` from `R₁`, `R₂`**: the ratio `ln̂ N₂ / ln̂ ln̂ N₂ = R₁/R₂` (both numerators at the same
scale `2^{P₀}`, so the scale cancels) is not dyadic. The argument of the cube root is its scaled
floor `⌊R₁ 2^{90}/R₂⌋ = ⌊(R₁/R₂) 2^{30·3}⌋`, one `pow2C`, one `mul` and one `divmod`; the
search `rootDyC 3 · 90` then divides by `2^{90−90} = 1`. -/
@[glue_allow HAdd.hAdd@Nat rPrec, glue_allow lg rPrec]
noncomputable def paramUpsC (N : ℕ) (R1 R2 : ℤ) : Comp ℤ :=
  prim.pow2C 90 >>=ᶜ fun p =>
  (prim.mul R1 p).run >>=ᶜ fun n =>
  if hR : R2 = 0 then Comp.pure 0 else
  (prim.divmod n R2 hR).run >>=ᶜ fun qr =>
  prim.rootDyC 3 qr.1 90 (lg N + 31)

theorem ok_paramUpsC (N : ℕ) (R1 R2 : ℤ) : (prim.paramUpsC N R1 R2).Ok := by
  rw [paramUpsC]
  refine Comp.ok_bind (prim.ok_pow2C _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ => ?_
  split
  · exact Comp.ok_pure _
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ => prim.ok_rootDyC _ _ _ _

/-- `paramUpsC` on `R₁`, `R₂` returns the numerator of `Υ̂`. -/
theorem out_paramUpsC {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramUpsC N (R1 N) (R2 N)).out ω = some ((rtU N : ℕ) : ℤ) := by
  have h := bok_lg hN
  have hE := h.hE
  have hR2 : R2 N ≠ 0 := (R2_pos hN).ne'
  have hroot : Comp.DetB (prim.rootDyC 3 (qUps N) 90 (lg N + 31)) ((rtU N : ℕ) : ℤ) _ _ :=
    prim.detB_rootDyC (k := 3) (by norm_num) (qUps_nonneg N) (s := 90)
    (L := lg N + 31) (E := BE (lg N)) (by norm_num)
    (le_BE hE (a := 0) (b := 0) (c := 0) (d := 92) (by norm_num) (by norm_num))
    (fits_qUps h) (rootInputU_lt h)
    (le_BE hE (a := 0) (b := 0) (c := 3) (d := 97) (by omega) (by norm_num))
  rw [paramUpsC, Comp.out_bind, Primitives.out_pow2C prim, Option.bind_some, Comp.out_bind,
    DetCost.out_run, Option.bind_some, dif_neg hR2, Comp.out_bind, DetCost.out_run,
    Option.bind_some]
  exact hroot.out _

/-- **`Υ̂` as computed**. -/
theorem paramUpsC_eq {N : ℕ} (hN : Nalg < N) :
    (Params.ofN N).Υh = ((rtU N : ℕ) : ℚ) / 2 ^ 30 := ΥhVal_eq hN

/-- **`L̂₁^{1/4}` from the numerator `L1` of `L̂₁`**: `L̂₁ = L1/2^{30} = (L1 2^{90})/2^{120}`, so
the argument of the fourth root is `L1 · 2^{90}` (one `pow2C`, one `mul`), searched by
`rootDyC 4 · 120`. -/
@[glue_allow HAdd.hAdd@Nat rPrec, glue_allow lg rPrec]
noncomputable def paramL1qhC (N : ℕ) (L1 : ℤ) : Comp ℤ :=
  prim.pow2C 90 >>=ᶜ fun p =>
  (prim.mul L1 p).run >>=ᶜ fun n =>
  prim.rootDyC 4 n 120 (lg N + 31)

theorem ok_paramL1qhC (N : ℕ) (L1 : ℤ) : (prim.paramL1qhC N L1).Ok := by
  rw [paramL1qhC]
  exact Comp.ok_bind (prim.ok_pow2C _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    prim.ok_rootDyC _ _ _ _

/-- `paramL1qhC` on the numerator of `L̂₁` returns the numerator of `L̂₁^{1/4}`. -/
theorem out_paramL1qhC {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramL1qhC N (L1num N)).out ω = some ((rtL1q N : ℕ) : ℤ) := by
  have h := bok_lg hN
  have hE := h.hE
  have hroot : Comp.DetB (prim.rootDyC 4 (L1sc N) 120 (lg N + 31)) ((rtL1q N : ℕ) : ℤ) _ _ :=
    prim.detB_rootDyC (k := 4) (by norm_num) (L1sc_nonneg N) (s := 120)
    (L := lg N + 31) (E := BE (lg N)) (by norm_num)
    (le_BE hE (a := 0) (b := 0) (c := 0) (d := 122) (by norm_num) (by norm_num))
    (fits_L1sc h) (rootInputL1q_lt h)
    (le_BE hE (a := 0) (b := 0) (c := 4) (d := 129) (by omega) (by norm_num))
  rw [paramL1qhC, Comp.out_bind, Primitives.out_pow2C prim, Option.bind_some, Comp.out_bind,
    DetCost.out_run, Option.bind_some]
  exact hroot.out _

/-- **`L̂₁^{1/4}` as computed**. -/
theorem paramL1qhC_eq {N : ℕ} (hN : Nalg < N) :
    (Params.ofN N).L1qh = ((rtL1q N : ℕ) : ℚ) / 2 ^ 30 := L1qhVal_eq hN

/-- **`κ̂₀ = ½ ln 2` at `P_log`**: `halfLn2DyC` at the computed `P_log N₂` returns
`halfLn2Num (P_log N₂)` on every coin sequence (`P_log` is polylogarithmic, `Plog_le`). -/
theorem out_halfLn2DyC_plog {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.halfLn2DyC (Plog N)).out ω = some (halfLn2Num (Plog N)) := by
  have h := bok_lg hN
  have hE := h.hE
  have hPl := Plog_le h
  have hlog : log2Floor 2 1 = 1 := by decide
  have hW : lnPrec (Plog N) 2 1 = 2 * Plog N + 11 := by unfold lnPrec; omega
  have hlt : (2 + 2) * (2 * lnPrec (Plog N) 2 1 + 1) < BE (lg N) :=
    lt_BE hE (a := 0) (b := 15360) (c := 76800) (d := 96740) (by omega) (by norm_num)
  have hlf := Tuned.lnFixBound_gen (P := Plog N) (u := 2) (v := 1) (k := 2) le_rfl
    (by norm_num) (by norm_num) hlt
  have hfix : lnFix (lnPrec (Plog N) 2 1) 2 1 ≤ 2 ^ (lnPrec (Plog N) 2 1 + 1) * (1 + 1) := by
    have := lnFix_le (W := lnPrec (Plog N) 2 1) (u := 2) (v := 1) (by norm_num) (by norm_num)
    rwa [hlog] at this
  have hp2 : (2 : ℕ) ^ (lnPrec (Plog N) 2 1 + 1 - Plog N - 1) ≤ 2 ^ (lnPrec (Plog N) 2 1 + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp3 : (2 : ℕ) ^ (lnPrec (Plog N) 2 1 + 3) = 4 * 2 ^ (lnPrec (Plog N) 2 1 + 1) := by
    rw [show lnPrec (Plog N) 2 1 + 3 = (lnPrec (Plog N) 2 1 + 1) + 2 by omega, pow_add]; ring
  have hi : 0 < (2 : ℕ) ^ (lnPrec (Plog N) 2 1 + 1) := Nat.two_pow_pos _
  have hsum : lnFix (lnPrec (Plog N) 2 1) 2 1 + 2 ^ (lnPrec (Plog N) 2 1 + 1 - Plog N - 1)
      < 2 ^ (lnPrec (Plog N) 2 1 + 3) := by omega
  have hRh : (((lnFix (lnPrec (Plog N) 2 1) 2 1 : ℕ) : ℤ) +
      2 ^ (lnPrec (Plog N) 2 1 + 1 - Plog N - 1)).natAbs < 2 ^ BE (lg N) := by
    have hcast : ((lnFix (lnPrec (Plog N) 2 1) 2 1 : ℕ) : ℤ) +
        2 ^ (lnPrec (Plog N) 2 1 + 1 - Plog N - 1) =
        ((lnFix (lnPrec (Plog N) 2 1) 2 1
          + 2 ^ (lnPrec (Plog N) 2 1 + 1 - Plog N - 1) : ℕ) : ℤ) := by
      push_cast; ring
    rw [hcast, Int.natAbs_natCast]
    exact lt_of_lt_of_le hsum (Nat.pow_le_pow_right (by norm_num)
      (le_BE hE (a := 0) (b := 1920) (c := 9600) (d := 12100) (by omega) (by norm_num)))
  exact (prim.detB_halfLn2DyC (E := BE (lg N))
    (le_BE hE (a := 0) (b := 1920) (c := 9600) (d := 12100) (by omega) (by norm_num))
    hlf hRh).out ω

/-- **`κ̂₀` as computed**: the field of `Params.ofN N` is `halfLn2Num (P_log N₂)/2^{P_log N₂}`. -/
theorem paramKappa0h_eq {N : ℕ} (hN : Nalg < N) :
    (Params.ofN N).κ0h = ((halfLn2Num (Plog N) : ℤ) : ℚ) / 2 ^ Plog N := by
  show halfLn2Dy ⌈60 * L2hVal N ^ 2 + 40⌉₊ = _
  rw [(Plog_eq N).resolve_right (by simp [hN]), halfLn2Dy_eq_num]

end Primitives

end IntegerFactorization
