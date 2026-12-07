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

/-! ### The `expCeil` fields -/

namespace FixedPoint

/-- The terms `⌊2^W cⁱ/(dⁱ i!)⌋` depend on `(c, d)` only through the ratio `c/d`: scaling both by
`k > 0` leaves the series unchanged. -/
theorem expSum_scale (W c d n k : ℕ) (hk : 0 < k) :
    expSum W (k * c) (k * d) n = expSum W c d n := by
  unfold expSum
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold expTerm
  have hk' : 0 < k ^ i := pow_pos hk i
  rw [mul_pow, mul_pow, show 2 ^ W * (k ^ i * c ^ i) = k ^ i * (2 ^ W * c ^ i) by ring,
    show k ^ i * d ^ i * i.factorial = k ^ i * (d ^ i * i.factorial) by ring]
  exact Nat.mul_div_mul_left _ _ hk'

/-- `expSum` at `(c, d)` is `expSum` at the reduced `t = c/d`: the representation of the ratio
does not matter. -/
theorem expSum_ratio (W c d n : ℕ) (hd : 1 ≤ d) :
    expSum W ((c : ℚ) / d).num.toNat ((c : ℚ) / d).den n = expSum W c d n := by
  set t : ℚ := (c : ℚ) / d with ht
  have hd0 : (0 : ℚ) < d := by exact_mod_cast hd
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hnum : (((t.num.toNat : ℕ) : ℤ)) = t.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 ht0)
  have hb : 1 ≤ t.den := t.den_pos
  have hcross : t.num.toNat * d = c * t.den := by
    have h1 : (t.num : ℚ) / t.den = (c : ℚ) / d := by rw [Rat.num_div_den, ht]
    have hb0 : (0 : ℚ) < t.den := by exact_mod_cast hb
    rw [div_eq_div_iff hb0.ne' hd0.ne'] at h1
    have h2 : (((t.num.toNat : ℕ) : ℤ) : ℚ) * d = c * t.den := by rw [hnum]; exact h1
    exact_mod_cast h2
  have e1 := expSum_scale W c d n t.den hb
  have e2 := expSum_scale W t.num.toNat t.den n d (by omega)
  rw [← e1, ← e2]
  congr 1
  · rw [mul_comm t.den c, ← hcross, mul_comm]
  · rw [mul_comm]

end FixedPoint

namespace Primitives

variable (prim : Primitives)

open FixedPoint ParamB

/-- The pass of `expSumC` returns `expStep` on every coin sequence. -/
theorem out_expPass (c d : ℤ) (u : Unit) (st : ℤ × ℤ × ℤ × ℤ) (ω : ℕ → Bool) :
    (prim.expPass c d u st).out ω = some (expStep c d st) := by
  unfold expPass expStep
  by_cases h : st.2.1 = 0
  · rw [dif_pos h, if_pos h]; rfl
  · rw [dif_neg h, if_neg h, Comp.out_bind, DetCost.out_run, Option.bind_some, Comp.out_bind,
      DetCost.out_run, Option.bind_some, Comp.out_bind, DetCost.out_run, Option.bind_some,
      Comp.out_bind, DetCost.out_run, Option.bind_some, Comp.out_bind, DetCost.out_run,
      Option.bind_some, Comp.out_bind, DetCost.out_run, Option.bind_some]
    rfl

/-- `expSumC` returns `expSum W c d n` on every coin sequence (`1 ≤ d`). -/
theorem out_expSumC (W c d n : ℕ) (hd : 1 ≤ d) (ω : ℕ → Bool) :
    (prim.expSumC W (c : ℤ) (d : ℤ) n).out ω = some ((expSum W c d n : ℕ) : ℤ) := by
  have h0 : ((2 : ℤ) ^ W, (1 : ℤ), (0 : ℤ), (0 : ℤ)) = expState W c d 0 := by
    simp [expState, expSum]
  unfold expSumC
  rw [Comp.out_bind, Primitives.out_pow2C prim, Option.bind_some, Comp.out_bind,
    Comp.out_iterate_foldl (step := prim.expPass (c : ℤ) (d : ℤ))
      (fun _ st => expStep (c : ℤ) (d : ℤ) st) (fun x st ω => prim.out_expPass _ _ x st ω),
    Option.bind_some, h0, foldl_expPass_state hd n]
  rfl

/-- `expCeilC` returns `⌈expSum W c d n/2^W⌉` on every coin sequence (`1 ≤ d`). -/
theorem out_expCeilC (W c d n : ℕ) (hd : 1 ≤ d) (ω : ℕ → Bool) :
    (prim.expCeilC W (c : ℤ) (d : ℤ) n).out ω =
      some (-((-((expSum W c d n : ℕ) : ℤ)) / 2 ^ W)) := by
  have hD : ((2 : ℤ) ^ W) ≠ 0 := by positivity
  unfold expCeilC
  rw [Comp.out_bind, prim.out_expSumC W c d n hd, Option.bind_some, Comp.out_bind,
    Primitives.out_pow2C prim, Option.bind_some, dif_neg hD, Comp.out_bind, DetCost.out_run,
    Option.bind_some]
  rfl

end Primitives

namespace FixedPoint

/-- `m = ⌈2c/d⌉` as the integer the `divmod` of the chain returns, negated. -/
theorem expM_ratio (c d : ℕ) (hd : 1 ≤ d) :
    expM ((c : ℚ) / d) = (-((-(2 * (c : ℤ))) / (d : ℤ))).toNat := by
  unfold expM
  rw [abs_of_nonneg (by positivity)]
  have h : 2 * ((c : ℚ) / d) = ((2 * (c : ℤ) : ℤ) : ℚ) / ((d : ℕ) : ℚ) := by
    push_cast; ring
  rw [h, ← Int.ceil_toNat, Rat.ceil_intCast_div_natCast]

end FixedPoint

namespace Primitives

variable (prim : Primitives)

open FixedPoint ParamB

/-- **`⌈exp t⌉` at precision `P_log` for a ratio `t = c/d`** (the final step of `paramBCore`, for
an arbitrary ratio): `m = ⌈2t⌉` by one `mul` and one `divmod`, then `expCeilC` at the working
precision `W = 2 P_log + m + 8` with `n = m + W + 2` terms. The series depends on `(c, d)` only
through `c/d` (`expSum_ratio`), so no reduction to lowest terms is needed. -/
@[glue_allow HAdd.hAdd@Nat rPrec, glue_allow HMul.hMul@Nat rPrec]
noncomputable def paramExpC (Pl : ℕ) (c d : ℤ) : Comp ℕ :=
  (prim.mul 2 c).run >>=ᶜ fun c2 =>
  if hd : d = 0 then Comp.pure 0 else
  (prim.divmod (-c2) d hd).run >>=ᶜ fun mq =>
  prim.expCeilC (2 * Pl + (-mq.1).toNat + 8) c d
      ((-mq.1).toNat + (2 * Pl + (-mq.1).toNat + 8) + 2) >>=ᶜ fun Bz =>
  Comp.pure Bz.toNat

theorem ok_paramExpC (Pl : ℕ) (c d : ℤ) : (prim.paramExpC Pl c d).Ok := by
  rw [paramExpC]
  refine Comp.ok_bind (DetCost.ok_run _) fun _ => ?_
  split
  · exact Comp.ok_pure _
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ =>
      Comp.ok_bind (prim.ok_expCeilC _ _ _ _) fun _ => Comp.ok_pure _

/-- `paramExpC Pl c d` returns `expCeil Pl (c/d)` for `c ≥ 0`, `d > 0`. -/
theorem out_paramExpC (Pl : ℕ) (c d : ℤ) (hc : 0 ≤ c) (hd : 0 < d) (ω : ℕ → Bool) :
    (prim.paramExpC Pl c d).out ω =
      some (_root_.IntegerFactorization.expCeil Pl ((c : ℚ) / d)) := by
  lift c to ℕ using hc
  lift d to ℕ using hd.le
  have hd1 : 1 ≤ d := by exact_mod_cast hd
  have hdne : ((d : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have ht0 : (0 : ℚ) ≤ ((c : ℤ) : ℚ) / ((d : ℤ) : ℚ) := by positivity
  have hq : (((c : ℤ) : ℚ) / ((d : ℤ) : ℚ)) = ((c : ℕ) : ℚ) / ((d : ℕ) : ℚ) := by push_cast; ring
  rw [paramExpC, Comp.out_bind, DetCost.out_run, Option.bind_some, dif_neg hdne, Comp.out_bind,
    DetCost.out_run, Option.bind_some, Comp.out_bind,
    prim.out_expCeilC _ c d _ hd1, Option.bind_some, hq]
  change some _ = some _
  congr 1
  rw [expCeil_eq_num Pl (by positivity), ← expM_ratio c d hd1]
  have hW : 2 * Pl + expM ((c : ℚ) / d) + 8 = expW Pl ((c : ℚ) / d) := rfl
  dsimp only
  rw [hW, expSum_ratio _ c d _ hd1]

end Primitives

namespace Primitives

variable (prim : Primitives)

open FixedPoint ParamB

/-- `t = x/2^s`: the power `2^s` by `pow2C`, then `paramExpC`. -/
noncomputable def paramExpOverPowC (Pl : ℕ) (x : ℤ) (s : ℕ) : Comp ℕ :=
  prim.pow2C s >>=ᶜ fun D => prim.paramExpC Pl x D

theorem ok_paramExpOverPowC (Pl : ℕ) (x : ℤ) (s : ℕ) : (prim.paramExpOverPowC Pl x s).Ok :=
  Comp.ok_bind (prim.ok_pow2C _) fun _ => prim.ok_paramExpC _ _ _

theorem out_paramExpOverPowC (Pl : ℕ) (x : ℤ) (s : ℕ) (hx : 0 ≤ x) (ω : ℕ → Bool) :
    (prim.paramExpOverPowC Pl x s).out ω =
      some (_root_.IntegerFactorization.expCeil Pl ((x : ℚ) / 2 ^ s)) := by
  rw [paramExpOverPowC, Comp.out_bind, Primitives.out_pow2C prim, Option.bind_some,
    prim.out_paramExpC _ _ _ hx (by positivity)]
  push_cast
  rfl

/-- `t = k x/2^s` for a literal `k`: the product `k x` by `mul`, then `paramExpOverPowC`. -/
noncomputable def paramExpMulC (Pl : ℕ) (k : ℤ) (s : ℕ) (x : ℤ) : Comp ℕ :=
  (prim.mul k x).run >>=ᶜ fun c => prim.paramExpOverPowC Pl c s

theorem ok_paramExpMulC (Pl : ℕ) (k : ℤ) (s : ℕ) (x : ℤ) : (prim.paramExpMulC Pl k s x).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => prim.ok_paramExpOverPowC _ _ _

theorem out_paramExpMulC (Pl : ℕ) (k : ℤ) (s : ℕ) (x : ℤ) (hk : 0 ≤ k) (hx : 0 ≤ x)
    (ω : ℕ → Bool) :
    (prim.paramExpMulC Pl k s x).out ω =
      some (_root_.IntegerFactorization.expCeil Pl ((k : ℚ) * x / 2 ^ s)) := by
  rw [paramExpMulC, Comp.out_bind, DetCost.out_run, Option.bind_some,
    prim.out_paramExpOverPowC _ _ _ (mul_nonneg hk hx)]
  push_cast
  rfl

/-- `t = k x/(q 2^{30})` for literals `k`, `q`: `k x`, `2^{30}` and `q 2^{30}` by `mul`/`pow2C`,
then `paramExpC`. -/
noncomputable def paramExpFracC (Pl : ℕ) (k q : ℤ) (x : ℤ) : Comp ℕ :=
  (prim.mul k x).run >>=ᶜ fun c =>
  prim.pow2C 30 >>=ᶜ fun D =>
  (prim.mul q D).run >>=ᶜ fun d => prim.paramExpC Pl c d

theorem ok_paramExpFracC (Pl : ℕ) (k q x : ℤ) : (prim.paramExpFracC Pl k q x).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_pow2C _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => prim.ok_paramExpC _ _ _

theorem out_paramExpFracC (Pl : ℕ) (k q x : ℤ) (hk : 0 ≤ k) (hq : 0 < q) (hx : 0 ≤ x)
    (ω : ℕ → Bool) :
    (prim.paramExpFracC Pl k q x).out ω =
      some (_root_.IntegerFactorization.expCeil Pl ((k : ℚ) * x / (q * 2 ^ 30))) := by
  rw [paramExpFracC, Comp.out_bind, DetCost.out_run, Option.bind_some, Comp.out_bind,
    Primitives.out_pow2C prim, Option.bind_some, Comp.out_bind, DetCost.out_run,
    Option.bind_some, prim.out_paramExpC _ _ _ (mul_nonneg hk hx) (mul_pos hq (by positivity))]
  push_cast
  rfl

/-- `t = k L²/2^{60}` for a literal `k`: `L·L` by `mul`, then `paramExpMulC` at `s = 60`. -/
noncomputable def paramExpSqC (Pl : ℕ) (k : ℤ) (L : ℤ) : Comp ℕ :=
  (prim.mul L L).run >>=ᶜ fun sq => prim.paramExpMulC Pl k 60 sq

theorem ok_paramExpSqC (Pl : ℕ) (k L : ℤ) : (prim.paramExpSqC Pl k L).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => prim.ok_paramExpMulC _ _ _ _

theorem out_paramExpSqC (Pl : ℕ) (k L : ℤ) (hk : 0 ≤ k) (ω : ℕ → Bool) :
    (prim.paramExpSqC Pl k L).out ω =
      some (_root_.IntegerFactorization.expCeil Pl ((k : ℚ) * (L * L) / 2 ^ 60)) := by
  rw [paramExpSqC, Comp.out_bind, DetCost.out_run, Option.bind_some,
    prim.out_paramExpMulC _ _ _ _ hk (mul_self_nonneg L)]
  push_cast
  rfl

end Primitives


namespace Primitives

variable (prim : Primitives)

open FixedPoint ParamB

/-- `G` as `⌈exp t⌉` from the numerator `x` of its base (`MulC`). -/
noncomputable def paramGC (Pl : ℕ) (x : ℤ) : Comp ℕ := prim.paramExpMulC Pl (3 : ℤ) 30 x

theorem ok_paramGC (Pl : ℕ) (x : ℤ) : (prim.paramGC Pl x).Ok :=
  prim.ok_paramExpMulC _ _ _ _

theorem paramGC_eq {N : ℕ} (hN : Nalg < N) :
    (Params.ofN N).G = _root_.IntegerFactorization.expCeil (Plog N)
      (((3 : ℤ) : ℚ) * (((rt23 N : ℕ) : ℤ) : ℚ) / 2 ^ 30) := by
  show _root_.IntegerFactorization.expCeil ⌈60 * L2hVal N ^ 2 + 40⌉₊ (3 * Λ23hVal N) = _
  rw [(Plog_eq N).resolve_right (by simp [hN]), Λ23hVal_eq hN]
  congr 1
  push_cast
  ring

/-- `paramGC` on the base numerator returns the field `G` of `Params.ofN N`. -/
theorem out_paramGC {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramGC (Plog N) (((rt23 N : ℕ) : ℤ))).out ω = some (Params.ofN N).G := by
  rw [paramGC_eq hN, paramGC, prim.out_paramExpMulC _ _ _ _ (by norm_num) (by positivity)]

/-- `Mpre` as `⌈exp t⌉` from the numerator `x` of its base (`MulC`). -/
noncomputable def paramMpreC (Pl : ℕ) (x : ℤ) : Comp ℕ := prim.paramExpMulC Pl (8 : ℤ) 30 x

theorem ok_paramMpreC (Pl : ℕ) (x : ℤ) : (prim.paramMpreC Pl x).Ok :=
  prim.ok_paramExpMulC _ _ _ _

theorem paramMpreC_eq {N : ℕ} (hN : Nalg < N) :
    (Params.ofN N).Mpre = _root_.IntegerFactorization.expCeil (Plog N)
      (((8 : ℤ) : ℚ) * (((rt23 N : ℕ) : ℤ) : ℚ) / 2 ^ 30) := by
  show _root_.IntegerFactorization.expCeil ⌈60 * L2hVal N ^ 2 + 40⌉₊ (8 * Λ23hVal N) = _
  rw [(Plog_eq N).resolve_right (by simp [hN]), Λ23hVal_eq hN]
  congr 1
  push_cast
  ring

/-- `paramMpreC` on the base numerator returns the field `Mpre` of `Params.ofN N`. -/
theorem out_paramMpreC {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramMpreC (Plog N) (((rt23 N : ℕ) : ℤ))).out ω = some (Params.ofN N).Mpre := by
  rw [paramMpreC_eq hN, paramMpreC, prim.out_paramExpMulC _ _ _ _ (by norm_num) (by positivity)]

/-- `Kξ` as `⌈exp t⌉` from the numerator `x` of its base (`SqC`). -/
noncomputable def paramKxiC (Pl : ℕ) (x : ℤ) : Comp ℕ := prim.paramExpSqC Pl (30 : ℤ) x

theorem ok_paramKxiC (Pl : ℕ) (x : ℤ) : (prim.paramKxiC Pl x).Ok :=
  prim.ok_paramExpSqC _ _ _

theorem paramKxiC_eq {N : ℕ} (hN : Nalg < N) :
    (Params.ofN N).Kξ = _root_.IntegerFactorization.expCeil (Plog N)
      (((30 : ℤ) : ℚ) * ((L2num N : ℚ) * (L2num N : ℚ)) / 2 ^ 60) := by
  show _root_.IntegerFactorization.expCeil ⌈60 * L2hVal N ^ 2 + 40⌉₊ (30 * L2hVal N ^ 2) = _
  rw [(Plog_eq N).resolve_right (by simp [hN]), L2hVal_eq hN]
  congr 1
  push_cast
  ring

/-- `paramKxiC` on the base numerator returns the field `Kξ` of `Params.ofN N`. -/
theorem out_paramKxiC {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramKxiC (Plog N) (L2num N)).out ω = some (Params.ofN N).Kξ := by
  rw [paramKxiC_eq hN, paramKxiC, prim.out_paramExpSqC _ _ _ (by norm_num)]

/-- `Sskew` as `⌈exp t⌉` from the numerator `x` of its base (`OverPowC`). -/
noncomputable def paramSskewC (Pl : ℕ) (x : ℤ) : Comp ℕ := prim.paramExpOverPowC Pl x 31

theorem ok_paramSskewC (Pl : ℕ) (x : ℤ) : (prim.paramSskewC Pl x).Ok :=
  prim.ok_paramExpOverPowC _ _ _

theorem paramSskewC_eq {N : ℕ} (hN : Nalg < N) :
    (Params.ofN N).Sskew = _root_.IntegerFactorization.expCeil (Plog N)
      ((((rt N : ℕ) : ℤ) : ℚ) / 2 ^ 31) := by
  show _root_.IntegerFactorization.expCeil ⌈60 * L2hVal N ^ 2 + 40⌉₊ (Λ13hVal N / 2) = _
  rw [(Plog_eq N).resolve_right (by simp [hN]), Λ13hVal_eq hN]
  congr 1
  push_cast
  ring

/-- `paramSskewC` on the base numerator returns the field `Sskew` of `Params.ofN N`. -/
theorem out_paramSskewC {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramSskewC (Plog N) (((rt N : ℕ) : ℤ))).out ω = some (Params.ofN N).Sskew := by
  rw [paramSskewC_eq hN, paramSskewC, prim.out_paramExpOverPowC _ _ _ (by positivity)]

/-- `Mbins` as `⌈exp t⌉` from the numerator `x` of its base (`FracC`). -/
noncomputable def paramMbinsC (Pl : ℕ) (x : ℤ) : Comp ℕ :=
  prim.paramExpFracC Pl (19 : ℤ) (100 : ℤ) x

theorem ok_paramMbinsC (Pl : ℕ) (x : ℤ) : (prim.paramMbinsC Pl x).Ok :=
  prim.ok_paramExpFracC _ _ _ _

theorem paramMbinsC_eq {N : ℕ} (hN : Nalg < N) :
    (Params.ofN N).Mbins = _root_.IntegerFactorization.expCeil (Plog N)
      (((19 : ℤ) : ℚ) * (((rt N : ℕ) : ℤ) : ℚ) / (((100 : ℤ) : ℚ) * 2 ^ 30)) := by
  show _root_.IntegerFactorization.expCeil ⌈60 * L2hVal N ^ 2 + 40⌉₊ (19 / 100 * Λ13hVal N) = _
  rw [(Plog_eq N).resolve_right (by simp [hN]), Λ13hVal_eq hN]
  congr 1
  push_cast
  ring

/-- `paramMbinsC` on the base numerator returns the field `Mbins` of `Params.ofN N`. -/
theorem out_paramMbinsC {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramMbinsC (Plog N) (((rt N : ℕ) : ℤ))).out ω = some (Params.ofN N).Mbins := by
  rw [paramMbinsC_eq hN, paramMbinsC,
    prim.out_paramExpFracC _ _ _ _ (by norm_num) (by norm_num) (by positivity)]

/-- `Mwed` as `⌈exp t⌉` from the numerator `x` of its base (`SqC`). -/
noncomputable def paramMwedC (Pl : ℕ) (x : ℤ) : Comp ℕ := prim.paramExpSqC Pl (45 : ℤ) x

theorem ok_paramMwedC (Pl : ℕ) (x : ℤ) : (prim.paramMwedC Pl x).Ok :=
  prim.ok_paramExpSqC _ _ _

theorem paramMwedC_eq {N : ℕ} (hN : Nalg < N) :
    (Params.ofN N).Mwed = _root_.IntegerFactorization.expCeil (Plog N)
      (((45 : ℤ) : ℚ) * ((L2num N : ℚ) * (L2num N : ℚ)) / 2 ^ 60) := by
  show _root_.IntegerFactorization.expCeil ⌈60 * L2hVal N ^ 2 + 40⌉₊ (45 * L2hVal N ^ 2) = _
  rw [(Plog_eq N).resolve_right (by simp [hN]), L2hVal_eq hN]
  congr 1
  push_cast
  ring

/-- `paramMwedC` on the base numerator returns the field `Mwed` of `Params.ofN N`. -/
theorem out_paramMwedC {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramMwedC (Plog N) (L2num N)).out ω = some (Params.ofN N).Mwed := by
  rw [paramMwedC_eq hN, paramMwedC, prim.out_paramExpSqC _ _ _ (by norm_num)]

/-- `H0` as `⌈exp t⌉` from the numerator `x` of its base (`FracC`). -/
noncomputable def paramH0C (Pl : ℕ) (x : ℤ) : Comp ℕ :=
  prim.paramExpFracC Pl (21 : ℤ) (5 : ℤ) x

theorem ok_paramH0C (Pl : ℕ) (x : ℤ) : (prim.paramH0C Pl x).Ok :=
  prim.ok_paramExpFracC _ _ _ _

theorem paramH0C_eq {N : ℕ} (hN : Nalg < N) :
    (Params.ofN N).H0 = _root_.IntegerFactorization.expCeil (Plog N)
      (((21 : ℤ) : ℚ) * (((rt N : ℕ) : ℤ) : ℚ) / (((5 : ℤ) : ℚ) * 2 ^ 30)) := by
  show _root_.IntegerFactorization.expCeil ⌈60 * L2hVal N ^ 2 + 40⌉₊ (21 / 5 * Λ13hVal N) = _
  rw [(Plog_eq N).resolve_right (by simp [hN]), Λ13hVal_eq hN]
  congr 1
  push_cast
  ring

/-- `paramH0C` on the base numerator returns the field `H0` of `Params.ofN N`. -/
theorem out_paramH0C {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramH0C (Plog N) (((rt N : ℕ) : ℤ))).out ω = some (Params.ofN N).H0 := by
  rw [paramH0C_eq hN, paramH0C,
    prim.out_paramExpFracC _ _ _ _ (by norm_num) (by norm_num) (by positivity)]

/-- `K0` as `⌈exp t⌉` from the numerator `x` of its base (`SqC`). -/
noncomputable def paramK0C (Pl : ℕ) (x : ℤ) : Comp ℕ := prim.paramExpSqC Pl (160 : ℤ) x

theorem ok_paramK0C (Pl : ℕ) (x : ℤ) : (prim.paramK0C Pl x).Ok :=
  prim.ok_paramExpSqC _ _ _

theorem paramK0C_eq {N : ℕ} (hN : Nalg < N) :
    (Params.ofN N).K0 = _root_.IntegerFactorization.expCeil (Plog N)
      (((160 : ℤ) : ℚ) * ((L2num N : ℚ) * (L2num N : ℚ)) / 2 ^ 60) := by
  show _root_.IntegerFactorization.expCeil ⌈60 * L2hVal N ^ 2 + 40⌉₊ (160 * L2hVal N ^ 2) = _
  rw [(Plog_eq N).resolve_right (by simp [hN]), L2hVal_eq hN]
  congr 1
  push_cast
  ring

/-- `paramK0C` on the base numerator returns the field `K0` of `Params.ofN N`. -/
theorem out_paramK0C {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramK0C (Plog N) (L2num N)).out ω = some (Params.ofN N).K0 := by
  rw [paramK0C_eq hN, paramK0C, prim.out_paramExpSqC _ _ _ (by norm_num)]

/-- `Egcd` as `⌈exp t⌉` from the numerator `x` of its base (`OverPowC`). -/
noncomputable def paramEgcdC (Pl : ℕ) (x : ℤ) : Comp ℕ := prim.paramExpOverPowC Pl x 30

theorem ok_paramEgcdC (Pl : ℕ) (x : ℤ) : (prim.paramEgcdC Pl x).Ok :=
  prim.ok_paramExpOverPowC _ _ _

theorem paramEgcdC_eq {N : ℕ} (hN : Nalg < N) :
    (Params.ofN N).Egcd = _root_.IntegerFactorization.expCeil (Plog N)
      ((((rtL1q N : ℕ) : ℤ) : ℚ) / 2 ^ 30) := by
  show _root_.IntegerFactorization.expCeil ⌈60 * L2hVal N ^ 2 + 40⌉₊ (L1qhVal N) = _
  rw [(Plog_eq N).resolve_right (by simp [hN]), L1qhVal_eq hN]
  congr 1

/-- `paramEgcdC` on the base numerator returns the field `Egcd` of `Params.ofN N`. -/
theorem out_paramEgcdC {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramEgcdC (Plog N) (((rtL1q N : ℕ) : ℤ))).out ω = some (Params.ofN N).Egcd := by
  rw [paramEgcdC_eq hN, paramEgcdC, prim.out_paramExpOverPowC _ _ _ (by positivity)]

/-- `Kch` as `⌈exp t⌉` from the numerator `x` of its base (`FracC`). -/
noncomputable def paramKchC (Pl : ℕ) (x : ℤ) : Comp ℕ :=
  prim.paramExpFracC Pl (8 : ℤ) (15 : ℤ) x

theorem ok_paramKchC (Pl : ℕ) (x : ℤ) : (prim.paramKchC Pl x).Ok :=
  prim.ok_paramExpFracC _ _ _ _

theorem paramKchC_eq {N : ℕ} (hN : Nalg < N) :
    (Params.ofN N).Kch = _root_.IntegerFactorization.expCeil (Plog N)
      (((8 : ℤ) : ℚ) * (((rt N : ℕ) : ℤ) : ℚ) / (((15 : ℤ) : ℚ) * 2 ^ 30)) := by
  show _root_.IntegerFactorization.expCeil ⌈60 * L2hVal N ^ 2 + 40⌉₊ (8 / 15 * Λ13hVal N) = _
  rw [(Plog_eq N).resolve_right (by simp [hN]), Λ13hVal_eq hN]
  congr 1
  push_cast
  ring

/-- `paramKchC` on the base numerator returns the field `Kch` of `Params.ofN N`. -/
theorem out_paramKchC {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramKchC (Plog N) (((rt N : ℕ) : ℤ))).out ω = some (Params.ofN N).Kch := by
  rw [paramKchC_eq hN, paramKchC,
    prim.out_paramExpFracC _ _ _ _ (by norm_num) (by norm_num) (by positivity)]

/-- `Tout` as `⌈exp t⌉` from the numerator `x` of its base (`MulC`). -/
noncomputable def paramToutC (Pl : ℕ) (x : ℤ) : Comp ℕ := prim.paramExpMulC Pl (2 : ℤ) 30 x

theorem ok_paramToutC (Pl : ℕ) (x : ℤ) : (prim.paramToutC Pl x).Ok :=
  prim.ok_paramExpMulC _ _ _ _

theorem paramToutC_eq {N : ℕ} (hN : Nalg < N) :
    (Params.ofN N).Tout = _root_.IntegerFactorization.expCeil (Plog N)
      (((2 : ℤ) : ℚ) * (((rt N : ℕ) : ℤ) : ℚ) / 2 ^ 30) := by
  show _root_.IntegerFactorization.expCeil ⌈60 * L2hVal N ^ 2 + 40⌉₊ (2 * Λ13hVal N) = _
  rw [(Plog_eq N).resolve_right (by simp [hN]), Λ13hVal_eq hN]
  congr 1
  push_cast
  ring

/-- `paramToutC` on the base numerator returns the field `Tout` of `Params.ofN N`. -/
theorem out_paramToutC {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramToutC (Plog N) (((rt N : ℕ) : ℤ))).out ω = some (Params.ofN N).Tout := by
  rw [paramToutC_eq hN, paramToutC, prim.out_paramExpMulC _ _ _ _ (by norm_num) (by positivity)]

end Primitives

/-! ### `W`, `Mcf` and `Wcut` -/

namespace FixedPoint

/-- `exp t` at a nonnegative ratio `t = c/d`: the series at `(c, d)` over `2^W`. -/
theorem expDy_ratio_nonneg (P c d : ℕ) (hd : 1 ≤ d) :
    expDy P ((c : ℚ) / d) =
      (expSum (expW P ((c : ℚ) / d)) c d (expM ((c : ℚ) / d) + expW P ((c : ℚ) / d) + 2) : ℚ)
        / 2 ^ expW P ((c : ℚ) / d) := by
  have ht0 : (0 : ℚ) ≤ (c : ℚ) / d := by positivity
  unfold expDy
  rw [if_pos ht0, abs_of_nonneg ht0, expSum_ratio _ c d _ hd]

/-- The series at `c = 0` is its first term. -/
theorem expSum_zero_num (W d n : ℕ) (hn : 1 ≤ n) : expSum W 0 d n = 2 ^ W := by
  unfold expSum
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have h : ∑ i ∈ Finset.range m, expTerm W 0 d (i + 1) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [expTerm]
  rw [h]
  simp [expTerm]

/-- The series is positive: its first term is `2^W`. -/
theorem expSum_pos (W c d n : ℕ) (hn : 1 ≤ n) : 0 < expSum W c d n := by
  have h : expTerm W c d 0 ≤ expSum W c d n :=
    Finset.single_le_sum (f := expTerm W c d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have h0 : expTerm W c d 0 = 2 ^ W := by simp [expTerm]
  have := Nat.two_pow_pos W
  omega

/-- `exp (−c/d) = 2^W / S` (the reciprocal of the series at `|t| = c/d`). -/
theorem expDy_neg_ratio (P c d : ℕ) (hd : 1 ≤ d) :
    expDy P (-((c : ℚ) / d)) =
      2 ^ expW P ((c : ℚ) / d) /
        (expSum (expW P ((c : ℚ) / d)) c d
          (expM ((c : ℚ) / d) + expW P ((c : ℚ) / d) + 2) : ℚ) := by
  have hM : expM (-((c : ℚ) / d)) = expM ((c : ℚ) / d) := by unfold expM; rw [abs_neg]
  have hW : expW P (-((c : ℚ) / d)) = expW P ((c : ℚ) / d) := by unfold expW; rw [hM]
  have h0 : (0 : ℚ) ≤ (c : ℚ) / d := by positivity
  by_cases hc : c = 0
  · subst hc
    have hz : ((0 : ℕ) : ℚ) / (d : ℚ) = 0 := by simp
    have hn : 1 ≤ expM (((0 : ℕ) : ℚ) / d) + expW P (((0 : ℕ) : ℚ) / d) + 2 := by omega
    rw [hz, neg_zero]
    rw [hz] at hn
    have e1 : expSum (expW P 0) 0 d (expM 0 + expW P 0 + 2) = 2 ^ expW P 0 :=
      expSum_zero_num _ _ _ hn
    unfold expDy
    rw [if_pos le_rfl]
    simp only [abs_zero, Rat.num_zero, Int.toNat_zero, Rat.den_zero]
    have e2 : expSum (expW P 0) 0 1 (expM 0 + expW P 0 + 2) = 2 ^ expW P 0 :=
      expSum_zero_num _ _ _ hn
    rw [e2, e1]
    push_cast
    try rfl
  · have hcpos : (0 : ℚ) < (c : ℚ) / d := by
      have : 0 < c := by omega
      positivity
    have hneg : -((c : ℚ) / d) < 0 := by linarith
    unfold expDy
    rw [if_neg (not_le.2 hneg), abs_neg, abs_of_nonneg h0, hM, hW, expSum_ratio _ c d _ hd]

end FixedPoint

namespace Primitives

variable (prim : Primitives)

open FixedPoint ParamB

/-- **`W = ⌊M/(6 K_ξ)⌋`, `M = 3 M_pre`** (`Params.W`, `Params.M`) from the numerators of `M_pre`
and `K_ξ`: two `mul` and one `divmod` (a zero divisor returns `0`, as natural division does). -/
noncomputable def paramWC (Mpre Kxi : ℤ) : Comp ℕ :=
  (prim.mul 3 Mpre).run >>=ᶜ fun M =>
  (prim.mul 6 Kxi).run >>=ᶜ fun den =>
  if hd : den = 0 then Comp.pure 0 else
  (prim.divmod M den hd).run >>=ᶜ fun qr => Comp.pure qr.1.toNat

theorem ok_paramWC (Mpre Kxi : ℤ) : (prim.paramWC Mpre Kxi).Ok := by
  rw [paramWC]
  refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ => ?_
  split
  · exact Comp.ok_pure _
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _

/-- `paramWC` on `M_pre`, `K_ξ` returns `⌊3 M_pre/(6 K_ξ)⌋` (natural division). -/
theorem out_paramWC (Mpre Kxi : ℕ) (ω : ℕ → Bool) :
    (prim.paramWC (Mpre : ℤ) (Kxi : ℤ)).out ω = some ((3 * Mpre) / (6 * Kxi)) := by
  rw [paramWC, Comp.out_bind, DetCost.out_run, Option.bind_some, Comp.out_bind, DetCost.out_run,
    Option.bind_some]
  by_cases hK : Kxi = 0
  · subst hK
    simp only [Nat.cast_zero, mul_zero, dif_pos, Nat.mul_zero, Nat.div_zero]
    rfl
  · have hne : (6 * (Kxi : ℤ)) ≠ 0 := by
      have : (0 : ℤ) < Kxi := by exact_mod_cast Nat.pos_of_ne_zero hK
      omega
    rw [dif_neg hne, Comp.out_bind, DetCost.out_run, Option.bind_some]
    change some _ = some _
    congr 1

/-- `⌈k · exp t⌉` at `P_log` for a ratio `t = c/d ≥ 0` and a literal `k`: `m = ⌈2t⌉` as in
`paramExpC`, then the series `S` by `expSumC` at `W = 2 P_log + m + 8`, `n = m + W + 2`, and
`⌈k S/2^W⌉ = −⌊−k S/2^W⌋` by `mul` and `divmod`. -/
@[glue_allow HAdd.hAdd@Nat rPrec, glue_allow HMul.hMul@Nat rPrec]
noncomputable def paramExpKC (Pl : ℕ) (k c d : ℤ) : Comp ℕ :=
  (prim.mul 2 c).run >>=ᶜ fun c2 =>
  if hd : d = 0 then Comp.pure 0 else
  (prim.divmod (-c2) d hd).run >>=ᶜ fun mq =>
  prim.expSumC (2 * Pl + (-mq.1).toNat + 8) c d
      ((-mq.1).toNat + (2 * Pl + (-mq.1).toNat + 8) + 2) >>=ᶜ fun S =>
  prim.pow2C (2 * Pl + (-mq.1).toNat + 8) >>=ᶜ fun D =>
  (prim.mul k S).run >>=ᶜ fun kS =>
  if hD : D = 0 then Comp.pure 0 else
  (prim.divmod (-kS) D hD).run >>=ᶜ fun qr => Comp.pure (-qr.1).toNat

theorem ok_paramExpKC (Pl : ℕ) (k c d : ℤ) : (prim.paramExpKC Pl k c d).Ok := by
  rw [paramExpKC]
  refine Comp.ok_bind (DetCost.ok_run _) fun _ => ?_
  split
  · exact Comp.ok_pure _
  · refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_expSumC _ _ _ _) fun _ =>
      Comp.ok_bind (prim.ok_pow2C _) fun D => Comp.ok_bind (DetCost.ok_run _) fun _ => ?_
    split
    · exact Comp.ok_pure _
    · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _

/-- `paramExpKC Pl k c d` returns `⌈k · expDy Pl (c/d)⌉₊` for `k, c ≥ 0`, `d > 0`. -/
theorem out_paramExpKC (Pl : ℕ) (k c d : ℤ) (hk : 0 ≤ k) (hc : 0 ≤ c) (hd : 0 < d)
    (ω : ℕ → Bool) :
    (prim.paramExpKC Pl k c d).out ω = some ⌈(k : ℚ) * expDy Pl ((c : ℚ) / d)⌉₊ := by
  lift c to ℕ using hc
  lift d to ℕ using hd.le
  have hd1 : 1 ≤ d := by exact_mod_cast hd
  have hdne : ((d : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hq : (((c : ℤ) : ℚ) / ((d : ℤ) : ℚ)) = ((c : ℕ) : ℚ) / ((d : ℕ) : ℚ) := by push_cast; ring
  have hD : ((2 : ℤ) ^ (2 * Pl + (-(-(2 * (c : ℤ)) / (d : ℤ))).toNat + 8)) ≠ 0 := by positivity
  rw [paramExpKC, Comp.out_bind, DetCost.out_run, Option.bind_some, dif_neg hdne, Comp.out_bind,
    DetCost.out_run, Option.bind_some, Comp.out_bind, prim.out_expSumC _ c d _ hd1,
    Option.bind_some, Comp.out_bind, Primitives.out_pow2C prim, Option.bind_some, Comp.out_bind,
    DetCost.out_run, Option.bind_some, dif_neg hD, Comp.out_bind, DetCost.out_run,
    Option.bind_some, hq]
  change some _ = some _
  congr 1
  rw [expDy_ratio_nonneg Pl c d hd1, ← expM_ratio c d hd1]
  dsimp only
  have hW : 2 * Pl + expM ((c : ℚ) / d) + 8 = expW Pl ((c : ℚ) / d) := rfl
  rw [hW]
  have e : (k : ℚ) * ((expSum (expW Pl ((c : ℚ) / d)) c d
        (expM ((c : ℚ) / d) + expW Pl ((c : ℚ) / d) + 2) : ℕ) / 2 ^ expW Pl ((c : ℚ) / d))
      = ((k * ((expSum (expW Pl ((c : ℚ) / d)) c d
        (expM ((c : ℚ) / d) + expW Pl ((c : ℚ) / d) + 2) : ℕ) : ℤ) : ℤ) : ℚ)
        / 2 ^ expW Pl ((c : ℚ) / d) := by push_cast; ring
  rw [e, natCeil_div_pow2]

/-- `Mcf` from the numerator `x = rt` of `Λ̂_{1/3}`: `t = 31 Λ̂/10 = 31 x/(10·2^{30})`, `k = 16`. -/
noncomputable def paramMcfC (Pl : ℕ) (x : ℤ) : Comp ℕ :=
  (prim.mul 31 x).run >>=ᶜ fun c =>
  prim.pow2C 30 >>=ᶜ fun D =>
  (prim.mul 10 D).run >>=ᶜ fun d => prim.paramExpKC Pl 16 c d

theorem ok_paramMcfC (Pl : ℕ) (x : ℤ) : (prim.paramMcfC Pl x).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_pow2C _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => prim.ok_paramExpKC _ _ _ _

theorem paramMcfC_eq {N : ℕ} (hN : Nalg < N) :
    (Params.ofN N).Mcf = ⌈((16 : ℤ) : ℚ) * expDy (Plog N)
      ((((31 : ℤ) * ((rt N : ℕ) : ℤ) : ℤ) : ℚ) / (((10 : ℤ) * 2 ^ 30 : ℤ) : ℚ))⌉₊ := by
  show ⌈16 * expDy ⌈60 * L2hVal N ^ 2 + 40⌉₊ (31 / 10 * Λ13hVal N)⌉₊ = _
  rw [(Plog_eq N).resolve_right (by simp [hN]), Λ13hVal_eq hN]
  congr 3
  push_cast
  ring

/-- `paramMcfC` on the numerator of `Λ̂_{1/3}` returns the field `Mcf` of `Params.ofN N`. -/
theorem out_paramMcfC {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramMcfC (Plog N) ((rt N : ℕ) : ℤ)).out ω = some (Params.ofN N).Mcf := by
  rw [paramMcfC_eq hN, paramMcfC, Comp.out_bind, DetCost.out_run, Option.bind_some,
    Comp.out_bind, Primitives.out_pow2C prim, Option.bind_some, Comp.out_bind, DetCost.out_run,
    Option.bind_some, prim.out_paramExpKC _ _ _ _ (by norm_num) (by positivity) (by positivity)]

end Primitives

namespace Primitives

variable (prim : Primitives)

open FixedPoint ParamB

/-- `⌈k · exp(−t)⌉` at `P_log` for a ratio `t = c/d ≥ 0` and a computed multiplier `k`: `m`, `W`,
`n` as in `paramExpKC`, the series `S` at `|t|` by `expSumC`, `2^W` by `pow2C`, the product
`k 2^W` by `mul`, and `⌈k 2^W/S⌉ = −⌊−k 2^W/S⌋` by `divmod` (`S = 0` returns `0`). -/
@[glue_allow HAdd.hAdd@Nat rPrec, glue_allow HMul.hMul@Nat rPrec]
noncomputable def paramExpNegKC (Pl : ℕ) (k c d : ℤ) : Comp ℕ :=
  (prim.mul 2 c).run >>=ᶜ fun c2 =>
  if hd : d = 0 then Comp.pure 0 else
  (prim.divmod (-c2) d hd).run >>=ᶜ fun mq =>
  prim.expSumC (2 * Pl + (-mq.1).toNat + 8) c d
      ((-mq.1).toNat + (2 * Pl + (-mq.1).toNat + 8) + 2) >>=ᶜ fun S =>
  prim.pow2C (2 * Pl + (-mq.1).toNat + 8) >>=ᶜ fun D =>
  (prim.mul k D).run >>=ᶜ fun kD =>
  if hS : S = 0 then Comp.pure 0 else
  (prim.divmod (-kD) S hS).run >>=ᶜ fun qr => Comp.pure (-qr.1).toNat

theorem ok_paramExpNegKC (Pl : ℕ) (k c d : ℤ) : (prim.paramExpNegKC Pl k c d).Ok := by
  rw [paramExpNegKC]
  refine Comp.ok_bind (DetCost.ok_run _) fun _ => ?_
  split
  · exact Comp.ok_pure _
  · refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_expSumC _ _ _ _) fun _ =>
      Comp.ok_bind (prim.ok_pow2C _) fun D => Comp.ok_bind (DetCost.ok_run _) fun _ => ?_
    split
    · exact Comp.ok_pure _
    · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _

/-- `paramExpNegKC Pl k c d` returns `⌈k · expDy Pl (−(c/d))⌉₊` for `k, c ≥ 0`, `d > 0`. -/
theorem out_paramExpNegKC (Pl : ℕ) (k c d : ℤ) (hk : 0 ≤ k) (hc : 0 ≤ c) (hd : 0 < d)
    (ω : ℕ → Bool) :
    (prim.paramExpNegKC Pl k c d).out ω = some ⌈(k : ℚ) * expDy Pl (-((c : ℚ) / d))⌉₊ := by
  lift c to ℕ using hc
  lift d to ℕ using hd.le
  have hd1 : 1 ≤ d := by exact_mod_cast hd
  have hdne : ((d : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hq : (((c : ℤ) : ℚ) / ((d : ℤ) : ℚ)) = ((c : ℕ) : ℚ) / ((d : ℕ) : ℚ) := by push_cast; ring
  have hn : 1 ≤ expM ((c : ℚ) / d) + expW Pl ((c : ℚ) / d) + 2 := by omega
  have hSpos : 0 < expSum (expW Pl ((c : ℚ) / d)) c d
      (expM ((c : ℚ) / d) + expW Pl ((c : ℚ) / d) + 2) := expSum_pos _ _ _ _ hn
  have hSne : ((expSum (expW Pl ((c : ℚ) / d)) c d
      (expM ((c : ℚ) / d) + expW Pl ((c : ℚ) / d) + 2) : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast hSpos.ne'
  rw [paramExpNegKC, Comp.out_bind, DetCost.out_run, Option.bind_some, dif_neg hdne,
    Comp.out_bind, DetCost.out_run, Option.bind_some, Comp.out_bind,
    prim.out_expSumC _ c d _ hd1, Option.bind_some, Comp.out_bind, Primitives.out_pow2C prim,
    Option.bind_some, Comp.out_bind, DetCost.out_run, Option.bind_some]
  dsimp only
  rw [← expM_ratio c d hd1]
  have hW : 2 * Pl + expM ((c : ℚ) / d) + 8 = expW Pl ((c : ℚ) / d) := rfl
  rw [hW, dif_neg hSne, Comp.out_bind, DetCost.out_run, Option.bind_some, hq]
  change some _ = some _
  congr 1
  rw [expDy_neg_ratio Pl c d hd1]
  dsimp only
  generalize expSum (expW Pl ((c : ℚ) / d)) c d
    (expM ((c : ℚ) / d) + expW Pl ((c : ℚ) / d) + 2) = S
  have e : (k : ℚ) * (2 ^ expW Pl ((c : ℚ) / d) / (S : ℚ))
      = ((k * 2 ^ expW Pl ((c : ℚ) / d) : ℤ) : ℚ) / ((S : ℕ) : ℚ) := by push_cast; ring
  rw [e, ← Int.ceil_toNat, Rat.ceil_intCast_div_natCast]

/-- `Wcut` from `W` and the numerator `x = rt23` of `Λ̂_{2/3}`: `t = x/2^{30}`,
`k = max 1 W` (a selection, glue). -/
@[glue_allow Max.max@Nat rGuard]
noncomputable def paramWcutC (Pl W : ℕ) (x : ℤ) : Comp ℕ :=
  prim.pow2C 30 >>=ᶜ fun D => prim.paramExpNegKC Pl ((max 1 W : ℕ) : ℤ) x D

theorem ok_paramWcutC (Pl W : ℕ) (x : ℤ) : (prim.paramWcutC Pl W x).Ok :=
  Comp.ok_bind (prim.ok_pow2C _) fun _ => prim.ok_paramExpNegKC _ _ _ _

theorem paramWcutC_eq {N : ℕ} (hN : Nalg < N) :
    (Params.ofN N).Wcut = ⌈(((max 1 (Params.ofN N).W : ℕ) : ℤ) : ℚ) *
      expDy (Plog N) (-((((rt23 N : ℕ) : ℤ) : ℚ) / (((2 : ℤ) ^ 30 : ℤ) : ℚ)))⌉₊ := by
  show ⌈(max 1 (((Params.scalarRecord N).W : ℕ) : ℚ)) *
    expDy (Params.scalarRecord N).Plog (-(Params.scalarRecord N).Λ23h)⌉₊ = _
  have hP : (Params.scalarRecord N).Plog = Plog N :=
    (Plog_eq N).resolve_right (by simp [hN])
  have hL : (Params.scalarRecord N).Λ23h = ((rt23 N : ℕ) : ℚ) / 2 ^ 30 := Λ23hVal_eq hN
  rw [hP, hL]
  push_cast
  try rfl

/-- `paramWcutC` on `W` and the numerator of `Λ̂_{2/3}` returns the field `Wcut`. -/
theorem out_paramWcutC {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramWcutC (Plog N) (Params.ofN N).W ((rt23 N : ℕ) : ℤ)).out ω =
      some (Params.ofN N).Wcut := by
  rw [paramWcutC_eq hN, paramWcutC, Comp.out_bind, Primitives.out_pow2C prim, Option.bind_some,
    prim.out_paramExpNegKC _ _ _ _ (by positivity) (by positivity) (by positivity)]

/-- The field `W` of `Params.ofN N` is the natural quotient `⌊3 M_pre/(6 K_ξ)⌋`. -/
theorem paramWC_eq (N : ℕ) :
    (Params.ofN N).W = (3 * (Params.ofN N).Mpre) / (6 * (Params.ofN N).Kξ) := rfl

theorem out_paramWC_ofN (N : ℕ) (ω : ℕ → Bool) :
    (prim.paramWC ((Params.ofN N).Mpre : ℤ) ((Params.ofN N).Kξ : ℤ)).out ω =
      some (Params.ofN N).W := prim.out_paramWC _ _ ω

end Primitives

/-! ### The shared prefix and the remaining base quantities -/

namespace Primitives

variable (prim : Primitives)

open FixedPoint ParamB

/-- `R₁ = ln̂ N₂` (the first step of `paramBCore`). -/
@[glue_allow ParamsVal.P0 rPrec, glue_allow lg rPrec]
noncomputable def paramR1C (N : ℕ) : Comp ℤ :=
  prim.lnDyC (P0 N) (N : ℤ) ((1 : ℕ) : ℤ) (by norm_num) (lg N)

theorem ok_paramR1C (N : ℕ) : (prim.paramR1C N).Ok := prim.ok_lnDyC _ _ _ _ _

theorem out_paramR1C {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramR1C N).out ω = some (R1 N) := by
  have h := bok_lg hN
  have hE := h.hE
  exact (prim.detB_lnDyC (P := P0 N) (U := N) (V := 1) (by norm_num) (E := BE (lg N)) le_rfl
      (lt_two_pow_lg N)
      (by have h0 := one_le_lg N
          have : (2 : ℕ) ^ 1 ≤ 2 ^ lg N := Nat.pow_le_pow_right (by norm_num) h0
          omega)
      (le_BE hE (a := 0) (b := 0) (c := 1) (d := 2) (by have := lgN_le h; omega) (by norm_num))
      (lnFixBound_one h) (lnFixRh_one h)).out ω

/-- `R₂ = ln̂ ln̂ N₂` from `R₁`: `reduce2C`, `pow2C`, the zero guard, then `lnDyC` (the second
step of `paramBCore`). -/
@[glue_allow HAdd.hAdd@Nat rPrec, glue_allow ParamsVal.P0 rPrec, glue_allow lg rPrec]
noncomputable def paramR2C (N : ℕ) (R1 : ℤ) : Comp ℤ :=
  prim.reduce2C R1 (P0 N) >>=ᶜ fun s1 =>
  prim.pow2C s1.2.toNat >>=ᶜ fun v1 =>
  if hv1 : v1 = 0 then Comp.pure 0 else
  prim.lnDyC (P0 N) s1.1 v1 hv1 (P0 N + lg N + 3)

theorem ok_paramR2C (N : ℕ) (R1 : ℤ) : (prim.paramR2C N R1).Ok := by
  rw [paramR2C]
  refine Comp.ok_bind (prim.ok_reduce2C _ _) fun _ => Comp.ok_bind (prim.ok_pow2C _) fun v1 => ?_
  split
  · exact Comp.ok_pure _
  · exact prim.ok_lnDyC _ _ _ _ _

theorem out_paramR2C {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramR2C N (R1 N)).out ω = some (R2 N) := by
  have h := bok_lg hN
  have hE := h.hE
  have hX2 : 2 ≤ BE (lg N) :=
    le_BE hE (a := 0) (b := 0) (c := 0) (d := 2) (by norm_num) (by norm_num)
  have hv1ne : ((v1 N : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (by have := one_le_v1 N; omega)
  have hpair1 : ((strip2 (R1 N) (P0 N)).1, (((strip2 (R1 N) (P0 N)).2 : ℕ) : ℤ))
      = (((u1 N : ℕ) : ℤ), ((j1 N : ℕ) : ℤ)) := by
    have e1 : ((u1 N : ℕ) : ℤ) = (strip2 (R1 N) (P0 N)).1 := u1_cast N
    have e2 : ((j1 N : ℕ) : ℤ) = (((strip2 (R1 N) (P0 N)).2 : ℕ) : ℤ) := rfl
    rw [e1, e2]
  have h2 : DetB (prim.reduce2C (R1 N) (P0 N)) (((u1 N : ℕ) : ℤ), ((j1 N : ℕ) : ℤ))
      (P0 N * (3 * (prim.C * BE (lg N) ^ 2))) (6 * (BE (lg N) + 1) + prim.C * BE (lg N)) :=
    (prim.detB_reduce2C (E := BE (lg N)) (fits_R1 h)
      (lt_two_pow_BE hE (k := 2 * lg N + 81)
        (by have := P0_le h; have := le_two_pow (2 * lg N + 81); omega)
        (a := 0) (b := 0) (c := 2) (d := 81) (by omega) (by norm_num)) hX2).of_eq hpair1
  have h3 : DetB (prim.pow2C (j1 N)) (((v1 N : ℕ) : ℤ))
      (j1 N * (prim.C * BE (lg N) ^ 2)) (BE (lg N) + 1 + prim.C * BE (lg N)) :=
    (prim.detB_pow2C (j1 N) (E := BE (lg N))
      (le_BE hE (a := 0) (b := 0) (c := 2) (d := 82)
        (by have := j1_le N; have := P0_le h; omega) (by norm_num))).of_eq (v1_cast N).symm
  have h4 : DetB (prim.lnDyC (P0 N) ((u1 N : ℕ) : ℤ) ((v1 N : ℕ) : ℤ) hv1ne (P0 N + lg N + 3))
      (R2 N) ((3 * (P0 N + lg N + 3) + 16 * lnPrec (P0 N) (u1 N) (v1 N) + 16)
        * (prim.C * BE (lg N) ^ 2)) (23 * (BE (lg N) + 1) + prim.C * BE (lg N)) :=
    prim.detB_lnDyC (P := P0 N) (U := u1 N) (V := v1 N) hv1ne (E := BE (lg N)) (one_le_v1 N)
      (lt_of_lt_of_le (u1_lt_pow h) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (lt_of_le_of_lt (v1_le N)
        (Nat.pow_lt_pow_right (by norm_num) (by have := one_le_lg N; omega)))
      (le_BE hE (a := 0) (b := 0) (c := 3) (d := 85)
        (by have := P0_le h; have := lgN_le h; omega) (by norm_num))
      (lnFixBound_two h) (lnFixRh_two h)
  rw [paramR2C, Comp.out_bind, h2.out _, Option.bind_some, Comp.out_bind]
  dsimp only
  rw [Int.toNat_natCast, h3.out _, Option.bind_some, dif_neg hv1ne]
  exact h4.out _

/-- `Λ̂_{1/3}` from `R₁`, `R₂`: two `mul`, then `rootDyC 3` (the root step of `paramBCore`). -/
@[glue_allow HAdd.hAdd@Nat rPrec, glue_allow HMul.hMul@Nat rPrec,
  glue_allow ParamsVal.P0 rPrec, glue_allow lg rPrec]
noncomputable def paramLam13C (N : ℕ) (R1 R2 : ℤ) : Comp ℤ :=
  (prim.mul R2 R2).run >>=ᶜ fun sq =>
  (prim.mul R1 sq).run >>=ᶜ fun A =>
  prim.rootDyC 3 A (3 * P0 N) (P0 N + 2 * lg N + 37)

theorem ok_paramLam13C (N : ℕ) (R1 R2 : ℤ) : (prim.paramLam13C N R1 R2).Ok := by
  rw [paramLam13C]
  exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    prim.ok_rootDyC _ _ _ _

/-- `paramLam13C` on `R₁`, `R₂` returns the numerator of `Λ̂_{1/3}`. -/
theorem out_paramLam13C {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramLam13C N (R1 N) (R2 N)).out ω = some ((rt N : ℕ) : ℤ) := by
  have h := bok_lg hN
  have hE := h.hE
  have hroot : Comp.DetB (prim.rootDyC 3 (Anum N) (3 * P0 N) (P0 N + 2 * lg N + 37))
      ((rt N : ℕ) : ℤ) _ _ :=
    prim.detB_rootDyC (k := 3) (by norm_num) (Anum_nonneg N) (s := 3 * P0 N)
      (L := P0 N + 2 * lg N + 37) (E := BE (lg N)) (by have := P0_ge N; omega)
      (le_BE hE (a := 0) (b := 0) (c := 6) (d := 242) (by have := P0_le h; omega) (by norm_num))
      (fits_Anum h) (rootInput_lt h)
      (le_BE hE (a := 0) (b := 0) (c := 12) (d := 355)
        (by have := P0_le h; have := lgN_le h; omega) (by norm_num))
  rw [paramLam13C, Comp.out_bind, DetCost.out_run, Option.bind_some, Comp.out_bind,
    DetCost.out_run, Option.bind_some, A_eq_Anum N]
  exact hroot.out _

/-- `P_log = ⌈60 L̂₂² + 40⌉` from the numerator `L2` of `L̂₂`: `60 L2² + 40 · 2^{60}` by `mul`,
`mul`, `pow2C`, `mul`, `add`, then `⌈·/2^{60}⌉ = −⌊−·/2^{60}⌋` by `divmod`. -/
noncomputable def paramPlogC (L2 : ℤ) : Comp ℕ :=
  (prim.mul L2 L2).run >>=ᶜ fun sq =>
  (prim.mul 60 sq).run >>=ᶜ fun sq60 =>
  prim.pow2C 60 >>=ᶜ fun p60 =>
  (prim.mul 40 p60).run >>=ᶜ fun c40 =>
  (prim.add sq60 c40).run >>=ᶜ fun pnum =>
  if hp60 : p60 = 0 then Comp.pure 0 else
  (prim.divmod (-pnum) p60 hp60).run >>=ᶜ fun pq => Comp.pure (-pq.1).toNat

theorem ok_paramPlogC (L2 : ℤ) : (prim.paramPlogC L2).Ok := by
  rw [paramPlogC]
  refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (prim.ok_pow2C _) fun p60 => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => ?_
  split
  · exact Comp.ok_pure _
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _

/-- `paramPlogC` on the numerator of `L̂₂` returns `P_log N₂`. -/
theorem out_paramPlogC (N : ℕ) (ω : ℕ → Bool) :
    (prim.paramPlogC (L2num N)).out ω = some (Plog N) := by
  have hp60ne : ((2 : ℤ)) ^ 60 ≠ 0 := by positivity
  rw [paramPlogC, Comp.out_bind, DetCost.out_run, Option.bind_some, Comp.out_bind,
    DetCost.out_run, Option.bind_some, Comp.out_bind, Primitives.out_pow2C prim,
    Option.bind_some, Comp.out_bind, DetCost.out_run, Option.bind_some, Comp.out_bind,
    DetCost.out_run, Option.bind_some, dif_neg hp60ne, Comp.out_bind, DetCost.out_run,
    Option.bind_some]
  change some _ = some _
  exact congrArg some (pq_Plog N)

/-- `B = ⌈exp(18 Λ̂_{1/3})⌉` from the numerator of `Λ̂_{1/3}`. -/
noncomputable def paramBC (Pl : ℕ) (x : ℤ) : Comp ℕ := prim.paramExpMulC Pl (18 : ℤ) 30 x

theorem ok_paramBC (Pl : ℕ) (x : ℤ) : (prim.paramBC Pl x).Ok := prim.ok_paramExpMulC _ _ _ _

theorem paramBC_eq {N : ℕ} (hN : Nalg < N) :
    (Params.ofN N).B = _root_.IntegerFactorization.expCeil (Plog N)
      (((18 : ℤ) : ℚ) * (((rt N : ℕ) : ℤ) : ℚ) / 2 ^ 30) := by
  show _root_.IntegerFactorization.expCeil ⌈60 * L2hVal N ^ 2 + 40⌉₊ (18 * Λ13hVal N) = _
  rw [(Plog_eq N).resolve_right (by simp [hN]), Λ13hVal_eq hN]
  congr 1
  push_cast
  ring

theorem out_paramBC {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramBC (Plog N) (((rt N : ℕ) : ℤ))).out ω = some (Params.ofN N).B := by
  rw [paramBC_eq hN, paramBC, prim.out_paramExpMulC _ _ _ _ (by norm_num) (by positivity)]

end Primitives

/-! ### The assembled computation `paramsCoreC` -/

/-- The record assembled from the computed numerators (`2^{-30}ℤ` for the five dyadic
approximations and `L̂₁^{1/4}`, `2^{-P_log}ℤ` for `κ̂₀`) and the computed integers. -/
def Params.assemble (N : ℕ) (L1 L2 x13 x23 xU xq kap : ℤ)
    (Pl B G Mpre Kxi Wcut Sskew Mbins Mwed H0 K0 Egcd Kch Mcf Tout : ℕ) : Params where
  N := N
  L1h := (L1 : ℚ) / 2 ^ 30
  L2h := (L2 : ℚ) / 2 ^ 30
  Λ13h := (x13 : ℚ) / 2 ^ 30
  Λ23h := (x23 : ℚ) / 2 ^ 30
  Υh := (xU : ℚ) / 2 ^ 30
  L1qh := (xq : ℚ) / 2 ^ 30
  κ0h := (kap : ℚ) / 2 ^ Pl
  B := B
  G := G
  Mpre := Mpre
  Kξ := Kxi
  Wcut := Wcut
  Sskew := Sskew
  Mbins := Mbins
  Mwed := Mwed
  H0 := H0
  K0 := K0
  Egcd := Egcd
  Kch := Kch
  Mcf := Mcf
  Tout := Tout

namespace Primitives

variable (prim : Primitives)

open FixedPoint ParamB

/-- `L̂₂ = round_{2^{-30}}(R₂)`: the numerator, as for `paramL1hC`. -/
noncomputable def paramL2hC (N : ℕ) (R2 : ℤ) : Comp ℤ := prim.roundDyC 30 (P0 N) R2

theorem ok_paramL2hC (N : ℕ) (R2 : ℤ) : (prim.paramL2hC N R2).Ok := prim.ok_roundDyC _ _ _

theorem out_paramL2hC (N : ℕ) (ω : ℕ → Bool) :
    (prim.paramL2hC N (R2 N)).out ω = some (L2num N) :=
  out_roundDyC prim _ _ _ ω

open Classical in
/-- Everything after `R₁`, `R₂`: the base quantities, the eleven `expCeil` fields, `M_cf`, then
`W` and `W_cut`, assembled into the record; the second component is the (classical) validity
verdict, which is not an algorithmic step. -/
noncomputable def paramsTailC (N : ℕ) (R1 R2 : ℤ) : Comp (Params × Bool) :=
  prim.paramL2hC N R2 >>=ᶜ fun L2 =>
  prim.paramPlogC L2 >>=ᶜ fun Pl =>
  prim.paramL1hC N R1 >>=ᶜ fun L1 =>
  prim.paramLam13C N R1 R2 >>=ᶜ fun x13 =>
  prim.paramLam23C N R1 R2 >>=ᶜ fun x23 =>
  prim.paramUpsC N R1 R2 >>=ᶜ fun xU =>
  prim.paramL1qhC N L1 >>=ᶜ fun xq =>
  prim.halfLn2DyC Pl >>=ᶜ fun kap =>
  prim.paramBC Pl x13 >>=ᶜ fun B =>
  prim.paramGC Pl x23 >>=ᶜ fun G =>
  prim.paramMpreC Pl x23 >>=ᶜ fun Mpre =>
  prim.paramKxiC Pl L2 >>=ᶜ fun Kxi =>
  prim.paramSskewC Pl x13 >>=ᶜ fun Sskew =>
  prim.paramMbinsC Pl x13 >>=ᶜ fun Mbins =>
  prim.paramMwedC Pl L2 >>=ᶜ fun Mwed =>
  prim.paramH0C Pl x13 >>=ᶜ fun H0 =>
  prim.paramK0C Pl L2 >>=ᶜ fun K0 =>
  prim.paramEgcdC Pl xq >>=ᶜ fun Egcd =>
  prim.paramKchC Pl x13 >>=ᶜ fun Kch =>
  prim.paramToutC Pl x13 >>=ᶜ fun Tout =>
  prim.paramMcfC Pl x13 >>=ᶜ fun Mcf =>
  prim.paramWC (Mpre : ℤ) (Kxi : ℤ) >>=ᶜ fun W =>
  prim.paramWcutC Pl W x23 >>=ᶜ fun Wcut =>
  Comp.pure (Params.assemble N L1 L2 x13 x23 xU xq kap Pl B G Mpre Kxi Wcut Sskew Mbins Mwed
      H0 K0 Egcd Kch Mcf Tout,
    decide (Params.assemble N L1 L2 x13 x23 xU xq kap Pl B G Mpre Kxi Wcut Sskew Mbins Mwed
      H0 K0 Egcd Kch Mcf Tout).Valid)

/-- **`paramsCoreC`**: the whole parameter computation from the §2.1 primitives. -/
noncomputable def paramsCoreC (N : ℕ) : Comp (Params × Bool) :=
  prim.paramR1C N >>=ᶜ fun R1 => prim.paramR2C N R1 >>=ᶜ fun R2 => prim.paramsTailC N R1 R2

theorem ok_halfLn2DyC (P : ℕ) : (prim.halfLn2DyC P).Ok := by
  rw [halfLn2DyC]
  exact Comp.ok_bind (prim.ok_log2FloorC _ _ _ _) fun _ =>
    Comp.ok_bind (prim.ok_lnFixC _ _ _ _ _) fun _ => prim.ok_roundDyC _ _ _

theorem ok_paramsTailC (N : ℕ) (R1 R2 : ℤ) : (prim.paramsTailC N R1 R2).Ok := by
  unfold paramsTailC
  refine Comp.ok_bind (prim.ok_paramL2hC _ _) fun _ => Comp.ok_bind (prim.ok_paramPlogC _) fun _ =>
    Comp.ok_bind (prim.ok_paramL1hC _ _) fun _ => Comp.ok_bind (prim.ok_paramLam13C _ _ _) fun _ =>
    Comp.ok_bind (prim.ok_paramLam23C _ _ _) fun _ =>
    Comp.ok_bind (prim.ok_paramUpsC _ _ _) fun _ =>
    Comp.ok_bind (prim.ok_paramL1qhC _ _) fun _ => Comp.ok_bind (prim.ok_halfLn2DyC _) fun _ =>
    Comp.ok_bind (prim.ok_paramBC _ _) fun _ => Comp.ok_bind (prim.ok_paramGC _ _) fun _ =>
    Comp.ok_bind (prim.ok_paramMpreC _ _) fun _ => Comp.ok_bind (prim.ok_paramKxiC _ _) fun _ =>
    Comp.ok_bind (prim.ok_paramSskewC _ _) fun _ => Comp.ok_bind (prim.ok_paramMbinsC _ _) fun _ =>
    Comp.ok_bind (prim.ok_paramMwedC _ _) fun _ => Comp.ok_bind (prim.ok_paramH0C _ _) fun _ =>
    Comp.ok_bind (prim.ok_paramK0C _ _) fun _ => Comp.ok_bind (prim.ok_paramEgcdC _ _) fun _ =>
    Comp.ok_bind (prim.ok_paramKchC _ _) fun _ => Comp.ok_bind (prim.ok_paramToutC _ _) fun _ =>
    Comp.ok_bind (prim.ok_paramMcfC _ _) fun _ => Comp.ok_bind (prim.ok_paramWC _ _) fun _ =>
    Comp.ok_bind (prim.ok_paramWcutC _ _ _) fun _ => Comp.ok_pure _

theorem ok_paramsCoreC (N : ℕ) : (prim.paramsCoreC N).Ok :=
  Comp.ok_bind (prim.ok_paramR1C _) fun _ => Comp.ok_bind (prim.ok_paramR2C _ _) fun _ =>
    prim.ok_paramsTailC _ _ _

/-- The record assembled from the pieces' values is `Params.ofN N`. -/
theorem assemble_ofN {N : ℕ} (hN : Nalg < N) :
    Params.assemble N (L1num N) (L2num N) ((rt N : ℕ) : ℤ) ((rt23 N : ℕ) : ℤ)
      ((rtU N : ℕ) : ℤ) ((rtL1q N : ℕ) : ℤ) (halfLn2Num (Plog N)) (Plog N)
      (Params.ofN N).B (Params.ofN N).G (Params.ofN N).Mpre (Params.ofN N).Kξ
      (Params.ofN N).Wcut (Params.ofN N).Sskew (Params.ofN N).Mbins (Params.ofN N).Mwed
      (Params.ofN N).H0 (Params.ofN N).K0 (Params.ofN N).Egcd (Params.ofN N).Kch
      (Params.ofN N).Mcf (Params.ofN N).Tout = Params.ofN N := by
  have e1 := paramL1hC_eq hN
  have e2 : (Params.ofN N).L2h = ((L2num N : ℤ) : ℚ) / 2 ^ 30 := L2hVal_eq hN
  have e13 : (Params.ofN N).Λ13h = (((rt N : ℕ) : ℤ) : ℚ) / 2 ^ 30 := by
    show Λ13hVal N = _
    rw [Λ13hVal_eq hN]; push_cast; rfl
  have e23 : (Params.ofN N).Λ23h = (((rt23 N : ℕ) : ℤ) : ℚ) / 2 ^ 30 := by
    rw [paramLam23C_eq hN]; push_cast; rfl
  have eU : (Params.ofN N).Υh = (((rtU N : ℕ) : ℤ) : ℚ) / 2 ^ 30 := by
    rw [paramUpsC_eq hN]; push_cast; rfl
  have eq4 : (Params.ofN N).L1qh = (((rtL1q N : ℕ) : ℤ) : ℚ) / 2 ^ 30 := by
    rw [paramL1qhC_eq hN]; push_cast; rfl
  have ek := paramKappa0h_eq hN
  unfold Params.assemble
  rw [← e1, ← e2, ← e13, ← e23, ← eU, ← eq4, ← ek]
  rfl

open Classical in
/-- The tail on `R₁ N`, `R₂ N` returns `Params.ofN N` with its validity verdict. -/
theorem out_paramsTailC {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramsTailC N (R1 N) (R2 N)).out ω =
      some (Params.ofN N, decide (Params.ofN N).Valid) := by
  unfold paramsTailC
  rw [Comp.out_bind, prim.out_paramL2hC, Option.bind_some, Comp.out_bind, prim.out_paramPlogC,
    Option.bind_some, Comp.out_bind, prim.out_paramL1hC, Option.bind_some, Comp.out_bind,
    prim.out_paramLam13C hN, Option.bind_some, Comp.out_bind, prim.out_paramLam23C hN,
    Option.bind_some,
    Comp.out_bind, prim.out_paramUpsC hN, Option.bind_some, Comp.out_bind, prim.out_paramL1qhC hN,
    Option.bind_some, Comp.out_bind, prim.out_halfLn2DyC_plog hN, Option.bind_some, Comp.out_bind,
    prim.out_paramBC hN, Option.bind_some, Comp.out_bind, prim.out_paramGC hN, Option.bind_some,
    Comp.out_bind, prim.out_paramMpreC hN, Option.bind_some, Comp.out_bind, prim.out_paramKxiC hN,
    Option.bind_some, Comp.out_bind, prim.out_paramSskewC hN, Option.bind_some, Comp.out_bind,
    prim.out_paramMbinsC hN, Option.bind_some, Comp.out_bind, prim.out_paramMwedC hN,
    Option.bind_some,
    Comp.out_bind, prim.out_paramH0C hN, Option.bind_some, Comp.out_bind, prim.out_paramK0C hN,
    Option.bind_some, Comp.out_bind, prim.out_paramEgcdC hN, Option.bind_some, Comp.out_bind,
    prim.out_paramKchC hN, Option.bind_some, Comp.out_bind, prim.out_paramToutC hN,
    Option.bind_some,
    Comp.out_bind, prim.out_paramMcfC hN, Option.bind_some, Comp.out_bind, prim.out_paramWC_ofN,
    Option.bind_some, Comp.out_bind, prim.out_paramWcutC hN, Option.bind_some, Primitives.out_pure]
  rw [assemble_ofN hN]

open Classical in
/-- **Value of `paramsCoreC`**: `Params.ofN N` and its validity verdict, on every coin sequence. -/
theorem out_paramsCoreC {N : ℕ} (hN : Nalg < N) (ω : ℕ → Bool) :
    (prim.paramsCoreC N).out ω = some (Params.ofN N, decide (Params.ofN N).Valid) := by
  unfold paramsCoreC
  rw [Comp.out_bind, prim.out_paramR1C hN, Option.bind_some, Comp.out_bind, prim.out_paramR2C hN,
    Option.bind_some]
  exact prim.out_paramsTailC hN _

end Primitives

end IntegerFactorization
