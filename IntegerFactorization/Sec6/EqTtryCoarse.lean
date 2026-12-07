module

public import IntegerFactorization.Sec6.EqTtryComp

@[expose] public section

/-!
# `eqTtryC` at the coarse operand bound

`detB_eqTtryC` with every operand hypothesis discharged at `E = 2^30 (B+1)²`, `B = (C+3)·16ℓ²`,
`ℓ = lg N` (the descent's unit, `Sec6/DescentCostTree.lean`).
-/

namespace IntegerFactorization

namespace EqTtry

open Primitives _root_.IntegerFactorization.EqTtry.FixedPoint
open Real

variable (prim : Primitives)

/-- The time coefficient of `eqTtryC` is at most `515 (ℓ+1)`, for `κ ∈ [0, 4]`. -/
theorem eqTtryTimeCoeff_le {P : Params} {ℓ : ℕ} (h : Coarse P ℓ) (hlg : lg P.N ≤ ℓ) {κ : ℚ}
    (hκle : (κ : ℝ) ≤ 4) (hκ0 : 0 ≤ κ) : eqTtryTimeCoeff P κ ≤ 515 * (ℓ + 1) := by
  unfold eqTtryTimeCoeff eqEighthTimeCoeff ttryTimeCoeff
  have h1 := eqW_le h
  have h2 := eqN_le h
  have h3 := ttW_le h hκle hκ0
  have h4 := ttN_le h hκle hκ0
  have h5 := h.hPlog
  omega

/-- **`detB_eqTtryC` at the coarse operand bound** `E = 2^30 (B+1)²`, `B = (C+3)·16ℓ²`,
`ℓ = lg N`: every operand hypothesis of `detB_eqTtryC` holds for `κ ∈ {2, 11/4}` once `E_q` and
`T_try` are at most `N`. -/
theorem detB_eqTtryC_coarse (hC : 1 ≤ prim.C) (P : Params) (q : ℕ) (κ : ℚ)
    (h : Coarse P (lg P.N)) (hN : 1 ≤ P.N) (hqN : q ≤ P.N) (hq0 : q ≠ 0) (hΛ : 0 < P.Λ13h)
    (hL1 : 0 < P.L1h) (hEfun : 0 < P.Efun q) (hκ : κ = 2 ∨ κ = 11 / 4)
    (hEN : P.Efun q ≤ P.N) (hTN : P.TtryQ q κ ≤ P.N) :
    IntegerFactorization.Comp.DetB (eqTtryC prim P q κ) (P.Efun q, P.TtryQ q κ)
      (eqTtryTimeCoeff P κ * (prim.C * (operandE (operandB prim.C (lg P.N))) ^ 2))
      (42 * (operandE (operandB prim.C (lg P.N)) + 1) +
        prim.C * operandE (operandB prim.C (lg P.N))) := by
  set ℓ := lg P.N with hℓdef
  set Eo := operandE (operandB prim.C ℓ) with hEo
  have hκnum : κ.num.natAbs ≤ 11 := by rcases hκ with rfl | rfl <;> norm_num
  have hκden : κ.den ≤ 4 := by rcases hκ with rfl | rfl <;> norm_num
  have hκ0 : 0 ≤ κ := by rcases hκ with rfl | rfl <;> norm_num
  have hκpos : 0 < κ := by rcases hκ with rfl | rfl <;> norm_num
  have hκle : (κ : ℝ) ≤ 4 := by rcases hκ with rfl | rfl <;> norm_num
  have hlin : ∀ a b : ℕ, a ≤ 10 ^ 5 → b ≤ 10 ^ 5 → a * ℓ + b < Eo := fun a b ha hb =>
    linear_lt_operandE hC h.hℓ ha hb
  have hℓE : ℓ < Eo := by have := hlin 1 0 (by norm_num) (by norm_num); omega
  have hNE : P.N < 2 ^ Eo := lt_of_le_of_lt h.hN (Nat.pow_lt_pow_right (by norm_num) hℓE)
  have hE5 : 5 ≤ Eo := by have := hlin 0 5 (by norm_num) (by norm_num); omega
  have hPl := h.hPlog
  have hK : P.Plog + 8 ≤ Eo := by have := hlin 1 8 (by norm_num) (by norm_num); omega
  have h2K : 2 * P.Plog + 10 ≤ Eo := by have := hlin 2 10 (by norm_num) (by norm_num); omega
  have hL : (lg P.N + 2 * (P.Plog + 4) + 3) * 2 + 1 ≤ Eo := by
    have := hlin 6 23 (by norm_num) (by norm_num); omega
  have hq : q < 2 ^ Eo := lt_of_le_of_lt hqN hNE
  have hAL : ((q : ℤ) * (2 ^ (P.Plog + 4) * 2 ^ (P.Plog + 4))) <
      2 ^ ((lg P.N + 2 * (P.Plog + 4) + 2) * 2) := by
    have hq2 : (q : ℤ) ≤ 2 ^ ℓ := by exact_mod_cast hqN.trans h.hN
    calc (q : ℤ) * (2 ^ (P.Plog + 4) * 2 ^ (P.Plog + 4))
        ≤ 2 ^ ℓ * (2 ^ (P.Plog + 4) * 2 ^ (P.Plog + 4)) := by gcongr
      _ = 2 ^ (ℓ + 2 * (P.Plog + 4)) := by ring
      _ < 2 ^ ((lg P.N + 2 * (P.Plog + 4) + 2) * 2) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
  have hbE := scaleBound_eqEighth_coarse hC h q hqN
  have hEfunE : P.Efun q < 2 ^ Eo := lt_of_le_of_lt hEN hNE
  have hTE : P.TtryQ q κ < 2 ^ Eo := lt_of_le_of_lt hTN hNE
  have hEl : P.Efun q ≤ 2 ^ ℓ := hEN.trans h.hN
  have hTb := scaleBound_ttry_coarse hC h q (P.Efun q) κ (Nat.pos_of_ne_zero hq0) hEl hκnum hκden
    hκ0 hκle
  set Ev := P.Efun q with hEv
  have hT2 : (((Ev : ℤ) * (Ev : ℤ)).toNat) = Ev ^ 2 := by
    have : ((Ev : ℤ) * (Ev : ℤ)) = ((Ev ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hEfun2 : ((Ev : ℤ) * (Ev : ℤ)).natAbs < 2 ^ Eo := by
    have e : ((Ev : ℤ) * (Ev : ℤ)).natAbs = Ev * Ev := by
      rw [← Nat.cast_mul, Int.natAbs_natCast]
    rw [e]
    calc Ev * Ev ≤ 2 ^ ℓ * 2 ^ ℓ := Nat.mul_le_mul hEl hEl
      _ = 2 ^ (2 * ℓ) := by ring
      _ < 2 ^ Eo := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hnum0 : 0 < P.L1h.num := Rat.num_pos.2 hL1
  have hden0 : (0 : ℤ) < (P.L1h.den : ℤ) := by exact_mod_cast P.L1h.den_pos
  have hcpos : 0 < ⌈(Ev : ℚ) ^ 2 / (31 * q)⌉₊ := by
    apply Nat.ceil_pos.2
    have : (0 : ℚ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq0
    have : (0 : ℚ) < Ev := by exact_mod_cast hEfun
    positivity
  have hanE := hTb.anE
  have hadE := hTb.adE
  unfold ttAn ttAnZ at hanE
  unfold ttAd at hadE
  set a : ℤ := P.L1h.num + (P.L1h.den : ℤ) with ha
  set c : ℕ := ⌈(Ev : ℚ) ^ 2 / (31 * q)⌉₊ with hc'
  have ha1 : 1 ≤ a := by omega
  have ha3 : a ≤ a ^ 3 := le_self_pow₀ ha1 (by norm_num)
  have hc1 : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hcpos
  have h1643 : (1 : ℤ) ≤ 64 * a ^ 3 := by omega
  have h643 : 64 * a ^ 3 ≤ 64 * a ^ 3 * (c : ℤ) := le_mul_of_one_le_right (by omega) hc1
  have hcle : (c : ℤ) ≤ 64 * a ^ 3 * (c : ℤ) := le_mul_of_one_le_left (by omega) h1643
  have han0 : 0 ≤ 64 * a ^ 3 * (c : ℤ) := by omega
  have han : (64 * a ^ 3 * (c : ℤ)).natAbs < 2 ^ Eo := by
    have e : (64 * a ^ 3 * (c : ℤ)).natAbs = (64 * a ^ 3 * (c : ℤ)).toNat := by
      zify; rw [abs_of_nonneg han0, Int.toNat_of_nonneg han0]
    rw [e]; exact hanE
  have hA1 : a.natAbs < 2 ^ Eo := by omega
  have h64 : (64 * a ^ 3).natAbs < 2 ^ Eo := by omega
  have hc : ((c : ℕ) : ℤ).natAbs < 2 ^ Eo := by omega
  have had : (7 * (P.L1h.den : ℤ) ^ 3).natAbs < 2 ^ Eo := by
    have e : (7 * (P.L1h.den : ℤ) ^ 3) = ((7 * P.L1h.den ^ 3 : ℕ) : ℤ) := by push_cast; ring
    rw [e, Int.natAbs_natCast]; exact hadE
  have hden1 : 1 ≤ (P.L1h.den : ℤ) := by omega
  have hden3 : (P.L1h.den : ℤ) ≤ (P.L1h.den : ℤ) ^ 3 := le_self_pow₀ hden1 (by norm_num)
  have hden : (P.L1h.den : ℤ).natAbs < 2 ^ Eo := by omega
  have hpowA1 : ∀ j ≤ 3, (a ^ j).natAbs < 2 ^ Eo := by
    intro j hj
    have : a ^ j ≤ a ^ 3 := pow_le_pow_right₀ ha1 hj
    have : 0 ≤ a ^ j := by positivity
    omega
  have hpowden : ∀ j ≤ 3, ((P.L1h.den : ℤ) ^ j).natAbs < 2 ^ Eo := by
    intro j hj
    have : (P.L1h.den : ℤ) ^ j ≤ (P.L1h.den : ℤ) ^ 3 := pow_le_pow_right₀ hden1 hj
    have : 0 ≤ (P.L1h.den : ℤ) ^ j := by positivity
    omega
  exact detB_eqTtryC prim (E := Eo) hE5 P q κ hN hqN h.hΛ0 h.hdy hK h2K hq hL hAL hbE hq0
    hEfun hL1 hΛ hκpos hEfunE hTE hT2 hEfun2 hA1 hden hc h64 han had hpowA1 hpowden hTb

end EqTtry

end IntegerFactorization
