module

public import IntegerFactorization.Sec6.FixedPointRoutines
public import IntegerFactorization.Params.Exists

@[expose] public section

/-!
# `B = B(N₂)` of Definition 2.7(2) from the §2.1 primitives (Lemma 2.8, PDF pp. 12–13)

`Sec6/FixedPointRoutines.lean` computes the scalar library of the proof of Lemma 2.8 from the
§2.1 primitives. This file composes that library into the one quantity `B(N₂)` the search for
`d*` reads (Definition 6.1 (2), PDF p. 45: "Otherwise compute `B = B(N₂)` (Definition 2.7)"):

`B = ⌈exp(18 Λ̂_{1/3})⌉` at precision `P_log` (`Params.ofN`, Params/Exists.lean), and the chain
that produces it is `ln̂ N₂` at `P₀`, its reduction to lowest terms, `ln̂ ln̂ N₂` at `P₀`, the
rounding `L̂₂` to `2^{−30}ℤ`, `P_log = ⌈60 L̂₂² + 40⌉`, `Λ̂_{1/3}` by the binary search on cubes,
`t = 18 Λ̂_{1/3}` in lowest terms, `m = ⌈2t⌉`, and the exponential series.

* `ParamB.BVal` mirrors the computation at the level of values and `ParamB.BVal_eq` identifies it
  with `(Params.ofN N₂).B`;
* `ParamB.BE` is the one operand exponent every step of the chain is charged against,
  `2^21 (lg N₂ + 1)³` in the form `2^21 E³` for an `E` with `N₂ < 2^E`; the size bounds of §4
  check that every operand of every step stays below `2^BE`;
* `Primitives.paramBCore` is the computation and `Primitives.detB_paramBCore` its cost:
  time `2^64 (C E⁸)`, space `2^32 ((C+1) E³)`.

The bound is honest and explicit, and it is not of the shape `C (lg N)^C` that the departed
`StatedStepCosts` field asserted (`docs/DEVIATIONS.md` (x)).
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open _root_.IntegerFactorization.Comp LapCost
open Real FixedPoint ParamsVal

/-! ### Bit bounds of products -/

namespace FixedPoint

theorem le_two_pow (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

theorem pow_le_two_pow {a x : ℕ} (ha : a ≤ 2 ^ x) (j : ℕ) : a ^ j ≤ 2 ^ (x * j) := by
  calc a ^ j ≤ (2 ^ x) ^ j := Nat.pow_le_pow_left ha j
    _ = 2 ^ (x * j) := by rw [← pow_mul]

/-- `a b < 2^E` from bit bounds on the factors. -/
theorem mul_lt_two_pow₂ {a b x y E : ℕ} (ha : a ≤ 2 ^ x) (hb : b ≤ 2 ^ y) (h : x + y < E) :
    a * b < 2 ^ E :=
  lt_of_le_of_lt (by rw [pow_add]; exact Nat.mul_le_mul ha hb)
    (Nat.pow_lt_pow_right (by norm_num) h)

/-- `a b c < 2^E` from bit bounds on the factors. -/
theorem mul_lt_two_pow₃ {a b c x y z E : ℕ} (ha : a ≤ 2 ^ x) (hb : b ≤ 2 ^ y) (hc : c ≤ 2 ^ z)
    (h : x + y + z < E) : a * b * c < 2 ^ E :=
  mul_lt_two_pow₂ (by rw [pow_add]; exact Nat.mul_le_mul ha hb) hc h

/-- Stripping the factors of two keeps the sign. -/
theorem mul_lt_pow_add {a b : ℤ} {x y : ℕ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a < 2 ^ x) (hb : b < 2 ^ y) : a * b < 2 ^ (x + y) := by
  rw [pow_add]
  exact mul_lt_mul'' ha hb ha0 hb0

theorem strip2_nonneg {R : ℤ} (hR : 0 ≤ R) (P : ℕ) : 0 ≤ (strip2 R P).1 := by
  have h := strip2_spec P R
  have hp : (0 : ℤ) < 2 ^ (P - (strip2 R P).2) := by positivity
  refine le_of_mul_le_mul_right ?_ hp
  rw [zero_mul, h]
  exact hR

/-- Stripping the factors of two does not increase a nonnegative numerator. -/
theorem strip2_le_self {R : ℤ} (hR : 0 ≤ R) (P : ℕ) : (strip2 R P).1 ≤ R := by
  have h := strip2_spec P R
  have h1 : (1 : ℤ) ≤ 2 ^ (P - (strip2 R P).2) := one_le_pow₀ (by norm_num)
  nlinarith [strip2_nonneg hR P]

/-- `⌊(−p)/D⌋` for `p ≥ 0`, `D ≥ 1` lies in `[−p, 0]`. -/
theorem negDiv_bounds {p : ℤ} (hp : 0 ≤ p) {D : ℤ} (hD : 0 < D) :
    -p ≤ (-p) / D ∧ (-p) / D ≤ 0 := by
  refine ⟨?_, ?_⟩
  · rw [Int.le_ediv_iff_mul_le hD]
    nlinarith [hD, hp]
  · have h0 : (-p) / D ≤ 0 / D := Int.ediv_le_ediv hD (by omega)
    simpa using h0

/-- The quotient of `−p` by a positive divisor is no larger in absolute value than `p`. -/
theorem fits_negDiv {p D : ℤ} {K : ℕ} (hp : 0 ≤ p) (hD : 0 < D) (hpE : p.natAbs < 2 ^ K) :
    ((-p) / D).natAbs < 2 ^ K := by
  obtain ⟨h1, h2⟩ := negDiv_bounds hp hD
  set q := (-p) / D with hq
  omega

/-- The remainder of a positive divisor is smaller than the divisor. -/
theorem fits_negMod {p D : ℤ} {K : ℕ} (hD : 0 < D) (hDE : D.natAbs < 2 ^ K) :
    ((-p) % D).natAbs < 2 ^ K := by
  have h1 := Int.emod_nonneg (-p) (ne_of_gt hD)
  have h2 := Int.emod_lt_of_pos (-p) hD
  set r := (-p) % D with hr
  omega

/-- A pair of integers below `2^K` occupies at most `2(K+1)` cells. -/
theorem bits_pair_le {a b : ℤ} {K : ℕ} (ha : a.natAbs < 2 ^ K) (hb : b.natAbs < 2 ^ K) :
    Sized.bits ((a, b)) ≤ 2 * (K + 1) := by
  have h1 := bits_int_le ha
  have h2 := bits_int_le hb
  show Sized.bits a + Sized.bits b ≤ 2 * (K + 1)
  omega

end FixedPoint

/-! ### The values the computation returns -/

namespace ParamB

/-- The numerator of `ln̂ N` at precision `P₀`: `ln̂ N = R₁/2^{P₀}`. -/
def R1 (N : ℕ) : ℤ := lnDyNum (P0 N) N 1

/-- `ln̂ N` in lowest terms, `(R₁', j₁)` with `ln̂ N = R₁'/2^{j₁}`. -/
def S1 (N : ℕ) : ℤ × ℕ := strip2 (R1 N) (P0 N)

/-- The numerator of `ln̂ N` in lowest terms. -/
def u1 (N : ℕ) : ℕ := (S1 N).1.toNat

/-- The exponent of the denominator of `ln̂ N` in lowest terms. -/
def j1 (N : ℕ) : ℕ := (S1 N).2

/-- The denominator of `ln̂ N` in lowest terms. -/
def v1 (N : ℕ) : ℕ := 2 ^ j1 N

/-- The numerator of `ln̂ ln̂ N` at precision `P₀`. -/
def R2 (N : ℕ) : ℤ := lnDyNum (P0 N) (u1 N) (v1 N)

/-- The numerator of `L̂₂` on the grid `2^{−30}ℤ`. -/
def L2num (N : ℕ) : ℤ := (R2 N + 2 ^ (P0 N - 30 - 1)) / 2 ^ (P0 N - 30)

/-- `P_log = ⌈60 L̂₂² + 40⌉` as the integer the routine returns. -/
def PlogI (N : ℕ) : ℤ := -((-(60 * L2num N ^ 2 + 40 * 2 ^ 60)) / 2 ^ 60)

/-- `P_log = ⌈60 L̂₂² + 40⌉`. -/
def Plog (N : ℕ) : ℕ := (PlogI N).toNat

/-- The numerator of `ln̂ N · (ln̂ ln̂ N)²` at scale `2^{3P₀}`, the argument of the cube root. -/
def Anum (N : ℕ) : ℤ := R1 N * R2 N ^ 2

/-- The numerator of `Λ̂_{1/3}` on the grid `2^{−30}ℤ`. -/
def rt (N : ℕ) : ℕ := rootFloor 3 (Anum N / 2 ^ (3 * P0 N - 90)).toNat

/-- `t = 18 Λ̂_{1/3}` in lowest terms. -/
def S2 (N : ℕ) : ℤ × ℕ := strip2 (18 * (rt N : ℤ)) 30

/-- The numerator of `t = 18 Λ̂_{1/3}`. -/
def cnum (N : ℕ) : ℕ := (S2 N).1.toNat

/-- The exponent of the denominator of `t = 18 Λ̂_{1/3}`. -/
def j2 (N : ℕ) : ℕ := (S2 N).2

/-- The denominator of `t = 18 Λ̂_{1/3}`. -/
def dden (N : ℕ) : ℕ := 2 ^ j2 N

/-- `t = 18 Λ̂_{1/3}`. -/
def tq (N : ℕ) : ℚ := ((cnum N : ℕ) : ℚ) / 2 ^ j2 N

/-- `m = ⌈2t⌉`, the number of terms the exponential series needs to start contracting. -/
def mE (N : ℕ) : ℕ := expM (tq N)

/-- The working precision of the exponential series. -/
def WE (N : ℕ) : ℕ := expW (Plog N) (tq N)

/-- The number of terms of the exponential series. -/
def nE (N : ℕ) : ℕ := mE N + WE N + 2

/-- `B = ⌈exp(18 Λ̂_{1/3})⌉` as the integer the chain returns. -/
def BVal (N : ℕ) : ℕ :=
  (-((-((expSum (WE N) (cnum N) (dden N) (nE N) : ℕ) : ℤ)) / 2 ^ WE N)).toNat

/-! ### §3 The value chain -/

theorem R1_nonneg (N : ℕ) : 0 ≤ R1 N := lnDyNum_nonneg _ _ _

theorem j1_le (N : ℕ) : j1 N ≤ P0 N := strip2_le _ _

theorem S1_nonneg (N : ℕ) : 0 ≤ (S1 N).1 := strip2_nonneg (R1_nonneg N) _

theorem u1_cast (N : ℕ) : ((u1 N : ℕ) : ℤ) = (S1 N).1 := Int.toNat_of_nonneg (S1_nonneg N)

theorem u1_le (N : ℕ) : ((u1 N : ℕ) : ℤ) ≤ R1 N := by
  rw [u1_cast]; exact strip2_le_self (R1_nonneg N) _

theorem one_le_v1 (N : ℕ) : 1 ≤ v1 N := Nat.one_le_two_pow

theorem v1_le (N : ℕ) : v1 N ≤ 2 ^ P0 N :=
  Nat.pow_le_pow_right (by norm_num) (j1_le N)

/-- `ln̂ N = R₁/2^{P₀}`. -/
theorem lnNDy_eq {N : ℕ} (hN : 1 ≤ N) : lnNDy N = ((R1 N : ℤ) : ℚ) / 2 ^ P0 N := by
  have h1 : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  rw [lnNDy, lnDy_eq_num h1]
  congr 2

/-- `ln̂ N = u₁/v₁`, in lowest terms. -/
theorem lnNDy_eq_u1 {N : ℕ} (hN : 1 ≤ N) :
    lnNDy N = ((u1 N : ℕ) : ℚ) / ((v1 N : ℕ) : ℚ) := by
  rw [lnNDy_eq hN, strip2_eq_div (P0 N) (R1 N)]
  show _ = ((u1 N : ℕ) : ℚ) / ((2 ^ j1 N : ℕ) : ℚ)
  rw [show (((u1 N : ℕ) : ℚ)) = (((S1 N).1 : ℤ) : ℚ) by rw [← u1_cast]; push_cast; ring]
  push_cast
  rfl

theorem lnNDy_num_den {N : ℕ} (hN : 1 ≤ N) :
    (lnNDy N).num = ((u1 N : ℕ) : ℤ) ∧ (lnNDy N).den = v1 N := by
  have h := num_den_of_strip (R := (S1 N).1) (j := j1 N) (strip2_odd (P0 N) (R1 N))
  have he : lnNDy N = ((((S1 N).1 : ℤ)) : ℚ) / 2 ^ j1 N := by
    rw [lnNDy_eq hN]; exact strip2_eq_div (P0 N) (R1 N)
  rw [he, h.1, h.2, u1_cast]
  exact ⟨rfl, rfl⟩

/-- `ln̂ ln̂ N = R₂/2^{P₀}`. -/
theorem lnlnNDy_eq {N : ℕ} (hN : Nalg < N) : lnlnNDy N = ((R2 N : ℤ) : ℚ) / 2 ^ P0 N := by
  have hN1 : 1 ≤ N := (lt_of_le_of_lt Nat.one_le_two_pow hN).le
  have h1 : (1 : ℚ) ≤ lnNDy N := by
    have := lnNDy_ge hN
    have : (6930 : ℚ) ≤ lnNDy N := by exact_mod_cast this
    linarith
  obtain ⟨hnum, hden⟩ := lnNDy_num_den hN1
  rw [lnlnNDy, lnDy_eq_num h1, hnum, hden]
  congr 2

/-- `v₁ ≤ u₁`: `ln̂ N ≥ 1`. -/
theorem v1_le_u1 {N : ℕ} (hN : Nalg < N) : v1 N ≤ u1 N := by
  have hN1 : 1 ≤ N := (lt_of_le_of_lt Nat.one_le_two_pow hN).le
  have h1 : (1 : ℚ) ≤ lnNDy N := by
    have := lnNDy_ge hN
    have : (6930 : ℚ) ≤ lnNDy N := by exact_mod_cast this
    linarith
  rw [lnNDy_eq_u1 hN1] at h1
  have hv : (0 : ℚ) < ((v1 N : ℕ) : ℚ) := by
    have := one_le_v1 N
    exact_mod_cast lt_of_lt_of_le zero_lt_one this
  rw [le_div_iff₀ hv, one_mul] at h1
  exact_mod_cast h1

theorem R2_nonneg (N : ℕ) : 0 ≤ R2 N := lnDyNum_nonneg _ _ _

theorem rt_cast_nonneg (N : ℕ) : (0 : ℤ) ≤ 18 * (rt N : ℤ) := by positivity

theorem S2_nonneg (N : ℕ) : 0 ≤ (S2 N).1 := strip2_nonneg (rt_cast_nonneg N) _

theorem j2_le (N : ℕ) : j2 N ≤ 30 := strip2_le _ _

theorem cnum_cast (N : ℕ) : ((cnum N : ℕ) : ℤ) = (S2 N).1 := Int.toNat_of_nonneg (S2_nonneg N)

theorem cnum_le (N : ℕ) : ((cnum N : ℕ) : ℤ) ≤ 18 * (rt N : ℤ) := by
  rw [cnum_cast]; exact strip2_le_self (rt_cast_nonneg N) _

theorem one_le_dden (N : ℕ) : 1 ≤ dden N := Nat.one_le_two_pow

/-- `L̂₂ = L2num/2^30`. -/
theorem L2hVal_eq {N : ℕ} (hN : Nalg < N) : L2hVal N = ((L2num N : ℤ) : ℚ) / 2 ^ 30 := by
  have hfl : ⌊lnlnNDy N * 2 ^ P0 N⌋ = R2 N := by
    rw [lnlnNDy_eq hN, div_mul_cancel₀ _ (by positivity : ((2 : ℚ)) ^ P0 N ≠ 0)]
    exact Int.floor_intCast _
  rw [L2hVal, roundQ, hfl, roundDy_eq_div]
  rfl

/-- `P_log` is the integer the routine returns. -/
theorem Plog_eq (N : ℕ) : ⌈60 * L2hVal N ^ 2 + 40⌉₊ = Plog N ∨ ¬ Nalg < N := by
  by_cases hN : Nalg < N
  · left
    rw [L2hVal_eq hN]
    exact plog_eq_num (L2num N)
  · exact Or.inr hN

theorem Anum_nonneg (N : ℕ) : 0 ≤ Anum N := by
  have := R1_nonneg N
  have := R2_nonneg N
  unfold Anum
  positivity

/-- `Λ̂_{1/3} = rt/2^30`. -/
theorem Λ13hVal_eq {N : ℕ} (hN : Nalg < N) : Λ13hVal N = ((rt N : ℕ) : ℚ) / 2 ^ 30 := by
  have hN1 : 1 ≤ N := (lt_of_le_of_lt Nat.one_le_two_pow hN).le
  have harg : lnNDy N * lnlnNDy N ^ 2 = ((Anum N : ℤ) : ℚ) / 2 ^ (3 * P0 N) := by
    rw [lnNDy_eq hN1, lnlnNDy_eq hN]
    unfold Anum
    push_cast
    rw [div_pow, div_mul_div_comm, ← pow_mul]
    congr 2
    ring
  have hs : 30 * 3 ≤ 3 * P0 N := by have := P0_ge N; omega
  rw [Λ13hVal, harg, rootDy_eq_num (Anum_nonneg N) hs]
  rfl

/-- `t = 18 Λ̂_{1/3}`, in lowest terms. -/
theorem tq_eq {N : ℕ} (hN : Nalg < N) : (18 : ℚ) * Λ13hVal N = tq N := by
  rw [Λ13hVal_eq hN]
  have h : (18 : ℚ) * (((rt N : ℕ) : ℚ) / 2 ^ 30) = (((18 * (rt N : ℤ) : ℤ)) : ℚ) / 2 ^ 30 := by
    push_cast; ring
  rw [h, strip2_eq_div 30 (18 * (rt N : ℤ))]
  show _ = ((cnum N : ℕ) : ℚ) / 2 ^ j2 N
  rw [show (((cnum N : ℕ) : ℚ)) = (((S2 N).1 : ℤ) : ℚ) by
    rw [show ((S2 N).1 : ℤ) = ((cnum N : ℕ) : ℤ) from (Int.toNat_of_nonneg (S2_nonneg N)).symm]
    push_cast; ring]
  rfl

theorem tq_nonneg (N : ℕ) : 0 ≤ tq N := by
  unfold tq
  positivity

theorem tq_num_den (N : ℕ) : (tq N).num = ((cnum N : ℕ) : ℤ) ∧ (tq N).den = dden N := by
  have h := num_den_of_strip (R := (S2 N).1) (j := j2 N) (strip2_odd 30 (18 * (rt N : ℤ)))
  have he : tq N = ((((S2 N).1 : ℤ)) : ℚ) / 2 ^ j2 N := by
    unfold tq
    rw [show ((S2 N).1 : ℤ) = ((cnum N : ℕ) : ℤ) from (Int.toNat_of_nonneg (S2_nonneg N)).symm]
    push_cast; ring
  rw [he, h.1, h.2]
  exact ⟨(cnum_cast N).symm, rfl⟩

/-- **The chain returns `B(N₂)`** (Definition 2.7(2)). -/
theorem BVal_eq {N : ℕ} (hN : Nalg < N) : BVal N = (Params.ofN N).B := by
  have hB : (Params.ofN N).B = expCeil ⌈60 * L2hVal N ^ 2 + 40⌉₊ (18 * Λ13hVal N) := rfl
  rw [hB, tq_eq hN, (Plog_eq N).resolve_right (by simp [hN]),
    expCeil_eq_num (Plog N) (tq_nonneg N), (tq_num_den N).1, (tq_num_den N).2]
  rfl

/-! ### §4 The size bounds: every operand of the chain stays below `2^BE` -/

/-- The context of the chain's size bounds: `N` above the threshold of Lemma 2.8 and below
`2^E`. -/
structure BOK (N E : ℕ) : Prop where
  hN : Nalg < N
  hE : 1 ≤ E
  hNE : N < 2 ^ E

/-- **The one operand exponent of the chain**: every integer every step of the computation of
`B(N₂)` handles is below `2^{BE E}` for an `E` with `N₂ < 2^E` (§4). -/
def BE (E : ℕ) : ℕ := 2 ^ 22 * E ^ 3

theorem one_le_N {N E : ℕ} (h : BOK N E) : 1 ≤ N := (lt_of_le_of_lt Nat.one_le_two_pow h.hN).le

theorem lgN_le {N E : ℕ} (h : BOK N E) : lg N ≤ E := LapCost.lg_le_of_lt h.hNE h.hE

theorem natAbs_lt_of_nonneg {z : ℤ} {k : ℕ} (h0 : 0 ≤ z) (h : z < 2 ^ k) : z.natAbs < 2 ^ k := by
  have he : ((z.natAbs : ℕ) : ℤ) = z := Int.natAbs_of_nonneg h0
  have h2 : ((z.natAbs : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ) := by rw [he]; push_cast; exact h
  exact_mod_cast h2

/-- A polynomial in `E` of degree `≤ 3` whose coefficients sum below `2^22` is below `BE E`. -/
theorem lt_BE {E X a b c d : ℕ} (hE : 1 ≤ E)
    (hX : X ≤ a * E ^ 3 + b * E ^ 2 + c * E + d) (hs : a + b + c + d < 2 ^ 22) : X < BE E := by
  have h0 : 0 < E ^ 3 := pow_pos (by omega) 3
  have h2 : E ^ 2 ≤ E ^ 3 := Nat.pow_le_pow_right hE (by omega)
  have h1 : E ≤ E ^ 3 := Nat.le_self_pow (by omega) E
  have hb : b * E ^ 2 ≤ b * E ^ 3 := Nat.mul_le_mul le_rfl h2
  have hc : c * E ≤ c * E ^ 3 := Nat.mul_le_mul le_rfl h1
  have hd : d ≤ d * E ^ 3 := Nat.le_mul_of_pos_right d h0
  have hs' : a * E ^ 3 + b * E ^ 3 + c * E ^ 3 + d * E ^ 3 = (a + b + c + d) * E ^ 3 := by ring
  have hlt : (a + b + c + d) * E ^ 3 < 2 ^ 22 * E ^ 3 := mul_lt_mul_of_pos_right hs h0
  unfold BE
  omega

theorem le_BE {E X a b c d : ℕ} (hE : 1 ≤ E)
    (hX : X ≤ a * E ^ 3 + b * E ^ 2 + c * E + d) (hs : a + b + c + d < 2 ^ 22) : X ≤ BE E :=
  (lt_BE hE hX hs).le

/-- A value below `2^k` with `k ≤ BE E` is below `2^{BE E}`. -/
theorem lt_two_pow_BE {E X k : ℕ} (hE : 1 ≤ E) (hX : X < 2 ^ k) {a b c d : ℕ}
    (hk : k ≤ a * E ^ 3 + b * E ^ 2 + c * E + d) (hs : a + b + c + d < 2 ^ 22) :
    X < 2 ^ BE E :=
  lt_of_lt_of_le hX (Nat.pow_le_pow_right (by norm_num) (le_BE hE hk hs))

/-- A polynomial in `E` of degree `≤ 2` is bounded by the sum of its coefficients times `E²`. -/
theorem le_sq_sum {E X a b c : ℕ} (hE : 1 ≤ E) (hX : X ≤ a * E ^ 2 + b * E + c) :
    X ≤ (a + b + c) * E ^ 2 := by
  have h0 : 0 < E ^ 2 := pow_pos (by omega) 2
  have h1 : E ≤ E ^ 2 := Nat.le_self_pow (by omega) E
  have hb : b * E ≤ b * E ^ 2 := Nat.mul_le_mul le_rfl h1
  have hc : c ≤ c * E ^ 2 := Nat.le_mul_of_pos_right c h0
  have hs : a * E ^ 2 + b * E ^ 2 + c * E ^ 2 = (a + b + c) * E ^ 2 := by ring
  omega

/-! #### `P₀`, `ln̂ N` and its reduction to lowest terms -/

theorem P0_le {N E : ℕ} (h : BOK N E) : P0 N ≤ 2 * E + 80 := by
  have hs : N.size ≤ E := Nat.size_le.2 h.hNE
  have hc : Nat.clog 2 N.size ≤ N.size := Nat.clog_le_of_le_pow (le_two_pow _)
  unfold P0
  omega

theorem m_le {N E : ℕ} (h : BOK N E) : log2Floor N 1 ≤ E := by
  have h1 := one_le_N h
  have hlt : Nat.log 2 N < E := Nat.log_lt_of_lt_pow (by omega) h.hNE
  unfold log2Floor
  rw [Nat.div_one]
  omega

theorem m_lt_lgN {N E : ℕ} (h : BOK N E) : log2Floor N 1 < lg N := by
  have h1 := one_le_N h
  have hlt : Nat.log 2 N < lg N := Nat.log_lt_of_lt_pow (by omega) (lt_two_pow_lg N)
  unfold log2Floor
  rw [Nat.div_one]
  omega

theorem W1_le {N E : ℕ} (h : BOK N E) : lnPrec (P0 N) N 1 ≤ 5 * E + 170 := by
  have := P0_le h
  have := m_le h
  unfold lnPrec
  omega

/-- `R₁ ≤ 2^{P₀+1}(m + 2)`, `m = ⌊log₂ N⌋`. -/
theorem R1_le_pow {N E : ℕ} (h : BOK N E) :
    R1 N ≤ 2 ^ (P0 N + 1) * (((log2Floor N 1 : ℕ) : ℤ) + 2) := by
  have hR := lnDyNum_le (P0 N) (u := N) (v := 1) le_rfl (one_le_N h)
  have h1 : (1 : ℤ) ≤ 2 ^ (P0 N + 1) := one_le_pow₀ (by norm_num)
  unfold R1
  nlinarith [hR, h1]

theorem R1_lt_pow {N E : ℕ} (h : BOK N E) : R1 N < 2 ^ (P0 N + lg N + 2) := by
  have hb := R1_le_pow h
  have hm := m_lt_lgN h
  have hp : (0 : ℤ) < 2 ^ (P0 N + 1) := by positivity
  have h1 : ((log2Floor N 1 : ℕ) : ℤ) + 2 < 2 ^ (lg N + 1) := by
    have hlt : lg N + 1 < 2 ^ (lg N + 1) := Nat.lt_two_pow_self
    have h2 : log2Floor N 1 + 2 < 2 ^ (lg N + 1) := by omega
    exact_mod_cast h2
  calc R1 N ≤ 2 ^ (P0 N + 1) * (((log2Floor N 1 : ℕ) : ℤ) + 2) := hb
    _ < 2 ^ (P0 N + 1) * 2 ^ (lg N + 1) := mul_lt_mul_of_pos_left h1 hp
    _ = 2 ^ (P0 N + lg N + 2) := by rw [← pow_add]; congr 1; omega

theorem u1_lt_pow {N E : ℕ} (h : BOK N E) : u1 N < 2 ^ (P0 N + lg N + 2) := by
  have h1 : ((u1 N : ℕ) : ℤ) < 2 ^ (P0 N + lg N + 2) :=
    lt_of_le_of_lt (u1_le N) (R1_lt_pow h)
  have h2 : ((u1 N : ℕ) : ℤ) < ((2 ^ (P0 N + lg N + 2) : ℕ) : ℤ) := by push_cast; exact h1
  exact_mod_cast h2

/-- `ln̂ N ≤ 2m + 4`. -/
theorem lnNDy_le {N E : ℕ} (h : BOK N E) :
    lnNDy N ≤ 2 * ((log2Floor N 1 : ℕ) : ℚ) + 4 := by
  have hP : (0 : ℚ) < 2 ^ P0 N := by positivity
  have hQ : (1 : ℚ) ≤ 2 ^ P0 N := one_le_pow₀ (by norm_num)
  have hR := R1_le_pow h
  have hRQ : ((R1 N : ℤ) : ℚ) ≤ 2 ^ (P0 N + 1) * (((log2Floor N 1 : ℕ) : ℚ) + 2) := by
    exact_mod_cast hR
  have he : (2 : ℚ) ^ (P0 N + 1) = 2 * 2 ^ P0 N := by rw [pow_succ]; ring
  rw [he] at hRQ
  have heq : 2 * (2 : ℚ) ^ P0 N * (((log2Floor N 1 : ℕ) : ℚ) + 2)
      = (2 * ((log2Floor N 1 : ℕ) : ℚ) + 4) * 2 ^ P0 N := by ring
  rw [heq] at hRQ
  rw [lnNDy_eq (one_le_N h), div_le_iff₀ hP]
  exact hRQ

theorem m2_le {N E : ℕ} (h : BOK N E) : log2Floor (u1 N) (v1 N) ≤ 2 * E + 3 := by
  set m2 := log2Floor (u1 N) (v1 N) with hm2
  obtain ⟨h1, -⟩ := log2Floor_spec (u := u1 N) (v := v1 N) (one_le_v1 N) (v1_le_u1 h.hN)
  rw [← hm2] at h1
  have hv0 : (0 : ℚ) < ((v1 N : ℕ) : ℚ) := by
    have hv := one_le_v1 N
    exact_mod_cast lt_of_lt_of_le zero_lt_one hv
  have hle := lnNDy_le h
  rw [lnNDy_eq_u1 (one_le_N h), div_le_iff₀ hv0] at hle
  have hm := m_le h
  have hu : u1 N ≤ (2 * log2Floor N 1 + 4) * v1 N := by
    have hq : ((u1 N : ℕ) : ℚ) ≤ ((((2 * log2Floor N 1 + 4) * v1 N : ℕ)) : ℚ) := by
      push_cast; linarith
    exact_mod_cast hq
  have hpow : 2 ^ m2 ≤ 2 * log2Floor N 1 + 4 :=
    Nat.le_of_mul_le_mul_right (le_trans h1 hu) (by have := one_le_v1 N; omega)
  have hlt : m2 < 2 ^ m2 := Nat.lt_two_pow_self
  omega

theorem W2_le {N E : ℕ} (h : BOK N E) : lnPrec (P0 N) (u1 N) (v1 N) ≤ 6 * E + 173 := by
  have := P0_le h
  have := m2_le h
  unfold lnPrec
  omega

/-- `R₂ ≤ 2^{P₀+1}(m₂ + 2)`. -/
theorem R2_le_pow {N E : ℕ} (h : BOK N E) :
    R2 N ≤ 2 ^ (P0 N + 1) * (((log2Floor (u1 N) (v1 N) : ℕ) : ℤ) + 2) := by
  have hR := lnDyNum_le (P0 N) (u := u1 N) (v := v1 N) (one_le_v1 N) (v1_le_u1 h.hN)
  have h1 : (1 : ℤ) ≤ 2 ^ (P0 N + 1) := one_le_pow₀ (by norm_num)
  unfold R2
  nlinarith [hR, h1]

theorem R2_lt_E {N E : ℕ} (h : BOK N E) : R2 N < 2 ^ (4 * E + 86) := by
  have hb := R2_le_pow h
  have hm2 := m2_le h
  have hP := P0_le h
  have hp : (0 : ℤ) < 2 ^ (P0 N + 1) := by positivity
  have h1 : ((log2Floor (u1 N) (v1 N) : ℕ) : ℤ) + 2 < 2 ^ (2 * E + 5) := by
    have hlt : 2 * E + 5 < 2 ^ (2 * E + 5) := Nat.lt_two_pow_self
    have h2 : log2Floor (u1 N) (v1 N) + 2 < 2 ^ (2 * E + 5) := by omega
    exact_mod_cast h2
  calc R2 N ≤ 2 ^ (P0 N + 1) * (((log2Floor (u1 N) (v1 N) : ℕ) : ℤ) + 2) := hb
    _ < 2 ^ (P0 N + 1) * 2 ^ (2 * E + 5) := mul_lt_mul_of_pos_left h1 hp
    _ = 2 ^ (P0 N + 2 * E + 6) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ (4 * E + 86) := pow_le_pow_right₀ (by norm_num) (by omega)

/-! #### `L̂₂` and `P_log` -/

theorem L2num_nonneg (N : ℕ) : 0 ≤ L2num N := by
  unfold L2num
  exact Int.ediv_nonneg (by have := R2_nonneg N; positivity) (by positivity)

theorem L2num_le_m2 {N E : ℕ} (h : BOK N E) :
    L2num N ≤ 2 ^ 31 * (((log2Floor (u1 N) (v1 N) : ℕ) : ℤ) + 2) := by
  set m2 := ((log2Floor (u1 N) (v1 N) : ℕ) : ℤ) with hm2
  have hP := P0_ge N
  have hD : (0 : ℤ) < 2 ^ (P0 N - 30) := by positivity
  have hsplit : (2 : ℤ) ^ (P0 N + 1) = 2 ^ 31 * 2 ^ (P0 N - 30) := by
    rw [← pow_add]; congr 1; omega
  have hhalf : (2 : ℤ) ^ (P0 N - 30) = 2 * 2 ^ (P0 N - 30 - 1) := by
    obtain ⟨k, hk⟩ : ∃ k, P0 N - 30 = k + 1 := ⟨P0 N - 31, by omega⟩
    have hk1 : P0 N - 30 - 1 = k := by omega
    rw [hk1, hk, pow_succ]
    ring
  have h1 : (1 : ℤ) ≤ 2 ^ (P0 N - 30 - 1) := one_le_pow₀ (by norm_num)
  have hR2 : R2 N ≤ 2 ^ (P0 N + 1) * (m2 + 1) + 1 :=
    lnDyNum_le (P0 N) (u := u1 N) (v := v1 N) (one_le_v1 N) (v1_le_u1 h.hN)
  have key : R2 N + 2 ^ (P0 N - 30 - 1) ≤ (2 ^ 31 * (m2 + 2)) * 2 ^ (P0 N - 30) := by
    have e : (2 ^ 31 * (m2 + 2)) * 2 ^ (P0 N - 30)
        = 2 ^ (P0 N + 1) * (m2 + 1) + 2 ^ 31 * 2 ^ (P0 N - 30) := by
      rw [hsplit]; ring
    rw [e]
    have h31 : (2 : ℤ) * 2 ^ (P0 N - 30 - 1) ≤ 2 ^ 31 * 2 ^ (P0 N - 30) := by
      rw [← hhalf]
      nlinarith [hD]
    nlinarith [hR2, h1, hhalf, h31]
  unfold L2num
  calc (R2 N + 2 ^ (P0 N - 30 - 1)) / 2 ^ (P0 N - 30)
      ≤ ((2 ^ 31 * (m2 + 2)) * 2 ^ (P0 N - 30)) / 2 ^ (P0 N - 30) := Int.ediv_le_ediv hD key
    _ = 2 ^ 31 * (m2 + 2) := Int.mul_ediv_cancel _ (by positivity)

theorem PlogI_le_m2 {N E : ℕ} (h : BOK N E) :
    PlogI N ≤ 240 * (((log2Floor (u1 N) (v1 N) : ℕ) : ℤ) + 2) ^ 2 + 40 := by
  set K := ((log2Floor (u1 N) (v1 N) : ℕ) : ℤ) + 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hM0 := L2num_nonneg N
  have hM := L2num_le_m2 h
  have hD : (0 : ℤ) < 2 ^ 60 := by positivity
  have hsq : L2num N ^ 2 ≤ (2 ^ 31 * K) ^ 2 := pow_le_pow_left₀ hM0 hM 2
  have key : 60 * L2num N ^ 2 + 40 * 2 ^ 60 ≤ (240 * K ^ 2 + 40) * 2 ^ 60 := by
    have e : (240 * K ^ 2 + 40) * 2 ^ 60 = 60 * (2 ^ 31 * K) ^ 2 + 40 * 2 ^ 60 := by ring
    rw [e]
    nlinarith [hsq]
  unfold PlogI
  rw [neg_le, Int.le_ediv_iff_mul_le hD]
  nlinarith [key]

theorem Plog_le {N E : ℕ} (h : BOK N E) : Plog N ≤ 960 * E ^ 2 + 4800 * E + 6040 := by
  have hI := PlogI_le_m2 h
  have hm2 := m2_le h
  have hb : (240 * (((log2Floor (u1 N) (v1 N) : ℕ) : ℤ) + 2) ^ 2 + 40)
      ≤ ((960 * E ^ 2 + 4800 * E + 6040 : ℕ) : ℤ) := by
    have h1 : ((log2Floor (u1 N) (v1 N) : ℕ) : ℤ) + 2 ≤ 2 * (E : ℤ) + 5 := by
      have hc : ((log2Floor (u1 N) (v1 N) : ℕ) : ℤ) ≤ 2 * (E : ℤ) + 3 := by exact_mod_cast hm2
      linarith
    have h0 : (0 : ℤ) ≤ ((log2Floor (u1 N) (v1 N) : ℕ) : ℤ) + 2 := by positivity
    have hsq : (((log2Floor (u1 N) (v1 N) : ℕ) : ℤ) + 2) ^ 2 ≤ (2 * (E : ℤ) + 5) ^ 2 :=
      pow_le_pow_left₀ h0 h1 2
    push_cast
    nlinarith [hsq]
  unfold Plog
  rw [Int.toNat_le]
  exact le_trans hI hb

/-! #### `Λ̂_{1/3}` and `t = 18 Λ̂_{1/3}` -/

theorem Anum_le {N E : ℕ} (h : BOK N E) :
    Anum N ≤ 2 ^ (3 * P0 N + 3) *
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
  have hsq : R2 N ^ 2 ≤ (2 ^ (P0 N + 1) * (m2 + 2)) ^ 2 := pow_le_pow_left₀ h20 h2 2
  have hstep : Anum N ≤ 2 ^ (P0 N + 1) * (m + 2) * (2 ^ (P0 N + 1) * (m2 + 2)) ^ 2 := by
    unfold Anum
    have hq0 : (0 : ℤ) ≤ R2 N ^ 2 := by positivity
    have hpos : (0 : ℤ) ≤ 2 ^ (P0 N + 1) * (m + 2) := by positivity
    calc R1 N * R2 N ^ 2 ≤ (2 ^ (P0 N + 1) * (m + 2)) * R2 N ^ 2 :=
          mul_le_mul_of_nonneg_right h1 hq0
      _ ≤ (2 ^ (P0 N + 1) * (m + 2)) * (2 ^ (P0 N + 1) * (m2 + 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hpos
  have hpow : 2 ^ (P0 N + 1) * (m + 2) * (2 ^ (P0 N + 1) * (m2 + 2)) ^ 2
      = 2 ^ (3 * P0 N + 3) * ((m + 2) * (m2 + 2) ^ 2) := by
    rw [show (3 * P0 N + 3) = (P0 N + 1) + ((P0 N + 1) + (P0 N + 1)) by omega, pow_add, pow_add]
    ring
  have hcube : (m + 2) * (m2 + 2) ^ 2 ≤ (m + m2 + 4) ^ 3 := by
    have ha : m + 2 ≤ m + m2 + 4 := by linarith
    have hb : m2 + 2 ≤ m + m2 + 4 := by linarith
    calc (m + 2) * (m2 + 2) ^ 2 ≤ (m + m2 + 4) * (m + m2 + 4) ^ 2 :=
          mul_le_mul ha (pow_le_pow_left₀ (by linarith) hb 2) (by positivity) (by linarith)
      _ = (m + m2 + 4) ^ 3 := by ring
  have hp3 : (0 : ℤ) ≤ 2 ^ (3 * P0 N + 3) := by positivity
  calc Anum N ≤ 2 ^ (P0 N + 1) * (m + 2) * (2 ^ (P0 N + 1) * (m2 + 2)) ^ 2 := hstep
    _ = 2 ^ (3 * P0 N + 3) * ((m + 2) * (m2 + 2) ^ 2) := hpow
    _ ≤ 2 ^ (3 * P0 N + 3) * (m + m2 + 4) ^ 3 := mul_le_mul_of_nonneg_left hcube hp3

set_option maxRecDepth 8000 in
theorem rt_le_K {N E : ℕ} (h : BOK N E) :
    rt N ≤ 2 ^ 31 * (log2Floor N 1 + log2Floor (u1 N) (v1 N) + 4) := by
  set K := log2Floor N 1 + log2Floor (u1 N) (v1 N) + 4 with hKdef
  have hP := P0_ge N
  have hD : (0 : ℤ) < 2 ^ (3 * P0 N - 90) := by positivity
  have hA := Anum_le h
  rw [← hKdef] at hA
  have he : (2 : ℤ) ^ (3 * P0 N + 3) = 2 ^ 93 * 2 ^ (3 * P0 N - 90) := by
    rw [← pow_add]; congr 1; omega
  have hdiv : Anum N / 2 ^ (3 * P0 N - 90) ≤ 2 ^ 93 * ((K : ℕ) : ℤ) ^ 3 := by
    have hkey : Anum N ≤ 2 ^ 93 * ((K : ℕ) : ℤ) ^ 3 * 2 ^ (3 * P0 N - 90) := by
      rw [show (2 : ℤ) ^ 93 * ((K : ℕ) : ℤ) ^ 3 * 2 ^ (3 * P0 N - 90)
        = 2 ^ (3 * P0 N + 3) * ((K : ℕ) : ℤ) ^ 3 by rw [he]; ring]
      exact hA
    calc Anum N / 2 ^ (3 * P0 N - 90)
        ≤ (2 ^ 93 * ((K : ℕ) : ℤ) ^ 3 * 2 ^ (3 * P0 N - 90)) / 2 ^ (3 * P0 N - 90) :=
          Int.ediv_le_ediv hD hkey
      _ = 2 ^ 93 * ((K : ℕ) : ℤ) ^ 3 := Int.mul_ediv_cancel _ (by positivity)
  have hnat : (Anum N / 2 ^ (3 * P0 N - 90)).toNat ≤ 2 ^ 93 * K ^ 3 := by
    rw [Int.toNat_le]
    push_cast
    exact hdiv
  obtain ⟨hc1, -⟩ := rootFloor_spec (k := 3) (by norm_num)
    ((Anum N / 2 ^ (3 * P0 N - 90)).toNat)
  have hcube : rt N ^ 3 ≤ 2 ^ 93 * K ^ 3 := le_trans hc1 hnat
  have heq : (2 ^ 31 * K) ^ 3 = 2 ^ 93 * K ^ 3 := by ring
  by_contra hcon
  push_neg at hcon
  have hlt := Nat.pow_lt_pow_left hcon (n := 3) (by omega)
  omega

theorem rt_le {N E : ℕ} (h : BOK N E) : rt N ≤ 2 ^ 31 * (3 * E + 7) := by
  have h1 := rt_le_K h
  have := m_le h
  have := m2_le h
  exact le_trans h1 (Nat.mul_le_mul le_rfl (by omega))

theorem cnum_le_rt (N : ℕ) : cnum N ≤ 18 * rt N := by
  have h : ((cnum N : ℕ) : ℤ) ≤ ((18 * rt N : ℕ) : ℤ) := by push_cast; exact cnum_le N
  exact_mod_cast h

theorem cnum_lt {N E : ℕ} (h : BOK N E) : cnum N + 1 ≤ 2 ^ (3 * E + 44) := by
  have h1 := cnum_le_rt N
  have h2 := rt_le h
  have h3 : 3 * E + 8 ≤ 2 ^ (3 * E + 8) := le_two_pow _
  have hstep : 18 * (2 ^ 31 * (3 * E + 7)) + 1 ≤ 2 ^ 36 * (3 * E + 8) := by
    have hc : (18 : ℕ) * 2 ^ 31 ≤ 2 ^ 36 := by norm_num
    nlinarith [hc]
  calc cnum N + 1 ≤ 18 * (2 ^ 31 * (3 * E + 7)) + 1 := by
        have := Nat.mul_le_mul (le_refl 18) h2; omega
    _ ≤ 2 ^ 36 * (3 * E + 8) := hstep
    _ ≤ 2 ^ 36 * 2 ^ (3 * E + 8) := Nat.mul_le_mul le_rfl h3
    _ = 2 ^ (3 * E + 44) := by rw [← pow_add]; congr 1; omega

theorem tq_eq_rt {N : ℕ} (hN : Nalg < N) : tq N = ((18 * (rt N : ℕ) : ℕ) : ℚ) / 2 ^ 30 := by
  rw [← tq_eq hN, Λ13hVal_eq hN]
  push_cast
  ring

theorem tq_le {N E : ℕ} (h : BOK N E) : tq N ≤ 108 * (E : ℚ) + 252 := by
  have h2 := rt_le h
  have hr : ((rt N : ℕ) : ℚ) ≤ ((2 ^ 31 * (3 * E + 7) : ℕ) : ℚ) := by exact_mod_cast h2
  rw [tq_eq_rt h.hN, div_le_iff₀ (by positivity)]
  push_cast at hr ⊢
  nlinarith [hr]

theorem mE_le {N E : ℕ} (h : BOK N E) : mE N ≤ 216 * E + 505 := by
  have ht := tq_le h
  have h0 := tq_nonneg N
  unfold mE expM
  rw [Nat.ceil_le, abs_of_nonneg h0]
  push_cast
  linarith

theorem WE_le {N E : ℕ} (h : BOK N E) : WE N ≤ 24329 * E ^ 2 := by
  have hp := Plog_le h
  have hm := mE_le h
  have hW : WE N ≤ 1920 * E ^ 2 + 9816 * E + 12593 := by
    unfold WE expW
    unfold mE at hm
    omega
  exact le_trans (le_sq_sum h.hE hW) (by norm_num)

theorem nE_le {N E : ℕ} (h : BOK N E) : nE N ≤ 25052 * E ^ 2 := by
  have hm := mE_le h
  have hw := WE_le h
  have hn : nE N ≤ 24329 * E ^ 2 + 216 * E + 507 := by unfold nE; omega
  exact le_trans (le_sq_sum h.hE hn) (by norm_num)

/-! #### The hypothesis classes of the routines -/

theorem lnFixBound_one {N E : ℕ} (h : BOK N E) :
    Primitives.LnFixBound (lnPrec (P0 N) N 1) N 1 (BE E) := by
  have hE := h.hE
  have hN1 := one_le_N h
  have hNE := h.hNE
  have hW := W1_le h
  have hm := m_le h
  set W := lnPrec (P0 N) N 1 with hWdef
  obtain ⟨hm1, hm2⟩ := log2Floor_spec (u := N) (v := 1) le_rfl hN1
  have hp1 : 1 ≤ 2 ^ log2Floor N 1 := Nat.one_le_two_pow
  have hNp : N ≤ 2 ^ E := hNE.le
  have hW1 : 2 * W + 1 ≤ 10 * E + 341 := by omega
  have hEpow : (2 : ℕ) ^ (E + 1) = 2 * 2 ^ E := by rw [pow_succ]; ring
  have hEpow2 : (2 : ℕ) ^ (E + 2) = 4 * 2 ^ E := by
    rw [show E + 2 = E + 1 + 1 from rfl, pow_succ, hEpow]; ring
  refine { hv := le_rfl, hvu := hN1, hW := ?_, ops := ?_, one := ?_, main := ?_, sum := ?_ }
  · exact le_BE hE (a := 0) (b := 0) (c := 5) (d := 172) (by omega) (by norm_num)
  · exact lt_two_pow_BE hE (k := E + 2) (by omega) (a := 0) (b := 0) (c := 1) (d := 2)
      (by omega) (by norm_num)
  · refine { hb := by norm_num, hW := ?_, aE := ?_, bE := ?_, num := ?_, den := ?_ }
    · exact le_BE hE (a := 0) (b := 0) (c := 5) (d := 172) (by omega) (by norm_num)
    · exact lt_two_pow_BE hE (k := 2) (by norm_num) (a := 0) (b := 0) (c := 0) (d := 2)
        (by norm_num) (by norm_num)
    · exact lt_two_pow_BE hE (k := 4) (by norm_num) (a := 0) (b := 0) (c := 0) (d := 4)
        (by norm_num) (by norm_num)
    · refine mul_lt_two_pow₃ (a := 2 ^ W) (x := W) le_rfl
        (pow_le_two_pow (x := 1) (by norm_num) (2 * W + 1)) (le_two_pow (W + 1)) ?_
      exact lt_BE hE (a := 0) (b := 0) (c := 20) (d := 682) (by omega) (by norm_num)
    · refine mul_lt_two_pow₂ (a := 2 * W + 1) (le_two_pow _)
        (pow_le_two_pow (x := 2) (by norm_num) (2 * W + 1)) ?_
      exact lt_BE hE (a := 0) (b := 0) (c := 30) (d := 1023) (by omega) (by norm_num)
  · refine { hb := by omega, hW := ?_, aE := ?_, bE := ?_, num := ?_, den := ?_ }
    · exact le_BE hE (a := 0) (b := 0) (c := 5) (d := 172) (by omega) (by norm_num)
    · have he : (N - 2 ^ log2Floor N 1 * 1) * (N - 2 ^ log2Floor N 1 * 1)
            + (N - 2 ^ log2Floor N 1 * 1)
          = (N - 2 ^ log2Floor N 1 * 1) * (N - 2 ^ log2Floor N 1 * 1 + 1) := by ring
      rw [he]
      refine mul_lt_two_pow₂ (x := E) (y := E) (by omega) (by omega) ?_
      exact lt_BE hE (a := 0) (b := 0) (c := 2) (d := 1) (by omega) (by norm_num)
    · have he : (N + 2 ^ log2Floor N 1 * 1) * (N + 2 ^ log2Floor N 1 * 1)
            + (N + 2 ^ log2Floor N 1 * 1)
          = (N + 2 ^ log2Floor N 1 * 1) * (N + 2 ^ log2Floor N 1 * 1 + 1) := by ring
      rw [he]
      refine mul_lt_two_pow₂ (x := E + 1) (y := E + 1) (by omega) (by omega) ?_
      exact lt_BE hE (a := 0) (b := 0) (c := 2) (d := 3) (by omega) (by norm_num)
    · refine mul_lt_two_pow₃ (a := 2 ^ W) (x := W) le_rfl
        (pow_le_two_pow (x := E) (by omega) (2 * W + 1)) (le_two_pow (W + 1)) ?_
      refine lt_BE hE (a := 0) (b := 10) (c := 351) (d := 342) ?_ (by norm_num)
      have hmul : E * (2 * W + 1) ≤ E * (10 * E + 341) := Nat.mul_le_mul le_rfl hW1
      have he : E * (10 * E + 341) = 10 * E ^ 2 + 341 * E := by ring
      omega
    · refine mul_lt_two_pow₂ (a := 2 * W + 1) (le_two_pow _)
        (pow_le_two_pow (x := E + 1) (by omega) (2 * W + 1)) ?_
      refine lt_BE hE (a := 0) (b := 10) (c := 361) (d := 682) ?_ (by norm_num)
      have hmul : (E + 1) * (2 * W + 1) ≤ (E + 1) * (10 * E + 341) :=
        Nat.mul_le_mul le_rfl hW1
      have he : (E + 1) * (10 * E + 341) = 10 * E ^ 2 + 351 * E + 341 := by ring
      omega
  · refine mul_lt_two_pow₂ (a := 2 ^ (W + 1)) (x := W + 1) (y := E + 1) le_rfl
      (le_trans (by omega : log2Floor N 1 + 1 ≤ E + 1) (le_two_pow (E + 1))) ?_
    exact lt_BE hE (a := 0) (b := 0) (c := 6) (d := 172) (by omega) (by norm_num)

theorem lnFixBound_two {N E : ℕ} (h : BOK N E) :
    Primitives.LnFixBound (lnPrec (P0 N) (u1 N) (v1 N)) (u1 N) (v1 N) (BE E) := by
  have hE := h.hE
  have hW := W2_le h
  have hm2 := m2_le h
  have hv1 := one_le_v1 N
  have hvu := v1_le_u1 h.hN
  have huE : u1 N < 2 ^ (3 * E + 82) := by
    refine lt_of_lt_of_le (u1_lt_pow h) (Nat.pow_le_pow_right (by norm_num) ?_)
    have := P0_le h; have := lgN_le h; omega
  set W := lnPrec (P0 N) (u1 N) (v1 N) with hWdef
  obtain ⟨h1, h2⟩ := log2Floor_spec (u := u1 N) (v := v1 N) hv1 hvu
  have hW1 : 2 * W + 1 ≤ 12 * E + 347 := by omega
  have hpow83 : (2 : ℕ) ^ (3 * E + 83) = 2 * 2 ^ (3 * E + 82) := by rw [pow_succ]; ring
  refine { hv := hv1, hvu := hvu, hW := ?_, ops := ?_, one := ?_, main := ?_, sum := ?_ }
  · exact le_BE hE (a := 0) (b := 0) (c := 6) (d := 175) (by omega) (by norm_num)
  · refine lt_of_lt_of_le
      (show 2 ^ log2Floor (u1 N) (v1 N) * v1 N + u1 N + 1 < 2 ^ (3 * E + 83) by omega)
      (Nat.pow_le_pow_right (by norm_num) ?_)
    exact le_BE hE (a := 0) (b := 0) (c := 3) (d := 83) (by omega) (by norm_num)
  · refine { hb := by norm_num, hW := ?_, aE := ?_, bE := ?_, num := ?_, den := ?_ }
    · exact le_BE hE (a := 0) (b := 0) (c := 6) (d := 175) (by omega) (by norm_num)
    · exact lt_two_pow_BE hE (k := 2) (by norm_num) (a := 0) (b := 0) (c := 0) (d := 2)
        (by norm_num) (by norm_num)
    · exact lt_two_pow_BE hE (k := 4) (by norm_num) (a := 0) (b := 0) (c := 0) (d := 4)
        (by norm_num) (by norm_num)
    · refine mul_lt_two_pow₃ (a := 2 ^ W) (x := W) le_rfl
        (pow_le_two_pow (x := 1) (by norm_num) (2 * W + 1)) (le_two_pow (W + 1)) ?_
      exact lt_BE hE (a := 0) (b := 0) (c := 24) (d := 696) (by omega) (by norm_num)
    · refine mul_lt_two_pow₂ (a := 2 * W + 1) (le_two_pow _)
        (pow_le_two_pow (x := 2) (by norm_num) (2 * W + 1)) ?_
      exact lt_BE hE (a := 0) (b := 0) (c := 36) (d := 1041) (by omega) (by norm_num)
  · refine { hb := by omega, hW := ?_, aE := ?_, bE := ?_, num := ?_, den := ?_ }
    · exact le_BE hE (a := 0) (b := 0) (c := 6) (d := 175) (by omega) (by norm_num)
    · have he : (u1 N - 2 ^ log2Floor (u1 N) (v1 N) * v1 N)
              * (u1 N - 2 ^ log2Floor (u1 N) (v1 N) * v1 N)
            + (u1 N - 2 ^ log2Floor (u1 N) (v1 N) * v1 N)
          = (u1 N - 2 ^ log2Floor (u1 N) (v1 N) * v1 N)
              * (u1 N - 2 ^ log2Floor (u1 N) (v1 N) * v1 N + 1) := by ring
      rw [he]
      refine mul_lt_two_pow₂ (x := 3 * E + 82) (y := 3 * E + 82) (by omega) (by omega) ?_
      exact lt_BE hE (a := 0) (b := 0) (c := 6) (d := 164) (by omega) (by norm_num)
    · have he : (u1 N + 2 ^ log2Floor (u1 N) (v1 N) * v1 N)
              * (u1 N + 2 ^ log2Floor (u1 N) (v1 N) * v1 N)
            + (u1 N + 2 ^ log2Floor (u1 N) (v1 N) * v1 N)
          = (u1 N + 2 ^ log2Floor (u1 N) (v1 N) * v1 N)
              * (u1 N + 2 ^ log2Floor (u1 N) (v1 N) * v1 N + 1) := by ring
      rw [he]
      refine mul_lt_two_pow₂ (x := 3 * E + 83) (y := 3 * E + 83) (by omega) (by omega) ?_
      exact lt_BE hE (a := 0) (b := 0) (c := 6) (d := 166) (by omega) (by norm_num)
    · refine mul_lt_two_pow₃ (a := 2 ^ W) (x := W) le_rfl
        (pow_le_two_pow (x := 3 * E + 82) (by omega) (2 * W + 1)) (le_two_pow (W + 1)) ?_
      refine lt_BE hE (a := 0) (b := 36) (c := 2037) (d := 28802) ?_ (by norm_num)
      have hmul : (3 * E + 82) * (2 * W + 1) ≤ (3 * E + 82) * (12 * E + 347) :=
        Nat.mul_le_mul le_rfl hW1
      have he : (3 * E + 82) * (12 * E + 347) = 36 * E ^ 2 + 2025 * E + 28454 := by ring
      omega
    · refine mul_lt_two_pow₂ (a := 2 * W + 1) (le_two_pow _)
        (pow_le_two_pow (x := 3 * E + 83) (by omega) (2 * W + 1)) ?_
      refine lt_BE hE (a := 0) (b := 36) (c := 2049) (d := 29148) ?_ (by norm_num)
      have hmul : (3 * E + 83) * (2 * W + 1) ≤ (3 * E + 83) * (12 * E + 347) :=
        Nat.mul_le_mul le_rfl hW1
      have he : (3 * E + 83) * (12 * E + 347) = 36 * E ^ 2 + 2037 * E + 28801 := by ring
      omega
  · refine mul_lt_two_pow₂ (a := 2 ^ (W + 1)) (x := W + 1) (y := 2 * E + 4) le_rfl
      (le_trans (by omega : log2Floor (u1 N) (v1 N) + 1 ≤ 2 * E + 4)
        (le_two_pow (2 * E + 4))) ?_
    exact lt_BE hE (a := 0) (b := 0) (c := 8) (d := 178) (by omega) (by norm_num)

theorem expBound {N E : ℕ} (h : BOK N E) :
    Primitives.ExpBound (WE N) (cnum N) (dden N) (nE N) (BE E) := by
  have hE := h.hE
  have hW := WE_le h
  have hn := nE_le h
  have hc := cnum_lt h
  have hd : dden N ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) (j2_le N)
  have hd1 : dden N + 1 ≤ 2 ^ 31 := by
    have h31 : (2 : ℕ) ^ 31 = 2 * 2 ^ 30 := by norm_num
    omega
  have hE2 : E ^ 2 ≤ 2 ^ (2 * E) := by
    calc E ^ 2 ≤ (2 ^ E) ^ 2 := Nat.pow_le_pow_left (le_two_pow E) 2
      _ = 2 ^ (2 * E) := by rw [← pow_mul, Nat.mul_comm]
  have hnb : nE N ≤ 2 ^ (2 * E + 15) := by
    calc nE N ≤ 25052 * E ^ 2 := hn
      _ ≤ 2 ^ 15 * 2 ^ (2 * E) := Nat.mul_le_mul (by norm_num) hE2
      _ = 2 ^ (2 * E + 15) := by rw [← pow_add]; congr 1; omega
  refine { hd := one_le_dden N, hW := ?_, cE := ?_, dE := ?_, num := ?_, den := ?_ }
  · exact le_BE hE (a := 0) (b := 24329) (c := 0) (d := 2) (by omega) (by norm_num)
  · refine lt_of_lt_of_le (show cnum N < 2 ^ (3 * E + 44) by omega)
      (Nat.pow_le_pow_right (by norm_num) ?_)
    exact le_BE hE (a := 0) (b := 0) (c := 3) (d := 44) (by omega) (by norm_num)
  · refine lt_of_le_of_lt hd (Nat.pow_lt_pow_right (by norm_num) ?_)
    exact lt_BE hE (a := 0) (b := 0) (c := 0) (d := 30) (by norm_num) (by norm_num)
  · refine mul_lt_two_pow₃ (a := 2 ^ WE N) (x := WE N) le_rfl
      (pow_le_two_pow (x := 3 * E + 44) hc (nE N)) (le_two_pow (nE N + 1)) ?_
    refine lt_BE hE (a := 75156) (b := 1151669) (c := 0) (d := 1) ?_ (by norm_num)
    have hmul : (3 * E + 44) * nE N ≤ (3 * E + 44) * (25052 * E ^ 2) := Nat.mul_le_mul le_rfl hn
    have he : (3 * E + 44) * (25052 * E ^ 2) = 75156 * E ^ 3 + 1102288 * E ^ 2 := by ring
    omega
  · refine mul_lt_two_pow₃ (pow_le_two_pow (x := 31) hd1 (nE N)) (y := (2 * E + 15) * nE N) ?_
      (le_two_pow (nE N + 1)) ?_
    · calc (nE N).factorial ≤ nE N ^ nE N := Nat.factorial_le_pow _
        _ ≤ 2 ^ ((2 * E + 15) * nE N) := pow_le_two_pow hnb (nE N)
    · refine lt_BE hE (a := 50104) (b := 1177444) (c := 0) (d := 1) ?_ (by norm_num)
      have hmul : (2 * E + 47) * nE N ≤ (2 * E + 47) * (25052 * E ^ 2) :=
        Nat.mul_le_mul le_rfl hn
      have he : (2 * E + 47) * (25052 * E ^ 2) = 50104 * E ^ 3 + 1177444 * E ^ 2 := by ring
      have hsplit : 31 * nE N + (2 * E + 15) * nE N + (nE N + 1)
          = (2 * E + 47) * nE N + 1 := by ring
      omega

/-! #### One exponent above every operand of the chain -/

/-- One exponent above every integer the chain of §5 handles. -/
def Xc (E : ℕ) : ℕ := 11 * E + 255

theorem Xc_le_BE {E : ℕ} (hE : 1 ≤ E) : Xc E ≤ BE E :=
  le_BE hE (a := 0) (b := 0) (c := 11) (d := 255) (by unfold Xc; omega) (by norm_num)

theorem fitsXc {E : ℕ} (hE : 1 ≤ E) {z : ℤ} (h0 : 0 ≤ z) (hz : z < 2 ^ Xc E) :
    z.natAbs < 2 ^ BE E :=
  natAbs_lt_of_nonneg h0
    (lt_of_lt_of_le hz (pow_le_pow_right₀ (by norm_num) (Xc_le_BE hE)))

/-- `2^j ≤ 2^k` in `ℤ` from `j ≤ k`. -/
theorem two_pow_le {j k : ℕ} (h : j ≤ k) : (2 : ℤ) ^ j ≤ 2 ^ k :=
  pow_le_pow_right₀ (by norm_num) h

theorem lt_Xc {E k : ℕ} {z : ℤ} (hz : z < 2 ^ k) (hk : k ≤ Xc E) : z < 2 ^ Xc E :=
  lt_of_lt_of_le hz (two_pow_le hk)

/-! #### The operands of the chain stay below `2^{BE E}` -/

theorem R1_lt_Xc {N E : ℕ} (h : BOK N E) : R1 N < 2 ^ Xc E :=
  lt_Xc (R1_lt_pow h) (by have := P0_le h; have := lgN_le h; unfold Xc; omega)

theorem fits_R1 {N E : ℕ} (h : BOK N E) : (R1 N).natAbs < 2 ^ BE E :=
  fitsXc h.hE (R1_nonneg N) (R1_lt_Xc h)

theorem u1_lt_Xc {N E : ℕ} (h : BOK N E) : ((u1 N : ℕ) : ℤ) < 2 ^ Xc E := by
  have h1 : ((u1 N : ℕ) : ℤ) ≤ R1 N := u1_le N
  exact lt_of_le_of_lt h1 (R1_lt_Xc h)

theorem R2_lt_Xc {N E : ℕ} (h : BOK N E) : R2 N < 2 ^ Xc E :=
  lt_Xc (R2_lt_E h) (by have := h.hE; unfold Xc; omega)

theorem fits_R2 {N E : ℕ} (h : BOK N E) : (R2 N).natAbs < 2 ^ BE E :=
  fitsXc h.hE (R2_nonneg N) (R2_lt_Xc h)

theorem L2num_lt {N E : ℕ} (h : BOK N E) : L2num N < 2 ^ (2 * E + 37) := by
  have hb := L2num_le_m2 h
  have hm2 := m2_le h
  have h1 : ((log2Floor (u1 N) (v1 N) : ℕ) : ℤ) + 2 ≤ 2 ^ (2 * E + 5) := by
    have hc : log2Floor (u1 N) (v1 N) + 2 ≤ 2 ^ (2 * E + 5) := by
      have := le_two_pow (2 * E + 5); omega
    exact_mod_cast hc
  have h2 : (2 : ℤ) ^ 31 * (((log2Floor (u1 N) (v1 N) : ℕ) : ℤ) + 2) ≤ 2 ^ 31 * 2 ^ (2 * E + 5) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : (2 : ℤ) ^ 31 * 2 ^ (2 * E + 5) = 2 ^ (2 * E + 36) := by
    rw [← pow_add]; congr 1; omega
  have h4 : (2 : ℤ) ^ (2 * E + 36) < 2 ^ (2 * E + 37) := by
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  rw [h3] at h2
  omega

theorem L2num_lt_Xc {N E : ℕ} (h : BOK N E) : L2num N < 2 ^ Xc E :=
  lt_Xc (L2num_lt h) (by have := h.hE; unfold Xc; omega)

theorem fits_L2num {N E : ℕ} (h : BOK N E) : (L2num N).natAbs < 2 ^ BE E :=
  fitsXc h.hE (L2num_nonneg N) (L2num_lt_Xc h)

theorem L2sq_lt {N E : ℕ} (h : BOK N E) : L2num N * L2num N < 2 ^ (4 * E + 74) := by
  have h1 := mul_lt_pow_add (L2num_nonneg N) (L2num_nonneg N) (L2num_lt h) (L2num_lt h)
  rwa [show 2 * E + 37 + (2 * E + 37) = 4 * E + 74 by ring] at h1

theorem fits_L2sq {N E : ℕ} (h : BOK N E) : (L2num N * L2num N).natAbs < 2 ^ BE E :=
  fitsXc h.hE (mul_nonneg (L2num_nonneg N) (L2num_nonneg N))
    (lt_Xc (L2sq_lt h) (by have := h.hE; unfold Xc; omega))

theorem sq60_lt {N E : ℕ} (h : BOK N E) : 60 * (L2num N * L2num N) < 2 ^ (4 * E + 80) := by
  have h1 := mul_lt_pow_add (show (0 : ℤ) ≤ 60 by norm_num)
    (mul_nonneg (L2num_nonneg N) (L2num_nonneg N)) (show (60 : ℤ) < 2 ^ 6 by norm_num)
    (L2sq_lt h)
  rwa [show 6 + (4 * E + 74) = 4 * E + 80 by ring] at h1

theorem fits_sq60 {N E : ℕ} (h : BOK N E) : (60 * (L2num N * L2num N)).natAbs < 2 ^ BE E :=
  fitsXc h.hE (mul_nonneg (by norm_num) (mul_nonneg (L2num_nonneg N) (L2num_nonneg N)))
    (lt_Xc (sq60_lt h) (by have := h.hE; unfold Xc; omega))

theorem fits_p60 {E : ℕ} (hE : 1 ≤ E) : (((2 : ℤ) ^ 60)).natAbs < 2 ^ BE E :=
  fitsXc hE (by positivity)
    (lt_of_le_of_lt (two_pow_le (show 60 ≤ 254 by norm_num))
      (pow_lt_pow_right₀ (by norm_num) (by unfold Xc; omega)))

theorem c40_lt : (40 : ℤ) * 2 ^ 60 < 2 ^ 67 := by
  have h1 := mul_lt_pow_add (show (0 : ℤ) ≤ 40 by norm_num) (show (0 : ℤ) ≤ 2 ^ 60 by positivity)
    (show (40 : ℤ) < 2 ^ 6 by norm_num) (show (2 : ℤ) ^ 60 < 2 ^ 61 by
      exact pow_lt_pow_right₀ (by norm_num) (by norm_num))
  rwa [show 6 + 61 = 67 from rfl] at h1

theorem fits_c40 {E : ℕ} (hE : 1 ≤ E) : ((40 * (2 : ℤ) ^ 60)).natAbs < 2 ^ BE E :=
  fitsXc hE (by positivity) (lt_Xc c40_lt (by unfold Xc; omega))

theorem pnum_lt {N E : ℕ} (h : BOK N E) :
    60 * (L2num N * L2num N) + 40 * (2 : ℤ) ^ 60 < 2 ^ (4 * E + 81) := by
  have hb := sq60_lt h
  have h1 : (40 : ℤ) * 2 ^ 60 < 2 ^ 67 := c40_lt
  have h2 : (2 : ℤ) ^ 67 ≤ 2 ^ (4 * E + 80) := two_pow_le (by have := h.hE; omega)
  have h3 : (2 : ℤ) ^ (4 * E + 81) = 2 * 2 ^ (4 * E + 80) := by
    rw [show 4 * E + 81 = 1 + (4 * E + 80) by omega, pow_add]; norm_num
  omega

theorem fits_pnum {N E : ℕ} (h : BOK N E) :
    (60 * (L2num N * L2num N) + 40 * (2 : ℤ) ^ 60).natAbs < 2 ^ BE E :=
  fitsXc h.hE (add_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (L2num_nonneg N) (L2num_nonneg N))) (by positivity))
    (lt_Xc (pnum_lt h) (by have := h.hE; unfold Xc; omega))

theorem R2sq_lt {N E : ℕ} (h : BOK N E) : R2 N * R2 N < 2 ^ (8 * E + 172) := by
  have h1 := mul_lt_pow_add (R2_nonneg N) (R2_nonneg N) (R2_lt_E h) (R2_lt_E h)
  rwa [show 4 * E + 86 + (4 * E + 86) = 8 * E + 172 by ring] at h1

theorem fits_R2sq {N E : ℕ} (h : BOK N E) : (R2 N * R2 N).natAbs < 2 ^ BE E :=
  fitsXc h.hE (mul_nonneg (R2_nonneg N) (R2_nonneg N))
    (lt_Xc (R2sq_lt h) (by have := h.hE; unfold Xc; omega))

theorem R1_lt_83 {N E : ℕ} (h : BOK N E) : R1 N < 2 ^ (3 * E + 83) :=
  lt_of_lt_of_le (R1_lt_pow h)
    (two_pow_le (by have := P0_le h; have := lgN_le h; omega))

theorem A_lt {N E : ℕ} (h : BOK N E) : R1 N * (R2 N * R2 N) < 2 ^ (11 * E + 255) := by
  have h1 := mul_lt_pow_add (R1_nonneg N) (mul_nonneg (R2_nonneg N) (R2_nonneg N))
    (R1_lt_83 h) (R2sq_lt h)
  rwa [show 3 * E + 83 + (8 * E + 172) = 11 * E + 255 by ring] at h1

theorem fits_A {N E : ℕ} (h : BOK N E) : (R1 N * (R2 N * R2 N)).natAbs < 2 ^ BE E :=
  fitsXc h.hE (mul_nonneg (R1_nonneg N) (mul_nonneg (R2_nonneg N) (R2_nonneg N)))
    (by unfold Xc; exact A_lt h)

theorem rt_lt_Xc {N E : ℕ} (h : BOK N E) : ((rt N : ℕ) : ℤ) < 2 ^ Xc E := by
  have h1 := rt_le h
  have h2 : 3 * E + 7 ≤ 2 ^ (3 * E + 7) := le_two_pow _
  have h3 : rt N < 2 ^ Xc E := by
    have h4 : (2 : ℕ) ^ 31 * (3 * E + 7) ≤ 2 ^ 31 * 2 ^ (3 * E + 7) := Nat.mul_le_mul le_rfl h2
    have h5 : (2 : ℕ) ^ 31 * 2 ^ (3 * E + 7) = 2 ^ (3 * E + 38) := by
      rw [← pow_add]; congr 1; omega
    have h6 : (2 : ℕ) ^ (3 * E + 38) < 2 ^ Xc E :=
      Nat.pow_lt_pow_right (by norm_num) (by unfold Xc; have := h.hE; omega)
    omega
  exact_mod_cast h3

theorem c0_lt_Xc {N E : ℕ} (h : BOK N E) : 18 * ((rt N : ℕ) : ℤ) < 2 ^ Xc E := by
  have h1 := rt_le h
  have hr : ((rt N : ℕ) : ℤ) ≤ ((2 ^ 31 * (3 * E + 7) : ℕ) : ℤ) := by exact_mod_cast h1
  have h2 : (18 : ℤ) * ((2 ^ 31 * (3 * E + 7) : ℕ) : ℤ) < 2 ^ Xc E := by
    have h3 : 18 * (2 ^ 31 * (3 * E + 7)) < 2 ^ Xc E := by
      have h4 : 3 * E + 7 ≤ 2 ^ (3 * E + 7) := le_two_pow _
      have h5 : (2 : ℕ) ^ 36 * 2 ^ (3 * E + 7) = 2 ^ (3 * E + 43) := by
        rw [← pow_add]; congr 1; omega
      have h6 : (2 : ℕ) ^ (3 * E + 43) < 2 ^ Xc E :=
        Nat.pow_lt_pow_right (by norm_num) (by unfold Xc; have := h.hE; omega)
      have h7 : 18 * (2 ^ 31 * (3 * E + 7)) ≤ 2 ^ 36 * 2 ^ (3 * E + 7) := by
        have h8 : (18 : ℕ) * 2 ^ 31 ≤ 2 ^ 36 := by norm_num
        nlinarith [h4, h8]
      omega
    exact_mod_cast h3
  nlinarith [hr, h2]

theorem fits_c0 {N E : ℕ} (h : BOK N E) : (18 * ((rt N : ℕ) : ℤ)).natAbs < 2 ^ BE E :=
  fitsXc h.hE (by positivity) (c0_lt_Xc h)

theorem cnum_lt_Xc {N E : ℕ} (h : BOK N E) : ((cnum N : ℕ) : ℤ) < 2 ^ Xc E :=
  lt_of_le_of_lt (cnum_le N) (c0_lt_Xc h)

theorem dden_lt_Xc {N E : ℕ} (h : BOK N E) : ((dden N : ℕ) : ℤ) < 2 ^ Xc E := by
  refine lt_of_le_of_lt (le_of_eq (show ((dden N : ℕ) : ℤ) = (2 : ℤ) ^ j2 N by
    unfold dden; push_cast; ring)) ?_
  refine lt_of_le_of_lt (two_pow_le (le_trans (j2_le N) (show 30 ≤ 254 by norm_num))) ?_
  exact pow_lt_pow_right₀ (by norm_num) (by unfold Xc; have := h.hE; omega)

theorem fits_c2 {N E : ℕ} (h : BOK N E) :
    (2 * ((cnum N : ℕ) : ℤ)).natAbs < 2 ^ BE E := by
  refine fitsXc h.hE (by positivity) ?_
  have hb := cnum_lt h
  have h1 : 2 * ((cnum N : ℕ) : ℤ) < 2 ^ (3 * E + 45) := by
    have h2 : ((cnum N : ℕ) : ℤ) + 1 ≤ 2 ^ (3 * E + 44) := by exact_mod_cast hb
    have h3 : (2 : ℤ) ^ (3 * E + 45) = 2 * 2 ^ (3 * E + 44) := by
      rw [show 3 * E + 45 = 1 + (3 * E + 44) by omega, pow_add]; norm_num
    omega
  exact lt_Xc h1 (by unfold Xc; have := h.hE; omega)

/-! #### The remaining bridges the composition of §5 needs -/

theorem v1_cast (N : ℕ) : ((v1 N : ℕ) : ℤ) = (2 : ℤ) ^ j1 N := by
  unfold v1; push_cast; ring

theorem dden_cast (N : ℕ) : ((dden N : ℕ) : ℤ) = (2 : ℤ) ^ j2 N := by
  unfold dden; push_cast; ring

theorem A_eq_Anum (N : ℕ) : R1 N * (R2 N * R2 N) = Anum N := by
  unfold Anum; ring

theorem fits_Anum {N E : ℕ} (h : BOK N E) : (Anum N).natAbs < 2 ^ BE E := by
  rw [← A_eq_Anum N]; exact fits_A h

/-- The rounding step of `lnDyC` on `ln̂ N₂` keeps its operand below `2^{BE E}`. -/
theorem lnFixRh_one {N E : ℕ} (h : BOK N E) :
    ((((lnFix (lnPrec (P0 N) N 1) N 1 : ℕ) : ℤ) +
      2 ^ (lnPrec (P0 N) N 1 - P0 N - 1)).natAbs) < 2 ^ BE E := by
  have hE := h.hE
  have hW := W1_le h
  have hm := m_le h
  have hfix : lnFix (lnPrec (P0 N) N 1) N 1
      ≤ 2 ^ (lnPrec (P0 N) N 1 + 1) * (log2Floor N 1 + 1) :=
    lnFix_le (by norm_num) (one_le_N h)
  have h1 : (2 : ℕ) ^ (lnPrec (P0 N) N 1 + 1) * (log2Floor N 1 + 1)
      ≤ 2 ^ (5 * E + 171) * 2 ^ (E + 1) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
      (le_trans (by omega) (le_two_pow (E + 1)))
  have h2 : (2 : ℕ) ^ (lnPrec (P0 N) N 1 - P0 N - 1) ≤ 2 ^ (5 * E + 170) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : (2 : ℕ) ^ (5 * E + 171) * 2 ^ (E + 1) = 2 ^ (6 * E + 172) := by
    rw [← pow_add]; congr 1; omega
  have h4 : (2 : ℕ) ^ (5 * E + 170) ≤ 2 ^ (6 * E + 172) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hi : 0 < (2 : ℕ) ^ (6 * E + 172) := Nat.two_pow_pos _
  have h5 : (2 : ℕ) ^ (6 * E + 174) = 4 * 2 ^ (6 * E + 172) := by
    rw [show 6 * E + 174 = 2 + (6 * E + 172) by omega, pow_add]; ring
  have hb : lnFix (lnPrec (P0 N) N 1) N 1 + 2 ^ (lnPrec (P0 N) N 1 - P0 N - 1)
      < 2 ^ (6 * E + 174) := by omega
  have hcast : ((lnFix (lnPrec (P0 N) N 1) N 1 : ℕ) : ℤ)
        + 2 ^ (lnPrec (P0 N) N 1 - P0 N - 1)
      = ((lnFix (lnPrec (P0 N) N 1) N 1 + 2 ^ (lnPrec (P0 N) N 1 - P0 N - 1) : ℕ) : ℤ) := by
    push_cast; ring
  rw [hcast, Int.natAbs_natCast]
  exact lt_of_lt_of_le hb
    (Nat.pow_le_pow_right (by norm_num)
      (le_BE hE (a := 0) (b := 0) (c := 6) (d := 174) (by omega) (by norm_num)))

/-- The rounding step of `lnDyC` on `ln̂ ln̂ N₂` keeps its operand below `2^{BE E}`. -/
theorem lnFixRh_two {N E : ℕ} (h : BOK N E) :
    ((((lnFix (lnPrec (P0 N) (u1 N) (v1 N)) (u1 N) (v1 N) : ℕ) : ℤ) +
      2 ^ (lnPrec (P0 N) (u1 N) (v1 N) - P0 N - 1)).natAbs) < 2 ^ BE E := by
  have hE := h.hE
  have hW := W2_le h
  have hm := m2_le h
  have hfix : lnFix (lnPrec (P0 N) (u1 N) (v1 N)) (u1 N) (v1 N)
      ≤ 2 ^ (lnPrec (P0 N) (u1 N) (v1 N) + 1) * (log2Floor (u1 N) (v1 N) + 1) :=
    lnFix_le (one_le_v1 N) (v1_le_u1 h.hN)
  have h1 : (2 : ℕ) ^ (lnPrec (P0 N) (u1 N) (v1 N) + 1) * (log2Floor (u1 N) (v1 N) + 1)
      ≤ 2 ^ (6 * E + 174) * 2 ^ (2 * E + 4) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
      (le_trans (by omega) (le_two_pow (2 * E + 4)))
  have h2 : (2 : ℕ) ^ (lnPrec (P0 N) (u1 N) (v1 N) - P0 N - 1) ≤ 2 ^ (6 * E + 173) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : (2 : ℕ) ^ (6 * E + 174) * 2 ^ (2 * E + 4) = 2 ^ (8 * E + 178) := by
    rw [← pow_add]; congr 1; omega
  have h4 : (2 : ℕ) ^ (6 * E + 173) ≤ 2 ^ (8 * E + 178) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hi : 0 < (2 : ℕ) ^ (8 * E + 178) := Nat.two_pow_pos _
  have h5 : (2 : ℕ) ^ (8 * E + 180) = 4 * 2 ^ (8 * E + 178) := by
    rw [show 8 * E + 180 = 2 + (8 * E + 178) by omega, pow_add]; ring
  have hb : lnFix (lnPrec (P0 N) (u1 N) (v1 N)) (u1 N) (v1 N)
        + 2 ^ (lnPrec (P0 N) (u1 N) (v1 N) - P0 N - 1)
      < 2 ^ (8 * E + 180) := by omega
  have hcast : ((lnFix (lnPrec (P0 N) (u1 N) (v1 N)) (u1 N) (v1 N) : ℕ) : ℤ)
        + 2 ^ (lnPrec (P0 N) (u1 N) (v1 N) - P0 N - 1)
      = ((lnFix (lnPrec (P0 N) (u1 N) (v1 N)) (u1 N) (v1 N)
          + 2 ^ (lnPrec (P0 N) (u1 N) (v1 N) - P0 N - 1) : ℕ) : ℤ) := by
    push_cast; ring
  rw [hcast, Int.natAbs_natCast]
  exact lt_of_lt_of_le hb
    (Nat.pow_le_pow_right (by norm_num)
      (le_BE hE (a := 0) (b := 0) (c := 8) (d := 180) (by omega) (by norm_num)))

/-- The operand of the rounding of `L̂₂`. -/
theorem fits_R2h {N E : ℕ} (h : BOK N E) :
    (R2 N + 2 ^ (P0 N - 30 - 1)).natAbs < 2 ^ BE E := by
  refine fitsXc h.hE (add_nonneg (R2_nonneg N) (by positivity)) ?_
  have h1 := R2_lt_E h
  have h2 : (2 : ℤ) ^ (P0 N - 30 - 1) ≤ 2 ^ (4 * E + 86) :=
    two_pow_le (by have := P0_le h; omega)
  have h4 : (2 : ℤ) ^ (4 * E + 87) = 2 * 2 ^ (4 * E + 86) := by
    rw [show 4 * E + 87 = 1 + (4 * E + 86) by omega, pow_add]; ring
  have h5 : (2 : ℤ) ^ (4 * E + 87) ≤ 2 ^ Xc E :=
    two_pow_le (by unfold Xc; have := h.hE; omega)
  omega

/-- `log2Floor` of the reduced `ln̂ N₂` is below `P₀ + lg N₂ + 2`: a bound in `N₂` alone, so
the length of the cube-root search can be read off it. -/
theorem m2_lt_N {N E : ℕ} (h : BOK N E) : log2Floor (u1 N) (v1 N) < P0 N + lg N + 2 := by
  obtain ⟨h1, -⟩ := log2Floor_spec (u := u1 N) (v := v1 N) (one_le_v1 N) (v1_le_u1 h.hN)
  have hv := one_le_v1 N
  have hu := u1_lt_pow h
  have h2 : (2 : ℕ) ^ log2Floor (u1 N) (v1 N) ≤ u1 N :=
    le_trans (Nat.le_mul_of_pos_right _ (by omega)) h1
  have h3 : (2 : ℕ) ^ log2Floor (u1 N) (v1 N) < 2 ^ (P0 N + lg N + 2) := by omega
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h3

set_option maxRecDepth 8000 in
/-- The integer the cube-root search runs on. -/
theorem rootInput_le {N E : ℕ} (h : BOK N E) :
    (Anum N / 2 ^ (3 * P0 N - 90)).toNat
      ≤ 2 ^ 93 * (log2Floor N 1 + log2Floor (u1 N) (v1 N) + 4) ^ 3 := by
  set K := log2Floor N 1 + log2Floor (u1 N) (v1 N) + 4 with hKdef
  have hP := P0_ge N
  have hD : (0 : ℤ) < 2 ^ (3 * P0 N - 90) := by positivity
  have hA := Anum_le h
  rw [← hKdef] at hA
  have he : (2 : ℤ) ^ (3 * P0 N + 3) = 2 ^ 93 * 2 ^ (3 * P0 N - 90) := by
    rw [← pow_add]; congr 1; omega
  have hdiv : Anum N / 2 ^ (3 * P0 N - 90) ≤ 2 ^ 93 * ((K : ℕ) : ℤ) ^ 3 := by
    have hkey : Anum N ≤ 2 ^ 93 * ((K : ℕ) : ℤ) ^ 3 * 2 ^ (3 * P0 N - 90) := by
      rw [show (2 : ℤ) ^ 93 * ((K : ℕ) : ℤ) ^ 3 * 2 ^ (3 * P0 N - 90)
        = 2 ^ (3 * P0 N + 3) * ((K : ℕ) : ℤ) ^ 3 by rw [he]; ring]
      exact hA
    calc Anum N / 2 ^ (3 * P0 N - 90)
        ≤ (2 ^ 93 * ((K : ℕ) : ℤ) ^ 3 * 2 ^ (3 * P0 N - 90)) / 2 ^ (3 * P0 N - 90) :=
          Int.ediv_le_ediv hD hkey
      _ = 2 ^ 93 * ((K : ℕ) : ℤ) ^ 3 := Int.mul_ediv_cancel _ (by positivity)
  rw [Int.toNat_le]
  push_cast
  exact hdiv

set_option maxRecDepth 8000 in
/-- The cube-root search of length `P₀ + 2 lg N₂ + 37` covers its operand. -/
theorem rootInput_lt {N E : ℕ} (h : BOK N E) :
    Anum N / 2 ^ (3 * P0 N - 90) < 2 ^ ((P0 N + 2 * lg N + 37) * 3) := by
  have hle := rootInput_le h
  have hm := m_lt_lgN h
  have hm2 := m2_lt_N h
  have hKle : log2Floor N 1 + log2Floor (u1 N) (v1 N) + 4 ≤ P0 N + 2 * lg N + 5 := by omega
  have hKp : (log2Floor N 1 + log2Floor (u1 N) (v1 N) + 4) ^ 3
      ≤ ((2 : ℕ) ^ (P0 N + 2 * lg N + 5)) ^ 3 :=
    Nat.pow_le_pow_left (le_trans hKle (le_two_pow _)) 3
  have he : ((2 : ℕ) ^ (P0 N + 2 * lg N + 5)) ^ 3 = 2 ^ (3 * P0 N + 6 * lg N + 15) := by
    rw [← pow_mul]; congr 1; ring
  have h1 : (2 : ℕ) ^ 93 * 2 ^ (3 * P0 N + 6 * lg N + 15) = 2 ^ (3 * P0 N + 6 * lg N + 108) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (2 : ℕ) ^ (3 * P0 N + 6 * lg N + 108) < 2 ^ ((P0 N + 2 * lg N + 37) * 3) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h3 : (2 : ℕ) ^ 93 * (log2Floor N 1 + log2Floor (u1 N) (v1 N) + 4) ^ 3
      ≤ 2 ^ 93 * 2 ^ (3 * P0 N + 6 * lg N + 15) := Nat.mul_le_mul le_rfl (by omega)
  have hfin : (Anum N / 2 ^ (3 * P0 N - 90)).toNat < 2 ^ ((P0 N + 2 * lg N + 37) * 3) := by omega
  have hq0 : 0 ≤ Anum N / 2 ^ (3 * P0 N - 90) :=
    Int.ediv_nonneg (Anum_nonneg N) (by positivity)
  rw [← Int.toNat_of_nonneg hq0]
  exact_mod_cast hfin

/-- `P_log` is the integer the `divmod` of the chain returns, negated. -/
theorem pq_Plog (N : ℕ) :
    (-((-(60 * (L2num N * L2num N) + 40 * (2 : ℤ) ^ 60)) / 2 ^ 60)).toNat = Plog N := by
  rw [show 60 * (L2num N * L2num N) + 40 * (2 : ℤ) ^ 60 = 60 * L2num N ^ 2 + 40 * 2 ^ 60 by ring]
  unfold Plog PlogI
  rfl

/-- `m = ⌈2t⌉` is the integer the `divmod` of the chain returns, negated. -/
theorem mq_mE (N : ℕ) :
    (-((-(2 * ((cnum N : ℕ) : ℤ))) / ((dden N : ℕ) : ℤ))).toNat = mE N := by
  unfold mE
  rw [expM_eq_num (tq_nonneg N), (tq_num_den N).1, (tq_num_den N).2]

/-! #### The bit sizes of the remaining operands -/

theorem fits_j1 {N E : ℕ} (h : BOK N E) : (((j1 N : ℕ) : ℤ)).natAbs < 2 ^ BE E := by
  rw [Int.natAbs_natCast]
  have h1 : j1 N < 2 ^ (2 * E + 81) := by
    have := j1_le N; have := P0_le h; have := le_two_pow (2 * E + 81); omega
  exact lt_two_pow_BE h.hE h1 (a := 0) (b := 0) (c := 2) (d := 81) (by omega) (by norm_num)

theorem fits_v1 {N E : ℕ} (h : BOK N E) : (((v1 N : ℕ) : ℤ)).natAbs < 2 ^ BE E := by
  rw [Int.natAbs_natCast]
  have h1 : v1 N < 2 ^ (2 * E + 81) := by
    unfold v1
    exact Nat.pow_lt_pow_right (by norm_num) (by have := j1_le N; have := P0_le h; omega)
  exact lt_two_pow_BE h.hE h1 (a := 0) (b := 0) (c := 2) (d := 81) (by omega) (by norm_num)

theorem fits_j2 {N E : ℕ} (h : BOK N E) : (((j2 N : ℕ) : ℤ)).natAbs < 2 ^ BE E := by
  rw [Int.natAbs_natCast]
  have h1 : j2 N < 2 ^ 31 := by have := j2_le N; have := le_two_pow 31; omega
  exact lt_two_pow_BE h.hE h1 (a := 0) (b := 0) (c := 0) (d := 31) (by norm_num) (by norm_num)

theorem fits_dden {N E : ℕ} (h : BOK N E) : (((dden N : ℕ) : ℤ)).natAbs < 2 ^ BE E := by
  rw [Int.natAbs_natCast]
  have h1 : dden N < 2 ^ 31 := by
    unfold dden
    exact Nat.pow_lt_pow_right (by norm_num) (by have := j2_le N; omega)
  exact lt_two_pow_BE h.hE h1 (a := 0) (b := 0) (c := 0) (d := 31) (by norm_num) (by norm_num)

/-- The integer the exponential series rounds to `B(N₂)`. -/
theorem fits_BVal {N E : ℕ} (h : BOK N E) :
    (-(-((expSum (WE N) (cnum N) (dden N) (nE N) : ℕ) : ℤ) / 2 ^ WE N)).natAbs < 2 ^ BE E := by
  obtain ⟨-, -, hS, -⟩ := (expBound h).state_lt (le_refl (nE N))
  have hSz : ((expSum (WE N) (cnum N) (dden N) (nE N) : ℕ) : ℤ) < 2 ^ BE E := by
    exact_mod_cast hS
  have hD : (0 : ℤ) < 2 ^ WE N := by positivity
  obtain ⟨h1, h2⟩ := negDiv_bounds
    (show (0 : ℤ) ≤ ((expSum (WE N) (cnum N) (dden N) (nE N) : ℕ) : ℤ) by positivity) hD
  set q := (-((expSum (WE N) (cnum N) (dden N) (nE N) : ℕ) : ℤ)) / 2 ^ WE N with hq
  omega

end ParamB

/-! ### §5 The computation and its cost -/

namespace Primitives

variable (prim : Primitives)

open ParamB

/-- **`B = B(N₂)` from the §2.1 primitives** (Definition 2.7(2); Definition 6.1 (2), PDF p. 45:
"Otherwise compute `B = B(N₂)` (Definition 2.7)"), the chain of the proof of Lemma 2.8
(PDF pp. 12–13): `ln̂ N₂` at `P₀`, its reduction to lowest terms, `ln̂ ln̂ N₂`, the rounding `L̂₂`,
`P_log = ⌈60 L̂₂² + 40⌉`, `Λ̂_{1/3}` by the binary search on cubes, `t = 18 Λ̂_{1/3}` in lowest
terms, `m = ⌈2t⌉`, and `⌈exp t⌉` by the exponential series. -/
noncomputable def paramBCore (N : ℕ) : Comp ℕ :=
  prim.lnDyC (P0 N) (N : ℤ) ((1 : ℕ) : ℤ) (by norm_num) (lg N) >>=ᶜ fun R1 =>
  prim.reduce2C R1 (P0 N) >>=ᶜ fun s1 =>
  prim.pow2C s1.2.toNat >>=ᶜ fun v1 =>
  if hv1 : v1 = 0 then Comp.pure 0 else
  prim.lnDyC (P0 N) s1.1 v1 hv1 (P0 N + lg N + 3) >>=ᶜ fun R2 =>
  prim.roundDyC 30 (P0 N) R2 >>=ᶜ fun L2 =>
  (prim.mul L2 L2).run >>=ᶜ fun sq =>
  (prim.mul 60 sq).run >>=ᶜ fun sq60 =>
  prim.pow2C 60 >>=ᶜ fun p60 =>
  (prim.mul 40 p60).run >>=ᶜ fun c40 =>
  (prim.add sq60 c40).run >>=ᶜ fun pnum =>
  if hp60 : p60 = 0 then Comp.pure 0 else
  (prim.divmod (-pnum) p60 hp60).run >>=ᶜ fun pq =>
  (prim.mul R2 R2).run >>=ᶜ fun R2sq =>
  (prim.mul R1 R2sq).run >>=ᶜ fun A =>
  prim.rootDyC 3 A (3 * P0 N) (P0 N + 2 * lg N + 37) >>=ᶜ fun r =>
  (prim.mul 18 r).run >>=ᶜ fun c0 =>
  prim.reduce2C c0 30 >>=ᶜ fun s2 =>
  prim.pow2C s2.2.toNat >>=ᶜ fun d =>
  (prim.mul 2 s2.1).run >>=ᶜ fun c2 =>
  if hd : d = 0 then Comp.pure 0 else
  (prim.divmod (-c2) d hd).run >>=ᶜ fun mq =>
  prim.expCeilC (2 * (-pq.1).toNat + (-mq.1).toNat + 8) s2.1 d
      ((-mq.1).toNat + (2 * (-pq.1).toNat + (-mq.1).toNat + 8) + 2) >>=ᶜ fun Bz =>
  Comp.pure Bz.toNat

/-- The chain returns a value on every coin sequence. -/
theorem ok_paramBCore (N : ℕ) : (prim.paramBCore N).Ok := by
  rw [paramBCore]
  refine Comp.ok_bind (prim.ok_lnDyC _ _ _ _ _) fun _ =>
    Comp.ok_bind (prim.ok_reduce2C _ _) fun _ => Comp.ok_bind (prim.ok_pow2C _) fun v1 => ?_
  split
  · exact Comp.ok_pure _
  · refine Comp.ok_bind (prim.ok_lnDyC _ _ _ _ _) fun _ =>
      Comp.ok_bind (prim.ok_roundDyC _ _ _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
      Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_pow2C _) fun p60 =>
      Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ => ?_
    split
    · exact Comp.ok_pure _
    · refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
        Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_rootDyC _ _ _ _) fun _ =>
        Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_reduce2C _ _) fun _ =>
        Comp.ok_bind (prim.ok_pow2C _) fun d => Comp.ok_bind (DetCost.ok_run _) fun _ => ?_
      split
      · exact Comp.ok_pure _
      · exact Comp.ok_bind (DetCost.ok_run _) fun _ =>
          Comp.ok_bind (prim.ok_expCeilC _ _ _ _) fun _ => Comp.ok_pure _

set_option maxHeartbeats 2000000 in
/-- **`B(N₂)` from the §2.1 primitives**: value `(Params.ofN N₂).B`, time `2^64 (C E⁸)`,
space `2^32 ((C+1) E³)`, for `N₂` above the threshold of Lemma 2.8 and below `2^E`. The honest
count is at most `206585 E²` primitive charges on operands below `2 ^ BE E`, `BE E = 2^22 E³`.
The bound is not of the shape `C (lg N₂)^C` that the `StatedStepCosts` field `smoothnessBound`
asserts for the same step; it is polylogarithmic in `N₂`, which is what Lemma 2.8's
`(ln N)^{O(1)}` asks (`docs/known-defects.md#f1`). -/
theorem detB_paramBCore {N E : ℕ} (h : BOK N E) :
    DetB (prim.paramBCore N) ((Params.ofN N).B) (2 ^ 64 * (prim.C * E ^ 8))
      (2 ^ 32 * ((prim.C + 1) * E ^ 3)) := by
  have hE := h.hE
  have hX1 : 1 ≤ BE E := le_BE hE (a := 0) (b := 0) (c := 0) (d := 1) (by norm_num) (by norm_num)
  have hX2 : 2 ≤ BE E := le_BE hE (a := 0) (b := 0) (c := 0) (d := 2) (by norm_num) (by norm_num)
  have hlit : ∀ j : ℕ, j < 2 ^ 6 → j < 2 ^ BE E := fun j hj =>
    lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num)
      (le_BE hE (a := 0) (b := 0) (c := 0) (d := 6) (by norm_num) (by norm_num)))
  have h2z : ((2 : ℤ)).natAbs < 2 ^ BE E := by
    rw [show ((2 : ℤ)).natAbs = 2 from rfl]; exact hlit 2 (by norm_num)
  have h18 : ((18 : ℤ)).natAbs < 2 ^ BE E := by
    rw [show ((18 : ℤ)).natAbs = 18 from rfl]; exact hlit 18 (by norm_num)
  have h40 : ((40 : ℤ)).natAbs < 2 ^ BE E := by
    rw [show ((40 : ℤ)).natAbs = 40 from rfl]; exact hlit 40 (by norm_num)
  have h60 : ((60 : ℤ)).natAbs < 2 ^ BE E := by
    rw [show ((60 : ℤ)).natAbs = 60 from rfl]; exact hlit 60 (by norm_num)
  have hv1ne : ((v1 N : ℕ) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.2 (by have := one_le_v1 N; omega)
  have hp60ne : ((2 : ℤ)) ^ 60 ≠ 0 := by positivity
  have hddne : ((dden N : ℕ) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.2 (by unfold dden; positivity)
  have hddpos : 0 < dden N := by unfold dden; positivity
  have hu1 : (((u1 N : ℕ) : ℤ)).natAbs < 2 ^ BE E := fitsXc hE (by positivity) (u1_lt_Xc h)
  have hrt : (((rt N : ℕ) : ℤ)).natAbs < 2 ^ BE E := fitsXc hE (by positivity) (rt_lt_Xc h)
  have hcn : (((cnum N : ℕ) : ℤ)).natAbs < 2 ^ BE E := fitsXc hE (by positivity) (cnum_lt_Xc h)
  -- the twenty steps
  have h1 : DetB (prim.lnDyC (P0 N) (N : ℤ) ((1 : ℕ) : ℤ) (by norm_num) (lg N)) (R1 N)
      ((3 * lg N + 16 * lnPrec (P0 N) N 1 + 16) * (prim.C * BE E ^ 2))
      (23 * (BE E + 1) + prim.C * BE E) :=
    prim.detB_lnDyC (P := P0 N) (U := N) (V := 1) (by norm_num) (E := BE E) le_rfl
      (lt_two_pow_lg N)
      (by have h0 := one_le_lg N
          have : (2 : ℕ) ^ 1 ≤ 2 ^ lg N := Nat.pow_le_pow_right (by norm_num) h0
          omega)
      (le_BE hE (a := 0) (b := 0) (c := 1) (d := 2) (by have := lgN_le h; omega) (by norm_num))
      (lnFixBound_one h) (lnFixRh_one h)
  have hpair1 : ((strip2 (R1 N) (P0 N)).1, (((strip2 (R1 N) (P0 N)).2 : ℕ) : ℤ))
      = (((u1 N : ℕ) : ℤ), ((j1 N : ℕ) : ℤ)) := by
    have e1 : ((u1 N : ℕ) : ℤ) = (strip2 (R1 N) (P0 N)).1 := u1_cast N
    have e2 : ((j1 N : ℕ) : ℤ) = (((strip2 (R1 N) (P0 N)).2 : ℕ) : ℤ) := rfl
    rw [e1, e2]
  have h2 : DetB (prim.reduce2C (R1 N) (P0 N)) (((u1 N : ℕ) : ℤ), ((j1 N : ℕ) : ℤ))
      (P0 N * (3 * (prim.C * BE E ^ 2))) (6 * (BE E + 1) + prim.C * BE E) :=
    (prim.detB_reduce2C (E := BE E) (fits_R1 h)
      (lt_two_pow_BE hE (k := 2 * E + 81)
        (by have := P0_le h; have := le_two_pow (2 * E + 81); omega)
        (a := 0) (b := 0) (c := 2) (d := 81) (by omega) (by norm_num)) hX2).of_eq hpair1
  have h3 : DetB (prim.pow2C (j1 N)) (((v1 N : ℕ) : ℤ))
      (j1 N * (prim.C * BE E ^ 2)) (BE E + 1 + prim.C * BE E) :=
    (prim.detB_pow2C (j1 N) (E := BE E)
      (le_BE hE (a := 0) (b := 0) (c := 2) (d := 82)
        (by have := j1_le N; have := P0_le h; omega) (by norm_num))).of_eq (v1_cast N).symm
  have h4 : DetB (prim.lnDyC (P0 N) ((u1 N : ℕ) : ℤ) ((v1 N : ℕ) : ℤ) hv1ne (P0 N + lg N + 3))
      (R2 N) ((3 * (P0 N + lg N + 3) + 16 * lnPrec (P0 N) (u1 N) (v1 N) + 16)
        * (prim.C * BE E ^ 2)) (23 * (BE E + 1) + prim.C * BE E) :=
    prim.detB_lnDyC (P := P0 N) (U := u1 N) (V := v1 N) hv1ne (E := BE E) (one_le_v1 N)
      (lt_of_lt_of_le (u1_lt_pow h) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (lt_of_le_of_lt (v1_le N)
        (Nat.pow_lt_pow_right (by norm_num) (by have := one_le_lg N; omega)))
      (le_BE hE (a := 0) (b := 0) (c := 3) (d := 85)
        (by have := P0_le h; have := lgN_le h; omega) (by norm_num))
      (lnFixBound_two h) (lnFixRh_two h)
  have h5 : DetB (prim.roundDyC 30 (P0 N) (R2 N)) (L2num N)
      ((2 + 2 * P0 N) * (prim.C * BE E ^ 2)) (6 * (BE E + 1) + prim.C * BE E) :=
    prim.detB_roundDyC (P := 30) (W := P0 N) (E := BE E)
      (le_BE hE (a := 0) (b := 0) (c := 2) (d := 82) (by have := P0_le h; omega) (by norm_num))
      (fits_R2 h) (fits_R2h h)
  have h6 : DetB (prim.mul (L2num N) (L2num N)).run (L2num N * L2num N)
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    prim.detB_mul hX1 (fits_L2num h) (fits_L2num h)
  have h7 : DetB (prim.mul 60 (L2num N * L2num N)).run (60 * (L2num N * L2num N))
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    prim.detB_mul hX1 h60 (fits_L2sq h)
  have h8 : DetB (prim.pow2C 60) ((2 : ℤ) ^ 60)
      (60 * (prim.C * BE E ^ 2)) (BE E + 1 + prim.C * BE E) :=
    prim.detB_pow2C 60 (E := BE E)
      (le_BE hE (a := 0) (b := 0) (c := 0) (d := 62) (by norm_num) (by norm_num))
  have h9 : DetB (prim.mul 40 ((2 : ℤ) ^ 60)).run (40 * (2 : ℤ) ^ 60)
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    prim.detB_mul hX1 h40 (fits_p60 hE)
  have h10 : DetB (prim.add (60 * (L2num N * L2num N)) (40 * (2 : ℤ) ^ 60)).run
      (60 * (L2num N * L2num N) + 40 * (2 : ℤ) ^ 60)
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    prim.detB_add hX1 (fits_sq60 h) (fits_c40 hE)
  have h11 : DetB (prim.divmod (-(60 * (L2num N * L2num N) + 40 * (2 : ℤ) ^ 60))
        ((2 : ℤ) ^ 60) hp60ne).run
      ((-(60 * (L2num N * L2num N) + 40 * (2 : ℤ) ^ 60)) / 2 ^ 60,
        (-(60 * (L2num N * L2num N) + 40 * (2 : ℤ) ^ 60)) % 2 ^ 60)
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    prim.detB_divmod hp60ne hX1 (by rw [Int.natAbs_neg]; exact fits_pnum h) (fits_p60 hE)
  have h12 : DetB (prim.mul (R2 N) (R2 N)).run (R2 N * R2 N)
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    prim.detB_mul hX1 (fits_R2 h) (fits_R2 h)
  have h13 : DetB (prim.mul (R1 N) (R2 N * R2 N)).run (Anum N)
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    (prim.detB_mul hX1 (fits_R1 h) (fits_R2sq h)).of_eq (A_eq_Anum N)
  have h14 : DetB (prim.rootDyC 3 (Anum N) (3 * P0 N) (P0 N + 2 * lg N + 37))
      (((rt N : ℕ) : ℤ))
      ((3 * P0 N + (P0 N + 2 * lg N + 37) * (3 + 3) + 1) * (prim.C * BE E ^ 2))
      (11 * (BE E + 1) + prim.C * BE E) :=
    prim.detB_rootDyC (k := 3) (by norm_num) (Anum_nonneg N) (s := 3 * P0 N)
      (L := P0 N + 2 * lg N + 37) (E := BE E) (by have := P0_ge N; omega)
      (le_BE hE (a := 0) (b := 0) (c := 6) (d := 242) (by have := P0_le h; omega) (by norm_num))
      (fits_Anum h) (rootInput_lt h)
      (le_BE hE (a := 0) (b := 0) (c := 12) (d := 355)
        (by have := P0_le h; have := lgN_le h; omega) (by norm_num))
  have h15 : DetB (prim.mul 18 ((rt N : ℕ) : ℤ)).run (18 * ((rt N : ℕ) : ℤ))
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    prim.detB_mul hX1 h18 hrt
  have hpair2 : ((strip2 (18 * ((rt N : ℕ) : ℤ)) 30).1,
        (((strip2 (18 * ((rt N : ℕ) : ℤ)) 30).2 : ℕ) : ℤ))
      = (((cnum N : ℕ) : ℤ), ((j2 N : ℕ) : ℤ)) := by
    have e1 : ((cnum N : ℕ) : ℤ) = (strip2 (18 * ((rt N : ℕ) : ℤ)) 30).1 := cnum_cast N
    have e2 : ((j2 N : ℕ) : ℤ) = (((strip2 (18 * ((rt N : ℕ) : ℤ)) 30).2 : ℕ) : ℤ) := rfl
    rw [e1, e2]
  have h16 : DetB (prim.reduce2C (18 * ((rt N : ℕ) : ℤ)) 30)
      (((cnum N : ℕ) : ℤ), ((j2 N : ℕ) : ℤ))
      (30 * (3 * (prim.C * BE E ^ 2))) (6 * (BE E + 1) + prim.C * BE E) :=
    (prim.detB_reduce2C (E := BE E) (fits_c0 h) (hlit 30 (by norm_num)) hX2).of_eq hpair2
  have h17 : DetB (prim.pow2C (j2 N)) (((dden N : ℕ) : ℤ))
      (j2 N * (prim.C * BE E ^ 2)) (BE E + 1 + prim.C * BE E) :=
    (prim.detB_pow2C (j2 N) (E := BE E)
      (le_BE hE (a := 0) (b := 0) (c := 0) (d := 32)
        (by have := j2_le N; omega) (by norm_num))).of_eq (dden_cast N).symm
  have h18' : DetB (prim.mul 2 ((cnum N : ℕ) : ℤ)).run (2 * ((cnum N : ℕ) : ℤ))
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    prim.detB_mul hX1 h2z hcn
  have h19 : DetB (prim.divmod (-(2 * ((cnum N : ℕ) : ℤ))) ((dden N : ℕ) : ℤ) hddne).run
      ((-(2 * ((cnum N : ℕ) : ℤ))) / ((dden N : ℕ) : ℤ),
        (-(2 * ((cnum N : ℕ) : ℤ))) % ((dden N : ℕ) : ℤ))
      (prim.C * BE E ^ 2) (prim.C * BE E) :=
    prim.detB_divmod hddne hX1 (by rw [Int.natAbs_neg]; exact fits_c2 h)
      (fitsXc hE (by positivity) (dden_lt_Xc h))
  have h20 : DetB (prim.expCeilC (2 * Plog N + mE N + 8) ((cnum N : ℕ) : ℤ)
        ((dden N : ℕ) : ℤ) (mE N + (2 * Plog N + mE N + 8) + 2))
      (-((-((expSum (WE N) (cnum N) (dden N) (nE N) : ℕ) : ℤ)) / 2 ^ WE N))
      ((2 * WE N + 6 * nE N + 1) * (prim.C * BE E ^ 2)) (15 * (BE E + 1) + prim.C * BE E) :=
    prim.detB_expCeilC (expBound h)
  -- the chain
  have key : DetB (prim.paramBCore N) (BVal N)
      ((3 * lg N + 16 * lnPrec (P0 N) N 1 + 16) * (prim.C * BE E ^ 2) +
      (P0 N * (3 * (prim.C * BE E ^ 2)) +
      (j1 N * (prim.C * BE E ^ 2) +
      ((3 * (P0 N + lg N + 3) + 16 * lnPrec (P0 N) (u1 N) (v1 N) + 16) * (prim.C * BE E ^ 2) +
      ((2 + 2 * P0 N) * (prim.C * BE E ^ 2) +
      ((prim.C * BE E ^ 2) +
      ((prim.C * BE E ^ 2) +
      (60 * (prim.C * BE E ^ 2) +
      ((prim.C * BE E ^ 2) +
      ((prim.C * BE E ^ 2) +
      ((prim.C * BE E ^ 2) +
      ((prim.C * BE E ^ 2) +
      ((prim.C * BE E ^ 2) +
      ((3 * P0 N +
      (P0 N + 2 * lg N + 37) * (3 + 3) + 1) * (prim.C * BE E ^ 2) +
      ((prim.C * BE E ^ 2) +
      (30 * (3 * (prim.C * BE E ^ 2)) +
      (j2 N * (prim.C * BE E ^ 2) +
      ((prim.C * BE E ^ 2) +
      ((prim.C * BE E ^ 2) +
      ((2 * WE N + 6 * nE N + 1) * (prim.C * BE E ^ 2) +
      (0)))))))))))))))))))))
      (max (23 * (BE E + 1) + prim.C * BE E) (Sized.bits (R1 N) +
      (
      max (6 * (BE E + 1) + prim.C * BE E) (Sized.bits ((((u1 N : ℕ) : ℤ), ((j1 N : ℕ) : ℤ))) +
      (
      max (BE E + 1 + prim.C * BE E) (Sized.bits (((v1 N : ℕ) : ℤ)) +
      (
      max (23 * (BE E + 1) + prim.C * BE E) (Sized.bits (R2 N) +
      (
      max (6 * (BE E + 1) + prim.C * BE E) (Sized.bits (L2num N) +
      (
      max (prim.C * BE E) (Sized.bits (L2num N * L2num N) +
      (
      max (prim.C * BE E) (Sized.bits (60 * (L2num N * L2num N)) +
      (
      max (BE E + 1 + prim.C * BE E) (Sized.bits ((2 : ℤ) ^ 60) +
      (
      max (prim.C * BE E) (Sized.bits (40 * (2 : ℤ) ^ 60) +
      (
      max (prim.C * BE E) (Sized.bits (60 * (L2num N * L2num N) + 40 * (2 : ℤ) ^ 60) +
      (
      max (prim.C * BE E) (Sized.bits
        ((-(60 * (L2num N * L2num N) + 40 * (2 : ℤ) ^ 60) / 2 ^ 60,
          -(60 * (L2num N * L2num N) + 40 * (2 : ℤ) ^ 60) % 2 ^ 60)) +
      (
      max (prim.C * BE E) (Sized.bits (R2 N * R2 N) +
      (
      max (prim.C * BE E) (Sized.bits (Anum N) +
      (
      max (11 * (BE E + 1) + prim.C * BE E) (Sized.bits (((rt N : ℕ) : ℤ)) +
      (
      max (prim.C * BE E) (Sized.bits (18 * ((rt N : ℕ) : ℤ)) +
      (
      max (6 * (BE E + 1) + prim.C * BE E) (Sized.bits ((((cnum N : ℕ) : ℤ), ((j2 N : ℕ) : ℤ))) +
      (
      max (BE E + 1 + prim.C * BE E) (Sized.bits (((dden N : ℕ) : ℤ)) +
      (
      max (prim.C * BE E) (Sized.bits (2 * ((cnum N : ℕ) : ℤ)) +
      (
      max (prim.C * BE E) (Sized.bits
        ((-(2 * ((cnum N : ℕ) : ℤ)) / ((dden N : ℕ) : ℤ),
          -(2 * ((cnum N : ℕ) : ℤ)) % ((dden N : ℕ) : ℤ))) +
      (
      max (15 * (BE E + 1) + prim.C * BE E) (Sized.bits
        (-(-((expSum (WE N) (cnum N) (dden N) (nE N) : ℕ) : ℤ) / 2 ^ WE N)) +
      (0))))))))))))))))))))))))))))))))))))))))) := by
    rw [paramBCore]
    refine h1.bind (h2.bind (h3.bind ?_))
    dsimp only
    rw [dif_neg hv1ne]
    refine h4.bind (h5.bind (h6.bind (h7.bind (h8.bind (h9.bind (h10.bind ?_))))))
    rw [dif_neg hp60ne]
    refine h11.bind (h12.bind (h13.bind (h14.bind (h15.bind (h16.bind (h17.bind
      (h18'.bind ?_)))))))
    dsimp only
    rw [dif_neg hddne]
    refine h19.bind ?_
    dsimp only
    rw [pq_Plog N, mq_mE N]
    exact h20.bind (detB_pure _)
  refine (key.mono ?_ ?_).of_eq (BVal_eq h.hN)
  · -- the time: every step is at most `206585 E²` primitive charges of `C·(BE E)²`
    have hcoef : 3 * lg N + 16 * lnPrec (P0 N) N 1 + 16 + 3 * P0 N + j1 N
            + (3 * (P0 N + lg N + 3) + 16 * lnPrec (P0 N) (u1 N) (v1 N) + 16)
            + (2 + 2 * P0 N) + 1 + 1 + 60 + 1 + 1 + 1 + 1 + 1
            + (3 * P0 N + (P0 N + 2 * lg N + 37) * (3 + 3) + 1) + 1 + 90 + j2 N + 1 + 1
            + (2 * WE N + 6 * nE N + 1) ≤ 206585 * E ^ 2 := by
      have h1 := lgN_le h
      have h2 := P0_le h
      have h3 := W1_le h
      have h4 := W2_le h
      have h5 := j1_le N
      have h6 := j2_le N
      have h7 := WE_le h
      have h8 := nE_le h
      have h9 : E ≤ E ^ 2 := by nlinarith
      omega
    rw [show (3 * lg N + 16 * lnPrec (P0 N) N 1 + 16) * (prim.C * BE E ^ 2) +
      (P0 N * (3 * (prim.C * BE E ^ 2)) +
      (j1 N * (prim.C * BE E ^ 2) +
      ((3 * (P0 N + lg N + 3) + 16 * lnPrec (P0 N) (u1 N) (v1 N) + 16) * (prim.C * BE E ^ 2) +
      ((2 + 2 * P0 N) * (prim.C * BE E ^ 2) +
      ((prim.C * BE E ^ 2) +
      ((prim.C * BE E ^ 2) +
      (60 * (prim.C * BE E ^ 2) +
      ((prim.C * BE E ^ 2) +
      ((prim.C * BE E ^ 2) +
      ((prim.C * BE E ^ 2) +
      ((prim.C * BE E ^ 2) +
      ((prim.C * BE E ^ 2) +
      ((3 * P0 N +
      (P0 N + 2 * lg N + 37) * (3 + 3) + 1) * (prim.C * BE E ^ 2) +
      ((prim.C * BE E ^ 2) +
      (30 * (3 * (prim.C * BE E ^ 2)) +
      (j2 N * (prim.C * BE E ^ 2) +
      ((prim.C * BE E ^ 2) +
      ((prim.C * BE E ^ 2) +
      ((2 * WE N + 6 * nE N + 1) * (prim.C * BE E ^ 2) +
      (0))))))))))))))))))))
        = (3 * lg N + 16 * lnPrec (P0 N) N 1 + 16 + 3 * P0 N + j1 N
            + (3 * (P0 N + lg N + 3) + 16 * lnPrec (P0 N) (u1 N) (v1 N) + 16)
            + (2 + 2 * P0 N) + 1 + 1 + 60 + 1 + 1 + 1 + 1 + 1
            + (3 * P0 N + (P0 N + 2 * lg N + 37) * (3 + 3) + 1) + 1 + 90 + j2 N + 1 + 1
            + (2 * WE N + 6 * nE N + 1)) * (prim.C * BE E ^ 2) from by ring]
    refine le_trans (Nat.mul_le_mul_right _ hcoef) ?_
    rw [show BE E ^ 2 = 2 ^ 44 * E ^ 6 from by unfold BE; ring,
      show 206585 * E ^ 2 * (prim.C * (2 ^ 44 * E ^ 6)) = 206585 * 2 ^ 44 * (prim.C * E ^ 8)
        from by ring]
    exact Nat.mul_le_mul_right _ (by norm_num)
  · -- the space: at most 38 held integers of `BE E + 1` cells, plus one step's own space
    have hBE : BE E = 2 ^ 22 * E ^ 3 := rfl
    have hCX : prim.C * BE E = 2 ^ 22 * (prim.C * E ^ 3) := by rw [hBE]; ring
    have hRHS : 2 ^ 32 * ((prim.C + 1) * E ^ 3) = 2 ^ 32 * (prim.C * E ^ 3) + 2 ^ 32 * E ^ 3 := by
      ring
    have hE3 : 1 ≤ E ^ 3 := Nat.one_le_pow _ _ (by omega)
    have b1 := bits_int_le (fits_R1 h)
    have b2 := bits_pair_le hu1 (fits_j1 h)
    have b3 := bits_int_le (fits_v1 h)
    have b4 := bits_int_le (fits_R2 h)
    have b5 := bits_int_le (fits_L2num h)
    have b6 := bits_int_le (fits_L2sq h)
    have b7 := bits_int_le (fits_sq60 h)
    have b8 := bits_int_le (fits_p60 hE)
    have b9 := bits_int_le (fits_c40 hE)
    have b10 := bits_int_le (fits_pnum h)
    have hpn : (0 : ℤ) ≤ 60 * (L2num N * L2num N) + 40 * 2 ^ 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (L2num_nonneg N) (L2num_nonneg N)))
        (by positivity)
    have b11 := bits_pair_le
      (fits_negDiv (p := 60 * (L2num N * L2num N) + 40 * (2 : ℤ) ^ 60) (D := (2 : ℤ) ^ 60)
        hpn (by positivity) (fits_pnum h))
      (fits_negMod (p := 60 * (L2num N * L2num N) + 40 * (2 : ℤ) ^ 60) (D := (2 : ℤ) ^ 60)
        (by positivity) (fits_p60 hE))
    have b12 := bits_int_le (fits_R2sq h)
    have b13 := bits_int_le (fits_Anum h)
    have b14 := bits_int_le hrt
    have b15 := bits_int_le (fits_c0 h)
    have b16 := bits_pair_le hcn (fits_j2 h)
    have b17 := bits_int_le (fits_dden h)
    have b18 := bits_int_le (fits_c2 h)
    have hddz : (0 : ℤ) < ((dden N : ℕ) : ℤ) := by exact_mod_cast hddpos
    have b19 := bits_pair_le
      (fits_negDiv (p := 2 * ((cnum N : ℕ) : ℤ)) (D := ((dden N : ℕ) : ℤ))
        (by positivity) hddz (fits_c2 h))
      (fits_negMod (p := 2 * ((cnum N : ℕ) : ℤ)) (D := ((dden N : ℕ) : ℤ))
        hddz (fits_dden h))
    have b20 := bits_int_le (fits_BVal h)
    omega

end Primitives

end IntegerFactorization
