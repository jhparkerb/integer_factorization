module

public import IntegerFactorization.Sec6.TunedComp

@[expose] public section

/-!
# `tunedC` at the coarse operand bound

`detB_tunedC_coarse` with every bit-bound hypothesis discharged at `E = 2^30 (B+1)²`,
`B = (C+3)·16ℓ²`, `ℓ = lg N` (the descent's unit, `Sec6/DescentCostTree.lean`), from the
parameter facts bundled in `Tuned.Coarse` (proved from `Params.Spec` in
`Sec6/DescentCostNum.lean`).
-/

namespace IntegerFactorization

namespace Tuned

open Primitives FixedPoint EqTtry
open Real

/-! ### Bit-bound utilities -/

theorem natAbs_lt_of_le {x : ℤ} {m E : ℕ} (hx : x.natAbs ≤ 2 ^ m) (h : m < E) :
    x.natAbs < 2 ^ E :=
  lt_of_le_of_lt hx (Nat.pow_lt_pow_right (by norm_num) h)

/-- The numerator `lnDyNum` and precision `lnPrec` at a scale `x ∈ [1, 2^ℓ)`. -/
theorem lnDy_bounds {P ℓ : ℕ} {x : ℚ} (hx1 : 1 ≤ x) (hxN : x.num.toNat / x.den < 2 ^ ℓ) :
    (lnDyNum P x.num.toNat x.den).natAbs ≤ 2 ^ (P + ℓ + 2) ∧
      lnPrec P x.num.toNat x.den ≤ 2 * P + ℓ + 10 := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hnum0 : 0 ≤ x.num := (Rat.num_pos.mpr hxpos).le
  have hv1 : 1 ≤ x.den := Nat.one_le_iff_ne_zero.mpr x.den_nz
  have hden0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hxd : x * (x.den : ℚ) = (x.num : ℚ) := by
    rw [eq_comm, ← div_eq_iff hden0]; exact Rat.num_div_den x
  have hvu : x.den ≤ x.num.toNat := by
    have hdQ : (0 : ℚ) ≤ (x.den : ℚ) := by positivity
    have h1 : (x.den : ℚ) ≤ (x.num : ℚ) :=
      calc (x.den : ℚ) = 1 * x.den := (one_mul _).symm
        _ ≤ x * x.den := mul_le_mul_of_nonneg_right hx1 hdQ
        _ = x.num := hxd
    have h2 : (x.den : ℤ) ≤ x.num := by exact_mod_cast h1
    have hcast := Int.toNat_of_nonneg hnum0
    omega
  have hq : x.num.toNat / x.den ≠ 0 := (Nat.div_pos hvu (by omega)).ne'
  have hlog : log2Floor x.num.toNat x.den < ℓ := Nat.log_lt_of_lt_pow hq hxN
  have hle := lnDyNum_le P hv1 hvu
  have hnn := lnDyNum_nonneg P x.num.toNat x.den
  refine ⟨?_, by unfold lnPrec; omega⟩
  have h1 : (lnDyNum P x.num.toNat x.den).natAbs = (lnDyNum P x.num.toNat x.den).toNat := by
    omega
  have h3 : log2Floor x.num.toNat x.den + 1 ≤ 2 ^ ℓ := by
    have := Nat.lt_two_pow_self (n := ℓ); omega
  have h5 : 2 ^ (P + 1) * 2 ^ ℓ = 2 ^ (P + ℓ + 1) := by rw [← pow_add]; congr 1; omega
  have h7 : 2 ^ (P + ℓ + 2) = 2 * 2 ^ (P + ℓ + 1) := by rw [pow_succ]; ring
  have h6 : 1 ≤ 2 ^ (P + ℓ + 1) := Nat.one_le_two_pow
  have h4 : 2 ^ (P + 1) * (log2Floor x.num.toNat x.den + 1) ≤ 2 ^ (P + ℓ + 1) := by
    rw [← h5]; exact Nat.mul_le_mul_left _ h3
  have h2 : (lnDyNum P x.num.toNat x.den).toNat ≤ 2 ^ (P + 1) *
      (log2Floor x.num.toNat x.den + 1) + 1 := by
    have : (lnDyNum P x.num.toNat x.den) ≤
        ((2 ^ (P + 1) * (log2Floor x.num.toNat x.den + 1) + 1 : ℕ) : ℤ) := by
      push_cast; exact hle
    omega
  omega

/-- `ℓ*` as the integer floor-division `lstarC` evaluates (for `u₀ > 0`). -/
theorem lstarRawVal_eq_ediv (P : Params) (X : ℚ) (yk : ℕ) (hX1 : 1 ≤ X) (hyk1 : 1 ≤ yk)
    (hκ : IsDyadic P.Plog P.κ0h) (u0 : ℤ) (hu0 : 0 < u0) :
    lstarRawVal P X yk u0 =
      (10 * (P.ucap : ℤ) * (4 * u0 * (FixedPoint.lnDyNum P.Plog (yk : ℚ).num.toNat
        (yk : ℚ).den - P.κ0h.num * 2 ^ P.Plog / (P.κ0h.den : ℤ))
        - FixedPoint.lnDyNum P.Plog X.num.toNat X.den)) / (4 * u0 * 2 ^ P.Plog) := by
  have hden : (0 : ℤ) < 4 * u0 * 2 ^ P.Plog := by positivity
  rw [ediv_eq_rat_floor _ _ hden]
  unfold lstarRawVal
  have ha := lnhC_eq P X hX1
  have hb := lnhC_eq P (yk : ℚ) (by exact_mod_cast hyk1)
  have hc := kappa0C_eq P hκ
  have hP0' : (2 : ℚ) ^ P.Plog ≠ 0 := by positivity
  have hu0' : (u0 : ℚ) ≠ 0 := by exact_mod_cast hu0.ne'
  have ha2 := (div_eq_iff hP0').mp ha
  have hb2 := (div_eq_iff hP0').mp hb
  have hc2 := (div_eq_iff hP0').mp hc
  congr 1
  push_cast [ha2, hb2, hc2]
  field_simp

/-- The bit bound of the numerator of `ℓ*`: five factors of at most `2^m` bits give `3m + 7`. -/
theorem natAbs_numE_le {a b u0 c uc : ℤ} {m : ℕ} (ha : a.natAbs ≤ 2 ^ m)
    (hb : b.natAbs ≤ 2 ^ m) (hu : u0.natAbs ≤ 2 ^ m) (hc : c.natAbs ≤ 2 ^ m)
    (huc : uc.natAbs ≤ 2 ^ m) :
    (10 * uc * (4 * u0 * (b - c) - a)).natAbs ≤ 2 ^ (3 * m + 7) := by
  set x := 2 ^ m with hx
  have hx1 : 1 ≤ x := Nat.one_le_two_pow
  have h1 : (b - c).natAbs ≤ 2 * x := by have := Int.natAbs_sub_le b c; omega
  have h2 : (4 * u0 * (b - c)).natAbs ≤ 4 * x * (2 * x) := by
    rw [Int.natAbs_mul, Int.natAbs_mul, show (4 : ℤ).natAbs = 4 from rfl]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) h1
  have h3 : (4 * u0 * (b - c) - a).natAbs ≤ 9 * (x * x) := by
    have := Int.natAbs_sub_le (4 * u0 * (b - c)) a
    nlinarith
  have h4 : (10 * uc * (4 * u0 * (b - c) - a)).natAbs ≤ 10 * x * (9 * (x * x)) := by
    rw [Int.natAbs_mul, Int.natAbs_mul, show (10 : ℤ).natAbs = 10 from rfl]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ huc) h3
  have h5 : x * x * x = 2 ^ (3 * m) := by rw [hx, ← pow_add, ← pow_add]; congr 1; omega
  have h6 : 2 ^ (3 * m + 7) = 128 * 2 ^ (3 * m) := by rw [pow_add]; ring
  nlinarith

/-- The intermediate operands of the charged `lstarC` chain, each in `m + c` bits. -/
theorem natAbs_chain_le {a b u0 c uc : ℤ} {m : ℕ} (ha : a.natAbs ≤ 2 ^ m)
    (hb : b.natAbs ≤ 2 ^ m) (hu : u0.natAbs ≤ 2 ^ m) (hc : c.natAbs ≤ 2 ^ m)
    (huc : uc.natAbs ≤ 2 ^ m) :
    (b - c).natAbs ≤ 2 ^ (m + 1) ∧ (4 * (u0 * (b - c))).natAbs ≤ 2 ^ (2 * m + 3) ∧
    (4 * (u0 * (b - c)) - a).natAbs ≤ 2 ^ (2 * m + 4) ∧ (10 * uc).natAbs ≤ 2 ^ (m + 4) := by
  set x := 2 ^ m with hx
  have hx1 : 1 ≤ x := Nat.one_le_two_pow
  have h1 : (b - c).natAbs ≤ 2 * x := by have := Int.natAbs_sub_le b c; omega
  have h2 : (4 * (u0 * (b - c))).natAbs ≤ 4 * (x * (2 * x)) := by
    rw [Int.natAbs_mul, Int.natAbs_mul, show (4 : ℤ).natAbs = 4 from rfl]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hu h1)
  have h3 : (4 * (u0 * (b - c)) - a).natAbs ≤ 9 * (x * x) := by
    have := Int.natAbs_sub_le (4 * (u0 * (b - c))) a
    nlinarith
  have h4 : (10 * uc).natAbs ≤ 10 * x := by
    rw [Int.natAbs_mul, show (10 : ℤ).natAbs = 10 from rfl]
    exact Nat.mul_le_mul_left _ huc
  have e1 : 2 ^ (m + 1) = 2 * x := by rw [pow_succ]; ring
  have e2 : 2 ^ (2 * m + 3) = 8 * (x * x) := by
    rw [pow_add, two_mul, pow_add]; ring
  have e3 : 2 ^ (2 * m + 4) = 16 * (x * x) := by
    rw [pow_add, two_mul, pow_add]; ring
  have e4 : 2 ^ (m + 4) = 16 * x := by rw [pow_add]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · rw [e2]; nlinarith
  · rw [e3]; nlinarith
  · rw [e4]; omega

/-- Numerator and denominator bounds of a scale `X ∈ [1, N]` with `den ≤ N < 2^ℓ`. -/
theorem scale_facts {X : ℚ} {N ℓ : ℕ} (hX : 1 ≤ X) (hXN : X ≤ N) (hd : X.den ≤ N)
    (hNℓ : N < 2 ^ ℓ) :
    X.num.toNat < 2 ^ (2 * ℓ) ∧ X.den < 2 ^ (2 * ℓ) ∧ X.num.toNat / X.den < 2 ^ ℓ := by
  have hxpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hnum0 : 0 ≤ X.num := (Rat.num_pos.mpr hxpos).le
  have hden0 : (X.den : ℚ) ≠ 0 := by exact_mod_cast X.den_nz
  have hxd : X * (X.den : ℚ) = (X.num : ℚ) := by
    rw [eq_comm, ← div_eq_iff hden0]; exact Rat.num_div_den X
  have hle : X.num.toNat ≤ N * X.den := by
    have h1 : (X.num : ℚ) ≤ (N : ℚ) * X.den := by
      rw [← hxd]; exact mul_le_mul_of_nonneg_right hXN (by positivity)
    have h2 : X.num ≤ ((N * X.den : ℕ) : ℤ) := by push_cast; exact_mod_cast h1
    omega
  have hd1 : 1 ≤ X.den := Nat.one_le_iff_ne_zero.mpr X.den_nz
  have hpow : 2 ^ (2 * ℓ) = 2 ^ ℓ * 2 ^ ℓ := by rw [two_mul, pow_add]
  refine ⟨?_, ?_, ?_⟩
  · calc X.num.toNat ≤ N * X.den := hle
      _ ≤ N * N := Nat.mul_le_mul_left _ hd
      _ < 2 ^ ℓ * 2 ^ ℓ := Nat.mul_lt_mul'' hNℓ hNℓ
      _ = _ := hpow.symm
  · have : N < 2 ^ (2 * ℓ) := by
      calc N < 2 ^ ℓ := hNℓ
        _ ≤ 2 ^ (2 * ℓ) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have : X.num.toNat / X.den ≤ N := Nat.div_le_of_le_mul (by linarith)
    omega

/-- The coarse parameter facts `tunedC` uses, for large `N` (`Params.tunedCoarse`,
`Sec6/DescentCostNum.lean`). -/
structure Coarse (P : Params) (ℓ : ℕ) : Prop where
  hℓ : 1 ≤ ℓ
  hN : P.N < 2 ^ ℓ
  hPlogPos : 1 ≤ P.Plog
  hPlog : P.Plog ≤ ℓ
  hκ : IsDyadic P.Plog P.κ0h
  hκLo : 0 ≤ P.κ0h
  hκHi : P.κ0h ≤ 1
  hucapPos : 0 < P.ucap
  hucap : P.ucap ≤ 5 * ℓ
  hY : ∀ k, P.Y k ≤ P.N
  hLgrid : P.Lgrid ≤ 61 * ℓ ^ 2
  /-- `u₀ ∈ [1, ℓ]` inside the range guard. -/
  hu0 : ∀ (X : ℚ) (k : ℕ), TunedIn P X k → X.den ≤ P.N →
    0 < P.u0raw X k ∧ P.u0raw X k ≤ ℓ
  /-- `ln̂ Y_k > 1/2` once `Y_k ≥ 4`. -/
  hlnY : ∀ k, 4 ≤ P.Y k → (1 : ℚ) / 2 < P.lnh (P.Y k)
  /-- The grid point `y*` is at most `N` when `u₀, ℓ*` pass the output guard. -/
  hyg : ∀ (X : ℚ) (k : ℕ), TunedIn P X k → X.den ≤ P.N →
    TunedOut P (P.u0raw X k) (P.ℓstar X k) → P.ygrid k (P.ℓstar X k).toNat ≤ P.N

/-- The space expression of `detB_tunedC_coarse` is at most `30 (E+1) + C E + sG`. -/
theorem space_aux (E D sG : ℕ) :
    max (max (23 * (E + 1) + D) (E + 1 + max (23 * (E + 1) + D) (8 * (E + 1) + D)))
        (E + 1 +
          max
            (max (23 * (E + 1) + D)
              (E + 1 +
                max (23 * (E + 1) + D)
                  (E + 1 +
                    max (7 * (E + 1) + D)
                      (E + 1 +
                        max
                          (max (23 * (E + 1) + D)
                            (E + 1 + max (23 * (E + 1) + D) (8 * (E + 1) + D)))
                          (12 * (E + 1) + D)))))
            (E + 1 + max sG (E + 1))) ≤ 30 * (E + 1) + D + sG := by
  simp only [max_le_iff]
  omega

/-- The time expression of `detB_tunedC_coarse` is at most `1200 (ℓ+1) Q + tG`. -/
theorem time_aux (ℓ P pX pY Q tG : ℕ) (hP : P ≤ ℓ) (hpX : pX ≤ 3 * ℓ + 10)
    (hpY : pY ≤ 3 * ℓ + 10) :
    (3 * (2 * ℓ) + 16 * pX + 16) * Q +
      ((3 * ℓ + 16 * pY + 16) * Q + ((P - 1) * Q + 3 * Q)) +
        ((3 * (2 * ℓ) + 16 * pX + 16) * Q +
            ((3 * ℓ + 16 * pY + 16) * Q +
              ((P + 3) * Q +
                ((3 * (2 * ℓ) + 16 * pX + 16) * Q +
                    ((3 * ℓ + 16 * pY + 16) * Q + ((P - 1) * Q + 3 * Q)) +
                  (P * Q + 7 * Q)))) +
          tG) ≤ 1200 * (ℓ + 1) * Q + tG := by
  have h1 := Nat.mul_le_mul_right Q (show 3 * (2 * ℓ) + 16 * pX + 16 ≤ 54 * ℓ + 176 by omega)
  have h2 := Nat.mul_le_mul_right Q (show 3 * ℓ + 16 * pY + 16 ≤ 51 * ℓ + 176 by omega)
  have h3 := Nat.mul_le_mul_right Q (show P - 1 ≤ ℓ by omega)
  have h4 := Nat.mul_le_mul_right Q (show P + 3 ≤ ℓ + 3 by omega)
  have h5 := Nat.mul_le_mul_right Q (show P ≤ ℓ by omega)
  have h6 : 0 ≤ ℓ * Q := Nat.zero_le _
  nlinarith [h1, h2, h3, h4, h5, h6]

variable (prim : Primitives) {P : Params} {ℓ : ℕ}

/-- **`tunedC` at the coarse operand bound**, inside the range guard: every bit-bound hypothesis
of `detB_tunedC_coarse` holds at `E = operandE (operandB C ℓ)` with `L_x = 2ℓ`, `L_y = ℓ`; the
`y_{k,ℓ*}` fact `hYg` is the caller's. -/
theorem detB_tunedC_discharge (hC : 1 ≤ prim.C) (h : Coarse P ℓ) {X : ℚ} {k : ℕ}
    (hin : TunedIn P X k) (hXd : X.den ≤ P.N) {tG sG : ℕ}
    (hYg : TunedOut P (P.u0raw X k) (P.ℓstar X k) →
      Comp.DetB (Tuned.ygridC prim P (P.Y k) (P.ℓstar X k).toNat)
        ((P.ygrid k (P.ℓstar X k).toNat : ℕ) : ℤ) tG sG) :
    Comp.DetB (Tuned.tunedC prim P X k (2 * ℓ) ℓ) (P.tuned X k)
      (1200 * (ℓ + 1) * (prim.C * (operandE (operandB prim.C ℓ)) ^ 2) + tG)
      (30 * (operandE (operandB prim.C ℓ) + 1) + prim.C * operandE (operandB prim.C ℓ) + sG) := by
  set E := operandE (operandB prim.C ℓ) with hE
  have hlin : ∀ a b : ℕ, a ≤ 10 ^ 5 → b ≤ 10 ^ 5 → a * ℓ + b < E := fun a b ha hb =>
    linear_lt_operandE hC h.hℓ ha hb
  have hquad : ∀ a b c : ℕ, a ≤ 500 → b ≤ 700 → c ≤ 1500 → a * ℓ ^ 2 + b * ℓ + c < E :=
    fun a b c ha hb hc => quartic_lt_operandE hC h.hℓ ha hb hc
  have hin' := hin
  obtain ⟨hX2, hXN, hk2, hkJ, hY4⟩ := hin
  have hX1 : 1 ≤ X := by linarith
  have hYk1 : 1 ≤ P.Y k := by omega
  have hYx : (1 : ℚ) ≤ (P.Y k : ℚ) := by exact_mod_cast hYk1
  have hYlt : P.Y k < 2 ^ ℓ := lt_of_le_of_lt (h.hY k) h.hN
  have hYn : ((P.Y k : ℕ) : ℚ).num.toNat = P.Y k := by simp
  have hYd : ((P.Y k : ℕ) : ℚ).den = 1 := by simp
  obtain ⟨hnum2, hden2, hdiv⟩ := scale_facts hX1 hXN hXd h.hN
  obtain ⟨hlX1, hlX2⟩ := lnDy_bounds (P := P.Plog) hX1 hdiv
  obtain ⟨hlY1, hlY2⟩ := lnDy_bounds (P := P.Plog) hYx (by rw [hYn, hYd]; simpa using hYlt)
  have hPl := h.hPlog
  have hℓ1 := h.hℓ
  have hℓlt : ℓ < 2 ^ ℓ := Nat.lt_two_pow_self
  -- the common bit count `m = 2ℓ + 3`
  set m := 2 * ℓ + 3 with hm
  have hmE : 3 * m + 7 < E := by have := hlin 6 16 (by norm_num) (by norm_num); omega
  have hm2E : 2 * m + 3 < E := by have := hlin 4 9 (by norm_num) (by norm_num); omega
  have hℓm : ℓ ≤ 2 ^ m := by
    calc ℓ ≤ 2 ^ ℓ := hℓlt.le
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbX : (FixedPoint.lnDyNum P.Plog X.num.toNat X.den).natAbs ≤ 2 ^ m :=
    hlX1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hbY : (FixedPoint.lnDyNum P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den).natAbs
      ≤ 2 ^ m := hlY1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- κ̂₀
  have hκn : P.κ0h.num.natAbs ≤ 2 ^ P.Plog := by
    have := EqTtry.dyadic_num_le h.hκ h.hκLo (r := 1) (by exact_mod_cast h.hκHi)
    simpa using this
  have hκd : P.κ0h.den ≤ 2 ^ P.Plog := EqTtry.dyadic_den_le h.hκ
  have hκm : (P.κ0h.num * 2 ^ P.Plog).natAbs ≤ 2 ^ (2 * P.Plog) := by
    rw [Int.natAbs_mul, Int.natAbs_pow, two_mul, pow_add]
    exact Nat.mul_le_mul hκn (by simp)
  have hcnat : (P.κ0h.num * 2 ^ P.Plog / (P.κ0h.den : ℤ)).natAbs ≤ 2 ^ m :=
    ((Int.natAbs_ediv_le_natAbs _ _).trans hκm).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- `u₀`
  obtain ⟨hu0pos, hu0le⟩ := h.hu0 X k hin' hXd
  have hu0nat : (P.u0raw X k).natAbs ≤ 2 ^ m := by
    have : (P.u0raw X k).natAbs ≤ ℓ := by omega
    exact this.trans hℓm
  have hucnat : ((P.ucap : ℤ)).natAbs ≤ 2 ^ m := by
    have := h.hucap
    rw [Int.natAbs_natCast]
    calc P.ucap ≤ 5 * ℓ := this
      _ ≤ 2 ^ 3 * 2 ^ ℓ := by omega
      _ ≤ 2 ^ m := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlsnat : (P.ℓstar X k).natAbs ≤ 2 ^ (3 * m + 7) := by
    have e := lstarRawVal_eq_ediv P X (P.Y k) hX1 hYk1 h.hκ (P.u0raw X k) hu0pos
    rw [lstarRawVal_eq] at e
    rw [e]
    exact (Int.natAbs_ediv_le_natAbs _ _).trans
      (natAbs_numE_le hbX hbY hu0nat hcnat hucnat)
  -- bit bounds against `2^E`
  have hPE : P.Plog + 2 ≤ E := by have := hlin 1 2 (by norm_num) (by norm_num); omega
  have hE2 : 2 ≤ E := by omega
  have hbigX : (2 * ℓ + 2) * (2 * FixedPoint.lnPrec P.Plog X.num.toNat X.den + 1) < E := by
    have h1 : (2 * ℓ + 2) * (2 * FixedPoint.lnPrec P.Plog X.num.toNat X.den + 1) ≤
        (2 * ℓ + 2) * (6 * ℓ + 21) := Nat.mul_le_mul_left _ (by omega)
    have := hquad 12 54 42 (by norm_num) (by norm_num) (by norm_num)
    calc _ ≤ _ := h1
      _ = 12 * ℓ ^ 2 + 54 * ℓ + 42 := by ring
      _ < E := this
  have hbigY : (ℓ + 2) * (2 * FixedPoint.lnPrec P.Plog ((P.Y k : ℚ)).num.toNat
      ((P.Y k : ℚ)).den + 1) < E := by
    have h1 : (ℓ + 2) * (2 * FixedPoint.lnPrec P.Plog ((P.Y k : ℚ)).num.toNat
        ((P.Y k : ℚ)).den + 1) ≤ (ℓ + 2) * (6 * ℓ + 21) := Nat.mul_le_mul_left _ (by omega)
    have := hquad 6 33 42 (by norm_num) (by norm_num) (by norm_num)
    calc _ ≤ _ := h1
      _ = 6 * ℓ ^ 2 + 33 * ℓ + 42 := by ring
      _ < E := this
  have hlt : ∀ x : ℤ, x.natAbs ≤ 2 ^ m → m < E → x.natAbs < 2 ^ E := fun x hx hmE' =>
    natAbs_lt_of_le hx hmE'
  have hmE' : m < E := by omega
  have hnum : P.κ0h.num.natAbs < 2 ^ E :=
    natAbs_lt_of_le (hκn.trans (Nat.pow_le_pow_right (by norm_num) (by omega) :
      2 ^ P.Plog ≤ 2 ^ m)) hmE'
  have hden : (P.κ0h.den : ℤ).natAbs < 2 ^ E := by
    rw [Int.natAbs_natCast]
    exact natAbs_lt_of_le (m := m) (x := (P.κ0h.den : ℤ))
      (by rw [Int.natAbs_natCast]; exact hκd.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      hmE'
  have hmm : (P.κ0h.num * 2 ^ P.Plog).natAbs < 2 ^ E :=
    natAbs_lt_of_le (hκm.trans (Nat.pow_le_pow_right (by norm_num) (by omega) :
      2 ^ (2 * P.Plog) ≤ 2 ^ m)) hmE'
  have hD : (0 : ℤ) < 4 * (FixedPoint.lnDyNum P.Plog ((P.Y k : ℚ)).num.toNat
      ((P.Y k : ℚ)).den - 2 ^ (P.Plog - 1)) := by
    have hb := lnhC_eq P (P.Y k : ℚ) hYx
    have hl := h.hlnY k hY4
    have hP0 : (0 : ℚ) < 2 ^ P.Plog := by positivity
    have hhalf : (2 : ℚ) ^ (P.Plog - 1) = (2 : ℚ) ^ P.Plog / 2 := by
      rw [eq_div_iff (two_ne_zero), ← pow_succ]; congr 1; have := h.hPlogPos; omega
    have h1 : (2 : ℚ) ^ (P.Plog - 1) <
        ((FixedPoint.lnDyNum P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den : ℤ) : ℚ) := by
      rw [hhalf]
      rw [← hb, lt_div_iff₀ hP0] at hl
      linarith
    have h2 : (2 : ℤ) ^ (P.Plog - 1) <
        FixedPoint.lnDyNum P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den := by
      exact_mod_cast h1
    omega
  have haE : (FixedPoint.lnDyNum P.Plog X.num.toNat X.den).natAbs < 2 ^ E := hlt _ hbX hmE'
  have hbE : (FixedPoint.lnDyNum P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den).natAbs
      < 2 ^ E := hlt _ hbY hmE'
  have hbhE : (FixedPoint.lnDyNum P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den
      - 2 ^ (P.Plog - 1)).natAbs < 2 ^ E := by
    refine natAbs_lt_of_le (m := m + 1) ?_ (by omega)
    have h1 := Int.natAbs_sub_le (FixedPoint.lnDyNum P.Plog ((P.Y k : ℚ)).num.toNat
      ((P.Y k : ℚ)).den) ((2 : ℤ) ^ (P.Plog - 1))
    have h2 : ((2 : ℤ) ^ (P.Plog - 1)).natAbs ≤ 2 ^ m := by
      rw [Int.natAbs_pow]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    omega
  have hdivE : (4 * (FixedPoint.lnDyNum P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den
      - 2 ^ (P.Plog - 1))).natAbs < 2 ^ E := by
    refine natAbs_lt_of_le (m := m + 3) ?_ (by omega)
    rw [Int.natAbs_mul, show (4 : ℤ).natAbs = 4 from rfl]
    have h1 := Int.natAbs_sub_le (FixedPoint.lnDyNum P.Plog ((P.Y k : ℚ)).num.toNat
      ((P.Y k : ℚ)).den) ((2 : ℤ) ^ (P.Plog - 1))
    have h2 : ((2 : ℤ) ^ (P.Plog - 1)).natAbs ≤ 2 ^ m := by
      rw [Int.natAbs_pow]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : (2 : ℕ) ^ (m + 3) = 8 * 2 ^ m := by rw [pow_add]; ring
    linarith
  have hnumE : (10 * (P.ucap : ℤ) * (4 * (P.u0raw X k *
      (FixedPoint.lnDyNum P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den
        - P.κ0h.num * 2 ^ P.Plog / (P.κ0h.den : ℤ)))
      - FixedPoint.lnDyNum P.Plog X.num.toNat X.den)).natAbs < 2 ^ E := by
    have := natAbs_numE_le hbX hbY hu0nat hcnat hucnat
    rw [← mul_assoc 4 (P.u0raw X k)]
    exact natAbs_lt_of_le this hmE
  obtain ⟨hch1, hch2, hch3, hch4⟩ := natAbs_chain_le hbX hbY hu0nat hcnat hucnat
  have hbcE := natAbs_lt_of_le hch1 (show m + 1 < E by omega)
  have h4pE := natAbs_lt_of_le hch2 (show 2 * m + 3 < E by omega)
  have hqE := natAbs_lt_of_le hch3 (show 2 * m + 4 < E by
    have := hlin 4 10 (by norm_num) (by norm_num); omega)
  have h10E := natAbs_lt_of_le hch4 (show m + 4 < E by omega)
  have hdenE : (4 * (P.u0raw X k * 2 ^ P.Plog)).natAbs < 2 ^ E := by
    refine natAbs_lt_of_le (m := 2 * m + 2) ?_ (by omega)
    rw [Int.natAbs_mul, Int.natAbs_mul, show (4 : ℤ).natAbs = 4 from rfl, Int.natAbs_pow]
    have h2 : 2 ^ P.Plog ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : (2 : ℕ) ^ (2 * m + 2) = 4 * (2 ^ m * 2 ^ m) := by
      rw [pow_add, two_mul, pow_add]; ring
    have h4 : (P.u0raw X k).natAbs * (2 : ℤ).natAbs ^ P.Plog ≤ 2 ^ m * 2 ^ m :=
      Nat.mul_le_mul hu0nat h2
    rw [h3]; exact Nat.mul_le_mul_left _ h4
  have hcE : (P.κ0h.num * 2 ^ P.Plog / (P.κ0h.den : ℤ)).natAbs < 2 ^ E :=
    natAbs_lt_of_le hcnat hmE'
  have hu0out : (P.u0raw X k).natAbs < 2 ^ E := natAbs_lt_of_le hu0nat hmE'
  have hlsout : (P.ℓstar X k).natAbs < 2 ^ E := natAbs_lt_of_le hlsnat hmE
  have hygout : TunedOut P (P.u0raw X k) (P.ℓstar X k) →
      ((P.ygrid k (P.ℓstar X k).toNat : ℕ) : ℤ).natAbs < 2 ^ E := fun hg => by
    rw [Int.natAbs_natCast]
    refine lt_of_le_of_lt (h.hyg X k hin' hXd hg) (lt_trans h.hN ?_)
    have := hlin 1 0 (by norm_num) (by norm_num)
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hdet := detB_tunedC_coarse prim P (X := X) (k := k) (Lx := 2 * ℓ) (Ly := ℓ) (E := E)
    (kX := 2 * ℓ) (kY := ℓ) hin' hX1 hYk1 h.hPlogPos hE2 hPE h.hκ hu0pos hnum2 hnum2 hden2
    (by have := hlin 2 2 (by norm_num) (by norm_num); omega) hbigX
    (by rw [hYn]; exact hYlt) (by rw [hYn]; exact hYlt)
    (by rw [hYd]; exact Nat.one_lt_two_pow (by omega))
    (by have := hlin 1 2 (by norm_num) (by norm_num); omega) hbigY hnum hden hmm hD haE hbE
    hbhE hdivE rfl rfl rfl hnumE hdenE hcE hbcE h4pE hqE h10E hYg hu0out hlsout hygout
  have hpX : FixedPoint.lnPrec P.Plog X.num.toNat X.den ≤ 3 * ℓ + 10 := by omega
  have hpY : FixedPoint.lnPrec P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den ≤ 3 * ℓ + 10 := by
    omega
  refine hdet.mono ?_ ?_
  · exact time_aux ℓ P.Plog _ _ (prim.C * E ^ 2) tG hPl hpX hpY
  · have := space_aux E (prim.C * E) sG
    omega

/-- Every cubic bit count `a ℓ³ + b ℓ² + c ℓ + d` with small coefficients is below `E`. -/
theorem cubic_lt_operandE {C ℓ : ℕ} (hC : 1 ≤ C) (hℓ : 1 ≤ ℓ) {a b c d : ℕ}
    (ha : a ≤ 10 ^ 6) (hb : b ≤ 10 ^ 6) (hc : c ≤ 10 ^ 6) (hd : d ≤ 10 ^ 6) :
    a * ℓ ^ 3 + b * ℓ ^ 2 + c * ℓ + d < operandE (operandB C ℓ) := by
  have h1 : ℓ ≤ ℓ ^ 4 := by simpa using (Nat.pow_le_pow_right hℓ (by norm_num : 1 ≤ 4))
  have h2 : ℓ ^ 2 ≤ ℓ ^ 4 := by simpa using (Nat.pow_le_pow_right hℓ (by norm_num : 2 ≤ 4))
  have h3 : ℓ ^ 3 ≤ ℓ ^ 4 := by simpa using (Nat.pow_le_pow_right hℓ (by norm_num : 3 ≤ 4))
  have h0 : 1 ≤ ℓ ^ 4 := Nat.one_le_pow _ _ hℓ
  have h4 : a * ℓ ^ 3 + b * ℓ ^ 2 + c * ℓ + d ≤ (a + b + c + d) * ℓ ^ 4 := by
    nlinarith [Nat.mul_le_mul_left a h3, Nat.mul_le_mul_left b h2, Nat.mul_le_mul_left c h1,
      Nat.mul_le_mul_left d h0]
  have h5 : (a + b + c + d) * ℓ ^ 4 < 2 ^ 42 * ℓ ^ 4 :=
    Nat.mul_lt_mul_of_pos_right (by norm_num at *; omega) (pow_pos (by omega) 4)
  exact h4.trans_lt (h5.trans_le (operandE_ge hC))

/-- The series length of `ygridC` is at most the grid index (`u_cap ≥ 1`). -/
theorem expM_ygT_le {ℓ' : ℕ} (hucapPos : 0 < P.ucap) : expM (ygT P ℓ') ≤ ℓ' := by
  unfold expM
  apply Nat.ceil_le.2
  have hu : (1 : ℚ) ≤ P.ucap := by exact_mod_cast hucapPos
  have hl : (0 : ℚ) ≤ ℓ' := by positivity
  have : |ygT P ℓ'| = (ℓ' : ℚ) / (10 * P.ucap) := by
    unfold ygT; rw [abs_neg, abs_of_nonneg (by positivity)]
  rw [this, mul_div_assoc', div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left hu hl
  linarith

/-- The time coefficient of `ygridC` at a grid index `ℓ' ≤ L_grid` is at most `1000 ℓ²`. -/
theorem ygrid_coeff_le (h : Coarse P ℓ) {ℓ' : ℕ} (hℓ' : ℓ' ≤ P.Lgrid) :
    2 * expW P.Plog (ygT P ℓ') + 6 * (expM (ygT P ℓ') + expW P.Plog (ygT P ℓ') + 2) + 3
      ≤ 1000 * ℓ ^ 2 := by
  have hM : expM (ygT P ℓ') ≤ ℓ' := expM_ygT_le h.hucapPos
  have hLg : ℓ' ≤ 61 * ℓ ^ 2 := hℓ'.trans h.hLgrid
  have hPl := h.hPlog
  have hℓ1 := h.hℓ
  have : ℓ ≤ ℓ ^ 2 := by nlinarith
  have : 1 ≤ ℓ ^ 2 := Nat.one_le_pow _ _ hℓ1
  unfold expW
  omega

/-- The scaling series of `ygridC` fits in `E` bits for every grid index `ℓ' ≤ L_grid`. -/
theorem ygrid_scale (hC : 1 ≤ prim.C) (h : Coarse P ℓ) {yk ℓ' : ℕ} (hyk : yk ≤ P.N)
    (hℓ' : ℓ' ≤ P.Lgrid) :
    ScaleBound (expW P.Plog (ygT P ℓ')) (-(ygT P ℓ')).num.toNat (-(ygT P ℓ')).den
      (expM (ygT P ℓ') + expW P.Plog (ygT P ℓ') + 2) (operandE (operandB prim.C ℓ))
      (max 1 yk) 1 := by
  set E := operandE (operandB prim.C ℓ) with hE
  have hlin : ∀ a b : ℕ, a ≤ 10 ^ 5 → b ≤ 10 ^ 5 → a * ℓ + b < E := fun a b ha hb =>
    linear_lt_operandE hC h.hℓ ha hb
  have hquad : ∀ a b c : ℕ, a ≤ 500 → b ≤ 700 → c ≤ 1500 → a * ℓ ^ 2 + b * ℓ + c < E :=
    fun a b c ha hb hc => quartic_lt_operandE hC h.hℓ ha hb hc
  have hcub : ∀ a b c d : ℕ, a ≤ 10 ^ 6 → b ≤ 10 ^ 6 → c ≤ 10 ^ 6 → d ≤ 10 ^ 6 →
      a * ℓ ^ 3 + b * ℓ ^ 2 + c * ℓ + d < E := fun a b c d ha hb hc hd =>
    cubic_lt_operandE hC h.hℓ ha hb hc hd
  have hℓ1 := h.hℓ
  have hPl := h.hPlog
  have hucapPos := h.hucapPos
  have hℓlt : ℓ < 2 ^ ℓ := Nat.lt_two_pow_self
  have hℓ2 : ℓ ^ 2 < 2 ^ (2 * ℓ) := by
    rw [two_mul, pow_add, sq]; exact Nat.mul_lt_mul'' hℓlt hℓlt
  have hLg : ℓ' ≤ 61 * ℓ ^ 2 := hℓ'.trans h.hLgrid
  -- the exponent `r = ℓ'/(10 u_cap)`
  have hneg : -(ygT P ℓ') = Rat.divInt (ℓ' : ℤ) ((10 * P.ucap : ℕ) : ℤ) := by
    unfold ygT; rw [neg_neg, Rat.divInt_eq_div]; push_cast; ring
  have hb0 : ((10 * P.ucap : ℕ) : ℤ) ≠ 0 := by positivity
  have hnum : (-(ygT P ℓ')).num.toNat ≤ ℓ' := by
    rcases Nat.eq_zero_or_pos ℓ' with h0 | h0
    · subst h0; rw [hneg]; simp
    · have hd := Rat.num_dvd (ℓ' : ℤ) hb0
      rw [← hneg] at hd
      have := Int.le_of_dvd (by exact_mod_cast h0) hd
      omega
  have hden : (-(ygT P ℓ')).den ≤ 10 * P.ucap := by
    have hd := Rat.den_dvd (ℓ' : ℤ) ((10 * P.ucap : ℕ) : ℤ)
    rw [← hneg] at hd
    exact_mod_cast Int.le_of_dvd (by positivity) hd
  have hden1 : 1 ≤ (-(ygT P ℓ')).den := Nat.one_le_iff_ne_zero.mpr (-(ygT P ℓ')).den_nz
  have hM : expM (ygT P ℓ') ≤ ℓ' := expM_ygT_le h.hucapPos
  have hW : expW P.Plog (ygT P ℓ') ≤ 2 * ℓ + 61 * ℓ ^ 2 + 8 := by
    unfold expW; omega
  have hn : expM (ygT P ℓ') + expW P.Plog (ygT P ℓ') + 2 ≤ 140 * ℓ ^ 2 := by
    have : ℓ ≤ ℓ ^ 2 := by nlinarith
    omega
  have hn1 : 140 * ℓ ^ 2 + 1 ≤ 2 ^ (2 * ℓ + 8) := by
    have : 2 ^ (2 * ℓ + 8) = 256 * 2 ^ (2 * ℓ) := by rw [pow_add]; ring
    have : 1 ≤ ℓ ^ 2 := Nat.one_le_pow _ _ hℓ1
    omega
  have hn1' : expM (ygT P ℓ') + expW P.Plog (ygT P ℓ') + 2 + 1 ≤ 2 ^ (2 * ℓ + 8) := by
    omega
  have hc : (-(ygT P ℓ')).num.toNat + 1 ≤ 2 ^ (2 * ℓ + 6) := by
    have : 2 ^ (2 * ℓ + 6) = 64 * 2 ^ (2 * ℓ) := by rw [pow_add]; ring
    omega
  have hd : (-(ygT P ℓ')).den + 1 ≤ 2 ^ (ℓ + 6) := by
    have : 2 ^ (ℓ + 6) = 64 * 2 ^ ℓ := by rw [pow_add]; ring
    have := h.hucap
    omega
  have han : max 1 yk + 1 ≤ 2 ^ (ℓ + 1) := by
    have : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
    have := h.hN
    have : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    omega
  have hWl := hquad 61 2 10 (by norm_num) (by norm_num) (by norm_num)
  have e1 : (2 * ℓ + 6) * (140 * ℓ ^ 2) = 280 * ℓ ^ 3 + 840 * ℓ ^ 2 := by ring
  have e2 : (ℓ + 6) * (140 * ℓ ^ 2) = 140 * ℓ ^ 3 + 840 * ℓ ^ 2 := by ring
  have e3 : (2 * ℓ + 8) * (140 * ℓ ^ 2) = 280 * ℓ ^ 3 + 1120 * ℓ ^ 2 := by ring
  have hn2 : expW P.Plog (ygT P ℓ') + (2 * ℓ + 6) * (140 * ℓ ^ 2) + (2 * ℓ + 8) + (ℓ + 2) < E := by
    have := hcub 280 901 5 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  have hn3 : (ℓ + 6) * (140 * ℓ ^ 2) + (2 * ℓ + 8) * (140 * ℓ ^ 2) + (2 * ℓ + 8) < E := by
    have := hcub 420 1960 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    omega
  have hE1 := hlin 2 6 (by norm_num) (by norm_num)
  refine scaleBound_gen (kc := 2 * ℓ + 6) (kd := ℓ + 6) (kn := 2 * ℓ + 8) (ka := ℓ + 1)
    (kad := 1) (nB := 140 * ℓ ^ 2) hden1 (by omega) le_rfl (by omega) hc hd hn hn1' han
    (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega) hn3 ?_ ?_
  · omega
  · omega

/-- **`tunedC` at the coarse operand bound** `E = operandE (operandB C ℓ)`: for every scale
`X` with denominator at most `N`, `tunedC` (at `L_x = 2ℓ`, `L_y = ℓ`) returns `Params.tuned X k` in
time `2300 (ℓ+1)² · C E²` and space `42 (E+1) + 2 C E`. -/
theorem detB_tunedC_ctx (hC : 1 ≤ prim.C) (h : Coarse P ℓ) (X : ℚ) (k : ℕ)
    (hXd : X.den ≤ P.N) :
    Comp.DetB (Tuned.tunedC prim P X k (2 * ℓ) ℓ) (P.tuned X k)
      (2300 * (ℓ + 1) ^ 2 * (prim.C * (operandE (operandB prim.C ℓ)) ^ 2))
      (42 * (operandE (operandB prim.C ℓ) + 1) + 2 * (prim.C * operandE (operandB prim.C ℓ))) := by
  set E := operandE (operandB prim.C ℓ) with hE
  by_cases hin : TunedIn P X k
  · -- the grid fact, for the `ℓ*` of the output guard
    obtain ⟨tG, sG, hYg, htG, hsG⟩ : ∃ tG sG : ℕ,
        (TunedOut P (P.u0raw X k) (P.ℓstar X k) →
          Comp.DetB (Tuned.ygridC prim P (P.Y k) (P.ℓstar X k).toNat)
            ((P.ygrid k (P.ℓstar X k).toNat : ℕ) : ℤ) tG sG) ∧
        tG ≤ 1000 * ℓ ^ 2 * (prim.C * E ^ 2) ∧ sG ≤ 12 * (E + 1) + prim.C * E := by
      by_cases hg : TunedOut P (P.u0raw X k) (P.ℓstar X k)
      · have hℓ' : (P.ℓstar X k).toNat ≤ P.Lgrid := Int.toNat_le.2 (by exact_mod_cast hg.2.2)
        have hsc := ygrid_scale prim hC h (yk := P.Y k) (h.hY k) hℓ'
        have hd : Comp.DetB (Tuned.ygridC prim P (P.Y k) (P.ℓstar X k).toNat)
            ((ygridVal P (P.Y k) (P.ℓstar X k).toNat : ℕ) : ℤ)
            ((2 * expW P.Plog (ygT P (P.ℓstar X k).toNat) + 6 * (expM (ygT P (P.ℓstar X k).toNat)
              + expW P.Plog (ygT P (P.ℓstar X k).toNat) + 2) + 3) * (prim.C * E ^ 2))
            (12 * (E + 1) + prim.C * E) := by
          rcases Nat.eq_zero_or_pos (P.ℓstar X k).toNat with h0 | h0
          · rw [h0] at hsc ⊢
            exact detB_ygridC_zero prim P hsc
          · exact detB_ygridC prim P h0 h.hucapPos hsc
        exact ⟨_, _, fun _ => hd.of_eq (by rw [ygridVal_eq]),
          Nat.mul_le_mul_right _ (ygrid_coeff_le h hℓ'), le_rfl⟩
      · exact ⟨0, 0, fun hg' => absurd hg' hg, Nat.zero_le _, Nat.zero_le _⟩
    have hmain := detB_tunedC_discharge prim hC h hin hXd hYg
    rw [← hE] at hmain
    refine hmain.mono ?_ ?_
    · have h1 : 1200 * (ℓ + 1) + 1000 * ℓ ^ 2 ≤ 2300 * (ℓ + 1) ^ 2 := by nlinarith
      have h2 := Nat.mul_le_mul_right (prim.C * E ^ 2) h1
      nlinarith [h2]
    · omega
  · unfold tunedC
    rw [ite_eq_right hin, tuned_eq, ite_eq_right hin]
    exact (Comp.detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)

/-- The time of `tunedC` in units `V`: `2^74 (ℓ+1)² (B+1)²` for `B = (C+3)·16ℓ²`. -/
noncomputable def unitTime (C ℓ : ℕ) : ℕ :=
  2 ^ 74 * (ℓ + 1) ^ 2 * ((C + 3) * (16 * ℓ ^ 2) + 1) ^ 2

/-- The space of `tunedC` in units `V`: `100·E` for `E = 2^30 (B+1)²`, `B = (C+3)·16ℓ²`. -/
noncomputable def unitSpace (C ℓ : ℕ) : ℕ :=
  100 * operandE (operandB C ℓ)

end Tuned

end IntegerFactorization
