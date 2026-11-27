import IntegerFactorization.ParamsComp.Prim
import IntegerFactorization.Params.Exists

/-!
# Lemma 2.8(0): the ideal parameter record

`idealParams N` is the record that the programs of `ParamsComp.lean` compute: the same three stages
as `Params.stage3` (Params/Exists.lean), but with the exact reals replaced by the fixed-point
integer functions of `ParamsComp/Prim.lean`. `idealParams_spec` shows `(idealParams N).Spec`.
-/

namespace IntegerFactorization.ParamsComp

open Real

/-- `⌊r^{1/3}⌋`. -/
def icbrt (n : ℕ) : ℕ := Nat.findGreatest (fun r => r ^ 3 ≤ n) n

/-- `2^64 ln N`. -/
def Lfx (N : ℕ) : ℕ := (lnA 64 N 1).toNat

/-- `2^64 ln ln N`. -/
def LLfx (N : ℕ) : ℕ := (lnA 64 (Lfx N) (2 ^ 64)).toNat

/-- Round a scale-`2^64` integer down to `2^{-30} ℤ`. -/
def r30 (X : ℕ) : ℚ := ((X / 2 ^ 34 : ℕ) : ℚ) / 2 ^ 30

/-- Stage 1 (scalars and `ln̂`), cf. `Params.stage1`. -/
def stage1 (N : ℕ) : Params :=
  let X := Lfx N
  let Y := LLfx N
  let L1h := r30 X
  let L2h := r30 Y
  let Λ13h := r30 (icbrt (X * Y ^ 2))
  let Λ23h := r30 (icbrt (X ^ 2 * Y))
  let Plog : ℕ := ⌈60 * L2h ^ 2 + 40⌉₊
  let L1qh : ℚ := (Nat.sqrt (Nat.sqrt ((X / 2 ^ 34) * 2 ^ 90)) : ℚ) / 2 ^ 30
  { N := N, L1h := L1h, L2h := L2h, Λ13h := Λ13h, Λ23h := Λ23h,
    Υh := r30 (icbrt (X * 2 ^ 192 / Y))
    L1qh := L1qh
    κ0h := (lnA (Plog - 1) 2 1 : ℚ) / 2 ^ Plog
    lnh := fun x => (lnA Plog x.num.natAbs x.den : ℚ) / 2 ^ Plog
    B := mulExpQ Plog 1 (18 * Λ13h)
    G := mulExpQ Plog 1 (3 * Λ23h)
    Mpre := mulExpQ Plog 1 (8 * Λ23h)
    Kξ := mulExpQ Plog 1 (30 * L2h ^ 2)
    Wcut := 0, Yfun := fun _ => 0, ygrid := fun _ _ => 0, Efun := fun _ => 0
    Sskew := mulExpQ Plog 1 (Λ13h / 2)
    Mbins := mulExpQ Plog 1 (19 / 100 * Λ13h)
    Mwed := mulExpQ Plog 1 (45 * L2h ^ 2)
    H0 := mulExpQ Plog 1 (21 / 5 * Λ13h)
    K0 := mulExpQ Plog 1 (160 * L2h ^ 2)
    Egcd := mulExpQ Plog 1 L1qh
    Kch := mulExpQ Plog 1 (8 / 15 * Λ13h) }

/-- The rational `√q / 8` to `2^{-(P+10)}` relative accuracy, from below. -/
def sqrtEight (P q : ℕ) : ℚ := (Nat.sqrt (q * 4 ^ (P + 10)) : ℚ) / (8 * 2 ^ (P + 10))

/-- Stage 2 (`Yfun`, `W_cut`, `E_q`), cf. `Params.stage2`. -/
noncomputable def stage2 (N : ℕ) : Params :=
  let P := stage1 N
  { P with
    Yfun := fun j => mulExpQ P.Plog 1 ((3 / 4 : ℚ) ^ j * P.ℓQ)
    Wcut := mulExpQ P.Plog (P.W : ℚ) (-P.Λ23h)
    Efun := fun q => 8 * mulExpQ (P.Plog + 2) (sqrtEight P.Plog q) (2 * P.Λ13h) }

/-- Stage 3 (the grid), cf. `Params.stage3`. -/
noncomputable def idealParams (N : ℕ) : Params :=
  let P := stage2 N
  { P with ygrid := fun k ℓ => mulExpQ P.Plog (P.Y k : ℚ) (-(ℓ : ℚ) / (10 * P.ucap)) }

/-! ### Window lemmas from `mulExpQ_mem` -/

theorem mulExpQ_one_mem (P : ℕ) (x : ℚ) : (mulExpQ P 1 x : ℝ) ∈ expWin P (x : ℝ) := by
  have := mulExpQ_mem P (c := 1) one_pos x
  simpa using this

theorem mulExpQ_nat_mem (P m : ℕ) (x : ℚ) (hx : x ≤ 0) :
    (mulExpQ P (m : ℚ) x : ℝ) ∈ expWin P (log (m : ℝ) + (x : ℝ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : mulExpQ P ((0 : ℕ) : ℚ) x = 0 := by
      unfold mulExpQ; simpa using mulExpFx_zero P _ _ _ _
    rw [h0]
    have hx' : (x : ℝ) ≤ 0 := by exact_mod_cast hx
    have he : exp (x : ℝ) ≤ 1 := exp_le_one_iff.2 hx'
    have hη : (2 : ℝ)⁻¹ ^ P ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpos := exp_pos (x : ℝ)
    have hη0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ P := by positivity
    simp only [Nat.cast_zero, Real.log_zero, zero_add]
    constructor <;> push_cast <;> nlinarith
  · have := mulExpQ_mem P (c := (m : ℚ)) (by exact_mod_cast hm) x
    simpa using this

/-- `E_q`: the `√q` is replaced by `sqrtEight`. -/
theorem E_mem (P q : ℕ) (hq : 0 < q) (x : ℚ) :
    (mulExpQ (P + 2) (sqrtEight P q) x : ℝ) ∈ expWin P (log (sqrt q / 8) + (x : ℝ)) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hw1 : (1 : ℝ) ≤ sqrt q := by simpa using Real.sqrt_le_sqrt hq1
  have h2k : (0 : ℝ) < 2 ^ (P + 10) := by positivity
  have hsq : sqrt ((q * 4 ^ (P + 10) : ℕ) : ℝ) = sqrt q * 2 ^ (P + 10) := by
    have : ((q * 4 ^ (P + 10) : ℕ) : ℝ) = q * (2 ^ (P + 10)) ^ 2 := by
      push_cast; rw [← pow_mul, mul_comm (P + 10) 2, pow_mul]; norm_num
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq h2k.le]
  have hs1 := Real.nat_sqrt_le_real_sqrt (a := q * 4 ^ (P + 10))
  have hs2 := Real.real_sqrt_lt_nat_sqrt_succ (a := q * 4 ^ (P + 10))
  rw [hsq] at hs1 hs2
  set s : ℝ := ((Nat.sqrt (q * 4 ^ (P + 10)) : ℕ) : ℝ) with hs
  have hcq : ((sqrtEight P q : ℚ) : ℝ) = s / (8 * 2 ^ (P + 10)) := by
    unfold sqrtEight; push_cast; rfl
  have hcpos : (0 : ℝ) < s / (8 * 2 ^ (P + 10)) := by
    have : (0 : ℝ) < s := by
      have : 0 < Nat.sqrt (q * 4 ^ (P + 10)) :=
        Nat.sqrt_pos.2 (Nat.mul_pos hq (by positivity))
      rw [hs]; exact_mod_cast this
    positivity
  have hcQ : (0 : ℚ) < sqrtEight P q := by
    have : (0 : ℝ) < ((sqrtEight P q : ℚ) : ℝ) := by rw [hcq]; exact hcpos
    exact_mod_cast this
  have hm := mulExpQ_mem (P + 2) hcQ x
  set c : ℝ := s / (8 * 2 ^ (P + 10)) with hc
  have hmem := hm
  rw [hcq] at hmem
  have hup : c ≤ sqrt q / 8 := by
    rw [hc, div_le_iff₀ (by positivity)]; nlinarith
  have hlo : sqrt q / 8 * (1 - (2 : ℝ)⁻¹ ^ (P + 10)) ≤ c := by
    rw [hc, le_div_iff₀ (by positivity)]
    have : (2 : ℝ)⁻¹ ^ (P + 10) * 2 ^ (P + 10) = 1 := by
      rw [← mul_pow]; norm_num
    have e : sqrt q / 8 * (1 - (2 : ℝ)⁻¹ ^ (P + 10)) * (8 * 2 ^ (P + 10)) =
        sqrt q * 2 ^ (P + 10) - sqrt q * ((2 : ℝ)⁻¹ ^ (P + 10) * 2 ^ (P + 10)) := by ring
    rw [e, this]; linarith
  have hηe : (2 : ℝ)⁻¹ ^ (P + 2) + (2 : ℝ)⁻¹ ^ (P + 10) ≤ (2 : ℝ)⁻¹ ^ P := by
    have h1 : (2 : ℝ)⁻¹ ^ (P + 2) = (2 : ℝ)⁻¹ ^ P / 4 := by rw [pow_add]; norm_num; ring
    have h2 : (2 : ℝ)⁻¹ ^ (P + 10) ≤ (2 : ℝ)⁻¹ ^ P / 4 := by
      rw [pow_add]
      have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ P := by positivity
      nlinarith [this]
    have h0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ P := by positivity
    linarith
  have hex := exp_pos (x : ℝ)
  have hlogc : exp (log c + (x : ℝ)) = c * exp x := by
    rw [exp_add, exp_log (by simpa [hc] using hcpos)]
  have hV : exp (log (sqrt q / 8) + (x : ℝ)) = sqrt q / 8 * exp x := by
    rw [exp_add, exp_log (by positivity)]
  simp only [expWin, Set.mem_Icc] at hmem ⊢
  rw [hlogc] at hmem
  rw [hV]
  have η0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ P := by positivity
  have η1 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (P + 2) := by positivity
  have η2 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (P + 10) := by positivity
  have η3 : (2 : ℝ)⁻¹ ^ (P + 10) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have η4 : (2 : ℝ)⁻¹ ^ (P + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨hl, hu⟩ := hmem
  set F : ℝ := ((mulExpQ (P + 2) (sqrtEight P q) x : ℕ) : ℝ) with hF
  set V : ℝ := sqrt q / 8 * exp x with hVdef
  have hV0 : 0 < V := by positivity
  have hcv : c * exp x ≤ V := by rw [hVdef]; exact mul_le_mul_of_nonneg_right hup hex.le
  have hcv2 : V * (1 - (2 : ℝ)⁻¹ ^ (P + 10)) ≤ c * exp x := by
    rw [hVdef]
    calc sqrt q / 8 * exp x * (1 - (2 : ℝ)⁻¹ ^ (P + 10))
        = (sqrt q / 8 * (1 - (2 : ℝ)⁻¹ ^ (P + 10))) * exp x := by ring
      _ ≤ c * exp x := mul_le_mul_of_nonneg_right hlo hex.le
  constructor
  · nlinarith [mul_nonneg η1 (sub_nonneg.2 hcv), mul_nonneg η1 η2, mul_nonneg hV0.le η1,
      mul_nonneg hV0.le η2, mul_nonneg η1 hV0.le]
  · nlinarith [mul_nonneg η1 (sub_nonneg.2 hcv), mul_nonneg hV0.le η0, mul_nonneg hV0.le η1]

/-! ### Error bounds of the scalars (real analysis) -/

section scalars

variable {N : ℕ} (hN : Nalg < N)

include hN in
theorem Lfx_err : |(Lfx N : ℝ) / 2 ^ 64 - log N| ≤ (2 : ℝ)⁻¹ ^ 64 := by
  sorry

include hN in
theorem LLfx_err : |(LLfx N : ℝ) / 2 ^ 64 - log (log N)| ≤ 2 * (2 : ℝ)⁻¹ ^ 64 := by
  sorry

include hN in
theorem Λ13_err : |((r30 (icbrt (Lfx N * LLfx N ^ 2)) : ℚ) : ℝ) - Lambda13 N| ≤ 2⁻¹ ^ 20 := by
  sorry

include hN in
theorem Λ23_err : |((r30 (icbrt (Lfx N ^ 2 * LLfx N)) : ℚ) : ℝ) - Lambda23 N| ≤ 2⁻¹ ^ 20 := by
  sorry

include hN in
theorem Υ_err : |((r30 (icbrt (Lfx N * 2 ^ 192 / LLfx N)) : ℚ) : ℝ) - Ups N| ≤ 2⁻¹ ^ 20 := by
  sorry

include hN in
theorem L1q_err :
    |((Nat.sqrt (Nat.sqrt ((Lfx N / 2 ^ 34) * 2 ^ 90)) : ℚ) / 2 ^ 30 : ℚ) -
      ((r30 (Lfx N) : ℚ) : ℝ) ^ ((1 : ℝ) / 4)| ≤ 2⁻¹ ^ 20 := by
  sorry

end scalars

theorem r30_dyadic (X : ℕ) : IsDyadic 30 (r30 X) := by
  unfold IsDyadic r30
  rw [div_mul_cancel₀ _ (by positivity)]
  exact Rat.den_natCast _

theorem r30_nonneg (X : ℕ) : 0 ≤ r30 X := by unfold r30; positivity

theorem r30_err (X : ℕ) : |((r30 X : ℚ) : ℝ) - (X : ℝ) / 2 ^ 64| ≤ (2 : ℝ)⁻¹ ^ 30 := by
  have h1 : ((X / 2 ^ 34 : ℕ) : ℝ) ≤ (X : ℝ) / 2 ^ 34 := by
    calc ((X / 2 ^ 34 : ℕ) : ℝ) ≤ (X : ℝ) / ((2 ^ 34 : ℕ) : ℝ) := Nat.cast_div_le
      _ = (X : ℝ) / 2 ^ 34 := by norm_num
  have h2 : (X : ℝ) / 2 ^ 34 < ((X / 2 ^ 34 : ℕ) : ℝ) + 1 := by
    have := Nat.lt_div_mul_add (a := X) (b := 2 ^ 34) (by norm_num)
    have h : (X : ℝ) < ((X / 2 ^ 34 : ℕ) : ℝ) * 2 ^ 34 + 2 ^ 34 := by exact_mod_cast this
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have e : ((r30 X : ℚ) : ℝ) = ((X / 2 ^ 34 : ℕ) : ℝ) / 2 ^ 30 := by unfold r30; push_cast; ring
  rw [e, abs_le]
  have hp : (2 : ℝ)⁻¹ ^ 30 = 1 / 2 ^ 30 := by rw [inv_pow]; simp
  rw [hp]
  constructor
  · have : (X : ℝ) / 2 ^ 64 = ((X : ℝ) / 2 ^ 34) / 2 ^ 30 := by ring
    rw [this]
    have : ((X : ℝ) / 2 ^ 34) / 2 ^ 30 < (((X / 2 ^ 34 : ℕ) : ℝ) + 1) / 2 ^ 30 :=
      div_lt_div_of_pos_right h2 (by positivity)
    have h3 : (((X / 2 ^ 34 : ℕ) : ℝ) + 1) / 2 ^ 30 =
        ((X / 2 ^ 34 : ℕ) : ℝ) / 2 ^ 30 + 1 / 2 ^ 30 := by
      ring
    linarith
  · have : (X : ℝ) / 2 ^ 64 = ((X : ℝ) / 2 ^ 34) / 2 ^ 30 := by ring
    rw [this]
    have : ((X / 2 ^ 34 : ℕ) : ℝ) / 2 ^ 30 ≤ ((X : ℝ) / 2 ^ 34) / 2 ^ 30 :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have : (0 : ℝ) ≤ 1 / 2 ^ 30 := by positivity
    linarith

/-- **The ideal record satisfies `Params.Spec`** (Definition 2.7 with windowed approximations). -/
theorem idealParams_spec (N : ℕ) (hN : Nalg < N) : (idealParams N).Spec := by
  sorry

/-- `B ≤ N`: `exp(18 Λ̂_{1/3})` is far below `N` (`Λ_{1/3} ≤ 0.012 ln N` for `ln N ≥ 6931`).
Needed so that `ℓ_B = ln̂(max 2 B)` lies in the domain of the `ln̂` program. -/
theorem idealParams_B_le (N : ℕ) (hN : Nalg < N) : (idealParams N).B ≤ N := by
  sorry

end IntegerFactorization.ParamsComp
