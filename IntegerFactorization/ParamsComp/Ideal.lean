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
    Kch := mulExpQ Plog 1 (8 / 15 * Λ13h)
    Mcf := mulExpQ Plog 16 (31 / 10 * Λ13h)
    Tfun := fun _ _ => 0 }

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
noncomputable def stage3 (N : ℕ) : Params :=
  let P := stage2 N
  { P with ygrid := fun k ℓ => mulExpQ P.Plog (P.Y k : ℚ) (-(ℓ : ℚ) / (10 * P.ucap)) }

/-- `⌈m / n⌉` in integers. -/
def ceilDiv (m n : ℕ) : ℕ := (m + n - 1) / n

/-- `T_try(q, κ)` to within the window `[⌈x⌉, 2⌈x⌉]`: `⌈(3/2) x⌉` (`κ = 2.75` or `2`). -/
noncomputable def TtryFx (P : Params) (q : ℕ) (κ : ℝ) : ℕ :=
  mulExpQ P.Plog (3 / 2 * 8 * (P.L1h + 1) ^ 3 * (ceilDiv (P.Efun q ^ 2) (31 * q) : ℚ))
    (-(if κ = 2.75 then (11 / 4 : ℚ) else 2) * P.Λ13h)

/-- Stage 4 (`T_try`), cf. `Params.stage4`. -/
noncomputable def idealParams (N : ℕ) : Params :=
  let P := stage3 N
  { P with Tfun := fun q κ => TtryFx P q κ }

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

theorem ceil_div_nat (m n : ℕ) (hn : 0 < n) : ⌈(m : ℝ) / n⌉₊ = ceilDiv m n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hn']
    have h1 : m ≤ ceilDiv m n * n := by
      unfold ceilDiv
      have := Nat.div_add_mod (m + n - 1) n
      have := Nat.mod_lt (m + n - 1) hn
      nlinarith [Nat.mul_comm n ((m + n - 1) / n), Nat.sub_add_cancel (by omega : 1 ≤ m + n)]
    exact_mod_cast h1
  · have h := Nat.le_ceil ((m : ℝ) / n)
    rw [div_le_iff₀ hn'] at h
    have h' : m ≤ ⌈(m : ℝ) / n⌉₊ * n := by exact_mod_cast h
    unfold ceilDiv
    have : (m + n - 1) / n < ⌈(m : ℝ) / n⌉₊ + 1 := by
      rw [Nat.div_lt_iff_lt_mul hn]
      have e : (⌈(m : ℝ) / n⌉₊ + 1) * n = ⌈(m : ℝ) / n⌉₊ * n + n := by ring
      omega
    omega

theorem TtryFx_win (P : Params) (hL : 0 ≤ P.L1h) (hP : 7 ≤ P.Plog) (q : ℕ) (hq : 0 < q) (κ : ℝ)
    (hκ : κ = 2 ∨ κ = 2.75) :
    P.TtryLo q κ ≤ TtryFx P q κ ∧ TtryFx P q κ ≤ 2 * P.TtryLo q κ := by
  set Eq : ℕ := ceilDiv (P.Efun q ^ 2) (31 * q) with hEq
  have hceil : (⌈(P.Efun q : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ) = Eq := by
    have := ceil_div_nat (P.Efun q ^ 2) (31 * q) (by omega)
    rw [hEq, ← this]; push_cast; rfl
  have hx : (((-(if κ = 2.75 then (11 / 4 : ℚ) else 2) * P.Λ13h : ℚ)) : ℝ) = -(κ * P.Λ13h) := by
    rcases hκ with rfl | rfl
    · have : ¬ ((2 : ℝ) = 2.75) := by norm_num
      simp [this]
    · simp; norm_num
  set c : ℚ := 3 / 2 * 8 * (P.L1h + 1) ^ 3 * (Eq : ℚ) with hc
  set V : ℝ := 8 * ((P.L1h : ℝ) + 1) ^ 3 * (Eq : ℝ) / exp (κ * P.Λ13h) with hV
  have hTL : P.TtryLo q κ = ⌈V⌉₊ := by
    unfold Params.TtryLo; rw [hceil]
  have hFx : TtryFx P q κ = mulExpQ P.Plog c (-(if κ = 2.75 then (11 / 4 : ℚ) else 2) * P.Λ13h) :=
    rfl
  rw [hTL, hFx]
  have hV0 : 0 ≤ V := by
    have : (0 : ℝ) ≤ P.L1h := by exact_mod_cast hL
    rw [hV]; positivity
  have hW : (c : ℝ) * exp (((-(if κ = 2.75 then (11 / 4 : ℚ) else 2) * P.Λ13h : ℚ)) : ℝ) =
      3 / 2 * V := by
    rw [hx, hc, hV, exp_neg]; push_cast; field_simp
  have hη : (2 : ℝ)⁻¹ ^ P.Plog ≤ 1 / 100 := by
    have : (2 : ℝ)⁻¹ ^ P.Plog ≤ (2 : ℝ)⁻¹ ^ 7 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hP
    have h7 : (2 : ℝ)⁻¹ ^ 7 = 1 / 128 := by norm_num
    linarith
  have hη0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ P.Plog := by positivity
  rcases (show (0 : ℚ) ≤ c by
      rw [hc]; have : (0 : ℚ) ≤ P.L1h := hL; positivity).eq_or_lt with h0 | hpos
  · -- c = 0
    have hc0 : c = 0 := h0.symm
    have hV00 : V = 0 := by
      have : (c : ℝ) * exp (((-(if κ = 2.75 then (11 / 4 : ℚ) else 2) * P.Λ13h : ℚ)) : ℝ) = 0 := by
        rw [hc0]; simp
      rw [hW] at this; linarith
    have hz : mulExpQ P.Plog c (-(if κ = 2.75 then (11 / 4 : ℚ) else 2) * P.Λ13h) = 0 := by
      unfold mulExpQ; rw [hc0]; simpa using mulExpFx_zero P.Plog _ _ _ _
    rw [hz, hV00]; simp
  · obtain ⟨V', h1, h2, h3⟩ := mulExpQ_fine P.Plog hpos
      (-(if κ = 2.75 then (11 / 4 : ℚ) else 2) * P.Λ13h)
    rw [hW, abs_le] at h1
    obtain ⟨hl, hu⟩ := h1
    set F : ℕ := mulExpQ P.Plog c (-(if κ = 2.75 then (11 / 4 : ℚ) else 2) * P.Λ13h) with hF
    constructor
    · rw [Nat.ceil_le]; nlinarith
    · by_contra hcon
      push Not at hcon
      have h5 : (2 * ⌈V⌉₊ + 1 : ℕ) ≤ F := by omega
      have h6 : ((2 * ⌈V⌉₊ + 1 : ℕ) : ℝ) ≤ F := by exact_mod_cast h5
      have h7 := Nat.le_ceil V
      push_cast at h6
      nlinarith

/-- **The ideal record satisfies `Params.Spec`** (Definition 2.7 with windowed approximations). -/
theorem idealParams_spec (N : ℕ) (hN : Nalg < N) : (idealParams N).Spec := by
  have win1 : ∀ (P : ℕ) (x : ℚ) (y : ℝ), (x : ℝ) = y → (mulExpQ P 1 x : ℝ) ∈ expWin P y :=
    fun P x y h => h ▸ mulExpQ_one_mem P x
  have hPge : 7 ≤ (idealParams N).Plog := by
    show 7 ≤ ⌈60 * (r30 (LLfx N)) ^ 2 + 40⌉₊
    refine Nat.succ_le_of_lt (Nat.lt_ceil.2 ?_)
    have : (0 : ℚ) ≤ 60 * (r30 (LLfx N)) ^ 2 := by positivity
    push_cast; linarith
  have hdy : ∀ (P : ℕ) (m : ℤ), IsDyadic P ((m : ℚ) / 2 ^ P) := by
    intro P m
    unfold IsDyadic
    rw [div_mul_cancel₀ _ (by positivity)]
    exact Rat.den_intCast _
  have c25 : (2 : ℝ)⁻¹ ^ 30 + 2 * (2 : ℝ)⁻¹ ^ 64 ≤ (2 : ℝ)⁻¹ ^ 25 := by norm_num
  refine
  { N_gt := hN
    dyadic := ⟨r30_dyadic _, r30_dyadic _, r30_dyadic _, r30_dyadic _, r30_dyadic _⟩
    L1h_err := ?_, L2h_err := ?_, Λ13h_err := Λ13_err hN, Λ23h_err := Λ23_err hN
    Υh_err := Υ_err hN, L1qh_err := L1q_err hN, κ0h_spec := ?_, lnh_spec := ?_
    B_win := win1 _ _ _ (by push_cast; rfl)
    G_win := win1 _ _ _ (by push_cast; rfl)
    Mpre_win := win1 _ _ _ (by push_cast; rfl)
    Kξ_win := win1 _ _ _ (by push_cast; rfl)
    Wcut_win := ?_, Y_win := ?_, ygrid_win := ?_, E_win := ?_
    Sskew_win := win1 _ _ _ (by push_cast; rfl)
    Mbins_win := win1 _ _ _ (by push_cast; rfl)
    Mwed_win := win1 _ _ _ (by push_cast; rfl)
    H0_win := win1 _ _ _ (by push_cast; rfl)
    K0_win := win1 _ _ _ (by push_cast; rfl)
    Egcd_win := win1 _ _ _ rfl
    Kch_win := win1 _ _ _ (by push_cast; rfl)
    Mcf_win := ?_, Ttry_win := ?_ }
  · have a := r30_err (Lfx N)
    have b := Lfx_err hN
    show |((r30 (Lfx N) : ℚ) : ℝ) - log N| ≤ _
    calc _ ≤ |((r30 (Lfx N) : ℚ) : ℝ) - (Lfx N : ℝ) / 2 ^ 64| +
          |(Lfx N : ℝ) / 2 ^ 64 - log N| := abs_sub_le _ _ _
      _ ≤ _ := by
        have : (2 : ℝ)⁻¹ ^ 64 ≤ 2 * (2 : ℝ)⁻¹ ^ 64 := by
          have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 64 := by positivity
          linarith
        linarith
  · have a := r30_err (LLfx N)
    have b := LLfx_err hN
    show |((r30 (LLfx N) : ℚ) : ℝ) - log (log N)| ≤ _
    calc _ ≤ |((r30 (LLfx N) : ℚ) : ℝ) - (LLfx N : ℝ) / 2 ^ 64| +
          |(LLfx N : ℝ) / 2 ^ 64 - log (log N)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  · refine ⟨hdy _ _, ?_⟩
    obtain ⟨p, hp⟩ : ∃ p, (idealParams N).Plog = p + 1 := ⟨(idealParams N).Plog - 1, by omega⟩
    have := lnA_err p (num := 2) (den := 1) (by norm_num) (by norm_num)
    show |(((lnA ((idealParams N).Plog - 1) 2 1 : ℤ) : ℚ) / 2 ^ (idealParams N).Plog : ℚ) -
      κ0| ≤ 2⁻¹ ^ (idealParams N).Plog
    rw [hp, Nat.add_sub_cancel]
    unfold κ0
    push_cast
    simp only [Nat.cast_ofNat] at this
    have e : (lnA p 2 1 : ℝ) / 2 ^ (p + 1) - log 2 / 2 = ((lnA p 2 1 : ℝ) / 2 ^ p - log 2) / 2 := by
      rw [pow_succ]; field_simp
    rw [e, abs_div, abs_two]
    have : (2 : ℝ)⁻¹ ^ (p + 1) = (2 : ℝ)⁻¹ ^ p / 2 := by rw [pow_succ]; ring
    rw [this]
    linarith
  · intro x h2 _ _ _
    refine ⟨hdy _ _, ?_⟩
    have hx0 : 0 < x := by linarith
    have hn : 0 < x.num.natAbs := Int.natAbs_pos.2 (Rat.num_ne_zero.2 hx0.ne')
    have hd := lnA_err (idealParams N).Plog hn x.den_pos
    have hx : ((x.num.natAbs : ℕ) : ℝ) / (x.den : ℝ) = (x : ℝ) := by
      have : ((x.num.natAbs : ℕ) : ℤ) = x.num := Int.natAbs_of_nonneg (Rat.num_nonneg.2 hx0.le)
      have h2 : ((x.num.natAbs : ℕ) : ℝ) = (x.num : ℝ) := by
        calc ((x.num.natAbs : ℕ) : ℝ) = (((x.num.natAbs : ℕ) : ℤ) : ℝ) := (Int.cast_natCast _).symm
          _ = _ := by rw [this]
      rw [h2]; exact (Rat.cast_def x).symm
    rw [hx] at hd
    show |(((lnA _ x.num.natAbs x.den : ℤ) : ℚ) / 2 ^ (idealParams N).Plog : ℚ) - log x| ≤ _
    push_cast
    exact hd
  · have hΛ : 0 ≤ (idealParams N).Λ23h := r30_nonneg _
    have := mulExpQ_nat_mem (idealParams N).Plog (idealParams N).W (-(idealParams N).Λ23h)
      (by linarith)
    have e : log ((idealParams N).W : ℝ) + ((-(idealParams N).Λ23h : ℚ) : ℝ) =
        log (idealParams N).W - ((idealParams N).Λ23h : ℝ) := by push_cast; ring
    rw [e] at this
    exact this
  · intro j _ _
    refine win1 _ _ _ ?_
    push_cast; rfl
  · intro k ℓ _ _ _
    have hu : (0 : ℚ) ≤ 10 * (idealParams N).ucap := by positivity
    have := mulExpQ_nat_mem (idealParams N).Plog ((idealParams N).Y k)
      (-(ℓ : ℚ) / (10 * (idealParams N).ucap))
      (div_nonpos_of_nonpos_of_nonneg (by simp) hu)
    have e : log ((idealParams N).Y k : ℝ) + ((-(ℓ : ℚ) / (10 * (idealParams N).ucap) : ℚ) : ℝ) =
        log ((idealParams N).Y k) - ℓ / (10 * ((idealParams N).ucap : ℝ)) := by
      push_cast; ring
    rw [e] at this
    exact this
  · intro q h1 _
    refine ⟨_, rfl, ?_⟩
    have := E_mem (idealParams N).Plog q (by omega) (2 * (idealParams N).Λ13h)
    push_cast at this
    exact this
  · have := mulExpQ_mem (idealParams N).Plog (c := 16) (by norm_num)
      (31 / 10 * (idealParams N).Λ13h)
    have e : log ((16 : ℚ) : ℝ) + ((31 / 10 * (idealParams N).Λ13h : ℚ) : ℝ) =
        log 16 + 3.1 * ((idealParams N).Λ13h : ℝ) := by push_cast; norm_num
    rw [e] at this
    exact this
  · intro q h1 _ κ hκ
    exact TtryFx_win (idealParams N) (r30_nonneg _) hPge q (by omega) κ hκ

/-- `B ≤ N`: `exp(18 Λ̂_{1/3})` is far below `N` (`Λ_{1/3} ≤ 0.012 ln N` for `ln N ≥ 6931`).
Needed so that `ℓ_B = ln̂(max 2 B)` lies in the domain of the `ln̂` program. -/
theorem idealParams_B_le (N : ℕ) (hN : Nalg < N) : (idealParams N).B ≤ N := by
  sorry

end IntegerFactorization.ParamsComp
