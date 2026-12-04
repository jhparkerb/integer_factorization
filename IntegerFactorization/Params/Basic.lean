module

public import IntegerFactorization.Params.Defs

@[expose] public section

/-!
# Lemma 2.8: basic toolkit

`EvParams` combinators, crude bounds from `Params.Spec`, the integer parameters `d`, `r₀`, `Q₀`,
and the core of Lemma 2.8(1).
-/

namespace IntegerFactorization

open Real Filter

/-! ### Toolkit for `EvParams` -/

theorem EvParams.of_eventually {Φ : Params → Prop}
    (h : ∀ᶠ N : ℕ in atTop, ∀ P : Params, P.N = N → P.Spec → Φ P) : EvParams Φ := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  exact ⟨N₀, fun P hP hN => hN₀ P.N hN P rfl hP⟩

theorem EvParams.and {Φ Ψ : Params → Prop} (h₁ : EvParams Φ) (h₂ : EvParams Ψ) :
    EvParams fun P => Φ P ∧ Ψ P := by
  obtain ⟨N₁, h₁⟩ := h₁; obtain ⟨N₂, h₂⟩ := h₂
  exact ⟨max N₁ N₂, fun P hP hN =>
    ⟨h₁ P hP (le_trans (le_max_left _ _) hN), h₂ P hP (le_trans (le_max_right _ _) hN)⟩⟩

theorem EvParams.mono {Φ Ψ : Params → Prop} (h : EvParams Φ)
    (hΦΨ : ∀ P : Params, P.Spec → Φ P → Ψ P) : EvParams Ψ := by
  obtain ⟨N₀, h⟩ := h
  exact ⟨N₀, fun P hP hN => hΦΨ P hP (h P hP hN)⟩

/-! ### Numeric constants -/

theorem e_ge_2 : (2 : ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]

theorem two_point_seven_le_exp_one : (2.7 : ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]

theorem half_lt_log2 : (1 / 2 : ℝ) < log 2 := by linarith only [log_two_gt_d9]

/-- `exp x ≤ 1 + 2x` for `0 ≤ x ≤ 1/2`. -/
theorem exp_le_one_add_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : exp x ≤ 1 + 2 * x := by
  have := Real.exp_bound_div_one_sub_of_interval h0 (by linarith)
  refine this.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith only [h0, h1]

namespace Params

variable {P : Params}

theorem two_inv_pow_le_one (k : ℕ) : (2 : ℝ)⁻¹ ^ k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem Spec.Υh_near (hP : P.Spec) : |(P.Υh : ℝ) - Ups P.N| ≤ 1 :=
  hP.Υh_err.trans (two_inv_pow_le_one _)
theorem Spec.L1h_near (hP : P.Spec) : |(P.L1h : ℝ) - log P.N| ≤ 1 :=
  hP.L1h_err.trans (two_inv_pow_le_one _)
theorem Spec.L2h_near (hP : P.Spec) : |(P.L2h : ℝ) - log (log P.N)| ≤ 1 :=
  hP.L2h_err.trans (two_inv_pow_le_one _)
theorem Spec.Λ13h_near (hP : P.Spec) : |(P.Λ13h : ℝ) - Lambda13 P.N| ≤ 1 :=
  hP.Λ13h_err.trans (two_inv_pow_le_one _)
theorem Spec.Λ23h_near (hP : P.Spec) : |(P.Λ23h : ℝ) - Lambda23 P.N| ≤ 1 :=
  hP.Λ23h_err.trans (two_inv_pow_le_one _)

/-- `Υ̂/2 − 1 ≤ d ≤ Υ̂/2 + 1`. -/
theorem d_bounds (h : 0 ≤ P.Υh) : (P.Υh : ℝ) / 2 - 1 ≤ P.d ∧ (P.d : ℝ) ≤ P.Υh / 2 + 1 := by
  unfold d
  have h1 := Nat.floor_le (show (0 : ℚ) ≤ P.Υh / 4 by positivity)
  have h2 := Nat.lt_floor_add_one (P.Υh / 4)
  have h1' : ((⌊P.Υh / 4⌋₊ : ℚ) : ℝ) ≤ ((P.Υh / 4 : ℚ) : ℝ) := by exact_mod_cast h1
  have h2' : ((P.Υh / 4 : ℚ) : ℝ) < ((⌊P.Υh / 4⌋₊ : ℚ) : ℝ) + 1 := by exact_mod_cast h2
  push_cast at h1' h2' ⊢
  constructor <;> linarith

theorem d_odd : Odd P.d := ⟨_, rfl⟩

/-- `3Υ̂/2 ≤ r₀ ≤ 3Υ̂/2 + 1`. -/
theorem r0_bounds (h : 0 ≤ P.Υh) :
    3 * (P.Υh : ℝ) / 2 ≤ P.r0 ∧ (P.r0 : ℝ) ≤ 3 * P.Υh / 2 + 1 := by
  unfold r0
  have h1 := Nat.le_ceil (3 * P.Υh / 2)
  have h2 := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ 3 * P.Υh / 2 by positivity)
  have h1' : ((3 * P.Υh / 2 : ℚ) : ℝ) ≤ ((⌈3 * P.Υh / 2⌉₊ : ℚ) : ℝ) := by exact_mod_cast h1
  have h2' : ((⌈3 * P.Υh / 2⌉₊ : ℚ) : ℝ) < ((3 * P.Υh / 2 : ℚ) : ℝ) + 1 := by exact_mod_cast h2
  push_cast at h1' h2' ⊢
  constructor <;> linarith

theorem Q0_spec (hN : 4 ≤ P.N) : 4 * P.Q0 ^ (2 * P.r0) ≤ P.N := by
  unfold Q0
  refine Nat.findGreatest_spec (P := fun q => 4 * q ^ (2 * P.r0) ≤ P.N) (m := 0)
    (Nat.zero_le _) ?_
  rcases Nat.eq_zero_or_pos P.r0 with h | h
  · simpa [h] using hN
  · simp [h.ne']

theorem le_Q0 {q : ℕ} (hq : 4 * q ^ (2 * P.r0) ≤ P.N) (hqN : q ≤ P.N) : q ≤ P.Q0 :=
  Nat.le_findGreatest hqN hq

theorem Q0_succ (hr : 1 ≤ P.r0) : P.N < 4 * (P.Q0 + 1) ^ (2 * P.r0) := by
  by_contra h; push Not at h
  have hle : P.Q0 + 1 ≤ P.N := by
    calc P.Q0 + 1 ≤ (P.Q0 + 1) ^ (2 * P.r0) := Nat.le_self_pow (by omega) _
      _ ≤ 4 * (P.Q0 + 1) ^ (2 * P.r0) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ ≤ P.N := h
  exact Nat.findGreatest_is_greatest (P := fun q => 4 * q ^ (2 * P.r0) ≤ P.N)
    (Nat.lt_succ_self _) hle h


theorem Spec.four_le_N (hP : P.Spec) : 4 ≤ P.N :=
  le_trans (show 4 ≤ Nalg from
    (Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 ≤ 10000 by norm_num))) hP.N_gt.le

/-- The common core of Lemma 2.8(1): for `Υ ≥ 40` and `4(8Υ)^{4Υ} ≤ N`. -/
theorem d_r0_Q0_bounds_of_Ups_ge (hP : P.Spec) (hU : 40 ≤ Ups P.N)
    (hpow : 4 * (8 * Ups P.N) ^ (4 * Ups P.N) ≤ (P.N : ℝ)) :
    9 ≤ P.d ∧ 10 ≤ P.r0 ∧ 4 * P.r0 ≤ P.Q0 ∧
    (P.Q0 : ℝ) ^ P.r0 ≤ sqrt P.N / 2 ∧ (P.N : ℝ) / 8 ≤ (P.Q0 : ℝ) ^ (2 * P.r0) := by
  set U := Ups (P.N : ℝ)
  have hΥ := abs_le.1 hP.Υh_near
  have hΥ0 : (0 : ℝ) ≤ P.Υh := by linarith
  have hΥ0' : (0 : ℚ) ≤ P.Υh := by exact_mod_cast hΥ0
  obtain ⟨hd1, -⟩ := d_bounds hΥ0'
  obtain ⟨hr1, hr2⟩ := r0_bounds hΥ0'
  have hN4 : 4 ≤ P.N := hP.four_le_N
  have hd : 9 ≤ P.d := by
    have : (9 : ℝ) ≤ P.d := by linarith
    exact_mod_cast this
  have hr : 10 ≤ P.r0 := by
    have : (10 : ℝ) ≤ P.r0 := by linarith
    exact_mod_cast this
  -- `4 r₀ ≤ Q₀`
  have hrU : (P.r0 : ℝ) ≤ 2 * U := by linarith
  have h4r : (4 * P.r0 : ℝ) ^ (2 * P.r0) ≤ (8 * U) ^ (4 * U) := by
    rw [← rpow_natCast]
    calc (4 * P.r0 : ℝ) ^ (((2 * P.r0 : ℕ)) : ℝ) ≤ (8 * U) ^ (((2 * P.r0 : ℕ)) : ℝ) :=
          rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ ≤ (8 * U) ^ (4 * U) := by
          apply rpow_le_rpow_of_exponent_le (by linarith); push_cast; linarith
  have hq4 : 4 * (4 * P.r0) ^ (2 * P.r0) ≤ P.N := by
    have : (4 * (4 * P.r0 : ℕ) ^ (2 * P.r0) : ℝ) ≤ P.N := by push_cast; linarith
    exact_mod_cast this
  have hQ : 4 * P.r0 ≤ P.Q0 := by
    apply le_Q0 hq4
    calc 4 * P.r0 ≤ (4 * P.r0) ^ (2 * P.r0) := Nat.le_self_pow (by omega) _
      _ ≤ 4 * (4 * P.r0) ^ (2 * P.r0) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ ≤ P.N := hq4
  have hspec : (4 * (P.Q0 : ℝ) ^ (2 * P.r0)) ≤ P.N := by exact_mod_cast Q0_spec hN4
  refine ⟨hd, hr, hQ, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]
    apply le_sqrt_of_sq_le
    rw [mul_pow, ← pow_mul, mul_comm P.r0 2]; linarith
  · have hsucc : (P.N : ℝ) < 4 * ((P.Q0 : ℝ) + 1) ^ (2 * P.r0) := by
      exact_mod_cast Q0_succ (by omega)
    have hQr : (4 * P.r0 : ℝ) ≤ P.Q0 := by exact_mod_cast hQ
    have h2 := succ_pow_le_two_mul (Q := P.Q0) (n := 2 * P.r0) (by
      have : (0 : ℝ) < P.r0 := by exact_mod_cast (show 0 < P.r0 by omega)
      linarith) (by push_cast; linarith)
    linarith

/-- `2 r₀ ln Q₀ ∈ [ℓ − 3, ℓ]` and `2 r₀ ∈ [3Υ − 3, 3Υ + 5]`. -/
theorem logQ0_bounds (hP : P.Spec) (hU : 40 ≤ Ups P.N)
    (hpow : 4 * (8 * Ups P.N) ^ (4 * Ups P.N) ≤ (P.N : ℝ)) :
    3 * Ups P.N - 3 ≤ 2 * (P.r0 : ℝ) ∧ 2 * (P.r0 : ℝ) ≤ 3 * Ups P.N + 5 ∧
    (40 : ℝ) ≤ P.r0 ∧ 160 ≤ (P.Q0 : ℝ) ∧ 0 ≤ log (P.Q0 : ℝ) ∧
    log (P.N : ℝ) - 3 ≤ 2 * P.r0 * log P.Q0 ∧ 2 * P.r0 * log P.Q0 ≤ log (P.N : ℝ) := by
  obtain ⟨-, -, hQ, hQ1, hQ2⟩ := d_r0_Q0_bounds_of_Ups_ge hP hU hpow
  have hΥ := abs_le.1 hP.Υh_near
  have hΥ0' : (0 : ℚ) ≤ P.Υh := by
    have : (0 : ℝ) ≤ P.Υh := by linarith
    exact_mod_cast this
  obtain ⟨hr1, hr2⟩ := r0_bounds hΥ0'
  have hN0 : (0 : ℝ) < P.N := by
    have : 0 < P.N := lt_of_lt_of_le (by norm_num) hP.four_le_N
    exact_mod_cast this
  have hr40 : (40 : ℝ) ≤ P.r0 := by linarith
  have hQ160 : (160 : ℝ) ≤ P.Q0 := by
    have : (4 * P.r0 : ℝ) ≤ P.Q0 := by exact_mod_cast hQ
    linarith
  have hQ0 : (0 : ℝ) < P.Q0 := by linarith
  have hup : 2 * P.r0 * log P.Q0 ≤ log (P.N : ℝ) - log 4 := by
    have := log_le_log (by positivity) (sq_le_sq' (by
        have := sqrt_nonneg (P.N : ℝ); nlinarith [pow_pos hQ0 P.r0]) hQ1)
    rw [log_pow, div_pow, sq_sqrt hN0.le, log_div hN0.ne' (by norm_num)] at this
    norm_num at this
    have h4 : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    linarith
  have hlo : log (P.N : ℝ) - log 8 ≤ 2 * P.r0 * log P.Q0 := by
    have := log_le_log (by positivity) hQ2
    rw [log_pow, log_div hN0.ne' (by norm_num)] at this
    push_cast at this; linarith
  have h8 : log (8 : ℝ) ≤ 3 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have h2 := e_ge_2
    have : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
    rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num) h2 3]
  have h4 : 0 ≤ log (4 : ℝ) := log_nonneg (by norm_num)
  exact ⟨by linarith, by linarith, hr40, hQ160, log_nonneg (by linarith), by linarith,
    by linarith⟩

/-- `ln Q₀ = (1/3 + O(ε)) Λ_{2/3}`, quantitatively. -/
theorem logQ0_near (hP : P.Spec) (hU : 40 ≤ Ups P.N)
    (hpow : 4 * (8 * Ups P.N) ^ (4 * Ups P.N) ≤ (P.N : ℝ)) (hle : exp 1 ≤ log (P.N : ℝ))
    {ε : ℝ} (hε : 0 < ε) (hεU : 4 ≤ ε * Ups P.N) (hεl : 9 ≤ ε * log (P.N : ℝ)) :
    |log P.Q0 / Lambda23 P.N - 1 / 3| ≤ ε := by
  obtain ⟨hr1, hr2, -, -, hL0, hlo, hup⟩ := logQ0_bounds hP hU hpow
  set U := Ups (P.N : ℝ)
  set ℓ := log (P.N : ℝ)
  set L := log (P.Q0 : ℝ)
  have hU0 : 0 < U := by linarith
  have hΛ : Lambda23 (P.N : ℝ) = ℓ / U := Lambda23_eq_div (by linarith [exp_one_gt_d9])
  rw [hΛ]
  have hlpos : 0 < ℓ := by linarith [exp_one_gt_d9]
  have hb1 : (3 * U - 3) * L ≤ ℓ := by
    have : (3 * U - 3) * L ≤ 2 * P.r0 * L := mul_le_mul_of_nonneg_right hr1 hL0
    linarith
  have hb2 : 2 * U * L ≤ ℓ := by nlinarith
  have hb3 : 8 * L ≤ ε * ℓ := by nlinarith
  have hb4 : ℓ - 3 ≤ (3 * U + 5) * L := by
    have : 2 * P.r0 * L ≤ (3 * U + 5) * L := mul_le_mul_of_nonneg_right hr2 hL0
    linarith
  have hk1 : (1 / 3 - ε) * ℓ ≤ U * L := by linarith
  have hk2 : U * L ≤ (1 / 3 + ε) * ℓ := by linarith
  have he : L / (ℓ / U) = U * L / ℓ := by field_simp
  rw [he, abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hlpos]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hlpos]; linarith

end Params

end IntegerFactorization
