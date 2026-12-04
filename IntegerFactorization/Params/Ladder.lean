module

public import IntegerFactorization.Params.Basic

@[expose] public section

/-!
# Lemma 2.8(3): the descent ladder

Explicit (crude) bounds for `B`, `ℓ̂_B`, `ℓ̂_Q`, the ladder length `J` and the ladder
`Y₀ > Y₁ > ⋯ > Y_J = B`, under the "large `N`" conditions `LargeN`.
-/

namespace IntegerFactorization

open Real Filter

/-- The "large `N`" conditions used throughout Lemma 2.8. -/
structure LargeN (N : ℕ) : Prop where
  U : 10 ^ 6 ≤ Ups (N : ℝ)
  pow : 4 * (8 * Ups (N : ℝ)) ^ (4 * Ups (N : ℝ)) ≤ (N : ℝ)
  logN : 10 ^ 4 ≤ log (N : ℝ)
  lam : 10 ^ 4 ≤ Lambda13 (N : ℝ)
  loglog : 105 ≤ log (log (N : ℝ))
  Uloglog : 200 * log (log (N : ℝ)) ≤ Ups (N : ℝ)
  lamloglog : 10 ^ 5 * (log (log (N : ℝ)) + 1) ^ 2 ≤ Lambda13 (N : ℝ)

theorem eventually_Lambda13_ge (A : ℝ) : ∀ᶠ N : ℕ in atTop, A ≤ Lambda13 (N : ℝ) := by
  filter_upwards [eventually_log_ge (max (exp 1) (max A 0 ^ 3))] with N hN
  have he : exp 1 ≤ log (N : ℝ) := le_trans (le_max_left _ _) hN
  have h3 : max A 0 ^ 3 ≤ log (N : ℝ) := le_trans (le_max_right _ _) hN
  refine le_trans (le_max_left A 0) (le_trans ?_ (rpow_third_le_Lambda13 he))
  calc max A 0 = (max A 0 ^ 3) ^ ((1 : ℝ) / 3) := by
        rw [← rpow_natCast, ← rpow_mul (le_max_right _ _)]; norm_num
    _ ≤ _ := rpow_le_rpow (by positivity) h3 (by norm_num)

/-- `Υ ≥ A ln ln N` eventually. -/
theorem eventually_Ups_ge_loglog (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ N : ℕ in atTop, A * log (log (N : ℝ)) ≤ Ups (N : ℝ) := by
  have h := (Real.isLittleO_pow_exp_atTop (n := 4)).bound
    (show (0 : ℝ) < 1 / (A ^ 3 + 1) by positivity)
  have h' := (tendsto_log_atTop.comp tendsto_log_nat).eventually h
  filter_upwards [h', eventually_log_ge (exp 1)] with N hN he
  simp only [Function.comp, norm_pow, norm_eq_abs, abs_exp] at hN
  set t := log (log (N : ℝ))
  have hl : 0 < log (N : ℝ) := lt_of_lt_of_le (exp_pos 1) he
  have ht1 : 1 ≤ t := by rw [le_log_iff_exp_le hl]; exact he
  have hU := Ups_pos (x := (N : ℝ)) (by linarith [exp_one_gt_d9])
  have hcube : Ups (N : ℝ) ^ 3 = exp t / t := by
    unfold Ups; rw [rpow_third_cube (div_nonneg hl.le (by linarith)), exp_log hl]
  rw [abs_of_nonneg (by linarith)] at hN
  refine (pow_le_pow_iff_left₀ (by positivity) hU.le (show 3 ≠ 0 by norm_num)).1 ?_
  rw [hcube, le_div_iff₀ (by linarith)]
  have h1 : (A * t) ^ 3 * t = A ^ 3 * t ^ 4 := by ring
  rw [h1]
  have h2 : (A ^ 3 + 1) * t ^ 4 ≤ exp t := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hN; linarith
  nlinarith [pow_pos (by linarith : (0 : ℝ) < t) 4]

/-- `Λ_{1/3} ≥ A (ln ln N + 1)²` eventually (`Λ_{1/3} ≥ (ln N)^{1/3} = e^{(ln ln N)/3}`). -/
theorem eventually_Lambda13_ge_loglog (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ N : ℕ in atTop, A * (log (log (N : ℝ)) + 1) ^ 2 ≤ Lambda13 (N : ℝ) := by
  have h := (Real.isLittleO_pow_exp_atTop (n := 2)).bound
    (show (0 : ℝ) < 1 / (36 * A + 1) by positivity)
  have ht : Tendsto (fun N : ℕ => log (log (N : ℝ)) / 3) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_log_nat).atTop_div_const (by norm_num)
  filter_upwards [ht.eventually h, eventually_log_ge (exp 1)] with N hN he
  simp only [norm_pow, norm_eq_abs, abs_exp] at hN
  set t := log (log (N : ℝ))
  have hl : 0 < log (N : ℝ) := lt_of_lt_of_le (exp_pos 1) he
  have ht1 : 1 ≤ t := by rw [le_log_iff_exp_le hl]; exact he
  rw [abs_of_nonneg (by linarith)] at hN
  have h2 : (36 * A + 1) * (t / 3) ^ 2 ≤ exp (t / 3) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hN; linarith
  have h3 : exp (t / 3) ≤ Lambda13 (N : ℝ) := by
    refine le_trans ?_ (rpow_third_le_Lambda13 he)
    rw [rpow_def_of_pos hl]; exact exp_le_exp.2 (le_of_eq (by ring))
  have h4 : A * (t + 1) ^ 2 ≤ 4 * A * t ^ 2 := by
    have : (t + 1) ^ 2 ≤ 4 * t ^ 2 := by nlinarith
    nlinarith
  nlinarith

theorem eventually_LargeN : ∀ᶠ N : ℕ in atTop, LargeN N := by
  filter_upwards [eventually_Ups_ge (10 ^ 6), eventually_Ups_pow_le, eventually_log_ge (10 ^ 4),
    eventually_Lambda13_ge (10 ^ 4), eventually_loglog_ge 105,
    eventually_Ups_ge_loglog 200 (by norm_num),
    eventually_Lambda13_ge_loglog (10 ^ 5) (by norm_num)] with N h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Being `LargeN` is an eventual property of every parameter record. -/
theorem Params.evLargeN : EvParams fun P => LargeN P.N :=
  EvParams.of_eventually (by
    filter_upwards [eventually_LargeN] with N h P hPN _
    subst hPN; exact h)

namespace LargeN

variable {N : ℕ} (hL : LargeN N)
include hL

theorem e_le_log : exp 1 ≤ log (N : ℝ) := by
  have := exp_one_lt_d9; linarith [hL.logN]

theorem one_lt_log : 1 < log (N : ℝ) := by
  have := exp_one_gt_d9; linarith [hL.e_le_log]

/-- `ℓ = Υ Λ_{2/3}` and `Λ_{2/3} = Υ Λ_{1/3}`. -/
theorem scales : log (N : ℝ) = Ups (N : ℝ) * Lambda23 (N : ℝ) ∧
    Lambda23 (N : ℝ) = Ups (N : ℝ) * Lambda13 (N : ℝ) := by
  have h1 := hL.one_lt_log
  have hU : 0 < Ups (N : ℝ) := Ups_pos h1
  rw [Lambda23_eq_div h1, Lambda13_eq_div h1]
  constructor <;> field_simp

theorem N_pos : (0 : ℝ) < N := by
  by_contra h; push Not at h
  have : log (N : ℝ) ≤ 0 := by
    rcases eq_or_lt_of_le h with h | h
    · rw [h, log_zero]
    · have : (N : ℝ) = 0 := le_antisymm h.le (Nat.cast_nonneg N)
      rw [this, log_zero]
  linarith [hL.logN]

end LargeN

namespace LargeN

variable {P : Params} (hL : LargeN P.N)
include hL

/-- `105 ≤ ln ln N`, in terms of `P.llN`. -/
theorem llN_ge : (105 : ℝ) ≤ P.llN := hL.loglog

/-- `(ln ln N)² ≥ 11025`. -/
theorem llN_sq : (11025 : ℝ) ≤ P.llN ^ 2 := by
  have := hL.llN_ge; nlinarith only [this]

/-- `10⁵ (ln ln N + 1)² ≤ Λ_{1/3}`, in terms of `P.llN`. -/
theorem lamll : (10 : ℝ) ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog

end LargeN

namespace Params

variable {P : Params}

/-! ### Rounding windows -/

theorem Plog_ge : 40 ≤ P.Plog := by
  unfold Plog
  have h := Nat.le_ceil (60 * P.L2h ^ 2 + 40)
  have : (40 : ℚ) ≤ ⌈60 * P.L2h ^ 2 + 40⌉₊ := le_trans (by nlinarith [sq_nonneg P.L2h]) h
  exact_mod_cast this

/-- `η = 2^{-P_log}`. -/
theorem eta_le : (2 : ℝ)⁻¹ ^ P.Plog ≤ 1 / 100 :=
  le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) Plog_ge) (by norm_num)

theorem expWin_bounds {x v : ℝ} (hv : v ∈ expWin P.Plog x) :
    exp x / 2 - 1 ≤ v ∧ v ≤ 2 * exp x + 1 := by
  obtain ⟨h1, h2⟩ := hv
  have := (eta_le (P := P))
  have he := exp_pos x
  constructor <;> nlinarith

/-- Logarithm of a rounded exponential: `|ln v − x| ≤ 2` once `x ≥ 2`. -/
theorem expWin_log {x v : ℝ} (hv : v ∈ expWin P.Plog x) (hx : 2 ≤ x) :
    0 < v ∧ x - 2 ≤ log v ∧ log v ≤ x + 2 := by
  obtain ⟨h1, h2⟩ := expWin_bounds hv
  have he : exp 2 ≤ exp x := exp_le_exp.2 hx
  have h4 : (4 : ℝ) ≤ exp 2 := by
    have := add_one_le_exp (1 : ℝ)
    have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    nlinarith
  have hv0 : 0 < v := by linarith
  refine ⟨hv0, ?_, ?_⟩
  · have : exp (x - 2) ≤ v := by
      rw [exp_sub]
      rw [div_le_iff₀ (exp_pos _)]
      nlinarith [exp_pos x]
    have := log_le_log (exp_pos _) this
    rwa [log_exp] at this
  · have : v ≤ exp (x + 2) := by
      rw [exp_add]; nlinarith [exp_pos x]
    have := log_le_log hv0 this
    rwa [log_exp] at this

/-- `ln̂` on integers `2 ≤ m ≤ N`. -/
theorem Spec.lnh_nat (hP : P.Spec) {m : ℕ} (h2 : 2 ≤ m) (hm : m ≤ P.N) :
    |(P.lnh m : ℝ) - log m| ≤ (2 : ℝ)⁻¹ ^ P.Plog := by
  have hmN2 : m ≤ P.N ^ 2 := le_trans hm (Nat.le_self_pow (by norm_num) _)
  have := (hP.lnh_spec (m : ℚ) (by exact_mod_cast h2) (by exact_mod_cast hmN2)
    (by simp only [Rat.num_natCast]; exact_mod_cast hmN2)
    (by simp only [Rat.den_natCast]; exact le_trans (by norm_num) (Nat.one_le_pow _ _
      (lt_of_lt_of_le (by norm_num) hP.four_le_N)))).2
  simpa using this

theorem Spec.lnh_nat_err_le_hundredth (hP : P.Spec) {m : ℕ} (h2 : 2 ≤ m) (hm : m ≤ P.N) :
    |(P.lnh m : ℝ) - log m| ≤ 1 / 100 :=
  (hP.lnh_nat h2 hm).trans eta_le

/-! ### `B`, `ℓ̂_B`, `Q₀`, `ℓ̂_Q` -/

theorem Q0_le_N : P.Q0 ≤ P.N := Nat.findGreatest_le _

/-- `E_q = 8m` with `m` in the window of `(1/8) √q e^{2Λ̂}`: `E_q` is between `√q e^{2Λ̂}/32` and
`(5/2) √q e^{2Λ̂}` (for `q > B` and `Λ̂ ≥ 1`). -/
theorem E_sqrt_bounds (hP : P.Spec) (hL1 : 1 ≤ (P.Λ13h : ℝ)) {q : ℕ} (hBq : P.B < q)
    (hqQ : q ≤ P.Q0) :
    sqrt (q : ℝ) * exp (2 * (P.Λ13h : ℝ)) / 32 ≤ P.Efun q ∧
      (P.Efun q : ℝ) ≤ 5 / 2 * (sqrt (q : ℝ) * exp (2 * (P.Λ13h : ℝ))) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) hBq
  obtain ⟨m, hm, hmw⟩ := hP.E_win q hBq hqQ
  obtain ⟨h1, h2⟩ := expWin_bounds hmw
  rw [exp_add, exp_log (by positivity)] at h1 h2
  have hX : 3 ≤ exp (2 * (P.Λ13h : ℝ)) := by linarith [add_one_le_exp (2 * (P.Λ13h : ℝ))]
  have hB := (expWin_bounds hP.B_win).1
  have h18 : exp (18 * (P.Λ13h : ℝ)) = exp (2 * (P.Λ13h : ℝ)) ^ 9 := by
    rw [← exp_nat_mul]; ring_nf
  have h39 : (3 : ℝ) ^ 9 ≤ exp (2 * (P.Λ13h : ℝ)) ^ 9 := pow_le_pow_left₀ (by norm_num) hX 9
  have hBq' : (P.B : ℝ) + 1 ≤ q := by exact_mod_cast hBq
  have hq81 : (81 : ℝ) ≤ q := by norm_num at h39; linarith
  have hs9 : 9 ≤ sqrt (q : ℝ) := by
    rw [show (9 : ℝ) = sqrt 81 by rw [show (81 : ℝ) = 9 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hq81
  have hsX : 27 ≤ sqrt (q : ℝ) * exp (2 * (P.Λ13h : ℝ)) := by nlinarith
  have hE : (P.Efun q : ℝ) = 8 * m := by rw [hm]; push_cast; ring
  rw [hE]
  constructor <;> nlinarith

section Scales
variable (hP : P.Spec) (hL : LargeN P.N)
include hP hL

theorem B_log : 18 * Lambda13 (P.N : ℝ) - 20 ≤ log (P.B : ℝ) ∧
    log (P.B : ℝ) ≤ 18 * Lambda13 (P.N : ℝ) + 20 ∧ (0 : ℝ) < P.B := by
  have hΛ := abs_le.1 hP.Λ13h_near
  have hl := hL.lam
  obtain ⟨h0, h1, h2⟩ := expWin_log hP.B_win (by linarith)
  exact ⟨by linarith, by linarith, h0⟩

theorem B_ge : 2 ^ 100 ≤ P.B := by
  obtain ⟨h1, -, h0⟩ := B_log hP hL
  have hl := hL.lam
  have h2 : log ((2 : ℝ) ^ 100) ≤ log (P.B : ℝ) := by
    rw [log_pow]; have := log_two_lt_d9; push_cast; linarith
  have := (log_le_log_iff (by positivity) h0).1 h2
  exact_mod_cast this

theorem B_le_N : P.B ≤ P.N := by
  obtain ⟨-, h1, h0⟩ := B_log hP hL
  obtain ⟨e1, e2⟩ := hL.scales
  have hU := hL.U
  have hl := hL.lam
  have : log (P.B : ℝ) ≤ log (P.N : ℝ) := by
    rw [e1, e2]
    have : (10 ^ 8 : ℝ) * Lambda13 P.N ≤ Ups P.N * (Ups P.N * Lambda13 P.N) := by
      have : (10 ^ 8 : ℝ) ≤ Ups P.N * Ups P.N := by nlinarith
      nlinarith
    linarith
  have := (log_le_log_iff h0 hL.N_pos).1 this
  exact_mod_cast this

theorem ℓB_near : |(P.ℓB : ℝ) - log (P.B : ℝ)| ≤ 1 / 100 := by
  have h2 : 2 ≤ P.B := le_trans (by norm_num) (B_ge hP hL)
  have h := hP.lnh_nat_err_le_hundredth h2 (B_le_N hP hL)
  unfold ℓB
  rwa [max_eq_right (by exact_mod_cast h2 : (2 : ℚ) ≤ P.B)]

theorem Q0_facts : 160 ≤ (P.Q0 : ℝ) ∧
    (1 / 3 - 1 / 1000) * Lambda23 (P.N : ℝ) ≤ log (P.Q0 : ℝ) ∧
    log (P.Q0 : ℝ) ≤ (1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ) := by
  have hU : 40 ≤ Ups (P.N : ℝ) := le_trans (by norm_num) hL.U
  obtain ⟨-, -, -, h160, -⟩ := logQ0_bounds hP hU hL.pow
  have hn := logQ0_near hP hU hL.pow hL.e_le_log (ε := 1 / 1000) (by norm_num)
    (by linarith [hL.U]) (by linarith [hL.logN])
  obtain ⟨e1, e2⟩ := hL.scales
  have hΛ : 0 < Lambda23 (P.N : ℝ) := by
    rw [e2]; exact mul_pos (by linarith [hL.U]) (by linarith [hL.lam])
  rw [abs_le] at hn
  obtain ⟨h1, h2⟩ := hn
  refine ⟨h160, ?_, ?_⟩
  · have := (le_div_iff₀ hΛ).1 (by linarith : 1 / 3 - 1 / 1000 ≤ log (P.Q0 : ℝ) / Lambda23 P.N)
    linarith
  · have := (div_le_iff₀ hΛ).1 (by linarith : log (P.Q0 : ℝ) / Lambda23 P.N ≤ 1 / 3 + 1 / 1000)
    linarith

theorem ℓQ_near : |(P.ℓQ : ℝ) - log (P.Q0 : ℝ)| ≤ 1 / 100 := by
  obtain ⟨h160, -⟩ := Q0_facts hP hL
  have h2 : 2 ≤ P.Q0 := by
    have : (2 : ℝ) ≤ P.Q0 := by linarith
    exact_mod_cast this
  have h := hP.lnh_nat_err_le_hundredth h2 Q0_le_N
  unfold ℓQ
  rwa [max_eq_right (by exact_mod_cast h2 : (2 : ℚ) ≤ P.Q0)]

/-- Crude two-sided bounds: `ℓ̂_Q ≈ Υ Λ_{1/3}/3`, `ℓ̂_B ≈ 18 Λ_{1/3}`. -/
theorem crude : 0.3 * Ups (P.N : ℝ) * Lambda13 (P.N : ℝ) ≤ P.ℓQ ∧
    (P.ℓQ : ℝ) ≤ 0.35 * Ups (P.N : ℝ) * Lambda13 (P.N : ℝ) ∧
    17 * Lambda13 (P.N : ℝ) ≤ P.ℓB ∧ (P.ℓB : ℝ) ≤ 19 * Lambda13 (P.N : ℝ) := by
  obtain ⟨-, hq1, hq2⟩ := Q0_facts hP hL
  obtain ⟨hb1, hb2, -⟩ := B_log hP hL
  have hQ := abs_le.1 (ℓQ_near hP hL)
  have hB := abs_le.1 (ℓB_near hP hL)
  obtain ⟨-, e2⟩ := hL.scales
  rw [e2] at hq1 hq2
  have hl := hL.lam
  have hU := hL.U
  have : 0 ≤ Ups (P.N : ℝ) * Lambda13 (P.N : ℝ) := by positivity
  refine ⟨by nlinarith, by nlinarith, by linarith, by linarith⟩

end Scales

/-! ### The ladder length `J` -/

theorem exp_028_le : exp (0.28 : ℝ) ≤ 4 / 3 := by
  have h : exp (0.28 : ℝ) ^ 25 = exp 1 ^ 7 := by
    rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
  have he := exp_one_lt_d9
  have h7 : exp 1 ^ 7 ≤ (2.7182818286 : ℝ) ^ 7 := pow_le_pow_left₀ (exp_pos 1).le he.le 7
  refine (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (show 25 ≠ 0 by norm_num)).1 ?_
  rw [h]; refine h7.trans ?_; norm_num

theorem Ups_le_exp_loglog {x : ℝ} (hx : exp 1 ≤ log x) :
    Ups x ≤ exp (log (log x) / 3) := by
  have hl : 0 < log x := by linarith [exp_pos 1]
  have hU := Ups_pos (x := x) (by linarith [exp_one_gt_d9])
  refine (pow_le_pow_iff_left₀ hU.le (exp_pos _).le (show 3 ≠ 0 by norm_num)).1 ?_
  rw [← exp_nat_mul, show ((3 : ℕ) : ℝ) * (log (log x) / 3) = log (log x) by push_cast; ring,
    exp_log hl]
  exact Ups_cube_le hx

section Ladder
variable (hP : P.Spec) (hL : LargeN P.N)
include hP hL

/-- At `j₀ = ⌊1.2 ln ln N⌋` the ladder has already reached `ℓ̂_B + 1`. -/
theorem ladder_ends : (3 / 4 : ℚ) ^ ⌊1.2 * log (log (P.N : ℝ))⌋₊ * P.ℓQ ≤ P.ℓB + 1 := by
  set j0 := ⌊1.2 * log (log (P.N : ℝ))⌋₊
  set ℓ₂ := log (log (P.N : ℝ))
  obtain ⟨-, hq2, hb1, -⟩ := crude hP hL
  have hll := hL.loglog
  have hj0 : 1.2 * ℓ₂ - 1 ≤ j0 := by
    have : 1.2 * ℓ₂ < (j0 : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hU : Ups (P.N : ℝ) ≤ (4 / 3 : ℝ) ^ j0 := by
    calc Ups (P.N : ℝ) ≤ exp (ℓ₂ / 3) := Ups_le_exp_loglog hL.e_le_log
      _ ≤ exp (0.28 * j0) := exp_le_exp.2 (by nlinarith)
      _ = exp 0.28 ^ j0 := by rw [← exp_nat_mul]; ring_nf
      _ ≤ (4 / 3 : ℝ) ^ j0 := pow_le_pow_left₀ (exp_pos _).le exp_028_le _
  have hpos : (0 : ℝ) < (3 / 4) ^ j0 := by positivity
  have hprod : (3 / 4 : ℝ) ^ j0 * (4 / 3) ^ j0 = 1 := by
    rw [← mul_pow]; norm_num
  have hl := hL.lam
  have key : ((3 / 4 : ℝ) ^ j0 * P.ℓQ) ≤ P.ℓB + 1 := by
    have h1 : (3 / 4 : ℝ) ^ j0 * Ups (P.N : ℝ) ≤ 1 := by
      calc (3 / 4 : ℝ) ^ j0 * Ups (P.N : ℝ) ≤ (3 / 4 : ℝ) ^ j0 * (4 / 3) ^ j0 :=
            mul_le_mul_of_nonneg_left hU hpos.le
        _ = 1 := hprod
    have h2 : (3 / 4 : ℝ) ^ j0 * P.ℓQ ≤ 0.35 * Lambda13 (P.N : ℝ) := by
      calc (3 / 4 : ℝ) ^ j0 * P.ℓQ ≤ (3 / 4 : ℝ) ^ j0 * (0.35 * Ups (P.N : ℝ) *
            Lambda13 (P.N : ℝ)) := mul_le_mul_of_nonneg_left hq2 hpos.le
        _ = 0.35 * Lambda13 (P.N : ℝ) * ((3 / 4 : ℝ) ^ j0 * Ups (P.N : ℝ)) := by ring
        _ ≤ 0.35 * Lambda13 (P.N : ℝ) * 1 := by
            apply mul_le_mul_of_nonneg_left h1; positivity
        _ = _ := by ring
    linarith
  have : (((3 / 4 : ℚ) ^ j0 * P.ℓQ : ℚ) : ℝ) ≤ ((P.ℓB + 1 : ℚ) : ℝ) := by push_cast; exact key
  exact_mod_cast this

theorem J_exists : ∃ j : ℕ, (3 / 4 : ℚ) ^ j * P.ℓQ ≤ P.ℓB + 1 := ⟨_, ladder_ends hP hL⟩

theorem J_eq : P.J = Nat.find (J_exists hP hL) := by
  classical
  unfold J
  split_ifs with h
  · congr 1
  · exact absurd (J_exists hP hL) h

theorem J_spec : (3 / 4 : ℚ) ^ P.J * P.ℓQ ≤ P.ℓB + 1 := by
  rw [J_eq hP hL]; exact Nat.find_spec (J_exists hP hL)

theorem J_min {j : ℕ} (hj : j < P.J) : P.ℓB + 1 < (3 / 4 : ℚ) ^ j * P.ℓQ := by
  rw [J_eq hP hL] at hj
  exact lt_of_not_ge (Nat.find_min (J_exists hP hL) hj)

theorem J_le_floor : P.J ≤ ⌊1.2 * log (log (P.N : ℝ))⌋₊ := by
  rw [J_eq hP hL]; exact Nat.find_min' (J_exists hP hL) (ladder_ends hP hL)

theorem J_le : (P.J : ℝ) ≤ 1.2 * log (log (P.N : ℝ)) := by
  have h := J_le_floor hP hL
  have := hL.loglog
  calc (P.J : ℝ) ≤ ⌊1.2 * log (log (P.N : ℝ))⌋₊ := by exact_mod_cast h
    _ ≤ _ := Nat.floor_le (by linarith)

theorem four_le_J : 4 ≤ P.J := by
  by_contra h; push Not at h
  have hs := J_spec hP hL
  have hs' : ((3 / 4 : ℚ) ^ P.J * P.ℓQ : ℝ) ≤ P.ℓB + 1 := by exact_mod_cast hs
  obtain ⟨hq1, -, -, hb2⟩ := crude hP hL
  have hp : (27 / 64 : ℝ) ≤ (3 / 4) ^ P.J := by
    calc (27 / 64 : ℝ) = (3 / 4) ^ 3 := by norm_num
      _ ≤ (3 / 4) ^ P.J := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hU := hL.U
  have hl := hL.lam
  have hq0 : (0 : ℝ) ≤ P.ℓQ := le_trans (by positivity) hq1
  have : (27 / 64 : ℝ) * (0.3 * Ups (P.N : ℝ) * Lambda13 (P.N : ℝ)) ≤ (3 / 4) ^ P.J * P.ℓQ :=
    mul_le_mul hp hq1 (by positivity) (by positivity)
  push_cast at hs'
  nlinarith

/-! ### The ladder `Y_j` -/

omit hP hL in
theorem Y_zero : P.Y 0 = P.Q0 := by simp [Y]

omit hP hL in
theorem Y_of_pos {j : ℕ} (h0 : j ≠ 0) (hj : j < P.J) : P.Y j = P.Yfun j := by
  simp [Y, h0, hj]

theorem Y_of_ge {j : ℕ} (hj : P.J ≤ j) : P.Y j = P.B := by
  have := four_le_J hP hL
  have h0 : j ≠ 0 := by omega
  simp [Y, h0, show ¬ j < P.J by omega]

/-- The real ladder exponents `x_j = (3/4)^j ℓ̂_Q`. -/
theorem x_gt {j : ℕ} (hj : j < P.J) :
    (P.ℓB : ℝ) + 1 < (3 / 4 : ℝ) ^ j * P.ℓQ := by
  have := J_min hP hL hj
  have : (((P.ℓB + 1 : ℚ)) : ℝ) < (((3 / 4 : ℚ) ^ j * P.ℓQ : ℚ) : ℝ) := by exact_mod_cast this
  push_cast at this; exact this

theorem Y_log {j : ℕ} (hj : j < P.J) :
    (0 : ℝ) < P.Y j ∧ (3 / 4 : ℝ) ^ j * P.ℓQ - 2 ≤ log (P.Y j : ℝ) ∧
      log (P.Y j : ℝ) ≤ (3 / 4 : ℝ) ^ j * P.ℓQ + 2 := by
  have hx := x_gt hP hL hj
  obtain ⟨-, -, hb1, -⟩ := crude hP hL
  have hl := hL.lam
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [Y_zero]
    obtain ⟨h160, -⟩ := Q0_facts hP hL
    have hQ := abs_le.1 (ℓQ_near hP hL)
    simp only [pow_zero, one_mul]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [Y_of_pos (by omega) hj]
    exact expWin_log (hP.Y_win j hj0 hj) (by linarith)

theorem Y_succ_lt {j : ℕ} (hj : j + 1 < P.J) : P.Y (j + 1) < P.Y j := by
  obtain ⟨h0, h1, -⟩ := Y_log hP hL (j := j) (by omega)
  obtain ⟨h0', -, h2⟩ := Y_log hP hL hj
  have hx := x_gt hP hL (j := j) (by omega)
  obtain ⟨-, -, hb1, -⟩ := crude hP hL
  have hl := hL.lam
  have : log (P.Y (j + 1) : ℝ) < log (P.Y j : ℝ) := by
    rw [pow_succ] at h2
    nlinarith
  have := (log_lt_log_iff h0' h0).1 this
  exact_mod_cast this

omit hP hL in
theorem exp_099_gt : (2 : ℝ) < 0.99 * exp 0.99 := by
  have := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.99 by norm_num)
  nlinarith

theorem two_B_lt : 2 * P.B - 1 < P.Y (P.J - 1) := by
  have hJ := four_le_J hP hL
  have hj : P.J - 1 < P.J := by omega
  have hx := x_gt hP hL hj
  rw [Y_of_pos (by omega) hj]
  have hw := (hP.Y_win (P.J - 1) (by omega) hj).1
  have hη := eta_le (P := P)
  have hB := abs_le.1 (ℓB_near hP hL)
  obtain ⟨-, -, hB0⟩ := B_log hP hL
  -- `exp x ≥ e^{0.99} B`
  have hex : exp 0.99 * P.B ≤ exp ((3 / 4 : ℝ) ^ (P.J - 1) * P.ℓQ) := by
    rw [← exp_log hB0, ← exp_add]; exact exp_le_exp.2 (by linarith)
  have h2 := exp_099_gt
  have : (2 * P.B : ℝ) < P.Yfun (P.J - 1) + 1 := by
    have h1 : (1 - (2 : ℝ)⁻¹ ^ P.Plog) * exp ((3 / 4 : ℝ) ^ (P.J - 1) * P.ℓQ) ≥
        0.99 * (exp 0.99 * P.B) := by
      apply mul_le_mul (by linarith) hex (by positivity) (by linarith)
    nlinarith
  have hnat : 2 * P.B < P.Yfun (P.J - 1) + 1 := by exact_mod_cast this
  have hB1 : 1 ≤ P.B := le_trans Nat.one_le_two_pow (B_ge hP hL)
  omega

theorem Y_anti {i j : ℕ} (hij : i ≤ j) (hj : j < P.J) : P.Y j ≤ P.Y i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (Y_succ_lt hP hL hj).le.trans (ih (by omega))

theorem B_le_Y (j : ℕ) : P.B ≤ P.Y j := by
  have hJ := four_le_J hP hL
  have h2 := two_B_lt hP hL
  rcases lt_or_ge j P.J with h | h
  · have := Y_anti hP hL (show j ≤ P.J - 1 by omega) (by omega)
    omega
  · rw [Y_of_ge hP hL h]

theorem Y_le_Q0 (j : ℕ) : P.Y j ≤ P.Q0 := by
  have hJ := four_le_J hP hL
  rw [← Y_zero]
  rcases lt_or_ge j P.J with h | h
  · exact Y_anti hP hL (Nat.zero_le _) h
  · rw [Y_of_ge hP hL h]
    exact (B_le_Y hP hL (P.J - 1)).trans (Y_anti hP hL (Nat.zero_le _) (by omega))

/-! ### Buckets -/

theorem ycap_le {j : ℕ} (hj : j < P.J) : P.ycap j ≤ P.Y (j + 1) := by
  unfold ycap
  rcases lt_or_ge (min (j + 2) P.J) P.J with h | h
  · rw [show min (j + 2) P.J = j + 2 by omega]
    exact (Y_succ_lt hP hL (by omega)).le
  · rw [Y_of_ge hP hL h]; exact B_le_Y hP hL _

theorem B_le_ycap (j : ℕ) : P.B ≤ P.ycap j := B_le_Y hP hL _

theorem bucket_range {j q : ℕ} (hq : P.InBucket j q) : P.B < q ∧ q ≤ P.Q0 :=
  ⟨lt_of_le_of_lt (B_le_Y hP hL _) hq.1, hq.2.trans (Y_le_Q0 hP hL _)⟩

theorem E_le {q : ℕ} (hBq : P.B < q) (hqQ : q ≤ P.Q0) :
    (P.Efun q : ℝ) ≤ q / L13 P.N 6.9 := by
  set l3 := Lambda13 (P.N : ℝ)
  have hl := hL.lam
  have hΛ := abs_le.1 hP.Λ13h_near
  obtain ⟨hB1, -, hB0⟩ := B_log hP hL
  have hq0 : (0 : ℝ) < q := lt_trans hB0 (by exact_mod_cast hBq)
  have hlogq : 18 * l3 - 20 ≤ log (q : ℝ) :=
    hB1.trans (log_le_log hB0 (by exact_mod_cast hBq.le))
  set s := sqrt (q : ℝ)
  have hs0 : 0 < s := sqrt_pos.2 hq0
  have hss : s * s = q := mul_self_sqrt hq0.le
  have hlogs : log s = log (q : ℝ) / 2 := by rw [log_sqrt hq0.le]
  -- `s ≥ e^{9 l₃ − 10}`
  have hs : exp (9 * l3 - 10) ≤ s := by
    rw [← exp_log hs0]; exact exp_le_exp.2 (by rw [hlogs]; linarith)
  have hE : (P.Efun q : ℝ) ≤ 8 * (2 * (s / 8 * exp (2 * (P.Λ13h : ℝ))) + 1) := by
    obtain ⟨m, hm, hmw⟩ := hP.E_win q hBq hqQ
    have hE := (expWin_bounds hmw).2
    rw [exp_add, exp_log (by positivity)] at hE
    have : (P.Efun q : ℝ) = 8 * m := by rw [hm]; push_cast; ring
    rw [this]; linarith
  have hA : exp (2 * (P.Λ13h : ℝ)) ≤ exp (2 * l3 + 2) := exp_le_exp.2 (by linarith)
  have hA4 : (4 : ℝ) ≤ exp (2 * l3 + 2) := by
    have := add_one_le_exp (2 * l3 + 2); linarith
  have hkey : exp (2 * l3 + 2) * 2 + 8 ≤ exp (2.1 * l3 - 10) := by
    have h1 : exp (2 * l3 + 2) * exp 2 ≤ exp (2.1 * l3 - 10) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    have h2 : (4 : ℝ) ≤ exp 2 := by
      have h3 := two_point_seven_le_exp_one
      have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      nlinarith
    nlinarith
  have hsplit : exp (2.1 * l3 - 10) * exp (6.9 * l3) = exp (9 * l3 - 10) := by
    rw [← exp_add]; ring_nf
  unfold L13
  rw [le_div_iff₀ (exp_pos _)]
  calc (P.Efun q : ℝ) * exp (6.9 * l3)
      ≤ (8 * (2 * (s / 8 * exp (2 * (P.Λ13h : ℝ))) + 1)) * exp (6.9 * l3) :=
        mul_le_mul_of_nonneg_right hE (exp_pos _).le
    _ ≤ (s * (exp (2 * l3 + 2) * 2 + 8)) * exp (6.9 * l3) := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        have : 1 ≤ s := le_trans (one_le_exp (by linarith)) hs
        nlinarith
    _ ≤ (s * exp (2.1 * l3 - 10)) * exp (6.9 * l3) := by gcongr
    _ = s * exp (9 * l3 - 10) := by rw [mul_assoc, hsplit]
    _ ≤ s * s := mul_le_mul_of_nonneg_left hs hs0.le
    _ = q := hss

omit hP hL in
/-- `(3/4)^j ≤ (16/9) (3/4)^J` for `j ≥ J − 2`. -/
theorem pow_le_of_close {j J : ℕ} (hj : j ≤ J) (hJj : J ≤ j + 2) :
    (3 / 4 : ℝ) ^ j ≤ 16 / 9 * (3 / 4) ^ J := by
  have : (3 / 4 : ℝ) ^ J = (3 / 4) ^ j * (3 / 4) ^ (J - j) := by
    rw [← pow_add]; congr 1; omega
  rw [this]
  have : (9 / 16 : ℝ) ≤ (3 / 4) ^ (J - j) := by
    calc (9 / 16 : ℝ) = (3 / 4) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h0 : (0 : ℝ) ≤ (3 / 4) ^ j := by positivity
  nlinarith

theorem log_ratio {j q : ℕ} (hj : j < P.J) (hq : P.InBucket j q) :
    log (q : ℝ) / log (P.ycap j : ℝ) ≤ 16 / 9 + 1 / 1000 := by
  obtain ⟨hBq, -⟩ := bucket_range hP hL hq
  obtain ⟨hB1, -, hB0⟩ := B_log hP hL
  obtain ⟨-, -, hb1, -⟩ := crude hP hL
  have hl := hL.lam
  have hB := abs_le.1 (ℓB_near hP hL)
  obtain ⟨hY0, -, hYj⟩ := Y_log hP hL hj
  have hq0 : (0 : ℝ) < q := lt_trans hB0 (by exact_mod_cast hBq)
  have hlq : log (q : ℝ) ≤ (3 / 4 : ℝ) ^ j * P.ℓQ + 2 :=
    (log_le_log hq0 (by exact_mod_cast hq.2)).trans hYj
  have hQ0 : (0 : ℝ) ≤ P.ℓQ := by
    have := x_gt hP hL hj
    have : (0 : ℝ) < (3 / 4) ^ j := by positivity
    by_contra h; push Not at h; nlinarith
  unfold ycap
  rcases lt_or_ge (j + 2) P.J with h | h
  · -- `y(j) = Y_{j+2}`
    rw [show min (j + 2) P.J = j + 2 by omega]
    obtain ⟨-, hY2, -⟩ := Y_log hP hL h
    have hx := x_gt hP hL h
    set X := (3 / 4 : ℝ) ^ (j + 2) * P.ℓQ
    have hXj : (3 / 4 : ℝ) ^ j * P.ℓQ = 16 / 9 * X := by
      simp only [X, pow_add]; ring
    have hpos : 0 < log (P.Y (j + 2) : ℝ) := by linarith
    rw [div_le_iff₀ hpos]
    nlinarith
  · -- `y(j) = B`
    rw [show min (j + 2) P.J = P.J by omega, Y_of_ge hP hL le_rfl]
    have hs := J_spec hP hL
    have hs' : ((3 / 4 : ℚ) ^ P.J * P.ℓQ : ℝ) ≤ P.ℓB + 1 := by exact_mod_cast hs
    push_cast at hs'
    have hp := pow_le_of_close (J := P.J) hj.le h
    have : (3 / 4 : ℝ) ^ j * P.ℓQ ≤ 16 / 9 * ((3 / 4) ^ P.J * P.ℓQ) := by
      have := mul_le_mul_of_nonneg_right hp hQ0; linarith
    have hpos : 0 < log (P.B : ℝ) := by linarith
    rw [div_le_iff₀ hpos]
    nlinarith

/-- Integers in `(B, y(j)]` lie in buckets `I_{j'}` with `j' ≥ j + 2`. -/
theorem bucket_of_le_ycap {j p : ℕ} (hBp : P.B < p) (hp : p ≤ P.ycap j) :
    ∃ j', j + 2 ≤ j' ∧ j' < P.J ∧ P.InBucket j' p := by
  have hJ := four_le_J hP hL
  unfold ycap at hp
  rcases lt_or_ge (j + 2) P.J with h | h
  · rw [show min (j + 2) P.J = j + 2 by omega] at hp
    classical
    set j' := Nat.findGreatest (fun k => p ≤ P.Y k) (P.J - 1)
    have h1 : j + 2 ≤ j' := Nat.le_findGreatest (by omega) hp
    have h2 : j' ≤ P.J - 1 := Nat.findGreatest_le _
    have h3 : p ≤ P.Y j' := Nat.findGreatest_spec (P := fun k => p ≤ P.Y k) (by omega) hp
    refine ⟨j', h1, by omega, ?_, h3⟩
    rcases eq_or_lt_of_le h2 with h4 | h4
    · rw [h4, show P.J - 1 + 1 = P.J by omega, Y_of_ge hP hL le_rfl]; exact hBp
    · have := Nat.findGreatest_is_greatest (P := fun k => p ≤ P.Y k) (Nat.lt_succ_self j')
        (by omega)
      simpa using this
  · rw [show min (j + 2) P.J = P.J by omega, Y_of_ge hP hL le_rfl] at hp
    omega

/-! ### Descent chains -/

/-- Two-sided bound for `E_q = 8 ⌈K √q⌉`-ish, with `K = e^{2Λ̂_{1/3}}/8`: `E_q` is within the
window of `8 · (K √q)`. -/
theorem E_two_sided {q : ℕ} (hBq : P.B < q) (hqQ : q ≤ P.Q0) :
    8 * (exp (2 * (P.Λ13h : ℝ)) / 8 * sqrt q / 2 - 1) ≤ P.Efun q ∧
      (P.Efun q : ℝ) ≤ 8 * (2 * (exp (2 * (P.Λ13h : ℝ)) / 8 * sqrt q) + 1) := by
  obtain ⟨-, -, hB0⟩ := B_log hP hL
  have hq0 : (0 : ℝ) < q := lt_trans hB0 (by exact_mod_cast hBq)
  obtain ⟨m, hm, h⟩ := hP.E_win q hBq hqQ
  have h := expWin_bounds h
  rw [exp_add, exp_log (by positivity)] at h
  obtain ⟨h1, h2⟩ := h
  have hE : (P.Efun q : ℝ) = 8 * m := by rw [hm]; push_cast; ring
  rw [hE]
  constructor
  · have : exp (2 * (P.Λ13h : ℝ)) / 8 * sqrt q / 2 - 1 ≤ m := by
      calc _ = sqrt q / 8 * exp (2 * (P.Λ13h : ℝ)) / 2 - 1 := by ring
        _ ≤ _ := h1
    linarith
  · have : (m : ℝ) ≤ 2 * (exp (2 * (P.Λ13h : ℝ)) / 8 * sqrt q) + 1 := by
      calc (m : ℝ) ≤ 2 * (sqrt q / 8 * exp (2 * (P.Λ13h : ℝ))) + 1 := h2
        _ = _ := by ring
    linarith

theorem K_ge : (16 : ℝ) ≤ exp (2 * (P.Λ13h : ℝ)) / 8 := by
  have hΛ := abs_le.1 hP.Λ13h_near
  have hl := hL.lam
  have := add_one_le_exp (2 * (P.Λ13h : ℝ))
  linarith

omit hP hL in
theorem exp8_ge : (2048 : ℝ) ≤ exp 8 := by
  have h : exp 8 = exp 1 ^ 8 := by rw [← exp_nat_mul]; norm_num
  have he := two_point_seven_le_exp_one
  rw [h]
  calc (2048 : ℝ) ≤ 2.7 ^ 8 := by norm_num
    _ ≤ exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) he 8

omit hP hL in
theorem geom_916_le (r : ℕ) : ∑ t ∈ Finset.range r, (9 / 16 : ℝ) ^ t ≤ 16 / 7 := by
  rw [geom_sum_eq (by norm_num)]
  have : (0 : ℝ) ≤ (9 / 16) ^ r := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  linarith

/-- One step of a descent chain: `E_{p'} · 8 < E_p` when `p ∈ I_j`, `p' ∈ I_{j'}`, `j' ≥ j + 2`. -/
theorem chain_step {j j' p p' : ℕ} (hj : j < P.J) (hj' : j' < P.J) (hjj : j + 2 ≤ j')
    (hq : P.InBucket j p) (hq' : P.InBucket j' p') : 8 * P.Efun p' < P.Efun p := by
  obtain ⟨hBq, hqQ⟩ := bucket_range hP hL hq
  obtain ⟨hBq', hqQ'⟩ := bucket_range hP hL hq'
  obtain ⟨-, -, hb1, -⟩ := crude hP hL
  have hl := hL.lam
  have hK := K_ge hP hL
  obtain ⟨hY1, hl1, -⟩ := Y_log hP hL (j := j + 1) (by omega)
  obtain ⟨hY2, -, hl2⟩ := Y_log hP hL (j := j + 2) (by omega)
  have hx := x_gt hP hL (j := j + 1) (by omega)
  have hdiff : log (P.Y (j + 2) : ℝ) + 8 ≤ log (P.Y (j + 1) : ℝ) := by
    rw [show j + 2 = (j + 1) + 1 by ring, pow_succ] at hl2
    nlinarith
  have hYY : 2048 * (P.Y (j + 2) : ℝ) ≤ P.Y (j + 1) := by
    have := exp_le_exp.2 hdiff
    rw [exp_add, exp_log hY2, exp_log hY1] at this
    nlinarith [exp8_ge]
  have hp1 : (p' : ℝ) ≤ P.Y (j + 2) := by
    have := Y_anti hP hL hjj hj'
    exact_mod_cast hq'.2.trans this
  have hp0 : (P.Y (j + 1) : ℝ) < p := by exact_mod_cast hq.1
  have hpp : 2048 * (p' : ℝ) ≤ p := by linarith
  have hsq : 45 * sqrt (p' : ℝ) ≤ sqrt (p : ℝ) := by
    rw [show (45 : ℝ) = sqrt (45 ^ 2) by rw [sqrt_sq (by norm_num)], ← sqrt_mul (by norm_num)]
    exact sqrt_le_sqrt (by linarith)
  have hs1 : 1 ≤ sqrt (p' : ℝ) := by
    rw [show (1 : ℝ) = sqrt 1 by simp]
    exact sqrt_le_sqrt (by
      have : 1 ≤ p' := by omega
      exact_mod_cast this)
  obtain ⟨hE0, -⟩ := E_two_sided hP hL hBq hqQ
  obtain ⟨-, hE1⟩ := E_two_sided hP hL hBq' hqQ'
  set K := exp (2 * (P.Λ13h : ℝ)) / 8
  have h1 : K * (45 * sqrt (p' : ℝ)) ≤ K * sqrt (p : ℝ) :=
    mul_le_mul_of_nonneg_left hsq (by linarith)
  have h2 : 16 * 1 ≤ K * sqrt (p' : ℝ) := mul_le_mul hK hs1 (by norm_num) (by linarith)
  have : (8 * P.Efun p' : ℝ) < P.Efun p := by nlinarith
  exact_mod_cast this

/-- One term of the chain sum: `ln(2 E_p) ≤ ½ (9/16)^t ℓ̂_Q + 2Λ_{1/3} + 5` for `p ∈ I_j`,
`j ≥ 2t`. -/
theorem chain_term {t j p : ℕ} (hj : j < P.J) (hjt : 2 * t ≤ j) (hq : P.InBucket j p) :
    log (2 * (P.Efun p : ℝ)) ≤ P.ℓQ / 2 * (9 / 16 : ℝ) ^ t + (2 * Lambda13 (P.N : ℝ) + 5) := by
  obtain ⟨hBq, hqQ⟩ := bucket_range hP hL hq
  obtain ⟨-, -, hB0⟩ := B_log hP hL
  obtain ⟨-, -, hb1, -⟩ := crude hP hL
  have hl := hL.lam
  have hK := K_ge hP hL
  have hΛ := abs_le.1 hP.Λ13h_near
  have hQ0 : (0 : ℝ) ≤ P.ℓQ := by
    have := x_gt hP hL hj
    have : (0 : ℝ) < (3 / 4) ^ j := by positivity
    by_contra h; push Not at h; nlinarith
  have hq0 : (0 : ℝ) < p := lt_trans hB0 (by exact_mod_cast hBq)
  obtain ⟨-, -, hlY⟩ := Y_log hP hL hj
  have hlp : log (p : ℝ) ≤ (9 / 16 : ℝ) ^ t * P.ℓQ + 2 := by
    have h1 := (log_le_log hq0 (by exact_mod_cast hq.2)).trans hlY
    have h2 : (3 / 4 : ℝ) ^ j ≤ (9 / 16) ^ t := by
      rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hjt
    have := mul_le_mul_of_nonneg_right h2 hQ0
    linarith
  obtain ⟨-, hE1⟩ := E_two_sided hP hL hBq hqQ
  set K := exp (2 * (P.Λ13h : ℝ)) / 8
  have hs1 : 1 ≤ sqrt (p : ℝ) := by
    rw [show (1 : ℝ) = sqrt 1 by simp]
    exact sqrt_le_sqrt (by
      have : 1 ≤ p := by omega
      exact_mod_cast this)
  have hRHS : 0 ≤ P.ℓQ / 2 * (9 / 16 : ℝ) ^ t + (2 * Lambda13 (P.N : ℝ) + 5) := by
    have : (0 : ℝ) ≤ P.ℓQ / 2 * (9 / 16 : ℝ) ^ t := by positivity
    linarith
  rcases eq_or_lt_of_le (Nat.zero_le (P.Efun p)) with h0 | h0
  · rw [← h0]; simpa using hRHS
  have hE0 : (0 : ℝ) < P.Efun p := by exact_mod_cast h0
  have hK0 : 0 < K := by linarith
  have hKs : 1 ≤ K * sqrt (p : ℝ) := by nlinarith
  have h6 : 2 * (P.Efun p : ℝ) ≤ 6 * (8 * (K * sqrt (p : ℝ))) := by linarith
  have hlog := log_le_log (by positivity) h6
  have hsplit : log (6 * (8 * (K * sqrt (p : ℝ)))) =
      log 6 + (log 8 + log K) + log (p : ℝ) / 2 := by
    rw [log_mul (by norm_num) (by positivity), log_mul (by norm_num) (by positivity),
      log_mul hK0.ne' (by positivity), log_sqrt hq0.le]; ring
  rw [hsplit] at hlog
  have hlK : log 8 + log K ≤ 2 * Lambda13 (P.N : ℝ) + 2 := by
    simp only [K]
    rw [log_div (exp_pos _).ne' (by norm_num), log_exp]
    linarith
  have hl6 : log (6 : ℝ) ≤ 2 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have h2 := two_point_seven_le_exp_one
    have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    nlinarith
  have : P.ℓQ / 2 * (9 / 16 : ℝ) ^ t = ((9 / 16 : ℝ) ^ t * P.ℓQ) / 2 := by ring
  rw [this]
  linarith

theorem chain (r : ℕ) (p j : ℕ → ℕ)
    (hb : ∀ t < r, j t < P.J ∧ P.InBucket (j t) (p t))
    (hs : ∀ t, t + 1 < r → j t + 2 ≤ j (t + 1)) :
    r ≤ (P.J + 1) / 2 ∧ ((P.J + 1) / 2 : ℕ) ≤ 0.65 * log (log P.N) ∧
      (∀ t, t + 1 < r → 8 * P.Efun (p (t + 1)) < P.Efun (p t)) ∧
      ∑ t ∈ Finset.range r, log (2 * P.Efun (p t)) ≤
        8 / 7 * log P.Q0 + 0.01 * Lambda23 P.N ∧
      8 / 7 * log P.Q0 + 0.01 * Lambda23 P.N ≤ 0.40 * Lambda23 P.N := by
  have hJl := J_le hP hL
  have hll := hL.loglog
  have hl := hL.lam
  have hUl := hL.Uloglog
  obtain ⟨-, hq1, hq2⟩ := Q0_facts hP hL
  obtain ⟨-, e2⟩ := hL.scales
  have hQn := abs_le.1 (ℓQ_near hP hL)
  -- `j_t ≥ 2t`
  have hj2 : ∀ t < r, 2 * t ≤ j t := by
    intro t ht
    induction t with
    | zero => omega
    | succ k ih => have := hs k ht; have := ih (by omega); omega
  have hr : r ≤ (P.J + 1) / 2 := by
    rcases Nat.eq_zero_or_pos r with h | h
    · omega
    · have h1 := hj2 (r - 1) (by omega)
      have h2 := (hb (r - 1) (by omega)).1
      omega
  have hJ2 : (((P.J + 1) / 2 : ℕ) : ℝ) ≤ 0.65 * log (log P.N) := by
    have : (((P.J + 1) / 2 : ℕ) : ℝ) ≤ ((P.J + 1 : ℕ) : ℝ) / 2 := Nat.cast_div_le
    push_cast at this; linarith
  have hr' : (r : ℝ) ≤ 0.65 * log (log P.N) :=
    le_trans (by exact_mod_cast hr) hJ2
  have hΛ23 : 0 ≤ Lambda23 (P.N : ℝ) := by
    rw [e2]; exact mul_nonneg (by linarith [hL.U]) (by linarith)
  refine ⟨hr, hJ2, fun t ht => chain_step hP hL (hb t (by omega)).1 (hb (t + 1) ht).1 (hs t ht)
    (hb t (by omega)).2 (hb (t + 1) ht).2, ?_, by linarith⟩
  calc ∑ t ∈ Finset.range r, log (2 * (P.Efun (p t) : ℝ))
      ≤ ∑ t ∈ Finset.range r, (P.ℓQ / 2 * (9 / 16 : ℝ) ^ t + (2 * Lambda13 (P.N : ℝ) + 5)) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [Finset.mem_range] at ht
        exact chain_term hP hL (hb t ht).1 (hj2 t ht) (hb t ht).2
    _ = P.ℓQ / 2 * ∑ t ∈ Finset.range r, (9 / 16 : ℝ) ^ t +
          r * (2 * Lambda13 (P.N : ℝ) + 5) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
    _ ≤ P.ℓQ / 2 * (16 / 7) + r * (2 * Lambda13 (P.N : ℝ) + 5) := by
        have hQ0 : (0 : ℝ) ≤ P.ℓQ / 2 := by
          have hbig : (10 ^ 8 : ℝ) ≤ Lambda23 (P.N : ℝ) := by rw [e2]; nlinarith [hL.U]
          linarith
        have := mul_le_mul_of_nonneg_left (geom_916_le r) hQ0
        linarith
    _ ≤ 8 / 7 * log P.Q0 + 0.01 * Lambda23 P.N := by
        rw [e2]
        set l2 := log (log (P.N : ℝ))
        set l3 := Lambda13 (P.N : ℝ)
        have h1 : (r : ℝ) * (2 * l3 + 5) ≤ 0.65 * l2 * (2 * l3 + 5) :=
          mul_le_mul_of_nonneg_right hr' (by positivity)
        have h2 : 200 * l2 * l3 ≤ Ups (P.N : ℝ) * l3 :=
          mul_le_mul_of_nonneg_right hUl (by positivity)
        have h3 : 5 * l2 ≤ 0.001 * l2 * l3 := by nlinarith
        have h4 : (1 : ℝ) ≤ Ups (P.N : ℝ) * l3 := by nlinarith
        have h5 : 0.65 * l2 * (2 * l3 + 5) = 1.3 * (l2 * l3) + 0.65 * (5 * l2) := by ring
        nlinarith

end Ladder

end Params

end IntegerFactorization
