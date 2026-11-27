import IntegerFactorization.Sec4.FiberParam
import IntegerFactorization.Params

/-!
# L4.2(3)(a): the parameter numerics (PDF p. 31)

`ratio_alg` is the pure algebra of the ratio `X_out / X_in`; `rho_pow_le` and `t_big` are the
asymptotic estimates `n ln(36(d+1)2^R) ≤ 0.45 Λ_{1/3}` and `U_in ≫ q₁`.
-/

namespace IntegerFactorization

open Real

/-- The algebra of `U_out / U_in`: `X_out ≤ 2 ρ^n X_in` with `ρ = 36 (d+1) 2^R`. -/
theorem ratio_alg {D a s W ρ : ℝ} {r R m q Ui Uo : ℕ} (hD : 1 ≤ D) (ha : 0 < a) (hs : 0 < s)
    (has : a * s = 2 ^ r) (hrR : r ≤ R) (hρ : ρ = 36 * D * 2 ^ R)
    (ht : 5 ≤ W / (16 * D * a)) (hUi : Ui = ⌊W / (16 * D * a)⌋₊) (hUo : Uo = ⌈2 * W * s⌉₊)
    (hq : 2 * q ≤ Ui) (hq1 : 1 ≤ q) :
    0 < (2 * Ui + 1 : ℝ) ^ m * ((2 * Ui + 1 : ℝ) / q - 1) ∧
      (2 * Uo + 1 : ℝ) ^ m * ((2 * Uo + 1 : ℝ) / q + 1) ≤
        2 * ρ ^ (m + 1) * ((2 * Ui + 1 : ℝ) ^ m * ((2 * Ui + 1 : ℝ) / q - 1)) := by
  set t := W / (16 * D * a) with htdef
  have hDa : 0 < 16 * D * a := by positivity
  have hW : W = 16 * D * a * t := by rw [htdef]; field_simp
  have h1 : (Ui : ℝ) ≤ t := hUi ▸ Nat.floor_le (by linarith)
  have h2 : t < Ui + 1 := hUi ▸ Nat.lt_floor_add_one t
  have h3 : (Uo : ℝ) < 2 * W * s + 1 := hUo ▸ Nat.ceil_lt_add_one (by
    have : 0 < W := by rw [hW]; positivity
    positivity)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqU : 2 * (q : ℝ) ≤ Ui := by exact_mod_cast hq
  set A : ℝ := 2 * Ui + 1 with hA
  set B : ℝ := 2 * Uo + 1 with hB
  have hP1 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have hPR : (2 : ℝ) ^ r ≤ 2 ^ R := pow_le_pow_right₀ (by norm_num) hrR
  have hAq : 3 * (q : ℝ) ≤ A := by rw [hA]; linarith
  have hAt : 2 * t - 1 ≤ A := by rw [hA]; linarith
  have hBle : B ≤ 64 * D * t * 2 ^ r + 3 := by
    have : 2 * W * s = 32 * D * t * 2 ^ r := by
      rw [hW, ← has]; ring
    rw [hB]; nlinarith only [h3, this]
  have hρA : 64 * D * t * 2 ^ r + 3 ≤ ρ * A := by
    have h4 : 36 * D * 2 ^ r * (2 * t - 1) ≤ 36 * D * 2 ^ R * A := by
      have : 0 ≤ 2 * t - 1 := by linarith
      calc 36 * D * 2 ^ r * (2 * t - 1) ≤ 36 * D * 2 ^ R * (2 * t - 1) := by gcongr
        _ ≤ _ := by gcongr
    have h5 : 4 * D * 2 ^ r ≥ 3 := by nlinarith only [hD, hP1]
    have h6 : 8 * D * 2 ^ r * (t - 5) ≥ 0 := by
      have : 0 ≤ t - 5 := by linarith
      exact mul_nonneg (by positivity) this
    rw [hρ]; nlinarith only [h4, h5, h6]
  have hBρ : B ≤ ρ * A := hBle.trans hρA
  have hρ1 : 1 ≤ ρ := by
    rw [hρ]
    have : (1 : ℝ) ≤ 2 ^ R := one_le_pow₀ (by norm_num)
    nlinarith only [hD, this]
  have hA0 : 0 < A := by linarith
  have hAq0 : 0 < A / q - 1 := by
    have hq0 : (0 : ℝ) < q := by linarith
    rw [sub_pos, lt_div_iff₀ hq0]; linarith
  have hB0 : 0 < B := by rw [hB]; positivity
  refine ⟨by positivity, ?_⟩
  have hq0 : (0 : ℝ) < q := by linarith
  have hfac : B / q + 1 ≤ 2 * ρ * (A / q - 1) := by
    rw [← sub_nonneg]
    have : 2 * ρ * (A / q - 1) - (B / q + 1) = (2 * ρ * (A - q) - (B + q)) / q := by
      field_simp
    rw [this]
    apply div_nonneg _ hq0.le
    nlinarith only [hBρ, hAq, hρ1, hqR]
  calc B ^ m * (B / q + 1) ≤ (ρ * A) ^ m * (2 * ρ * (A / q - 1)) := by
        gcongr
    _ = 2 * ρ ^ (m + 1) * (A ^ m * (A / q - 1)) := by rw [mul_pow, pow_succ]; ring

section Asymptotic

variable {P : Params} (hP : P.Spec) (hL : LargeN P.N)
include hP hL

omit hP in
theorem ups_le_exp : Ups (P.N : ℝ) ≤ exp (log (log (P.N : ℝ)) / 3) := by
  have h1 := hL.one_lt_log
  have hU : 0 < Ups (P.N : ℝ) := Ups_pos h1
  have hll : 1 ≤ log (log (P.N : ℝ)) := by linarith [hL.loglog]
  have e1 := Ups_mul_loglog h1
  have e2 := Lambda13_eq_div h1
  have hcube : Ups (P.N : ℝ) ^ 3 * log (log (P.N : ℝ)) = log (P.N : ℝ) := by
    have : Ups (P.N : ℝ) * log (log (P.N : ℝ)) = log (P.N : ℝ) / Ups (P.N : ℝ) ^ 2 := by
      rw [e1, e2]
    rw [eq_div_iff (by positivity)] at this
    linarith only [this]
  have hle : Ups (P.N : ℝ) ^ 3 ≤ exp (log (log (P.N : ℝ))) := by
    rw [exp_log (by linarith)]
    nlinarith only [hcube, hU, hll, pow_pos hU 3]
  have : exp (log (log (P.N : ℝ)) / 3) ^ 3 = exp (log (log (P.N : ℝ))) := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [← this] at hle
  exact (pow_le_pow_iff_left₀ hU.le (exp_pos _).le (by norm_num)).1 hle

theorem rho_pow_le {R n : ℕ} (hR : R ≤ (P.J + 1) / 2 + 3) (hn : n ≤ P.d + 1) :
    (36 * ((P.d : ℝ) + 1) * 2 ^ R) ^ n ≤ exp (0.45 * Lambda13 (P.N : ℝ)) := by
  have h1 := hL.one_lt_log
  have hU := hL.U
  have hll := hL.loglog
  have hUll := hL.Uloglog
  set U := Ups (P.N : ℝ) with hUdef
  set ll := log (log (P.N : ℝ)) with hlldef
  have hlam : U * ll = Lambda13 (P.N : ℝ) := Ups_mul_loglog h1
  obtain ⟨-, hd2⟩ := Params.d_near hP hL
  set D : ℝ := (P.d : ℝ) + 1 with hD
  have hD1 : 1 ≤ D := by rw [hD]; linarith [(Nat.cast_nonneg P.d : (0 : ℝ) ≤ P.d)]
  have hD2 : D ≤ 0.51 * U := by rw [hD]; norm_num at hU ⊢; linarith
  have hlogD : log D ≤ ll / 3 :=
    (Real.log_le_iff_le_exp (by linarith)).2
      ((by linarith : D ≤ U).trans (ups_le_exp hL))
  have hJ := Params.J_le hP hL
  have hR' : (R : ℝ) ≤ 0.6 * ll + 3.5 := by
    have h2 : (R : ℝ) ≤ (((P.J + 1) / 2 : ℕ) : ℝ) + 3 := by exact_mod_cast hR
    have h3 : (((P.J + 1) / 2 : ℕ) : ℝ) ≤ ((P.J : ℝ) + 1) / 2 := by
      have := Nat.cast_div_le (α := ℝ) (m := P.J + 1) (n := 2)
      push_cast at this; linarith
    linarith
  set ρ : ℝ := 36 * D * 2 ^ R with hρ
  have hρpos : 0 < ρ := by positivity
  have hρ1 : 1 ≤ ρ := by
    have : (1 : ℝ) ≤ 2 ^ R := one_le_pow₀ (by norm_num)
    rw [hρ]; nlinarith only [hD1, this]
  have hl2 := Real.log_two_lt_d9
  have hl36 : log 36 ≤ 4.2 := by
    have : log (36 : ℝ) ≤ log (2 ^ 6) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hlogρ : log ρ ≤ 0.75 * ll + 7 := by
    have : log ρ = log 36 + log D + R * log 2 := by
      rw [hρ, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hl20 : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
    have : (R : ℝ) * log 2 ≤ (0.6 * ll + 3.5) * log 2 := by gcongr
    nlinarith only [this, hl36, hlogD, hl2, hll, hl20, ‹log ρ = _›]
  have hexp : (D : ℝ) * log ρ ≤ 0.45 * Lambda13 (P.N : ℝ) := by
    have hU0 : 0 ≤ U := by linarith
    have h4 : D * log ρ ≤ D * (0.75 * ll + 7) :=
      mul_le_mul_of_nonneg_left hlogρ (by linarith)
    have h5 : D * (0.75 * ll + 7) ≤ 0.51 * U * (0.75 * ll + 7) :=
      mul_le_mul_of_nonneg_right hD2 (by linarith)
    rw [← hlam]
    nlinarith only [h4, h5, hU0, hll]
  calc ρ ^ n ≤ ρ ^ (P.d + 1) := pow_le_pow_right₀ hρ1 hn
    _ = exp ((((P.d + 1 : ℕ) : ℝ)) * log ρ) := by rw [exp_nat_mul, exp_log hρpos]
    _ ≤ exp (0.45 * Lambda13 (P.N : ℝ)) := by
        apply exp_le_exp.2; push_cast; exact hexp

theorem t_big {a W : ℝ} (ha0 : 0 < a) (ha : a ≤ L23 P.N 0.8) (hW : L23 P.N 7.99 ≤ W) :
    5 ≤ W / (16 * ((P.d : ℝ) + 1) * a) ∧
      2 * (P.Q0 : ℝ) + 2 ≤ W / (16 * ((P.d : ℝ) + 1) * a) := by
  have hU := hL.U
  have hlam := hL.lam
  obtain ⟨hs1, hs2⟩ := hL.scales
  obtain ⟨-, hd2⟩ := Params.d_near hP hL
  obtain ⟨hQ1, -, hQ3⟩ := Params.Q0_facts hP hL
  set U := Ups (P.N : ℝ)
  set X := Lambda23 (P.N : ℝ) with hX
  have hXU : U ≤ X := by rw [hs2]; nlinarith only [hU, hlam]
  have hD : 16 * ((P.d : ℝ) + 1) ≤ exp X := by
    have h1 := quadratic_le_exp_of_nonneg (show 0 ≤ U by linarith)
    have h2 : 16 * ((P.d : ℝ) + 1) ≤ 9 * U := by norm_num at hU ⊢; linarith
    have : 9 * U ≤ 1 + U + U ^ 2 / 2 := by nlinarith only [hU]
    exact (h2.trans (this.trans h1)).trans (exp_le_exp.2 hXU)
  have hX0 : (10 : ℝ) ^ 6 ≤ X := le_trans hU hXU
  have hQ0 : 1 ≤ (P.Q0 : ℝ) := by linarith
  have hQ : (P.Q0 : ℝ) ≤ exp (0.3344 * X) := by
    rw [← Real.log_le_iff_le_exp (by linarith)]
    nlinarith only [hQ3, hX0]
  have hden : 16 * ((P.d : ℝ) + 1) * a ≤ exp (1.8 * X) := by
    calc 16 * ((P.d : ℝ) + 1) * a ≤ exp X * exp (0.8 * X) :=
          mul_le_mul hD ha ha0.le (exp_pos _).le
      _ = exp (1.8 * X) := by rw [← exp_add]; ring_nf
  have hdenpos : 0 < 16 * ((P.d : ℝ) + 1) * a := by positivity
  have ht : exp (6.19 * X) ≤ W / (16 * ((P.d : ℝ) + 1) * a) := by
    rw [le_div_iff₀ hdenpos]
    calc exp (6.19 * X) * (16 * ((P.d : ℝ) + 1) * a) ≤ exp (6.19 * X) * exp (1.8 * X) :=
          mul_le_mul_of_nonneg_left hden (exp_pos _).le
      _ = exp (7.99 * X) := by rw [← exp_add]; ring_nf
      _ ≤ W := hW
  have hE : 4 ≤ exp (5.8556 * X) := by
    have := add_one_le_exp (5.8556 * X); linarith
  have hsplit : exp (6.19 * X) = exp (0.3344 * X) * exp (5.8556 * X) := by
    rw [← exp_add]; ring_nf
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ ht
    have := add_one_le_exp (6.19 * X); linarith
  · refine le_trans ?_ ht
    rw [hsplit]
    have := exp_pos (0.3344 * X)
    nlinarith only [hQ, hE, hQ0, this]

theorem X_facts : (10 : ℝ) ^ 6 ≤ Lambda23 (P.N : ℝ) ∧
    10 ^ 6 * Lambda13 (P.N : ℝ) ≤ Lambda23 (P.N : ℝ) ∧ (10 : ℝ) ^ 4 ≤ Lambda13 (P.N : ℝ) := by
  have hU := hL.U
  have hlam := hL.lam
  obtain ⟨-, hs2⟩ := hL.scales
  refine ⟨?_, ?_, hlam⟩
  · rw [hs2]; nlinarith only [hU, hlam]
  · rw [hs2]; nlinarith only [hU, hlam]

theorem Q0_le_exp : (P.Q0 : ℝ) ≤ exp (0.3344 * Lambda23 (P.N : ℝ)) := by
  obtain ⟨hX0, -⟩ := X_facts hP hL
  obtain ⟨-, -, hQ3⟩ := Params.Q0_facts hP hL
  have hQ0 : 0 < (P.Q0 : ℝ) := by
    obtain ⟨hQ1, -, -⟩ := Params.Q0_facts hP hL
    linarith
  rw [← Real.log_le_iff_le_exp hQ0]
  nlinarith only [hQ3, hX0]

theorem d_succ_le_exp : 16 * ((P.d : ℝ) + 1) ≤ exp (Lambda23 (P.N : ℝ)) := by
  have hU := hL.U
  have hlam := hL.lam
  obtain ⟨-, hd2⟩ := Params.d_near hP hL
  obtain ⟨-, hs2⟩ := hL.scales
  set U := Ups (P.N : ℝ)
  set X := Lambda23 (P.N : ℝ) with hX
  have hXU : U ≤ X := by rw [hs2]; nlinarith only [hU, hlam]
  have h1 := quadratic_le_exp_of_nonneg (show 0 ≤ U by linarith)
  have h2 : 16 * ((P.d : ℝ) + 1) ≤ 9 * U := by norm_num at hU ⊢; linarith
  have : 9 * U ≤ 1 + U + U ^ 2 / 2 := by nlinarith only [hU]
  exact (h2.trans (this.trans h1)).trans (exp_le_exp.2 hXU)

theorem Lam0_le : (P.Λ0 : ℝ) ≤ Lambda23 (P.N : ℝ) := by
  obtain ⟨-, hX, hl⟩ := X_facts hP hL
  have hΛ := abs_le.1 (hP.Λ13h_err.trans (show (2⁻¹ : ℝ) ^ 20 ≤ 1 / 100 by norm_num))
  have h1 : (P.Λ0 : ℝ) ≤ 32 * (P.Λ13h : ℝ) + 1 := by
    have : (P.Λ0 : ℚ) ≤ 32 * P.Λ13h + 1 := (Nat.ceil_lt_add_one (by
      have : (0 : ℝ) ≤ P.Λ13h := by linarith [hΛ.1]
      have : (0 : ℚ) ≤ P.Λ13h := by exact_mod_cast this
      positivity)).le
    exact_mod_cast this
  nlinarith only [h1, hΛ.2, hX, hl]

/-- The bound `n 2^{(n+1)/2} q₁ G ≤ L_N(2/3, 3.35)` (the radius of the fundamental parallelepiped
of `Λ_{n,q}`). -/
theorem eta_le
    (hGq : (16 * ((P.d : ℝ) + 1) * ⌈((P.d : ℝ) + 1) * 2 ^ (((P.d : ℝ) + 3) / 2) * P.G⌉₊ : ℝ) ≤
      L23 P.N 3.01)
    {n q1 : ℕ} (hn : n ≤ P.d + 1) (hq : q1 ≤ P.Q0) :
    (n : ℝ) * 2 ^ (((n : ℝ) + 1) / 2) * ((q1 : ℝ) * P.G) ≤ exp (3.35 * Lambda23 (P.N : ℝ)) := by
  obtain ⟨hX0, -⟩ := X_facts hP hL
  have hQ := Q0_le_exp hP hL
  set X := Lambda23 (P.N : ℝ)
  have hnR : (n : ℝ) ≤ P.d + 1 := by exact_mod_cast hn
  have hqR : (q1 : ℝ) ≤ P.Q0 := by exact_mod_cast hq
  have hG0 : (0 : ℝ) ≤ P.G := Nat.cast_nonneg _
  have hpow : (2 : ℝ) ^ (((n : ℝ) + 1) / 2) ≤ 2 ^ (((P.d : ℝ) + 3) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h1 : (n : ℝ) * 2 ^ (((n : ℝ) + 1) / 2) * P.G ≤
      ((P.d : ℝ) + 1) * 2 ^ (((P.d : ℝ) + 3) / 2) * P.G := by
    have := Nat.cast_nonneg (α := ℝ) n
    gcongr
  have h2 := h1.trans (Nat.le_ceil _)
  have hd1 : (1 : ℝ) ≤ (P.d : ℝ) + 1 := by linarith [(Nat.cast_nonneg P.d : (0 : ℝ) ≤ P.d)]
  have hceil : (⌈((P.d : ℝ) + 1) * 2 ^ (((P.d : ℝ) + 3) / 2) * P.G⌉₊ : ℝ) ≤ exp (3.01 * X) := by
    have h3 : (⌈((P.d : ℝ) + 1) * 2 ^ (((P.d : ℝ) + 3) / 2) * P.G⌉₊ : ℝ) ≤
        16 * ((P.d : ℝ) + 1) * ⌈((P.d : ℝ) + 1) * 2 ^ (((P.d : ℝ) + 3) / 2) * P.G⌉₊ := by
      have := Nat.cast_nonneg (α := ℝ) ⌈((P.d : ℝ) + 1) * 2 ^ (((P.d : ℝ) + 3) / 2) * P.G⌉₊
      nlinarith
    exact h3.trans hGq
  have hexp : exp (3.35 * X) = exp (3.01 * X) * exp (0.3344 * X) * exp (0.0056 * X) := by
    rw [← exp_add, ← exp_add]; ring_nf
  have hE1 : 1 ≤ exp (0.0056 * X) := one_le_exp (by positivity)
  calc (n : ℝ) * 2 ^ (((n : ℝ) + 1) / 2) * ((q1 : ℝ) * P.G)
      = ((n : ℝ) * 2 ^ (((n : ℝ) + 1) / 2) * P.G) * q1 := by ring
    _ ≤ exp (3.01 * X) * exp (0.3344 * X) := by
        refine mul_le_mul (h2.trans hceil) (hqR.trans hQ) (Nat.cast_nonneg _) (exp_pos _).le
    _ ≤ exp (3.35 * X) := by
        rw [hexp]
        have := mul_nonneg (exp_pos (3.01 * X)).le (exp_pos (0.3344 * X)).le
        nlinarith only [this, hE1]

end Asymptotic

end IntegerFactorization
