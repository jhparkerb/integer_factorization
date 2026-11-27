import IntegerFactorization.Params.Ladder

/-!
# Lemma 2.8(2) and `ParamsValid(N)`

Bounds for `G`, `M`, `K_ξ`, `W`, `W_cut`, `K_ch`, under `LargeN`.
-/

namespace IntegerFactorization

open Real Filter

namespace Params

variable {P : Params}

/-- `(a / b : ℕ) > a / b − 1`. -/
theorem nat_div_gt (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b - 1 < ((a / b : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := a) hb
  have h' : (a : ℝ) < ((a / b : ℕ) : ℝ) * b + b := by exact_mod_cast h
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hb']; linarith

section Part2
variable (hP : P.Spec) (hL : LargeN P.N)
include hP hL

theorem m_facts : (10 ^ 8 : ℝ) ≤ Lambda23 (P.N : ℝ) ∧
    Lambda23 (P.N : ℝ) = Ups (P.N : ℝ) * Lambda13 (P.N : ℝ) ∧
    log (P.N : ℝ) = Ups (P.N : ℝ) * Lambda23 (P.N : ℝ) ∧
    10 ^ 4 * Ups (P.N : ℝ) ≤ Lambda23 (P.N : ℝ) := by
  obtain ⟨e1, e2⟩ := hL.scales
  have hU := hL.U
  have hl := hL.lam
  refine ⟨by rw [e2]; nlinarith, e2, e1, by rw [e2]; nlinarith⟩

theorem G_log : 3 * Lambda23 (P.N : ℝ) - 5 ≤ log (P.G : ℝ) ∧
    log (P.G : ℝ) ≤ 3 * Lambda23 (P.N : ℝ) + 5 ∧ (0 : ℝ) < P.G := by
  have hΛ := abs_le.1 hP.Λ23h_near
  obtain ⟨hm, -⟩ := m_facts hP hL
  obtain ⟨h0, h1, h2⟩ := expWin_log hP.G_win (by linarith)
  exact ⟨by linarith, by linarith, h0⟩

theorem d_near : Ups (P.N : ℝ) / 2 - 2 ≤ P.d ∧ (P.d : ℝ) ≤ Ups (P.N : ℝ) / 2 + 2 := by
  have hΥ := abs_le.1 hP.Υh_near
  have hU := hL.U
  have hΥ0' : (0 : ℚ) ≤ P.Υh := by
    have : (0 : ℝ) ≤ P.Υh := by linarith
    exact_mod_cast this
  obtain ⟨h1, h2⟩ := d_bounds hΥ0'
  constructor <;> linarith

theorem dJ : P.J + 4 < P.d ∧ 0.49 * Ups (P.N : ℝ) ≤ ((P.d - P.J - 4 : ℕ) : ℝ) := by
  obtain ⟨hd1, -⟩ := d_near hP hL
  have hJ := J_le hP hL
  have hUl := hL.Uloglog
  have hU := hL.U
  have hlt : (P.J : ℝ) + 4 < P.d := by linarith
  have hlt' : P.J + 4 < P.d := by exact_mod_cast hlt
  refine ⟨hlt', ?_⟩
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; linarith

theorem N_lt_G_pow : P.N < P.G ^ (P.d - P.J - 4) := by
  obtain ⟨hG1, -, hG0⟩ := G_log hP hL
  obtain ⟨-, hk⟩ := dJ hP hL
  obtain ⟨hm, -, e1, -⟩ := m_facts hP hL
  have hU := hL.U
  set k := P.d - P.J - 4
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hkey : log (P.N : ℝ) < k * log (P.G : ℝ) := by
    have h1 : 0.49 * Ups (P.N : ℝ) * (3 * Lambda23 (P.N : ℝ) - 5) ≤ k * log (P.G : ℝ) :=
      mul_le_mul hk hG1 (by linarith) hk0
    rw [e1]; nlinarith
  have : (P.N : ℝ) < (P.G : ℝ) ^ k := by
    rw [← exp_log hL.N_pos, ← exp_log (pow_pos hG0 k), log_pow]
    exact exp_lt_exp.2 hkey
  exact_mod_cast this

theorem Kξ_le : (P.Kξ : ℝ) ≤ 3 * exp (30 * (log (log (P.N : ℝ)) + 1) ^ 2) := by
  have hw := (expWin_bounds hP.Kξ_win).2
  have hL2 := abs_le.1 hP.L2h_near
  have hll := hL.loglog
  have hsq : (P.L2h : ℝ) ^ 2 ≤ (log (log (P.N : ℝ)) + 1) ^ 2 := by
    apply pow_le_pow_left₀ (by linarith) (by linarith)
  have := exp_le_exp.2 (show 30 * (P.L2h : ℝ) ^ 2 ≤ 30 * (log (log (P.N : ℝ)) + 1) ^ 2 by
    linarith)
  have := one_le_exp (show 0 ≤ 30 * (P.L2h : ℝ) ^ 2 by positivity)
  linarith

theorem W_ge : exp (7.995 * Lambda23 (P.N : ℝ)) ≤ P.W := by
  obtain ⟨hm, e2, -, -⟩ := m_facts hP hL
  have hΛ := abs_le.1 hP.Λ23h_near
  have hK := Kξ_le hP hL
  have hll := hL.loglog
  have hll2 := hL.lamloglog
  set m := Lambda23 (P.N : ℝ)
  set c := 30 * (log (log (P.N : ℝ)) + 1) ^ 2
  have hMpre := (expWin_bounds hP.Mpre_win).1
  have hK0 : 0 < P.Kξ := by
    have := (expWin_bounds hP.Kξ_win).1
    have := add_one_le_exp (30 * (P.L2h : ℝ) ^ 2)
    have hL2 := abs_le.1 hP.L2h_near
    have : (100 : ℝ) ≤ P.L2h := by linarith
    have : (0 : ℝ) < P.Kξ := by nlinarith
    exact_mod_cast this
  have hdiv := nat_div_gt P.M (6 * P.Kξ) (by omega)
  unfold W
  -- `c` is negligible: `0.005 m ≥ c + 12`
  have hc : c + 12 ≤ 0.005 * m := by
    have : Lambda13 (P.N : ℝ) ≤ m := by rw [e2]; nlinarith [hL.U, hL.lam]
    have : (1 : ℝ) ≤ (log (log (P.N : ℝ)) + 1) ^ 2 := by nlinarith
    simp only [c]; nlinarith
  have hE8 : exp (8 * m - 8) ≤ exp (8 * (P.Λ23h : ℝ)) := exp_le_exp.2 (by linarith)
  have hE6 : (6 : ℝ) ≤ exp (8 * m - 8) := by
    have := add_one_le_exp (8 * m - 8); linarith
  have hM : exp (8 * m - 8) ≤ (P.M : ℝ) := by
    unfold M; push_cast; linarith
  have hsplit : exp (8 * m - 8) = exp (7.995 * m) * exp c * exp (0.005 * m - c - 8) := by
    rw [← exp_add, ← exp_add]; ring_nf
  have h4 : (36 : ℝ) ≤ exp (0.005 * m - c - 8) := by
    have h2 : (2.7 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
    have : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
    have : (36 : ℝ) ≤ exp 4 := by rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num) h2 4]
    exact this.trans (exp_le_exp.2 (by linarith))
  have hec := exp_pos c
  have he7 := exp_pos (7.995 * m)
  have h6K : (6 * P.Kξ : ℕ) ≤ (18 * exp c : ℝ) := by push_cast; linarith
  have h6K0 : (0 : ℝ) < (6 * P.Kξ : ℕ) := by exact_mod_cast (show 0 < 6 * P.Kξ by omega)
  have hq : 2 * exp (7.995 * m) ≤ (P.M : ℝ) / (6 * P.Kξ : ℕ) := by
    rw [le_div_iff₀ h6K0]
    calc 2 * exp (7.995 * m) * ((6 * P.Kξ : ℕ) : ℝ) ≤ 2 * exp (7.995 * m) * (18 * exp c) :=
          mul_le_mul_of_nonneg_left h6K (by positivity)
      _ = exp (7.995 * m) * exp c * 36 := by ring
      _ ≤ exp (7.995 * m) * exp c * exp (0.005 * m - c - 8) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = exp (8 * m - 8) := hsplit.symm
      _ ≤ P.M := hM
  have : (1 : ℝ) ≤ exp (7.995 * m) := one_le_exp (by positivity)
  linarith

theorem Wcut_bounds : exp (6.99 * Lambda23 (P.N : ℝ)) ≤ P.Wcut ∧ 8 * P.Wcut ≤ P.W := by
  obtain ⟨hm, -, -, -⟩ := m_facts hP hL
  have hΛ := abs_le.1 hP.Λ23h_near
  have hW := W_ge hP hL
  set m := Lambda23 (P.N : ℝ)
  have hW0 : (0 : ℝ) < P.W := lt_of_lt_of_le (exp_pos _) hW
  obtain ⟨h1, h2⟩ := expWin_bounds hP.Wcut_win
  rw [exp_sub, exp_log hW0] at h1 h2
  have hE : exp (m - 1) ≤ exp (P.Λ23h : ℝ) := exp_le_exp.2 (by linarith)
  have hE' : exp (P.Λ23h : ℝ) ≤ exp (m + 1) := exp_le_exp.2 (by linarith)
  have hE0 := exp_pos (P.Λ23h : ℝ)
  constructor
  · -- `W_cut ≥ W e^{−m−1}/2 − 1 ≥ e^{6.995 m − 1}/2 − 1 ≥ e^{6.99 m}`
    have h3 : exp (7.995 * m) / exp (m + 1) ≤ (P.W : ℝ) / exp (P.Λ23h : ℝ) :=
      div_le_div₀ hW0.le hW hE0 hE'
    have h4 : exp (7.995 * m) / exp (m + 1) = exp (6.99 * m) * exp (0.005 * m - 1) := by
      rw [← exp_sub, ← exp_add]; ring_nf
    have h5 : (4 : ℝ) ≤ exp (0.005 * m - 1) := by
      have := add_one_le_exp (0.005 * m - 1); linarith
    have h6 := exp_pos (6.99 * m)
    have h7 : 4 * exp (6.99 * m) ≤ exp (6.99 * m) * exp (0.005 * m - 1) := by nlinarith
    have h8 : 1 ≤ exp (6.99 * m) := one_le_exp (by positivity)
    have h9 : (P.W : ℝ) / exp (P.Λ23h : ℝ) / 2 - 1 ≥ exp (6.99 * m) := by linarith
    linarith
  · -- `W_cut ≤ 2 W e^{−(m−1)} + 1 ≤ W/8`
    have h3 : (P.W : ℝ) / exp (P.Λ23h : ℝ) ≤ P.W / exp (m - 1) :=
      div_le_div_of_nonneg_left hW0.le (exp_pos _) hE
    have h5 : (64 : ℝ) ≤ exp (m - 1) := by
      have := add_one_le_exp (m - 1); linarith
    have h6 : (P.W : ℝ) / exp (m - 1) ≤ P.W / 64 :=
        div_le_div_of_nonneg_left hW0.le (by norm_num) h5
    have h7 : (64 : ℝ) ≤ P.W := by
      have := add_one_le_exp (7.995 * m); linarith
    have : (8 * P.Wcut : ℝ) ≤ P.W := by linarith
    exact_mod_cast this

/-- The LLL-slack quantity `16(d+1)⌈(d+1) 2^{(d+3)/2} G⌉` is at most `L(2/3, 3.01)`. -/
theorem lll_slack :
    (16 * (P.d + 1) * ⌈((P.d + 1 : ℝ) * 2 ^ (((P.d : ℝ) + 3) / 2) * P.G)⌉₊ : ℝ) ≤
      L23 P.N 3.01 := by
  obtain ⟨hm, -, -, hmU⟩ := m_facts hP hL
  obtain ⟨-, hG, hG0⟩ := G_log hP hL
  obtain ⟨-, hd⟩ := d_near hP hL
  have hU := hL.U
  set U := Ups (P.N : ℝ)
  set m := Lambda23 (P.N : ℝ)
  have hD : (P.d : ℝ) + 1 ≤ U := by linarith
  have hD' : (P.d : ℝ) + 1 ≤ exp U := hD.trans (by linarith [add_one_le_exp U])
  have hpow : (2 : ℝ) ^ (((P.d : ℝ) + 3) / 2) ≤ exp U := by
    calc (2 : ℝ) ^ (((P.d : ℝ) + 3) / 2) ≤ 2 ^ U :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ exp 1 ^ U := rpow_le_rpow (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)])
          (by linarith)
      _ = exp U := by rw [← exp_mul]; ring_nf
  have hGe : (P.G : ℝ) ≤ exp (3 * m + 5) := by
    rw [← exp_log hG0]; exact exp_le_exp.2 hG
  have hy : (P.d + 1 : ℝ) * 2 ^ (((P.d : ℝ) + 3) / 2) * P.G ≤ exp (2 * U + 3 * m + 5) := by
    rw [show 2 * U + 3 * m + 5 = U + U + (3 * m + 5) by ring, exp_add, exp_add]
    apply mul_le_mul (mul_le_mul hD' hpow (by positivity) (by positivity)) hGe
      (by positivity) (by positivity)
  have hy0 : (0 : ℝ) ≤ (P.d + 1 : ℝ) * 2 ^ (((P.d : ℝ) + 3) / 2) * P.G := by positivity
  have hceil : (⌈((P.d + 1 : ℝ) * 2 ^ (((P.d : ℝ) + 3) / 2) * P.G)⌉₊ : ℝ) ≤
      2 * exp (2 * U + 3 * m + 5) := by
    have := Nat.ceil_lt_add_one hy0
    have := one_le_exp (show 0 ≤ 2 * U + 3 * m + 5 by positivity)
    linarith
  have h32 : (32 : ℝ) ≤ exp 4 := by
    have h2 : (2.7 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
    have : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
    rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num) h2 4]
  unfold L23
  push_cast
  calc (16 * ((P.d : ℝ) + 1) *
        (⌈((P.d + 1 : ℝ) * 2 ^ (((P.d : ℝ) + 3) / 2) * P.G)⌉₊ : ℝ))
      ≤ 16 * exp U * (2 * exp (2 * U + 3 * m + 5)) := by
        apply mul_le_mul (by linarith) hceil (by positivity) (by positivity)
    _ = 32 * (exp U * exp (2 * U + 3 * m + 5)) := by ring
    _ = 32 * exp (3 * U + 3 * m + 5) := by rw [← exp_add]; ring_nf
    _ ≤ exp 4 * exp (3 * U + 3 * m + 5) := by gcongr
    _ = exp (3 * U + 3 * m + 9) := by rw [← exp_add]; ring_nf
    _ ≤ exp (3.01 * m) := exp_le_exp.2 (by linarith)

theorem Kch_le : (P.Kch : ℝ) + 1 ≤ L13 P.N (3 / 5) := by
  have hΛ := abs_le.1 hP.Λ13h_near
  have hl := hL.lam
  have h := (expWin_bounds hP.Kch_win).2
  set l3 := Lambda13 (P.N : ℝ)
  have h1 : exp (8 / 15 * (P.Λ13h : ℝ)) ≤ exp (8 / 15 * l3 + 1) := exp_le_exp.2 (by linarith)
  have h2 : exp (8 / 15 * l3 + 1) * exp 2 ≤ exp (3 / 5 * l3) := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  have h3 : (4 : ℝ) ≤ exp 2 := by
    have h2 : (2.7 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
    have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    nlinarith
  have h4 := exp_pos (8 / 15 * l3 + 1)
  have h5 : (1 : ℝ) ≤ exp (8 / 15 * l3 + 1) := one_le_exp (by positivity)
  unfold L13
  nlinarith

end Part2

end Params

end IntegerFactorization
