module

public import IntegerFactorization.Params.Tuned

@[expose] public section

/-!
# Lemma 2.8(4): the three cases

The algebraic case (`X* ∈ {M a^d/q, M a^d}`, `Y_k = y(j)`), the root algebraic subcase
(`X* = M a^d`, `Y_k = Y₂`) and the rational case (`X* = (a g₁ − b g₀)/q₀`, `Y_k = B`), each by
checking the ratio hypotheses of `tunedGood_of_ratio`; and the grid-size bound.
-/

namespace IntegerFactorization

open Real Filter

theorem rat_div_num_den_le (n : ℤ) (m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    ((n : ℚ) / m).num ≤ n ∧ ((n : ℚ) / m).den ≤ m := by
  have hm' : ((m : ℤ) : ℚ) = (m : ℚ) := by push_cast; rfl
  have e : ((n : ℚ) / m) = Rat.divInt n m := by rw [Rat.divInt_eq_div, hm']
  constructor
  · rw [e]
    exact Int.le_of_dvd hn (Rat.num_dvd n (b := (m : ℤ)) (by exact_mod_cast hm.ne'))
  · rw [e]
    have := Int.le_of_dvd (by exact_mod_cast hm) (Rat.den_dvd n m)
    exact_mod_cast this

namespace Params

variable {P : Params}

theorem TunedGood.mono {X : ℚ} {k : ℕ} {b b' : ℝ} (h : P.TunedGood X k b) (hb : b ≤ b')
    (hU : 0 ≤ Ups (P.N : ℝ)) : P.TunedGood X k b' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7.trans (mul_le_mul_of_nonneg_right hb hU), h8, h9⟩

section Cases
variable (hP : P.Spec) (hL : LargeN P.N)
include hP hL

omit hP hL in
theorem log_three_le : log (3 : ℝ) ≤ 1.2 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1.2 by norm_num) 4
  simp [Finset.sum_range_succ, Nat.factorial] at this
  linarith only [this]

omit hP hL in
theorem log_eight_le : log (8 : ℝ) ≤ 2.2 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2.2 by norm_num) 6
  simp [Finset.sum_range_succ, Nat.factorial] at this
  linarith only [this]

/-- `ln M ∈ [8 Λ_{2/3} − 10, 8 Λ_{2/3} + 12]`. -/
theorem M_log : 8 * Lambda23 (P.N : ℝ) - 10 ≤ log (P.M : ℝ) ∧
    log (P.M : ℝ) ≤ 8 * Lambda23 (P.N : ℝ) + 12 ∧ (1 : ℝ) ≤ P.M := by
  have hΛ := abs_le.1 hP.Λ23h_near
  obtain ⟨hm, -⟩ := m_facts hP hL
  obtain ⟨h0, h1, h2⟩ := expWin_log hP.Mpre_win (by linarith only [hΛ, hm])
  have hM : (P.M : ℝ) = 3 * P.Mpre := by unfold M; push_cast; ring
  have h3 := log_three_le
  have h30 : 0 ≤ log (3 : ℝ) := log_nonneg (by norm_num)
  rw [hM, log_mul (by norm_num) h0.ne']
  refine ⟨by linarith only [hΛ, h1, h30], by linarith only [hΛ, h2, h3], ?_⟩
  have : (1 : ℝ) ≤ P.Mpre := by
    rw [← exp_log h0]; exact one_le_exp (by linarith only [hΛ, hm, h1])
  linarith only [h0, this]

/-- Logarithm of `E_q`: `ln E_q = ½ ln q + 2Λ_{1/3} + O(1)`. -/
theorem E_log {q : ℕ} (hBq : P.B < q) (hqQ : q ≤ P.Q0) :
    log (q : ℝ) / 2 + 2 * Lambda13 (P.N : ℝ) - 6 ≤ log (P.Efun q : ℝ) ∧
    log (P.Efun q : ℝ) ≤ log (q : ℝ) / 2 + 2 * Lambda13 (P.N : ℝ) + 2 ∧
    (1000 : ℝ) ≤ P.Efun q := by
  obtain ⟨-, -, hB0⟩ := B_log hP hL
  have hq0 : (0 : ℝ) < q := lt_trans hB0 (by exact_mod_cast hBq)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hs1 : 1 ≤ sqrt (q : ℝ) := by rw [show (1 : ℝ) = sqrt 1 by simp]; exact sqrt_le_sqrt hq1
  obtain ⟨h1, h2⟩ := E_two_sided hP hL hBq hqQ
  have hK := K_ge hP hL
  have hΛ := abs_le.1 (hP.Λ13h_err.trans (show (2⁻¹ : ℝ) ^ 20 ≤ 1 / 100 by norm_num))
  have hl := hL.lam
  set K := exp (2 * (P.Λ13h : ℝ)) / 8
  set S := K * sqrt (q : ℝ)
  have hS : 16 ≤ S := by nlinarith only [hs1, hK]
  have hS0 : 0 < S := by linarith only [hS]
  have hlogS : log S = 2 * (P.Λ13h : ℝ) - log 8 + log (q : ℝ) / 2 := by
    simp only [S, K]
    rw [log_mul (by positivity) (by positivity), log_div (exp_pos _).ne' (by norm_num), log_exp,
      log_sqrt hq0.le]
  have h8 := log_eight_le
  have h8' : 2 ≤ log (8 : ℝ) := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; have := log_two_gt_d9; push_cast;
        linarith only [this]
  have hE0 : S / 4 ≤ (P.Efun q : ℝ) := by linarith only [h1, hS]
  have hE1 : (P.Efun q : ℝ) ≤ 17 * S := by linarith only [h2, hS]
  have hEpos : (0 : ℝ) < P.Efun q := by linarith only [h1, hS]
  have hlo := log_le_log (by positivity) hE0
  have hhi := log_le_log hEpos hE1
  rw [log_div hS0.ne' (by norm_num)] at hlo
  rw [log_mul (by norm_num) hS0.ne'] at hhi
  have h17 : log (17 : ℝ) ≤ 3 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have h2 := two_point_seven_le_exp_one
    have : exp 3 = exp 1 * exp 1 * exp 1 := by rw [← exp_add, ← exp_add]; norm_num
    have h22 : (2.7 : ℝ) * 2.7 ≤ exp 1 * exp 1 := mul_le_mul h2 h2 (by norm_num) (by positivity)
    nlinarith only [this, h22, h2]
  have h4 : log (4 : ℝ) ≤ 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; have := log_two_lt_d9; push_cast;
        linarith only [this]
  have h3 := log_three_le
  have hS1000 : (1000 : ℝ) ≤ S / 4 := by
    have h4000 : (4000 : ℝ) ≤ K := by
      simp only [K]
      have := quadratic_le_exp_of_nonneg (show 0 ≤ 2 * (P.Λ13h : ℝ) by linarith only [hΛ, hl]);
          nlinarith only [hΛ, hl, this]
    have hKS : K ≤ S := by simp only [S]; nlinarith only [hs1, hK]
    linarith only [h4000, hKS]
  exact ⟨by linarith only [hΛ, hlogS, h8, hlo, h4], by linarith only [hΛ, hlogS, h8', hhi, h17],
      by linarith only [h1, hS1000]⟩

omit hP hL in
/-- Coordinates of a point of the box `B_q`. -/
theorem box_facts {q : ℕ} {ab : ℤ × ℤ} (hab : ab ∈ P.Bq q) :
    3 * (P.Efun q : ℝ) / 4 ≤ ab.1 ∧ (ab.1 : ℝ) ≤ P.Efun q ∧
    (P.Efun q : ℝ) / 8 ≤ ab.2 ∧ (ab.2 : ℝ) ≤ P.Efun q / 4 := by
  unfold Bq at hab
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hab
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hab
  have h1' := Int.ceil_le.1 h1
  have h3' := Int.ceil_le.1 h3
  have h4' := Int.le_floor.1 h4
  have h1r : (((3 : ℚ) * P.Efun q / 4 : ℚ) : ℝ) ≤ ((ab.1 : ℚ) : ℝ) := by exact_mod_cast h1'
  have h3r : (((P.Efun q : ℚ) / 8 : ℚ) : ℝ) ≤ ((ab.2 : ℚ) : ℝ) := by exact_mod_cast h3'
  have h4r : ((ab.2 : ℚ) : ℝ) ≤ (((P.Efun q : ℚ) / 4 : ℚ) : ℝ) := by exact_mod_cast h4'
  have h2r : (ab.1 : ℝ) ≤ ((P.Efun q : ℤ) : ℝ) := by exact_mod_cast h2
  push_cast at h1r h3r h4r h2r
  exact ⟨h1r, h2r, h3r, h4r⟩

omit hP in
/-- From logarithmic bounds to `2 ≤ X ≤ N`. -/
theorem X_range {X : ℚ} (hX0 : (0 : ℝ) < X) (hlo : 1 ≤ log (X : ℝ))
    (hhi : log (X : ℝ) ≤ log (P.N : ℝ)) : 2 ≤ X ∧ X ≤ P.N := by
  have h2 : (2 : ℝ) ≤ X := by
    rw [← exp_log hX0]
    exact le_trans (by linarith only [add_one_le_exp (1 : ℝ)]) (exp_le_exp.2 hlo)
  have hN : (X : ℝ) ≤ P.N := (log_le_log_iff hX0 hL.N_pos).1 hhi
  exact ⟨by exact_mod_cast h2, by exact_mod_cast hN⟩

/-- `ln Y_k ≥ ln B ≥ 18 Λ_{1/3} − 20`. -/
theorem Yk_ge_B_log (k : ℕ) : 18 * Lambda13 (P.N : ℝ) - 20 ≤ log (P.Y k : ℝ) := by
  obtain ⟨hB1, -, hB0⟩ := B_log hP hL
  exact hB1.trans (log_le_log hB0 (by exact_mod_cast B_le_Y hP hL k))

/-- Upper bound for `ln(M a^d)` with `ln a ≤ ½ ln q + 2Λ_{1/3} + 2`, `ln q ≤ α ln Y_k`. -/
theorem alg_upper {la lq Lk α : ℝ} (hla0 : 0 ≤ la) (hla : la ≤ lq / 2 + 2 * Lambda13 (P.N : ℝ) + 2)
    (hlq : lq ≤ α * Lk) (hα : α ≤ 16 / 9 + 1 / 1000)
    (hLk : 18 * Lambda13 (P.N : ℝ) - 20 ≤ Lk) :
    log (P.M : ℝ) + P.d * la ≤ (0.945 + 0.0001) * Ups (P.N : ℝ) * Lk := by
  obtain ⟨hm, e2, -, -⟩ := m_facts hP hL
  obtain ⟨-, hM, -⟩ := M_log hP hL
  obtain ⟨-, hd⟩ := d_near hP hL
  have hU := hL.U
  have hl := hL.lam
  set U := Ups (P.N : ℝ)
  set l3 := Lambda13 (P.N : ℝ)
  have hLk0 : 0 ≤ Lk := by linarith only [hLk, hl]
  have hD0 : 0 ≤ U / 2 + 2 := by linarith only [hU]
  have h1 : (P.d : ℝ) * la ≤ (U / 2 + 2) * (lq / 2 + 2 * l3 + 2) :=
    mul_le_mul hd hla hla0 hD0
  have h2 : (U / 2 + 2) * (lq / 2) ≤ (U / 2 + 2) * ((16 / 9 + 1 / 1000) * Lk / 2) := by
    apply mul_le_mul_of_nonneg_left _ hD0
    have : α * Lk ≤ (16 / 9 + 1 / 1000) * Lk := mul_le_mul_of_nonneg_right hα hLk0
    linarith only [hlq, this]
  have h3 : (U / 2 + 2) * (2 * l3 + 2) ≤ (U / 2 + 2) * (0.1113 * Lk) :=
    mul_le_mul_of_nonneg_left (by linarith only [hLk, hl]) hD0
  have h4 : 8 * (U * l3) ≤ 0.4447 * (U * Lk) := by
    have : 8 * l3 ≤ 0.4447 * Lk := by linarith only [hLk, hl]
    nlinarith only [hU, h2, hLk, hl, hla0, hd, hla]
  have hULk : 10 ^ 6 * Lk ≤ U * Lk := by nlinarith only [hU, hLk, hl]
  have hLk1 : 10 ^ 5 ≤ Lk := by linarith only [hLk, hl]
  rw [e2] at hM
  nlinarith only [hM, hLk, hl, h1, h2, h3, h4, hULk]

/-- Positivity and logarithm of the first coordinate of a box point. -/
theorem a_log {q : ℕ} (hBq : P.B < q) (hqQ : q ≤ P.Q0) {ab : ℤ × ℤ} (hab : ab ∈ P.Bq q) :
    (0 : ℝ) < ab.1 ∧ 0 < ab.1 ∧
    log (q : ℝ) / 2 + 2 * Lambda13 (P.N : ℝ) - 7 ≤ log (ab.1 : ℝ) ∧
    log (ab.1 : ℝ) ≤ log (q : ℝ) / 2 + 2 * Lambda13 (P.N : ℝ) + 2 := by
  obtain ⟨h1, h2, -, -⟩ := box_facts hab
  obtain ⟨hE1, hE2, hE0⟩ := E_log hP hL hBq hqQ
  have ha0 : (0 : ℝ) < ab.1 := by linarith only [h1, hE0]
  have hlo := log_le_log (by positivity) h1
  have hhi := log_le_log ha0 h2
  rw [mul_div_assoc, log_mul (by norm_num) (by positivity)] at hlo
  have h34 : log (3 : ℝ) - log 4 ≥ -1 := by
    have h2' := log_two_lt_d9
    have h3' : 1 ≤ log (3 : ℝ) := by
      rw [le_log_iff_exp_le (by norm_num)]; linarith only [exp_one_lt_d9]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; linarith only [h2', h3']
  rw [log_div (by positivity) (by norm_num)] at hlo
  exact ⟨ha0, by exact_mod_cast ha0, by linarith only [hE1, hlo, h34], by linarith only [hE2, hhi]⟩

/-- **L2.8(4)**, algebraic case. -/
theorem alg_case {j q : ℕ} (hj : j < P.J) (hq : P.InBucket j q) {ab : ℤ × ℤ}
    (hab : ab ∈ P.Bq q) :
    P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d / q) (min (j + 2) P.J) 0.96 ∧
    P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d) (min (j + 2) P.J) 0.96 := by
  obtain ⟨hBq, hqQ⟩ := bucket_range hP hL hq
  obtain ⟨ha0, ha0', hla1, hla2⟩ := a_log hP hL hBq hqQ hab
  obtain ⟨hLM1, hLM2, hM1⟩ := M_log hP hL
  obtain ⟨hm, e2, e1, -⟩ := m_facts hP hL
  obtain ⟨hd1, -⟩ := d_near hP hL
  have hJ := four_le_J hP hL
  have hU := hL.U
  have hl := hL.lam
  set k := min (j + 2) P.J with hk
  have hk2 : 2 ≤ k := by omega
  have hkJ : k ≤ P.J := min_le_right _ _
  have hYk : P.Y k = P.ycap j := rfl
  obtain ⟨-, hLkQ, -, -, hY4⟩ := Yk_facts hP hL (k := k)
  have hLkB := Yk_ge_B_log hP hL k
  set Lk := log (P.Y k : ℝ)
  set lq := log (q : ℝ)
  set la := log (ab.1 : ℝ)
  set U := Ups (P.N : ℝ)
  have hLk0 : 0 < Lk := by linarith only [hl, hLkB]
  have hratio := log_ratio hP hL hj hq
  rw [← hYk, div_le_iff₀ hLk0] at hratio
  obtain ⟨-, -, hB0⟩ := B_log hP hL
  have hq0 : (0 : ℝ) < q := lt_trans hB0 (by exact_mod_cast hBq)
  have hlqLk : Lk ≤ lq := by
    apply log_le_log (by exact_mod_cast (show 0 < P.Y k by omega))
    rw [hYk]; exact_mod_cast (ycap_le hP hL hj).trans hq.1.le
  have hlq0 : 0 ≤ lq := by linarith only [hl, hLkB, hlqLk]
  have hla0 : 0 ≤ la := by linarith only [hl, hLkB, hla1, hlqLk]
  have hup := alg_upper hP hL hla0 hla2 hratio le_rfl hLkB
  have hLMpos : 0 ≤ log (P.M : ℝ) := log_nonneg hM1
  -- lower bound `d ln a − ln q ≥ (Υ/7) ln Y_k`
  have hdla : (U / 2 - 2) * (lq / 2) ≤ P.d * la :=
    mul_le_mul hd1 (by linarith only [hl, hla1]) (by positivity) (by positivity)
  have hlow : U / 7 * Lk ≤ log (P.M : ℝ) + P.d * la - lq := by
    have : U / 7 * Lk ≤ U / 7 * lq := mul_le_mul_of_nonneg_left hlqLk (by positivity)
    nlinarith only [hLM1, hm, hLkQ, hratio, hup, hdla, this]
  -- the two scales
  have hM0 : (0 : ℝ) < P.M := by linarith only [hM1]
  have hlogX2 : log (((P.M : ℚ) * (ab.1 : ℚ) ^ P.d : ℚ) : ℝ) = log (P.M : ℝ) + P.d * la := by
    push_cast; rw [log_mul hM0.ne' (by positivity), log_pow]
  have hlogX1 : log (((P.M : ℚ) * (ab.1 : ℚ) ^ P.d / q : ℚ) : ℝ) =
      log (P.M : ℝ) + P.d * la - lq := by
    push_cast; rw [log_div (by positivity) hq0.ne', log_mul hM0.ne' (by positivity), log_pow]
  have hNlog : (0.945 + 0.0001) * U * Lk ≤ log (P.N : ℝ) := by
    rw [e1, e2]
    have : Lk ≤ 0.3344 * (U * Lambda13 (P.N : ℝ)) := by rw [← e2]; linarith only [hm, hLkQ]
    have hUL : 0 ≤ U * Lk := by positivity
    nlinarith only [hl, hLkQ, e2, hU, hm]
  set n : ℤ := (P.M : ℤ) * ab.1 ^ P.d
  have hMn : 0 < P.M := by exact_mod_cast (show (0 : ℝ) < P.M by linarith only [hM1])
  have hn0 : 0 < n := mul_pos (by exact_mod_cast hMn) (pow_pos ha0' _)
  have hnr : ((n : ℤ) : ℝ) = (P.M : ℝ) * (ab.1 : ℝ) ^ P.d := by simp [n]
  have hnlog : log ((n : ℤ) : ℝ) = log (P.M : ℝ) + P.d * la := by
    rw [hnr, log_mul hM0.ne' (by positivity), log_pow]
  have hnN : n ≤ (P.N : ℤ) ^ 2 := by
    have h1 : ((n : ℤ) : ℝ) ≤ P.N := by
      rw [← exp_log (by exact_mod_cast hn0 : (0 : ℝ) < n), ← exp_log hL.N_pos]
      exact exp_le_exp.2 (by linarith only [hup, hNlog, hnlog])
    have h2 : (P.N : ℝ) ≤ (P.N : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ P.N := by exact_mod_cast le_trans (by norm_num) hP.four_le_N
      nlinarith only [this]
    have : ((n : ℤ) : ℝ) ≤ (((P.N : ℤ) ^ 2 : ℤ) : ℝ) := by push_cast; linarith only [h1, h2]
    exact_mod_cast this
  have hN2 : (P.N : ℕ) ≤ P.N ^ 2 := Nat.le_self_pow (by norm_num) _
  have hc : (0.945 + 0.0001 : ℝ) + 0.001 ≤ 0.96 := by norm_num
  have hU0 : 0 ≤ U := by linarith only [hU]
  constructor
  · have hX : ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d / q) = (n : ℚ) / (q : ℕ) := by simp [n]
    obtain ⟨hnum, hden⟩ := rat_div_num_den_le n q hn0 (by omega)
    have hXpos : (0 : ℝ) < (((P.M : ℚ) * (ab.1 : ℚ) ^ P.d / q : ℚ) : ℝ) := by
      push_cast; positivity
    obtain ⟨hX2, hXN⟩ := X_range hL hXpos (by rw [hlogX1]; nlinarith only [hl, hLkB, hlqLk, hup,
        hlow]) (by rw [hlogX1]; linarith only [hl, hLkB, hlqLk, hup, hNlog])
    have hqN2 : q ≤ P.N ^ 2 := (hqQ.trans Q0_le_N).trans hN2
    refine (tunedGood_of_ratio hP hL (c := 0.945 + 0.0001) (by norm_num) (by norm_num) hX2 hXN
      (by rw [hX]; exact hnum.trans hnN) (by rw [hX]; exact hden.trans hqN2)
      hk2 hkJ (by rw [hlogX1]; exact hlow)
      (by rw [hlogX1]; linarith only [hl, hLkB, hlqLk, hup])).mono hc hU0
  · have hX : ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d) = ((n : ℤ) : ℚ) := by simp [n]
    have hXpos : (0 : ℝ) < (((P.M : ℚ) * (ab.1 : ℚ) ^ P.d : ℚ) : ℝ) := by
      push_cast; positivity
    obtain ⟨hX2, hXN⟩ := X_range hL hXpos (by rw [hlogX2]; nlinarith only [hl, hLkB, hlqLk, hup,
        hlow]) (by rw [hlogX2]; linarith only [hup, hNlog])
    refine (tunedGood_of_ratio hP hL (c := 0.945 + 0.0001) (by norm_num) (by norm_num) hX2 hXN
      (by rw [hX, Rat.num_intCast]; exact hnN)
      (by rw [hX, Rat.den_intCast]; exact Nat.one_le_pow _ _ (by have := hP.four_le_N; omega))
      hk2 hkJ (by rw [hlogX2]; linarith only [hl, hLkB, hlqLk, hlow])
          (by rw [hlogX2]; linarith only [hup])).mono hc hU0

/-- `q ∈ (Q₀/2, Q₀]` lies above `B`, and `ln q ∈ [ln Q₀ − 1, ln Q₀]`. -/
theorem top_range {q : ℕ} (hq1 : P.Q0 < 2 * q) (hq2 : q ≤ P.Q0) :
    P.B < q ∧ log (P.Q0 : ℝ) - 1 ≤ log (q : ℝ) ∧ log (q : ℝ) ≤ log (P.Q0 : ℝ) := by
  obtain ⟨h160, hq1', hq2'⟩ := Q0_facts hP hL
  obtain ⟨-, hB2, hB0⟩ := B_log hP hL
  obtain ⟨hm, e2, -, hmU⟩ := m_facts hP hL
  have hl := hL.lam
  have hQ0 : (0 : ℝ) < P.Q0 := by linarith only [h160]
  have hqr : (P.Q0 : ℝ) < 2 * q := by exact_mod_cast hq1
  have hq0 : (0 : ℝ) < q := by linarith only [h160, hqr]
  have hlq : log (P.Q0 : ℝ) - 1 ≤ log (q : ℝ) := by
    have h1 := log_le_log hQ0 hqr.le
    rw [log_mul (by norm_num) hq0.ne'] at h1
    have h2 := log_two_lt_d9; linarith only [h1, h2]
  have hlq2 : log (q : ℝ) ≤ log (P.Q0 : ℝ) := log_le_log hq0 (by exact_mod_cast hq2)
  refine ⟨?_, hlq, hlq2⟩
  have hU := hL.U
  have hUl : 10 ^ 6 * Lambda13 (P.N : ℝ) ≤ Ups (P.N : ℝ) * Lambda13 (P.N : ℝ) :=
    mul_le_mul_of_nonneg_right hU (by linarith only [hl])
  have : log (P.B : ℝ) < log (q : ℝ) := by rw [e2] at hq1'; nlinarith only [hq1', hB2, e2, hmU, hlq,
      hU, hUl]
  have := (log_lt_log_iff hB0 hq0).1 this
  exact_mod_cast this

/-- **L2.8(4)**, root algebraic subcase: `q ∈ (Q₀/2, Q₀]`, `X* = M a^d`, `Y_k = Y₂`. -/
theorem root_case {q : ℕ} (hq1 : P.Q0 < 2 * q) (hq2 : q ≤ P.Q0) {ab : ℤ × ℤ}
    (hab : ab ∈ P.Bq q) : P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d) 2 0.46 := by
  obtain ⟨hBq, hlq1, hlq2⟩ := top_range hP hL hq1 hq2
  obtain ⟨ha0, ha0', hla1, hla2⟩ := a_log hP hL hBq hq2 hab
  obtain ⟨hLM1, hLM2, hM1⟩ := M_log hP hL
  obtain ⟨hm, e2, e1, hmU⟩ := m_facts hP hL
  obtain ⟨hd1, hd2⟩ := d_near hP hL
  obtain ⟨-, hq1', hq2'⟩ := Q0_facts hP hL
  have hQn := abs_le.1 (ℓQ_near hP hL)
  have hJ := four_le_J hP hL
  have hU := hL.U
  have hl := hL.lam
  obtain ⟨hY0, hY1, hY2⟩ := Y_log hP hL (j := 2) (by omega)
  set L2 := log (P.Y 2 : ℝ)
  set lq := log (q : ℝ)
  set la := log (ab.1 : ℝ)
  set U := Ups (P.N : ℝ)
  set l3 := Lambda13 (P.N : ℝ)
  set Q := (P.ℓQ : ℝ)
  rw [e2] at hq1' hq2'
  have hQbig : 10 ^ 4 * l3 ≤ Q := by nlinarith only [hmU, hU, hq1', e2, hQn, hl]
  have hp : (3 / 4 : ℝ) ^ 2 = 9 / 16 := by norm_num
  rw [hp] at hY1 hY2
  have hla0 : 0 ≤ la := by linarith only [hlq1, hmU, hU, hq1', hl, hla1, e2]
  -- upper bound
  have h1 : (P.d : ℝ) * la ≤ (U / 2 + 2) * (lq / 2 + 2 * l3 + 2) :=
    mul_le_mul hd2 hla2 hla0 (by linarith only [hU])
  have h3 : U * lq ≤ U * (Q + 0.01) := mul_le_mul_of_nonneg_left (by linarith only [hlq2, hQn])
      (by linarith only [hU])
  have h4 : U * ((9 / 16) * Q - 2) ≤ U * L2 := mul_le_mul_of_nonneg_left hY1 (by linarith only [hU])
  have h5 : 10 ^ 4 * (U * l3) ≤ U * Q := by
    have := mul_le_mul_of_nonneg_left hQbig (show 0 ≤ U by linarith only [hU]); linarith only [this]
  have h6 : 10 ^ 6 * Q ≤ U * Q := mul_le_mul_of_nonneg_right hU (by linarith only [hmU, hU, hq1',
      e2, hQn])
  have h7 : 10 ^ 4 * U ≤ U * l3 := by nlinarith only [hmU, e2]
  have hup : log (P.M : ℝ) + P.d * la ≤ 0.45 * U * L2 := by nlinarith only [hLM2, hlq2, hmU, hU,
      hq1', e2, hQn, hQbig, h1, h3, h4, h6]
  -- lower bound
  have hdla : (U / 2 - 2) * (lq / 2) ≤ P.d * la :=
    mul_le_mul hd1 (by linarith only [hl, hla1]) (by linarith only [hlq1, hmU, hU, hq1', e2])
        (by linarith only [hd1, hU])
  have h8 : U * (Q - 1.1) ≤ U * lq := mul_le_mul_of_nonneg_left (by linarith only [hlq1, hQn])
      (by linarith only [hU])
  have h9 : U * L2 ≤ U * ((9 / 16) * Q + 2) := mul_le_mul_of_nonneg_left hY2 (by linarith only [hU])
  have hLMpos : 0 ≤ log (P.M : ℝ) := log_nonneg hM1
  have hlow : U / 7 * L2 ≤ log (P.M : ℝ) + P.d * la := by nlinarith only [hLM1, hlq2, hmU, hU, hq1',
      e2, hQn, h6, hdla, h8, h9]
  -- conditions
  have hM0 : (0 : ℝ) < P.M := by linarith only [hM1]
  have hlogX2 : log (((P.M : ℚ) * (ab.1 : ℚ) ^ P.d : ℚ) : ℝ) = log (P.M : ℝ) + P.d * la := by
    push_cast; rw [log_mul hM0.ne' (by positivity), log_pow]
  have hNlog : 0.45 * U * L2 ≤ log (P.N : ℝ) := by
    rw [e1, e2]
    have : L2 ≤ 0.2 * (U * l3) := by linarith only [hmU, hU, hq2', e2, hQn, hY2]
    have hUL : 0 ≤ U * L2 := by nlinarith only [hmU, hU, hq1', e2, hQn, h4, h6]
    nlinarith only [hlq2, hmU, hU, hq2', e2, hdla, h8, h9, hla2, hQn, hQbig, hm, hd2]
  have hMn : 0 < P.M := by exact_mod_cast (show (0 : ℝ) < P.M by linarith only [hM1])
  set n : ℤ := (P.M : ℤ) * ab.1 ^ P.d
  have hn0 : 0 < n := mul_pos (by exact_mod_cast hMn) (pow_pos ha0' _)
  have hnr : ((n : ℤ) : ℝ) = (P.M : ℝ) * (ab.1 : ℝ) ^ P.d := by simp [n]
  have hnN : n ≤ (P.N : ℤ) ^ 2 := by
    have h1 : ((n : ℤ) : ℝ) ≤ P.N := by
      rw [← exp_log (by exact_mod_cast hn0 : (0 : ℝ) < n), ← exp_log hL.N_pos, hnr,
        log_mul hM0.ne' (by positivity), log_pow]
      exact exp_le_exp.2 (by linarith only [hLM2, hlq2, hmU, hU, hq1', e2, hQn, hQbig, h1, h3, h4,
          h6, hNlog])
    have h2 : (P.N : ℝ) ≤ (P.N : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ P.N := by exact_mod_cast le_trans (by norm_num) hP.four_le_N
      nlinarith only [this]
    have : ((n : ℤ) : ℝ) ≤ (((P.N : ℤ) ^ 2 : ℤ) : ℝ) := by push_cast; linarith only [h1, h2]
    exact_mod_cast this
  have hX : ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d) = ((n : ℤ) : ℚ) := by simp [n]
  have hXpos : (0 : ℝ) < (((P.M : ℚ) * (ab.1 : ℚ) ^ P.d : ℚ) : ℝ) := by
    push_cast; positivity
  have hL2pos : 0 < L2 := by linarith only [hmU, hU, hq1', e2, hQn, hY1]
  obtain ⟨hX2, hXN⟩ := X_range hL hXpos (by rw [hlogX2]; nlinarith only [hLM1, hlq2, hmU, hU, hq1',
      e2, hQn, h6, hdla, h8]) (by rw [hlogX2]; linarith only [hLM2, hlq2, hmU, hU, hq1', e2, hQn,
      hQbig, h1, h3, h4, h6, hNlog])
  exact (tunedGood_of_ratio hP hL (c := 0.45) (by norm_num) (by norm_num) hX2 hXN
    (by rw [hX, Rat.num_intCast]; exact hnN)
    (by rw [hX, Rat.den_intCast]; exact Nat.one_le_pow _ _ (by have := hP.four_le_N; omega))
    le_rfl (by omega) (by rw [hlogX2]; linarith only [hLM1, hlq2, hmU, hU, hq1', e2, hQn, h6, hdla,
        h8, h9]) (by rw [hlogX2]; linarith only [hLM2, hlq2, hmU, hU, hq1', e2, hQn, hQbig, h1, h3,
        h4, h6])).mono
    (by norm_num) (by linarith only [hU])

/-- **L2.8(4)**, rational case: `X* = (a g₁ − b g₀)/q₀`, `Y_k = Y_J = B`. -/
theorem rat_case {q₀ : ℕ} (hq1 : P.Q0 < 2 * q₀) (hq2 : q₀ ≤ P.Q0) {ab : ℤ × ℤ}
    (hab : ab ∈ P.Bq q₀) {g₀ g₁ : ℕ} (hg0 : P.G ≤ g₀) (hg0' : g₀ ≤ 2 * P.G) (hg1 : P.G ≤ g₁)
    (hg1' : g₁ ≤ 2 * P.G) :
    P.TunedGood (((ab.1 * g₁ - ab.2 * g₀ : ℤ) : ℚ) / q₀) P.J 0.16 := by
  obtain ⟨hBq, hlq1, hlq2⟩ := top_range hP hL hq1 hq2
  obtain ⟨hb1, hb2, hb3, hb4⟩ := box_facts hab
  obtain ⟨hE1, hE2, hE0⟩ := E_log hP hL hBq hq2
  obtain ⟨hG1, hG2, hG0⟩ := G_log hP hL
  obtain ⟨hm, e2, e1, hmU⟩ := m_facts hP hL
  obtain ⟨-, hq1', hq2'⟩ := Q0_facts hP hL
  obtain ⟨hB1, hB2, hB0⟩ := B_log hP hL
  have hJ := four_le_J hP hL
  have hU := hL.U
  have hl := hL.lam
  set U := Ups (P.N : ℝ)
  set l3 := Lambda13 (P.N : ℝ)
  set m := Lambda23 (P.N : ℝ)
  set E := (P.Efun q₀ : ℝ)
  set Gr := (P.G : ℝ)
  set lq := log (q₀ : ℝ)
  have hg0r : Gr ≤ g₀ := by simp only [Gr]; exact_mod_cast hg0
  have hg0r' : (g₀ : ℝ) ≤ 2 * Gr := by simp only [Gr]; exact_mod_cast hg0'
  have hg1r : Gr ≤ g₁ := by simp only [Gr]; exact_mod_cast hg1
  have hg1r' : (g₁ : ℝ) ≤ 2 * Gr := by simp only [Gr]; exact_mod_cast hg1'
  set n : ℤ := ab.1 * g₁ - ab.2 * g₀
  have hnr : ((n : ℤ) : ℝ) = (ab.1 : ℝ) * g₁ - (ab.2 : ℝ) * g₀ := by simp [n]
  have hb20 : (0 : ℝ) ≤ ab.2 := by linarith only [hb3, hE0]
  have hnlo : E * Gr / 4 ≤ ((n : ℤ) : ℝ) := by
    rw [hnr]
    have h1 : 3 * E / 4 * Gr ≤ (ab.1 : ℝ) * g₁ := mul_le_mul hb1 hg1r (by linarith only [hG0])
        (by linarith only [hb1, hE0])
    have h2 : (ab.2 : ℝ) * g₀ ≤ E / 4 * (2 * Gr) :=
        mul_le_mul hb4 hg0r' (by positivity) (by linarith only [hE0])
    nlinarith only [h1, h2]
  have hnhi : ((n : ℤ) : ℝ) ≤ 2 * E * Gr := by
    rw [hnr]
    have h1 : (ab.1 : ℝ) * g₁ ≤ E * (2 * Gr) := mul_le_mul hb2 hg1r' (by positivity)
        (by linarith only [hE0])
    have h2 : 0 ≤ (ab.2 : ℝ) * g₀ := by positivity
    linarith only [h1, h2]
  have hEG : 0 < E * Gr := by positivity
  have hn0r : (0 : ℝ) < (n : ℤ) := by linarith only [hnlo, hEG]
  have hn0 : 0 < n := by exact_mod_cast hn0r
  have hlogn1 : log E + log Gr - log 4 ≤ log ((n : ℤ) : ℝ) := by
    have := log_le_log (by positivity) hnlo
    rwa [log_div hEG.ne' (by norm_num), log_mul (by linarith only [hE0]) hG0.ne'] at this
  have hlogn2 : log ((n : ℤ) : ℝ) ≤ log E + log Gr + log 2 := by
    have := log_le_log hn0r hnhi
    rw [show 2 * E * Gr = 2 * (E * Gr) by ring, log_mul (by norm_num) hEG.ne',
      log_mul (by linarith only [hE0]) hG0.ne'] at this
    linarith only [this]
  have h4 : log (4 : ℝ) ≤ 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; have := log_two_lt_d9; push_cast;
        linarith only [this]
  have h2 : log (2 : ℝ) ≤ 0.7 := by have := log_two_lt_d9; linarith only [this]
  have hq0 : (0 : ℝ) < q₀ := lt_trans hB0 (by exact_mod_cast hBq)
  have hXr : ((((n : ℤ) : ℚ) / q₀ : ℚ) : ℝ) = ((n : ℤ) : ℝ) / q₀ := by push_cast; rfl
  have hlogX : log ((((n : ℤ) : ℚ) / q₀ : ℚ) : ℝ) = log ((n : ℤ) : ℝ) - lq := by
    rw [hXr, log_div hn0r.ne' hq0.ne']
  set LX := log ((((n : ℤ) : ℚ) / q₀ : ℚ) : ℝ)
  have hYJ : P.Y P.J = P.B := Y_of_ge hP hL le_rfl
  set LB := log (P.B : ℝ)
  rw [e2] at hq1' hq2' hG1 hG2
  have hUl : 10 ^ 6 * l3 ≤ U * l3 := mul_le_mul_of_nonneg_right hU (by linarith only [hl])
  have hUl2 : 10 ^ 4 * U ≤ U * l3 := by nlinarith only [hmU, e2]
  have hXhi : LX ≤ 0.158 * U * LB := by
    have : 0.158 * U * (18 * l3 - 20) ≤ 0.158 * U * LB :=
      mul_le_mul_of_nonneg_left hB1 (by positivity)
    rw [hlogX]; nlinarith only [hU, hq1', hmU, e2, hG2, hlq1, hE2, hlogn2, h2, hUl, this]
  have hXlo : U / 7 * LB ≤ LX := by
    have : U / 7 * LB ≤ U / 7 * (18 * l3 + 20) := mul_le_mul_of_nonneg_left hB2 (by positivity)
    rw [hlogX]; nlinarith only [hU, hl, hq2', hmU, e2, hG1, hlq2, hE1, hlogn1, h4, this]
  -- rational conditions
  obtain ⟨hnum, hden⟩ := rat_div_num_den_le n q₀ hn0 (by omega)
  have hN2 : (P.N : ℕ) ≤ P.N ^ 2 := Nat.le_self_pow (by norm_num) _
  have hlnN : log ((n : ℤ) : ℝ) ≤ log (P.N : ℝ) := by rw [e1, e2]; nlinarith only [hU, hq2', hmU,
      e2, hG2, hlq2, hE2, hlogn2, h2, hUl, hq1']
  have hnN : n ≤ (P.N : ℤ) ^ 2 := by
    have h1 : ((n : ℤ) : ℝ) ≤ P.N := (log_le_log_iff hn0r hL.N_pos).1 hlnN
    have h2 : (P.N : ℝ) ≤ (P.N : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ P.N := by exact_mod_cast le_trans (by norm_num) hP.four_le_N
      nlinarith only [this]
    have : ((n : ℤ) : ℝ) ≤ (((P.N : ℤ) ^ 2 : ℤ) : ℝ) := by push_cast; linarith only [h1, h2]
    exact_mod_cast this
  have hXpos : (0 : ℝ) < ((((n : ℤ) : ℚ) / q₀ : ℚ) : ℝ) := by rw [hXr]; positivity
  have hLB0 : 0 < LB := by linarith only [hl, hB1]
  obtain ⟨hX2, hXN⟩ := X_range hL hXpos (by show 1 ≤ LX; nlinarith only [hU, hl, hq2', hmU, e2, hG1,
      hlq2, hE1, hlogn1, h4, hlogX])
    (by show LX ≤ _; rw [hlogX]; linarith only [hU, hq1', hmU, e2, hlq1, hlnN])
  have hk : log (P.Y P.J : ℝ) = LB := by rw [hYJ]
  exact (tunedGood_of_ratio hP hL (c := 0.158) (by norm_num) (by norm_num) hX2 hXN
    (hnum.trans hnN) (hden.trans ((hq2.trans Q0_le_N).trans hN2)) (by omega) le_rfl
    (by rw [hk]; exact hXlo) (by rw [hk]; exact hXhi)).mono (by norm_num) (by linarith only [hU])

/-- **L2.8(4)**, grid size. -/
theorem grid_size :
    ((P.J - 1) * (P.Lgrid + 1) : ℝ) ≤ 12 * log P.N * log (log P.N) := by
  have hJ := J_le hP hL
  have hJ4 := four_le_J hP hL
  obtain ⟨hq1, hq2, -, -⟩ := crude hP hL
  obtain ⟨hm, e2, e1, -⟩ := m_facts hP hL
  have hΥ := abs_le.1 hP.Υh_near
  have hU := hL.U
  have hl := hL.lam
  have hll := hL.loglog
  set U := Ups (P.N : ℝ)
  set l3 := Lambda13 (P.N : ℝ)
  have hQ0 : (0 : ℚ) ≤ P.ℓQ := by
    have : (0 : ℝ) ≤ P.ℓQ := le_trans (by positivity) hq1
    exact_mod_cast this
  have hucap : (P.ucap : ℝ) ≤ 4 * U + 5 := by
    unfold ucap
    have h := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ 4 * P.Υh by
      have : (0 : ℝ) ≤ P.Υh := by linarith only [hΥ, hU]
      exact_mod_cast (show (0 : ℝ) ≤ ((4 * P.Υh : ℚ) : ℝ) by push_cast; linarith only [hΥ, hU]))
    have : ((⌈4 * P.Υh⌉₊ : ℚ) : ℝ) < ((4 * P.Υh + 1 : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at this; linarith only [hΥ, this]
  have hLg : (P.Lgrid : ℝ) ≤ 6 * P.ucap * P.ℓQ + 1 := by
    unfold Lgrid
    have h := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ 6 * P.ucap * P.ℓQ by positivity)
    have : ((⌈6 * P.ucap * P.ℓQ⌉₊ : ℚ) : ℝ) < ((6 * P.ucap * P.ℓQ + 1 : ℚ) : ℝ) := by
      exact_mod_cast h
    push_cast at this; linarith only [this]
  have hJ1 : (0 : ℝ) ≤ (P.J : ℝ) - 1 := by
    have : (4 : ℝ) ≤ P.J := by exact_mod_cast hJ4
    linarith only [this]
  have hQr : (0 : ℝ) ≤ P.ℓQ := by exact_mod_cast hQ0
  have h1 : (P.Lgrid : ℝ) + 1 ≤ 8.5 * log (P.N : ℝ) := by
    have : 6 * (P.ucap : ℝ) * P.ℓQ ≤ 6 * (4 * U + 5) * (0.35 * U * l3) :=
      mul_le_mul (by linarith only [hucap]) hq2 hQr (by positivity)
    rw [e1, e2]; nlinarith only [hU, hl, hLg, this, hq1, hq2]
  calc ((P.J : ℝ) - 1) * ((P.Lgrid : ℝ) + 1) ≤ (1.2 * log (log (P.N : ℝ))) *
        (8.5 * log (P.N : ℝ)) := mul_le_mul (by linarith only [hJ]) h1 (by positivity)
            (by positivity)
    _ ≤ 12 * log P.N * log (log P.N) := by
        have : 0 ≤ log (P.N : ℝ) * log (log (P.N : ℝ)) := by
          have := hL.logN; positivity
        nlinarith only [this]

end Cases

end Params

end IntegerFactorization
