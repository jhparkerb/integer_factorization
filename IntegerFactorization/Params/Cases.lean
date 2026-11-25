import IntegerFactorization.Params.Tuned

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
  linarith

omit hP hL in
theorem log_eight_le : log (8 : ℝ) ≤ 2.2 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2.2 by norm_num) 6
  simp [Finset.sum_range_succ, Nat.factorial] at this
  linarith

/-- `ln M ∈ [8 Λ_{2/3} − 10, 8 Λ_{2/3} + 12]`. -/
theorem M_log : 8 * Lambda23 (P.N : ℝ) - 10 ≤ log (P.M : ℝ) ∧
    log (P.M : ℝ) ≤ 8 * Lambda23 (P.N : ℝ) + 12 ∧ (1 : ℝ) ≤ P.M := by
  have hΛ := abs_le.1 hP.Λ23h_near
  obtain ⟨hm, -⟩ := m_facts hP hL
  obtain ⟨h0, h1, h2⟩ := expWin_log hP.Mpre_win (by linarith)
  have hM : (P.M : ℝ) = 3 * P.Mpre := by unfold M; push_cast; ring
  have h3 := log_three_le
  have h30 : 0 ≤ log (3 : ℝ) := log_nonneg (by norm_num)
  rw [hM, log_mul (by norm_num) h0.ne']
  refine ⟨by linarith, by linarith, ?_⟩
  have : (1 : ℝ) ≤ P.Mpre := by
    rw [← exp_log h0]; exact one_le_exp (by linarith)
  linarith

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
  have hΛ := abs_le.1 hP.Λ13h_near
  have hl := hL.lam
  set K := exp (2 * (P.Λ13h : ℝ)) / 8
  set S := K * sqrt (q : ℝ)
  have hS : 16 ≤ S := by nlinarith
  have hS0 : 0 < S := by linarith
  have hlogS : log S = 2 * (P.Λ13h : ℝ) - log 8 + log (q : ℝ) / 2 := by
    simp only [S, K]
    rw [log_mul (by positivity) (by positivity), log_div (exp_pos _).ne' (by norm_num), log_exp,
      log_sqrt hq0.le]
  have h8 := log_eight_le
  have h8' : 2 ≤ log (8 : ℝ) := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; have := log_two_gt_d9; push_cast; linarith
  have hE0 : S / 4 ≤ (P.Efun q : ℝ) := by linarith
  have hE1 : (P.Efun q : ℝ) ≤ 3 * S := by linarith
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hlo := log_le_log (by positivity) hE0
  have hhi := log_le_log hEpos hE1
  rw [log_div hS0.ne' (by norm_num)] at hlo
  rw [log_mul (by norm_num) hS0.ne'] at hhi
  have h4 : log (4 : ℝ) ≤ 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; have := log_two_lt_d9; push_cast; linarith
  have h3 := log_three_le
  have hS1000 : (1000 : ℝ) ≤ S / 4 := by
    have : (4000 : ℝ) ≤ K := by
      simp only [K]
      have := quadratic_le_exp_of_nonneg (show 0 ≤ 2 * (P.Λ13h : ℝ) by linarith); nlinarith
    have : K ≤ S := by simp only [S]; nlinarith
    linarith
  exact ⟨by linarith, by linarith, by linarith⟩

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
    exact le_trans (by linarith [add_one_le_exp (1 : ℝ)]) (exp_le_exp.2 hlo)
  have hN : (X : ℝ) ≤ P.N := (log_le_log_iff hX0 hL.N_pos).1 hhi
  exact ⟨by exact_mod_cast h2, by exact_mod_cast hN⟩

/-- `ln Y_k ≥ ln B ≥ 18 Λ_{1/3} − 20`. -/
theorem Yk_ge_B_log (k : ℕ) : 18 * Lambda13 (P.N : ℝ) - 20 ≤ log (P.Y k : ℝ) := by
  obtain ⟨hB1, -, hB0⟩ := B_log hP hL
  exact hB1.trans (log_le_log hB0 (by exact_mod_cast B_le_Y hP hL k))

/-- Upper bound for `ln(M a^d)` with `ln a ≤ ½ ln q + 2Λ_{1/3} + 2`, `ln q ≤ α ln Y_k`. -/
theorem alg_upper {la lq Lk α : ℝ} (hla0 : 0 ≤ la) (hla : la ≤ lq / 2 + 2 * Lambda13 (P.N : ℝ) + 2)
    (hlq0 : 0 ≤ lq) (hlq : lq ≤ α * Lk) (hα : α ≤ 16 / 9 + 1 / 1000)
    (hLk : 18 * Lambda13 (P.N : ℝ) - 20 ≤ Lk) :
    log (P.M : ℝ) + P.d * la ≤ (0.945 + 0.0001) * Ups (P.N : ℝ) * Lk := by
  obtain ⟨hm, e2, -, -⟩ := m_facts hP hL
  obtain ⟨-, hM, -⟩ := M_log hP hL
  obtain ⟨-, hd⟩ := d_near hP hL
  have hU := hL.U
  have hl := hL.lam
  set U := Ups (P.N : ℝ)
  set l3 := Lambda13 (P.N : ℝ)
  have hLk0 : 0 ≤ Lk := by linarith
  have hD0 : 0 ≤ U / 2 + 2 := by linarith
  have h1 : (P.d : ℝ) * la ≤ (U / 2 + 2) * (lq / 2 + 2 * l3 + 2) :=
    mul_le_mul hd hla hla0 hD0
  have h2 : (U / 2 + 2) * (lq / 2) ≤ (U / 2 + 2) * ((16 / 9 + 1 / 1000) * Lk / 2) := by
    apply mul_le_mul_of_nonneg_left _ hD0
    have : α * Lk ≤ (16 / 9 + 1 / 1000) * Lk := mul_le_mul_of_nonneg_right hα hLk0
    linarith
  have h3 : (U / 2 + 2) * (2 * l3 + 2) ≤ (U / 2 + 2) * (0.1113 * Lk) :=
    mul_le_mul_of_nonneg_left (by linarith) hD0
  have h4 : 8 * (U * l3) ≤ 0.4447 * (U * Lk) := by
    have : 8 * l3 ≤ 0.4447 * Lk := by linarith
    nlinarith
  have hULk : 10 ^ 6 * Lk ≤ U * Lk := by nlinarith
  have hLk1 : 10 ^ 5 ≤ Lk := by linarith
  rw [e2] at hM
  nlinarith

/-- Positivity and logarithm of the first coordinate of a box point. -/
theorem a_log {q : ℕ} (hBq : P.B < q) (hqQ : q ≤ P.Q0) {ab : ℤ × ℤ} (hab : ab ∈ P.Bq q) :
    (0 : ℝ) < ab.1 ∧ 0 < ab.1 ∧
    log (q : ℝ) / 2 + 2 * Lambda13 (P.N : ℝ) - 7 ≤ log (ab.1 : ℝ) ∧
    log (ab.1 : ℝ) ≤ log (q : ℝ) / 2 + 2 * Lambda13 (P.N : ℝ) + 2 := by
  obtain ⟨h1, h2, -, -⟩ := box_facts hab
  obtain ⟨hE1, hE2, hE0⟩ := E_log hP hL hBq hqQ
  have ha0 : (0 : ℝ) < ab.1 := by linarith
  have hlo := log_le_log (by positivity) h1
  have hhi := log_le_log ha0 h2
  rw [mul_div_assoc, log_mul (by norm_num) (by positivity)] at hlo
  have h34 : log (3 : ℝ) - log 4 ≥ -1 := by
    have := log_two_lt_d9
    have : 1 ≤ log (3 : ℝ) := by
      rw [le_log_iff_exp_le (by norm_num)]; linarith [exp_one_lt_d9]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; linarith
  rw [log_div (by positivity) (by norm_num)] at hlo
  exact ⟨ha0, by exact_mod_cast ha0, by linarith, by linarith⟩

set_option maxHeartbeats 1000000 in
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
  have hLk0 : 0 < Lk := by linarith
  have hratio := log_ratio hP hL hj hq
  rw [← hYk, div_le_iff₀ hLk0] at hratio
  obtain ⟨-, -, hB0⟩ := B_log hP hL
  have hq0 : (0 : ℝ) < q := lt_trans hB0 (by exact_mod_cast hBq)
  have hlqLk : Lk ≤ lq := by
    apply log_le_log (by exact_mod_cast (show 0 < P.Y k by omega))
    rw [hYk]; exact_mod_cast (ycap_le hP hL hj).trans hq.1.le
  have hlq0 : 0 ≤ lq := by linarith
  have hla0 : 0 ≤ la := by linarith
  have hup := alg_upper hP hL hla0 hla2 hlq0 hratio le_rfl hLkB
  have hLMpos : 0 ≤ log (P.M : ℝ) := log_nonneg hM1
  -- lower bound `d ln a − ln q ≥ (Υ/7) ln Y_k`
  have hdla : (U / 2 - 2) * (lq / 2) ≤ P.d * la :=
    mul_le_mul hd1 (by linarith) (by positivity) (by positivity)
  have hlow : U / 7 * Lk ≤ log (P.M : ℝ) + P.d * la - lq := by
    have : U / 7 * Lk ≤ U / 7 * lq := mul_le_mul_of_nonneg_left hlqLk (by positivity)
    nlinarith
  -- the two scales
  have hM0 : (0 : ℝ) < P.M := by linarith
  have hlogX2 : log (((P.M : ℚ) * (ab.1 : ℚ) ^ P.d : ℚ) : ℝ) = log (P.M : ℝ) + P.d * la := by
    push_cast; rw [log_mul hM0.ne' (by positivity), log_pow]
  have hlogX1 : log (((P.M : ℚ) * (ab.1 : ℚ) ^ P.d / q : ℚ) : ℝ) =
      log (P.M : ℝ) + P.d * la - lq := by
    push_cast; rw [log_div (by positivity) hq0.ne', log_mul hM0.ne' (by positivity), log_pow]
  have hNlog : (0.945 + 0.0001) * U * Lk ≤ log (P.N : ℝ) := by
    rw [e1, e2]
    have : Lk ≤ 0.3344 * (U * Lambda13 (P.N : ℝ)) := by rw [← e2]; linarith
    have hUL : 0 ≤ U * Lk := by positivity
    nlinarith
  set n : ℤ := (P.M : ℤ) * ab.1 ^ P.d
  have hMn : 0 < P.M := by exact_mod_cast (show (0 : ℝ) < P.M by linarith)
  have hn0 : 0 < n := mul_pos (by exact_mod_cast hMn) (pow_pos ha0' _)
  have hnr : ((n : ℤ) : ℝ) = (P.M : ℝ) * (ab.1 : ℝ) ^ P.d := by simp [n]
  have hnlog : log ((n : ℤ) : ℝ) = log (P.M : ℝ) + P.d * la := by
    rw [hnr, log_mul hM0.ne' (by positivity), log_pow]
  have hnN : n ≤ (P.N : ℤ) ^ 2 := by
    have h1 : ((n : ℤ) : ℝ) ≤ P.N := by
      rw [← exp_log (by exact_mod_cast hn0 : (0 : ℝ) < n), ← exp_log hL.N_pos]
      exact exp_le_exp.2 (by linarith)
    have h2 : (P.N : ℝ) ≤ (P.N : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ P.N := by exact_mod_cast le_trans (by norm_num) hP.four_le_N
      nlinarith
    have : ((n : ℤ) : ℝ) ≤ (((P.N : ℤ) ^ 2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hN2 : (P.N : ℕ) ≤ P.N ^ 2 := Nat.le_self_pow (by norm_num) _
  have hc : (0.945 + 0.0001 : ℝ) + 0.001 ≤ 0.96 := by norm_num
  have hU0 : 0 ≤ U := by linarith
  constructor
  · have hX : ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d / q) = (n : ℚ) / (q : ℕ) := by simp [n]
    obtain ⟨hnum, hden⟩ := rat_div_num_den_le n q hn0 (by omega)
    have hXpos : (0 : ℝ) < (((P.M : ℚ) * (ab.1 : ℚ) ^ P.d / q : ℚ) : ℝ) := by
      push_cast; positivity
    obtain ⟨hX2, hXN⟩ := X_range hL hXpos (by rw [hlogX1]; nlinarith) (by rw [hlogX1]; linarith)
    have hqN2 : q ≤ P.N ^ 2 := (hqQ.trans Q0_le_N).trans hN2
    refine (tunedGood_of_ratio hP hL (c := 0.945 + 0.0001) (by norm_num) (by norm_num) hX2 hXN
      (by rw [hX]; exact hnum.trans hnN) (by rw [hX]; exact hden.trans hqN2)
      hk2 hkJ (by rw [hlogX1]; exact hlow)
      (by rw [hlogX1]; linarith)).mono hc hU0
  · have hX : ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d) = ((n : ℤ) : ℚ) := by simp [n]
    have hXpos : (0 : ℝ) < (((P.M : ℚ) * (ab.1 : ℚ) ^ P.d : ℚ) : ℝ) := by
      push_cast; positivity
    obtain ⟨hX2, hXN⟩ := X_range hL hXpos (by rw [hlogX2]; nlinarith) (by rw [hlogX2]; linarith)
    refine (tunedGood_of_ratio hP hL (c := 0.945 + 0.0001) (by norm_num) (by norm_num) hX2 hXN
      (by rw [hX, Rat.num_intCast]; exact hnN)
      (by rw [hX, Rat.den_intCast]; exact Nat.one_le_pow _ _ (by have := hP.four_le_N; omega))
      hk2 hkJ (by rw [hlogX2]; linarith) (by rw [hlogX2]; linarith)).mono hc hU0

end Cases

end Params

end IntegerFactorization
