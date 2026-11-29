import IntegerFactorization.Sec6.DescentTreeComp

/-!
# The caps' share of the timeout (Lemma 4.6(2), PDF p. 40)

The proof of Lemma 4.6(2) (PDF p. 40): "Exhausting `T_try(q)` trials or hitting any internal
proposal/coin cap has probability at most `e^{−4(ln N)²}`." The caps are those of Definition 6.1
(PDF p. 45): every elementary uniform draw and Bernoulli coin capped at
`T_el = ⌈10(L̂₁+1)²⌉` attempts, the lattice-box draw at `T_box = ⌈10⁴(L̂₁+1)³⌉` proposals.
Over `T_try(q)` trials, a cap is hit with probability
`≤ T_try(q) (T_box · 2 · 2^{−T_el} + (824/825)^{T_box} + 2^{−T_el})` (the draw's timeout,
`boxDrawC_none_le`, and the coin's, §2.1, PDF p. 8). `capTerm_le`: this is at most
`e^{−4(ln N)²}/2` (with `ln N ≥ 10⁴`, `|L̂₁ − ln N| ≤ 1`, `E_q ≤ q ≤ Q₀ ≤ N`,
`T_try(q) ≤ 2 T_try,lo(q)`).
-/

namespace IntegerFactorization

open Real
open scoped ENNReal

theorem capPoly_aux (z : ℝ) (hz : 10 ^ 12 ≤ z) :
    34 * (8 * z) * (2 * 10 ^ 4 * (8 * z) + 4) ≤ z ^ 3 := by
  have h1 : 10 ^ 12 * z ^ 2 ≤ z * z ^ 2 := mul_le_mul_of_nonneg_right hz (sq_nonneg z)
  have h2 : 1 * z ≤ z * z := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e1 : z ^ 3 = z * z ^ 2 := by ring
  have e2 : 34 * (8 * z) * (2 * 10 ^ 4 * (8 * z) + 4) = 43520000 * z ^ 2 + 1088 * z := by ring
  have e3 : z ^ 2 = z * z := by ring
  rw [e1, e2]; rw [e3] at h1 ⊢; linarith

/-- The arithmetic of the caps (real form): see the module docstring. -/
theorem capTerm_real {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hBq : P.B < q)
    (hqQ : q ≤ P.Q0) {κ : ℝ} (hκ : κ = 2 ∨ κ = 2.75) :
    (P.Ttry q κ : ℝ) * ((P.Tbox : ℝ) * (2 * (2⁻¹ : ℝ) ^ P.Tel) + (824 / 825 : ℝ) ^ P.Tbox +
      (2⁻¹ : ℝ) ^ P.Tel) ≤ exp (-4 * log P.N ^ 2) / 2 := by
  set y := log (P.N : ℝ) with hy
  have hy4 : (10 : ℝ) ^ 4 ≤ y := hL.logN
  have hNne : (P.N : ℝ) ≠ 0 := fun h => by rw [hy, h, Real.log_zero] at hy4; norm_num at hy4
  have hN0 : (0 : ℝ) < P.N := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hNne)
  have hNe : (P.N : ℝ) = exp y := (exp_log hN0).symm
  have hy0 : 0 < y := by linarith
  have hN1 : (1 : ℝ) ≤ P.N := by rw [hNe]; exact one_le_exp hy0.le
  set a : ℝ := (P.L1h : ℝ) + 1 with ha
  have hnear := abs_le.1 hP.L1h_near
  have ha1 : y ≤ a := by linarith [hnear.1]
  have ha2 : a ≤ 2 * y := by linarith [hnear.2]
  have ha0 : 0 < a := by linarith
  -- the caps
  have hTel : 10 * a ^ 2 ≤ (P.Tel : ℝ) := Nat.le_ceil _
  have hTb1 : 10 ^ 4 * a ^ 3 ≤ (P.Tbox : ℝ) := Nat.le_ceil _
  have hTb2 : (P.Tbox : ℝ) < 10 ^ 4 * a ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  -- `T_try(q) ≤ 34 a³ N`
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hL13 : 1 ≤ L13 (P.N : ℝ) 6.9 := by
    unfold L13; exact one_le_exp (by nlinarith [hL.lam])
  have hE : (P.Efun q : ℝ) ≤ q := (Params.E_le hP hL hBq hqQ).trans (div_le_self hq0.le hL13)
  have hQN : (q : ℝ) ≤ P.N := by exact_mod_cast hqQ.trans P.Q0_le_N
  have hK : (⌈(P.Efun q : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ) ≤ P.N + 1 := by
    have h1 : (P.Efun q : ℝ) ^ 2 / (31 * q) ≤ q := by
      rw [div_le_iff₀ (by positivity)]
      have : (P.Efun q : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hE 2
      nlinarith
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) by positivity)
    linarith
  have hΛh : 0 ≤ κ * (P.Λ13h : ℝ) := by
    have h1 := (abs_le.1 hP.Λ13h_near).1
    have h2 := hL.lam
    rcases hκ with h | h <;> rw [h] <;> nlinarith
  have hLo : (P.TtryLo q κ : ℝ) ≤ 8 * a ^ 3 * (P.N + 1) + 1 := by
    have e : (P.TtryLo q κ : ℝ) = (⌈8 * a ^ 3 * (⌈(P.Efun q : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ) /
        exp (κ * P.Λ13h)⌉₊ : ℝ) := rfl
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 8 * a ^ 3 *
      (⌈(P.Efun q : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ) / exp (κ * P.Λ13h) by positivity)
    have h2 : 8 * a ^ 3 * (⌈(P.Efun q : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ) / exp (κ * P.Λ13h) ≤
        8 * a ^ 3 * (P.N + 1) := by
      rw [div_le_iff₀ (exp_pos _)]
      have h3 := one_le_exp hΛh
      calc 8 * a ^ 3 * (⌈(P.Efun q : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ) ≤ 8 * a ^ 3 * (P.N + 1) := by
            gcongr
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h3
    rw [e]; linarith
  have hTw : (P.Ttry q κ : ℝ) ≤ 2 * P.TtryLo q κ := by
    have := (hP.Ttry_win q hBq hqQ κ hκ).2
    show (P.Tfun q κ : ℝ) ≤ _
    exact_mod_cast this
  have ha31 : 1 ≤ a ^ 3 := one_le_pow₀ (by linarith)
  have hTt : (P.Ttry q κ : ℝ) ≤ 34 * a ^ 3 * P.N := by nlinarith
  -- the exponentials
  set E := exp (-6 * y ^ 2) with hEd
  have he : (2⁻¹ : ℝ) ^ P.Tel ≤ E := by
    have e1 : (2⁻¹ : ℝ) ^ P.Tel = exp (-((P.Tel : ℝ) * log 2)) := by
      rw [show (2⁻¹ : ℝ) = exp (-log 2) by rw [exp_neg, exp_log (by norm_num)], ← exp_nat_mul]
      ring_nf
    rw [e1, hEd]; apply exp_le_exp.2
    have hya : y ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hy0.le ha1 2
    have h1 : 10 * y ^ 2 ≤ (P.Tel : ℝ) := by linarith
    have h2 : (0.6931471803 : ℝ) < log 2 := Real.log_two_gt_d9
    have h3 : 10 * y ^ 2 * 0.6931471803 ≤ (P.Tel : ℝ) * log 2 :=
      mul_le_mul h1 h2.le (by norm_num) (Nat.cast_nonneg _)
    have h4 : 0 ≤ y ^ 2 := sq_nonneg y
    linarith
  have hr : (824 / 825 : ℝ) ^ P.Tbox ≤ E := by
    have e1 : (824 / 825 : ℝ) ≤ exp (-(1 / 825)) := by
      have := Real.add_one_le_exp (-(1 / 825 : ℝ)); linarith
    calc (824 / 825 : ℝ) ^ P.Tbox ≤ exp (-(1 / 825)) ^ P.Tbox :=
          pow_le_pow_left₀ (by norm_num) e1 _
      _ = exp (-((P.Tbox : ℝ) / 825)) := by rw [← exp_nat_mul]; ring_nf
      _ ≤ E := by
          rw [hEd]; apply exp_le_exp.2
          have h1 : y ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hy0.le ha1 3
          have h2 : y ^ 2 ≤ y ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
          have h3 : 0 ≤ y ^ 2 := sq_nonneg y
          linarith
  have hE0 : 0 < E := exp_pos _
  have hin : (P.Tbox : ℝ) * (2 * (2⁻¹ : ℝ) ^ P.Tel) + (824 / 825 : ℝ) ^ P.Tbox +
      (2⁻¹ : ℝ) ^ P.Tel ≤ (2 * 10 ^ 4 * a ^ 3 + 4) * E := by
    have h1 : (P.Tbox : ℝ) * (2 * (2⁻¹ : ℝ) ^ P.Tel) ≤ (10 ^ 4 * a ^ 3 + 1) * (2 * E) :=
      mul_le_mul hTb2.le (by linarith) (by positivity) (by positivity)
    nlinarith
  -- `4.7·10⁷ y⁶ ≤ y⁹ ≤ e^{2y}`
  have ha3 : a ^ 3 ≤ 8 * y ^ 3 := by
    have := pow_le_pow_left₀ ha0.le ha2 3
    rw [mul_pow] at this; norm_num at this; linarith
  have hy3 : (10 : ℝ) ^ 12 ≤ y ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hy4 3; norm_num at this ⊢; linarith
  have hy9 : y ^ 9 ≤ exp (2 * y) := by
    have h1 := Real.pow_div_factorial_le_exp (2 * y) (by linarith) 10
    rw [div_le_iff₀ (by positivity)] at h1
    have hf : ((10 : ℕ).factorial : ℝ) = 3628800 := by norm_num [Nat.factorial]
    rw [hf, mul_pow] at h1
    have h2 : 0 < y ^ 9 := by positivity
    have h3 : y ^ 10 = y * y ^ 9 := by ring
    have h4 : 10 ^ 4 * y ^ 9 ≤ y * y ^ 9 := mul_le_mul_of_nonneg_right hy4 h2.le
    have h5 : (2 : ℝ) ^ 10 = 1024 := by norm_num
    rw [h3, h5] at h1
    linarith
  have hpoly : 34 * a ^ 3 * (2 * 10 ^ 4 * a ^ 3 + 4) ≤ y ^ 9 := by
    have h1 : 0 ≤ a ^ 3 := by positivity
    have h2 : 34 * a ^ 3 * (2 * 10 ^ 4 * a ^ 3 + 4) ≤
        34 * (8 * y ^ 3) * (2 * 10 ^ 4 * (8 * y ^ 3) + 4) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h3 : y ^ 9 = (y ^ 3) ^ 3 := by ring
    rw [h3]; exact h2.trans (capPoly_aux _ hy3)
  -- assembly
  have hfin : exp (2 * y) * exp y * E * 2 ≤ exp (-4 * y ^ 2) := by
    rw [hEd, ← exp_add, ← exp_add]
    have h2 : (2 : ℝ) ≤ exp (2 * y ^ 2 - 3 * y) := by
      have h3 := Real.add_one_le_exp (2 * y ^ 2 - 3 * y)
      have h4 : 10 ^ 4 * y ≤ y * y := mul_le_mul_of_nonneg_right hy4 hy0.le
      have h5 : y ^ 2 = y * y := by ring
      linarith
    calc exp (2 * y + y + -6 * y ^ 2) * 2 ≤ exp (2 * y + y + -6 * y ^ 2) *
          exp (2 * y ^ 2 - 3 * y) := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      _ = exp (-4 * y ^ 2) := by rw [← exp_add]; ring_nf
  calc (P.Ttry q κ : ℝ) * ((P.Tbox : ℝ) * (2 * (2⁻¹ : ℝ) ^ P.Tel) + (824 / 825 : ℝ) ^ P.Tbox +
        (2⁻¹ : ℝ) ^ P.Tel)
      ≤ (34 * a ^ 3 * P.N) * ((2 * 10 ^ 4 * a ^ 3 + 4) * E) :=
        mul_le_mul hTt hin (by positivity) (by positivity)
    _ = 34 * a ^ 3 * (2 * 10 ^ 4 * a ^ 3 + 4) * exp y * E := by rw [hNe]; ring
    _ ≤ exp (2 * y) * exp y * E := by gcongr; exact hpoly.trans hy9
    _ ≤ exp (-4 * y ^ 2) / 2 := by linarith

/-- **The caps' share of the timeout** (`ℝ≥0∞` form of `capTerm_real`):
`T_try(q) (T_box · 2 · 2^{−T_el} + (824/825)^{T_box} + 2^{−T_el}) ≤ e^{−4(ln N)²}/2`. -/
theorem capTerm_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hBq : P.B < q)
    (hqQ : q ≤ P.Q0) {κ : ℝ} (hκ : κ = 2 ∨ κ = 2.75) :
    (P.Ttry q κ : ℝ≥0∞) * (P.Tbox * (2 * 2⁻¹ ^ P.Tel) + (824 / 825) ^ P.Tbox + 2⁻¹ ^ P.Tel) ≤
      ENNReal.ofReal (exp (-4 * log P.N ^ 2) / 2) := by
  have e2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have e8 : (824 / 825 : ℝ≥0∞) = ENNReal.ofReal (824 / 825) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have e : (P.Ttry q κ : ℝ≥0∞) * (P.Tbox * (2 * 2⁻¹ ^ P.Tel) + (824 / 825) ^ P.Tbox +
      2⁻¹ ^ P.Tel) = ENNReal.ofReal ((P.Ttry q κ : ℝ) * ((P.Tbox : ℝ) *
        (2 * (2⁻¹ : ℝ) ^ P.Tel) + (824 / 825 : ℝ) ^ P.Tbox + (2⁻¹ : ℝ) ^ P.Tel)) := by
    rw [e2, e8, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    simp only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 824 / 825), ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat]
  rw [e]
  exact ENNReal.ofReal_le_ofReal (capTerm_real hP hL hBq hqQ hκ)

end IntegerFactorization
