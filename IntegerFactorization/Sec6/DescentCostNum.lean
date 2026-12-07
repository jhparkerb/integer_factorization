module

public import IntegerFactorization.Sec6.DescentCostNumDef
public import IntegerFactorization.Sec6.CapNumeric
public import IntegerFactorization.Sec6.DescentTraceNum

@[expose] public section

/-!
# The parameter facts behind Lemma 4.6(1) hold for large `N` (PDF pp. 12–14, 39–40)

`DescCtx.num_eventually`: for large `N`, every descent context `X` with `X.C.P.Spec` and
`X.DescHyp` satisfies `X.Num` (Sec6/DescentCostNumDef.lean).
-/

namespace IntegerFactorization

open Real

/-- A natural number at most `3 eˣ + 1`, with `x ≤ ln N − 2` and `N ≥ 2`, is at most `N`. -/
theorem nat_le_of_le_exp {v N : ℕ} {x : ℝ} (hN : 2 ≤ N) (hv : (v : ℝ) ≤ 3 * exp x + 1)
    (hx : x ≤ log N - 2) : v ≤ N := by
  have hN0 : (0 : ℝ) < N := by positivity
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have he2 : 7 * exp (-2) ≤ (1 : ℝ) := by
    have h1 := Real.exp_one_gt_d9
    have h2 : exp (2 : ℝ) = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    have h3 : exp (-2 : ℝ) * exp 2 = 1 := by rw [← exp_add]; norm_num
    have h4 : (0 : ℝ) < exp (-2) := exp_pos _
    nlinarith
  have h1 : exp x ≤ N * exp (-2) := by
    calc exp x ≤ exp (log N - 2) := exp_le_exp.2 hx
      _ = N * exp (-2) := by rw [sub_eq_add_neg, exp_add, exp_log hN0]
  have : (v : ℝ) ≤ N := by nlinarith [exp_pos (-2 : ℝ)]
  exact_mod_cast this

namespace DescCtx


/-- `5 a ≤ N` when `ln a + 10 ≤ ln N`. -/
theorem Params.five_mul_le_of_log {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a)
    (h : log a + 10 ≤ log (N : ℝ)) : 5 * a ≤ (N : ℝ) := by
  have h1 : (11 : ℝ) ≤ exp 10 := by linarith [add_one_le_exp (10 : ℝ)]
  have h2 : exp (log a + 10) ≤ (N : ℝ) := by
    calc exp (log a + 10) ≤ exp (log (N : ℝ)) := exp_le_exp.2 h
      _ = N := exp_log (by exact_mod_cast hN)
  rw [exp_add, exp_log ha] at h2
  nlinarith

/-- `Λ_{2/3} ≤ ln N / 10⁶`. -/
theorem Params.Lambda23_le_log {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    Lambda23 (P.N : ℝ) ≤ log (P.N : ℝ) / 10 ^ 6 := by
  obtain ⟨h8, -, e1, -⟩ := Params.m_facts hP hL
  have hU := hL.U
  rw [le_div_iff₀ (by norm_num), e1]
  nlinarith

theorem Params.num_J_d {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    P.J + 2 ≤ lg P.N ∧ P.d + 3 ≤ lg P.N := by
  have hlg := log_le_lg P.N
  have hlog := hL.logN
  have hU := hL.U
  have hUl : Ups (P.N : ℝ) ≤ log (P.N : ℝ) :=
    Ups_le_log (by linarith [Real.exp_one_lt_d9])
  have hJ := Params.J_le hP hL
  have hUll := hL.Uloglog
  obtain ⟨-, hd2⟩ := Params.d_near hP hL
  constructor
  · have : ((P.J + 2 : ℕ) : ℝ) ≤ (lg P.N : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((P.d + 3 : ℕ) : ℝ) ≤ (lg P.N : ℝ) := by push_cast; linarith
    exact_mod_cast this

theorem Params.num_sizes {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    4 * P.Q0 + 1 ≤ P.N ∧ 2 * P.B ≤ P.Q0 ∧ 2 ≤ P.B ∧ 2 * P.G ≤ P.N ∧ 5 * P.M ≤ P.N := by
  have hN : 0 < P.N := by have := hP.four_le_N; omega
  have hΛ := Params.Lambda23_le_log hP hL
  have hlog := hL.logN
  obtain ⟨hQ1, hQ2, hQ3⟩ := Params.Q0_facts hP hL
  obtain ⟨hB1, hB2, hB0⟩ := Params.B_log hP hL
  obtain ⟨hG1, hG2, hG0⟩ := Params.G_log hP hL
  obtain ⟨hM1, hM2, hM0⟩ := Params.M_log hP hL
  obtain ⟨-, e2, -, -⟩ := Params.m_facts hP hL
  have hU := hL.U
  have hl := hL.lam
  have hQ0 : (0 : ℝ) < P.Q0 := by linarith
  have hG0' : (0 : ℝ) < P.G := hG0
  have hM0' : (0 : ℝ) < P.M := by linarith
  have hΛ0 : 0 ≤ Lambda23 (P.N : ℝ) := by rw [e2]; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := Params.five_mul_le_of_log hN hQ0 (by linarith)
    have : (5 * P.Q0 : ℝ) ≤ P.N := this
    have h : 5 * P.Q0 ≤ P.N := by exact_mod_cast this
    omega
  · have h6 : 10 ^ 6 * Lambda13 (P.N : ℝ) ≤ Lambda23 (P.N : ℝ) := by rw [e2]; nlinarith
    have h2B : (0 : ℝ) < 2 * P.B := by linarith
    have : (2 * P.B : ℝ) ≤ P.Q0 := by
      rw [← Real.log_le_log_iff h2B hQ0, log_mul (by norm_num) hB0.ne']
      linarith [log_two_lt_d9]
    exact_mod_cast this
  · have := Params.B_ge hP hL
    have h : 2 ^ 100 ≤ P.B := this
    omega
  · have := Params.five_mul_le_of_log hN hG0' (by linarith)
    have h : 5 * P.G ≤ P.N := by exact_mod_cast this
    omega
  · have := Params.five_mul_le_of_log hN hM0' (by linarith)
    exact_mod_cast this

theorem Params.num_E {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (h1 : P.B < q)
    (h2 : q ≤ P.Q0) : 8 ≤ P.Efun q ∧ P.Efun q ≤ P.Q0 := by
  obtain ⟨-, -, hE⟩ := Params.E_log hP hL h1 h2
  have hlt := Params.Efun_lt hP hL h1 h2
  have hq : (q : ℝ) ≤ P.Q0 := by exact_mod_cast h2
  constructor
  · have : (8 : ℝ) ≤ P.Efun q := by linarith
    exact_mod_cast this
  · have : (P.Efun q : ℝ) ≤ P.Q0 := by linarith
    exact_mod_cast this

theorem Params.num_Tbox {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    P.Tbox ≤ 10 ^ 6 * lg P.N ^ 3 := by
  have hlg := log_le_lg P.N
  have hlog := hL.logN
  have herr := abs_le.1 hP.L1h_err
  have h25 : (2⁻¹ : ℝ) ^ 25 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1 : (P.L1h : ℝ) + 1 ≤ 2 * log (P.N : ℝ) := by linarith
  have h0 : 0 ≤ (P.L1h : ℝ) + 1 := by linarith
  have h3 : ((P.L1h : ℝ) + 1) ^ 3 ≤ (2 * log (P.N : ℝ)) ^ 3 := pow_le_pow_left₀ h0 h1 3
  have h4 : (2 * log (P.N : ℝ)) ^ 3 ≤ 8 * (lg P.N : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by linarith) hlg 3
    nlinarith
  have : (10 : ℝ) ^ 4 * ((P.L1h : ℝ) + 1) ^ 3 ≤ ((10 ^ 6 * lg P.N ^ 3 : ℕ) : ℝ) := by
    push_cast
    have : (0 : ℝ) ≤ (lg P.N : ℝ) ^ 3 := by positivity
    nlinarith
  exact Nat.ceil_le.2 this

theorem Params.num_u {P : Params} (hP : P.Spec) (hL : LargeN P.N) (Y : ℚ) (k : ℕ)
    (hc : 2 ≤ Y ∧ Y ≤ P.N ∧ 2 ≤ k ∧ k ≤ P.J ∧ 4 ≤ P.Y k ∧ 10 ≤ P.u0raw Y k ∧
      0 ≤ P.ℓstar Y k ∧ P.ℓstar Y k ≤ P.Lgrid) (hY : Y.den ≤ P.N) :
    (P.tuned Y k).1 ≤ lg P.N := by
  obtain ⟨hY2, hYN, hk2, hkJ, h4, -, -, -⟩ := id hc
  have hfst : (P.tuned Y k).1 = (P.u0raw Y k).toNat := by
    unfold Params.tuned; rw [ite_eq_left hc]
  rw [hfst]
  have hlog := hL.logN
  have hlg := log_le_lg P.N
  have hN4 := hP.four_le_N
  have hYnum : Y.num ≤ (P.N : ℤ) ^ 2 := by
    have h1 : (Y : ℚ) * Y.den = Y.num := Rat.mul_den_eq_num Y
    have h2 : (Y.num : ℚ) ≤ (P.N : ℚ) ^ 2 := by
      rw [← h1, sq]
      have : (Y.den : ℚ) ≤ P.N := by exact_mod_cast hY
      have : (0 : ℚ) ≤ Y.den := by positivity
      have : (0 : ℚ) ≤ Y := by linarith
      nlinarith
    exact_mod_cast h2
  have hYd : Y.den ≤ P.N ^ 2 := hY.trans (Nat.le_self_pow (by norm_num) _)
  have hYN2 : Y ≤ (P.N : ℚ) ^ 2 := by
    have : (P.N : ℚ) ≤ (P.N : ℚ) ^ 2 := by
      have : (1 : ℚ) ≤ P.N := by exact_mod_cast (show 1 ≤ P.N by omega)
      nlinarith
    linarith
  obtain ⟨-, hlnY⟩ := hP.lnh_spec Y hY2 hYN2 hYnum hYd
  have hlnY' : (P.lnh Y : ℝ) ≤ log (P.N : ℝ) + 1 := by
    have hη : (2⁻¹ : ℝ) ^ P.Plog ≤ 1 / 100 := Params.eta_le
    have hlY : log (Y : ℝ) ≤ log (P.N : ℝ) := by
      apply log_le_log (by have : (2 : ℚ) ≤ Y := hY2; exact_mod_cast (by linarith : (0 : ℚ) < Y))
      exact_mod_cast hYN
    have := (abs_le.1 hlnY).2
    have hc : ((Y : ℚ) : ℝ) = (Y : ℝ) := rfl
    linarith
  have hYk := (Params.Y_le_Q0 hP hL k).trans (Params.Q0_le_N)
  have hlk := hP.lnh_nat_err_le_hundredth (m := P.Y k) (by omega) hYk
  have hl4 : log 4 ≤ log (P.Y k : ℝ) := log_le_log (by norm_num) (by exact_mod_cast h4)
  have hl4' : (1.38 : ℝ) ≤ log 4 := by
    have : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have hden : (3 : ℝ) ≤ 4 * ((P.lnh (P.Y k) : ℝ) - 1 / 2) := by
    have := (abs_le.1 hlk).1
    linarith
  unfold Params.u0raw
  apply Int.toNat_le.2
  apply Int.ceil_le.2
  have : ((P.lnh Y / (4 * (P.lnh (P.Y k) - 1 / 2)) : ℚ) : ℝ) ≤ ((lg P.N : ℤ) : ℝ) := by
    push_cast
    rw [div_le_iff₀ (by linarith)]
    have : (0 : ℝ) ≤ lg P.N := by positivity
    nlinarith
  exact_mod_cast this

theorem Params.num_tuned {P : Params} (hP : P.Spec) (hL : LargeN P.N) (Y : ℚ) (k : ℕ)
    (hY : Y.den ≤ P.N) (h4Q : 4 * P.Q0 + 1 ≤ P.N) :
    (P.tuned Y k).1 ≤ lg P.N ∧ (P.tuned Y k).2 ≤ P.N := by
  by_cases hc : 2 ≤ Y ∧ Y ≤ P.N ∧ 2 ≤ k ∧ k ≤ P.J ∧ 4 ≤ P.Y k ∧ 10 ≤ P.u0raw Y k ∧
      0 ≤ P.ℓstar Y k ∧ P.ℓstar Y k ≤ P.Lgrid
  · refine ⟨Params.num_u hP hL Y k hc hY, ?_⟩
    obtain ⟨-, -, hk2, hkJ, -, -, h0, hLg⟩ := id hc
    have hsnd : (P.tuned Y k).2 = P.ygrid k (P.ℓstar Y k).toNat := by
      unfold Params.tuned; rw [ite_eq_left hc]
    rw [hsnd]
    have hℓ : (P.ℓstar Y k).toNat ≤ P.Lgrid := Int.toNat_le.2 (by exact_mod_cast hLg)
    obtain ⟨-, hup⟩ := hP.ygrid_win k _ hk2 hkJ hℓ
    have hη : (2⁻¹ : ℝ) ^ P.Plog ≤ 1 / 100 := Params.eta_le
    have hYk : (P.Y k : ℝ) ≤ P.Q0 := by exact_mod_cast Params.Y_le_Q0 hP hL k
    have hY0 : (0 : ℝ) < P.Y k := by
      have : (4 : ℝ) ≤ P.Y k := by obtain ⟨-, -, -, -, h4, -⟩ := hc; exact_mod_cast h4
      linarith
    have hx : log (P.Y k : ℝ) - ((P.ℓstar Y k).toNat : ℝ) / (10 * P.ucap) ≤ log (P.Y k : ℝ) := by
      have : (0 : ℝ) ≤ ((P.ℓstar Y k).toNat : ℝ) / (10 * P.ucap) := by positivity
      linarith
    have hex : exp (log (P.Y k : ℝ) - ((P.ℓstar Y k).toNat : ℝ) / (10 * P.ucap)) ≤ P.Y k := by
      calc _ ≤ exp (log (P.Y k : ℝ)) := exp_le_exp.2 hx
        _ = _ := exp_log hY0
    have hep := exp_pos (log (P.Y k : ℝ) - ((P.ℓstar Y k).toNat : ℝ) / (10 * P.ucap))
    have : (P.ygrid k (P.ℓstar Y k).toNat : ℝ) ≤ 2 * P.Q0 + 1 := by nlinarith
    have h2 : P.ygrid k (P.ℓstar Y k).toNat ≤ 2 * P.Q0 + 1 := by exact_mod_cast this
    omega
  · have : P.tuned Y k = (10, 0) := by unfold Params.tuned; rw [ite_eq_right hc]
    rw [this]
    have hlg : 10 ≤ lg P.N := by
      have := hL.logN
      have h1 := log_le_lg P.N
      have : (10 : ℝ) ≤ lg P.N := by linarith
      exact_mod_cast this
    exact ⟨hlg, Nat.zero_le _⟩

/-- `1/2 < ln̂ Y_k` once `Y_k ≥ 4` (`Y_k ≤ N`). -/
theorem Params.lnh_Yk_gt {P : Params} (hP : P.Spec) (hL : LargeN P.N) (k : ℕ)
    (h4 : 4 ≤ P.Y k) : (1 : ℚ) / 2 < P.lnh (P.Y k) := by
  have hYk := (Params.Y_le_Q0 hP hL k).trans (Params.Q0_le_N)
  have hlk := hP.lnh_nat_err_le_hundredth (m := P.Y k) (by omega) hYk
  have hl4 : log 4 ≤ log (P.Y k : ℝ) := log_le_log (by norm_num) (by exact_mod_cast h4)
  have hl4' : (1.38 : ℝ) ≤ log 4 := by
    have : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have := (abs_le.1 hlk).1
  have h : ((1 : ℚ) / 2 : ℝ) < (P.lnh (P.Y k) : ℝ) := by
    push_cast; linarith
  exact_mod_cast h

/-- `u₀ ∈ [1, lg N]` inside the range guard (`Params.num_u` without the output guard). -/
theorem Params.u0raw_facts {P : Params} (hP : P.Spec) (hL : LargeN P.N) (Y : ℚ) (k : ℕ)
    (hc : 2 ≤ Y ∧ Y ≤ P.N ∧ 2 ≤ k ∧ k ≤ P.J ∧ 4 ≤ P.Y k) (hY : Y.den ≤ P.N) :
    0 < P.u0raw Y k ∧ P.u0raw Y k ≤ lg P.N := by
  obtain ⟨hY2, hYN, hk2, hkJ, h4⟩ := id hc
  have hlog := hL.logN
  have hlg := log_le_lg P.N
  have hN4 := hP.four_le_N
  have hYnum : Y.num ≤ (P.N : ℤ) ^ 2 := by
    have h1 : (Y : ℚ) * Y.den = Y.num := Rat.mul_den_eq_num Y
    have h2 : (Y.num : ℚ) ≤ (P.N : ℚ) ^ 2 := by
      rw [← h1, sq]
      have : (Y.den : ℚ) ≤ P.N := by exact_mod_cast hY
      have : (0 : ℚ) ≤ Y.den := by positivity
      have : (0 : ℚ) ≤ Y := by linarith
      nlinarith
    exact_mod_cast h2
  have hYd : Y.den ≤ P.N ^ 2 := hY.trans (Nat.le_self_pow (by norm_num) _)
  have hYN2 : Y ≤ (P.N : ℚ) ^ 2 := by
    have : (P.N : ℚ) ≤ (P.N : ℚ) ^ 2 := by
      have : (1 : ℚ) ≤ P.N := by exact_mod_cast (show 1 ≤ P.N by omega)
      nlinarith
    linarith
  obtain ⟨-, hlnY⟩ := hP.lnh_spec Y hY2 hYN2 hYnum hYd
  have hη : (2⁻¹ : ℝ) ^ P.Plog ≤ 1 / 100 := Params.eta_le
  have hYr : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY2
  have hlY2 : log 2 ≤ log (Y : ℝ) := log_le_log (by norm_num) hYr
  have hlnYpos : (0 : ℝ) < (P.lnh Y : ℝ) := by
    have := (abs_le.1 hlnY).1
    have h2 : (0.69 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
    have hc : ((Y : ℚ) : ℝ) = (Y : ℝ) := rfl
    linarith
  have hlnY' : (P.lnh Y : ℝ) ≤ log (P.N : ℝ) + 1 := by
    have hlY : log (Y : ℝ) ≤ log (P.N : ℝ) := by
      apply log_le_log (by linarith)
      exact_mod_cast hYN
    have := (abs_le.1 hlnY).2
    have hc : ((Y : ℚ) : ℝ) = (Y : ℝ) := rfl
    linarith
  have hYk := (Params.Y_le_Q0 hP hL k).trans (Params.Q0_le_N)
  have hlk := hP.lnh_nat_err_le_hundredth (m := P.Y k) (by omega) hYk
  have hl4 : log 4 ≤ log (P.Y k : ℝ) := log_le_log (by norm_num) (by exact_mod_cast h4)
  have hl4' : (1.38 : ℝ) ≤ log 4 := by
    have : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have hden : (3 : ℝ) ≤ 4 * ((P.lnh (P.Y k) : ℝ) - 1 / 2) := by
    have := (abs_le.1 hlk).1
    linarith
  unfold Params.u0raw
  constructor
  · apply Int.ceil_pos.2
    have : (0 : ℝ) < ((P.lnh Y / (4 * (P.lnh (P.Y k) - 1 / 2)) : ℚ) : ℝ) := by
      push_cast
      exact div_pos hlnYpos (by linarith)
    exact_mod_cast this
  · apply Int.ceil_le.2
    have : ((P.lnh Y / (4 * (P.lnh (P.Y k) - 1 / 2)) : ℚ) : ℝ) ≤ ((lg P.N : ℤ) : ℝ) := by
      push_cast
      rw [div_le_iff₀ (by linarith)]
      have : (0 : ℝ) ≤ lg P.N := by positivity
      nlinarith
    exact_mod_cast this

/-- `L_grid ≤ 61 (lg N)²`. -/
theorem Params.Lgrid_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    P.Lgrid ≤ 61 * lg P.N ^ 2 := by
  have hu := Params.ucap_le_log hP hL
  have hlg := log_le_lg P.N
  have hlogN := hL.logN
  have hlq := abs_le.1 (Params.ℓQ_near hP hL)
  have hQ0 := (Params.Q0_facts hP hL).1
  have hlogQ : log (P.Q0 : ℝ) ≤ log (P.N : ℝ) :=
    log_le_log (by linarith) (by exact_mod_cast Params.Q0_le_N)
  have hu0 : (0 : ℝ) ≤ P.ucap := Nat.cast_nonneg _
  have hℓ0 : (0 : ℝ) ≤ log (P.N : ℝ) := by linarith
  have hlQ1 : 1 ≤ log (P.Q0 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hm : (P.ucap : ℝ) * (P.ℓQ : ℝ) ≤ (5 * log (P.N : ℝ)) * (log (P.N : ℝ) + 1) :=
    mul_le_mul hu (by linarith [hlq.2]) (by linarith [hlq.1]) (by linarith)
  unfold Params.Lgrid
  apply Nat.ceil_le.2
  have hl1 : (1 : ℝ) ≤ lg P.N := by exact_mod_cast one_le_lg P.N
  have hLL : log (P.N : ℝ) * (log (P.N : ℝ) + 1) ≤ (lg P.N : ℝ) * ((lg P.N : ℝ) + 1) :=
    mul_le_mul hlg (by linarith) (by linarith) (by linarith)
  have key : 6 * (P.ucap : ℝ) * (P.ℓQ : ℝ) ≤ 61 * (lg P.N : ℝ) ^ 2 := by
    nlinarith [hm, hLL, hl1]
  have : ((6 * (P.ucap : ℚ) * P.ℓQ : ℚ) : ℝ) ≤ (((61 * lg P.N ^ 2 : ℕ) : ℚ) : ℝ) := by
    push_cast; exact key
  exact_mod_cast this

/-- The parameter facts `tunedC` uses, for large `N` (`Tuned.Coarse`). -/
theorem Params.tunedCoarse {P : Params} (hP : P.Spec) (hL : LargeN P.N)
    (hPlog : P.Plog ≤ lg P.N) : Tuned.Coarse P (lg P.N) where
  hℓ := one_le_lg _
  hN := LapCost.lt_two_pow_lg P.N
  hPlog1 := by have := Params.Plog_ge (P := P); omega
  hPlog := hPlog
  hκ := hP.κ0h_spec.1
  hκ0 := by
    have h := (abs_le.1 hP.κ0h_spec.2).1
    have hη : (2⁻¹ : ℝ) ^ P.Plog ≤ 1 / 100 := Params.eta_le
    have := Params.κ0_bounds.1
    have : (0 : ℝ) ≤ (P.κ0h : ℝ) := by linarith
    exact_mod_cast this
  hκ1 := by
    have h := (abs_le.1 hP.κ0h_spec.2).2
    have hη : (2⁻¹ : ℝ) ^ P.Plog ≤ 1 / 100 := Params.eta_le
    have := Params.κ0_bounds.2
    have : (P.κ0h : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  hucap0 := by
    unfold Params.ucap
    apply Nat.ceil_pos.2
    have hΥ := abs_le.1 hP.Υh_near
    have : (0 : ℝ) < 4 * (P.Υh : ℝ) := by linarith [hL.U]
    exact_mod_cast this
  hucap := by
    have hu := Params.ucap_le_log hP hL
    have hlg := log_le_lg P.N
    have : (P.ucap : ℝ) ≤ ((5 * lg P.N : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  hY := fun k => (Params.Y_le_Q0 hP hL k).trans Params.Q0_le_N
  hLgrid := Params.Lgrid_le hP hL
  hu0 := fun X k hin hXd => Params.u0raw_facts hP hL X k hin hXd
  hlnY := fun k h4 => Params.lnh_Yk_gt hP hL k h4
  hyg := fun X k hin hXd hout => by
    have h4Q := (Params.num_sizes hP hL).1
    have := (Params.num_tuned hP hL X k hXd h4Q).2
    rw [Tuned.tuned_eq, if_pos hin, if_pos hout] at this
    exact this

/-- `Λ_{1/3}(x) ≤ ln x` for `ln x ≥ 1` (local copy, avoiding a `Sec6/CharStep2` import). -/
theorem Lambda13_le_log_local {x : ℝ} (hx : 1 ≤ log x) (hx0 : 0 < x) :
    Lambda13 x ≤ log x := by
  unfold Lambda13
  have hll0 : 0 ≤ log (log x) := log_nonneg hx
  have hll : log (log x) ≤ log x :=
    (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc log x ^ ((1 : ℝ) / 3) * log (log x) ^ ((2 : ℝ) / 3)
      ≤ log x ^ ((1 : ℝ) / 3) * log x ^ ((2 : ℝ) / 3) := by gcongr
    _ = log x := by rw [← rpow_add (by linarith)]; norm_num

/-- A dyadic rational's numerator and denominator are at most `N` (local copy). -/
theorem dyadic_num_den_le_local {k N : ℕ} {q : ℚ} (hd : IsDyadic k q) (h0 : 0 ≤ q)
    (h : (q : ℝ) * 2 ^ k ≤ N) (hk : 2 ^ k ≤ N) (hN : 0 < N) :
    q.num.natAbs ≤ N ∧ q.den ≤ N := by
  set a : ℤ := (q * 2 ^ k).num with ha
  have hqa : ((a : ℚ)) = q * 2 ^ k := Rat.coe_int_num_of_den_eq_one hd
  have ha0 : 0 ≤ a := by
    have : (0 : ℚ) ≤ a := by rw [hqa]; positivity
    exact_mod_cast this
  have hb0 : ((2 : ℤ) ^ k) ≠ 0 := by positivity
  have hq : q = Rat.divInt a (2 ^ k) := by
    rw [Rat.divInt_eq_div]; push_cast; rw [hqa]; field_simp
  have haN : a.natAbs ≤ N := by
    have h1 : (a : ℝ) ≤ N := by
      have : ((a : ℚ) : ℝ) = (q : ℝ) * 2 ^ k := by rw [hqa]; push_cast; ring
      push_cast at this; rw [this]; exact h
    have h2 : a ≤ (N : ℤ) := by exact_mod_cast h1
    omega
  constructor
  · by_cases hz : a = 0
    · rw [hq, hz, Rat.zero_divInt]; simp
    · have hd := Rat.num_dvd a hb0
      rw [← hq] at hd
      exact (Nat.le_of_dvd (Int.natAbs_pos.2 hz) (Int.natAbs_dvd_natAbs.2 hd)).trans haN
  · have hd := Rat.den_dvd a (2 ^ k)
    rw [← hq] at hd
    have h1 : (q.den : ℤ) ≤ 2 ^ k := Int.le_of_dvd (by positivity) hd
    have h2 : ((2 : ℤ) ^ k) ≤ N := by exact_mod_cast hk
    omega

/-- **The parameter facts hold for large `N`.** -/
theorem num_eventually : ∃ N₀ : ℕ, ∀ X : DescCtx, X.C.P.Spec → N₀ ≤ X.C.N →
    X.Num ∧ (X.DescHyp → X.Tenth) := by
  obtain ⟨N₀, h⟩ := ((lemma_2_8_3.mono fun _ _ h => h.1).and Params.evLargeN)
  obtain ⟨Nbig0, hbig0⟩ := Filter.eventually_atTop.1
    (polylog_le_L13 (10 ^ 10 : ℝ) 3 (δ := 1) (by norm_num))
  refine ⟨max N₀ Nbig0, fun X hP hN => ?_⟩
  have hN₀ : N₀ ≤ X.C.N := le_trans (le_max_left _ _) hN
  have hNbig₀ : Nbig0 ≤ X.C.N := le_trans (le_max_right _ _) hN
  obtain ⟨hlad, hL⟩ := h X.C.P hP hN₀
  obtain ⟨hJ4, hJle, -, -, -, hlad5⟩ := hlad
  have hQ := Params.num_sizes hP hL
  have hJd := Params.num_J_d hP hL
  have hΛlog : Lambda13 (X.C.N : ℝ) ≤ log (X.C.N : ℝ) :=
    Lambda13_le_log_local (by linarith [hL.logN]) (by exact_mod_cast hL.N_pos)
  have hNpos : (0 : ℝ) < X.C.N := hL.N_pos
  have hNbig : 10 ^ 10 * (log (X.C.N : ℝ) + 1) ^ 3 ≤ (X.C.N : ℝ) := by
    have hb := hbig0 X.C.N hNbig₀
    have hexp : exp (1 * Lambda13 (X.C.N : ℝ)) ≤ (X.C.N : ℝ) := by
      calc exp (1 * Lambda13 (X.C.N : ℝ)) = exp (Lambda13 (X.C.N : ℝ)) := by ring_nf
        _ ≤ exp (log (X.C.N : ℝ)) := exp_le_exp.2 hΛlog
        _ = (X.C.N : ℝ) := exp_log hNpos
    exact hb.trans hexp
  have hPlog : X.C.P.Plog ≤ lg X.C.N := by
    have hPl := Params.Plog_le_lam hP hL
    have hll : (X.C.P.Plog : ℝ) ≤ (lg X.C.N : ℝ) := by
      linarith [log_le_lg X.C.N]
    exact_mod_cast hll
  have hL1pos : 0 < X.C.P.L1h := by
    have h := (abs_le.1 hP.L1h_err).1
    have : (0 : ℝ) < X.C.P.L1h := by linarith [hL.logN]
    exact_mod_cast this
  have hΛpos : 0 < X.C.P.Λ13h := by
    have h := (abs_le.1 hP.Λ13h_err).1
    have h1 : (1 : ℝ) ≤ Lambda13 (X.C.N : ℝ) := by
      have := hL.lamloglog
      have : (1 : ℝ) ≤ (log (log (X.C.N : ℝ)) + 1) ^ 2 := one_le_pow₀ (by linarith [hL.loglog])
      linarith
    have : (0 : ℝ) < X.C.P.Λ13h := by linarith
    exact_mod_cast this
  have hdy : ∀ q : ℚ, IsDyadic 30 q → 0 ≤ q → (q : ℝ) ≤ log (X.C.N : ℝ) + 1 →
      q.num.natAbs ≤ X.C.N ∧ q.den ≤ X.C.N := by
    intro q hd hq0 hq
    refine dyadic_num_den_le_local hd hq0 ?_ ?_ (by exact_mod_cast hL.N_pos)
    · have h : (q : ℝ) * 2 ^ 30 ≤ (log (X.C.N : ℝ) + 1) * 2 ^ 30 :=
        mul_le_mul_of_nonneg_right hq (by positivity)
      have h2 : (log (X.C.N : ℝ) + 1) * 2 ^ 30 ≤ (X.C.N : ℝ) := by
        have hl : (10 : ℝ) ^ 4 ≤ log (X.C.N : ℝ) := hL.logN
        have hp : (0 : ℝ) < log (X.C.N : ℝ) + 1 := by linarith
        have hsq : (2 : ℝ) ^ 30 ≤ 10 ^ 10 * (log (X.C.N : ℝ) + 1) ^ 2 := by
          nlinarith [pow_pos hp 2, sq_nonneg (log (X.C.N : ℝ) + 1)]
        nlinarith [hNbig, mul_le_mul_of_nonneg_right hsq hp.le, pow_pos hp 3]
      linarith
    · have : ((2 ^ 30 : ℕ) : ℝ) ≤ (X.C.N : ℝ) := by
        have hl : (10 : ℝ) ^ 4 ≤ log (X.C.N : ℝ) := hL.logN
        have hp : (0 : ℝ) < log (X.C.N : ℝ) + 1 := by linarith
        have hsq : (2 : ℝ) ^ 30 ≤ 10 ^ 10 * (log (X.C.N : ℝ) + 1) ^ 2 := by
          nlinarith [pow_pos hp 2, sq_nonneg (log (X.C.N : ℝ) + 1)]
        have hcube : 10 ^ 10 * (log (X.C.N : ℝ) + 1) ^ 3 ≤ (X.C.N : ℝ) := hNbig
        have h1 : (1 : ℝ) ≤ log (X.C.N : ℝ) + 1 := by linarith
        have hle : (2 : ℝ) ^ 30 ≤ 10 ^ 10 * (log (X.C.N : ℝ) + 1) ^ 3 := by
          nlinarith [hsq, pow_pos hp 2, pow_pos hp 3, h1]
        have hle' : ((2 ^ 30 : ℕ) : ℝ) ≤ 10 ^ 10 * (log (X.C.N : ℝ) + 1) ^ 3 := by
          exact_mod_cast hle
        exact hle'.trans hcube
      exact_mod_cast this
  have hL1rat : X.C.P.L1h.num.natAbs ≤ X.C.N ∧ X.C.P.L1h.den ≤ X.C.N := by
    have hq0 : (0 : ℚ) ≤ X.C.P.L1h := by exact_mod_cast hL1pos.le
    have hq1 : (X.C.P.L1h : ℝ) ≤ log (X.C.N : ℝ) + 1 := by
      linarith [(abs_le.1 hP.L1h_err).2]
    exact hdy _ hP.dyadic.1 hq0 hq1
  have hΛrat : X.C.P.Λ13h.num.natAbs ≤ X.C.N ∧ X.C.P.Λ13h.den ≤ X.C.N := by
    have hq0 : (0 : ℚ) ≤ X.C.P.Λ13h := by exact_mod_cast hΛpos.le
    have hq1 : (X.C.P.Λ13h : ℝ) ≤ log (X.C.N : ℝ) + 1 := by
      linarith [(abs_le.1 hP.Λ13h_err).2]
    exact hdy _ hP.dyadic.2.2.1 hq0 hq1
  have hL1le : (X.C.P.L1h : ℝ) ≤ lg X.C.N + 1 := by
    have h := (abs_le.1 hP.L1h_err).2
    linarith [log_le_lg X.C.N]
  have hΛle : (X.C.P.Λ13h : ℝ) ≤ lg X.C.N + 1 := by
    have h := (abs_le.1 hP.Λ13h_err).2
    linarith [log_le_lg X.C.N,
      Lambda13_le_log_local (by linarith [hL.logN]) (by exact_mod_cast hL.N_pos)]
  refine ⟨?_, fun hD => ?_⟩
  swap
  · obtain ⟨hC, hc₁, hc₂⟩ := hD
    refine ⟨fun q h1 h2 w hw ι => ?_, fun q h1 h2 w hw => ?_⟩
    · cases ι
      · exact X.C.f_le_tenth hP hL hC h1 h2 hw hc₁
      · exact X.C.f_le_tenth hP hL hC h1 h2 hw hc₂
    · obtain ⟨⟨-, -, -, -, hg1, -⟩, -⟩ := hC
      exact Params.nrat_le_tenth hP hL hg1 h1 h2 hw
  refine {
    four_le_J := hJ4
    J_le := hJd.1
    d_le := hJd.2
    Q0_le := hQ.1
    two_B_le := hQ.2.1
    B_ge := hQ.2.2.1
    E_rng := fun q h1 h2 => Params.num_E hP hL h1 h2
    G_le := hQ.2.2.2.1
    coef_le := ?_
    M_pos := by
      have : (1 : ℝ) ≤ X.C.P.M := (Params.M_log hP hL).2.2
      exact_mod_cast this
    Q0sq := Params.Q0sq_le_tenth hP hL
    tuned_le := fun Y k hY => Params.num_tuned hP hL Y k hY hQ.1
    ladder := hlad5
    bucket_eq := fun j q hj hq => Params.bucket_eq hP hL hj hq
    ycap_le := fun j => by unfold Params.ycap; exact Params.Y_le_Q0 hP hL _
    Y_anti := fun i j hij hj => Params.Y_anti hP hL hij hj
    H0_le := by
      have h1 := Params.H0_lt_B hP hL; have h2 := hQ.1; have h3 := hQ.2.1
      show X.C.P.H0 ≤ X.C.P.N; omega
    Tel_pos := Params.one_le_Tel hP (by linarith [hL.logN])
    Tbox_le := Params.num_Tbox hP hL
    L13_le := ?_
    Ttry_le := ?_
    Mwed_le := ?_
    Plog_le_lg := hPlog
    Nbig := hNbig
    L1h_pos := hL1pos
    Λ13h_pos := hΛpos
    L1h_le_lg := hL1le
    Λ13h_le_lg := hΛle
    L1h_rat := hL1rat
    Λ13h_rat := hΛrat
    L1h_dyadic := hP.dyadic.1
    Λ13h_dyadic := hP.dyadic.2.2.1
    tuned_coarse := Params.tunedCoarse hP hL hPlog }
  · have h6 : 6 * X.C.P.W ≤ X.C.P.M := X.C.six_W_le_M
    have hM1 := (Params.M_log hP hL).2.2
    have : (1 : ℝ) ≤ X.C.P.M := hM1
    have : 1 ≤ X.C.P.M := by exact_mod_cast this
    have := hQ.2.2.2.2
    have hM3 : X.C.P.M = 3 * X.C.P.Mpre := rfl
    show X.C.P.M + 6 * X.C.P.W + 4 ≤ X.C.P.N
    omega
  · have hΛ := Params.Lambda23_le_log hP hL
    obtain ⟨h8, e2, -, -⟩ := Params.m_facts hP hL
    have hU := hL.U
    have hl := hL.lam
    have h13 : Lambda13 (X.C.P.N : ℝ) ≤ Lambda23 (X.C.P.N : ℝ) := by rw [e2]; nlinarith
    have hN0 : (0 : ℝ) < X.C.P.N := hL.N_pos
    show exp (2.05 * Lambda13 (X.C.P.N : ℝ)) ≤ (X.C.P.N : ℝ)
    calc exp (2.05 * Lambda13 (X.C.P.N : ℝ)) ≤ exp (log (X.C.P.N : ℝ)) :=
          exp_le_exp.2 (by nlinarith)
      _ = _ := exp_log hN0
  · intro q h1 h2 κ hκ
    exact Params.Ttry_le_L13 hP hL h1 h2 hκ
  · -- `M_wed ≤ 3 exp(45 L̂₂²) + 1`, `45 L̂₂² ≤ 46 (ln ln N)² ≤ Λ_{1/3}(N) ≤ ln N / 10⁶`
    have hΛ := Params.Lambda23_le_log hP hL
    obtain ⟨h8, e2, -, -⟩ := Params.m_facts hP hL
    have hU := hL.U
    have hl := hL.lam
    have h13 : Lambda13 (X.C.P.N : ℝ) ≤ Lambda23 (X.C.P.N : ℝ) := by rw [e2]; nlinarith
    have hΛs : Lambda13 (X.C.P.N : ℝ) ≤ log (X.C.P.N : ℝ) / 10 ^ 6 := h13.trans hΛ
    have hℓ : 10 ^ 4 ≤ log (X.C.P.N : ℝ) := hL.logN
    have hL2 := (Params.L2h_sq_bounds hP hL).2
    have hll := hL.lamloglog
    have hll0 := hL.loglog
    have hlsq : log (log (X.C.P.N : ℝ)) ^ 2 ≤ (log (log (X.C.P.N : ℝ)) + 1) ^ 2 := by
      nlinarith only [hll0]
    have hN2 : 2 ≤ X.C.P.N := by
      have := hQ.1; have := hQ.2.1; have := hQ.2.2.1; omega
    have h := (Params.expWin_bounds hP.Mwed_win).2
    exact nat_le_of_le_exp hN2 (h.trans (by linarith [exp_pos (45 * (X.C.P.L2h : ℝ) ^ 2)]))
      (by linarith only [hL2, hlsq, hll, hΛs, hℓ])

end DescCtx

end IntegerFactorization
