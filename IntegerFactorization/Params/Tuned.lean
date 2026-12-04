module

public import IntegerFactorization.Params.Part2

@[expose] public section

/-!
# Lemma 2.8(4): the tuned smoothness grid

The generic tuning lemma `tunedGood_of_ratio`: whenever `Υ/7 ≤ ln X*/ln Y_k ≤ c Υ`, the
assignment of Definition 2.7(3) produces parameters with `TunedGood X* k (c + 0.001)`.
-/

namespace IntegerFactorization

open Real Filter

namespace Params

variable {P : Params}

/-! ### Fine precision -/

theorem two_pow_ge_exp_half (n : ℕ) : exp ((n : ℝ) / 2) ≤ (2 : ℝ) ^ n := by
  calc exp ((n : ℝ) / 2) = exp (1 / 2) ^ n := by rw [← exp_nat_mul]; ring_nf
    _ ≤ 2 ^ n := pow_le_pow_left₀ (exp_pos _).le exp_half_le_two n

theorem eta_le_exp (n : ℕ) : (2 : ℝ)⁻¹ ^ n ≤ exp (-((n : ℝ) / 2)) := by
  rw [inv_pow, exp_neg]
  exact inv_anti₀ (exp_pos _) (two_pow_ge_exp_half n)

theorem exp_neg_le_eta (n : ℕ) {x : ℝ} (hx : (n : ℝ) ≤ x) : exp (-x) ≤ (2 : ℝ)⁻¹ ^ n := by
  rw [inv_pow, exp_neg]
  apply inv_anti₀ (by positivity)
  calc (2 : ℝ) ^ n ≤ exp 1 ^ n := pow_le_pow_left₀ (by norm_num)
        (by linarith only [add_one_le_exp (1 : ℝ)]) n
    _ = exp n := by rw [← exp_nat_mul, mul_one]
    _ ≤ exp x := exp_le_exp.2 hx

/-- Logarithm of a rounded exponential, to precision `4 · 2^{-P_log}`, once `x ≥ P_log`. -/
theorem expWin_log_fine {x v : ℝ} (hv : v ∈ expWin P.Plog x) (hx : (P.Plog : ℝ) ≤ x) :
    0 < v ∧ |log v - x| ≤ 4 * (2 : ℝ)⁻¹ ^ P.Plog := by
  obtain ⟨h1, h2⟩ := hv
  have hη := eta_le (P := P)
  set η := (2 : ℝ)⁻¹ ^ P.Plog
  have hη0 : 0 ≤ η := by positivity
  have hex := exp_pos x
  have he : exp (-x) ≤ η := exp_neg_le_eta _ hx
  have h1' : 1 ≤ exp x * η := by
    have := mul_le_mul_of_nonneg_left he hex.le
    rw [← exp_add, add_neg_cancel, exp_zero] at this; exact this
  have hlo : exp x * (1 - 2 * η) ≤ v := by nlinarith only [h1, h1']
  have hhi : v ≤ exp x * (1 + 2 * η) := by nlinarith only [h2, h1']
  have hv0 : 0 < v := lt_of_lt_of_le (mul_pos hex (by linarith only [hη])) hlo
  refine ⟨hv0, ?_⟩
  have hr : log v - x = log (v / exp x) := by rw [log_div hv0.ne' hex.ne', log_exp]
  rw [hr, abs_le]
  have hq0 : 0 < v / exp x := div_pos hv0 hex
  have hq1 : v / exp x ≤ 1 + 2 * η := by rw [div_le_iff₀ hex]; linarith only [h2, h1']
  have hq2 : 1 - 2 * η ≤ v / exp x := by rw [le_div_iff₀ hex]; linarith only [h1, h1']
  constructor
  · have := one_sub_inv_le_log_of_pos hq0
    have hinv : (v / exp x)⁻¹ ≤ 1 + 4 * η := by
      rw [inv_le_iff_one_le_mul₀ hq0]
      have := mul_le_mul_of_nonneg_left hq2 (show (0 : ℝ) ≤ 1 + 4 * η by linarith only [hη0])
      nlinarith only [hη0, this, hη]
    linarith only [this, hinv]
  · have := log_le_sub_one_of_pos hq0; linarith only [hη0, hq1, this]

section Fine
variable (hP : P.Spec) (hL : LargeN P.N)
include hP hL

theorem Plog_le_lam : (P.Plog : ℝ) ≤ Lambda13 (P.N : ℝ) := by
  unfold Plog
  have h := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ 60 * P.L2h ^ 2 + 40 by positivity)
  have h' : ((⌈60 * P.L2h ^ 2 + 40⌉₊ : ℚ) : ℝ) < ((60 * P.L2h ^ 2 + 40 + 1 : ℚ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  have hL2 := abs_le.1 hP.L2h_near
  have hll := hL.loglog
  have hll2 := hL.lamloglog
  have : (P.L2h : ℝ) ^ 2 ≤ (log (log (P.N : ℝ)) + 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hL2, hll]) (by linarith only [hL2]) 2
  nlinarith only [h', hL2, hll, hll2]

theorem eta_U : (2 : ℝ)⁻¹ ^ P.Plog * Ups (P.N : ℝ) ≤ 1 / 10 ^ 6 := by
  have hη := eta_le_exp P.Plog
  have hU := Ups_le_exp_loglog hL.e_le_log
  have hll := hL.loglog
  have hL2 := abs_le.1 hP.L2h_near
  have hPl : (60 : ℝ) * (P.L2h : ℝ) ^ 2 + 40 ≤ P.Plog := by
    have h := Nat.le_ceil (60 * P.L2h ^ 2 + 40)
    have : ((60 * P.L2h ^ 2 + 40 : ℚ) : ℝ) ≤ ((⌈60 * P.L2h ^ 2 + 40⌉₊ : ℚ) : ℝ) := by
      exact_mod_cast h
    push_cast at this; exact this
  have hPl2 : log (log (P.N : ℝ)) / 3 + 15 ≤ (P.Plog : ℝ) / 2 := by nlinarith only [hll, hL2, hPl]
  have h15 : (10 ^ 6 : ℝ) ≤ exp 15 := by
    have h2 := two_point_seven_le_exp_one
    have : exp 15 = exp 1 ^ 15 := by rw [← exp_nat_mul]; norm_num
    rw [this]
    calc (10 ^ 6 : ℝ) ≤ 2.7 ^ 15 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 15
  calc (2 : ℝ)⁻¹ ^ P.Plog * Ups (P.N : ℝ)
      ≤ exp (-((P.Plog : ℝ) / 2)) * exp (log (log (P.N : ℝ)) / 3) :=
        mul_le_mul hη hU (Ups_pos hL.one_lt_log).le (exp_pos _).le
    _ = exp (-((P.Plog : ℝ) / 2 - log (log (P.N : ℝ)) / 3)) := by rw [← exp_add]; ring_nf
    _ ≤ exp (-15) := exp_le_exp.2 (by linarith only [hPl2])
    _ = 1 / exp 15 := by rw [exp_neg, one_div]
    _ ≤ 1 / 10 ^ 6 := one_div_le_one_div_of_le (by norm_num) h15

end Fine

/-! ### The generic tuning lemma -/

theorem κ0_bounds : 0.3465 < κ0 ∧ κ0 < 0.3466 := by
  unfold κ0; have h1 := log_two_gt_d9; have h2 := log_two_lt_d9
  constructor <;> linarith only [h1, h2]

section Tune
variable (hP : P.Spec) (hL : LargeN P.N)
include hP hL

/-- Scale facts for a ladder value `Y_k`. -/
theorem Yk_facts {k : ℕ} :
    17 * Lambda13 (P.N : ℝ) ≤ log (P.Y k : ℝ) ∧
    log (P.Y k : ℝ) ≤ (1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ) ∧
    |(P.lnh (P.Y k) : ℝ) - log (P.Y k : ℝ)| ≤ (2 : ℝ)⁻¹ ^ P.Plog ∧
    log (P.Y k : ℝ) ≤ P.ℓQ + 1 / 50 ∧ 4 ≤ P.Y k := by
  obtain ⟨hB1, -, hB0⟩ := B_log hP hL
  obtain ⟨-, -, hq2⟩ := Q0_facts hP hL
  have hQn := abs_le.1 (ℓQ_near hP hL)
  have hl := hL.lam
  have hBY := B_le_Y hP hL k
  have hYQ := Y_le_Q0 hP hL k
  have hB100 := B_ge hP hL
  have h4 : 4 ≤ P.Y k := le_trans (le_trans (by norm_num) hB100) hBY
  have hY0 : (0 : ℝ) < P.Y k := by exact_mod_cast (show 0 < P.Y k by omega)
  have hlB : log (P.B : ℝ) ≤ log (P.Y k : ℝ) := log_le_log hB0 (by exact_mod_cast hBY)
  have hlQ : log (P.Y k : ℝ) ≤ log (P.Q0 : ℝ) := log_le_log hY0 (by exact_mod_cast hYQ)
  refine ⟨by linarith only [hB1, hl, hlB], by linarith only [hq2, hlQ], hP.lnh_nat
      (by omega) (hYQ.trans Q0_le_N), by linarith only [hQn, hlQ], h4⟩

omit hP in
/-- `a^n ≤ L(1/3, 1/4)` when `0 ≤ a ≤ ln N` and `n ≤ 0.24 Υ`. -/
theorem pow_le_L13 {a : ℝ} {n : ℕ} (ha0 : 0 ≤ a) (ha : a ≤ log (P.N : ℝ))
    (hn : (n : ℝ) ≤ 0.23775 * Ups (P.N : ℝ)) : a ^ n ≤ L13 P.N 0.25 := by
  have hlN : 0 < log (P.N : ℝ) := by linarith only [hL.logN, hL]
  have hll := hL.loglog
  have hl := hL.lam
  calc a ^ n ≤ (log (P.N : ℝ)) ^ n := pow_le_pow_left₀ ha0 ha _
    _ = exp (log (log (P.N : ℝ))) ^ n := by rw [exp_log hlN]
    _ = exp (n * log (log (P.N : ℝ))) := by rw [← exp_nat_mul]
    _ ≤ exp (0.25 * Lambda13 (P.N : ℝ)) := by
        apply exp_le_exp.2
        rw [← Ups_mul_loglog hL.one_lt_log]
        have := mul_le_mul_of_nonneg_right hn (show 0 ≤ log (log (P.N : ℝ)) by linarith only [hll])
        nlinarith only [Ups_pos hL.one_lt_log, this, hll]

/-- **Generic tuning lemma** (proof of Lemma 2.8(4)): if `Υ/7 ≤ ln X*/ln Y_k ≤ cΥ` then the
tuned pair is in range and good, with `4u₀ ≤ (c + 0.001)Υ`. -/
theorem tunedGood_of_ratio {X : ℚ} {k : ℕ} {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 0.95)
    (hX2 : 2 ≤ X) (hXN : X ≤ P.N) (hnum : X.num ≤ (P.N : ℤ) ^ 2) (hden : X.den ≤ P.N ^ 2)
    (hk2 : 2 ≤ k) (hkJ : k ≤ P.J)
    (hlo : Ups P.N / 7 * log (P.Y k : ℝ) ≤ log (X : ℝ))
    (hhi : log (X : ℝ) ≤ c * Ups P.N * log (P.Y k : ℝ)) :
    P.TunedGood X k (c + 0.001) := by
  -- scales
  set U := Ups (P.N : ℝ) with hUdef
  have hU := hL.U
  have hl := hL.lam
  have hηU := eta_U hP hL
  have hη := eta_le (P := P)
  set η := (2 : ℝ)⁻¹ ^ P.Plog with hηdef
  have hη0 : 0 ≤ η := by positivity
  obtain ⟨hLk1, hLk2, hLk', hLkQ, hY4⟩ := Yk_facts hP hL (k := k)
  set Lk := log (P.Y k : ℝ)
  set Lk' := (P.lnh (P.Y k) : ℝ)
  have hLk'a := abs_le.1 hLk'
  set LX := log (X : ℝ)
  have hXr2 : (2 : ℝ) ≤ X := by exact_mod_cast hX2
  have hLX' : |(P.lnh X : ℝ) - LX| ≤ η := by
    have hXN2 : X ≤ (P.N : ℚ) ^ 2 := by
      have h1 : (1 : ℚ) ≤ P.N := by exact_mod_cast (le_trans (by norm_num) hP.four_le_N)
      nlinarith only [hX2, hXN]
    exact (hP.lnh_spec X hX2 hXN2 hnum hden).2
  set LX' := (P.lnh X : ℝ)
  have hLX'a := abs_le.1 hLX'
  have hm := (m_facts hP hL).1
  obtain ⟨-, e2, e1, hmU⟩ := m_facts hP hL
  -- the raw `u₀`
  set z := P.u0raw X k with hzdef
  set v := LX' / (4 * (Lk' - 1 / 2)) with hvdef
  have hden0 : 0 < Lk' - 1 / 2 := by linarith only [hc0, hc, hl, hη, hηdef, hLk1, hLk'a]
  have hz1 : v ≤ z := by
    have := Int.le_ceil (P.lnh X / (4 * (P.lnh (P.Y k) - 1 / 2)))
    have : ((P.lnh X / (4 * (P.lnh (P.Y k) - 1 / 2)) : ℚ) : ℝ) ≤ ((z : ℚ) : ℝ) := by
      exact_mod_cast this
    push_cast at this; exact this
  have hz2 : (z : ℝ) < v + 1 := by
    have := Int.ceil_lt_add_one (P.lnh X / (4 * (P.lnh (P.Y k) - 1 / 2)))
    have : ((z : ℚ) : ℝ) < ((P.lnh X / (4 * (P.lnh (P.Y k) - 1 / 2)) + 1 : ℚ) : ℝ) := by
      exact_mod_cast this
    push_cast at this; exact this
  have hULk : (10 ^ 11 : ℝ) ≤ U * Lk := by nlinarith only [hc, hU, hl, hLk1, hc0]
  have hvlo : U / 29 ≤ v := by
    rw [hvdef, le_div_iff₀ (by linarith only [hc0, hc, hl, hη, hηdef, hLk1, hLk'a])]
    nlinarith only [hc, hU, hl, hηU, hηdef, hLk1, hLk'a, hlo, hLX'a, hc0, hη0]
  have hvhi : 4 * v ≤ c * U + 0.0005 * U := by
    have h4 : 4 * v = LX' / (Lk' - 1 / 2) := by rw [hvdef]; field_simp
    rw [h4, div_le_iff₀ hden0]
    nlinarith only [hc, hU, hl, hηU, hηdef, hLk1, hLk'a, hhi, hLX'a, hc0, hULk, hη0, hη, hlo]
  have hv0 : 0 < v := by linarith only [hc0, hc, hU, hvlo]
  have hzlo : U / 29 ≤ (z : ℝ) := hvlo.trans hz1
  have hzhi : 4 * (z : ℝ) ≤ (c + 0.001) * U := by linarith only [hc0, hc, hU, hz2, hvhi]
  have hz10 : (10 : ℤ) ≤ z := by
    have : (10 : ℝ) ≤ z := by linarith only [hc0, hc, hU, hz1, hvlo]
    exact_mod_cast this
  have hz0 : (0 : ℝ) < z := by linarith only [hc0, hc, hU, hz1, hvlo]
  -- `κ̂₀`
  have hκ := κ0_bounds
  have hκh := abs_le.1 hP.κ0h_spec.2
  -- `Δ`
  set Δ := Lk' - (P.κ0h : ℝ) - LX' / (4 * z) with hΔdef
  have hLX'0 : 0 < LX' := by nlinarith only [hη, hlo, hLX'a, hULk, hκ]
  have hLXv : LX' = 4 * v * (Lk' - 1 / 2) := by
    rw [hvdef, show 4 * (LX' / (4 * (Lk' - 1 / 2))) * (Lk' - 1 / 2) =
      LX' / (4 * (Lk' - 1 / 2)) * (4 * (Lk' - 1 / 2)) by ring,
      div_mul_cancel₀ _ (mul_pos four_pos hden0).ne']
  have hΔlo : 0.13 ≤ Δ := by
    have h1 : LX' / (4 * z) ≤ LX' / (4 * v) :=
      div_le_div_of_nonneg_left hLX'0.le (by positivity) (by linarith only [hz1])
    have h2 : LX' / (4 * v) = Lk' - 1 / 2 := by
      rw [hLXv]; have : v ≠ 0 := hv0.ne'; field_simp
    linarith only [hη, hηdef, hκ, hκh, h1, h2]
  have hΔhi : Δ ≤ 0.17 + 29 * Lk' / U := by
    have h1 : LX' / (4 * (v + 1)) ≤ LX' / (4 * z) :=
      div_le_div_of_nonneg_left hLX'0.le (by positivity) (by linarith only [hz2])
    have h2 : LX' / (4 * (v + 1)) = (Lk' - 1 / 2) - (Lk' - 1 / 2) / (v + 1) := by
      rw [hLXv]; have : v + 1 ≠ 0 := by linarith only [hU, hvlo, hκ]
      field_simp; ring
    have h3 : (Lk' - 1 / 2) / (v + 1) ≤ 29 * Lk' / U := by
      rw [div_le_div_iff₀ (by linarith only [hU, hvlo, hκ]) (by linarith only [hU, hκ])];
          nlinarith only [hc, hU, hl, hηU, hηdef, hη0, hLk1, hLk'a, hlo, hLX'a, hvlo, hLXv, hc0, hκ]
    linarith only [hη, hηdef, hκ, hκh, h1, h2, h3]
  -- `u_cap`
  have hΥ := abs_le.1 hP.Υh_near
  have hucap : 4 * U - 4 ≤ (P.ucap : ℝ) := by
    unfold ucap
    have h := Nat.le_ceil (4 * P.Υh)
    have : ((4 * P.Υh : ℚ) : ℝ) ≤ ((⌈4 * P.Υh⌉₊ : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at this; linarith only [hΥ, this]
  have hcU : (c + 0.001) * U ≤ U := by nlinarith only [hc, hU, hc0, hκ]
  have hzu : (z : ℝ) ≤ P.ucap := by linarith only [hU, hz2, hvhi, hκ, hucap, hcU]
  -- `ℓ*`
  set ℓs := P.ℓstar X k with hℓsdef
  have hq : ((10 * P.ucap * (P.lnh (P.Y k) - P.κ0h - P.lnh X / (4 * P.u0raw X k)) : ℚ) : ℝ) =
      10 * P.ucap * Δ := by push_cast; rfl
  have hℓs : ℓs = ⌊(10 * P.ucap * Δ : ℝ)⌋ := by
    rw [hℓsdef]; unfold ℓstar; rw [← hq, Rat.floor_cast]
  have hu0 : (0 : ℝ) ≤ P.ucap := by positivity
  have hℓ0 : 0 ≤ ℓs := by rw [hℓs]; exact Int.floor_nonneg.2 (by positivity)
  have hℓle : (ℓs : ℝ) ≤ 10 * P.ucap * Δ := by rw [hℓs]; exact Int.floor_le _
  have hℓgt : 10 * P.ucap * Δ < ℓs + 1 := by rw [hℓs]; exact Int.lt_floor_add_one _
  have hℓQbig : (10 ^ 5 : ℝ) ≤ P.ℓQ := by linarith only [hl, hLk1, hLkQ, hκ]
  have hLgrid : 6 * (P.ucap : ℝ) * P.ℓQ ≤ P.Lgrid := by
    unfold Lgrid
    have h := Nat.le_ceil (6 * P.ucap * P.ℓQ)
    have : ((6 * P.ucap * P.ℓQ : ℚ) : ℝ) ≤ ((⌈6 * P.ucap * P.ℓQ⌉₊ : ℚ) : ℝ) := by
      exact_mod_cast h
    push_cast at this; exact this
  have hℓL : ℓs ≤ P.Lgrid := by
    have h1 : 10 * Δ ≤ 6 * P.ℓQ := by
      have : 29 * Lk' / U ≤ 0.001 * P.ℓQ := by
        rw [div_le_iff₀ (by linarith only [hU, hκ])]; nlinarith only [hU, hl, hηU, hηdef, hLk1,
            hLkQ, hLk'a, hc0, hc, hη0]
      linarith only [hl, hLk1, hLkQ, hκ, hΔhi, this]
    have h2 : 10 * (P.ucap : ℝ) * Δ ≤ 6 * P.ucap * P.ℓQ := by nlinarith only [h1]
    have : (ℓs : ℝ) ≤ P.Lgrid := by linarith only [hℓle, hLgrid, h2]
    exact_mod_cast this
  have hz10' : 10 ≤ P.u0raw X k := hz10
  have hguard : 2 ≤ X ∧ X ≤ P.N ∧ 2 ≤ k ∧ k ≤ P.J ∧ 4 ≤ P.Y k ∧ 10 ≤ P.u0raw X k ∧
      0 ≤ P.ℓstar X k ∧ P.ℓstar X k ≤ P.Lgrid := ⟨hX2, hXN, hk2, hkJ, hY4, hz10', hℓ0, hℓL⟩
  have htuned : P.tuned X k = (z.toNat, P.ygrid k ℓs.toNat) := by
    unfold tuned; rw [ite_eq_left hguard]
  -- `y*`
  set L := ℓs.toNat
  have hLr : (L : ℝ) = ℓs := by
    have : ((ℓs.toNat : ℤ) : ℝ) = ℓs := by rw [Int.toNat_of_nonneg hℓ0]
    exact_mod_cast this
  have hLg : L ≤ P.Lgrid := by
    have : (L : ℤ) ≤ P.Lgrid := by rw [Int.toNat_of_nonneg hℓ0]; exact hℓL
    exact_mod_cast this
  have hyw := hP.ygrid_win k L hk2 hkJ hLg
  set ys := P.ygrid k L
  have hucap0 : 0 < (P.ucap : ℝ) := by linarith only [hU, hκ, hucap]
  set t := (L : ℝ) / (10 * P.ucap)
  have ht1 : t ≤ Δ := by
    rw [div_le_iff₀ (by positivity), hLr]; linarith only [hℓle]
  have ht2 : Δ - 1 / (10 * P.ucap) < t := by
    have h10 : (0 : ℝ) < 10 * P.ucap := by positivity
    have : Δ - 1 / (10 * P.ucap) = (10 * P.ucap * Δ - 1) / (10 * P.ucap) := by
      field_simp
    rw [this, div_lt_div_iff_of_pos_right h10, hLr]; linarith only [hℓgt]
  have hPl := Plog_le_lam hP hL
  have h21 : 29 * Lk' / U ≤ 0.0001 * Lk := by
    rw [div_le_iff₀ (by linarith only [hU, hκ])]; nlinarith only [hU, hl, hηU, hηdef, hLk1, hLk'a,
        hη0]
  have hx : (P.Plog : ℝ) ≤ Lk - t := by linarith only [hl, hLk1, hκ, hΔhi, ht1, hPl, h21]
  obtain ⟨hys0, hysl⟩ := expWin_log_fine hyw hx
  have hysla := abs_le.1 hysl
  set lys := log (ys : ℝ)
  have hu0r : ((z.toNat : ℕ) : ℝ) = z := by
    have : ((z.toNat : ℤ) : ℝ) = z := by rw [Int.toNat_of_nonneg (by omega)]
    exact_mod_cast this
  -- bounds on `ln y*`
  have hη4 : 4 * η ≤ 0.04 := by linarith only [hη]
  have hucapt : 1 / (10 * (P.ucap : ℝ)) ≤ 0.001 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hU, hκ, hucap]
  have hlys_hi : lys ≤ Lk - 0.08 := by linarith only [hη, hηdef, hΔlo, ht1, ht2, hysla, hucapt]
  have hlys_lo : 0.999 * Lk ≤ lys := by linarith only [hl, hη, hηdef, hLk1, hΔhi, ht1, ht2, h21,
      hysla, hucapt]
  have hY0 : (0 : ℝ) < P.Y k := by exact_mod_cast (show 0 < P.Y k by omega)
  have hys_le : ys ≤ P.Y k := by
    have : (ys : ℝ) ≤ P.Y k := by
      rw [← exp_log hys0, ← exp_log hY0]; exact exp_le_exp.2 (by linarith only [hη, hηdef, hΔlo,
          ht1, ht2, hysla, hucapt])
    exact_mod_cast this
  have hYpow : (P.Y k : ℝ) ^ (1 - (1 : ℝ) / 1000) ≤ ys := by
    rw [rpow_def_of_pos hY0, ← exp_log hys0]; exact exp_le_exp.2 (by linarith only [hl, hη, hηdef,
        hLk1, hΔhi, ht1, ht2, h21, hysla, hucapt])
  have hBY : (P.B : ℝ) ≤ P.Y k := by exact_mod_cast B_le_Y hP hL k
  have hB1 : (1 : ℝ) ≤ P.B := by
    have := B_ge hP hL
    exact_mod_cast le_trans Nat.one_le_two_pow this
  have hBpow : (P.B : ℝ) ^ (0.99 : ℝ) ≤ ys := by
    calc (P.B : ℝ) ^ (0.99 : ℝ) ≤ (P.Y k : ℝ) ^ (0.99 : ℝ) :=
          rpow_le_rpow (by linarith only [ht1, ht2, hucapt, hB1]) hBY (by norm_num)
      _ ≤ (P.Y k : ℝ) ^ (1 - (1 : ℝ) / 1000) :=
          rpow_le_rpow_of_exponent_le (by linarith only [hBY, hB1]) (by norm_num)
      _ ≤ ys := hYpow
  -- the key identity for `|4u₀(ln y* − κ₀) − ln X*| ≤ 1/2`
  set f := Δ - t
  set er := lys - (Lk - t)
  have hkey : 4 * (z : ℝ) * (lys - κ0) - LX = 4 * ((z : ℝ) * (Lk - Lk')) +
      4 * ((z : ℝ) * ((P.κ0h : ℝ) - κ0)) + (LX' - LX) + 4 * ((z : ℝ) * f) +
      4 * ((z : ℝ) * er) := by
    simp only [f, er, hΔdef]
    field_simp
    ring
  have hzU : (z : ℝ) ≤ U := by linarith only [hU, hz2, hvhi, hcU, ht1, ht2, hucapt]
  have hzη : (z : ℝ) * η ≤ 1 / 10 ^ 6 := by nlinarith only [hc, hU, hηU, hz2, hvhi, hc0, ht1, ht2,
      hucapt, hz1, hvlo]
  have p1 : |(z : ℝ) * (Lk - Lk')| ≤ z * η := by
    rw [abs_mul, abs_of_pos hz0, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hLk' hz0.le
  have p2 : |(z : ℝ) * ((P.κ0h : ℝ) - κ0)| ≤ z * η := by
    rw [abs_mul, abs_of_pos hz0]
    exact mul_le_mul_of_nonneg_left hP.κ0h_spec.2 hz0.le
  have p3 : |(z : ℝ) * er| ≤ z * (4 * η) := by
    rw [abs_mul, abs_of_pos hz0]
    exact mul_le_mul_of_nonneg_left hysl hz0.le
  have hf0 : 0 ≤ f := by simp only [f]; linarith only [ht1]
  have hf1 : (z : ℝ) * f ≤ 1 / 10 := by
    have : f ≤ 1 / (10 * P.ucap) := by simp only [f]; linarith only [ht2]
    calc (z : ℝ) * f ≤ z * (1 / (10 * P.ucap)) := mul_le_mul_of_nonneg_left this hz0.le
      _ = z / (10 * P.ucap) := by ring
      _ ≤ 1 / 10 := by rw [div_le_iff₀ (by positivity)]; linarith only [hU, hz2, hvhi, hucap, hcU,
          ht1, ht2, hucapt]
  have hzf0 : 0 ≤ (z : ℝ) * f := mul_nonneg hz0.le hf0
  have hp1 := abs_le.1 p1
  have hp2 := abs_le.1 p2
  have hp3 := abs_le.1 p3
  have habs : |4 * (z : ℝ) * (lys - κ0) - LX| ≤ 1 / 2 := by
    rw [hkey, abs_le]; constructor <;> nlinarith only [hη, hLX'a, ht1, ht2, hucapt, hzη, hzf0, hp1,
        hp2, hp3, hf1]
  -- `(8 u₀ ln y*)^{u₀} ≤ L(1/3, 1/4)`
  have hlys0 : 0 ≤ lys := by linarith only [hl, hLk1, ht1, ht2, hucapt, hlys_lo]
  have hm0 : 0 ≤ Lambda23 (P.N : ℝ) := by linarith only [hU, hmU, ht1, ht2, hucapt]
  have hz24 : (z : ℝ) ≤ 0.23775 * U := by nlinarith only [hc, hU, hz2, hvhi, hu0r, hc0, ht1, ht2,
      hucapt]
  have hprod : 8 * (z : ℝ) * lys ≤ log (P.N : ℝ) := by
    have : (z : ℝ) * lys ≤ (0.23775 * U) * ((1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ)) :=
      mul_le_mul hz24 (by linarith only [hη, hηdef, hLk2, hΔlo, ht1, ht2, hucapt, hysla]) hlys0
          (by linarith only [hU, ht1, ht2, hucapt])
    rw [e1]; nlinarith only [hc, hU, hl, e2, this, hc0, ht1, ht2, hucapt, hLk1, hLk2]
  have hpow : (8 * ((z.toNat : ℕ) : ℝ) * lys) ^ z.toNat ≤ L13 P.N 0.25 := by
    rw [hu0r]
    exact pow_le_L13 hL (by positivity) hprod (by rw [hu0r]; exact hz24)
  -- assemble
  unfold TunedGood
  rw [htuned]
  dsimp only
  refine ⟨?_, ?_, hYpow, hys_le, hBpow, hys_le.trans (Y_le_Q0 hP hL k), ?_, ?_, hpow⟩
  · rw [hu0r]; exact max_le (by linarith only [hU, hz1, hvlo, ht1, ht2, hucapt])
      (by linarith only [hU, hz1, hvlo, ht1, ht2, hucapt])
  · have : ((z.toNat : ℕ) : ℝ) ≤ P.ucap := by rw [hu0r]; exact hzu
    exact_mod_cast this
  · rw [hu0r]; exact hzhi
  · rw [hu0r]; exact habs

end Tune

end Params

end IntegerFactorization
