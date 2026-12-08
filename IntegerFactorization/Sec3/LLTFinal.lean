module

public import IntegerFactorization.Sec3.LLTNum

@[expose] public section

/-!
# Lemma 3.5(3), PDF p. 20: the abstract uniform local limit bound

Assembly: the Gaussian-kernel reductions `Pwin_upper_gauss`, `Pwin_lower_gauss`, the bounds on
the Fourier integrals (`J_upper_clean`, `J_lower_clean`, i.e. the ranges `|t| ≤ 1`,
`1 ≤ |t| ≤ T`, `|t| > T`), and the numerical constants.
-/

namespace IntegerFactorization

open Real MeasureTheory

theorem exp_half_le : exp (1 / 2) ≤ 1.7 := by
  have h : exp (1 / 2) ^ 2 = exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h1 := Real.exp_one_lt_d9
  have h2 := (exp_pos (1 / 2)).le
  nlinarith

theorem sqrt_two_pi_bounds : 2.5 ≤ √(2 * π) ∧ √(2 * π) ≤ 2.51 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  constructor
  · apply Real.le_sqrt_of_sq_le; nlinarith
  · rw [show (2.51 : ℝ) = √(2.51 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)

theorem sqrt_ratio {m : ℕ} (hm : 4 ≤ m) {a : ℝ} (ha : a ≤ 4.3) :
    a / √(m : ℝ) ≤ 6 / √((m : ℝ) + 1) := by
  have hm0 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hs1 : 0 < √((m : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
  have hss : √(m : ℝ) * √(m : ℝ) = m := Real.mul_self_sqrt (by linarith)
  have hss1 : √((m : ℝ) + 1) * √((m : ℝ) + 1) = m + 1 := Real.mul_self_sqrt (by linarith)
  rw [div_le_div_iff₀ hs hs1]
  have : 4.3 * √((m : ℝ) + 1) ≤ 6 * √(m : ℝ) := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_self_lt_mul_self (by positivity : 0 ≤ 6 * √(m : ℝ)) h]
  nlinarith

/-- Numerical comparison: `e^{1/2} (κ₀/√(2π)) · 18/√m ≤ 6/√(m+1)` for `m ≥ 4`. -/
theorem upper_numeric {m : ℕ} (hm : 4 ≤ m) {J : ℝ} (hJ : J ≤ 18 / √m) :
    exp (1 / 2) * (κ0 / √(2 * π) * J) ≤ 6 / √((m : ℝ) + 1) := by
  obtain ⟨hk1, hk2⟩ := kappa_bounds
  obtain ⟨hp1, hp2⟩ := sqrt_two_pi_bounds
  have hm0 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hs1 : 0 < √((m : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
  have hpos : 0 ≤ exp (1 / 2) * (κ0 / √(2 * π)) := by positivity
  have hcoef : exp (1 / 2) * (κ0 / √(2 * π)) ≤ 0.2358 := by
    have h1 := exp_half_le
    have h2 : κ0 / √(2 * π) ≤ 0.3467 / 2.5 := div_le_div₀ (by norm_num) hk2 (by norm_num) hp1
    calc exp (1 / 2) * (κ0 / √(2 * π)) ≤ 1.7 * (0.3467 / 2.5) :=
          mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ ≤ 0.2358 := by norm_num
  by_cases hJ0 : J ≤ 0
  · have : exp (1 / 2) * (κ0 / √(2 * π) * J) ≤ 0 := by
      rw [← mul_assoc]; exact mul_nonpos_of_nonneg_of_nonpos hpos hJ0
    exact le_trans this (by positivity)
  · rw [not_le] at hJ0
    rw [← mul_assoc]
    calc exp (1 / 2) * (κ0 / √(2 * π)) * J ≤ 0.2358 * (18 / √(m : ℝ)) :=
          mul_le_mul hcoef hJ hJ0.le (by norm_num)
      _ = (0.2358 * 18) / √(m : ℝ) := by ring
      _ ≤ 6 / √((m : ℝ) + 1) := sqrt_ratio hm (by norm_num)

/-- Numerical comparison for the lower bound. -/
theorem lower_numeric {m : ℕ} (hm : 4 ≤ m) {J1 J2 : ℝ} (h1 : 10 / √m ≤ J1)
    (h2 : J2 ≤ 18 / √m) :
    1 / (5 * √((m : ℝ) + 1)) ≤ (κ0 / 3) / √(2 * π) * J1 -
      exp (-4) * (κ0 / √(2 * π) * J2) := by
  obtain ⟨hk1, hk2⟩ := kappa_bounds
  obtain ⟨hp1, hp2⟩ := sqrt_two_pi_bounds
  have hm0 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hs1 : 0 < √((m : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
  have hsle : √(m : ℝ) ≤ √((m : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hJ1 : 0 ≤ 10 / √(m : ℝ) := by positivity
  have hc1 : 0.046 ≤ (κ0 / 3) / √(2 * π) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hc2 : exp (-4) * (κ0 / √(2 * π)) ≤ 0.0184 * 0.1387 := by
    have e4 : exp (-4) ≤ 0.0184 := by
      rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      have h := Real.exp_one_gt_d9
      have : exp 4 = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) h.le 4]
    have h2' : κ0 / √(2 * π) ≤ 0.1387 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    exact mul_le_mul e4 h2' (by positivity) (by norm_num)
  have hc2' : 0 ≤ exp (-4) * (κ0 / √(2 * π)) := by positivity
  have t1 : 0.046 * (10 / √(m : ℝ)) ≤ (κ0 / 3) / √(2 * π) * J1 :=
    mul_le_mul hc1 h1 hJ1 (by positivity)
  have t2 : exp (-4) * (κ0 / √(2 * π) * J2) ≤ 0.0184 * 0.1387 * (18 / √(m : ℝ)) := by
    rw [← mul_assoc]
    calc exp (-4) * (κ0 / √(2 * π)) * J2 ≤ exp (-4) * (κ0 / √(2 * π)) * (18 / √(m : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hc2'
      _ ≤ 0.0184 * 0.1387 * (18 / √(m : ℝ)) :=
          mul_le_mul_of_nonneg_right hc2 (by positivity)
  have t3 : 0.2 / √((m : ℝ) + 1) ≤ 0.414 / √(m : ℝ) := by
    rw [div_le_div_iff₀ hs1 hs]
    nlinarith
  have e : 1 / (5 * √((m : ℝ) + 1)) = 0.2 / √((m : ℝ) + 1) := by field_simp; norm_num
  rw [e]
  have e2 : 0.046 * (10 / √(m : ℝ)) - 0.0184 * 0.1387 * (18 / √(m : ℝ)) = 0.4140 / √(m : ℝ) +
      (0.46 - 0.4140 - 0.0184 * 0.1387 * 18) / √(m : ℝ) := by ring
  have : 0 ≤ (0.46 - 0.4140 - 0.0184 * 0.1387 * 18) / √(m : ℝ) := by
    apply div_nonneg _ hs.le; norm_num
  linarith


theorem var_bounds {σ2 C L : ℝ} (_hL : 0 < L) (hC : C / L ≤ 1 / 10000)
    (h : |σ2 - log 2 ^ 2 / 12| ≤ C / L) : 0.0399 ≤ σ2 ∧ σ2 ≤ 0.0402 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hh := abs_le.1 h
  constructor <;> nlinarith [hh.1, hh.2]

/-- **Abstract uniform local limit bound** (PDF p. 20, the three-range Fourier argument; here
with Gaussian kernels `e^{-x²/(2s²)}` in place of the tent functions).  Let `w` be a probability
law on a finite set `A` with values `v`, centred at its mean `μ`, with `|v − μ| ≤ ln 2`,
variance within `C/L` of `(ln 2)²/12`, and characteristic function within `C(1+|t|)/L` of
`sinc(κ₀ t)`.  Then for `L` large and `M₀ ≤ m ≤ ρ L`, `|xs − mμ| ≤ 5/2` gives
`1/(5√(m+1)) ≤ P[|S − xs| ≤ κ₀] ≤ 6/√(m+1)`. -/
theorem local_limit_abstract (C : ℝ) :
    ∃ M₀ : ℕ, ∃ ρ L₀ : ℝ, 0 < ρ ∧ ∀ (A : Finset ℕ) (w v : ℕ → ℝ) (μ L : ℝ) (m : ℕ) (xs : ℝ),
      L₀ ≤ L → M₀ ≤ m → (m : ℝ) ≤ ρ * L →
      (∀ p ∈ A, 0 ≤ w p) → ∑ p ∈ A, w p = 1 → (∀ p ∈ A, |v p - μ| ≤ log 2) →
      ∑ p ∈ A, w p * (v p - μ) = 0 →
      |(∑ p ∈ A, w p * (v p - μ) ^ 2) - (log 2) ^ 2 / 12| ≤ C / L →
      (∀ t : ℝ, ‖(∑ p ∈ A, (w p : ℝ) * Complex.exp (Complex.I * (t * (v p - μ) : ℝ))) -
          (Real.sinc (κ0 * t) : ℝ)‖ ≤ C * (1 + |t|) / L) →
      |xs - m * μ| ≤ 5 / 2 →
      1 / (5 * sqrt (m + 1)) ≤ Pwin A w v m xs ∧ Pwin A w v m xs ≤ 6 / sqrt (m + 1) := by
  obtain ⟨γ0, hγ0, hgap0⟩ := phi_gap
  set γ := min γ0 1 with hγdef
  have hγ : 0 < γ := lt_min hγ0 one_pos
  have hγ1 : γ ≤ 1 := min_le_right _ _
  have hγγ : γ ≤ γ0 := min_le_left _ _
  set Cc := max C 1 with hCc
  have hCc0 : 0 < Cc := lt_of_lt_of_le one_pos (le_max_right _ _)
  set θ := γ / (4 * Cc) with hθdef
  have hθ : 0 < θ := by positivity
  obtain ⟨Mu, hMu⟩ := J_upper_clean hγ hγ1 hθ
  obtain ⟨Ml, hMl⟩ := J_lower_clean hγ hγ1 hθ
  refine ⟨max (max Mu (Ml + 1)) 4, 1, max (10000 * Cc) (4 * Cc / γ), one_pos, ?_⟩
  intro A w v μ L m xs hL hmM hmL hw0 hw1 hX hm hvar hchar hxs
  have hL1 : 10000 * Cc ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : 4 * Cc / γ ≤ L := le_trans (le_max_right _ _) hL
  have hLpos : 0 < L := by linarith
  have hCL : C / L ≤ 1 / 10000 := by
    rw [div_le_iff₀ hLpos]
    have : C ≤ Cc := le_max_left _ _
    linarith
  have hMu' : Mu ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmM
  have hMl' : Ml + 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmM
  have hm4 : 4 ≤ m := le_trans (le_max_right _ _) hmM
  set X : ℕ → ℝ := fun p => v p - μ with hXdef
  obtain ⟨hσ1, hσ2⟩ := var_bounds hLpos hCL hvar
  -- the gap on `1 ≤ |t| ≤ T`
  set T : ℝ := γ * L / (2 * Cc) - 1 with hTdef
  have hLcc : 4 * Cc ≤ γ * L := by
    rw [div_le_iff₀ hγ] at hL2; linarith
  have hchar' : ∀ t : ℝ, ‖lawPhi A w X t - ((Real.sinc (κ0 * t) : ℝ) : ℂ)‖ ≤
      Cc * (1 + |t|) / L := by
    intro t
    refine (hchar t).trans ?_
    apply div_le_div_of_nonneg_right _ hLpos.le
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hgap : ∀ t : ℝ, 1 ≤ |t| → |t| ≤ T → ‖lawPhi A w X t‖ ≤ 1 - γ / 2 := by
    intro t ht1 ht2
    have hle : Cc * (1 + |t|) / L ≤ γ0 / 2 := by
      rw [div_le_iff₀ hLpos]
      have : Cc * (1 + |t|) ≤ Cc * (1 + T) := mul_le_mul_of_nonneg_left (by linarith) hCc0.le
      have e : Cc * (1 + T) = γ * L / 2 := by
        rw [hTdef]; field_simp; ring
      have : γ * L / 2 ≤ γ0 / 2 * L := by nlinarith
      linarith
    have := hgap0 hchar' t ht1 hle
    linarith
  have hTθ : ∀ n : ℕ, (n : ℝ) ≤ L → θ * n ≤ T := by
    intro n hn
    have h1 : γ * L / (4 * Cc) ≤ T := by
      rw [hTdef]
      have : 1 ≤ γ * L / (4 * Cc) := by rw [le_div_iff₀ (by positivity)]; linarith
      have e : γ * L / (2 * Cc) = 2 * (γ * L / (4 * Cc)) := by field_simp; ring
      rw [e]; linarith
    calc θ * n ≤ θ * L := mul_le_mul_of_nonneg_left hn hθ.le
      _ = γ * L / (4 * Cc) := by rw [hθdef]; ring
      _ ≤ T := h1
  have hmL' : (m : ℝ) ≤ L := by linarith
  have hT := hTθ m hmL'
  have hvar' : ∑ p ∈ A, w p * X p ^ 2 = ∑ p ∈ A, w p * (v p - μ) ^ 2 := rfl
  have hσ1' : 0.0399 ≤ ∑ p ∈ A, w p * X p ^ 2 := hσ1
  have hσ2' : ∑ p ∈ A, w p * X p ^ 2 ≤ 0.0402 := hσ2
  have hX' : ∀ p ∈ A, |X p| ≤ log 2 := hX
  have hm' : ∑ p ∈ A, w p * X p = 0 := hm
  -- upper bound on the Fourier integral at `s = κ₀`
  have hJ := hMu hw0 hw1 hX' hm' (c := xs - m * μ) (s := κ0) (T := T) hMu' hσ1'
    (by linarith [kappa_pos]) le_rfl hT hgap
  -- lower bound on the Fourier integral at `s = κ₀/3`
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hnl : Ml ≤ n := by omega
  have hTn : θ * ((n : ℝ) + 1) ≤ T := by
    have := hTθ (n + 1) hmL'
    simpa using this
  have hJl := hMl hw0 hw1 hX' hm' (c := xs - ((n + 1 : ℕ) : ℝ) * μ) (T := T) (n := n) hnl hσ1'
    hσ2' (by simpa using hxs) hTn hgap
  have hup := Pwin_upper_gauss A w v μ (n + 1) xs hw0
  have hlo := Pwin_lower_gauss A w v μ (n + 1) xs hw0
  have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  constructor
  · have hJ3 : (Jint A w X (n + 1) κ0 (xs - ((n + 1 : ℕ) : ℝ) * μ)).re ≤
        18 / √(((n + 1 : ℕ) : ℝ)) := le_trans (Complex.re_le_norm _) hJ
    exact le_trans (lower_numeric hm4 hJl hJ3) hlo
  · exact le_trans hup (upper_numeric hm4 (le_trans (Complex.re_le_norm _) hJ))

end IntegerFactorization
