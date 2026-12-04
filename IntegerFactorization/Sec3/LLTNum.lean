module

public import IntegerFactorization.Sec3.LLTMain

@[expose] public section

/-!
# Local limit bound: the error terms are `o(1/√m)`

Eventual smallness lemmas for `a r^m`, `a e^{-c m²}` against `ε/√m`.
-/

namespace IntegerFactorization

open Real MeasureTheory Filter

theorem exists_M_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → a * r ^ m ≤ ε / √m := by
  have ht := tendsto_self_mul_const_pow_of_lt_one hr0 hr1
  have h := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (|a| + 1) by positivity)))
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  refine ⟨max M 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmM : M ≤ m := le_trans (le_max_left _ _) hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  have hsm : √(m : ℝ) ≤ m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    calc √(m : ℝ) ≤ √((m : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = m := Real.sqrt_sq hm0.le
  have h1 := hM m hmM
  rw [le_div_iff₀ hs]
  have hr : 0 ≤ r ^ m := pow_nonneg hr0 m
  calc a * r ^ m * √(m : ℝ) ≤ |a| * r ^ m * m := by
        have : a * r ^ m ≤ |a| * r ^ m := mul_le_mul_of_nonneg_right (le_abs_self a) hr
        calc a * r ^ m * √(m : ℝ) ≤ |a| * r ^ m * √(m : ℝ) :=
              mul_le_mul_of_nonneg_right this hs.le
          _ ≤ |a| * r ^ m * m := mul_le_mul_of_nonneg_left hsm (by positivity)
    _ = |a| * (m * r ^ m) := by ring
    _ ≤ |a| * (ε / (|a| + 1)) := mul_le_mul_of_nonneg_left h1.le (abs_nonneg a)
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg a]

theorem exists_M_exp {c : ℝ} (hc : 0 < c) (a ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → a * exp (-(c * (m : ℝ) ^ 2)) ≤ ε / √m := by
  obtain ⟨M, hM⟩ := exists_M_pow (r := exp (-c)) (exp_pos _).le
    (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)) a ε hε
  refine ⟨max M 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmM : M ≤ m := le_trans (le_max_left _ _) hm
  by_cases ha : 0 ≤ a
  · refine le_trans ?_ (hM m hmM)
    have : exp (-(c * (m : ℝ) ^ 2)) ≤ exp (-c) ^ m := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      nlinarith [mul_nonneg hc.le (mul_nonneg (by linarith : (0 : ℝ) ≤ m)
        (by linarith : (0 : ℝ) ≤ m - 1))]
    exact mul_le_mul_of_nonneg_left this ha
  · rw [not_le] at ha
    have h1 : 0 ≤ exp (-(c * (m : ℝ) ^ 2)) := (exp_pos _).le
    have h2 : 0 ≤ ε / √(m : ℝ) := by positivity
    nlinarith


theorem kappa_bounds : 0.3465 ≤ κ0 ∧ κ0 ≤ 0.3467 := by
  unfold κ0
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem sqrt_le_div {x a : ℝ} {m : ℝ} (_hm : 0 < m) (ha : 0 ≤ a) (h : x ≤ a ^ 2 / m) :
    √x ≤ a / √m := by
  calc √x ≤ √(a ^ 2 / m) := Real.sqrt_le_sqrt h
    _ = a / √m := by rw [Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha]

theorem J_upper_clean {γ θ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hθ : 0 < θ) :
    ∃ M : ℕ, ∀ {A : Finset ℕ} {w X : ℕ → ℝ}, (∀ p ∈ A, 0 ≤ w p) → ∑ p ∈ A, w p = 1 →
      (∀ p ∈ A, |X p| ≤ log 2) → ∑ p ∈ A, w p * X p = 0 → ∀ {c T s : ℝ} {m : ℕ}, M ≤ m →
      0.0399 ≤ ∑ p ∈ A, w p * X p ^ 2 → κ0 / 3 ≤ s → s ≤ κ0 → θ * m ≤ T →
      (∀ t : ℝ, 1 ≤ |t| → |t| ≤ T → ‖lawPhi A w X t‖ ≤ 1 - γ / 2) →
      ‖Jint A w X m s c‖ ≤ 18 / √m := by
  have hk := kappa_bounds
  obtain ⟨M1, h1⟩ := exists_M_pow (r := 1 - γ / 2) (by linarith) (by linarith) 23 (1 / 2)
    (by norm_num)
  obtain ⟨M2, h2⟩ := exists_M_exp (c := (κ0 / 3) ^ 2 * θ ^ 2 / 4) (by
    have := kappa_pos; positivity) 31 (1 / 2) (by norm_num)
  refine ⟨max (max M1 M2) (⌈1 / θ⌉₊ + 1),
    fun {A w X} hw0 hw1 hX hm {c T s m} hmM hσ hs1 hs2 hT hgap => ?_⟩
  have hm1 : 1 ≤ m := le_trans (by omega) hmM
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hmM1 : M1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmM
  have hmM2 : M2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmM
  have hmθ : 1 / θ ≤ m := by
    have : ⌈1 / θ⌉₊ ≤ m := le_trans (by omega) hmM
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  have hT1 : 1 ≤ T := by
    have : 1 ≤ θ * m := by
      rw [div_le_iff₀ hθ] at hmθ; linarith
    linarith
  set σ2 := ∑ p ∈ A, w p * X p ^ 2 with hσ2
  have hs0 : 0 < s := by linarith [kappa_pos]
  have hσpos : 0 < σ2 := by linarith
  have hJ := J_upper hw0 hw1 hX hm hσpos (c := c) hs0 hγ hγ1 hT1 hgap hm1
  have hsq : 0.0133 ≤ s ^ 2 := by nlinarith
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have t1 : √(π / ((3 / 10) * σ2 * m)) ≤ 17 / √m := by
    apply sqrt_le_div hm0 (by norm_num)
    rw [div_le_div_iff₀ (by positivity) hm0]
    nlinarith
  have t2 : (1 - γ / 2) ^ m * √(π / (s ^ 2 / 2)) ≤ 1 / 2 / √m := by
    refine le_trans ?_ (h1 m hmM1)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
    have : √(π / (s ^ 2 / 2)) ≤ √(23 ^ 2) := Real.sqrt_le_sqrt (by
      rw [div_le_iff₀ (by positivity)]; nlinarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have t3 : exp (-(s ^ 2 / 2) * T ^ 2 / 2) * √(π / (s ^ 2 / 4)) ≤ 1 / 2 / √m := by
    refine le_trans ?_ (h2 m hmM2)
    rw [mul_comm]
    have e1 : √(π / (s ^ 2 / 4)) ≤ 31 := by
      have : √(π / (s ^ 2 / 4)) ≤ √(31 ^ 2) := Real.sqrt_le_sqrt (by
        rw [div_le_iff₀ (by positivity)]; nlinarith)
      rwa [Real.sqrt_sq (by norm_num)] at this
    have e2 : exp (-(s ^ 2 / 2) * T ^ 2 / 2) ≤ exp (-((κ0 / 3) ^ 2 * θ ^ 2 / 4 * (m : ℝ) ^ 2)) := by
      apply Real.exp_le_exp.2
      have hTθ : (θ * m) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hT 2
      have hss : (κ0 / 3) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by linarith [kappa_pos]) hs1 2
      have h0 : 0 ≤ (κ0 / 3) ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul hss hTθ (sq_nonneg _) (sq_nonneg s)]
    exact mul_le_mul e1 e2 (exp_pos _).le (by norm_num)
  have : 18 / √(m : ℝ) = 17 / √m + 1 / 2 / √m + 1 / 2 / √m := by ring
  rw [this]
  linarith


theorem Kterm {β c κ1 N : ℝ} (hβ : 0 < β) :
    (|c| / √β + 8 * N * κ1 / (β * √β)) * √(π / (β / 2)) =
      √(2 * π) * (|c| / β + 8 * N * κ1 / β ^ 2) := by
  have hs : 0 < √β := Real.sqrt_pos.2 hβ
  have hss : √β * √β = β := Real.mul_self_sqrt hβ.le
  have e : √(π / (β / 2)) = √(2 * π) / √β := by
    rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp
  rw [e]
  field_simp
  rw [sq, hss]

theorem exists_M_inv (a ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → a / m ≤ ε / √m := by
  refine ⟨⌈(|a| / ε) ^ 2⌉₊ + 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  have hss : √(m : ℝ) * √(m : ℝ) = m := Real.mul_self_sqrt hm0.le
  have hmm : (|a| / ε) ^ 2 ≤ m := by
    have : ⌈(|a| / ε) ^ 2⌉₊ ≤ m := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  have h1 : |a| / ε ≤ √m := by
    apply Real.le_sqrt_of_sq_le hmm
  rw [div_le_div_iff₀ hm0 hs]
  have : |a| ≤ ε * √m := by rwa [div_le_iff₀ hε, mul_comm] at h1
  calc a * √(m : ℝ) ≤ |a| * √m := mul_le_mul_of_nonneg_right (le_abs_self a) hs.le
    _ ≤ ε * √m * √m := mul_le_mul_of_nonneg_right this hs.le
    _ = ε * m := by rw [mul_assoc, hss]


theorem errP1 {σ2 c : ℝ} {n : ℕ} (hn2 : 2 ≤ n) (hσ : 0.0399 ≤ σ2) (hσ2 : σ2 ≤ 0.0402)
    (hc : |c| ≤ 5 / 2) :
    (|c| / √((3 / 10) * σ2 * n) +
        8 * (n + 1) * (1 / 4 * log 2 * σ2 + 3 / 16 * σ2 ^ 2) /
          (((3 / 10) * σ2 * n) * √((3 / 10) * σ2 * n))) *
          √(π / (((3 / 10) * σ2 * n) / 2)) ≤ 5400 / ((n : ℝ) + 1) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hm0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hpi := Real.pi_lt_d2
  have hσpos : 0 < σ2 := by linarith
  have hl2 : log 2 ≤ 0.6932 := by linarith [Real.log_two_lt_d9]
  have hβ : (n + 1 : ℝ) / 170 ≤ (3 / 10) * σ2 * n := by nlinarith
  have hβ0 : 0 < (3 / 10) * σ2 * n := by positivity
  rw [Kterm hβ0]
  have hκ1 : 1 / 4 * log 2 * σ2 + 3 / 16 * σ2 ^ 2 ≤ 0.0073 := by
    have : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have hb : 0 < ((n : ℝ) + 1) / 170 := by positivity
  have h1' : |c| / ((3 / 10) * σ2 * n) ≤ 425 / ((n : ℝ) + 1) := by
    calc |c| / ((3 / 10) * σ2 * n) ≤ (5 / 2) / (((n : ℝ) + 1) / 170) :=
          div_le_div₀ (by norm_num) hc hb hβ
      _ = 425 / ((n : ℝ) + 1) := by field_simp; norm_num
  have h2' : 8 * ((n : ℝ) + 1) * (1 / 4 * log 2 * σ2 + 3 / 16 * σ2 ^ 2) /
      ((3 / 10) * σ2 * n) ^ 2 ≤ 1688 / ((n : ℝ) + 1) := by
    have : ((n : ℝ) + 1) / 170 ≤ (3 / 10) * σ2 * n := hβ
    have hsq : (((n : ℝ) + 1) / 170) ^ 2 ≤ ((3 / 10) * σ2 * n) ^ 2 :=
      pow_le_pow_left₀ hb.le this 2
    have hnum : 8 * ((n : ℝ) + 1) * (1 / 4 * log 2 * σ2 + 3 / 16 * σ2 ^ 2) ≤
        8 * ((n : ℝ) + 1) * 0.0073 := mul_le_mul_of_nonneg_left hκ1 (by positivity)
    calc 8 * ((n : ℝ) + 1) * (1 / 4 * log 2 * σ2 + 3 / 16 * σ2 ^ 2) /
        ((3 / 10) * σ2 * n) ^ 2 ≤ 8 * ((n : ℝ) + 1) * 0.0073 / (((n : ℝ) + 1) / 170) ^ 2 :=
          div_le_div₀ (by positivity) hnum (by positivity) hsq
      _ = 1687.76 / ((n : ℝ) + 1) := by field_simp; norm_num
      _ ≤ 1688 / ((n : ℝ) + 1) := by
          apply div_le_div_of_nonneg_right (by norm_num) hm0.le
  have h3' : √(2 * π) ≤ 2.51 := by
    have : √(2 * π) ≤ √(2.51 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  calc √(2 * π) * (|c| / ((3 / 10) * σ2 * n) +
        8 * ((n : ℝ) + 1) * (1 / 4 * log 2 * σ2 + 3 / 16 * σ2 ^ 2) /
          ((3 / 10) * σ2 * n) ^ 2) ≤ 2.51 * (425 / ((n : ℝ) + 1) + 1688 / ((n : ℝ) + 1)) :=
        mul_le_mul h3' (add_le_add h1' h2') (by positivity) (by norm_num)
    _ ≤ 5400 / ((n : ℝ) + 1) := by
        rw [← add_div, mul_div_assoc', div_le_div_iff_of_pos_right hm0]; norm_num

theorem errP2 {σ2 γ s : ℝ} {n : ℕ} (_hγ : 0 < γ) (hγ1 : γ ≤ 1) (hσ : 0.0399 ≤ σ2)
    (hsq : 0.0133 ≤ s ^ 2) (hs0 : 0 < s) :
    ((1 - γ / 2) ^ (n + 1) + exp (-((n + 1) * σ2 / 2))) * √(π / (s ^ 2 / 2)) ≤
      23 * (1 - γ / 2) ^ (n + 1) + 23 * exp (-0.01995) ^ (n + 1) := by
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hsq23 : √(π / (s ^ 2 / 2)) ≤ 23 := by
    have : √(π / (s ^ 2 / 2)) ≤ √(23 ^ 2) := Real.sqrt_le_sqrt (by
      rw [div_le_iff₀ (by positivity)]; nlinarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hex : exp (-((n + 1) * σ2 / 2)) ≤ exp (-0.01995) ^ (n + 1) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    push_cast
    nlinarith
  have hpos : 0 ≤ (1 - γ / 2) ^ (n + 1) + exp (-((n + 1) * σ2 / 2)) :=
    add_nonneg (pow_nonneg (by linarith) _) (exp_pos _).le
  calc _ ≤ ((1 - γ / 2) ^ (n + 1) + exp (-((n + 1) * σ2 / 2))) * 23 :=
        mul_le_mul_of_nonneg_left hsq23 hpos
    _ ≤ ((1 - γ / 2) ^ (n + 1) + exp (-0.01995) ^ (n + 1)) * 23 :=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl hex) (by norm_num)
    _ = _ := by ring

theorem errP3 {θ s T : ℝ} {n : ℕ} (hθ : 0 < θ) (hsl : 0.0133 ≤ s ^ 2) (hs0 : 0 < s)
    (hT : θ * ((n : ℝ) + 1) ≤ T) :
    2 * exp (-(s ^ 2 / 2) * T ^ 2 / 2) * √(π / (s ^ 2 / 4)) ≤
      62 * exp (-(s ^ 2 * θ ^ 2 / 4 * ((n : ℝ) + 1) ^ 2)) := by
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have e1' : √(π / (s ^ 2 / 4)) ≤ 31 := by
    have : √(π / (s ^ 2 / 4)) ≤ √(31 ^ 2) := Real.sqrt_le_sqrt (by
      rw [div_le_iff₀ (by positivity)]; nlinarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have e2' : exp (-(s ^ 2 / 2) * T ^ 2 / 2) ≤
      exp (-(s ^ 2 * θ ^ 2 / 4 * ((n : ℝ) + 1) ^ 2)) := by
    apply Real.exp_le_exp.2
    have hTθ : (θ * ((n : ℝ) + 1)) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hT 2
    nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 hTθ)]
  calc 2 * exp (-(s ^ 2 / 2) * T ^ 2 / 2) * √(π / (s ^ 2 / 4)) =
      2 * (exp (-(s ^ 2 / 2) * T ^ 2 / 2) * √(π / (s ^ 2 / 4))) := by ring
    _ ≤ 2 * (exp (-(s ^ 2 * θ ^ 2 / 4 * ((n : ℝ) + 1) ^ 2)) * 31) :=
        mul_le_mul_of_nonneg_left (mul_le_mul e2' e1' (by positivity) (exp_pos _).le)
          (by norm_num)
    _ = _ := by ring


theorem J_lower_clean {γ θ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hθ : 0 < θ) :
    ∃ M : ℕ, ∀ {A : Finset ℕ} {w X : ℕ → ℝ}, (∀ p ∈ A, 0 ≤ w p) → ∑ p ∈ A, w p = 1 →
      (∀ p ∈ A, |X p| ≤ log 2) → ∑ p ∈ A, w p * X p = 0 → ∀ {c T : ℝ} {n : ℕ}, M ≤ n →
      0.0399 ≤ ∑ p ∈ A, w p * X p ^ 2 → ∑ p ∈ A, w p * X p ^ 2 ≤ 0.0402 → |c| ≤ 5 / 2 →
      θ * (n + 1) ≤ T → (∀ t : ℝ, 1 ≤ |t| → |t| ≤ T → ‖lawPhi A w X t‖ ≤ 1 - γ / 2) →
      10 / √(((n + 1 : ℕ) : ℝ)) ≤ (Jint A w X (n + 1) (κ0 / 3) c).re := by
  have hk := kappa_bounds
  obtain ⟨M0, h0⟩ := exists_M_inv 5400 (1 / 8) (by norm_num)
  obtain ⟨M1, h1⟩ := exists_M_pow (r := 1 - γ / 2) (by linarith) (by linarith) 23 (1 / 8)
    (by norm_num)
  obtain ⟨M2, h2⟩ := exists_M_pow (r := exp (-0.01995)) (exp_pos _).le
    (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)) 23 (1 / 8) (by norm_num)
  obtain ⟨M3, h3⟩ := exists_M_exp (c := (κ0 / 3) ^ 2 * θ ^ 2 / 4) (by
    have := kappa_pos; positivity) 62 (1 / 8) (by norm_num)
  refine ⟨max (max (max M0 M1) (max M2 M3)) (⌈1 / θ⌉₊ + 2),
    fun {A w X} hw0 hw1 hX hm {c T n} hnM hσ1 hσ2 hc hT hgap => ?_⟩
  have hcc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcc]
  have hn2 : 2 ≤ n := le_trans (by omega) hnM
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hm0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hc1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hM0 : M0 ≤ n + 1 := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) (le_trans hnM (by omega))
  have hM1 : M1 ≤ n + 1 := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) (le_trans hnM (by omega))
  have hM2 : M2 ≤ n + 1 := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) (le_trans hnM (by omega))
  have hM3 : M3 ≤ n + 1 := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) (le_trans hnM (by omega))
  have e0 := h0 (n + 1) hM0
  have e1 := h1 (n + 1) hM1
  have e2 := h2 (n + 1) hM2
  have e3 := h3 (n + 1) hM3
  rw [hc1] at e0 e1 e2 e3
  have hmθ : 1 / θ ≤ n + 1 := by
    have : ⌈1 / θ⌉₊ ≤ n := le_trans (by omega) hnM
    have := le_trans (Nat.le_ceil _) (by exact_mod_cast this : (⌈1 / θ⌉₊ : ℝ) ≤ n)
    linarith
  have hT1 : 1 ≤ T := by
    have : 1 ≤ θ * (n + 1) := by
      rw [div_le_iff₀ hθ] at hmθ; linarith
    linarith
  set σ2 := ∑ p ∈ A, w p * X p ^ 2 with hσ2'
  have hs0 : 0 < κ0 / 3 := by linarith [kappa_pos]
  have hσpos : 0 < σ2 := by linarith
  have hJ := J_lower hw0 hw1 hX hm hσpos (s := κ0 / 3) (c := c) (T := T) (γ := γ) (n := n)
    hs0 hγ1 hT1 hgap (by omega)
  have hpi := Real.pi_lt_d2
  have hpi' := Real.pi_gt_d2
  have hsq : 0.0133 ≤ (κ0 / 3) ^ 2 := by nlinarith
  have hsq' : (κ0 / 3) ^ 2 ≤ 0.0134 := by nlinarith
  -- main term
  have hmain : 10.5 / √((n : ℝ) + 1) ≤
      √(π / ((κ0 / 3) ^ 2 / 2 + (n + 1) * σ2 / 2)) := by
    have : (10.5 : ℝ) / √((n : ℝ) + 1) = √(10.5 ^ 2 / ((n : ℝ) + 1)) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [this]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ hm0 (by positivity)]
    nlinarith
  have hsq0 : 0 < κ0 / 3 := hs0
  have P1 := errP1 hn2 hσ1 hσ2 hc
  have P2 := errP2 (n := n) hγ hγ1 hσ1 hsq hs0
  have P3 := errP3 (n := n) hθ hsq hs0 hT
  have hs : 1 / 8 / √((n : ℝ) + 1) * 4 = 1 / 2 / √((n : ℝ) + 1) := by ring
  have e1'' : 23 * (1 - γ / 2) ^ (n + 1) ≤ 1 / 8 / √((n : ℝ) + 1) := e1
  have e2'' : 23 * exp (-0.01995) ^ (n + 1) ≤ 1 / 8 / √((n : ℝ) + 1) := e2
  have e3'' : 62 * exp (-((κ0 / 3) ^ 2 * θ ^ 2 / 4 * ((n : ℝ) + 1) ^ 2)) ≤
      1 / 8 / √((n : ℝ) + 1) := e3
  have hfin : 10 / √((n : ℝ) + 1) = 10.5 / √((n : ℝ) + 1) - 1 / 2 / √((n : ℝ) + 1) := by ring
  linarith [hJ, hmain, P1, P2, P3, e0, e1'', e2'', e3'', hs, hfin]

end IntegerFactorization
