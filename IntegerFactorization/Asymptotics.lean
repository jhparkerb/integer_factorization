import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Subexponential scales and the strong-induction runtime closure (§2.1, §6 Step 4)

* `Lam x = (ln x)^{1/3} (ln max(e, ln x))^{2/3}`, so that `F_c(x) = exp(c · Lam x)` is the
  function `F_c` of §2.1 (agreeing with `L_x(1/3, c)` for `x ≥ e^e`).
* `Lam_half_sqrt_le`: `Lam(√N/2) ≤ 2^{-1/3} Lam(N)` — the contraction used for recursive calls
  on the cofactors `x₁, y₁ ≤ √N/2`.
* `strong_induction_closure`: the abstract form of §6 Step 4: if
  `T(N) ≤ exp(c' Lam N) · (1 + max_{M ≤ √N/2} T(M))` for large `N` and
  `c' + 2^{-1/3} c < c`, then `T(N) ≤ C · exp(c Lam N)` for all `N`.
* `paper_constants`: the specific numerology `21.2 + 104 · 2^{-1/3} < 104`.
-/

namespace IntegerFactorization

open Real

/-- `Λ_{1/3}` with the `ln ln` clamped as in the paper's `F_c`. -/
noncomputable def Lam (x : ℝ) : ℝ :=
  (log x) ^ ((1 : ℝ) / 3) * (log (max (exp 1) (log x))) ^ ((2 : ℝ) / 3)

/-- `F_c(x) = exp(c · Λ_{1/3}(x))`. -/
noncomputable def Fc (c x : ℝ) : ℝ := exp (c * Lam x)

theorem log_max_nonneg (y : ℝ) : 0 ≤ log (max (exp 1) y) := by
  apply log_nonneg
  exact le_trans (one_le_exp (by norm_num)) (le_max_left _ _)

theorem Lam_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ Lam x := by
  unfold Lam
  have := log_nonneg hx
  have := log_max_nonneg (log x)
  positivity

theorem Lam_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : Lam x ≤ Lam y := by
  unfold Lam
  have hlx := log_nonneg hx
  have hle : log x ≤ log y := log_le_log (by linarith) hxy
  have h2 : log (max (exp 1) (log x)) ≤ log (max (exp 1) (log y)) :=
    log_le_log (lt_of_lt_of_le (exp_pos 1) (le_max_left _ _)) (max_le_max le_rfl hle)
  apply mul_le_mul
  · exact rpow_le_rpow hlx hle (by norm_num)
  · exact rpow_le_rpow (log_max_nonneg _) h2 (by norm_num)
  · exact rpow_nonneg (log_max_nonneg _) _
  · exact rpow_nonneg (by linarith) _

/-- Contraction of the subexponential scale under `N ↦ √N/2`. -/
theorem Lam_half_sqrt_le {N : ℝ} (hN : 4 ≤ N) :
    Lam (sqrt N / 2) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 3) * Lam N := by
  have hN0 : 0 < N := by linarith
  have hs : 2 ≤ sqrt N := by
    rw [show (2 : ℝ) = sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hN
  have hx1 : 1 ≤ sqrt N / 2 := by linarith
  have hlogx : log (sqrt N / 2) ≤ log N / 2 := by
    rw [log_div (by linarith) (by norm_num), log_sqrt hN0.le]
    have := log_pos (show (1 : ℝ) < 2 by norm_num)
    linarith
  have hlx0 := log_nonneg hx1
  have hlN : 0 ≤ log N := log_nonneg (by linarith)
  unfold Lam
  have h1 : log (sqrt N / 2) ^ ((1 : ℝ) / 3) ≤
      (2 : ℝ) ^ (-(1 : ℝ) / 3) * log N ^ ((1 : ℝ) / 3) := by
    calc log (sqrt N / 2) ^ ((1 : ℝ) / 3) ≤ (log N / 2) ^ ((1 : ℝ) / 3) :=
          rpow_le_rpow hlx0 hlogx (by norm_num)
      _ = (2 : ℝ) ^ (-(1 : ℝ) / 3) * log N ^ ((1 : ℝ) / 3) := by
          rw [div_rpow hlN (by norm_num), div_eq_mul_inv, mul_comm,
            ← rpow_neg (by norm_num)]
          ring_nf
  have h2 : log (max (exp 1) (log (sqrt N / 2))) ^ ((2 : ℝ) / 3) ≤
      log (max (exp 1) (log N)) ^ ((2 : ℝ) / 3) := by
    apply rpow_le_rpow (log_max_nonneg _) _ (by norm_num)
    apply log_le_log (lt_of_lt_of_le (exp_pos 1) (le_max_left _ _))
    exact max_le_max le_rfl (by linarith)
  calc _ ≤ ((2 : ℝ) ^ (-(1 : ℝ) / 3) * log N ^ ((1 : ℝ) / 3)) *
        log (max (exp 1) (log N)) ^ ((2 : ℝ) / 3) :=
        mul_le_mul h1 h2 (rpow_nonneg (log_max_nonneg _) _) (by positivity)
    _ = _ := by ring

/-- `Lam N → ∞`; concretely `Lam x ≥ (ln x)^{1/3}` for `x ≥ 1`. -/
theorem Lam_ge {x : ℝ} (hx : 1 ≤ x) : (log x) ^ ((1 : ℝ) / 3) ≤ Lam x := by
  unfold Lam
  have hl : 1 ≤ log (max (exp 1) (log x)) := by
    rw [le_log_iff_exp_le (lt_of_lt_of_le (exp_pos 1) (le_max_left _ _))]
    exact le_max_left _ _
  have : 1 ≤ log (max (exp 1) (log x)) ^ ((2 : ℝ) / 3) := one_le_rpow hl (by norm_num)
  have h0 : 0 ≤ (log x) ^ ((1 : ℝ) / 3) := rpow_nonneg (log_nonneg hx) _
  nlinarith

theorem Lam_eventually_ge (K : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K ≤ Lam N := by
  -- take `N₀ ≥ exp (max 0 K ^ 3)`
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (exp ((max 0 K) ^ 3))
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hNN₀ : (N₀ : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left _ _) hN
  have hlog : (max 0 K) ^ 3 ≤ log N := by
    rw [le_log_iff_exp_le (by linarith)]; linarith
  have hK0 : 0 ≤ max 0 K := le_max_left _ _
  calc K ≤ max 0 K := le_max_right _ _
    _ = ((max 0 K) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
        rw [← rpow_mul hK0]; norm_num
    _ ≤ (log N) ^ ((1 : ℝ) / 3) := by
        apply rpow_le_rpow (by positivity) (by exact_mod_cast hlog) (by norm_num)
    _ ≤ Lam N := Lam_ge hN1

/-- **Strong-induction closure (§6, Step 4).**
Suppose for all `N > N₀`, whenever `S` bounds `T(M)` for all `2 ≤ M ≤ √N/2`, we have
`T(N) ≤ exp(c' Λ(N)) (1 + S)`. If `c' + 2^{-1/3} c < c`, then `T(N) ≤ C · F_c(N)` for all
`N ≥ 1`. -/
theorem strong_induction_closure (T : ℕ → ℝ) (hT0 : ∀ N, 0 ≤ T N) (c c' : ℝ) (hc' : 0 ≤ c')
    (hcc : c' + (2 : ℝ) ^ (-(1 : ℝ) / 3) * c < c) (N₀ : ℕ)
    (hrec : ∀ N : ℕ, N₀ < N → ∀ S : ℝ,
      (∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ sqrt N / 2 → T M ≤ S) →
      T N ≤ exp (c' * Lam N) * (1 + S)) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → T N ≤ C * Fc c N := by
  set ρ : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 3) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hc0 : 0 < c := by
    by_contra h; push Not at h; nlinarith
  set δ := c - c' - ρ * c with hδ
  have hδ0 : 0 < δ := by linarith
  obtain ⟨N₁, hN₁⟩ := Lam_eventually_ge (log 2 / δ)
  set N₂ := max (max N₀ N₁) 4
  set C : ℝ := 1 + ∑ n ∈ Finset.range (N₂ + 1), T n with hC
  have hC1 : 1 ≤ C := by
    have := Finset.sum_nonneg (fun n (_ : n ∈ Finset.range (N₂ + 1)) => hT0 n); linarith
  have hF1 : ∀ x : ℝ, 1 ≤ x → 1 ≤ Fc c x := fun x hx =>
    one_le_exp (mul_nonneg hc0.le (Lam_nonneg hx))
  refine ⟨C, fun N => ?_⟩
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro hN
  by_cases hsmall : N ≤ N₂
  · have : T N ≤ ∑ n ∈ Finset.range (N₂ + 1), T n :=
      Finset.single_le_sum (fun n _ => hT0 n) (Finset.mem_range.2 (by omega))
    have hF := hF1 N (by exact_mod_cast hN)
    nlinarith
  push Not at hsmall
  have hN4 : (4 : ℝ) ≤ N := by
    have : 4 ≤ N₂ := le_max_right _ _
    exact_mod_cast (by omega : 4 ≤ N)
  have hN0 : N₀ < N := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hsmall
  have hNN₁ : N₁ ≤ N := by
    have : N₁ ≤ N₂ := le_trans (le_max_right _ _) (le_max_left _ _)
    omega
  set S := C * exp (c * (ρ * Lam N)) with hS
  have hbound : ∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ sqrt N / 2 → T M ≤ S := by
    intro M hM2 hMs
    have hMN : M < N := by
      have hsq : sqrt (N : ℝ) / 2 < N := by
        have h1 : sqrt (N : ℝ) ≤ N := by
          rw [sqrt_le_left (by linarith)]
          nlinarith
        have : 0 < sqrt (N : ℝ) := sqrt_pos.2 (by linarith)
        linarith
      exact_mod_cast lt_of_le_of_lt hMs hsq
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    calc T M ≤ C * Fc c M := ih M hMN (by omega)
      _ ≤ C * exp (c * (ρ * Lam N)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply exp_le_exp.2
        apply mul_le_mul_of_nonneg_left _ hc0.le
        exact le_trans (Lam_mono hM1 hMs) (Lam_half_sqrt_le hN4)
  have hstep := hrec N hN0 S hbound
  have hLam : log 2 / δ ≤ Lam N := hN₁ N hNN₁
  have h2 : 2 ≤ exp (δ * Lam N) := by
    have : log 2 ≤ δ * Lam N := by
      rw [div_le_iff₀ hδ0] at hLam; linarith
    calc (2 : ℝ) = exp (log 2) := (exp_log (by norm_num)).symm
      _ ≤ _ := exp_le_exp.2 this
  have hLam0 : 0 ≤ Lam N := Lam_nonneg (by linarith)
  -- `1 + S ≤ 2 C exp(ρ c Λ)`
  have hE1 : 1 ≤ exp (c * (ρ * Lam N)) := one_le_exp (by positivity)
  have h1S : 1 + S ≤ 2 * C * exp (c * (ρ * Lam N)) := by
    rw [hS]; nlinarith
  calc T N ≤ exp (c' * Lam N) * (1 + S) := hstep
    _ ≤ exp (c' * Lam N) * (2 * C * exp (c * (ρ * Lam N))) :=
        mul_le_mul_of_nonneg_left h1S (exp_pos _).le
    _ = C * (2 * exp ((c' + ρ * c) * Lam N)) := by
        rw [show (c' + ρ * c) * Lam N = c' * Lam N + c * (ρ * Lam N) by ring, exp_add]; ring
    _ ≤ C * (exp (δ * Lam N) * exp ((c' + ρ * c) * Lam N)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = C * Fc c N := by
        rw [Fc, ← exp_add]; congr 2; rw [hδ]; ring

/-- The paper's numerology (§1.2, §6 Step 4): `2^{-1/3} < 0.7938`, hence
`104 · 2^{-1/3} < 82.56` and `21.15 + 82.56 = 103.71 < 104`. -/
theorem two_rpow_neg_third_lt : (2 : ℝ) ^ (-(1 : ℝ) / 3) < 0.7938 := by
  have h : ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) = 1 / 2 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]
    norm_num
  by_contra hge
  push Not at hge
  have : (0.7938 : ℝ) ^ 3 ≤ ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hge 3
  rw [h] at this
  norm_num at this

theorem paper_constants : (21.15 : ℝ) + (2 : ℝ) ^ (-(1 : ℝ) / 3) * 104 < 104 := by
  have := two_rpow_neg_third_lt
  linarith

/-- Instantiation: a recurrence with `≤ L_N(1/3, 21.15)` overhead per level and recursive calls
on integers `≤ √N/2` resolves to `T(N) ≤ C · F_{104}(N)`. -/
theorem runtime_closure_104 (T : ℕ → ℝ) (hT0 : ∀ N, 0 ≤ T N) (N₀ : ℕ)
    (hrec : ∀ N : ℕ, N₀ < N → ∀ S : ℝ,
      (∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ sqrt N / 2 → T M ≤ S) →
      T N ≤ exp (21.15 * Lam N) * (1 + S)) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → T N ≤ C * Fc 104 N :=
  strong_induction_closure T hT0 104 21.15 (by norm_num) paper_constants N₀ hrec

/-- Contraction of the subexponential scale under `N ↦ N^{1/10}` (the descent's recursive calls
on integers `≤ N^{1/10}`, §6 Step 4). -/
theorem Lam_rpow_tenth_le {N : ℝ} (hN : 1 ≤ N) :
    Lam (N ^ ((1 : ℝ) / 10)) ≤ (10 : ℝ) ^ (-(1 : ℝ) / 3) * Lam N := by
  have hN0 : 0 < N := by linarith
  have hlN : 0 ≤ log N := log_nonneg hN
  have hlog : log (N ^ ((1 : ℝ) / 10)) = log N / 10 := by
    rw [log_rpow hN0]; ring
  unfold Lam
  rw [hlog]
  have h1 : (log N / 10) ^ ((1 : ℝ) / 3) = (10 : ℝ) ^ (-(1 : ℝ) / 3) * log N ^ ((1 : ℝ) / 3) := by
    rw [div_rpow hlN (by norm_num), div_eq_mul_inv, mul_comm, ← rpow_neg (by norm_num)]
    ring_nf
  have h2 : log (max (exp 1) (log N / 10)) ^ ((2 : ℝ) / 3) ≤
      log (max (exp 1) (log N)) ^ ((2 : ℝ) / 3) := by
    apply rpow_le_rpow (log_max_nonneg _) _ (by norm_num)
    apply log_le_log (lt_of_lt_of_le (exp_pos 1) (le_max_left _ _))
    exact max_le_max le_rfl (by linarith)
  rw [h1, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (rpow_nonneg hlN _))
    (by positivity)

/-- `10^{-1/3} < 0.4642`. -/
theorem ten_rpow_neg_third_lt : (10 : ℝ) ^ (-(1 : ℝ) / 3) < 0.4642 := by
  have h : ((10 : ℝ) ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) = 1 / 10 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]
    norm_num
  by_contra hge
  push Not at hge
  have : (0.4642 : ℝ) ^ 3 ≤ ((10 : ℝ) ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hge 3
  rw [h] at this
  norm_num at this

/-- **Strong-induction closure with two recursion scales (§6 Steps 2 and 4).**
Suppose for all `N > N₀`, whenever `S₁` bounds `T(M)` for `2 ≤ M ≤ √N/2` and `S₂` bounds `T(M)`
for `2 ≤ M ≤ N^{1/10}`, we have `T(N) ≤ e^{c₀Λ} + e^{c₁Λ} S₁ + e^{c₂Λ} S₂` (`Λ = Lam N`). If
`c₀ < c`, `c₁ + 2^{-1/3} c < c` and `c₂ + 10^{-1/3} c < c`, then `T(N) ≤ C · F_c(N)` for all
`N ≥ 1`. -/
theorem strong_induction_closure3 (T : ℕ → ℝ) (hT0 : ∀ N, 0 ≤ T N) (c c₀ c₁ c₂ : ℝ)
    (hc₁ : 0 ≤ c₁) (h₀ : c₀ < c)
    (h₁ : c₁ + (2 : ℝ) ^ (-(1 : ℝ) / 3) * c < c)
    (h₂ : c₂ + (10 : ℝ) ^ (-(1 : ℝ) / 3) * c < c) (N₀ : ℕ)
    (hrec : ∀ N : ℕ, N₀ < N → ∀ S₁ S₂ : ℝ, 0 ≤ S₁ → 0 ≤ S₂ →
      (∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ sqrt N / 2 → T M ≤ S₁) →
      (∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) → T M ≤ S₂) →
      T N ≤ exp (c₀ * Lam N) + exp (c₁ * Lam N) * S₁ + exp (c₂ * Lam N) * S₂) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → T N ≤ C * Fc c N := by
  set ρ : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 3) with hρ
  set τ : ℝ := (10 : ℝ) ^ (-(1 : ℝ) / 3) with hτ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hτ0 : 0 < τ := by positivity
  have hc0 : 0 < c := by
    by_contra h; push Not at h; nlinarith
  set δ := min (c - c₀) (min (c - c₁ - ρ * c) (c - c₂ - τ * c)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδa : c₀ ≤ c - δ := by
    have := min_le_left (c - c₀) (min (c - c₁ - ρ * c) (c - c₂ - τ * c)); linarith
  have hδb : c₁ + ρ * c ≤ c - δ := by
    have := min_le_right (c - c₀) (min (c - c₁ - ρ * c) (c - c₂ - τ * c))
    have := min_le_left (c - c₁ - ρ * c) (c - c₂ - τ * c); linarith
  have hδc : c₂ + τ * c ≤ c - δ := by
    have := min_le_right (c - c₀) (min (c - c₁ - ρ * c) (c - c₂ - τ * c))
    have := min_le_right (c - c₁ - ρ * c) (c - c₂ - τ * c); linarith
  obtain ⟨N₁, hN₁⟩ := Lam_eventually_ge (log 3 / δ)
  set N₂ := max (max N₀ N₁) 4
  set C : ℝ := 1 + ∑ n ∈ Finset.range (N₂ + 1), T n with hC
  have hC1 : 1 ≤ C := by
    have := Finset.sum_nonneg (fun n (_ : n ∈ Finset.range (N₂ + 1)) => hT0 n); linarith
  have hF1 : ∀ x : ℝ, 1 ≤ x → 1 ≤ Fc c x := fun x hx =>
    one_le_exp (mul_nonneg hc0.le (Lam_nonneg hx))
  refine ⟨C, fun N => ?_⟩
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro hN
  by_cases hsmall : N ≤ N₂
  · have : T N ≤ ∑ n ∈ Finset.range (N₂ + 1), T n :=
      Finset.single_le_sum (fun n _ => hT0 n) (Finset.mem_range.2 (by omega))
    have hF := hF1 N (by exact_mod_cast hN)
    nlinarith
  push Not at hsmall
  have hN4 : (4 : ℝ) ≤ N := by
    have : 4 ≤ N₂ := le_max_right _ _
    exact_mod_cast (by omega : 4 ≤ N)
  have hN0 : N₀ < N := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hsmall
  have hNN₁ : N₁ ≤ N := by
    have : N₁ ≤ N₂ := le_trans (le_max_right _ _) (le_max_left _ _)
    omega
  have hLam0 : 0 ≤ Lam N := Lam_nonneg (by linarith)
  set S₁ := C * exp (c * (ρ * Lam N)) with hS₁
  set S₂ := C * exp (c * (τ * Lam N)) with hS₂
  have hb₁ : ∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ sqrt N / 2 → T M ≤ S₁ := by
    intro M hM2 hMs
    have hMN : M < N := by
      have hsq : sqrt (N : ℝ) / 2 < N := by
        have h1 : sqrt (N : ℝ) ≤ N := by
          rw [sqrt_le_left (by linarith)]
          nlinarith
        have : 0 < sqrt (N : ℝ) := sqrt_pos.2 (by linarith)
        linarith
      exact_mod_cast lt_of_le_of_lt hMs hsq
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    calc T M ≤ C * Fc c M := ih M hMN (by omega)
      _ ≤ S₁ := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply exp_le_exp.2
        apply mul_le_mul_of_nonneg_left _ hc0.le
        exact le_trans (Lam_mono hM1 hMs) (Lam_half_sqrt_le hN4)
  have hb₂ : ∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) → T M ≤ S₂ := by
    intro M hM2 hMs
    have hMN : M < N := by
      have : (N : ℝ) ^ ((1 : ℝ) / 10) < N := by
        conv_rhs => rw [← rpow_one (N : ℝ)]
        exact rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
      exact_mod_cast lt_of_le_of_lt hMs this
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    calc T M ≤ C * Fc c M := ih M hMN (by omega)
      _ ≤ S₂ := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply exp_le_exp.2
        apply mul_le_mul_of_nonneg_left _ hc0.le
        exact le_trans (Lam_mono hM1 hMs) (Lam_rpow_tenth_le (by linarith))
  have hstep := hrec N hN0 S₁ S₂ (by positivity) (by positivity) hb₁ hb₂
  have hLam : log 3 / δ ≤ Lam N := hN₁ N hNN₁
  have h3 : 3 ≤ exp (δ * Lam N) := by
    have : log 3 ≤ δ * Lam N := by
      rw [div_le_iff₀ hδ0] at hLam; linarith
    calc (3 : ℝ) = exp (log 3) := (exp_log (by norm_num)).symm
      _ ≤ _ := exp_le_exp.2 this
  set E := exp ((c - δ) * Lam N) with hE
  have hEpos : 0 < E := exp_pos _
  have ha : exp (c₀ * Lam N) ≤ C * E := by
    calc exp (c₀ * Lam N) ≤ E := exp_le_exp.2 (mul_le_mul_of_nonneg_right hδa hLam0)
      _ ≤ C * E := le_mul_of_one_le_left hEpos.le hC1
  have hb : exp (c₁ * Lam N) * S₁ ≤ C * E := by
    rw [hS₁, mul_left_comm, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply exp_le_exp.2
    nlinarith
  have hc : exp (c₂ * Lam N) * S₂ ≤ C * E := by
    rw [hS₂, mul_left_comm, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply exp_le_exp.2
    nlinarith
  calc T N ≤ C * (3 * E) := by linarith
    _ ≤ C * (exp (δ * Lam N) * E) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact mul_le_mul_of_nonneg_right h3 hEpos.le
    _ = C * Fc c N := by
        rw [Fc, hE, ← exp_add]; congr 2; ring

/-- The exponents of §6 Step 4 close: `104·2^{-1/3} < 82.56` and `104·10^{-1/3} < 48.28`. -/
theorem runtime_constants_close : (21.4 : ℝ) + (2 : ℝ) ^ (-(1 : ℝ) / 3) * 104 < 104 ∧
    (55 : ℝ) + (10 : ℝ) ^ (-(1 : ℝ) / 3) * 104 < 104 := by
  have := two_rpow_neg_third_lt
  have := ten_rpow_neg_third_lt
  constructor <;> nlinarith

/-- The space exponent of §6 Step 2 closes (additive recursion): `0 + 2^{-1/3}·38 < 38`. -/
theorem space_constants_close : (0 : ℝ) + (2 : ℝ) ^ (-(1 : ℝ) / 3) * 38 < 38 ∧
    (0 : ℝ) + (10 : ℝ) ^ (-(1 : ℝ) / 3) * 38 < 38 := by
  have := two_rpow_neg_third_lt
  have := ten_rpow_neg_third_lt
  constructor <;> nlinarith

end IntegerFactorization
