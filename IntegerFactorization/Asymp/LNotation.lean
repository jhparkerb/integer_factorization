import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Size
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import IntegerFactorization.Statement
import IntegerFactorization.Asymptotics

/-!
# Subexponential notation (T0.1)

`Lambda13` (from `Statement.lean`), `Lambda23`, `Ups` and the scales `L_x(1/3, c)`,
`L_x(2/3, c)` of paper §2.1 (PDF p. 7), and the asymptotic toolkit: polylogarithmic
factors are `L_N[1/3, o(1)]` (`polylog_le_L13`), closure of `LeL13` under `+`, `·`, `max`,
the bridge `Fc = L13`, and `LeL13_transfer`.
-/

namespace IntegerFactorization

open Real Filter Asymptotics
open scoped ENNReal

/-- `Λ_{2/3}(x) = (ln x)^{2/3} (ln ln x)^{1/3}`. -/
noncomputable def Lambda23 (x : ℝ) : ℝ := (log x) ^ ((2 : ℝ) / 3) * (log (log x)) ^ ((1 : ℝ) / 3)

/-- `Υ(x) = (ln x / ln ln x)^{1/3}`. -/
noncomputable def Ups (x : ℝ) : ℝ := (log x / log (log x)) ^ ((1 : ℝ) / 3)

/-- `L_x(1/3, c) = exp(c Λ_{1/3}(x))`. -/
noncomputable def L13 (x c : ℝ) : ℝ := exp (c * Lambda13 x)

/-- `L_x(2/3, c) = exp(c Λ_{2/3}(x))`. -/
noncomputable def L23 (x c : ℝ) : ℝ := exp (c * Lambda23 x)

/-! ### Polylogarithmic factors and the input length -/

theorem Lambda13_nonneg_of_one_le_log {x : ℝ} (hx : 1 ≤ log x) : 0 ≤ Lambda13 x := by
  unfold Lambda13
  have : 0 ≤ log (log x) := log_nonneg hx
  positivity

/-- For `log log x ≥ 1`, `(log x)^{1/3} ≤ Λ_{1/3}(x)`. -/
theorem rpow_third_le_Lambda13 {x : ℝ} (hx : exp 1 ≤ log x) :
    log x ^ ((1 : ℝ) / 3) ≤ Lambda13 x := by
  unfold Lambda13
  have hl : 0 ≤ log x := le_trans (exp_pos 1).le hx
  have hll : 1 ≤ log (log x) := by
    rw [le_log_iff_exp_le (lt_of_lt_of_le (exp_pos 1) hx)]; exact hx
  have : 1 ≤ log (log x) ^ ((2 : ℝ) / 3) := one_le_rpow hll (by norm_num)
  calc log x ^ ((1 : ℝ) / 3) = log x ^ ((1 : ℝ) / 3) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

/-- Eventually `exp 1 ≤ log N`. -/
theorem eventually_exp_one_le_log : ∀ᶠ N : ℕ in atTop, exp 1 ≤ log (N : ℝ) :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _

/-- `Λ_{1/3}(N) → ∞`-type lower bound: `δ (log N)^{1/3} → ∞`. -/
theorem tendsto_log_rpow_third (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => δ * log (N : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
  ((tendsto_rpow_atTop (by norm_num)).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop hδ

/-- **T0.1** Polylogarithmic factors are `L_N[1/3, o(1)]`: for every `K`, `k` and `δ > 0`,
eventually `K (log N + 1)^k ≤ exp(δ Λ_{1/3}(N))`. -/
theorem polylog_le_L13 (K : ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, K * (log (N : ℝ) + 1) ^ k ≤ exp (δ * Lambda13 N) := by
  -- with `x = δ (log N)^{1/3}`, `log N + 1 ≤ 2 (x/δ)^3`
  have hpoly : (fun x : ℝ => K * (2 * (x / δ) ^ 3) ^ k) =o[atTop] exp := by
    have : (fun x : ℝ => K * (2 * (x / δ) ^ 3) ^ k) =
        fun x => (K * (2 / δ ^ 3) ^ k) * x ^ (3 * k) := by
      funext x; rw [pow_mul, mul_assoc, ← mul_pow, div_pow]; ring
    rw [this]
    exact isLittleO_pow_exp_atTop.const_mul_left _
  have hb := (hpoly.bound one_pos)
  filter_upwards [(tendsto_log_rpow_third δ hδ).eventually hb, eventually_exp_one_le_log]
    with N hN he
  simp only [norm_mul, one_mul, norm_eq_abs, abs_exp] at hN
  set L := log (N : ℝ)
  have hL0 : 0 ≤ L := le_trans (exp_pos 1).le he
  have hL1 : 1 ≤ L := le_trans (by linarith [add_one_le_exp (1:ℝ)]) he
  have hx : (δ * L ^ ((1 : ℝ) / 3) / δ) ^ 3 = L := by
    rw [mul_div_cancel_left₀ _ hδ.ne', ← rpow_natCast, ← rpow_mul hL0]; norm_num
  rw [hx] at hN
  calc K * (L + 1) ^ k ≤ |K| * (2 * L) ^ k := by
        apply mul_le_mul (le_abs_self K) (pow_le_pow_left₀ (by linarith) (by linarith) k)
          (by positivity) (abs_nonneg _)
    _ = |K| * |(2 * L) ^ k| := by rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (2 * L) ^ k)]
    _ ≤ exp (δ * L ^ ((1 : ℝ) / 3)) := hN
    _ ≤ exp (δ * Lambda13 N) :=
        exp_le_exp.2 (mul_le_mul_of_nonneg_left (rpow_third_le_Lambda13 he) hδ.le)

/-- **T0.1** `exp((ln ln N)²) = L_N[1/3, o(1)]` (the descent tree size of Lemma 4.6(1)). -/
theorem exp_loglog_sq_le_L13 {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, exp (log (log (N : ℝ)) ^ 2) ≤ exp (δ * Lambda13 N) := by
  have hb := (isLittleO_pow_exp_atTop (n := 2)).bound (show 0 < δ / 9 by positivity)
  have hy : Tendsto (fun N : ℕ => log (log (N : ℝ)) / 3) atTop atTop :=
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).atTop_div_const
      (by norm_num)
  filter_upwards [hy.eventually hb, eventually_exp_one_le_log] with N hN he
  simp only [norm_pow, norm_eq_abs, abs_exp, sq_abs] at hN
  have hl : 0 < log (N : ℝ) := lt_of_lt_of_le (exp_pos 1) he
  have hr : exp (log (log (N : ℝ)) / 3) = log (N : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [rpow_def_of_pos hl]; ring_nf
  rw [hr] at hN
  apply exp_le_exp.2
  calc log (log (N : ℝ)) ^ 2 = 9 * (log (log (N : ℝ)) / 3) ^ 2 := by ring
    _ ≤ 9 * (δ / 9 * log (N : ℝ) ^ ((1 : ℝ) / 3)) := by linarith
    _ = δ * log (N : ℝ) ^ ((1 : ℝ) / 3) := by ring
    _ ≤ δ * Lambda13 N := mul_le_mul_of_nonneg_left (rpow_third_le_Lambda13 he) hδ.le

/-- `Nat.size N ≤ 2 log N + 1`. -/
theorem size_le_two_log_add_one (N : ℕ) : (Nat.size N : ℝ) ≤ 2 * log (N : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hs : Nat.size N ≤ Nat.log 2 N + 1 :=
    Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) N)
  have hp : ((2 : ℝ) ^ Nat.log 2 N) ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have hl : (Nat.log 2 N : ℝ) * log 2 ≤ log N := by
    rw [← log_pow]; exact log_le_log (by positivity) hp
  have h2 : (1 : ℝ) / 2 < log 2 := by
    have := log_two_gt_d9; linarith
  have : (Nat.log 2 N : ℝ) ≤ 2 * log N := by
    have h0 : (0 : ℝ) ≤ Nat.log 2 N := by positivity
    nlinarith
  calc (Nat.size N : ℝ) ≤ Nat.log 2 N + 1 := by exact_mod_cast hs
    _ ≤ _ := by linarith


/-! ### Products of scales and closure properties of `LeL13` -/

theorem L13_mul (x a b : ℝ) : L13 x a * L13 x b = L13 x (a + b) := by
  unfold L13; rw [← exp_add]; ring_nf

theorem L23_mul (x a b : ℝ) : L23 x a * L23 x b = L23 x (a + b) := by
  unfold L23; rw [← exp_add]; ring_nf

/-- `Λ_{1/3}(N) ≥ 0` eventually. -/
theorem eventually_Lambda13_nonneg : ∀ᶠ N : ℕ in atTop, 0 ≤ Lambda13 N := by
  filter_upwards [eventually_exp_one_le_log] with N he
  exact Lambda13_nonneg_of_one_le_log (le_trans (by linarith [add_one_le_exp (1:ℝ)]) he)

theorem LeL13.mono {f g : ℕ → ℝ≥0∞} {c c' : ℝ} (hf : LeL13 f c) (hc : c ≤ c')
    (hg : ∀ᶠ N in atTop, g N ≤ f N) : LeL13 g c' := by
  intro ε hε
  filter_upwards [hf ε hε, hg, eventually_Lambda13_nonneg] with N h1 h2 h3
  refine h2.trans (h1.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)))
  exact mul_le_mul_of_nonneg_right (by linarith) h3

theorem LeL13.mul {f g : ℕ → ℝ≥0∞} {a b : ℝ} (hf : LeL13 f a) (hg : LeL13 g b) :
    LeL13 (fun N => f N * g N) (a + b) := by
  intro ε hε
  filter_upwards [hf (ε / 2) (by linarith), hg (ε / 2) (by linarith)] with N h1 h2
  calc f N * g N ≤ ENNReal.ofReal (exp ((a + ε / 2) * Lambda13 N)) *
        ENNReal.ofReal (exp ((b + ε / 2) * Lambda13 N)) := mul_le_mul' h1 h2
    _ = _ := by rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; ring_nf

theorem LeL13.max {f g : ℕ → ℝ≥0∞} {c : ℝ} (hf : LeL13 f c) (hg : LeL13 g c) :
    LeL13 (fun N => Max.max (f N) (g N)) c := by
  intro ε hε
  filter_upwards [hf ε hε, hg ε hε] with N h1 h2
  exact max_le h1 h2

theorem LeL13.add {f g : ℕ → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) (hf : LeL13 f c) (hg : LeL13 g c) :
    LeL13 (fun N => f N + g N) c := by
  intro ε hε
  filter_upwards [hf (ε / 2) (by linarith), hg (ε / 2) (by linarith),
    polylog_le_L13 2 0 (show 0 < ε / 2 by linarith), eventually_Lambda13_nonneg] with N h1 h2 h3 h0
  simp only [pow_zero, mul_one] at h3
  calc f N + g N ≤ ENNReal.ofReal (exp ((c + ε / 2) * Lambda13 N)) +
        ENNReal.ofReal (exp ((c + ε / 2) * Lambda13 N)) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * exp ((c + ε / 2) * Lambda13 N)) := by
        rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, two_mul]
    _ ≤ ENNReal.ofReal (exp (ε / 2 * Lambda13 N) * exp ((c + ε / 2) * Lambda13 N)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h3 (exp_pos _).le)
    _ = _ := by rw [← exp_add]; ring_nf

/-- **T0.1** The paper's `F_c` agrees with `L_x(1/3, c)` once `ln x ≥ e`. -/
theorem Lam_eq_Lambda13 {x : ℝ} (hx : exp 1 ≤ log x) : Lam x = Lambda13 x := by
  unfold Lam Lambda13; rw [max_eq_right hx]

theorem Fc_eq_L13 {x c : ℝ} (hx : exp 1 ≤ log x) : Fc c x = L13 x c := by
  unfold Fc L13; rw [Lam_eq_Lambda13 hx]

/-- **T0.1** `f ≤ L_N[1/3, c]` implies `K (f + size N + 1) ≤ L_N[1/3, c + 1]`: a constant
factor and the input length cost one unit of exponent. -/
theorem LeL13_transfer (f : ℕ → ℝ≥0∞) (c K : ℝ) (hc : 0 ≤ c) (hf : LeL13 f c) :
    LeL13 (fun N => ENNReal.ofReal K * (f N + (Nat.size N : ℝ≥0∞) + 1)) (c + 1) := by
  intro ε hε
  filter_upwards [hf ε hε, polylog_le_L13 (3 * max K 0) 1 one_pos, eventually_exp_one_le_log]
    with N hfN hpN he
  set Λ := Lambda13 N
  have hΛ : 0 ≤ Λ := Lambda13_nonneg_of_one_le_log
    (le_trans (by linarith [add_one_le_exp (1:ℝ)]) he)
  have hL : 0 ≤ log (N : ℝ) := le_trans (exp_pos 1).le he
  set A := exp ((c + ε) * Λ)
  have hA : 1 ≤ A := one_le_exp (by positivity)
  have hs := size_le_two_log_add_one N
  have hs0 : (0 : ℝ) ≤ Nat.size N := by positivity
  rw [pow_one, one_mul] at hpN
  calc ENNReal.ofReal K * (f N + (Nat.size N : ℝ≥0∞) + 1)
      ≤ ENNReal.ofReal (max K 0) * (ENNReal.ofReal A + ENNReal.ofReal (Nat.size N) +
          ENNReal.ofReal 1) := by
        gcongr
        · exact le_max_left _ _
        · rw [ENNReal.ofReal_natCast]
        · simp
    _ = ENNReal.ofReal (max K 0 * (A + Nat.size N + 1)) := by
        rw [← ENNReal.ofReal_add (by positivity) hs0, ← ENNReal.ofReal_add (by positivity)
          zero_le_one, ENNReal.ofReal_mul (le_max_right _ _)]
    _ ≤ ENNReal.ofReal (exp ((c + 1 + ε) * Λ)) := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : A + Nat.size N + 1 ≤ A * (3 * (log N + 1)) := by nlinarith
        have hK : 0 ≤ max K 0 := le_max_right _ _
        calc max K 0 * (A + Nat.size N + 1) ≤ max K 0 * (A * (3 * (log N + 1))) :=
              mul_le_mul_of_nonneg_left h1 hK
          _ = A * (3 * max K 0 * (log N + 1)) := by ring
          _ ≤ A * exp Λ := mul_le_mul_of_nonneg_left hpN (by positivity)
          _ = exp ((c + 1 + ε) * Λ) := by rw [← exp_add]; ring_nf

end IntegerFactorization
