import IntegerFactorization.Sec3.Weight
import IntegerFactorization.ClassicalInputs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Lemma 3.5(3), local limit bounds (PDF p. 20) — the law `Q` and the window probability

Paper: "Draw `p₁, …, p_m` independently from `P(y₁)` under `Q(p) := (Z_P(y₁) p)⁻¹`, so that
`ν(X₀; y₁, u₀) = Z_P(y₁)^m / (4u₀)! · Q[X₀/y₁ ≤ P ≤ 2X₀/y₁]`, `m := 4u₀ − 1`." Here the
probability is the explicit finite sum `Qwin`, and `prime_LLT` is the local limit bound
`Q[|S − x*| ≤ κ₀] ≍ m^{-1/2}`.
-/

namespace IntegerFactorization

open Real

/-- `Z_P(y) = ∑_{p ∈ P(y)} 1/p` (the same number as `ZP y`, defined later). -/
noncomputable def Zsum (y : ℕ) : ℝ := ∑ p ∈ dyadicPrimes y, (1 : ℝ) / p

/-- `Q^{⊗m}[ |p₁⋯p_m| : |∑ ln pᵢ − x*| ≤ κ₀ ]` for the law `Q(p) = (Z_P(y) p)⁻¹` on `P(y)`. -/
noncomputable def Qwin (y m : ℕ) (xs : ℝ) : ℝ :=
  ∑ q ∈ Fintype.piFinset (fun _ : Fin m => dyadicPrimes y),
    (∏ i, 1 / (Zsum y * q i)) * (if |∑ i, log (q i) - xs| ≤ κ0 then 1 else 0)

/-- The window probability for a generic finite law: `m` independent draws from `A` with
weights `w`, values `v`; `P[|∑ v(qᵢ) − xs| ≤ κ₀]`. `Qwin` is the case `w p = 1/(Z_P p)`,
`v = ln`. -/
noncomputable def Pwin (A : Finset ℕ) (w v : ℕ → ℝ) (m : ℕ) (xs : ℝ) : ℝ :=
  ∑ q ∈ Fintype.piFinset (fun _ : Fin m => A),
    (∏ i, w (q i)) * (if |∑ i, v (q i) - xs| ≤ κ0 then 1 else 0)

theorem Qwin_eq_Pwin (y m : ℕ) (xs : ℝ) :
    Qwin y m xs = Pwin (dyadicPrimes y) (fun p => 1 / (Zsum y * p)) (fun p => log p) m xs := rfl

/-- **Paper-specific input** (PDF p. 20: "By the prime number theorem and Abel summation, ...").
For the law `w(p) = 1/(Z_P(y) p)` on `P(y)` with mean `μ₁ = E ln p`:
`μ₁ = ln y − κ₀ + O(1/ln y)`, `σ₁² = (ln 2)²/12 (1 + O(1/ln y))`, and
`φ₁(t) = E e^{it(ln p − μ₁)} = sin(κ₀ t)/(κ₀ t) + O((1+|t|)/ln y)` for all real `t`. -/
theorem prime_char (hPNT : PNTWithError) :
    ∃ C Y₀ : ℝ, ∀ y : ℕ, Y₀ ≤ y → 0 < Zsum y ∧
      |(∑ p ∈ dyadicPrimes y, (1 / (Zsum y * p)) * log p) - (log y - κ0)| ≤ C / log y ∧
      |(∑ p ∈ dyadicPrimes y, (1 / (Zsum y * p)) *
          (log p - ∑ r ∈ dyadicPrimes y, (1 / (Zsum y * r)) * log r) ^ 2) - (log 2) ^ 2 / 12|
        ≤ C / log y ∧
      ∀ t : ℝ, ‖(∑ p ∈ dyadicPrimes y, (1 / (Zsum y * p) : ℝ) *
          Complex.exp (Complex.I * (t * (log p - ∑ r ∈ dyadicPrimes y,
            (1 / (Zsum y * r)) * log r) : ℝ))) - (Real.sinc (κ0 * t) : ℝ)‖
        ≤ C * (1 + |t|) / log y := by
  sorry

/-- **Abstract uniform local limit bound** (PDF p. 20, the four-range tent-function Fourier
argument; Petrov, *Sums of independent random variables*, Ch. VII, or Feller II, XV.5, in a
version uniform over a family of laws). Let `w` be a probability law on a finite set `A` with
values `v`, centred at its mean `μ`, with `|v − μ| ≤ ln 2`, variance within `C/L` of
`(ln 2)²/12`, and characteristic function within `C(1+|t|)/L` of `sinc(κ₀ t)`. Then for `L`
large and `M₀ ≤ m ≤ ρ L`, `|xs − mμ| ≤ 5/2` gives `1/(5√(m+1)) ≤ P[|S − xs| ≤ κ₀] ≤ 6/√(m+1)`.
-- STANDARD: local limit theorem, uniform over the family (not in Mathlib). -/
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
  sorry

/-- The weights `1/(Z_P(y) p)` are nonnegative, sum to `1`, and the mean `μ` lies in
`[ln y − ln 2, ln y]`, so `|ln p − μ| ≤ ln 2` on `P(y)`. -/
theorem Q_basic (y : ℕ) (hZ : 0 < Zsum y) :
    (∀ p ∈ dyadicPrimes y, 0 ≤ 1 / (Zsum y * (p : ℝ))) ∧
    ∑ p ∈ dyadicPrimes y, 1 / (Zsum y * (p : ℝ)) = 1 ∧
    ∀ p ∈ dyadicPrimes y, |log p - ∑ r ∈ dyadicPrimes y, (1 / (Zsum y * (r : ℝ))) * log r|
      ≤ log 2 := by
  have hpos : ∀ p ∈ dyadicPrimes y, (0 : ℝ) < p := fun p hp =>
    by exact_mod_cast (Weight.mem_primes.1 hp).1.pos
  have h0 : ∀ p ∈ dyadicPrimes y, 0 ≤ 1 / (Zsum y * (p : ℝ)) := fun p hp =>
    (one_div_pos.2 (mul_pos hZ (hpos p hp))).le
  have h1 : ∑ p ∈ dyadicPrimes y, 1 / (Zsum y * (p : ℝ)) = 1 := by
    have : ∑ p ∈ dyadicPrimes y, 1 / (Zsum y * (p : ℝ)) = (∑ p ∈ dyadicPrimes y, 1 / (p : ℝ)) /
        Zsum y := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun p _ => ?_
      field_simp
    rw [this]; exact div_self hZ.ne'
  refine ⟨h0, h1, fun p hp => ?_⟩
  have hb : ∀ r ∈ dyadicPrimes y, log (y : ℝ) - log 2 ≤ log r ∧ log r ≤ log y := by
    intro r hr
    obtain ⟨hrp, h2, h3⟩ := Weight.mem_primes.1 hr
    have hr0 : (0 : ℝ) < r := hpos r hr
    refine ⟨?_, Real.log_le_log hr0 (by exact_mod_cast h3)⟩
    have : (y : ℝ) ≤ 2 * r := by exact_mod_cast h2.le
    have hy0 : (0 : ℝ) < y := by exact_mod_cast lt_of_lt_of_le hrp.pos h3
    have := Real.log_le_log hy0 this
    rw [Real.log_mul (by norm_num) hr0.ne'] at this
    linarith
  have hμ1 : ∑ r ∈ dyadicPrimes y, (1 / (Zsum y * (r : ℝ))) * log r ≤ log y := by
    calc _ ≤ ∑ r ∈ dyadicPrimes y, (1 / (Zsum y * (r : ℝ))) * log y :=
          Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hb r hr).2 (h0 r hr)
      _ = log y := by rw [← Finset.sum_mul, h1, one_mul]
  have hμ2 : log y - log 2 ≤ ∑ r ∈ dyadicPrimes y, (1 / (Zsum y * (r : ℝ))) * log r := by
    calc log y - log 2 = ∑ r ∈ dyadicPrimes y, (1 / (Zsum y * (r : ℝ))) * (log y - log 2) := by
          rw [← Finset.sum_mul, h1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hb r hr).1 (h0 r hr)
  rw [abs_le]; constructor <;> linarith [hb p hp]

/-- **L3.5(3), local limit bound** (PDF p. 20, "Proof of (3): local limit bounds"): for `m` large,
`m ≤ ρ ln y`, and `|x* − m (ln y − κ₀)| ≤ 2`,
`1/(5 √(m+1)) ≤ Q[|S − x*| ≤ κ₀] ≤ 6/√(m+1)`.
(The paper obtains `> 1/(4√m)` and `< 3/√u₀ = 6/√(m+1)` by the tent-function Fourier argument;
inputs: PNT with error term, Abel summation.) -/
theorem prime_LLT (hPNT : PNTWithError) :
    ∃ M₀ : ℕ, ∃ ρ Y₀ : ℝ, 0 < ρ ∧ ∀ y m : ℕ, Y₀ ≤ y → M₀ ≤ m → (m : ℝ) ≤ ρ * log y →
      ∀ xs : ℝ, |xs - m * (log y - κ0)| ≤ 2 →
        1 / (5 * sqrt (m + 1)) ≤ Qwin y m xs ∧ Qwin y m xs ≤ 6 / sqrt (m + 1) := by
  obtain ⟨C, Y₁, hA⟩ := prime_char hPNT
  obtain ⟨M₀, ρ₀, L₀, hρ₀, hB⟩ := local_limit_abstract C
  have hC : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨M₀, min ρ₀ (1 / (2 * max C 1)), max Y₁ (exp (max L₀ 10)),
    lt_min hρ₀ (by positivity), fun y m hy hm hmy xs hxs => ?_⟩
  have hyY₁ : Y₁ ≤ y := le_trans (le_max_left _ _) hy
  have hye : exp (max L₀ 10) ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le (Real.exp_pos _) hye
  have hL : max L₀ 10 ≤ log y := (Real.le_log_iff_exp_le hy0).2 hye
  have hL10 : 10 ≤ log (y : ℝ) := le_trans (le_max_right _ _) hL
  have hL0 : L₀ ≤ log (y : ℝ) := le_trans (le_max_left _ _) hL
  obtain ⟨hZ, hmean, hvar, hchar⟩ := hA y hyY₁
  obtain ⟨hw0, hw1, hbd⟩ := Q_basic y hZ
  have hl : (0 : ℝ) < log y := by linarith
  have hmρ : (m : ℝ) ≤ ρ₀ * log y :=
    le_trans hmy (mul_le_mul_of_nonneg_right (min_le_left _ _) hl.le)
  have hmρ' : (m : ℝ) ≤ 1 / (2 * max C 1) * log y :=
    le_trans hmy (mul_le_mul_of_nonneg_right (min_le_right _ _) hl.le)
  set μ := ∑ r ∈ dyadicPrimes y, (1 / (Zsum y * (r : ℝ))) * log r with hμ
  have hshift : |xs - m * μ| ≤ 5 / 2 := by
    have h1 : (m : ℝ) * |μ - (log y - κ0)| ≤ 1 / 2 := by
      calc (m : ℝ) * |μ - (log y - κ0)| ≤ (1 / (2 * max C 1) * log y) * (C / log y) :=
            mul_le_mul hmρ' hmean (abs_nonneg _) (by positivity)
        _ = C / (2 * max C 1) := by field_simp
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [le_max_left C 1]
    have h2 : |xs - m * μ| ≤ |xs - m * (log y - κ0)| + m * |μ - (log y - κ0)| := by
      have : xs - m * μ = (xs - m * (log y - κ0)) - m * (μ - (log y - κ0)) := by ring
      rw [this]
      calc _ ≤ |xs - m * (log y - κ0)| + |(m : ℝ) * (μ - (log y - κ0))| := abs_sub _ _
        _ = _ := by rw [abs_mul, Nat.abs_cast]
    linarith
  have hmean0 : ∑ p ∈ dyadicPrimes y, (1 / (Zsum y * (p : ℝ))) * (log p - μ) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1]
    simp [hμ]
  have key := hB (dyadicPrimes y) (fun p => 1 / (Zsum y * (p : ℝ))) (fun p => log p) μ (log y) m xs
    hL0 hm hmρ hw0 hw1 hbd hmean0 hvar hchar hshift
  rw [Qwin_eq_Pwin]
  exact key

end IntegerFactorization
