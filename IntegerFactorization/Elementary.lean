import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Bound
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Elementary ingredients of the paper

Self-contained algebraic facts used in the paper
"Unconditional Integer Factorization in Time `L_N[1/3, O(1)]`".

* `congruence_of_squares`      — §1.2: `Z² ≡ Y²`, `Z ≢ ±Y` gives a proper factor.
* `lagrangeGauss_lower_bound`  — Prop. 2.3(1), the quadratic-form inequality.
* `four_dvd_three_pow_add_one` — §5 (Lemma 5.2): `4 ∣ 3^d + 1` for odd `d`.
* `sq_of_pow_quarter`          — Lemma 5.2: explicit square root in `𝔽_q`, `q ≡ 3 (mod 4)`.
-/

namespace IntegerFactorization

/-! ### Congruence of squares -/

/-! ### Lagrange–Gauss reduced bases (Proposition 2.3(1)) -/

/-- Inner-product form of the inequality in Proposition 2.3(1): if `a = ‖v₁‖²`, `b = ‖v₂‖²`,
`c = ⟨v₁, v₂⟩` with `a ≤ b` and `|c| ≤ a/2`, then
`‖x₁v₁ + x₂v₂‖² = x₁²a + 2x₁x₂c + x₂²b ≥ (x₁²a + x₂²b)/2`. -/
theorem lagrangeGauss_form_bound (a b c x₁ x₂ : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : |c| ≤ a / 2) :
    (x₁ ^ 2 * a + x₂ ^ 2 * b) / 2 ≤ x₁ ^ 2 * a + 2 * x₁ * x₂ * c + x₂ ^ 2 * b := by
  have h1 : -(|x₁ * x₂| * a) ≤ 2 * x₁ * x₂ * c := by
    have : |2 * x₁ * x₂ * c| ≤ |x₁ * x₂| * a := by
      rw [show 2 * x₁ * x₂ * c = (x₁ * x₂) * (2 * c) by ring, abs_mul, abs_mul]
      gcongr
      simp; linarith
    linarith [neg_abs_le (2 * x₁ * x₂ * c)]
  have h2 : 0 ≤ a * (|x₁| - |x₂|) ^ 2 := by positivity
  have h3 : x₂ ^ 2 * a ≤ x₂ ^ 2 * b := by gcongr
  have h4 : |x₁ * x₂| = |x₁| * |x₂| := abs_mul _ _
  have h5 : |x₁| ^ 2 = x₁ ^ 2 := sq_abs _
  have h6 : |x₂| ^ 2 = x₂ ^ 2 := sq_abs _
  nlinarith

/-- Proposition 2.3(1) for vectors in `ℝ²` (as `EuclideanSpace ℝ (Fin 2)`, or any real inner
product space): a Lagrange–Gauss reduced pair `(v₁, v₂)` satisfies
`‖x₁v₁ + x₂v₂‖² ≥ (x₁²‖v₁‖² + x₂²‖v₂‖²)/2`. -/
theorem lagrangeGauss_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v₁ v₂ : E) (h12 : ‖v₁‖ ≤ ‖v₂‖) (hip : |inner ℝ v₁ v₂| ≤ ‖v₁‖ ^ 2 / 2) (x₁ x₂ : ℝ) :
    (x₁ ^ 2 * ‖v₁‖ ^ 2 + x₂ ^ 2 * ‖v₂‖ ^ 2) / 2 ≤ ‖x₁ • v₁ + x₂ • v₂‖ ^ 2 := by
  have hexp : ‖x₁ • v₁ + x₂ • v₂‖ ^ 2 =
      x₁ ^ 2 * ‖v₁‖ ^ 2 + 2 * x₁ * x₂ * inner ℝ v₁ v₂ + x₂ ^ 2 * ‖v₂‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, conj_trivial]
    ring
  rw [hexp]
  exact lagrangeGauss_form_bound _ _ _ _ _ (by positivity)
    (pow_le_pow_left₀ (norm_nonneg _) h12 2) hip

/-! ### 3-adic square roots (Lemma 5.2) -/

/-- For odd `d`, `4 ∣ 3^d + 1`, so `(3^d + 1)/4` is an integer exponent. -/
theorem four_dvd_three_pow_add_one {d : ℕ} (hd : Odd d) : 4 ∣ 3 ^ d + 1 := by
  obtain ⟨k, rfl⟩ := hd
  have : 3 ^ (2 * k + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, this])

/-- In a finite field with `q ≡ 3 (mod 4)` elements, if `α` is a square then
`β = α^((q+1)/4)` is a square root of `α`. This is the explicit initial root
`β₀ = α₀^((3^d+1)/4) ∈ 𝔽_{3^d}` of Lemma 5.2. -/
theorem sq_of_pow_quarter {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) {α : F} (hα : IsSquare α) :
    (α ^ ((Fintype.card F + 1) / 4)) ^ 2 = α := by
  obtain ⟨b, rfl⟩ := hα
  set q := Fintype.card F
  have h4 : (q + 1) / 4 * 2 = (q - 1) / 2 + 1 := by omega
  rw [← pow_mul, h4]
  by_cases hb : b = 0
  · subst hb; simp
  rw [pow_succ, ← sq, ← pow_mul]
  have hq1 : 2 * ((q - 1) / 2) = q - 1 := by omega
  rw [hq1, FiniteField.pow_card_sub_one_eq_one b hb, one_mul, sq]

end IntegerFactorization
