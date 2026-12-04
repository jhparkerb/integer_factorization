module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar

@[expose] public section

/-!
# Elementary ingredients of the paper

Self-contained algebraic facts used in the paper
"Unconditional Integer Factorization in Time `L_N[1/3, O(1)]`".

* `lagrangeGauss_form_bound` — Prop. 2.3(1), the quadratic-form inequality.
-/

namespace IntegerFactorization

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

/-! ### 3-adic square roots (Lemma 5.2) -/

end IntegerFactorization
