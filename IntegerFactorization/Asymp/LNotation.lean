import IntegerFactorization.Statement

/-!
# Subexponential notation (T0.1)

`Lambda13` (from `Statement.lean`), `Lambda23`, `Ups` and the scales `L_x(1/3, c)`,
`L_x(2/3, c)` of paper §2.1 (`paper.txt:385`).
-/

namespace IntegerFactorization

open Real

/-- `Λ_{2/3}(x) = (ln x)^{2/3} (ln ln x)^{1/3}`. -/
noncomputable def Lambda23 (x : ℝ) : ℝ := (log x) ^ ((2 : ℝ) / 3) * (log (log x)) ^ ((1 : ℝ) / 3)

/-- `Υ(x) = (ln x / ln ln x)^{1/3}`. -/
noncomputable def Ups (x : ℝ) : ℝ := (log x / log (log x)) ^ ((1 : ℝ) / 3)

/-- `L_x(1/3, c) = exp(c Λ_{1/3}(x))`. -/
noncomputable def L13 (x c : ℝ) : ℝ := exp (c * Lambda13 x)

/-- `L_x(2/3, c) = exp(c Λ_{2/3}(x))`. -/
noncomputable def L23 (x c : ℝ) : ℝ := exp (c * Lambda23 x)

end IntegerFactorization
