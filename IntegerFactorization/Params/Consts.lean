module

public import IntegerFactorization.Asymp.Numeric

@[expose] public section

/-!
# The constants of Definition 2.7 (PDF p. 11)

`κ₀`, `N_alg`, dyadic rationals and the rounding window of an exponential: what the fixed-point
routines (`Params/FixedPoint.lean`) and the parameter record (`Params/Defs.lean`) share.
-/

namespace IntegerFactorization

open Real

/-- The fixed constants of Definition 2.7. -/
noncomputable def κ0 : ℝ := log 2 / 2
def Nalg : ℕ := 2 ^ 10000

/-- `q ∈ 2^{-k} ℤ`. -/
def IsDyadic (k : ℕ) (q : ℚ) : Prop := (q * 2 ^ k).den = 1

/-- The rounding window `[(1 − 2^{-P}) eˣ − 1, (1 + 2^{-P}) eˣ + 1]` of Definition 2.7(2). -/
noncomputable def expWin (P : ℕ) (x : ℝ) : Set ℝ :=
  Set.Icc ((1 - (2 : ℝ)⁻¹ ^ P) * exp x - 1) ((1 + (2 : ℝ)⁻¹ ^ P) * exp x + 1)

end IntegerFactorization
