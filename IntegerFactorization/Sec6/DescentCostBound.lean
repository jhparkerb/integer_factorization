import IntegerFactorization.Sec6.DescentCostRoot
import IntegerFactorization.Sec6.DescentCostNum

/-!
# The numbers of Lemma 4.6(1) and of Steps 2 and 4 for one `DescentTree` (PDF pp. 40, 47, 49)

Step 4 (PDF p. 49): "each visiting at most `exp((ln ln N)²)` nodes (Lemma 4.6(1)), running at
most `T_try ≤ L_N(1/3, 2.05)` trials per node, and calling `Factor` on at most `r + 3 ≤ ln ln N`
integers in `[2, N^{1/10}]` per trial"; the rest of a node is `(ln N)^{O(1)}`. The counts of
`cst_descentTreeC` (units `V = Vu C (lg N)`, a power of `lg N`) are therefore at most
`exp(O((ln ln N)²)) (ln N)^{O(1)} L_N(1/3, 2.05) ≤ L_N(1/3, 2.1)` (time, `Factor` calls), and the
space count, `ρ_max + 1` frames of `exp(O((ln ln N)²))` units, is `≤ L_N(1/3, 0.1)`.
-/

namespace IntegerFactorization

open Real

/-- The operand bound of the count: `16 (C + 3) (lg N)²` bits. -/
def Bop (C n : ℕ) : ℕ := (C + 3) * (16 * n ^ 2)

/-- The unit of the count: `(C + 7) (B + 1)² (lg N)^C`. -/
def Vu (C n : ℕ) : ℕ := (C + 7) * (Bop C n + 1) ^ 2 * n ^ C

/-- The trial cap of the count: `⌊L_N(1/3, 2.05)⌋`. -/
noncomputable def Tmax (N : ℕ) : ℕ := ⌊L13 N 2.05⌋₊

namespace DescCtx

/-- **The numbers**, for large `N`. -/
theorem desc_numeric (C : ℕ) : ∃ N₁ : ℕ, ∀ X : DescCtx, X.C.P.Spec → N₁ ≤ X.C.N → X.Num →
    ((X.descA (Tmax X.C.N) * Vu C (lg X.C.N) : ℕ) : ℝ) ≤ L13 X.C.N 2.1 ∧
    ((X.descK (Tmax X.C.N) : ℕ) : ℝ) ≤ L13 X.C.N 2.1 ∧
    ((X.descN * Vu C (lg X.C.N) : ℕ) : ℝ) ≤ L13 X.C.N 0.1 ∧
    (((4 * (Nat.log 2 X.C.N * nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2)) + 10) *
      Vu C (lg X.C.N) : ℕ) : ℝ) ≤ L13 X.C.N 0.1 ∧
    ((Nat.log 2 X.C.N * nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2) : ℕ) : ℝ) ≤
      exp (log (log (X.C.N : ℝ)) ^ 2) := by
  sorry

end DescCtx

end IntegerFactorization
