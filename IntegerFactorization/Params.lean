import IntegerFactorization.Params.Part2
import IntegerFactorization.Params.Exists
import IntegerFactorization.Params.Cases

/-!
# Lemma 2.8 (PDF pp. 13–14)

Definitions (Definition 2.7) are in `Params/Defs.lean`; the toolkit in `Params/Basic.lean`.
-/

namespace IntegerFactorization

open Real Filter

/-! ### Lemma 2.8 -/

/-- **L2.8(4)**: grid size, and the tuned parameters in the algebraic and rational cases. -/
theorem lemma_2_8_4 : EvParams fun P =>
    ((P.J - 1) * (P.Lgrid + 1) : ℝ) ≤ 12 * log P.N * log (log P.N) ∧
    -- algebraic case: `q ∈ I_j`, `(a,b) ∈ B_q`, `X* ∈ {M a^d / q, M a^d}`, `Y_k = y(j)`
    (∀ j q : ℕ, j < P.J → P.InBucket j q → ∀ ab ∈ P.Bq q,
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d / q) (min (j + 2) P.J) 0.96 ∧
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d) (min (j + 2) P.J) 0.96) ∧
    -- root algebraic subcase: `q ∈ (Q₀/2, Q₀]`, `X* = M a^d`, `Y_k = Y₂`
    (∀ q : ℕ, P.Q0 < 2 * q → q ≤ P.Q0 → ∀ ab ∈ P.Bq q,
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d) 2 0.46) ∧
    -- rational case: `q₀ ∈ (Q₀/2, Q₀]`, `(g₀,g₁) ∈ [G,2G]²`, `X* = (a g₁ − b g₀)/q₀`, `Y_k = B`
    (∀ q₀ : ℕ, P.Q0 < 2 * q₀ → q₀ ≤ P.Q0 → ∀ ab ∈ P.Bq q₀, ∀ g₀ g₁ : ℕ,
      P.G ≤ g₀ → g₀ ≤ 2 * P.G → P.G ≤ g₁ → g₁ ≤ 2 * P.G →
      P.TunedGood (((ab.1 * g₁ - ab.2 * g₀ : ℤ) : ℚ) / q₀) P.J 0.16) := by
  apply EvParams.of_eventually
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  exact ⟨Params.grid_size hP hL,
    fun j q hj hq ab hab => Params.alg_case hP hL hj hq hab,
    fun q h1 h2 ab hab => Params.root_case hP hL h1 h2 hab,
    fun q₀ h1 h2 ab hab g₀ g₁ hg0 hg0' hg1 hg1' =>
      Params.rat_case hP hL h1 h2 hab hg0 hg0' hg1 hg1'⟩

end IntegerFactorization
