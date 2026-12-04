module

public import IntegerFactorization.Params

@[expose] public section

/-!
# The caps of Definition 6.1 (PDF p. 45)

"Each iteration of the outer-phase loop overwrites its phase workspace (capping every elementary
uniform-integer draw at `⌈10(L̂₁ + 1)²⌉` attempts and restarting on timeout)" (PDF p. 45), and
Step 1: "Draw `(g₀, g₁) ∼ Unif(G_box)` (Lemma 4.3; capped at `⌈10³(L̂₁ + 1)²⌉` proposals)".

`Tel_ge`: `⌈10(L̂₁ + 1)²⌉ ≥ 10 (ln N)²`, so a capped elementary draw times out with probability
`< 2^{−10 (ln N)²}` (§2.1, PDF p. 8: "Capping at `T` attempts fails with probability `< 2^{−T}`"),
the bound used on PDF p. 47 ("All `M_cap` draws succeed without coin timeout with probability
`≥ 1 − M_cap 2^{−10(ln N)²}`").
-/

namespace IntegerFactorization

namespace Params

open Real

variable (P : Params)

/-- The cap `⌈10(L̂₁ + 1)²⌉` on every elementary uniform-integer draw (PDF p. 45). -/
noncomputable def Tel : ℕ := ⌈10 * ((P.L1h : ℝ) + 1) ^ 2⌉₊

/-- The cap `⌈10³(L̂₁ + 1)²⌉` on the `G_box` proposals (PDF p. 45, Step 1). -/
noncomputable def TGbox : ℕ := ⌈10 ^ 3 * ((P.L1h : ℝ) + 1) ^ 2⌉₊

variable {P}

/-- `⌈10(L̂₁ + 1)²⌉ ≥ 10 (ln N)²` (`|L̂₁ − ln N| ≤ 2⁻²⁵`). -/
theorem Tel_ge (hP : P.Spec) (h1 : 1 ≤ log P.N) : 10 * (log P.N) ^ 2 ≤ (P.Tel : ℝ) := by
  have herr := abs_le.1 hP.L1h_err
  have h25 : (2⁻¹ : ℝ) ^ 25 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hL : log P.N ≤ (P.L1h : ℝ) + 1 := by linarith [herr.1]
  have hsq : (log P.N) ^ 2 ≤ ((P.L1h : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by linarith) hL 2
  calc 10 * (log P.N) ^ 2 ≤ 10 * ((P.L1h : ℝ) + 1) ^ 2 := by linarith
    _ ≤ (P.Tel : ℝ) := Nat.le_ceil _

/-- The caps are at least `1` (so the capped samplers of `Primitives` can be called). -/
theorem one_le_Tel (hP : P.Spec) (h1 : 1 ≤ log P.N) : 1 ≤ P.Tel := by
  have := Tel_ge hP h1
  have h : (1 : ℝ) ≤ P.Tel := by nlinarith
  exact_mod_cast h

end Params

end IntegerFactorization
