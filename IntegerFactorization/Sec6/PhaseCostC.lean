import IntegerFactorization.Sec6.DescentCostC
import IntegerFactorization.Sec6.FactorC

/-!
# One outer phase of `SingleSplit(N)`: expected time and worst-case space (PDF pp. 47–49)

Step 4 of the proof of Theorem 1.1 (PDF pp. 48–49), "Uniformly over all tuples `(g₀, g₁, f₁, f₂)`,
one outer phase of `SingleSplit(N)` has expected cost: Steps 1 and 2 … `≤ L_N(1/3, 37)`; Step 3
(smooth-ratio calls) …; Step 3 (descent trees) …; Steps 4 and 5 …", and Step 2 (PDF p. 47), the
workspace of one phase.
-/

namespace IntegerFactorization

open Real
open scoped ENNReal _root_.IntegerFactorization.Comp

/-- **Expected time of one outer phase** (PDF pp. 48–49):
`≤ L_N(1/3, 55.1) + L_N(1/3, 21.2) S₁ + L_N(1/3, 23.3) S₂`. -/
theorem phaseC_tb (hC : ClassicalInputs) (prim : Primitives) : ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → SSIn N →
    ∀ (fac : ℕ → Comp (List (ℕ × ℕ))) (S₁ S₂ : ℝ≥0∞) (T : ℕ∞), FacB fac N S₁ S₂ T →
    (PhaseC.phaseC prim (Params.stage4 N) fac).TB
      (ENNReal.ofReal (L13 N 55.1) + ENNReal.ofReal (L13 N 21.2) * S₁ +
        ENNReal.ofReal (L13 N 23.3) * S₂) (fun _ => True) := by
  sorry

/-- **Worst-case space of one outer phase** (PDF p. 47): `≤ L_N(1/3, 37.4) + T`. -/
theorem phaseC_sb (hC : ClassicalInputs) (prim : Primitives) : ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → SSIn N →
    ∀ (fac : ℕ → Comp (List (ℕ × ℕ))) (S₁ S₂ : ℝ≥0∞) (T : ℕ∞), FacB fac N S₁ S₂ T →
    (PhaseC.phaseC prim (Params.stage4 N) fac).SB ((⌈L13 N 37.4⌉₊ : ℕ∞) + T) (fun _ => True) := by
  sorry

end IntegerFactorization
