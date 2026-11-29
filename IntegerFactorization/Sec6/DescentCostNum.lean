import IntegerFactorization.Sec6.DescentCostNumDef
import IntegerFactorization.Sec6.CapNumeric
import IntegerFactorization.Sec6.DescentTraceNum

/-!
# The parameter facts behind Lemma 4.6(1) hold for large `N` (PDF pp. 12–14, 39–40)

`DescCtx.num_eventually`: for large `N`, every descent context `X` with `X.C.P.Spec` and
`X.DescHyp` satisfies `X.Num` (Sec6/DescentCostNumDef.lean).
-/

namespace IntegerFactorization

open Real

namespace DescCtx

/-- **The parameter facts hold for large `N`.** -/
theorem num_eventually : ∃ N₀ : ℕ, ∀ X : DescCtx, X.C.P.Spec → N₀ ≤ X.C.N → X.DescHyp →
    X.Num := by
  sorry

end DescCtx

end IntegerFactorization
