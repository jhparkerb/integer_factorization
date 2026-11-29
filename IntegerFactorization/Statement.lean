import IntegerFactorization.Sec6.FactorC
import IntegerFactorization.ClassicalInputs

/-!
# Statement of Theorem 1.1 (PDF p. 2), in the paper's cost model

The paper proves its bounds for algorithms whose §2.1 primitives have stated costs (PDF pp. 7–8),
costs added up; it never builds a machine. Version 0 states Theorem 1.1 the same way
(`docs/plans/v0.md` §1, owner-approved 2026-11-28; this replaces the frozen `KTM` statement, kept
for the program layer in `Model/KTM.lean` until that layer is removed).

* The model (`CostModel.lean`) is the cost-and-coins monad `Comp`: on a fair-coin sequence
  `ω ∈ {0,1}^ℕ` (Def. 2.1, PDF p. 7) a computation diverges or returns a value with its time
  (Def. 2.1 "transitions") and peak space (Def. 2.1 "cells visited …, excluding the coin tape").
  `Comp.time`, `Comp.space`, `Comp.worstSpace` (`S_M(N) = sup_ω S_M(N; ω)`), `Comp.expTime`
  (`E_ω[T_M(N; ω)]`) and `Comp.Halts` (termination on every coin sequence, Remark 1.2(b–c)) follow
  Def. 2.1.
* The §2.1 primitives are the hypothesis `Primitives`, each with its stated cost; the paper's
  cited classical results are the hypothesis `ClassicalInputs`.
* The theorem is about the **named** algorithm `Factor` (Definition 6.1, PDF pp. 44–45;
  `Sec6/FactorC.lean`), which the reader audits to be the paper's algorithm (owner decision M1(a)).
  Steps between primitive calls are free, as in the paper.
* The output is the returned value, the sorted factorization `p₁ < ⋯ < p_k` (PDF p. 2), as the
  list `sortedFactorization N` of pairs `(pᵢ, eᵢ)`.
* The bounds are the paper's square-bracket `limsup` bounds (abstract, PDF p. 1): `LeL13`.

**Not formalized:** the effectivity of the constants (Remark 1.2(a), PDF p. 2) and the explicit
worst-case time constant `C₁ N (log₂ N)³` (Remark 1.2(b)); termination on every coin sequence is
stated.
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal

/-- The paper's sorted factorization `N = ∏ pᵢ^{eᵢ}`, `p₁ < ⋯ < p_k` (PDF p. 2), as a list of
`(prime, exponent)` pairs in increasing prime order. -/
noncomputable def sortedFactorization (N : ℕ) : List (ℕ × ℕ) :=
  (N.primeFactors.sort (· ≤ ·)).map fun p => (p, N.factorization p)

/-- **Theorem 1.1** (PDF p. 2), in the cost model, about the named algorithm `Factor`. Modulo
`ClassicalInputs` and the §2.1 primitive costs `Primitives`, for every `N ≥ 2`, `Factor(N)`
(1) terminates on every coin sequence and, whenever it halts, returns exactly the sorted prime
factorization of `N`; (2) has expected time `≤ L_N[1/3, 105]` and worst-case workspace
`≤ L_N[1/3, 40]`. -/
def Theorem_1_1 : Prop :=
  ∀ (prim : Primitives) (_hC : ClassicalInputs),
    (∀ N ≥ 2, (Factor prim N).Halts) ∧
    (∀ N ≥ 2, ∀ ω r, (Factor prim N).out ω = some r → r = sortedFactorization N) ∧
    LeL13 (fun N => (Factor prim N).expTime) 105 ∧
    LeL13 (fun N => ((Factor prim N).worstSpace : ℝ≥0∞)) 40

end IntegerFactorization
