module

public import IntegerFactorization.Statement

@[expose] public section

/-!
# Under `StatedStepCosts.exact`, every stated-cost site is its v0 charge

`StatedStepCosts.exact C` charges every step whose cost the paper states exactly its stated bound.
With it, each site that reads a field of `StatedStepCosts` (`docs/costs.md` §B; each carries
`@[stated_cost field]`, which `statedCostSites` in `scripts/Audit.lean` collects) is, by `rfl`,
the literal charge it had before the class existed, and `Theorem_1_1` instantiates to the theorem
about that algorithm. So the class
only lets these costs range below their stated bounds; it changes nothing else.
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open StatedStepCosts (exact)

variable (prim : Primitives)


/-- `Theorem_1_1` at `StatedStepCosts.exact`: the theorem about the algorithm that charges every
stated-cost step exactly its bound. -/
example (hC : ClassicalInputs) :
    (∀ N ≥ 2, coinMeasure {ω | (Factor prim (exact prim.C) N).tapeTime ω < ⊤} = 1) ∧
    (∀ N ≥ 2, ∀ ω r, (Factor prim (exact prim.C) N).out ω = some r →
      r = sortedFactorization N) ∧
    (∀ N ≥ 2, (Factor prim (exact prim.C) N).Meas) ∧
    LeL13Paper (fun N => (Factor prim (exact prim.C) N).expTapeTime) 105 ∧
    LeL13Paper (fun N =>
      ((Factor prim (exact prim.C) N).worstTapeSpace (Sized.bits N) : ENNReal)) 40 :=
  Theorem_1_1 prim hC (exact prim.C)

end IntegerFactorization
