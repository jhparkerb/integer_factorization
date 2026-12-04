module

public import IntegerFactorization.Statement
public import IntegerFactorization.Model.PrimitivesWitness
public import IntegerFactorization.Model.IrredF3Witness

@[expose] public section

/-!
# `Primitives` is inhabited, and `Theorem_1_1` instantiates

`primitivesWitness Ci C hC` is a `Primitives` for every `C ≥ 6 Ci + 12`: the nine
deterministic fields (the eight of §2.1 and `xorVec`) from `detPrimitives`
(`Model/PrimitivesWitness.lean`, any `C ≥ 7`), the samplers `uniformCapped`, `uniformUncapped`
and `bernoulli` from `Model/SamplerWitness.lean` (any `C ≥ 7`), and `irredF3` from
`Model/IrredF3Witness.lean` (any `C ≥ 6 Ci + 12`, the irreducibility test charged `Ci d⁴` time
and `Ci d²` space). The samplers are built from `coin`, `bitsDraw`, `capLoop`, `untilLoop` (the
uncapped draw), `bind`, `pure` and the one `charge` of the test.

So the hypotheses `Primitives` and `StatedStepCosts` of `Theorem_1_1` are satisfiable: the
`example` below applies `Theorem_1_1` to `primitivesWitness 1 18` and `StatedStepCosts.exact`,
leaving only `ClassicalInputs` as a hypothesis.
-/

namespace IntegerFactorization

/-- The §2.1 primitives with the constant `C ≥ 6 Ci + 12`, the irreducibility test of
`irredF3` charged `Ci d⁴` time and `Ci d²` space. -/
noncomputable def primitivesWitness (Ci C : ℕ) (hC : 6 * Ci + 12 ≤ C) : Primitives where
  toDetPrimitives := detPrimitives C (by omega)
  uniformCapped := Witness.uniformWitness C (by omega)
  uniformUncapped := Witness.uniformUncappedWitness C (by omega)
  bernoulli := Witness.bernoulliWitness C (by omega)
  irredF3 := Witness.irredWitness Ci C hC

/-- The hypothesis `Primitives` of `Theorem_1_1` is satisfiable. -/
theorem nonempty_primitives : Nonempty Primitives := ⟨primitivesWitness 1 18 (by norm_num)⟩

/-- `Theorem_1_1` with `Primitives` and `StatedStepCosts` instantiated; only `ClassicalInputs`
remains a hypothesis. -/
example (hC : ClassicalInputs) :=
  Theorem_1_1 (primitivesWitness 1 18 (by norm_num)) hC (StatedStepCosts.exact _)

end IntegerFactorization
