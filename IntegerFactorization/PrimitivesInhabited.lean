module

public import IntegerFactorization.Statement
public import IntegerFactorization.Model.PrimitivesWitness
public import IntegerFactorization.Model.IrredF3Witness

@[expose] public section

/-!
# `Primitives` is inhabited, and `Theorem_1_1` with `Primitives` discharged

`primitivesWitness Ci C hC` is a `Primitives` for every `C ≥ 6 Ci + 12`: the nine
deterministic fields (the eight of §2.1 and `xorVec`) from `detPrimitives`
(`Model/PrimitivesWitness.lean`, any `C ≥ 7`), the samplers `uniformCapped`, `uniformUncapped`
and `bernoulli` from `Model/SamplerWitness.lean` (any `C ≥ 7`), and `irredF3` from
`Model/IrredF3Witness.lean` (any `C ≥ 6 Ci + 12`, the irreducibility test charged `Ci d⁴` time
and `Ci d²` space). The samplers are built from `coin`, `bitsDraw`, `capLoop`, `untilLoop` (the
uncapped draw), `bind`, `pure` and the one `charge` of the test.

So the hypothesis `Primitives` of `Theorem_1_1` is satisfiable (`nonempty_primitives`), and
`Theorem_1_1_realized` is `Theorem_1_1` applied to the concrete `realizedPrimitives`: the §2.1
primitives are no longer an open hypothesis, and the only hypothesis left is `ClassicalInputs`.
What is discharged is the assumption that *some* model with the §2.1 costs exists — now exhibited;
the primitive costs themselves stay the paper's declared §2.1 oracle costs (the paper's own stance,
`docs/known-defects.md`), not derived from a bit/RAM machine.
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal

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

/-- The §2.1 primitives realized by the concrete witness `primitivesWitness`, at `Ci = 1`,
`C = 18` (so `6 Ci + 12 = 18 ≤ C`). One concrete inhabitant of `Primitives`; any valid witness
would serve, since the `105`/`40` bounds of Theorem 1.1 are `limsup` bounds that absorb the
primitives' constant. -/
noncomputable def realizedPrimitives : Primitives := primitivesWitness 1 18 (by norm_num)

/-- **Theorem 1.1 with the `Primitives` hypothesis discharged** (PDF p. 2). `Theorem_1_1` holds of
the concrete primitives `realizedPrimitives`, so the §2.1 primitives are no longer an open
hypothesis: the only hypothesis left is `ClassicalInputs`, the paper's cited classical results.
The five conjuncts are exactly those of `Theorem_1_1`. (The primitive costs are still the paper's
declared §2.1 costs; what is discharged is the assumption that a model with those costs exists.) -/
theorem Theorem_1_1_realized (hC : ClassicalInputs) :
    (∀ N ≥ 2, coinMeasure {ω | (Factor realizedPrimitives N).tapeTime ω < ⊤} = 1) ∧
    (∀ N ≥ 2, ∀ ω r, (Factor realizedPrimitives N).out ω = some r → r = sortedFactorization N) ∧
    (∀ N ≥ 2, (Factor realizedPrimitives N).Meas) ∧
    LeL13Paper (fun N => (Factor realizedPrimitives N).expTapeTime) 105 ∧
    LeL13Paper (fun N => ((Factor realizedPrimitives N).worstTapeSpace (Sized.bits N) : ℝ≥0∞)) 40 :=
  Theorem_1_1 realizedPrimitives hC

end IntegerFactorization
