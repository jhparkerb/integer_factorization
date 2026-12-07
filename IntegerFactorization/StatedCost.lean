module

public import IntegerFactorization.CostModel

@[expose] public section

/-!
# A cost within a stated bound

`StatedCost t s` is a cost (time; space) within the bounds `t`; `s`. `Primitives.polyLogC` charges
a step a `StatedCost` for the quantities the paper states as `(ln N)^{O(1)}` (`C (lg N)^C`);
`Factor` has no such step charged through a hypothesis: every step whose cost the paper states
is a composition of §2.1 primitives with its bound a theorem (`docs/costs.md` §B).
-/

namespace IntegerFactorization

/-- A cost (time; space) within the stated bound `t`; `s`. -/
structure StatedCost (t s : ℕ) : Type where
  time : ℕ
  space : ℕ
  time_le : time ≤ t
  space_le : space ≤ s

namespace StatedCost

/-- The cost at the stated bound itself. -/
def atBound (t s : ℕ) : StatedCost t s := ⟨t, s, le_rfl, le_rfl⟩

variable {t s : ℕ} (k : StatedCost t s) {α : Type} (v : α) (ω : ℕ → Bool)

/-- A step charged the cost `k` takes time `≤ t`. -/
theorem time_charge_le : (Comp.charge k.time k.space v).time ω ≤ t := by
  simp only [Comp.time, Comp.charge, Option.elim_some]
  exact_mod_cast k.time_le

/-- A step charged the cost `k` takes space `≤ s`. -/
theorem space_charge_le : (Comp.charge k.time k.space v).space ω ≤ s := by
  simp only [Comp.space, Comp.charge, Option.elim_some]
  exact_mod_cast k.space_le

end StatedCost

end IntegerFactorization
