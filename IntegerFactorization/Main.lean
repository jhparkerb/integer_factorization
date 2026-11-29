import IntegerFactorization.Statement
import IntegerFactorization.Sec6.BudgetC

/-!
# Theorem 1.1 from the classical inputs and the §2.1 primitives (PDF p. 46)

"Proof of Theorem 1.1 … in four steps" (PDF pp. 46–49): Step 1 (`step_6_1`, zero error and
termination on every coin sequence), Step 2 (`step_6_2`, workspace), Step 3 (`step_6_3`, one outer
phase succeeds with probability `> 1/3`, used inside Step 4), Step 4 (`step_6_4`, expected time).
-/

namespace IntegerFactorization

open scoped ENNReal

/-- **T6.5** Theorem 1.1 (PDF p. 2), from Steps 1, 2 and 4 of its proof (PDF pp. 46–49). -/
theorem theorem_1_1_of_classical : Theorem_1_1 := fun prim hC =>
  ⟨fun N _ => (step_6_1 prim).1 N,
    fun N hN ω r hr => by
      rw [(step_6_1 prim).2.2.2 N hN ω] at hr
      exact (Option.some.inj hr).symm,
    step_6_4 hC prim, step_6_2 hC prim⟩

/-- **Theorem 1.1** (PDF p. 2) with the bounds in the paper's own `limsup` form (abstract and
§1.1, PDF p. 1; Theorem 1.1(2)): `Theorem_1_1` with `LeL13` replaced by `LeL13Paper`. -/
def Theorem_1_1_paper : Prop :=
  ∀ (prim : Primitives) (_hC : ClassicalInputs),
    (∀ N ≥ 2, (Factor prim N).Halts) ∧
    (∀ N ≥ 2, ∀ ω r, (Factor prim N).out ω = some r → r = sortedFactorization N) ∧
    LeL13Paper (fun N => (Factor prim N).expTime) 105 ∧
    LeL13Paper (fun N => ((Factor prim N).worstSpace : ℝ≥0∞)) 40

/-- Theorem 1.1 in the paper's `limsup` form, from `theorem_1_1_of_classical` and
`leL13_iff_paper` (`105, 40 ≥ 0`). -/
theorem theorem_1_1_paper : Theorem_1_1_paper := fun prim hC =>
  let h := theorem_1_1_of_classical prim hC
  ⟨h.1, h.2.1, (leL13_iff_paper (by norm_num)).1 h.2.2.1,
    (leL13_iff_paper (by norm_num)).1 h.2.2.2⟩

end IntegerFactorization
