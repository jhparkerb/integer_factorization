import IntegerFactorization.Statement
import IntegerFactorization.Sec6.BudgetC
import IntegerFactorization.Sec6.FactorWorstTimeC

/-!
# Theorem 1.1 from the classical inputs and the §2.1 primitives (PDF p. 46)

"Proof of Theorem 1.1 … in four steps" (PDF pp. 46–49): Step 1 (`step_6_1`, zero error and
termination on every coin sequence; `factorC_worstTime`, the worst-case time `C₁ N (log₂ N)³`),
Step 2 (`step_6_2`, workspace), Step 3 (`step_6_3`, one outer phase succeeds with probability
`> 1/3`, used inside Step 4), Step 4 (`step_6_4`, expected time).
-/

namespace IntegerFactorization

open scoped ENNReal

/-- **Theorem 1.1** (PDF p. 2), from Steps 1, 2 and 4 of its proof (PDF pp. 46–49). The two
`L`-bounds are proved in the form `LeL13` and converted to the paper's `limsup` form by
`leL13_iff_paper` (`105, 40 ≥ 0`). -/
theorem theorem_1_1_of_classical : Theorem_1_1 := fun prim hC =>
  ⟨fun N _ => (step_6_1 prim).1 N,
    fun N _ => (step_6_1 prim).2.1 N,
    fun N hN ω r hr => by
      rw [(step_6_1 prim).2.2.2 N hN ω] at hr
      exact (Option.some.inj hr).symm,
    factorC_worstTime prim,
    (leL13_iff_paper (by norm_num)).1 (step_6_4 hC prim),
    (leL13_iff_paper (by norm_num)).1 (step_6_2 hC prim)⟩

end IntegerFactorization
