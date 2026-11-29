import IntegerFactorization.Sec6.FactorC
import IntegerFactorization.Sec6.WaldC

/-!
# Steps 2 and 4 of the proof of Theorem 1.1 over `Comp` (PDF pp. 46–49)

* `step_6_4`: "Strong-induction expected runtime bound `E_ω[T_M(N; ω)] ≤ L_N[1/3, 105]`"
  (PDF pp. 48–49);
* `step_6_2`: "Deterministic workspace bound `S_M(N) ≤ L_N[1/3, 40]`" (PDF pp. 46–47).

Both are open (`sorry`): they need the per-phase cost bounds of PDF pp. 46–49 (Steps 1–5 of the
outer phase) over `Comp`, the cost of `Factor`'s own steps, Wald's identity (`expTime_race_le`,
done) and the strong induction (`LeL13_of_rec`, `Sec6/Budget.lean`).
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal

/-- **T6.4** (proof of Theorem 1.1, Step 4, PDF pp. 48–49): the expected time of `Factor(N)` is
`≤ L_N[1/3, 105]`. -/
theorem step_6_4 (hC : ClassicalInputs) (prim : Primitives) :
    LeL13 (fun N => (prim.factorC N).expTime) 105 := by
  sorry

/-- **T6.2** (proof of Theorem 1.1, Step 2, PDF pp. 46–47): the worst-case workspace of
`Factor(N)` is `≤ L_N[1/3, 40]`. -/
theorem step_6_2 (hC : ClassicalInputs) (prim : Primitives) :
    LeL13 (fun N => ((prim.factorC N).worstSpace : ℝ≥0∞)) 40 := by
  sorry

end IntegerFactorization
