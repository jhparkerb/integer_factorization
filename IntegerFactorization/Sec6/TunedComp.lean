module

public import IntegerFactorization.Sec6.ParamBComp
import IntegerFactorization.AuditAttr

@[expose] public section

/-!
# The tuned pair `(y*, u₀)` from the §2.1 primitives (Lemma 2.8, PDF pp. 11–13)

The step `tunedC` of the capped descent tree (`Sec6/DescentTreeComp.lean`) is charged through the
`tuned` field of `StatedStepCosts`. This file computes `(u₀(X*, Y_k), y*(X*, Y_k))`
(`Params.tuned`) from the stored parameter record `P` and the §2.1 primitives, so the field can be
removed (as `EqTtryComp.lean` did for `E_q` / `T_try`).

Everything is computed at scale `2^{P_log}` on integer numerators, as in `EqTtryComp.lean`:

* `ln̂ x` (`P.lnh`) by `lnDyC` (the numerator `lnDyNum`, `lnDy_eq_num`);
* `Q₀` (`P.Q0`) by the binary search `rootFloorC`;
* `J` (`P.J`) by a bounded `mul` loop (the `eH0C` pattern);
* `Y_k` (`P.Y`), `Y_j` (`P.Yfun`) from `ℓ̂_Q` and `expFloorC`;
* `y_{k,ℓ}` (`P.ygrid`) by `expScaleFloorC` at a negative argument;
* `u₀`, `ℓ*` (`P.u0raw`, `P.ℓstar`) by dyadic ceil/floor-division.

Built bottom-up; the operand-size bundle `Tuned.Coarse` discharges each evaluator's cost
hypothesis from `Params.Spec`. Cost bounds, `Coarse`, the rewiring of `DescCtx.tunedC`, and the
removal of the field remain to be done (`docs/plans/tuned-params-v2.md`).
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp

namespace Tuned

variable (prim : Primitives) (P : Params)

/-! ### `ln̂ x` (the keystone): `P.lnh x = lnDyNum P_log x.num x.den / 2^{P_log}` -/

/-- `ln̂ x` as the integer numerator `lnDyNum P_log x.num x.den` at scale `2^{P_log}`, by `lnDyC`
(`L` is the bit budget of the binary-search on the integer part). For `x ≥ 1` the rational value
is `P.lnh x = (lnhC / 2^{P_log} : ℚ)` (`lnhC_eq`). -/
noncomputable def lnhC (x : ℚ) (L : ℕ) : Comp ℤ :=
  prim.lnDyC P.Plog x.num (x.den : ℤ) (by exact_mod_cast x.den_nz) L

theorem ok_lnhC (x : ℚ) (L : ℕ) : (Tuned.lnhC prim P x L).Ok := by
  unfold lnhC; exact prim.ok_lnDyC _ _ _ _ _

end Tuned

end IntegerFactorization
