import IntegerFactorization.Sec6.FactorC
import IntegerFactorization.Sec6.BudgetC
import IntegerFactorization.Sec6.FactorWorstTimeC
import IntegerFactorization.ClassicalInputs

/-!
# Theorem 1.1 (PDF p. 2), in the paper's cost model: statement and proof

The paper proves its bounds for algorithms whose §2.1 primitives have stated costs (PDF pp. 7–8),
costs added up; it never builds a machine. This formalization states Theorem 1.1 the same way.

* The model (`CostModel.lean`) is the cost-and-coins monad `Comp`: on a fair-coin sequence
  `ω ∈ {0,1}^ℕ` (Def. 2.1, PDF p. 7) a computation diverges or returns a value with its time
  (Def. 2.1 "transitions") and peak space (Def. 2.1 "cells visited …, excluding the coin tape").
  `Comp.time`, `Comp.space`, `Comp.worstSpace` (`S_M(N) = sup_ω S_M(N; ω)`), `Comp.expTime`
  (`E_ω[T_M(N; ω)]`) and `Comp.Halts` (termination on every coin sequence, Remark 1.2(b–c)) follow
  Def. 2.1.
* The §2.1 primitives are the hypothesis `Primitives`, each with its stated cost; the paper's
  cited classical results are the hypothesis `ClassicalInputs`. Beyond these, about a dozen
  larger steps whose cost the paper states (e.g. Gaussian elimination, `Y` and `Z`, `Γ̃`) are
  charged that stated cost in one step rather than built from primitives
  (`docs/costs.md` §B); the theorem relies on those stated costs too.
* The theorem is about the **named** algorithm `Factor` (Definition 6.1, PDF pp. 44–45;
  `Sec6/FactorC.lean`), which the reader audits to be the paper's algorithm.
  Steps between primitive calls are free, as in the paper.
* The output is the returned value, the sorted factorization `p₁ < ⋯ < p_k` (PDF p. 2), as the
  list `sortedFactorization N` of pairs `(pᵢ, eᵢ)`.
* The bounds are the paper's square-bracket `limsup` bounds (abstract, PDF p. 1), as the paper
  defines them: `LeL13Paper` (`Asymp/LNotation.lean`).

* The worst-case time is the bound of Step 1 of the proof (PDF pp. 46–47): "`Factor(N)` … halts
  deterministically within `C₁ N (log₂ N)³` transitions for every `N ≥ 2`", i.e. one constant
  `C₁` (depending on the primitives' constant) with `T(Factor(N); ω) ≤ C₁ N (log₂ N)³` for every
  `N ≥ 2` and every coin sequence `ω` (`Comp.time`, `⊤` on a diverging run).

**Not formalized:** the effectivity of the constants (Remark 1.2(a), PDF p. 2).

The proof follows "Proof of Theorem 1.1 … in four steps" (PDF pp. 46–49):
* Step 1: `factorC_halts_meas_out_eq` (zero error, termination on every coin sequence,
  measurability) and `exists_factorC_time_le` (the worst-case time `C₁ N (log₂ N)³`);
* Step 2: `factorC_worstSpace_leL13` (workspace);
* Step 3: `phaseC_facBelow_one_third` (one outer phase succeeds with probability `> 1/3`, used
  inside Step 4);
* Step 4: `factorC_expTime_leL13` (expected time).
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
(1) terminates on every coin sequence, is measurable (so its expected time is the Lebesgue
integral of its time, not a lower integral), and, whenever it halts, returns exactly the sorted
prime factorization of `N`; (2) halts within `C₁ N (log₂ N)³` transitions on every coin
sequence, for one constant `C₁` and every `N ≥ 2` (Step 1 of the proof, PDF pp. 46–47); (3) has
expected time `≤ L_N[1/3, 105]` and worst-case workspace `≤ L_N[1/3, 40]` (Steps 4 and 2,
PDF pp. 46–49; the `L`-bounds are proved in the form `LeL13` and converted to the paper's
`limsup` form by `leL13_iff_paper`). -/
theorem Theorem_1_1 (prim : Primitives) (hC : ClassicalInputs) :
    (∀ N ≥ 2, (Factor prim N).Halts) ∧
    (∀ N ≥ 2, (Factor prim N).Meas) ∧
    (∀ N ≥ 2, ∀ ω r, (Factor prim N).out ω = some r → r = sortedFactorization N) ∧
    (∃ C₁ : ℝ, ∀ N ≥ 2, ∀ ω, ((Factor prim N).time ω : ℝ≥0∞) ≤
      ENNReal.ofReal (C₁ * N * Real.logb 2 N ^ 3)) ∧
    LeL13Paper (fun N => (Factor prim N).expTime) 105 ∧
    LeL13Paper (fun N => ((Factor prim N).worstSpace : ℝ≥0∞)) 40 :=
  ⟨fun N _ => (factorC_halts_meas_out_eq prim).1 N,
    fun N _ => (factorC_halts_meas_out_eq prim).2.1 N,
    fun N hN ω r hr => by
      rw [(factorC_halts_meas_out_eq prim).2.2 N hN ω] at hr
      exact (Option.some.inj hr).symm,
    exists_factorC_time_le prim,
    (leL13_iff_paper (by norm_num)).1 (factorC_expTime_leL13 hC prim),
    (leL13_iff_paper (by norm_num)).1 (factorC_worstSpace_leL13 hC prim)⟩

end IntegerFactorization
