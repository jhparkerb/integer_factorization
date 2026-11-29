import IntegerFactorization.Sec6.FactorC

/-!
# The worst-case workspace of `Factor(N)` is finite (PDF p. 47)

Step 2 of the proof of Theorem 1.1 (PDF p. 47): "`C_sp := max(1, max_{2≤M≤N₀} S_M(M))` (finite
and effective by Step 1)". Every draw of an outer phase is capped (PDF p. 45: "capping every
elementary uniform-integer draw at `⌈10(L̂₁+1)²⌉` attempts", and the caps of Lemma 4.3,
Definition 4.5 and Lemma 5.1(3)), so on every coin sequence each step runs in a bounded space
with an output among finitely many values; the race's space is the supremum of its phases' and
the background thread's (`RaceAdmissible`).
-/

namespace IntegerFactorization

namespace Primitives

variable (prim : Primitives)

/-- **The worst-case workspace of `Factor(N)` is finite**, for every `N`. -/
theorem worstSpace_factorC_lt_top (N : ℕ) : (prim.factorC N).worstSpace < ⊤ := by
  sorry

/-- **The worst-case workspace of `SingleSplit(N₂)` inside `Factor` is finite**, for every `N₂`
(the recursive `Factor` is `Factor(m)` for `m < N₂`, `findDivC`). -/
theorem worstSpace_singleSplitC_lt_top (N₂ : ℕ) :
    (prim.singleSplitC (prim.facBelow N₂) N₂).worstSpace < ⊤ := by
  sorry

end Primitives

end IntegerFactorization
