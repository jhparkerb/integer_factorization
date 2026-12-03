import IntegerFactorization.CostModel

/-!
# The steps whose cost the paper states: a hypothesis of `Theorem_1_1`

Besides the §2.1 primitives (`Primitives`), the paper states the cost of a few larger steps
without deriving it from primitives: `A_adj`, `Γ̃(X)`, the quantities
of Lemma 2.8, and so on (`docs/costs.md` §B). A step whose
cost the paper states but which `Factor` performs as a composition of §2.1 primitives has no
field: it is charged those primitives, and its stated bound is a theorem (the enumeration of the
primes `p ≤ B` and of the factor bases, `PhaseC.enumC`, bounded by `PhaseC.detB_enumC`; the
evaluation of `Y`, `Z` and `gcd(Z − Y, N)`, `PhaseC.yzComp`; the steps of Lemma 3.6(2), `DescCtx.nonSkewC` and `DescCtx.boxPtC`; `w̃` from a
factorization, `Primitives.wtC`; Gaussian elimination over `𝔽₂`, `PhaseC.gaussC`, bounded by
`PhaseC.detB_gaussC_of_le`). The algorithm `Factor` charges each
step of the first kind through one field of the
class `StatedStepCosts`, which `Theorem_1_1` takes as the hypothesis `sc`. A field is a cost
within the stated bound, in the parameters the paper states the bound in; the step returns the
same value whatever the cost. So the theorem holds for every cost of these steps within the
stated bounds, and the proof uses only the bounds.

The paper also states the cost of Gaussian elimination (`O(R_tot³)` time, PDF p. 49;
`O(R_tot²)` space, p. 47). It is not a field: `Factor` computes it from the bitwise XOR of stored
`𝔽₂` vectors (`PhaseC.gaussC`, Sec6/GaussComp.lean) within those bounds
(`PhaseC.detB_gaussC_of_le`).

Every `O(·)` is `C · (…)` with the one constant `C = prim.C` of `Primitives` (as `Primitives`
reads the §2.1 bounds); `(ln N)^{O(1)}` is `C (lg N)^C`.

Several of the quoted statements are made only for `N ≥ N₀` (Lemmas 3.6, 4.2, 5.2 and the
proof of Theorem 1.1), while the fields are costs for every `N`, and `Factor` charges them in every
`SingleSplit(N₂)` with `N₂ > N_alg`. Below the threshold the paper prices `SingleSplit(N₂)` by a
constant (`C_time`, PDF p. 48) and so does the proof (`C₀` of
`factorC_expTime_le_singleSplitC`, from the race with the background trial division), so the
theorem does not depend on the charges there (`docs/costs.md` §B, "Thresholds").

`StatedStepCosts.exact C` charges every step exactly its stated bound (the charges of v0), so the
class is inhabited for every `C` (`StatedStepCosts.nonempty`) and the hypothesis is never
vacuous; `StatedStepCostsExact.lean` checks site by site that `exact` gives the v0 charge. `exact`
is a `def` and never an `instance` (`scripts/Audit.lean` fails on an instance), so no proof can use
it in place of the hypothesis.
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

/-- The steps of `Factor` whose cost the paper states but does not derive from the §2.1
primitives (`docs/costs.md` §B), each at a cost within the stated bound; `C` is the constant
`prim.C` of `Primitives`. -/
class StatedStepCosts (C : ℕ) : Type where
  /-- The binary search for one radius at precision `P` (`Params.radiusDraw`). PDF p. 30, proof
  of Lemma 4.2(2): "by binary search in `⌈log₂ W⌉` steps (time `(ln N)^{O(1)}`, space
  `O(P)`)". -/
  radiusSearch : (N P : ℕ) → StatedCost (C * lg N ^ C) (C * P)
  /-- `A_adj := N B_lat⁻¹` in dimension `d + 1` (`aadjC`). PDF p. 30: "compute
  `A_adj := N B_lat⁻¹` … by exact Gaussian elimination in deterministic `(ln N)^{O(1)}` time and
  `O(d³ ln N)` space". -/
  aadj : (N d : ℕ) → StatedCost (C * lg N ^ C) (C * d ^ 3 * lg N)
  /-- The parameters of Definition 2.7 and the test `ParamsValid(N)` (`paramsC`). PDF p. 12,
  Lemma 2.8: "all algorithmic quantities in Definition 2.7 (…, testing `ParamsValid(N)`, …) are
  deterministically computable in `(ln N)^{O(1)}` bit operations and `(ln N)^{O(1)}` space". -/
  params : (N : ℕ) → StatedCost (C * lg N ^ C) (C * lg N ^ C)
  /-- The factor-base smoothness bound `B = B(N₂)` of Definition 2.7 (`paramBC`). PDF p. 12,
  Lemma 2.8: "all algorithmic quantities in Definition 2.7 … are deterministically computable in
  `(ln N)^{O(1)}` bit operations and `(ln N)^{O(1)}` space". -/
  smoothnessBound : (N : ℕ) → StatedCost (C * lg N ^ C) (C * lg N ^ C)
  /-- `E_q`, with the window `T_try(q, κ)` (`DescCtx.eqTtryC`). PDF p. 12, Lemma 2.8:
  "evaluating `E_q`, `e_{H₀}(p)`, and `(y*(X*, Y_k), u₀(X*, Y_k))` on demand, … in
  `(ln N)^{O(1)}` bit operations and `(ln N)^{O(1)}` space"; the paper states no separate cost
  for `T_try` (`docs/costs.md` §C). -/
  eqTtry : (N : ℕ) → StatedCost (C * lg N ^ C) (C * lg N ^ C)
  /-- `e_{H₀}(p)` (`DescCtx.eH0C`). PDF p. 12, Lemma 2.8, as for `eqTtry`. -/
  eH0 : (N : ℕ) → StatedCost (C * lg N ^ C) (C * lg N ^ C)
  /-- `(y*(X*, Y_k), u₀(X*, Y_k))` (`DescCtx.tunedC`). PDF p. 12, Lemma 2.8, as for `eqTtry`. -/
  tuned : (N : ℕ) → StatedCost (C * lg N ^ C) (C * lg N ^ C)
  /-- `Γ̃(X)` in `ℤ[X]/(f̃_ι)` in degree `d` with `B_bit`-bit coefficients (the first step of
  `Primitives.sqrtC`). PDF p. 44, proof of Lemma 5.2: "compute `Γ̃(X)` sequentially in
  `ℤ[X]/(f̃_ι)` … taking total time `O(d³B²_bit)` and space `O(d²B_bit)`". -/
  gammaTilde : (d Bbit : ℕ) → StatedCost (C * d ^ 3 * Bbit ^ 2) (C * d ^ 2 * Bbit)

namespace StatedStepCosts

set_option warn.classDefReducibility false in
/-- Every step at exactly its stated bound: the charges of v0. A `def`, never an `instance`
(it is passed explicitly, so it stays semireducible). -/
def exact (C : ℕ) : StatedStepCosts C where
  radiusSearch _ _ := .atBound _ _
  aadj _ _ := .atBound _ _
  params _ := .atBound _ _
  smoothnessBound _ := .atBound _ _
  eqTtry _ := .atBound _ _
  eH0 _ := .atBound _ _
  tuned _ := .atBound _ _
  gammaTilde _ _ := .atBound _ _

/-- The hypothesis `StatedStepCosts C` is satisfiable for every `C`. -/
theorem nonempty (C : ℕ) : Nonempty (StatedStepCosts C) := ⟨exact C⟩

end StatedStepCosts

end IntegerFactorization
