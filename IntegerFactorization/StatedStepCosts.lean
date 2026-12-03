import IntegerFactorization.CostModel

/-!
# The steps whose cost the paper states: a hypothesis of `Theorem_1_1`

Besides the §2.1 primitives (`Primitives`), the paper states the cost of a few larger steps
without deriving it from primitives: Gaussian elimination, `A_adj`, `Γ̃(X)`, the factor-base
enumeration, the non-skewness test, the quantities of Lemma 2.8 and Lemma 3.5(1), and so on
(`docs/costs.md` §B). The algorithm `Factor` charges each such step through one field of the
class `StatedStepCosts`, which `Theorem_1_1` takes as the hypothesis `sc`. A field is a cost
within the stated bound, in the parameters the paper states the bound in; the step returns the
same value whatever the cost. So the theorem holds for every cost of these steps within the
stated bounds, and the proof uses only the bounds.

Every `O(·)` is `C · (…)` with the one constant `C = prim.C` of `Primitives` (as `Primitives`
reads the §2.1 bounds); `(ln N)^{O(1)}` is `C (lg N)^C`.

Several of the quoted statements are made only for `N ≥ N₀` (Lemmas 3.5, 3.6, 4.2, 5.2 and the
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
  /-- One Lagrange–Gauss step on vectors of norm `≤ B₀` (`lgStepC`). PDF p. 50, proof of
  Prop. 2.3(1): "All vectors remain bounded in norm by `B₀`, so each step takes `O((ln B₀)²)`
  bit operations and `O(ln B₀)` space". -/
  lgStep : (B₀ : ℕ) → StatedCost (C * lg B₀ ^ 2) (C * lg B₀)
  /-- The binary search for one radius at precision `P` (`Params.radiusDraw`). PDF p. 30, proof
  of Lemma 4.2(2): "by binary search in `⌈log₂ W⌉` steps (time `(ln N)^{O(1)}`, space
  `O(P)`)". -/
  radiusSearch : (N P : ℕ) → StatedCost (C * lg N ^ C) (C * P)
  /-- `A_adj := N B_lat⁻¹` in dimension `d + 1` (`aadjC`). PDF p. 30: "compute
  `A_adj := N B_lat⁻¹` … by exact Gaussian elimination in deterministic `(ln N)^{O(1)}` time and
  `O(d³ ln N)` space". -/
  aadj : (N d : ℕ) → StatedCost (C * lg N ^ C) (C * d ^ 3 * lg N)
  /-- The non-skewness test with the reduced basis it computes (`DescCtx.nonSkewC`). PDF p. 24,
  Lemma 3.6(2): "A deterministic algorithm tests non-skewness in `O((ln N)³)` time and
  `O(ln N)` space"; p. 25 (proof): "Apply Proposition 2.3(1) to the basis `(q, 0), (r_q, 1)` …
  to obtain a reduced basis `(v₁, v₂)` in deterministic `O((ln N)³)` time and `O(ln N)` space,
  and test non-skewness". -/
  nonSkew : (N : ℕ) → StatedCost (C * lg N ^ 3) (C * lg N)
  /-- The deterministic part of one box proposal (`DescCtx.boxPtC`). PDF p. 24, Lemma 3.6(2):
  "an exact rejection sampler draws from `Unif(Λ_{q,r_q} ∩ B_q)` … taking `O((ln N)²)` time and
  deterministic `O(ln N)` space per proposal". -/
  boxPoint : (N : ℕ) → StatedCost (C * lg N ^ 2) (C * lg N)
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
  /-- `w̃_{y,u}(n)` from the factorization of `n` (`DescCtx.wtC`). PDF p. 18, Lemma 3.5(1):
  "Given the complete prime factorization of `n ∈ [1, N]`, the exact reduced fraction
  `w̃_{y₁,u₀}(n)` is deterministically computable in `(ln N)^{O(1)}` bit operations and
  `(ln N)^{O(1)}` space (and this holds for all `y₁ ≥ 2^{100}` and `10 ≤ u₀ ≤ u_cap`)"; for
  `N ≥ N₀` every call is in that range (`DescCtx.wtC_range_node`, `DescCtx.wtC_range_root`). -/
  wTilde : (N : ℕ) → StatedCost (C * lg N ^ C) (C * lg N ^ C)
  /-- The primes `p ≤ B` and the factor bases `F₁(B)`, `F₂(B)` in degree `d` (`PhaseC.enumC`).
  PDF p. 48, proof of Thm 1.1 Step 4: "enumerating `F_ι(B)` uses `O(dB²(ln N)²)`"; p. 47:
  "Step 2 uses `O(dB ln N) + L_N(1/3, 4)` space" (the `L_N(1/3, 4)` is the character
  sampler's). -/
  factorBase : (d B N : ℕ) → StatedCost (C * d * B ^ 2 * lg N ^ 2) (C * d * B * lg N)
  /-- Gaussian elimination on `R` rows (`PhaseC.gaussC`). PDF p. 49: "Gaussian elimination takes
  `O(R_tot³)`"; p. 47: "Step 4 performs Gaussian elimination in `O(R_tot²)` … space". -/
  gauss : (R : ℕ) → StatedCost (C * R ^ 3) (C * R ^ 2)
  /-- `Γ̃(X)` in `ℤ[X]/(f̃_ι)` in degree `d` with `B_bit`-bit coefficients (the first step of
  `Primitives.sqrtC`). PDF p. 44, proof of Lemma 5.2: "compute `Γ̃(X)` sequentially in
  `ℤ[X]/(f̃_ι)` … taking total time `O(d³B²_bit)` and space `O(d²B_bit)`". -/
  gammaTilde : (d Bbit : ℕ) → StatedCost (C * d ^ 3 * Bbit ^ 2) (C * d ^ 2 * Bbit)

namespace StatedStepCosts

set_option warn.classDefReducibility false in
/-- Every step at exactly its stated bound: the charges of v0. A `def`, never an `instance`
(it is passed explicitly, so it stays semireducible). -/
def exact (C : ℕ) : StatedStepCosts C where
  lgStep _ := .atBound _ _
  radiusSearch _ _ := .atBound _ _
  aadj _ _ := .atBound _ _
  nonSkew _ := .atBound _ _
  boxPoint _ := .atBound _ _
  params _ := .atBound _ _
  smoothnessBound _ := .atBound _ _
  eqTtry _ := .atBound _ _
  eH0 _ := .atBound _ _
  tuned _ := .atBound _ _
  wTilde _ := .atBound _ _
  factorBase _ _ _ := .atBound _ _
  gauss _ := .atBound _ _
  gammaTilde _ _ := .atBound _ _

/-- The hypothesis `StatedStepCosts C` is satisfiable for every `C`. -/
theorem nonempty (C : ℕ) : Nonempty (StatedStepCosts C) := ⟨exact C⟩

end StatedStepCosts

end IntegerFactorization
