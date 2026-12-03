import IntegerFactorization.Sec6.TreeInvC

/-!
# The arguments of `w̃` at its four calls lie in the range where Lemma 3.5(1) states its cost

Lemma 3.5(1) (PDF p. 18) states the cost of `w̃_{y₁,u₀}(n)` from the factorization of `n ∈ [1, N]`:
"`(ln N)^{O(1)}` bit operations and `(ln N)^{O(1)}` space (and this holds for all `y₁ ≥ 2^{100}`
and `10 ≤ u₀ ≤ u_cap`)", for `N ≥ N₀`. The step `DescCtx.wtC` charges this cost (the field
`wTilde` of `StatedStepCosts`). Its four calls (Definition 4.5, PDF pp. 38–39; `rootTrialC`,
`nodeTrialC`) read `(y*, u₀)` from Definition 2.7(3) at the scales

* root: `X* = n_rat = (a₀g₁ − b₀g₀)/q₀` with `Y_J = B`, and `X* = M a₀ᵈ` with `Y₂`;
* node in bucket `j`: `X* = M aᵈ/q` and `X* = M aᵈ` with `y(j) = Y_{min(j+2, J)}`,

for the proposal `a = (a, b)` drawn from `Λ_{q,r_q} ∩ B_q`. Lemma 2.8(4) (PDF p. 12) states that
Definition 2.7(3) produces `u₀ ∈ [max(10, Υ/30), u_cap]` and `y* ≥ B^{0.99} ≥ 2^{100}` at exactly
these scales (`lemma_2_8_4`). So, for `N ≥ N₀`, every argument pair the calls can receive lies in
the range of Lemma 3.5(1): `wtC_range_node`, `wtC_range_root` (the hypotheses `hT`, `hTr`,
`hTz` are the three clauses of `lemma_2_8_4`, as in `aeOut_algNodeC` and
`aeOut_descentTreeC`).

**`N_alg < N < N₀`.** Lemma 2.8(4) is not available there, and whether some call receives
`u₀ > u_cap` is not known. The paper's algorithm has no test of `u₀ ≤ u_cap` before evaluating
`w̃` (Definition 4.5), and neither has the code. The paper prices these `N` by the constant
`C_time` (PDF p. 48); the proof does the same with the constant `C₀` of
`factorC_expTime_le_singleSplitC`, which holds for every threshold and rests on the time bound of
`SingleSplit(N₂)` raced against the background trial division (`timeBdd_singleSplitC`), whatever
the charges of the phase steps. The proof of Lemma 3.5(1) (PDF p. 19) is a closed formula in
the exponents of `n` and `4u₀`, which gives the same polynomial cost for every `u₀ ≥ 10` (and
`u₀ ≤ ln N + 1` holds for every `u₀` that Definition 2.7(3) produces with `X* ≤ N`, `Y_k ≥ 4`);
the statement of Lemma 3.5(1) restricts it to `u₀ ≤ u_cap`.
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp

/-- The range of Lemma 3.5(1)'s cost statement for `(u₀, y*)`: `y* ≥ 2^{100}` and
`10 ≤ u₀ ≤ u_cap` (PDF p. 18). -/
def Params.WtCostRange (P : Params) (t : ℕ × ℕ) : Prop :=
  2 ^ 100 ≤ t.2 ∧ 10 ≤ t.1 ∧ t.1 ≤ P.ucap

/-- The conclusion of Lemma 2.8(4) at a scale puts `(u₀, y*)` in the range of Lemma 3.5(1). -/
theorem Params.TunedGood.wtCostRange {P : Params} (hP : P.Spec) (hL : LargeN P.N) {X : ℚ}
    {k : ℕ} {b : ℝ} (h : P.TunedGood X k b) : P.WtCostRange (P.tuned X k) :=
  ⟨(h.bounds hP hL).1, (h.bounds hP hL).2, h.2.1⟩

namespace DescCtx

variable (X : DescCtx) (prim : Primitives)

open Classical in
/-- **The two `w̃` calls of `AlgNode` get arguments in Lemma 3.5(1)'s range** (Definition 4.5(2),
PDF pp. 38–39): for `q ∈ I_j` (the bucket `bucketC` returns, `out_bucketC_bucket`) and every
proposal `a` the capped box draw returns, the pairs `(u₀, y*)` that `tunedC` gives for
`X* = M aᵈ/q` and `X* = M aᵈ` at the cap `y(j)` (the values of `powC`, `mul`), the arguments of
the two `wtC` calls of `nodeTrialC`, satisfy `y* ≥ 2^{100}`, `10 ≤ u₀ ≤ u_cap`. The hypothesis
`hT` is the node clause of Lemma 2.8(4) (`lemma_2_8_4`, `N ≥ N₀`). -/
theorem wtC_range_node [StatedStepCosts prim.C] (hP : X.C.P.Spec) (hL : LargeN X.C.P.N)
    (hT : ∀ j q : ℕ, j < X.C.P.J → X.C.P.InBucket j q → ∀ ab ∈ X.C.P.Bq q,
      X.C.P.TunedGood ((X.C.P.M : ℚ) * (ab.1 : ℚ) ^ X.C.P.d / q) (min (j + 2) X.C.P.J) 0.96 ∧
      X.C.P.TunedGood ((X.C.P.M : ℚ) * (ab.1 : ℚ) ^ X.C.P.d) (min (j + 2) X.C.P.J) 0.96)
    {j q : ℕ} (hj : j < X.C.P.J) (hjb : X.C.P.InBucket j q) (hq : 0 < q) (rq : ℕ) :
    (X.boxDrawC prim (X.C.P.Efun q) (X.lgBD q rq)).AllOut fun o => ∀ w, o = some w →
      X.C.P.WtCostRange (X.C.P.tuned ((((X.C.P.M : ℤ) * w.1 ^ X.C.d : ℤ) : ℚ) / ((q : ℤ) : ℚ))
        (if j + 2 ≤ X.C.P.J then j + 2 else X.C.P.J)) ∧
      X.C.P.WtCostRange (X.C.P.tuned ((((X.C.P.M : ℤ) * w.1 ^ X.C.d : ℤ) : ℚ) / ((1 : ℤ) : ℚ))
        (if j + 2 ≤ X.C.P.J then j + 2 else X.C.P.J)) := by
  intro ω o ho w hw
  subst hw
  have hmem := X.allOut_boxDrawC prim (redBasis_lg q rq hq) ω _ ho w rfl
  obtain ⟨hwBq, -⟩ := Finset.mem_filter.1 hmem
  obtain ⟨h1, h2⟩ := hT j q hj hjb w hwBq
  have hk : (if j + 2 ≤ X.C.P.J then j + 2 else X.C.P.J) = min (j + 2) X.C.P.J := by
    split_ifs with h <;> omega
  have e1 : ((((X.C.P.M : ℤ) * w.1 ^ X.C.d : ℤ) : ℚ) / ((q : ℤ) : ℚ)) =
      (X.C.P.M : ℚ) * (w.1 : ℚ) ^ X.C.P.d / q := by push_cast; rfl
  have e2 : ((((X.C.P.M : ℤ) * w.1 ^ X.C.d : ℤ) : ℚ) / ((1 : ℤ) : ℚ)) =
      (X.C.P.M : ℚ) * (w.1 : ℚ) ^ X.C.P.d := by push_cast; exact div_one _
  rw [hk, e1, e2]
  exact ⟨h1.wtCostRange hP hL, h2.wtCostRange hP hL⟩

open Classical in
/-- **The two `w̃` calls of the root get arguments in Lemma 3.5(1)'s range** (Definition 4.5(1),
PDF p. 38): for `q₀ ∈ (Q₀/2, Q₀]` prime with `q₀ ∤ g₁`, `(g₀, g₁) ∈ [G, 2G]²`, and every proposal
`a₀` the capped box draw returns, the pairs `(u₀, y*)` that `tunedC` gives for
`X* = n_rat = (a₀g₁ − b₀g₀)/q₀` at `Y_J = B` (the quotient of `divC`, exact on the lattice,
`dvd_of_latBox`) and for `X* = M a₀ᵈ` at `Y₂`, the arguments of the two `wtC` calls of
`rootTrialC`, satisfy `y* ≥ 2^{100}`, `10 ≤ u₀ ≤ u_cap`. The hypotheses `hTr`, `hTz` are the
root clauses of Lemma 2.8(4) (`lemma_2_8_4`, `N ≥ N₀`). -/
theorem wtC_range_root [StatedStepCosts prim.C] (hP : X.C.P.Spec) (hL : LargeN X.C.P.N)
    (hTr : ∀ q : ℕ, X.C.P.Q0 < 2 * q → q ≤ X.C.P.Q0 → ∀ ab ∈ X.C.P.Bq q,
      X.C.P.TunedGood ((X.C.P.M : ℚ) * (ab.1 : ℚ) ^ X.C.P.d) 2 0.46)
    (hTz : ∀ q₀ : ℕ, X.C.P.Q0 < 2 * q₀ → q₀ ≤ X.C.P.Q0 → ∀ ab ∈ X.C.P.Bq q₀, ∀ g₀ g₁ : ℕ,
      X.C.P.G ≤ g₀ → g₀ ≤ 2 * X.C.P.G → X.C.P.G ≤ g₁ → g₁ ≤ 2 * X.C.P.G →
      X.C.P.TunedGood (((ab.1 * g₁ - ab.2 * g₀ : ℤ) : ℚ) / q₀) X.C.P.J 0.16)
    (hg : X.C.P.G ≤ X.C.g₀ ∧ X.C.g₀ ≤ 2 * X.C.P.G ∧ X.C.P.G ≤ X.C.g₁ ∧ X.C.g₁ ≤ 2 * X.C.P.G)
    {q₀ : ℕ} (hq : q₀.Prime) (hq1 : X.C.P.Q0 < 2 * q₀) (hq2 : q₀ ≤ X.C.P.Q0)
    (hg1 : ¬ q₀ ∣ X.C.g₁) :
    (X.boxDrawC prim (X.C.P.Efun q₀) (X.lgBD q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀))).AllOut
      fun o => ∀ w, o = some w →
      X.C.P.WtCostRange (X.C.P.tuned
        ((((w.1 * X.C.g₁ - w.2 * X.C.g₀) / (q₀ : ℤ) : ℤ) : ℚ) / ((1 : ℤ) : ℚ)) X.C.P.J) ∧
      X.C.P.WtCostRange (X.C.P.tuned ((((X.C.P.M : ℤ) * w.1 ^ X.C.d : ℤ) : ℚ) / ((1 : ℤ) : ℚ))
        2) := by
  intro ω o ho w hw
  subst hw
  have hmem := X.allOut_boxDrawC prim (redBasis_lg q₀ _ hq.pos) ω _ ho w rfl
  obtain ⟨hwBq, -⟩ := Finset.mem_filter.1 hmem
  have hdvd := X.dvd_of_latBox hq hg1 hmem
  have hq0 : ((q₀ : ℤ)) ≠ 0 := by exact_mod_cast hq.ne_zero
  have e1 : ((((w.1 * X.C.g₁ - w.2 * X.C.g₀) / (q₀ : ℤ) : ℤ) : ℚ) / ((1 : ℤ) : ℚ)) =
      (((w.1 * X.C.g₁ - w.2 * X.C.g₀ : ℤ) : ℚ) / q₀) := by
    rw [Int.cast_one, div_one, Int.cast_div hdvd (by exact_mod_cast hq0), Int.cast_natCast]
  have e2 : ((((X.C.P.M : ℤ) * w.1 ^ X.C.d : ℤ) : ℚ) / ((1 : ℤ) : ℚ)) =
      (X.C.P.M : ℚ) * (w.1 : ℚ) ^ X.C.P.d := by push_cast; exact div_one _
  rw [e1, e2]
  obtain ⟨g0a, g0b, g1a, g1b⟩ := hg
  exact ⟨(hTz q₀ hq1 hq2 w hwBq _ _ g0a g0b g1a g1b).wtCostRange hP hL,
    (hTr q₀ hq1 hq2 w hwBq).wtCostRange hP hL⟩

end DescCtx

end IntegerFactorization
