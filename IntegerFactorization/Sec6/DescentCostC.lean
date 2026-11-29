import IntegerFactorization.Sec6.CostFrameC

/-!
# `DescentTree` over `Comp`: expected time and worst-case space (Lemma 4.6(1), PDF pp. 40, 49)

Lemma 4.6(1) (PDF p. 40): "Every execution of `DescentTree(q₀)` visits at most
`(log₂ N)^{⌈J/2⌉+1} ≤ exp((ln ln N)²)` nodes in total, and every integer `m` passed to `Factor`
satisfies `2 ≤ m ≤ N^{1/10} ≤ ⌊½√N⌋`." Step 4 of the proof of Theorem 1.1 (PDF p. 49): "each
visiting at most `exp((ln ln N)²)` nodes (Lemma 4.6(1)), running at most `T_try ≤ L_N(1/3, 2.05)`
trials per node, and calling `Factor` on at most `r + 3 ≤ ln ln N` integers in `[2, N^{1/10}]` per
trial."

`DescHyp X`: the hypotheses on the descent context under which the bounds hold.
`TreeOK X q₀ t` (almost surely) and `TreeOKAll X t` (every coin sequence): what a returned tree
satisfies, used by Steps 3–4 of the phase.
-/

namespace IntegerFactorization

open Real
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace DescCtx

/-- The hypotheses on the descent context `X` under which `DescentTree` has the bounds below.
(To be stated by the proof; every field must be a fact the outer phase's Steps 1–2 establish
for `X = σ.X`, at least almost surely.) -/
def DescHyp (X : DescCtx) : Prop := True

/-- The pairs a tree carries: the root pair `a₀` and the pair `a` of every visited node. -/
def treePairs (t : TreeOut) : List (ℤ × ℤ) := t.a0 :: t.nodes.map (·.a)

/-- What a returned tree satisfies on every coin sequence: at most `exp((ln ln N)²)` visited
nodes (Lemma 4.6(1)) and at most `L_N(1/3, 0.1)` bits. -/
def TreeOKAll (X : DescCtx) (t : TreeOut) : Prop :=
  (t.nodes.length : ℝ) ≤ exp (log (log X.C.N) ^ 2) ∧ (Sized.bits t : ℝ) ≤ L13 X.C.N 0.1

/-- What a returned tree satisfies almost surely: `TreeOKAll`, and every pair `(a, b)` it
carries is primitive with `1 ≤ a, b ≤ N` (the hypothesis of Lemma 5.2 on its pairs, PDF p. 43). -/
def TreeOK (X : DescCtx) (t : TreeOut) : Prop :=
  X.TreeOKAll t ∧ ∀ w ∈ treePairs t,
    1 ≤ w.1 ∧ w.1 ≤ X.C.N ∧ 1 ≤ w.2 ∧ w.2 ≤ X.C.N ∧ Int.gcd w.1 w.2 = 1

/-- **Expected time of one `DescentTree(q₀)`** (PDF p. 49): at most `exp((ln ln N)²)` nodes,
`T_try ≤ L_N(1/3, 2.05)` trials per node, at most `r + 3 ≤ ln ln N` calls to `Factor` on
`[2, N^{1/10}]` per trial (each `≤ S₂`), the rest `(ln N)^{O(1)}` per trial:
`≤ L_N(1/3, 2.1) · (1 + S₂)`. -/
theorem descentTreeC_tb (prim : Primitives) : ∃ N₁ : ℕ, ∀ X : DescCtx, X.C.P.Spec →
    N₁ ≤ X.C.N → X.DescHyp → ∀ (fac : ℕ → Comp (List (ℕ × ℕ))) (S₁ S₂ : ℝ≥0∞) (T : ℕ∞),
    FacB fac X.C.N S₁ S₂ T → ∀ q₀ : ℕ, q₀.Prime → X.C.P.Q0 / 2 < q₀ → q₀ ≤ X.C.P.Q0 →
    (X.descentTreeC prim fac q₀).TB (ENNReal.ofReal (L13 X.C.N 2.1) * (1 + S₂))
      (fun o => ∀ t, o = .ok t → X.TreeOK t) := by
  sorry

/-- **Worst-case space of one `DescentTree(q₀)`** (PDF p. 47): "Each `DescentTree` call uses
stack depth `≤ ⌈J/2⌉` with `O(ln N)` bits per frame", plus the space `≤ T` of one `Factor` call
on `[2, ⌊½√N⌋]` at a time: `≤ L_N(1/3, 0.1) + T`. -/
theorem descentTreeC_sb (prim : Primitives) : ∃ N₁ : ℕ, ∀ X : DescCtx, X.C.P.Spec →
    N₁ ≤ X.C.N → X.DescHyp → ∀ (fac : ℕ → Comp (List (ℕ × ℕ))) (S₁ S₂ : ℝ≥0∞) (T : ℕ∞),
    FacB fac X.C.N S₁ S₂ T → ∀ q₀ : ℕ, q₀.Prime → X.C.P.Q0 / 2 < q₀ → q₀ ≤ X.C.P.Q0 →
    (X.descentTreeC prim fac q₀).SB ((⌈L13 X.C.N 0.1⌉₊ : ℕ∞) + T)
      (fun o => ∀ t, o = .ok t → X.TreeOKAll t) := by
  sorry

end DescCtx

end IntegerFactorization
