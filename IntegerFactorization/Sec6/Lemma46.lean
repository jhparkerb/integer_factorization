import IntegerFactorization.Sec6.Descent

/-!
# Lemma 4.6(2) — global descent readiness (`paper.txt:3247–3371`), item L4.6(2)

Stated for the abstract `DescentTree` of `Sec6/Descent.lean` (Definition 4.5). The cost part
Lemma 4.6(1) is a statement about the program (`lemma_4_6_1`, `Sec6/Machine.lean`).
-/

namespace IntegerFactorization

open Real Polynomial

/-- The standing hypothesis on the sampler law `P_alg` (Lemma 4.2(2)): a probability law on
`L̃_N ∩ B̃` within `2 L_N(2/3, −1/2)` of `P_Lap = P₀(· | L̃_N ∩ B̃)` in total variation. -/
def PolyCtx.SamplerLaw (C : PolyCtx) (μ : Dist C.Vec) : Prop :=
  μ.Valid ∧ (∀ c, μ.Supp c → c ∈ C.LNBt) ∧
    ∀ S ⊆ C.LNBt, |μ.prob (· ∈ S) - C.P0 C.LNBt S| ≤ 2 * L23 C.N (-1 / 2)

/-- `Q_good(c̃⁽¹⁾, c̃⁽²⁾)`: the `q₀ ∈ Q₀(g₀, g₁)` with `q₀ ∤ c_{1,d} c_{2,d}` and
`Pr[DescentTree(q₀) ≠ FAIL] ≥ 1 − (ln N)^{−2}`. -/
noncomputable def PolyCtx.Qgood (C : PolyCtx) (c₁ c₂ : C.Vec) : Finset ℕ := by
  classical exact (C.P.goodRootPrimes C.g₀ C.g₁).filter fun (q₀ : ℕ) =>
    ¬ (q₀ : ℤ) ∣ C.cd c₁ * C.cd c₂ ∧
      1 - (log C.N) ^ (-(2 : ℝ)) ≤ ((DescCtx.mk C c₁ c₂).descentTree q₀).prob DescCtx.NotFail

/-- The conclusion of Lemma 4.6(2) for a pair `(c̃⁽¹⁾, c̃⁽²⁾)`. -/
def PolyCtx.DescentReady (C : PolyCtx) (c₁ c₂ : C.Vec) : Prop :=
  Int.gcd (C.cd c₁ * C.cd c₂) C.N = 1 ∧
    Int.gcd (C.g₁ ^ (C.d - 1) * (derivative (C.ftil c₁)).eval (C.cd c₁ * C.mN)) C.N = 1 ∧
    Int.gcd (C.g₁ ^ (C.d - 1) * (derivative (C.ftil c₂)).eval (C.cd c₂ * C.mN)) C.N = 1 ∧
    3 * (C.P.rootPrimes C.g₀ C.g₁).card ≤ 4 * (C.Qgood c₁ c₂).card

/-- **L4.6(2)** global descent readiness: if `|Q₀(g₀,g₁)| ≥ (4/5)|P₀(g₀,g₁)|` and `μ` is a law on
`L̃_N ∩ B̃` within `2 L_N(2/3, −1/2)` of `P_Lap` in total variation, then with `μ ⊗ μ`-probability
`≥ 9/10` the leading coefficients and derivative values are coprime to `N` and
`|Q_good| ≥ (3/4)|P₀(g₀,g₁)|`. -/
theorem lemma_4_6_2 (hC : ClassicalInputs) :
    EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
      (C.g₀, C.g₁) ∈ P.Gbox →
      4 * (P.rootPrimes C.g₀ C.g₁).card ≤ 5 * (P.goodRootPrimes C.g₀ C.g₁).card →
      ∀ μ : Dist C.Vec, C.SamplerLaw μ →
        (9 / 10 : ℝ) ≤ μ.expect fun c₁ => μ.prob fun c₂ => C.DescentReady c₁ c₂ := by
  sorry

end IntegerFactorization
