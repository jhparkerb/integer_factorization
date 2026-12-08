module

public import IntegerFactorization.Sec4.Laplace

@[expose] public section

/-!
# Lemma 4.3 — Level-0 rational base-`(g₀, g₁)` smoothing (PDF pp. 32–35) — item L4.3

Definitions only; `Sec4/Lemma43.lean` is a declaration-free umbrella import, and `lemma_4_3`
(with its proof skeleton) is in `Sec4/Lemma43/Final.lean`.
-/

namespace IntegerFactorization

open Real

namespace Params

variable (P : Params)

open Classical in
/-- `G_box = {(g₀, g₁) ∈ [G, 2G]² : gcd(g₀, g₁) = gcd(g₀ g₁, 3N) = 1}`. -/
noncomputable def Gbox : Finset (ℕ × ℕ) :=
  (Finset.Icc P.G (2 * P.G) ×ˢ Finset.Icc P.G (2 * P.G)).filter fun g =>
    Nat.Coprime g.1 g.2 ∧ Nat.Coprime (g.1 * g.2) (3 * P.N)

open Classical in
/-- `P₀(g₀, g₁) = {q₀ prime : Q₀/2 < q₀ ≤ Q₀, q₀ ∤ 3 N g₀ g₁}`. -/
noncomputable def rootPrimes (g₀ g₁ : ℕ) : Finset ℕ :=
  (Finset.Ioc (P.Q0 / 2) P.Q0).filter fun q => q.Prime ∧ ¬ q ∣ 3 * P.N * g₀ * g₁

/-- `r_{q₀}^{rat} = g₀ g₁⁻¹ mod q₀`. -/
def rrat (g₀ g₁ q : ℕ) : ℕ := ((g₀ : ZMod q) * (g₁ : ZMod q)⁻¹).val

/-- `z_{a,b} = (a g₁ − b g₀)/q₀`. -/
def zab (g₀ g₁ q : ℕ) (w : ℤ × ℤ) : ℤ := (w.1 * g₁ - w.2 * g₀) / q

open Classical in
/-- `R_{q₀}(g₀, g₁)`: primitive `(a, b) ∈ Λ_{q₀, r^{rat}} ∩ B_{q₀}` with `gcd(a g₁ − b g₀, N) = 1`,
`w̃_{y*, u₀}(z_{a,b}) > 0` for the parameters tuned to `(z_{a,b}, B)`, and `z_{a,b}` squarefree on
`P(y*)`. -/
noncomputable def Rq0 (g₀ g₁ q : ℕ) : Finset (ℤ × ℤ) :=
  (P.latBoxPrim q (rrat g₀ g₁ q)).filter fun w =>
    let z := zab g₀ g₁ q w
    let tz := P.tuned (z : ℚ) P.J
    Int.gcd (w.1 * g₁ - w.2 * g₀) P.N = 1 ∧ 0 < wt tz.2 tz.1 z ∧
      ∀ p ∈ dyadicPrimes tz.2, z.toNat.factorization p ≤ 1

/-- Slope bin of `a/b ∈ [3, 8]` among `M_bins` equal bins. -/
noncomputable def slopeBin (w : ℤ × ℤ) : ℕ := ⌊((w.1 : ℝ) / w.2 - 3) * P.Mbins / 5⌋₊

open Classical in
/-- `N_α = #{(a,b) ∈ R_{q₀} : a/b ∈ K_α}`. -/
noncomputable def binCount (g₀ g₁ q α : ℕ) : ℕ :=
  ((P.Rq0 g₀ g₁ q).filter fun w => P.slopeBin w = α).card

/-- `q₀` is rationally good. -/
def RationallyGood (g₀ g₁ q : ℕ) : Prop :=
  P.NonSkewed q (rrat g₀ g₁ q) ∧ q ∉ P.Qexc ∧ L13 P.N 3.80 ≤ (P.Rq0 g₀ g₁ q).card ∧
    ∑ α ∈ Finset.range P.Mbins, ∑ β ∈ Finset.range P.Mbins,
        (if α ≤ β + 1 ∧ β ≤ α + 1 then (P.binCount g₀ g₁ q α * P.binCount g₀ g₁ q β : ℝ) else 0)
      ≤ L13 P.N (-0.18) * ((P.Rq0 g₀ g₁ q).card : ℝ) ^ 2

open Classical in
/-- `Q₀(g₀, g₁)`, the rationally good root primes. -/
noncomputable def goodRootPrimes (g₀ g₁ : ℕ) : Finset ℕ :=
  (P.rootPrimes g₀ g₁).filter fun q => P.RationallyGood g₀ g₁ q

end Params

end IntegerFactorization
