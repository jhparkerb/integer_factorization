import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure
import IntegerFactorization.Model.Prog

/-!
# Classical inputs (Proposition 2.6, PDF pp. 10–11, and AKS, §2.1, PDF pp. 7–8)

Every cited classical theorem is stated here as a `Prop` and bundled in `ClassicalInputs`
(items C0′ and C1–C9 below). Downstream results take `(hC : ClassicalInputs)` as a hypothesis;
**nothing here is an axiom**. Each field is to be discharged separately.

Deviations from the literal text of Prop 2.6:
* Mathlib's `NumberField.dedekindZeta` is only the Dirichlet series. We add the classical
  input `DedekindZetaContinuation` (Hecke) and use the chosen continuation `dzeta`.
* Effective Chebotarev (2.6(5)(ii)) is stated only for the two cases used in Lemma 5.1(3):
  the trivial extension `K/K` (prime ideal theorem) and quadratic extensions `E/K`, for which
  the non-trivial Artin class consists of the inert primes. This is a special case of the cited
  theorem.
* C8 is the AKS primality test as the paper states it in §2.1 (PDF pp. 7–8): a deterministic
  multitape machine deciding primality in `O((log n)^11)` time and `O((log n)^7)` space. It is
  a corollary of the AKS theorem, not its literal statement (see `AKSMachineSpec`).
* C9 (quadratic Dedekind zeta factorization) is used implicitly by the paper in Lemma 5.1(3).
-/

namespace IntegerFactorization

open Real NumberField

/-- The logarithmic integral `Li(x) = ∫_2^x dt / ln t`. -/
noncomputable def Li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / log t

/-- The primitive Dirichlet characters modulo `r` (the starred sums of the paper). -/
noncomputable def primChars (r : ℕ) : Finset (DirichletCharacter ℂ r) := by
  classical exact (Set.toFinite {χ : DirichletCharacter ℂ r | χ.IsPrimitive}).toFinset

/-- **C1** — Prop 2.6(1), prime number theorem with de la Vallée Poussin error term. -/
def PNTWithError : Prop :=
  ∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ x : ℝ, 2 ≤ x →
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - Li x| ≤ C * x * exp (-c * sqrt (log x))

/-- **C2** — Prop 2.6(1) (PDF p. 10), Brun–Titchmarsh (Montgomery–Vaughan): for all real
`u ≥ 1` and `h > 1`, `π(u + h) − π(u) < 2h / ln h`, with the paper's strict inequality.
(`π(x) = π(⌊x⌋)` for real `x ≥ 0`.) -/
def BrunTitchmarsh : Prop :=
  ∀ u h : ℝ, 1 ≤ u → 1 < h →
    (Nat.primeCounting ⌊u + h⌋₊ : ℝ) - Nat.primeCounting ⌊u⌋₊ < 2 * h / log h

/-- **C3** — Prop 2.6(2), Pólya–Vinogradov. -/
def PolyaVinogradov : Prop :=
  ∀ (r : ℕ) (χ : DirichletCharacter ℂ r), 1 < r → χ.IsPrimitive →
    ∀ (M₁ : ℤ) (L : ℕ), 1 ≤ L →
      ‖∑ n ∈ Finset.Ioc M₁ (M₁ + L), χ (n : ZMod r)‖ < sqrt r * log r

/-- `χ` has a real zero `β ∈ [1 - c / ln Z, 1)`. -/
def HasRealZeroNearOne {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (c Z : ℝ) : Prop :=
  ∃ β : ℝ, 1 - c / log Z ≤ β ∧ β < 1 ∧ χ.LFunction β = 0

/-- **C4** — Prop 2.6(3), Landau–Page: among real primitive characters of conductor `≤ Z`, at
most one has a real zero `β ≥ 1 − c_LP / ln Z`. -/
def LandauPage : Prop :=
  ∃ cLP : ℝ, 0 < cLP ∧ cLP < 1 / 4 ∧ ∀ Z : ℝ, 3 ≤ Z →
    ∀ (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂]
      (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂),
      χ₁.IsPrimitive → χ₂.IsPrimitive → χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 →
      (r₁ : ℝ) ≤ Z → (r₂ : ℝ) ≤ Z →
      HasRealZeroNearOne χ₁ cLP Z → HasRealZeroNearOne χ₂ cLP Z →
      r₁ = r₂ ∧ HEq χ₁ χ₂

/-- **C5** — Prop 2.6(4), multiplicative large sieve. -/
def LargeSieve : Prop :=
  ∀ (Q : ℕ) (M₁ : ℤ) (L : ℕ) (a : ℤ → ℂ), 1 ≤ Q → 1 ≤ L →
    ∑ r ∈ Finset.Icc 1 Q, ((r : ℝ) / Nat.totient r) *
        ∑ χ ∈ primChars r, ‖∑ n ∈ Finset.Ioc M₁ (M₁ + L), a n * χ (n : ZMod r)‖ ^ 2
      ≤ ((L : ℝ) - 1 + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ioc M₁ (M₁ + L), ‖a n‖ ^ 2

/-- `Z` is an analytic continuation of the Dedekind zeta function of `K` to `ℂ ∖ {1}`. -/
def IsDedekindZetaCont (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = dedekindZeta K s

/-- The chosen continuation of `ζ_K` (meaningful under `DedekindZetaContinuation`). -/
noncomputable def dzeta (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  Classical.epsilon (IsDedekindZetaCont K)

/-- **C0′** — Hecke: `ζ_K` continues analytically to `ℂ ∖ {1}`. -/
def DedekindZetaContinuation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ Z, IsDedekindZetaCont K Z

/-- Stark's box `{Re s ≥ 1 − 1/(4 ln d_E), |Im s| ≤ 1/(4 ln d_E)}`. -/
def starkBox (E : Type) [Field E] [NumberField E] : Set ℂ :=
  {s | 1 - 1 / (4 * log |(discr E : ℝ)|) ≤ s.re ∧ |s.im| ≤ 1 / (4 * log |(discr E : ℝ)|)}

/-- **C6** — Prop 2.6(5)(i), Stark's lemma. -/
def StarkLemma : Prop :=
  ∃ cSt > (0 : ℝ), ∀ (E : Type) [Field E] [NumberField E], 1 < Module.finrank ℚ E →
    -- at most one zero in Stark's box,
    ({s | s ∈ starkBox E ∧ s ≠ 1 ∧ dzeta E s = 0} : Set ℂ).Subsingleton ∧
    -- which is real and simple,
    (∀ s, s ∈ starkBox E → s ≠ 1 → dzeta E s = 0 → s.im = 0 ∧ deriv (dzeta E) s ≠ 0) ∧
    -- and comes from a quadratic subfield if it is very close to `1`.
    (∀ β : ℝ, (β : ℂ) ∈ starkBox E → β < 1 → dzeta E β = 0 →
      1 - 1 / (cSt * (Module.finrank ℚ E).factorial * log |(discr E : ℝ)|) ≤ β →
      ∃ F : IntermediateField ℚ E, Module.finrank ℚ F = 2 ∧ dzeta F β = 0)

/-- The possible exceptional term `Li(x^{β₀})` of the Lagarias–Odlyzko bound (`0` if `ζ_E` has
no real zero in Stark's box). -/
noncomputable def exceptionalTerm (E : Type) [Field E] [NumberField E] (x : ℝ) : ℝ :=
  sSup ({0} ∪ {y | ∃ β : ℝ, (β : ℂ) ∈ starkBox E ∧ β < 1 ∧ dzeta E β = 0 ∧ y = Li (x ^ β)})

/-- Number of nonzero prime ideals of `𝓞 K` of norm `≤ x` satisfying `P`. -/
noncomputable def primeIdealCount (K : Type) [Field K] [NumberField K] (x : ℝ)
    (P : Ideal (𝓞 K) → Prop) : ℕ :=
  Nat.card {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ (Ideal.absNorm 𝔭 : ℝ) ≤ x ∧ P 𝔭}

/-- **C7** — Prop 2.6(5)(ii), effective Chebotarev (Lagarias–Odlyzko), in the two cases used:
(a) `E = K`, all primes; (b) `[E : K] = 2`, the non-trivial class = inert primes. -/
def EffectiveChebotarev : Prop :=
  ∃ cLO > (0 : ℝ), ∃ CLO ≥ (1 : ℝ),
    (∀ (K : Type) [Field K] [NumberField K], 1 < Module.finrank ℚ K →
      ∀ x : ℝ, exp (10 * Module.finrank ℚ K * (log |(discr K : ℝ)|) ^ 2) ≤ x →
        |(primeIdealCount K x (fun _ => True) : ℝ) - Li x| ≤
          exceptionalTerm K x +
            CLO * x * exp (-cLO * (Module.finrank ℚ K : ℝ) ^ (-(1 : ℝ) / 2) * sqrt (log x))) ∧
    (∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E],
      Module.finrank K E = 2 →
      ∀ x : ℝ, exp (10 * Module.finrank ℚ E * (log |(discr E : ℝ)|) ^ 2) ≤ x →
        |(primeIdealCount K x (fun 𝔭 => (𝔭.map (algebraMap (𝓞 K) (𝓞 E))).IsPrime) : ℝ) -
            Li x / 2| ≤
          exceptionalTerm E x / 2 +
            CLO * x * exp (-cLO * (Module.finrank ℚ E : ℝ) ^ (-(1 : ℝ) / 2) * sqrt (log x)))

/-- **C8** — deterministic primality certification, as the paper states it in §2.1 (PDF
pp. 7–8): a deterministic multitape Turing machine (a `KTM` of `Statement.lean` whose transitions
ignore the coin under the coin head, so the run does not depend on the coins) that decides
primality of `n ≥ 2` in `O((log₂ n)^11)` transitions and `O((log₂ n)^7)` space, writing `1`
(prime) or `0` (composite) on its output tape.

This is not a verbatim theorem of the literature but a corollary derived from it, exactly as in
the paper: Agrawal–Kayal–Saxena, *PRIMES is in P*, Ann. of Math. 160 (2004), Theorem 5.1 (the
algorithm and its polynomial running time, with the errata), together with the bound
`r ≤ max{3, ⌈(log₂ n)^5⌉}` on the auxiliary modulus (ibid., Lemma 4.3) and FFT-based
multiplication on a multitape Turing machine (so that residues modulo `(X^r − 1, n)` occupy
`O(r log n log log n) ⊆ O((log n)^7)` bits).

The cost model `Model/Prog.lean` uses it as the primitive `primeTest`, and the compilation
theorem `Model.compile` implements that primitive with it. -/
def AKSMachineSpec (M : KTM) : Prop :=
  (∀ q a, M.δ q a true = M.δ q a false) ∧
  ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ ω : ℕ → Bool, ∃ t : ℕ,
    M.Halted (M.cfg n ω t) ∧ (t : ℝ) ≤ C * logb 2 n ^ 11 + C ∧
    M.Outputs (M.cfg n ω t) (if n.Prime then [OutSym.one] else [OutSym.zero]) ∧
    M.space n ω ≤ ((⌊C * logb 2 n ^ 7 + C⌋₊ : ℕ) : ℕ∞)

/-- **C9** — the Dedekind zeta function of a quadratic field `F` factors as
`ζ_F(s) = ζ(s) L(s, χ_F)`, where `χ_F` is a real primitive Dirichlet character of conductor
`|D_F|`. Used implicitly by the paper in Lemma 5.1(3), to pass from Stark's lemma
(`ζ_F(β₀) = 0`) to Landau–Page (a real zero of `L(s, χ)`). -/
def QuadraticZetaFactorization : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = 2 →
    ∃ (m : ℕ) (_ : NeZero m), m = (discr F).natAbs ∧
      ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧ χ ^ 2 = 1 ∧ χ ≠ 1 ∧
        ∀ s : ℂ, s ≠ 1 → dzeta F s = riemannZeta s * χ.LFunction s

/-- All classical inputs used by the paper: Proposition 2.6 (C1–C7), the continuation of
`ζ_K` (C0′) and the quadratic factorization of `ζ_F` (C9) that it uses implicitly, and the AKS
primality test of §2.1 (C8). -/
structure ClassicalInputs : Prop where
  pnt : PNTWithError
  brunTitchmarsh : BrunTitchmarsh
  polyaVinogradov : PolyaVinogradov
  landauPage : LandauPage
  largeSieve : LargeSieve
  zetaCont : DedekindZetaContinuation
  stark : StarkLemma
  chebotarev : EffectiveChebotarev
  aks : ∃ M : KTM, AKSMachineSpec M
  quadZeta : QuadraticZetaFactorization

end IntegerFactorization
