module

public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import IntegerFactorization.Sec5.QuadChar
public import IntegerFactorization.Sec5.FormField

@[expose] public section

/-!
# Classical inputs (Proposition 2.6, PDF pp. 10–11, and AKS, §2.1, PDF pp. 7–8)

Every cited classical theorem is stated here as a `Prop` and bundled in `ClassicalInputs`
(items C0′, C1–C7 and C9–C17 below). Downstream results take `(hC : ClassicalInputs)` as a
hypothesis; **nothing here is an axiom**. Each field is to be discharged separately.

Each field's docstring gives the source it was checked against (`Citation:`) and the result
(`Verdict:`): `IMPLIED (primary)`, `IMPLIED (secondary: …)` or `TAKEN ON FAITH` (no legal copy
of the source was reached, and the field would be kept as the citation states it — no field now
has this verdict). The quotes, the comparisons and the derivations are in
`docs/classical-inputs.md`.

Deviations from the literal text of Prop 2.6:
* Mathlib's `NumberField.dedekindZeta` is only the Dirichlet series. We add the classical
  input `DedekindZetaContinuation` (Hecke) and use the chosen continuation `dzeta`.
* C8 (the AKS primality test of §2.1, PDF pp. 7–8, with cost `O((log n)^11)` time and
  `O((log n)^7)` space) is not a field of `ClassicalInputs`: it is the `aks` field of
  `Primitives` in `CostModel.lean`.
* C9 (quadratic Dedekind zeta factorization) is used implicitly by the paper in Lemma 5.1(3).
-/

namespace IntegerFactorization

open Real NumberField Polynomial

/-- The logarithmic integral `Li(x) = ∫_2^x dt / ln t`. -/
noncomputable def Li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / log t

/-- The primitive Dirichlet characters modulo `r` (the starred sums of the paper). -/
noncomputable def primChars (r : ℕ) : Finset (DirichletCharacter ℂ r) := by
  classical exact (Set.toFinite {χ : DirichletCharacter ℂ r | χ.IsPrimitive}).toFinset

/-- **C1** — Prop. 2.6(1): the prime number theorem with the de la Vallée Poussin error term. There
are constants `c > 0`, `C ≥ 1` with `|π(x) − Li(x)| ≤ C x exp(−c √(ln x))` for all real `x ≥ 2`.

Citation: Ch.-J. de la Vallée Poussin, "Sur la fonction ζ(s) de Riemann et le nombre des nombres
premiers inférieurs à une limite donnée", *Mém. couronnés et autres mém. publ. par l'Acad. roy.
des sci., des lettres et des beaux-arts de Belgique*, coll. in-8°, t. 59 (1899–1900), end of
n° 67, p. 63.
Verdict: IMPLIED (primary). There `π(x) − Li(x)` (primes `< x`; `Li` the principal value from
`0`) is of order at most `(x/ln x)√(ρ ln x) e^{−√(ρ ln x)}` with `ρ = 0.03282`. Shrinking `c` and
enlarging `C` (absorbing `li(2)` and the range `2 ≤ x ≤ x₀`) gives this form. The paper cites
H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Ch. 18, p. 113 (not accessed). -/
def PNTWithError : Prop :=
  ∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ x : ℝ, 2 ≤ x →
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - Li x| ≤ C * x * exp (-c * sqrt (log x))

/-- **C2** — Prop. 2.6(1) (PDF p. 10), Brun–Titchmarsh in the Montgomery–Vaughan form: for all real
`u ≥ 1` and `h > 1`, `π(u + h) − π(u) < 2h / ln h`, with strict inequality. (`π(x) = π(⌊x⌋)` for
real `x ≥ 0`.)

Citation: H. L. Montgomery and R. C. Vaughan, "The large sieve", *Mathematika* 20 (1973),
119–134, Theorem 2, inequality (1.10), p. 121.
Verdict: IMPLIED (primary). (1.10) with `k = l = 1` reads `π(x + y) − π(x) < 2y / log y` for
real `x > 0`, `y > 1`, strict. The special case (1.12) on the same page is printed with `⩽`; the
strict form is (1.10). -/
def BrunTitchmarsh : Prop :=
  ∀ u h : ℝ, 1 ≤ u → 1 < h →
    (Nat.primeCounting ⌊u + h⌋₊ : ℝ) - Nat.primeCounting ⌊u⌋₊ < 2 * h / log h

/-- **C3** — Prop. 2.6(2), Pólya–Vinogradov: for a primitive Dirichlet character `χ` of conductor
`r > 1`, any `M₁ ∈ ℤ` and `L ≥ 1`, `‖∑_{M₁ < n ≤ M₁+L} χ(n)‖ < √r ln r` (strict).

Citation: C. Pomerance, "Remarks on the Pólya–Vinogradov inequality", *Integers* 11A (2011),
Article 19 (Proceedings of the Integers Conference 2009), doi:10.1515/integ.2011.039, Theorem 1,
p. 3.
Verdict: IMPLIED (primary). Theorem 1 there: for `χ` primitive mod `q > 1`,
`max_{M,N} |∑_{a=M}^{N} χ(a)|` is at most `q^{1/2}((2/π²) ln q + (4/π²) ln ln q + 3/2)` for even
`χ` and `q^{1/2}((1/2π) ln q + (1/π) ln ln q + 1)` for odd `χ`, both `< √q ln q` once `q ≥ 11`.
The moduli `3 ≤ q ≤ 10` (there is no primitive character mod `2`) are checked exhaustively by
`scripts/classical_small_cases.py`. The paper cites H. L. Montgomery and R. C. Vaughan,
*Multiplicative Number Theory I*, CUP 2007, Thm 9.18 (see also H. Davenport, *Multiplicative
Number Theory*, 3rd ed., GTM 74, Ch. 23); neither was accessed. -/
def PolyaVinogradov : Prop :=
  ∀ (r : ℕ) (χ : DirichletCharacter ℂ r), 1 < r → χ.IsPrimitive →
    ∀ (M₁ : ℤ) (L : ℕ), 1 ≤ L →
      ‖∑ n ∈ Finset.Ioc M₁ (M₁ + L), χ (n : ZMod r)‖ < sqrt r * log r

/-- `χ` has a real zero `β ∈ [1 - c / ln Z, 1)`. -/
def HasRealZeroNearOne {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (c Z : ℝ) : Prop :=
  ∃ β : ℝ, 1 - c / log Z ≤ β ∧ β < 1 ∧ χ.LFunction β = 0

/-- **C4** — Prop. 2.6(3), Landau–Page repulsion: there is an absolute `c_LP ∈ (0, 1/4)` such that
for every real `Z ≥ 3`, among the real primitive characters of conductor `≤ Z`, at most one has
an `L`-function with a real zero `β ≥ 1 − c_LP / ln Z`.

Citation: H. Davenport, *Multiplicative Number Theory*, 3rd ed. (rev. H. L. Montgomery), GTM 74,
Springer, 2000, Ch. 14, p. 95, eq. (9) (due to A. Page, Proc. London Math. Soc. (2) 39 (1935)).
Verdict: IMPLIED (primary). Davenport p. 95 eq. (9): for `z ≥ 3` there is, with `c₂₀` a positive
constant, at most one real primitive `χ` of modulus `q ≤ z` whose `L(s, χ)` has a real zero
`β > 1 − c₂₀/log z`. Take `c_LP < min(c₂₀, 1/4)`: Lean's `β ≥ 1 − c_LP/ln Z` then gives the strict
`β > 1 − c₂₀/ln Z`, so two such characters coincide, and `c_LP < 1/4` is free. The trivial
character mod `1` (primitive in Mathlib) never meets the hypothesis, since `ζ` has no zero in
`(0, 1)` (C11). -/
def LandauPage : Prop :=
  ∃ cLP : ℝ, 0 < cLP ∧ cLP < 1 / 4 ∧ ∀ Z : ℝ, 3 ≤ Z →
    ∀ (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂]
      (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂),
      χ₁.IsPrimitive → χ₂.IsPrimitive → χ₁ ^ 2 = 1 → χ₂ ^ 2 = 1 →
      (r₁ : ℝ) ≤ Z → (r₂ : ℝ) ≤ Z →
      HasRealZeroNearOne χ₁ cLP Z → HasRealZeroNearOne χ₂ cLP Z →
      r₁ = r₂ ∧ HEq χ₁ χ₂

/-- **C5** — Prop. 2.6(4), the multiplicative large sieve inequality: for `Q, L ≥ 1`, `M₁ ∈ ℤ`
and complex `a_n`, `∑_{r ≤ Q} (r/φ(r)) ∑*_{χ mod r} |∑_{M₁<n≤M₁+L} a_n χ(n)|² ≤ (L − 1 + Q²)
∑ |a_n|²`, the starred sum running over primitive characters.

Citation: H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloq. Publ. 53, 2004,
Theorem 7.13, p. 179, eq. (7.31).
Verdict: IMPLIED (primary). Theorem 7.13 eq. (7.31) reads `∑_{q≤Q} (q/φ(q)) ∑*_{χ mod q}
|∑_{M<n≤M+N} a_n χ(n)|² ≤ (Q² + N − 1) ‖a‖²`, which is this field verbatim: the same `q/φ(q)`
weight, the same starred sum over primitive characters (with `q = 1` included; p. 179 remarks the
inequality fails without the primitive restriction), the same support `M < n ≤ M + N`, and the
exact constant `Q² + N − 1 = L − 1 + Q²`. (The earlier source, Montgomery–Vaughan 1973, Theorem 1,
p. 119, gave only the weaker `L + Q²`.) -/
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

/-- **C0′** — Hecke: the Dedekind zeta function `ζ_K` of every number field `K` continues
analytically to `ℂ ∖ {1}` (indeed meromorphically to `ℂ` with a simple pole at `1`). The
continuation is unique, so `dzeta` is well defined.

Citation: E. Hecke, "Über die Zetafunktion beliebiger algebraischer Zahlkörper", Nachr. Ges.
Wiss. Göttingen, Math.-Phys. Kl. 1917, 77–89, p. 77.
Verdict: IMPLIED (primary). There `(s − 1) ζ_k(s)` is entire for every number field `k`.
Mathlib has only the Dirichlet series. -/
def DedekindZetaContinuation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ Z, IsDedekindZetaCont K Z

/-- Stark's box `{Re s ≥ 1 − 1/(4 ln d_E), |Im s| ≤ 1/(4 ln d_E)}`. -/
def starkBox (E : Type) [Field E] [NumberField E] : Set ℂ :=
  {s | 1 - 1 / (4 * log |(discr E : ℝ)|) ≤ s.re ∧ |s.im| ≤ 1 / (4 * log |(discr E : ℝ)|)}

/-- **C6** — Prop. 2.6(5)(i), Stark's lemma: there is an absolute `c_St > 0` such that for every
number field `E` of degree `n_E > 1`, `ζ_E` has at most one zero in the box
`{Re s ≥ 1 − 1/(4 ln d_E), |Im s| ≤ 1/(4 ln d_E)}` (`starkBox`); such a zero `β₀` is real and
simple; and if `β₀ ≥ 1 − 1/(c_St n_E! ln d_E)` then `ζ_F(β₀) = 0` for a quadratic subfield
`F ⊆ E`. The pole `s = 1` is not a zero (`dzeta E` is the continuation on `ℂ ∖ {1}`, its value at
`1` unconstrained), so the first two clauses range over `s ≠ 1`; "simple" is `ζ_E′(β₀) ≠ 0`.

Citation: H. M. Stark, "Some effective cases of the Brauer–Siegel theorem", *Invent. Math.* 23
(1974), 135–152, Lemma 3, p. 139 (the first two clauses) and Lemma 8, p. 145 (the third).
Verdict: IMPLIED (primary). Lemma 3: for `M ≠ ℚ`, `ζ_M(s)` has at most one zero in the region
`σ ≥ 1 − (4 log |D_M|)⁻¹`, `|t| ≤ (4 log |D_M|)⁻¹`, and such a zero is real and simple. Lemma 8:
for `k` of degree `n > 1`, a real zero `β` of `ζ_k` with `1 − [c₁(n) log |D_k|]⁻¹ ≤ β < 1`, where
`c₁(n) = 4` if `k/ℚ` is normal and `4 n!` otherwise, is a zero of `ζ_F` for a quadratic `F ⊆ k`.
So `c_St = 4` works (`|d_E| ≥ 3`); the third clause leaves it existential and adds the box
hypothesis, so it is weaker than Lemma 8. -/
def StarkLemma : Prop :=
  ∃ cSt > (0 : ℝ), ∀ (E : Type) [Field E] [NumberField E], 1 < Module.finrank ℚ E →
    -- at most one zero in the box
    (∀ s₁ s₂ : ℂ, s₁ ∈ starkBox E → s₂ ∈ starkBox E → s₁ ≠ 1 → s₂ ≠ 1 →
      dzeta E s₁ = 0 → dzeta E s₂ = 0 → s₁ = s₂) ∧
    -- such a zero is real and simple
    (∀ s : ℂ, s ∈ starkBox E → s ≠ 1 → dzeta E s = 0 → s.im = 0 ∧ deriv (dzeta E) s ≠ 0) ∧
    -- a zero of `ζ_E` in the box very close to `1` comes from a quadratic subfield.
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

/-- `𝔭` is unramified in `E` and its Artin symbol `Art_{E/K}(𝔭)` is the conjugacy class `C`:
`𝔭` is unramified in `𝓞_E` (Mathlib's `Algebra.IsUnramifiedIn`), and at some prime `𝔓 ∣ 𝔭` of
`𝓞_E` some `σ ∈ C` is an arithmetic Frobenius, `σ x ≡ x^{N𝔭} mod 𝔓` for all `x ∈ 𝓞_E`
(Mathlib's `IsArithFrobAt`, through the action of `Gal(E/K)` on `𝓞_E`). For unramified `𝔭` the
Frobenius at `𝔓` is unique and the Frobenii at the primes over `𝔭` are conjugate, so this holds
for exactly one class (`ArtinSymbolEq.unique` and `exists_artinSymbolEq`, Sec5/ChebCases.lean). -/
def ArtinSymbolEq (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    [IsGalois K E] (𝔭 : Ideal (𝓞 K)) (C : ConjClasses (E ≃ₐ[K] E)) : Prop :=
  Algebra.IsUnramifiedIn (𝓞 E) 𝔭 ∧
    ∃ 𝔓 : Ideal (𝓞 E), 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ σ ∈ C.carrier, IsArithFrobAt (𝓞 K) σ 𝔓

/-- **C7** — Prop. 2.6(5)(ii), effective Chebotarev (Lagarias–Odlyzko). For every finite Galois
extension `E/K` of number fields with `G = Gal(E/K)` and `n_E = [E : ℚ] > 1`, every conjugacy
class `C ⊆ G` and every real `x ≥ exp(10 n_E (ln d_E)²)`, the count `π_C(x, E/K)` of nonzero
prime ideals `𝔭` of `𝓞_K` unramified in `E` with `N𝔭 ≤ x` and `Art_{E/K}(𝔭) = C`
(`ArtinSymbolEq`) obeys
`|π_C(x, E/K) − |C|/|G| · Li(x)| ≤ |C|/|G| · Li(x^{β₀}) + C_LO x exp(−c_LO n_E^{−1/2} √(ln x))`,
where `β₀` is the possible real zero of `ζ_E` in Stark's box (`exceptionalTerm`, `0` if there is
none). The two cases Lemma 5.1(3) uses (`E = K`, and `[E : K] = 2` with the inert primes) are
derived in Sec5/ChebCases.lean (`EffectiveChebotarev.trivial_and_quadratic`).

Citation: J. C. Lagarias and A. M. Odlyzko, "Effective versions of the Chebotarev density
theorem", in *Algebraic Number Fields* (Proc. Sympos. Durham 1975, ed. A. Fröhlich), Academic
Press, 1977, 409–464. The unconditional bound for `π_C` is Theorem 1.3 (pp. 413–414).
Verdict: IMPLIED (primary). The original (Academic Press 1977) was read, pp. 409–416. Theorem 1.3
(pp. 413–414) gives the threshold `x ≥ exp(10 n_L (log d_L)²)` (eq. 1.6 — the explicit `10` is LO's
own), the bound
`|π_C − (|C|/|G|)Li(x)| ≤ (|C|/|G|)Li(x^{β₀}) + c₃ x exp(−c₄ n_L^{−1/2}(log x)^{1/2})`
(eq. 1.7, β₀ term present only when β₀ exists), and the β₀ box (eq. 1.5). `π_C` (p. 409) counts
primes of `K` unramified in `E` with Artin symbol `C` and `N𝔭 ≤ x`; `Li = ∫₂ˣ` (p. 410); `c₃, c₄`
are absolute effectively computable; the sole hypothesis is `n_L > 1`. The field is for a single
conjugacy class `C`, as in the paper. (J.-P. Serre, Publ. Math. IHÉS 54 (1981), Théorème 2, p. 132,
restates it with an unnamed absolute constant in place of the `10`.) -/
def EffectiveChebotarev : Prop :=
  ∃ cLO > (0 : ℝ), ∃ CLO ≥ (1 : ℝ),
    ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
      [IsGalois K E], 1 < Module.finrank ℚ E →
      ∀ (C : ConjClasses (E ≃ₐ[K] E)) (x : ℝ),
        exp (10 * Module.finrank ℚ E * (log |(discr E : ℝ)|) ^ 2) ≤ x →
        |(primeIdealCount K x (fun 𝔭 => ArtinSymbolEq K E 𝔭 C) : ℝ) -
            (Nat.card C.carrier : ℝ) / Nat.card (E ≃ₐ[K] E) * Li x| ≤
          (Nat.card C.carrier : ℝ) / Nat.card (E ≃ₐ[K] E) * exceptionalTerm E x +
            CLO * x * exp (-cLO * (Module.finrank ℚ E : ℝ) ^ (-(1 : ℝ) / 2) * sqrt (log x))

/-- **C9** — for a quadratic number field `F` of discriminant `D`, `ζ_F(s) = ζ(s) L(s, χ_D)`, where
`χ_D` is a nontrivial real primitive Dirichlet character of conductor `|D|`. Used implicitly by
the paper in Lemma 5.1(3), to pass from Stark's lemma (`ζ_F(β₀) = 0`) to Landau–Page.

Citation: H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
Cambridge Studies in Advanced Mathematics 97, CUP, 2007, Ch. 9 — Theorem 9.13 (pp. 296–297): for a
quadratic discriminant `d`, `χ_d = (d/·)` is a primitive quadratic character modulo `|d|`; and the
Notes to §9.3 (p. 322): for `K = Q(√d)`, `ζ_K(s) = ζ(s) L(s, χ_d)`. The character side is also
primary in H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, 2000, Ch. 5.
Verdict: IMPLIED (secondary: Montgomery–Vaughan MNT I, Ch. 9). Theorem 9.13 proves `χ_D` primitive
quadratic — so `χ_D² = 1` and `χ_D ≠ 1` (since `|D| ≥ 3`) — of conductor `|D|`; the Notes to §9.3
state `ζ_F = ζ · L(·, χ_D)` for that same `χ_D`. The factorization there is a stated remark
(unproved); the character properties are a proved theorem. See docs/classical-inputs.md. -/
def QuadraticZetaFactorization : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = 2 →
    ∃ (m : ℕ) (_ : NeZero m), m = (discr F).natAbs ∧
      ∃ χ : DirichletCharacter ℂ m, χ.IsPrimitive ∧ χ ^ 2 = 1 ∧ χ ≠ 1 ∧
        ∀ s : ℂ, s ≠ 1 → dzeta F s = riemannZeta s * χ.LFunction s

/-- **C10** — Dedekind–Kummer, in the form used to build the degree-one prime `𝔏 = (ℓ, θ − s)`
of Lemma 5.1(3).

Let `θ ∈ 𝓞_K` generate `K`, `ℓ` a prime with `ℓ ∤ disc(minpoly_ℤ θ)` and `s` an integer with
`ℓ ∣ minpoly_ℤ θ (s)`. Then `𝔏 = (ℓ, θ − s)` is a prime of `𝓞_K` of residue degree one
(`𝓞_K/𝔏 ≅ 𝔽_ℓ` via `π` with `π θ = s`), and `ℓ` is a uniformizer at `𝔏` (`ord_𝔏(ℓ) = 1`).
This is the index-prime case of Dedekind–Kummer (`ℓ ∤ disc(minpoly θ)` implies
`ℓ ∤ [𝓞_K : ℤ[θ]]`).

Citation: J. S. Milne, *Algebraic Number Theory*, v3.08 (2020), Theorem 3.41 (p. 62),
Remarks 3.42–3.43 (p. 63), Proposition 2.24 and Remark 2.25 (pp. 33–34).
Verdict: IMPLIED (secondary: Milne ANT). By Remark 2.25, `disc(minpoly θ) = [𝓞_K : ℤ[θ]]² Δ_K`,
so `ℓ ∤ disc(minpoly θ)` makes Remark 3.43 apply and makes `f̄` squarefree; the factor `X − s`
gives `𝔏 = (ℓ, θ − s)` with `e = f = 1`, and the field `rep` of `QuadData` follows from
`ord_𝔏 ℓ = 1`. D. A. Marcus, *Number Fields*, Ch. 3, Thm 27, J. Neukirch, *Algebraic Number
Theory*, Ch. I, Prop. 8.3, and H. Cohen, GTM 138, Thm 4.8.13, were not accessed. -/
def DedekindKummer : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (θ : 𝓞 K), Algebra.adjoin ℚ {(θ : K)} = ⊤ →
    ∀ (ℓ s : ℕ), ℓ.Prime → ¬ (ℓ : ℤ) ∣ discTilde θ → (ℓ : ℤ) ∣ (minpoly ℤ θ).eval (s : ℤ) →
    ∃ Q : QuadData K ℓ, Q.𝔏 = Ideal.span {(ℓ : 𝓞 K), θ - (s : 𝓞 K)} ∧
      Q.π θ = (s : ZMod ℓ) ∧ (ℓ : 𝓞 K) ∉ Q.𝔏 ^ 2

/-- **C11** — the Riemann zeta function has no real zero in `(0, 1)` (indeed `ζ(β) < 0` there,
from `(1 − 2^{1−β}) ζ(β) = ∑ (−1)^{n−1} n^{−β} > 0`).

Citation: NIST DLMF (Digital Library of Mathematical Functions), §25.2 eq. 25.2.3
(dlmf.nist.gov/25.2.E3): `ζ(s) = (1 − 2^{1−s})⁻¹ ∑_{n=1}^∞ (−1)^{n−1} n^{−s}` for `Re s > 0`,
equivalently `η(s) = (1 − 2^{1−s}) ζ(s)` with `η(s) = ∑ (−1)^{n−1} n^{−s}`.
Verdict: IMPLIED (secondary: NIST DLMF 25.2.3). For `0 < β < 1` the alternating series
`∑ (−1)^{n−1} n^{−β} ≥ 1 − 2^{−β} > 0`, while `1 − 2^{1−β} < 0`, so `ζ(β) < 0`.
E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, §2.2, and H. M. Edwards, *Riemann's
Zeta Function*, §1.8, give the same identity but were not accessed. -/
def RiemannZetaNeZeroIoo : Prop :=
  ∀ {β : ℝ}, 0 < β → β < 1 → riemannZeta (β : ℂ) ≠ 0

/-- **C12** — discriminant tower inequality: for a subfield `F ⊆ L` of a number field,
`|Δ_F|^{[L:F]} ≤ |Δ_L|` (from `Δ_L = Δ_F^{[L:F]} · N_{F/ℚ}(𝔡_{L/F})` with `N(𝔡_{L/F})` a
positive integer).

Citation: J. Neukirch, *Algebraic Number Theory*, GMW 322, Springer, 1999, Ch. III, Cor. (2.10),
p. 202; D. Marcus, *Number Fields*, Ch. 2, Exercise 23(b).
Verdict: IMPLIED (primary). Neukirch III (2.10) is the tower `𝔡_{M|K} = 𝔡_{L|K}^{[M:L]} ·
N_{L|K}(𝔡_{M|L})`; with `K = ℚ` and the subfield `F ⊆ L`, `|Δ_L| = |Δ_F|^{[L:F]} · N(𝔡_{L/F})`
with `N(𝔡_{L/F}) ≥ 1` a positive integer, so `|Δ_F|^{[L:F]} ≤ |Δ_L|`. Neukirch's identity is of
ideals; this field is in absolute value, so the lost sign is irrelevant. -/
def AbsDiscrPowLe : Prop :=
  ∀ {L : Type} [Field L] [NumberField L] (F : IntermediateField ℚ L),
    |((discr F : ℤ) : ℝ)| ^ Module.finrank F L ≤ |((discr L : ℤ) : ℝ)|

/-- **C13** — a quadratic number field is determined up to isomorphism by its Dedekind zeta
function: if `ζ_{F₁} = ζ_{F₂}` (the chosen continuations `dzeta`, away from `1`) for quadratic
`F₁, F₂`, then `F₁ ≃ₐ[ℚ] F₂`. (For quadratic fields `ζ_F = ζ · L(·, χ_D)` and the real primitive
character `χ_D` determines the fundamental discriminant `D`.)

Citation: J. S. Milne, *Algebraic Number Theory*, v3.08 (2020), Corollary 8.39 (p. 150),
with Theorem 8.38 (p. 149), Theorem 3.34 (p. 59) and the definition of "split" (p. 59).
Verdict: IMPLIED (secondary: Milne ANT). Under C0′ the two Dirichlet series agree on `Re s > 1`,
so their coefficients agree; the number of ideals of norm `p` is `2` exactly when `p` splits
(Theorem 3.34 with `m = 2`), so Spl(F₁/ℚ) = Spl(F₂/ℚ); embedding both fields in `ℂ`,
Corollary 8.39 (with `K = ℚ`; quadratic fields are Galois) makes the images equal. D. Marcus,
*Number Fields*, Theorem 43, Corollary 5, and J. Neukirch, *Algebraic Number Theory*, Ch. VII,
§5, were not accessed. -/
def QuadIsoOfDzetaEq : Prop :=
  DedekindZetaContinuation → ∀ {F₁ F₂ : Type} [Field F₁] [NumberField F₁] [Field F₂]
    [NumberField F₂], Module.finrank ℚ F₁ = 2 → Module.finrank ℚ F₂ = 2 →
    (∀ s : ℂ, s ≠ 1 → dzeta F₁ s = dzeta F₂ s) → Nonempty (F₁ ≃ₐ[ℚ] F₂)

/-- **C14** — quadratic Dedekind–Kummer, unramified case. For an odd prime `𝔭` of `𝓞_K`,
`u ∈ 𝓞_K ∖ 𝔭` not a square in `K`, and `L = K(z)`, `z² = u`, of degree `2`, `𝔭` is inert in `L`
iff `u` is a non-square modulo `𝔭`. (The hypothesis that `u` is a non-square in `K` is what makes
`L = K(z)`; without it `z ∈ K` is possible and the statement fails, e.g. `K = ℚ`, `u = 1`.)

Citation: J. S. Milne, *Algebraic Number Theory*, v3.08 (2020), Theorem 3.41 (p. 62) and
Remark 3.43 (p. 63).
Verdict: IMPLIED (secondary: Milne ANT), applied to `A = 𝓞_K`, `α = z`, `f = X² − u`:
`D(1, z) = 4u` is prime to `𝔭`, and `X² − ū` is irreducible over `𝓞_K/𝔭` iff `ū` is a
non-square. D. A. Marcus, *Number Fields*, Ch. 3, Thm 27, was not accessed. -/
def InertIffNonsquare : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L] [Algebra K L]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal], (2 : 𝓞 K) ∉ 𝔭 → ∀ (u : 𝓞 K), u ∉ 𝔭 →
    (¬ ∃ w : K, w ^ 2 = (u : K)) →
    Module.finrank K L = 2 → ∀ z : L, z ^ 2 = algebraMap K L (u : K) →
    ((𝔭.map (algebraMap (𝓞 K) (𝓞 L))).IsPrime ↔ ¬ ∃ w : 𝓞 K, w ^ 2 - u ∈ 𝔭)

/-- **C15** — an odd prime `𝔭` of `𝓞_K` and `z² = π w` in a quadratic extension `L = K(z)`, with
`π ∈ 𝔭 ∖ 𝔭²` and `w ∉ 𝔭` (so `ord_𝔭(z²)` is odd), is not inert in `L`: `X² − πw` is Eisenstein
at `𝔭`, so `𝔭 𝓞_L = 𝔓²` is ramified.

Citation: J. S. Milne, *Algebraic Number Theory*, v3.08 (2020), Proposition 3.53 (p. 66).
Verdict: IMPLIED (secondary: Milne ANT). An Eisenstein polynomial relative to `𝔭` makes `𝔭`
totally ramified in `K[α]`, and `X² − ϖw` is Eisenstein at `𝔭`. -/
def NotInertOfOddOrd : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L] [Algebra K L]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal], (2 : 𝓞 K) ∉ 𝔭 → ∀ (ϖ w : 𝓞 K), ϖ ∈ 𝔭 → ϖ ∉ 𝔭 ^ 2 →
    w ∉ 𝔭 → Module.finrank K L = 2 → ∀ z : L, z ^ 2 = algebraMap K L ((ϖ * w : 𝓞 K) : K) →
    ¬ (𝔭.map (algebraMap (𝓞 K) (𝓞 L))).IsPrime

/-- **C16** — discriminant of a quadratic extension `L = K(z)`, `z² = h ∈ 𝓞_K ∖ {0}`, `h` not a
square in `K`: `|Δ_L| ≤ |Δ_K|² |N_{K/ℚ}(4h)|`. (The relative discriminant ideal `𝔡_{L/K}`
divides `disc(X² − h) = 4h`, and `Δ_L = Δ_K² · N_{K/ℚ}(𝔡_{L/K})`.)

Citation: J. Neukirch, *Algebraic Number Theory*, GMW 322, Springer, 1999, Ch. III, (2.8) and
(2.10), pp. 201–202; D. Marcus, *Number Fields*, Ch. 2, Exercise 23.
Verdict: IMPLIED (primary). Neukirch III (2.8): the discriminant ideal `𝔡_{L/K}` is generated by
the discriminants of the `𝓞_K`-bases contained in `𝓞_L`, so `𝔡_{L/K} ∣ disc(X² − h) = 4h`, hence
`N(𝔡_{L/K}) ∣ N_{K/ℚ}(4h)`. By the tower (2.10), `|Δ_L| = |Δ_K|² · N(𝔡_{L/K}) ≤
|Δ_K|² · |N_{K/ℚ}(4h)|`. The norm `Algebra.norm ℤ` on `𝓞_K` agrees with `Algebra.norm ℚ` on `K`
(Lean-side normalization check). -/
def AbsDiscrLeOfSq : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L] [Algebra K L]
    (h : 𝓞 K), h ≠ 0 → Module.finrank K L = 2 → (¬ ∃ w : K, w ^ 2 = (h : K)) →
    ∀ z : L, z ^ 2 = algebraMap K L (h : K) →
    |((discr L : ℤ) : ℝ)| ≤
      |((discr K : ℤ) : ℝ)| ^ 2 * |((Algebra.norm ℤ ((4 : 𝓞 K) * h) : ℤ) : ℝ)|

/-- **C17** — index formula for discriminants of full lattices: if `H ⊆ G` are full `ℤ`-lattices
in a number field `K` (the `ℤ`-spans of two `ℚ`-bases `b'`, `b` of `K`), then
`disc(H) = [G : H]² disc(G)`, where `disc` is the discriminant of the trace form
(`Algebra.discr ℚ` of the basis; it does not depend on the choice of `ℤ`-basis of the lattice).

Citation: J. S. Milne, *Algebraic Number Theory*, v3.08 (2020), (2.23) in the proof of
Proposition 2.24 (pp. 33–34), Remark 2.25 (p. 34), and the index statement on p. 31.
Verdict: IMPLIED (secondary: Milne ANT). D. A. Marcus, *Number Fields*, Ch. 2, Exercise 27(c),
was not accessed. This is used (Lemma 5.1(3), PDF p. 42) with `G = A = ℤ[θ]` and `H = γA`,
giving `|A/γA| = |N(γ)|`. -/
def DiscIndexFormula : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (b b' : Module.Basis (Fin (Module.finrank ℚ K)) ℚ K),
    Submodule.span ℤ (Set.range b') ≤ Submodule.span ℤ (Set.range b) →
    Algebra.discr ℚ b' =
      ((AddSubgroup.relIndex (Submodule.span ℤ (Set.range b')).toAddSubgroup
        (Submodule.span ℤ (Set.range b)).toAddSubgroup : ℕ) : ℚ) ^ 2 * Algebra.discr ℚ b

/-- All classical inputs used by the paper: Proposition 2.6 (C1–C7), the continuation of
`ζ_K` (C0′), the further inputs C9–C16 (the quadratic
factorization of `ζ_F` (C9), and the rest, see the fields below; C8, the AKS primality test of
§2.1, is `DetPrimitives.aks` in `CostModel.lean`) and the discriminant-index
formula (C17, `discIndex`). -/
structure ClassicalInputs : Prop where
  /-- C1, Prop. 2.6(1): PNT, de la Vallée Poussin error term (de la Vallée Poussin 1899, n° 67,
  p. 63; IMPLIED (primary)). -/
  pnt : PNTWithError
  /-- C2, Prop. 2.6(1): `π(u+h) − π(u) < 2h/ln h` (Montgomery–Vaughan, Mathematika 20 (1973),
  Thm 2, (1.10); IMPLIED (primary)). -/
  brunTitchmarsh : BrunTitchmarsh
  /-- C3, Prop. 2.6(2): Pólya–Vinogradov `< √r ln r` (Pomerance, Integers 11A (2011), Art. 19,
  Thm 1, with `scripts/classical_small_cases.py` for `r ≤ 10`; IMPLIED (primary)). -/
  polyaVinogradov : PolyaVinogradov
  /-- C4, Prop. 2.6(3): Landau–Page repulsion (Davenport, MNT, Ch. 14, p. 95 eq. (9); IMPLIED
  (primary)). -/
  landauPage : LandauPage
  /-- C5, Prop. 2.6(4): multiplicative large sieve (Iwaniec–Kowalski, Thm 7.13; IMPLIED
  (primary)). -/
  largeSieve : LargeSieve
  /-- C0′: Hecke continuation of `ζ_K` to `ℂ ∖ {1}` (Hecke 1917, p. 77; IMPLIED (primary)). -/
  zetaCont : DedekindZetaContinuation
  /-- C6, Prop. 2.6(5)(i): Stark's lemma (Stark, Invent. Math. 23 (1974), Lemma 3, p. 139 and
  Lemma 8, p. 145; IMPLIED (primary)). -/
  stark : StarkLemma
  /-- C7, Prop. 2.6(5)(ii): effective Chebotarev (Lagarias–Odlyzko 1977, Thm 1.3, pp. 413–414;
  IMPLIED (primary)). -/
  chebotarev : EffectiveChebotarev
  /-- C9: `ζ_F = ζ · L(·, χ_D)` for quadratic `F` (Montgomery–Vaughan, MNT I, Ch. 9, Thm 9.13 +
  Notes §9.3; IMPLIED (secondary)). -/
  quadZeta : QuadraticZetaFactorization
  /-- C10: Dedekind–Kummer for `(ℓ, θ − s)` (Milne, ANT, Thm 3.41; IMPLIED (secondary)). -/
  dedekindKummer : DedekindKummer
  /-- C11: `ζ(β) ≠ 0` for `β ∈ (0, 1)` (NIST DLMF 25.2.3; IMPLIED (secondary)). -/
  riemannZetaNeZero : RiemannZetaNeZeroIoo
  /-- C12: `|Δ_F|^{[L:F]} ≤ |Δ_L|` (Neukirch, ANT, III (2.10); IMPLIED (primary)). -/
  absDiscrPowLe : AbsDiscrPowLe
  /-- C13: equal `ζ` implies isomorphic quadratic fields (Milne, ANT, Cor. 8.39; IMPLIED
  (secondary)). -/
  quadIsoOfDzetaEq : QuadIsoOfDzetaEq
  /-- C14: for `u` a non-square in `K`, inert iff `u` non-square mod `𝔭` (Milne, ANT, Thm 3.41;
  IMPLIED (secondary)). -/
  inertIffNonsquare : InertIffNonsquare
  /-- C15: odd valuation implies not inert (Milne, ANT, Prop. 3.53; IMPLIED (secondary)). -/
  notInertOfOddOrd : NotInertOfOddOrd
  /-- C16: `|Δ_L| ≤ |Δ_K|² |N(4h)|` (Neukirch, ANT, III (2.8), (2.10); IMPLIED (primary)). -/
  absDiscrLeOfSq : AbsDiscrLeOfSq
  /-- C17: `disc(H) = [G : H]² disc(G)` for full lattices `H ⊆ G` (Milne, ANT, (2.23),
  Rem. 2.25; IMPLIED (secondary)). -/
  discIndex : DiscIndexFormula

end IntegerFactorization
