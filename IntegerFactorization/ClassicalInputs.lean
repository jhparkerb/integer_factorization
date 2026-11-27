import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure
import IntegerFactorization.Model.Prog
import IntegerFactorization.Sec5.QuadChar
import IntegerFactorization.Sec5.FormField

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

open Real NumberField Polynomial

/-- The logarithmic integral `Li(x) = ∫_2^x dt / ln t`. -/
noncomputable def Li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / log t

/-- The primitive Dirichlet characters modulo `r` (the starred sums of the paper). -/
noncomputable def primChars (r : ℕ) : Finset (DirichletCharacter ℂ r) := by
  classical exact (Set.toFinite {χ : DirichletCharacter ℂ r | χ.IsPrimitive}).toFinset

/-- **C1** — Prop. 2.6(1): the prime number theorem with the de la Vallée Poussin error term. There
are constants `c > 0`, `C ≥ 1` with `|π(x) − Li(x)| ≤ C x exp(−c √(ln x))` for all real `x ≥ 2`.

Citation: H. Davenport, *Multiplicative Number Theory*, 3rd ed. (rev. H. L. Montgomery), GTM 74,
Springer, 2000, Ch. 18, p. 113 (chapter and page as cited in the paper; not independently
verified). Original: C.-J. de la Vallée Poussin, Mém. Couronnés Acad. Roy. Belg. 59 (1899)
(citation unverified). -/
def PNTWithError : Prop :=
  ∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ x : ℝ, 2 ≤ x →
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - Li x| ≤ C * x * exp (-c * sqrt (log x))

/-- **C2** — Prop. 2.6(1) (PDF p. 10), Brun–Titchmarsh in the Montgomery–Vaughan form: for all real
`u ≥ 1` and `h > 1`, `π(u + h) − π(u) < 2h / ln h`, with strict inequality. (`π(x) = π(⌊x⌋)` for
real `x ≥ 0`.)

Citation: H. L. Montgomery and R. C. Vaughan, "The large sieve", *Mathematika* 20 (1973),
no. 2, 119–134, Theorem 2 (journal, year and pages as in the paper's bibliography; the theorem
number was not independently verified). -/
def BrunTitchmarsh : Prop :=
  ∀ u h : ℝ, 1 ≤ u → 1 < h →
    (Nat.primeCounting ⌊u + h⌋₊ : ℝ) - Nat.primeCounting ⌊u⌋₊ < 2 * h / log h

/-- **C3** — Prop. 2.6(2), Pólya–Vinogradov: for a primitive Dirichlet character `χ` of conductor
`r > 1`, any `M₁ ∈ ℤ` and `L ≥ 1`, `‖∑_{M₁ < n ≤ M₁+L} χ(n)‖ < √r ln r` (strict).

Citation: H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical
Theory*, Cambridge Stud. Adv. Math. 97, CUP, 2007, Theorem 9.18 (a secondary source also calls
the Pólya–Vinogradov inequality Thm 9.18 of this book; the exact strict form `< √r ln r` was
not verified). See also Davenport, *Multiplicative Number Theory*, Ch. 23 (unverified). -/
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

Citation: Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Ch. 14, p. 95 (as cited in
the paper; not independently verified). Originals: E. Landau, Nachr. Ges. Wiss. Göttingen
(1918); A. Page, Proc. London Math. Soc. 39 (1935) (citation unverified). -/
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
Theorem 7.13 (as cited in the paper; one secondary source also cites Thm 7.13 for the
multiplicative large sieve, but the book itself was not checked). Original: P. X. Gallagher,
"The large sieve", *Mathematika* 14 (1967) (citation unverified). -/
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
Wiss. Göttingen (1917), 77–89 (citation unverified); J. Neukirch, *Algebraic Number Theory*,
Springer 1999, Ch. VII, §5 (unverified). Mathlib has only the Dirichlet series. D. Marcus,
*Number Fields*, Ch. 6, Theorem 42, gives only the meromorphic continuation to
`Re s > 1 − 1/[K:ℚ]` (verified in the text), which does not suffice. -/
def DedekindZetaContinuation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ Z, IsDedekindZetaCont K Z

/-- Stark's box `{Re s ≥ 1 − 1/(4 ln d_E), |Im s| ≤ 1/(4 ln d_E)}`. -/
def starkBox (E : Type) [Field E] [NumberField E] : Set ℂ :=
  {s | 1 - 1 / (4 * log |(discr E : ℝ)|) ≤ s.re ∧ |s.im| ≤ 1 / (4 * log |(discr E : ℝ)|)}

/-- **C6** — Prop. 2.6(5)(i), Stark's lemma: there is an absolute `c_St > 0` such that for every
number field `E` of degree `> 1`, `ζ_E` has at most one zero in the box `{Re s ≥ 1 − 1/(4 ln d_E),
|Im s| ≤ 1/(4 ln d_E)}`; such a zero is real and simple; and if a real zero `β₀` satisfies
`β₀ ≥ 1 − 1/(c_St [E:ℚ]! ln d_E)` then `ζ_F(β₀) = 0` for a quadratic subfield `F ⊆ E`.

Citation: H. M. Stark, "Some effective cases of the Brauer–Siegel theorem", *Invent. Math.* 23
(1974), no. 2, 135–152 (publication data verified, doi:10.1007/BF01405166). The quadratic
subfield statement is Lemma 8 there (verified via a secondary source, which gives the explicit
form `1 − 1/(8 n_k! g_k) ≤ β`); the at-most-one/real/simple statement is Lemma 3 (as cited in
the paper; unverified). -/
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

/-- **C7** — Prop. 2.6(5)(ii), effective Chebotarev (Lagarias–Odlyzko), in the two cases used:
(a) `E = K`, all prime ideals; (b) `[E : K] = 2`, the non-trivial Artin class being the inert
primes. For `x ≥ exp(10 n_E (ln d_E)²)`, the count differs from `|C|/|G| · Li(x)` by at most
`|C|/|G| · Li(x^{β₀}) + C_LO x exp(−c_LO n_E^{−1/2} √(ln x))`, where `β₀` is the possible
Stark-box zero.

Citation: J. C. Lagarias and A. M. Odlyzko, "Effective versions of the Chebotarev density
theorem", in *Algebraic Number Fields: L-functions and Galois Properties* (Proc. Sympos. Durham
1975, ed. A. Fröhlich), Academic Press, 1977, 409–464, Theorem 1.3 (bibliographic data as in the
paper; not independently verified, and secondary sources variously cite this result as Thm 1.1,
1.2 or Cor. 1.3, so the theorem number is uncertain). -/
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

/-- **C9** — for a quadratic number field `F` of discriminant `D`, `ζ_F(s) = ζ(s) L(s, χ_D)`, where
`χ_D` is a nontrivial real primitive Dirichlet character of conductor `|D|`. Used implicitly by
the paper in Lemma 5.1(3), to pass from Stark's lemma (`ζ_F(β₀) = 0`) to Landau–Page.

Citation: Neukirch, *Algebraic Number Theory*, Springer 1999, Ch. VII, §5 (the Artin/abelian
case; citation unverified); D. Marcus, *Number Fields*, Ch. 8 (class number formula via
Dirichlet characters for quadratic fields, Thm 47 there; the factorization itself is
unverified). -/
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

Citation: D. A. Marcus, *Number Fields*, Universitext, Springer, Ch. 3, Theorem 27 (verified
in the text: for `p ∤ |S/R[α]|`, `pS = ∏ Qᵢ^{eᵢ}` with `Qᵢ = (P, gᵢ(α))` and `f(Qᵢ|P) = deg gᵢ`);
J. Neukirch, *Algebraic Number Theory*, GMW 322, Springer, 1999, Ch. I, Prop. 8.3 (the
Dedekind–Kummer theorem, pp. 48–49 per a secondary citation; the number 8.3 itself was not
verified); H. Cohen, *A Course in Computational Algebraic Number Theory*, GTM 138, Thm 4.8.13
(citation unverified). The step `ℓ ∤ disc(minpoly θ) ⟹ ℓ ∤ [𝓞_K : ℤ[θ]]` is because
`disc(minpoly θ) = [𝓞_K : ℤ[θ]]² Δ_K`. -/
def DedekindKummer : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (θ : 𝓞 K), Algebra.adjoin ℚ {(θ : K)} = ⊤ →
    ∀ (ℓ s : ℕ), ℓ.Prime → ¬ (ℓ : ℤ) ∣ discTilde θ → (ℓ : ℤ) ∣ (minpoly ℤ θ).eval (s : ℤ) →
    ∃ Q : QuadData K ℓ, Q.𝔏 = Ideal.span {(ℓ : 𝓞 K), θ - (s : 𝓞 K)} ∧
      Q.π θ = (s : ZMod ℓ) ∧ (ℓ : 𝓞 K) ∉ Q.𝔏 ^ 2

/-- **C11** — the Riemann zeta function has no real zero in `(0, 1)` (indeed `ζ(β) < 0` there,
from `(1 − 2^{1−β}) ζ(β) = ∑ (−1)^{n−1} n^{−β} > 0`).

Citation: E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed. (rev.
D. R. Heath-Brown), Oxford, 1986, §2.2 (citation unverified); H. M. Edwards, *Riemann's Zeta
Function*, Academic Press, 1974, §1.8 (citation unverified). The identity `(1 − 2^{1−s}) ζ(s) =
η(s)` (alternating series) is standard (verified, e.g. Wikipedia "Dirichlet eta function"). -/
def RiemannZetaNeZeroIoo : Prop :=
  ∀ {β : ℝ}, 0 < β → β < 1 → riemannZeta (β : ℂ) ≠ 0

/-- **C12** — discriminant tower inequality: for a subfield `F ⊆ L` of a number field,
`|Δ_F|^{[L:F]} ≤ |Δ_L|` (from `Δ_L = Δ_F^{[L:F]} · N_{F/ℚ}(𝔡_{L/F})` with `N(𝔡_{L/F})` a
positive integer).

Citation: Neukirch, *Algebraic Number Theory*, Ch. III, Cor. 2.10 (citation unverified);
Marcus, *Number Fields*, Ch. 2, Exercise 23 (the relative discriminant satisfies
`disc_K(α₁β₁, …) = (disc_L(α₁, …))^m N_{L/K}(disc_M(β₁, …))`; verified in the text). The
earlier citation of Ch. 2, Exercise 11 was wrong (that exercise is about roots of modulus 1). -/
def AbsDiscrPowLe : Prop :=
  ∀ {L : Type} [Field L] [NumberField L] (F : IntermediateField ℚ L),
    |((discr F : ℤ) : ℝ)| ^ Module.finrank F L ≤ |((discr L : ℤ) : ℝ)|

/-- **C13** — a quadratic number field is determined up to isomorphism by its Dedekind zeta
function: if `ζ_{F₁} = ζ_{F₂}` (the chosen continuations `dzeta`, away from `1`) for quadratic
`F₁, F₂`, then `F₁ ≃ₐ[ℚ] F₂`. (For quadratic fields `ζ_F = ζ · L(·, χ_D)` and the real primitive
character `χ_D` determines the fundamental discriminant `D`.)

Citation: Marcus, *Number Fields*, Ch. 7, Theorem 43, Corollary 5 (a normal extension is
determined by its set of completely split primes; verified in the text, chapter number not
checked), applied to the primes split in `F₁, F₂` read off from `ζ_F = ζ L(·, χ_D)`;
Neukirch, *Algebraic Number Theory*, Ch. VII, §5 (citation unverified). -/
def QuadIsoOfDzetaEq : Prop :=
  DedekindZetaContinuation → ∀ {F₁ F₂ : Type} [Field F₁] [NumberField F₁] [Field F₂]
    [NumberField F₂], Module.finrank ℚ F₁ = 2 → Module.finrank ℚ F₂ = 2 →
    (∀ s : ℂ, s ≠ 1 → dzeta F₁ s = dzeta F₂ s) → Nonempty (F₁ ≃ₐ[ℚ] F₂)

/-- **C14** — quadratic Dedekind–Kummer, unramified case. For an odd prime `𝔭` of `𝓞_K`,
`u ∈ 𝓞_K ∖ 𝔭` and `L = K(z)`, `z² = u`, of degree `2`, `𝔭` is inert in `L` iff `u` is a
non-square modulo `𝔭`.

WARNING (to be fixed by the owner): as stated there is no hypothesis that `u` is a non-square in
`K`, so `z` may lie in `K`; then (e.g. `K = ℚ`, `L = ℚ(i)`, `u = 1`, `𝔭 = (3)`) the statement is
false. The standard theorem needs `K(z) = L`, i.e. `u` a non-square of `K`.

Citation: Marcus, *Number Fields*, Ch. 3, Theorem 27 (verified; `X² − u` irreducible mod `𝔭`
iff `u` is a non-square, and `𝓞_K[z]` has index prime to `𝔭` since `disc = 4u` is a `𝔭`-unit);
Neukirch, Ch. I, Prop. 8.3 (number unverified); Cohen, GTM 138, Thm 4.8.13 (unverified). -/
def InertIffNonsquare : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L] [Algebra K L]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal], (2 : 𝓞 K) ∉ 𝔭 → ∀ (u : 𝓞 K), u ∉ 𝔭 →
    Module.finrank K L = 2 → ∀ z : L, z ^ 2 = algebraMap K L (u : K) →
    ((𝔭.map (algebraMap (𝓞 K) (𝓞 L))).IsPrime ↔ ¬ ∃ w : 𝓞 K, w ^ 2 - u ∈ 𝔭)

/-- **C15** — an odd prime `𝔭` of `𝓞_K` and `z² = π w` in a quadratic extension `L = K(z)`, with
`π ∈ 𝔭 ∖ 𝔭²` and `w ∉ 𝔭` (so `ord_𝔭(z²)` is odd), is not inert in `L`: `X² − πw` is Eisenstein
at `𝔭`, so `𝔭 𝓞_L = 𝔓²` is ramified.

Citation: Marcus, *Number Fields*, Ch. 3, Theorem 21 (`∑ eᵢfᵢ = n`; verified), together with
the Eisenstein criterion at `𝔭` (Marcus, appendix A; Serre, *Local Fields*, Ch. I, §6, Prop. 17,
citation unverified) giving `e = 2`. The earlier citation of Marcus Thm 21 as the Eisenstein
statement itself was inaccurate: Thm 21 is the `efg` formula. -/
def NotInertOfOddOrd : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L] [Algebra K L]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal], (2 : 𝓞 K) ∉ 𝔭 → ∀ (ϖ w : 𝓞 K), ϖ ∈ 𝔭 → ϖ ∉ 𝔭 ^ 2 →
    w ∉ 𝔭 → Module.finrank K L = 2 → ∀ z : L, z ^ 2 = algebraMap K L ((ϖ * w : 𝓞 K) : K) →
    ¬ (𝔭.map (algebraMap (𝓞 K) (𝓞 L))).IsPrime

/-- **C16** — discriminant of a quadratic extension `L = K(z)`, `z² = h ∈ 𝓞_K ∖ {0}`, `h` not a
square in `K`: `|Δ_L| ≤ |Δ_K|² |N_{K/ℚ}(4h)|`. (The relative discriminant ideal `𝔡_{L/K}`
divides `disc(X² − h) = 4h`, and `Δ_L = Δ_K² · N_{K/ℚ}(𝔡_{L/K})`.)

Citation: Neukirch, *Algebraic Number Theory*, Ch. III, (2.9), (2.10) and Ch. I (2.12)
(citation unverified); Marcus, *Number Fields*, Ch. 2, Exercise 23 (tower formula for relative
discriminants; verified in the text). -/
def AbsDiscrLeOfSq : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L] [Algebra K L]
    (h : 𝓞 K), h ≠ 0 → Module.finrank K L = 2 → (¬ ∃ w : K, w ^ 2 = (h : K)) →
    ∀ z : L, z ^ 2 = algebraMap K L (h : K) →
    |((discr L : ℤ) : ℝ)| ≤
      |((discr K : ℤ) : ℝ)| ^ 2 * |((Algebra.norm ℤ ((4 : 𝓞 K) * h) : ℤ) : ℝ)|

/-- **C17** — `|A/γA| = |N(γ)|` in an order, in the form used in Lemma 5.1(3): for a form
`f` with `F.Hyp`, coprime `(a, b)` and a prime `p ∤ c_d` dividing `f(a, b)` such that
`𝔭₀ = (p, θ − s₀)` is maximal in `A = ℤ[θ]`, the length of `A_{𝔭₀}/γ(a,b)` is `v_p(f(a, b))`.

Citation: Marcus, *Number Fields*, Ch. 2, Exercise 27(c) (verified in the text: for free
abelian groups `H ⊆ G` of rank `n`, `disc(H) = |G/H|² disc(G)`), applied to `H = γA ⊆ G = A`
where `disc(γA) = N_{K/ℚ}(γ)² disc(A)`, gives `|A/γA| = |N(γ)|`; the length at `𝔭₀` is then
the `p`-part (`A/γA` has `p`-part supported at the primes over `p`). The step from this to
`v_p(f(a, b))` is not a textbook citation. -/
def LenPOf : Prop :=
  ∀ (F : FormField), F.Hyp → ∀ (a b : ℤ), Int.gcd a b = 1 → ∀ {p : ℕ}, p.Prime →
    ¬ (p : ℤ) ∣ F.cd → (p : ℤ) ∣ F.fab a b → ∀ (h₀ : (F.pOf p a b).IsMaximal),
    lenAt (F.pOf p a b) h₀.isPrime (F.γ a b) = padicValInt p (F.fab a b)

/-- **C18** — Hadamard bound on the discriminant: `|Δ̃| = c_d^{(d−1)(d−2)} |disc f(X,1)|
≤ d^{3d} (2M)^{d²}` when all `|cᵢ| ≤ 2M`.

Citation: Hadamard's inequality applied to the Sylvester matrix of `f` and `f′`; no precise
reference verified (citation unverified). -/
def DiscTildeAbsLe : Prop :=
  ∀ (F : FormField), F.Hyp → ∀ (M : ℕ), 1 ≤ M → (∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ)) →
    |(discTilde F.θ : ℝ)| ≤ (F.d : ℝ) ^ (3 * F.d) * (2 * (M : ℝ)) ^ (F.d ^ 2)

/-- **C19** — Lagrange interpolation coefficient bound (Lemma 5.2): the reduced `β` with
`β(θ) = y`, `y² = f̃′(θ)² ∏ γ(a_ν, b_ν)`, has `|b_j| ≤ 2^{B_bit}`.

Citation: elementary (Lagrange interpolation `β = ∑_s β(θ_s) f̃′(θ_s)⁻¹ ∏_{t ≠ s} (X − θ_t)`
with Cauchy-type root bounds); no textbook reference (citation unverified). -/
def CoeffBoundReduced : Prop :=
  ∀ (F : FormField), F.Hyp → ∀ (N M : ℕ), 1 ≤ M → (∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ)) →
    ∀ (Mfac : ℕ) (ab : Fin Mfac → ℤ × ℤ),
    (∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧ (ab ν).2 ≤ N ∧
      Int.gcd (ab ν).1 (ab ν).2 = 1) →
    ∀ (y : F.K), y ^ 2 = ((aeval F.θ (derivative F.ftil) : 𝓞 F.K) : F.K) ^ 2 *
      ∏ ν, F.γK (ab ν).1 (ab ν).2 →
    ∀ (β : ℤ[X]), β.degree < F.d → y = ((aeval F.θ β : 𝓞 F.K) : F.K) →
    ∀ j, |β.coeff j| ≤ 2 ^ FormField.Bbit F.d M N Mfac

/-- All classical inputs used by the paper: Proposition 2.6 (C1–C7), the continuation of
`ζ_K` (C0′) and the quadratic factorization of `ζ_F` (C9) that it uses implicitly, and the AKS
primality test of §2.1 (C8). -/
structure ClassicalInputs : Prop where
  /-- C1, Prop. 2.6(1): PNT, de la Vallée Poussin error term (Davenport, MNT, Ch. 18). -/
  pnt : PNTWithError
  /-- C2, Prop. 2.6(1): `π(u+h) − π(u) < 2h/ln h` (Montgomery–Vaughan,
  Mathematika 20 (1973), 119–134, Thm 2). -/
  brunTitchmarsh : BrunTitchmarsh
  /-- C3, Prop. 2.6(2): Pólya–Vinogradov `< √r ln r` (Montgomery–Vaughan, MNT I,
  Thm 9.18). -/
  polyaVinogradov : PolyaVinogradov
  /-- C4, Prop. 2.6(3): Landau–Page repulsion (Davenport, MNT, Ch. 14). -/
  landauPage : LandauPage
  /-- C5, Prop. 2.6(4): multiplicative large sieve (Iwaniec–Kowalski, Thm 7.13). -/
  largeSieve : LargeSieve
  /-- C0′: Hecke continuation of `ζ_K` to `ℂ ∖ {1}` (Hecke 1917, unverified). -/
  zetaCont : DedekindZetaContinuation
  /-- C6, Prop. 2.6(5)(i): Stark's lemma (Stark, Invent. Math. 23 (1974), 135–152,
  Lemmas 3, 8). -/
  stark : StarkLemma
  /-- C7, Prop. 2.6(5)(ii): effective Chebotarev (Lagarias–Odlyzko 1977, 409–464,
  Thm 1.3, number unverified). -/
  chebotarev : EffectiveChebotarev
  /-- C8: AKS primality test as a TM (Agrawal–Kayal–Saxena, Ann. of Math. 160 (2004),
  781–793, Thm 5.1, Lemma 4.3). -/
  aks : ∃ M : KTM, AKSMachineSpec M
  /-- C9: `ζ_F = ζ · L(·, χ_D)` for quadratic `F` (Neukirch, ANT, Ch. VII; unverified). -/
  quadZeta : QuadraticZetaFactorization
  /-- C10: Dedekind–Kummer for `(ℓ, θ − s)` (Marcus, Ch. 3, Thm 27; Neukirch I.8.3). -/
  dedekindKummer : DedekindKummer
  /-- C11: `ζ(β) ≠ 0` for `β ∈ (0, 1)` (Titchmarsh §2.2, unverified). -/
  riemannZetaNeZero : RiemannZetaNeZeroIoo
  /-- C12: `|Δ_F|^{[L:F]} ≤ |Δ_L|` (Marcus Ch. 2, Ex. 23; Neukirch III.2.10). -/
  absDiscrPowLe : AbsDiscrPowLe
  /-- C13: equal `ζ` implies isomorphic quadratic fields (Marcus Thm 43, Cor. 5). -/
  quadIsoOfDzetaEq : QuadIsoOfDzetaEq
  /-- C14: inert iff non-square mod `𝔭` (Marcus Ch. 3, Thm 27); see the WARNING on
  `InertIffNonsquare`. -/
  inertIffNonsquare : InertIffNonsquare
  /-- C15: odd valuation implies not inert (Marcus Ch. 3, Thm 21 + Eisenstein). -/
  notInertOfOddOrd : NotInertOfOddOrd
  /-- C16: `|Δ_L| ≤ |Δ_K|² |N(4h)|` (Marcus Ch. 2, Ex. 23; Neukirch III.2.9–2.10). -/
  absDiscrLeOfSq : AbsDiscrLeOfSq
  /-- C17: `|A/γA| = |N(γ)|` in an order (Marcus Ch. 2, Ex. 27(c)). -/
  lenPOf : LenPOf
  /-- C18: Hadamard bound on `Δ̃` (citation unverified). -/
  discTildeAbsLe : DiscTildeAbsLe
  /-- C19: Lagrange interpolation coefficient bound (citation unverified). -/
  coeffBoundReduced : CoeffBoundReduced

end IntegerFactorization
