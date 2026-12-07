# Classical inputs: each field checked against its source

This file records, for each of the 17 fields of `ClassicalInputs`
(`IntegerFactorization/ClassicalInputs.lean`), the source that was read, a short verbatim quote,
the comparison with the Lean statement, the derivation where the two forms differ, and a verdict.

Verdicts:
- `IMPLIED (primary)`: the original source was read and implies the Lean field.
- `IMPLIED (secondary: …)`: a secondary source was read. Accepted only for C0′ and C9–C17.
- `TAKEN ON FAITH`: no legal copy of a suitable source was reached, so the field is kept as
  its citation states it. No field now has this verdict.
- `MISMATCH`: the Lean field says more than the source. No field has this verdict.

Every field had the same five comparison checks:
- (a) every hypothesis of the source is present in Lean or implied by Lean's hypotheses;
- (b) each explicit constant in Lean is no stronger than the source's;
- (c) quantifier order: constants are existential only where the source's are absolute;
- (d) normalization;
- (e) strict versus non-strict inequalities.

"Lean" below means the `Prop` as it stands in `ClassicalInputs.lean`, re-read from the code.
Each field's docstring there gives the same locator, word for word, after `Citation:`, and the
verdict after `Verdict:`.

Sources were obtained only from publisher open access, author pages, GDZ (Göttinger
Digitalisierungszentrum), the Internet Archive public-domain scans, Numdam and arXiv. Springer, AMS,
Wiley and CUP pages were behind bot challenges or paywalls and were not used.

## Summary

| # | Field | Source read | Verdict |
|---|---|---|---|
| C1 | `pnt` | de la Vallée Poussin 1899, §67, p. 63 | IMPLIED (primary) |
| C2 | `brunTitchmarsh` | Montgomery–Vaughan 1973, Thm 2, (1.10), p. 121 | IMPLIED (primary) |
| C3 | `polyaVinogradov` | Pomerance 2011, Thm 1, p. 3, plus the computation for 3 ≤ r ≤ 10 | IMPLIED (primary) |
| C4 | `landauPage` | Davenport MNT 3rd ed., Ch. 14, p. 95 eq. (9) (Pitt, phys.) | IMPLIED (primary) |
| C5 | `largeSieve` | Iwaniec–Kowalski Thm 7.13, p. 179 eq. (7.31) (Pitt, phys.) | IMPLIED (primary) |
| C0′ | `zetaCont` | Hecke 1917, p. 77 | IMPLIED (primary) |
| C6 | `stark` | Stark 1974, Lemma 3, p. 139 and Lemma 8, p. 145 | IMPLIED (primary) |
| C7 | `chebotarev` | Lagarias–Odlyzko 1977, Thm 1.3, pp. 413–414 (orig., Fröhlich vol.) | IMPLIED (primary) |
| C9 | `quadZeta` | Montgomery–Vaughan MNT I, Ch. 9 (Thm 9.13 + Notes §9.3) | IMPLIED (secondary: Montgomery–Vaughan) |
| C10 | `dedekindKummer` | Milne, ANT v3.08, Thm 3.41, Rem. 3.42–3.43, Rem. 2.25 | IMPLIED (secondary: Milne ANT) |
| C11 | `riemannZetaNeZero` | NIST DLMF 25.2.3 (eta–zeta identity), plus a derivation | IMPLIED (secondary: NIST DLMF 25.2.3) |
| C12 | `absDiscrPowLe` | Neukirch ANT, III Cor. (2.10), p. 202 (Pitt, phys.) | IMPLIED (primary) |
| C13 | `quadIsoOfDzetaEq` | Milne, ANT v3.08, Cor. 8.39, Thm 8.38, Thm 3.34 | IMPLIED (secondary: Milne ANT) |
| C14 | `inertIffNonsquare` | Milne, ANT v3.08, Thm 3.41, Rem. 3.43 | IMPLIED (secondary: Milne ANT) |
| C15 | `notInertOfOddOrd` | Milne, ANT v3.08, Prop. 3.53 | IMPLIED (secondary: Milne ANT) |
| C16 | `absDiscrLeOfSq` | Neukirch ANT, III (2.8),(2.10), pp. 201–202 (Pitt, phys.) | IMPLIED (primary) |
| C17 | `discIndex` | Milne, ANT v3.08, (2.23), Prop. 2.24, Rem. 2.25 and p. 31 | IMPLIED (secondary: Milne ANT) |

Numeric small-case checks of C2, C3 and C5 are in `scripts/classical_small_cases.py` (see the
"Numeric checks" section). Lean-side normalization checks are in the "Lean-side normalization"
section.

---

## C1 `pnt` (`PNTWithError`)

- **Locator.** Ch.-J. de la Vallée Poussin, "Sur la fonction ζ(s) de Riemann et le nombre des
  nombres premiers inférieurs à une limite donnée", *Mém. couronnés et autres mém. publ. par l'Acad.
  roy. des sci., des lettres et des beaux-arts de Belgique*, coll. in-8°, t. 59 (1899–1900), end of
  n° 67, p. 63.
  - The copy read is the public-domain scan at archive.org, item `memoirescouronnesetautrinoc59`,
    PDF page 73.
  - The paper's own citation, Davenport, *Multiplicative Number Theory*, 3rd ed., Ch. 18, p. 113,
    was not accessed.
- **Source statement** (p. 63): "Si l'on désigne par F (x) la fonction qui exprime combien il y a
  de nombres premiers < x, F (x) aura pour valeur asymptotique Li (x) quand x tendra vers
  l'infini. De plus, la différence entre ces deux fonctions ne pourra pas être d'un ordre de
  grandeur supérieur à celui de la fonction (x / lx) √(ρ lx) e^{−√(ρ lx)}, où ρ = 0,03282."
  Li is defined on p. 60 as the principal value lim_{ε→0}(∫₀^{1−ε} + ∫_{1+ε}^x) dt/lt.
- **Lean statement.** There exist `c > 0` and `C ≥ 1` such that for every real `x ≥ 2`,
  `|π(⌊x⌋) − Li x| ≤ C x exp(−c √(ln x))`, where `Li x = ∫₂ˣ dt/ln t`.
- **Comparison.**
  - (a) The source has no hypotheses.
  - (b) The constants are existential in Lean and absolute in the source.
  - (c) The quantifier order matches.
  - (d) There are four normalization differences:
    - the source's `Li` is the principal value from 0, while Lean's starts at 2;
    - the source counts primes `< x`, while Lean counts primes `≤ ⌊x⌋`;
    - the source's bound is an order-of-magnitude bound as `x → ∞`, while Lean's holds for every `x ≥ 2`;
    - the error shapes differ.
  - (e) Both are non-strict.
- **Derivation.**
  1. `(x/ln x)√(ρ ln x) e^{−√(ρ ln x)} = √ρ · x (ln x)^{−1/2} e^{−√ρ √(ln x)} ≤ x e^{−√ρ √(ln x)}`
     for `x ≥ e`. So for `x ≥ x₀`, `|F(x) − li(x)| ≤ A x e^{−c√(ln x)}` with `c = √ρ`.
  2. `li(x) − Li(x) = li(2)`, a constant. Also `|π(⌊x⌋) − F(x)| ≤ 1`.
  3. `g(x) = x e^{−c√(ln x)}` is continuous and positive on `[2, ∞)` and tends to ∞, so it has
     a positive minimum `m` there. The constants `li(2) + 1` and the bounded quantity
     `|π(⌊x⌋) − Li x|` on `[2, x₀]` are therefore each at most `(const/m)·g(x)`.
  4. Enlarging `C` absorbs everything, and `C ≥ 1` is free.
- **Verdict.** IMPLIED (primary).

## C2 `brunTitchmarsh` (`BrunTitchmarsh`)

- **Locator.** H. L. Montgomery and R. C. Vaughan, "The large sieve", *Mathematika* 20 (1973),
  119–134, Theorem 2, inequality (1.10), p. 121.
  - `π(x, k, l)` is defined on p. 120.
  - The copy read is the author-hosted PDF at
    personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf
    (doi:10.1112/S0025579300004708).
- **Source statement** (p. 121): "THEOREM 2. Let x and y be positive real numbers, and let k and
  l be relatively prime positive integers. Then π(x + y, k, l) − π(x, k, l) < 2y / (φ(k) log
  (y/k)) (1.10) provided only that y > k." On p. 120: "Let π(x, k, l) be the number of primes
  p ⩽ x with p ≡ l (mod k)."
- **Lean statement.** For all real `u ≥ 1` and `h > 1`, `π(⌊u + h⌋) − π(⌊u⌋) < 2h / ln h`.
- **Comparison.**
  - (a) Take `k = l = 1` (coprime, `φ(1) = 1`). The source needs `x > 0` and `y > 1`, and Lean
    has `u ≥ 1` and `h > 1`.
  - (b) The constant is 2 in both.
  - (c) The statement is universal, with no constants.
  - (d) `π(x, 1, 1)` counts all primes `≤ x`, which equals `π(⌊x⌋)` for real `x`. The log is
    the natural log.
  - (e) Both are strict. Note that the "particular case" (1.12) on the same page is printed with
    `⩽`, so only (1.10) gives Lean's strict `<`.
- **Derivation.** (1.10) with `k = l = 1`, `x = u`, `y = h`.
- **Verdict.** IMPLIED (primary). The theorem number "Theorem 2" in the paper and the docstring
  is correct.

## C3 `polyaVinogradov` (`PolyaVinogradov`)

- **Locator.** C. Pomerance, "Remarks on the Pólya–Vinogradov inequality", *Integers* 11A (2011),
  Article 19 (Proceedings of the Integers Conference 2009), doi:10.1515/integ.2011.039, Theorem 1,
  p. 3.
  - The copy read is integers-ejcnt.org/a16int2009/a16int2009.pdf. Crossref gives
    doi:10.1515/integ.2011.039 as *Integers* vol. 11, issue 4 (de Gruyter print), with no page
    numbers.
  - The paper's own citation, Montgomery–Vaughan, *Multiplicative Number Theory I*, Thm 9.18, was
    not accessed.
  - Davenport Ch. 23 was not accessed.
- **Source statement** (p. 1): "S(χ) = max_{M,N} |∑_{a=M}^{N} χ(a)|". On p. 3: "Theorem 1. For χ
  a primitive character to the modulus q > 1, we have S(χ) ≤ (2/π²) q^{1/2} log q + (4/π²)
  q^{1/2} log log q + (3/2) q^{1/2}, χ even; (1/(2π)) q^{1/2} log q + (1/π) q^{1/2} log log q +
  q^{1/2}, χ odd."
- **Lean statement.** For every `r > 1`, every primitive `χ` mod `r` (that is, conductor `r`),
  every `M₁ ∈ ℤ` and every `L ≥ 1`, `‖∑_{M₁<n≤M₁+L} χ(n)‖ < √r ln r`.
- **Comparison.**
  - (a) Primitive with `q > 1` matches.
  - (b) Lean's constant 1 is weaker than Pomerance's bound once `q ≥ 11`. For `q ≤ 10` it is
    not implied by Theorem 1 alone, so the small cases are checked by computation (see the
    derivation).
  - (c) The statement is universal.
  - (d) Lean's intervals `(M₁, M₁+L]` are integer intervals `[M₁+1, M₁+L]`, which are covered by
    Pomerance's max over `M, N`. The log is the natural log.
  - (e) Pomerance gives `≤`, while Lean needs `<`. The derivation closes this gap.
- **Derivation.** Write `f_e(q) = (2/π²)ln q + (4/π²)ln ln q + 3/2` and
  `f_o(q) = (1/2π)ln q + (1/π)ln ln q + 1`.
  1. Theorem 1 gives `S(χ) ≤ √q f(q)`. So `S(χ) < √q ln q` whenever `f(q) < ln q`.
  2. The difference `ln q − f_e(q)` has derivative `((1 − 2/π²) − (4/π²)/ln q)/q`, which is
     positive for `q ≥ 2`. Its value is −0.0020 at `q = 10` and +0.0575 at `q = 11`.
  3. The difference `ln q − f_o(q)` is increasing for `q ≥ 2`. Its value is −0.106 at `q = 3`
     and +0.062 at `q = 4`.
  4. Hence Theorem 1 implies Lean's strict inequality for all `q ≥ 11`.
  5. For `3 ≤ q ≤ 10`, every primitive character was checked exhaustively by
     `scripts/classical_small_cases.py`. The check covers `3 ≤ r ≤ 300`, and its smallest
     margin is `√3 ln 3 − 1 = 0.903` at `r = 3`. No primitive character mod 2 exists.
- **Verdict.** IMPLIED (primary). The source is Pomerance Thm 1 together with the computation
  for `3 ≤ r ≤ 10`.

## C4 `landauPage` (`LandauPage`)

- **Locator.** H. Davenport, *Multiplicative Number Theory*, 3rd ed. (rev. H. L. Montgomery), GTM
  74, Springer, 2000, Ch. 14, p. 95, eq. (9) (due to A. Page, Proc. London Math. Soc. (2) 39
  (1935)); the repulsion inequality (7) it follows from is on p. 93.
  - Read against the physical copy at the University of Pittsburgh (Bevier Engineering Library),
    3 Dec 2026 (first printing, ISBN 0-387-95097-4). p. 96 notes that every constant in the
    chapter is effective.
  - E. Landau, "Über die Klassenzahl imaginär-quadratischer Zahlkörper", Nachr. Ges. Wiss.
    Göttingen 1918, 285–295 (GDZ PPN252457811_1918, LOG_0026) was also opened, but it treats only
    imaginary-quadratic discriminants (p. 286: "wo χ(n) der Charakter (−k/n) mod. k ist"), so it
    is not the source used here.
- **Source statement** (p. 95, eq. (9)): for `z ≥ 3`, with `c₂₀` a suitable positive constant,
  there is at most one real primitive `χ` to a modulus `q ≤ z` for which `L(s, χ)` has a real zero
  `β` with `β > 1 − c₂₀/log z`. Eq. (7) (p. 93): distinct real primitive `χ₁, χ₂` of moduli
  `q₁, q₂` with real zeros `β₁, β₂` satisfy `min(β₁, β₂) < 1 − c₁₅/log(q₁q₂)`; eq. (9) follows
  from it with `c₂₀ = c₁₅/2`.
- **Lean statement.** There is `c ∈ (0, 1/4)` such that for every real `Z ≥ 3` the following
  holds. Let `χ₁` mod `r₁` and `χ₂` mod `r₂` be primitive with `χᵢ² = 1` and `rᵢ ≤ Z`. If each
  `L(s, χᵢ)` (Mathlib's `LFunction`) has a real zero `β ∈ [1 − c/ln Z, 1)`, then `r₁ = r₂` and
  `χ₁ = χ₂`.
- **Comparison.**
  - (a) Real primitive characters of modulus `≤ z` in both (`χ² = 1` is "real"). Lean also admits
    the trivial character mod 1, which is primitive in Mathlib (checked in Lean, see below) and
    whose `LFunction` is `riemannZeta`; it never meets the hypothesis (derivation, step 2).
  - (b) Lean's `c` and the source's `c₂₀` are each a single positive constant.
  - (c) `c` is existential in Lean and absolute in the source; existential is weaker.
  - (d) The conductor is Mathlib's `conductor`, and the log is the natural log.
  - (e) The source has strict `β > 1 − c₂₀/log z`; Lean has non-strict `β ≥ 1 − c/ln Z`. The
    derivation closes this gap.
- **Derivation.**
  1. Take `c = min(c₂₀, 1/4)/2` (any `c` with `0 < c < min(c₂₀, 1/4)` works), so `0 < c < c₂₀` and
     `c < 1/4`. Then `β ≥ 1 − c/ln Z` implies `β > 1 − c₂₀/ln Z` (as `c < c₂₀`), so both characters
     meet eq. (9)'s hypothesis and eq. (9) gives at most one of them, i.e. `r₁ = r₂`, `χ₁ = χ₂`.
  2. The trivial character mod 1 never satisfies the hypothesis. A zero would be
     `β ≥ 1 − (1/4)/ln 3 > 0.77` with `ζ(β) = 0`, which contradicts C11, so admitting it adds no
     second qualifying character.
- **Verdict.** IMPLIED (primary).

## C5 `largeSieve` (`LargeSieve`)

- **Locator.** H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloq. Publ. 53, 2004,
  Theorem 7.13, p. 179, eq. (7.31).
  - Read against the physical copy at the University of Pittsburgh (Bevier Engineering Library),
    3 Dec 2026 (first printing, ISBN 0-8218-3633-1). The proof uses Theorem 7.11 (the additive
    large sieve, ≈ p. 177); p. 180 eq. (7.32) gives a stronger `r, s` form.
  - Earlier, Montgomery–Vaughan 1973 (the PDF of C2) was read: its Theorem 1, (1.4), p. 119,
    gives only the additive constant `N + δ⁻¹`, which yields the weaker `L + Q²`. The
    Iwaniec–Kowalski source supersedes it.
- **Source statement** (p. 179, eq. (7.31)): for complex `a_n` with `M < n ≤ M + N` (`N` a
  positive integer), `∑_{q≤Q} (q/φ(q)) ∑*_{χ mod q} |∑_{M<n≤M+N} a_n χ(n)|² ≤ (Q² + N − 1) ‖a‖²`,
  the starred sum running over primitive characters. The remark on p. 179 notes that the
  inequality fails without the primitive restriction.
- **Lean statement.** For all `Q, L ≥ 1`, `M₁ ∈ ℤ` and `a : ℤ → ℂ`:
  `∑_{r=1}^{Q} (r/φ(r)) ∑_{χ primitive mod r} ‖∑_{M₁<n≤M₁+L} a_n χ(n)‖² ≤ (L − 1 + Q²) ∑ ‖a_n‖²`.
  The sum includes `r = 1` with the trivial character.
- **Comparison.**
  - (a) The source's hypotheses — complex `a_n` on `M < n ≤ M + N`, `N ≥ 1` — are Lean's `L ≥ 1`
    and `Q ≥ 1`.
  - (b) Lean's constant `L − 1 + Q²` is exactly eq. (7.31)'s `Q² + N − 1`.
  - (c) The statement is universal.
  - (d) The weight is `q/φ(q)`, the starred sum is over primitive characters including the
    trivial character mod 1 (`q = 1`), and the interval is `(M₁, M₁+L] = (M, M+N]`.
  - (e) Both are non-strict.
- **No derivation needed.** Eq. (7.31) is this field verbatim. (The consumer
  `stepG_LS` (`Sec3/HybridLargeSieve.lean`) needs the exact `L − 1` to get `2δX + Q²`, as the
  paper does on PDF p. 16; the weaker `L + Q²` of MV 1973 does not suffice there.)
- **Numeric check.** `scripts/classical_small_cases.py` checked 14040 cases (Q ≤ 10, L ≤ 40,
  M₁ ∈ {−7, 0, 5}, random and character-aligned aₙ). The smallest relative margin is 0
  (equality at Q = L = 1), and none is negative.
- **Verdict.** IMPLIED (primary). Eq. (7.31) gives the exact constant `Q² + N − 1`, the `q/φ(q)`
  weight and the primitive restriction. The numeric check above independently finds no case that
  violates `L − 1 + Q²`.

## C0′ `zetaCont` (`DedekindZetaContinuation`)

- **Locator.** E. Hecke, "Über die Zetafunktion beliebiger algebraischer Zahlkörper", Nachr. Ges.
  Wiss. Göttingen, Math.-Phys. Kl. 1917, 77–89, p. 77.
  - The copy read is GDZ PPN252457811_1917, LOG_0010, scan page 83.
- **Source statement** (p. 77): "Ist k ein beliebiger algebraischer Zahlkörper und ζ_k(s) die zu k
  gehörige Dirichlet-Dedekindsche Zetafunktion, so ist (s−1)ζ_k(s) eine ganze transzendente
  Funktion von s und genügt einer Funktionalgleichung, ähnlich der bekannten für die
  Riemannsche Funktion ζ(s) gültigen."
- **Lean statement.** For every number field `K` there is `Z : ℂ → ℂ`, differentiable on
  `ℂ ∖ {1}`, with `Z s = dedekindZeta K s` for `Re s > 1`.
- **Comparison.**
  - (a) The source covers every number field.
  - (b) and (c) There are no constants.
  - (d) Mathlib's `dedekindZeta K s` is `LSeries (n ↦ #{I : absNorm I = n}) s`
    (`Mathlib/NumberTheory/NumberField/DedekindZeta.lean`). This is ζ_k for `Re s > 1`.
  - (e) Not applicable.
- **Derivation.** Take `Z(s) = E(s)/(s−1)`, where `E` is Hecke's entire function `(s−1)ζ_k(s)`.
  `Z` is holomorphic on `ℂ ∖ {1}`. The continuation is unique because `ℂ ∖ {1}` is connected,
  so `dzeta K` is this function.
- **Verdict.** IMPLIED (primary).

## C6 `stark` (`StarkLemma`)

- **Locator.** H. M. Stark, "Some effective cases of the Brauer–Siegel theorem", *Invent. Math.* 23
  (1974), 135–152, Lemma 3, p. 139 and Lemma 8, p. 145.
  - The copy read is the GDZ scan PPN356556735_0023, LOG_0016, scan pages 145 and 151.
- **Source statement** (p. 145): "Lemma 8. Let k be a field of degree n > 1 and let c₁(n) = 4 if
  k/Q is normal, c₁(n) = 4n! otherwise. Suppose there is a real β in the range
  1 − [c₁(n) log |D_k|]⁻¹ ≦ β < 1 such that ζ_k(β) = 0. Then there is a quadratic field F
  contained in k such that ζ_F(β) = 0 also." On p. 139, Lemma 3: "Also if M ≠ Q, ζ_M(s) has at
  most one zero in the region S given by all s with σ ≧ 1 − (4 log |D_M|)⁻¹,
  |t| ≦ (4 log |D_M|)⁻¹; if such a zero exists, it is real and simple."
- **Lean statement.** There is `c > 0` such that for every number field `E` with `[E:ℚ] > 1`:
  - (i) any two zeros `s₁, s₂ ≠ 1` of `dzeta E` in `starkBox E` are equal;
  - (ii) a zero `s ≠ 1` of `dzeta E` in `starkBox E` has `Im s = 0` and `deriv (dzeta E) s ≠ 0`;
  - (iii) if `β < 1` is real, `β ∈ starkBox E`, `dzeta E β = 0` and
    `β ≥ 1 − 1/(c · n_E! · ln |d_E|)`, then some intermediate field `F` with `[F:ℚ] = 2` has
    `dzeta F β = 0`.
- **Comparison.**
  - (a) Degree > 1 is present (Lemma 3's `M ≠ Q`, Lemma 8's `n > 1`). In (iii) the box hypothesis
    is extra, which only weakens Lean.
  - (b) (i) and (ii) are Lemma 3 with its own region: `σ ≥ 1 − (4 log |D_M|)⁻¹` and
    `|t| ≤ (4 log |D_M|)⁻¹` is `starkBox`. "Real and simple" is `Im s = 0` and a nonzero
    derivative (a zero of an analytic function is simple exactly when the derivative does not
    vanish there; `dzeta E` is differentiable off `1`, C0′). For (iii) take `c = 4`. Then
    `c₁(n) ≤ 4 n!` in both cases, and `ln |d_E| > 0` because `|d_E| ≥ 3` (Mathlib
    `abs_discr_gt_two`). So `1 − 1/(4 n! ln d) ≥ 1 − 1/(c₁(n) ln d)`.
  - (c) The constant is existential in Lean and absolute in the source.
  - (d) The log is the natural log and `D_k` is used in absolute value. `dzeta` is the
    continuation (C0′). Its value at the pole `s = 1` is unconstrained, so (i) and (ii) range
    over `s ≠ 1`; Lemma 3 speaks of zeros, and `1` is not one.
  - (e) Both are non-strict (`≦ β`).
- **Derivation.** As in (b).
- **Verdict.** IMPLIED (primary). The locators "Lemma 3, p. 139" and "Lemma 8, p. 145" in the
  docstring are correct.

## C7 `chebotarev` (`EffectiveChebotarev`)

- **Locator.** J. C. Lagarias and A. M. Odlyzko, "Effective versions of the Chebotarev density
  theorem", in *Algebraic Number Fields* (Proc. Sympos. Durham 1975, ed. A. Fröhlich), Academic
  Press, 1977, 409–464. The unconditional bound for `π_C` is Theorem 1.3 (pp. 413–414).
  - The original was read: the Fröhlich volume (Academic Press 1977), pp. 409–416 — the article's
    statement pages, from a scan of the printed volume (Internet Archive). Theorem 1.3 is on
    pp. 413–414; the `π_C` definition is on p. 409 and `Li(x) = ∫₂ˣ dt/log t` on p. 410.
- **Secondary statements** (seen earlier; the original has now been read, so these are only
  corroboration).
  - J.-P. Serre, "Quelques applications du théorème de densité de Chebotarev", Publ. Math. IHÉS
    54 (1981), Théorème 2, p. 132 (Numdam). It gives
    `|π_C(x) − (|C|/|G|)Li(x)| ≤ (|C|/|G|)Li(x^β) + c₁|C̃| x exp(−c₂ n_E^{−1/2} log^{1/2} x)`
    "pour tout x ⩾ 2 tel que log x ⩾ c₃ n_E log² d_E", with "Li(x) = ∫₂^x dt/log t". It also
    says "Le cas traité dans [23] est celui où C est une classe de conjugaison".
  - Pierce, Turnage-Butterbaugh and Wood, arXiv:1709.09637, Theorem B, cite "[LO75, Corollary
    1.3]". They state the threshold as "For all x ≥ exp(10 n_L (log D_L)²)", with coefficient
    |C|/|G| on Li(x^{β₀}) and `C₁ x exp(−C₂ n_L^{−1/2} (log x)^{1/2})`.
  - Das, Kadiri and Ng, arXiv:2508.09480, p. 2, cite the π_C bound as "[33, Theorem 1.3]".
  - Settled against the original: it is Theorem 1.3 (pp. 413–414), and the threshold constant is
    LO's explicit `10` (eq. 1.6, p. 414). Serre's unnamed `c₃` is Serre's restatement.
- **Lean statement.** There are `c > 0` and `C ≥ 1` such that for every Galois `E/K` of
  number fields with `n_E > 1`, every conjugacy class `C ⊆ G = Gal(E/K)` and every
  `x ≥ exp(10 n_E (ln d_E)²)`:
  `|π_C(x) − (|C|/|G|) Li x| ≤ (|C|/|G|) exceptionalTerm E x + C x exp(−c n_E^{−1/2} √(ln x))`,
  where `π_C(x)` counts the nonzero primes `𝔭` of `𝓞_K` with `N𝔭 ≤ x` and `ArtinSymbolEq K E 𝔭 C`:
  `𝔭` unramified in `𝓞_E` (Mathlib's `Algebra.IsUnramifiedIn`) and, at some prime `𝔓 ∣ 𝔭`, some
  `σ ∈ C` with `σ x ≡ x^{N𝔭} mod 𝔓` on `𝓞_E` (Mathlib's `IsArithFrobAt`).
- **Comparison** (prepared, and to be finished against LO).
  - (a) The hypotheses are the paper's: `E/K` finite Galois, `n_E > 1`, `C` a conjugacy class,
    the threshold `exp(10 n_E (ln d_E)²)`.
  - (b) The count is the paper's `π_C(x, E/K)`. `ArtinSymbolEq` is the Artin symbol: the
    Frobenius at a prime over an unramified `𝔭` is unique and the Frobenii over `𝔭` are
    conjugate, so each unramified prime has exactly one symbol (`exists_artinSymbolEq`,
    `ArtinSymbolEq.unique`, Sec5/ChebCases.lean). The zero ideal is not counted.
  - (c) The field is for one conjugacy class, as in the paper and in Serre's "le cas traité
    dans [23] est celui où C est une classe de conjugaison". A conjugation-stable union of `k`
    classes would multiply the error term by `k` (Serre's `|C̃|`), so stating it for unions would
    say more than the source.
  - (d) The coefficient on the exceptional term is `|C|/|G|`, as in both secondaries. Lean
    requires the explicit threshold constant 10. Confirmed in the original: eq. (1.6) (p. 414)
    writes the `10`, so Lean (and Prop 2.6(5)(ii)) do not say more than the source — no
    `DEVIATIONS.md` finding.
  - (e) The constants are existential.
  - (f) `Li = ∫₂ˣ` as in Serre. `exceptionalTerm` is a sup over all real Stark-box zeros, which
    is ≥ the single β₀ term, so the Lean bound is no stronger.
  - (g) The inequality is non-strict.
- **Use.** Lemma 5.1(3) applies it to `K_ι/K_ι` and to quadratic `L_{[x]}/K_ι`. The two cases
  are derived in `EffectiveChebotarev.trivial_and_quadratic` (Sec5/ChebCases.lean): for `E = K`
  every nonzero prime has the trivial symbol; for `[E:K] = 2` a prime is inert iff it is
  unramified with symbol `{σ₀}`, `σ₀ ≠ 1`.
- **Amendment check (ix), done.** Every `Li(x^β)` inside `exceptionalTerm` has a genuine
  argument, not a junk value.
  1. `n_E > 1` gives `|d_E| ≥ 3` (Mathlib `abs_discr_gt_two`).
  2. A box zero then has `β ≥ 1 − 1/(4 ln 3) > 0.77`.
  3. The threshold gives `x ≥ exp(10·2·(ln 3)²) > e^{24}`.
  4. So `x^β > e^{18} > 2`, and `Li(x^β)` is a genuine integral over `[2, x^β]`.
  5. The set in the `sSup` is nonempty and bounded above by `Li x`, because `Li` is monotone on
     `[2, ∞)`. The `sSup` is therefore a genuine supremum.
- **Verdict.** IMPLIED (primary). The original (Academic Press 1977) was read; Theorem 1.3
  (pp. 413–414) gives (1.5)–(1.7) matching the Lean field on every point, including the explicit
  threshold `10` (eq. 1.6).

## C9 `quadZeta` (`QuadraticZetaFactorization`)

- **Locator.** Character side: H. Davenport, *Multiplicative Number Theory*, 3rd ed. (rev.
  H. L. Montgomery), GTM 74, Springer, 2000, Ch. 5, pp. 37–42 (read at the University of
  Pittsburgh, Bevier Engineering Library, 3 Dec 2026). Factorization identity: J. Neukirch,
  *Algebraic Number Theory*, GMW 322, Springer, 1999, Ch. VII, §5; D. Marcus, *Number Fields*,
  Ch. 8 (not accessed).
  - Davenport Ch. 5 (p. 37; p. 38 (6); p. 40 (9)) gives the real primitive characters as the
    Kronecker symbols `(d/·)` with `d` a fundamental discriminant and modulus `|d|`. This makes
    the character side of the field — `χ_D` real, primitive, conductor `|D|`, `≠ 1` — primary. It
    does not state the factorization `ζ_F = ζ · L(·, χ_D)`.
  - Milne, *Class Field Theory* v4.03, Example V.3.29 (conductor-discriminant for `Q[√d]`) was
    seen. No accessed source states `ζ_F = ζ · L(·, χ_D)` with `χ_D` of conductor `|D|`.
- **Secondary statement seen.** H. Cohen, "Computational number theory in relation with
  L-functions", arXiv:1809.10904v1 (2018), §1.3, Example 1, p. 4: "Let D be the discriminant of
  a quadratic field, and let K = Q(√D). In that case, ζ_K(s) factors as ζ_K(s) = ζ(s)L(χ_D, s),
  where χ_D = (D/.) is the Legendre–Kronecker symbol, and L(χ_D, s) = ∑_{n≥1} χ_D(n)/n^s."
  - This gives the factorization on `Re s > 1`. It does not say that `χ_D` is primitive of
    conductor `|D|`, nor that `χ_D ≠ 1`, which the Lean field states. Cohen's Definition 6.2
    defines primitivity but is not applied to `χ_D`. So the field is not implied by this
    source, and the verdict is unchanged.
- **Source read (the citation of record).** H. L. Montgomery & R. C. Vaughan, *Multiplicative
  Number Theory I: Classical Theory* (Cambridge Studies in Advanced Mathematics 97, CUP, 2007),
  Chapter 9. Read from the author-hosted (R. C. Vaughan, Penn State) Cambridge-watermarked chapter
  PDF. The character side is a **proved theorem** and the factorization a **stated remark**, in one
  book, for the same `χ_d`.
  - Theorem 9.13 (p. 296–297), verbatim: "Let `d` be a quadratic discriminant. Then
    `χ_d(n) = (d/n)_K` is a primitive quadratic character modulo `|d|`, and every primitive
    quadratic character is given uniquely in this way." — gives `χ_D` primitive, quadratic
    (`χ² = 1`), conductor `|D|`.
  - Notes to §9.3 (p. 322), verbatim: "In case `K` is a quadratic extension of `Q`, then the
    discriminant `d` of `K` is a quadratic discriminant, `K = Q(√d)`, and `ζ_K(s) = ζ(s)L(s, χ_d)`.
    In other words, the number of ideals of norm `n` is `∑_{k|n} χ_d(k)`." — the `χ_d` is that of
    Theorem 9.13. `χ_D ≠ 1` is automatic (`|D| ≥ 3`). This is a remark without proof (M&V do not
    prove the Dedekind-zeta side); the ideal-count identity gives the Dirichlet-series equality for
    `Re s > 1`, extended to `s ≠ 1` by the identity theorem.
  - Full investigation record (Zhang arXiv:2310.07360, Garrett, Sharifi, Milne cross-checks) is on
    branch `c9-quadzeta-verify`.
- **Lean statement.** For quadratic `F` there is a primitive `χ` mod `|disc F|` with `χ² = 1`,
  `χ ≠ 1` and `dzeta F s = ζ(s) L(s, χ)` for all `s ≠ 1`.
- **Comparison (prepared).**
  - (d) The level is `|D|` and `χ` is primitive. Mathlib's `LFunction` agrees with the L-series
    for `Re s > 1` (checked in Lean, see below).
  - Extending the identity from `Re s > 1` to `s ≠ 1` needs only the identity theorem: both
    sides are holomorphic on `ℂ ∖ {1}`, because `L(·, χ)` is entire for `χ ≠ 1`.
- **Verdict.** IMPLIED (secondary: Montgomery–Vaughan MNT I, Ch. 9). Theorem 9.13 proves `χ_D`
  primitive quadratic of conductor `|D|`, and the Notes to §9.3 state the factorization
  `ζ_F = ζ · L(·, χ_D)` for that `χ_D`. C9 is in the C9–C17 range that admits a secondary source.
  The character side is independently primary (Davenport Ch. 5).

## C10 `dedekindKummer` (`DedekindKummer`)

- **Locator.** J. S. Milne, *Algebraic Number Theory*, v3.08 (2020), Theorem 3.41 (p. 62), Remarks
  3.42–3.43 (p. 63), Proposition 2.24 and Remark 2.25 (pp. 33–34).
  - This is a secondary source (secondary sources are accepted for C0′ and C9–C17).
    The copy read is the author-hosted PDF at jmilne.org.
  - Marcus Ch. 3 Thm 27, Neukirch I.8.3 and Cohen 4.8.13 were not accessed.
- **Source statement** (p. 62): "THEOREM 3.41 Suppose that B = A[α], and let f(X) be the minimal
  polynomial of α over K. Let p be a prime ideal in A. Choose monic polynomials g₁(X), …,
  g_r(X) in A[X] that are distinct and irreducible modulo p, and such that f(X) ≡ ∏ gᵢ(X)^{eᵢ}
  modulo p. Then pB = ∏ (p, gᵢ(α))^{eᵢ} is the factorization of pB into a product of powers of
  distinct prime ideals. Moreover, the residue field B/(p, gᵢ(α)) ≃ (A/p)[X]/(ḡᵢ), and so the
  residue class degree fᵢ is equal to the degree of gᵢ." On p. 63, Remark 3.43: "The
  conclusion of the theorem holds for a particular prime p of A under the following weaker
  hypothesis: D(1, α, …, α^{m−1}) = a · disc(B/A) with a an ideal of A not divisible by p." On
  p. 34, Remark 2.25: "D(α₁, …, α_m) = (B : N)² · disc(B/Z)."
- **Lean statement.** Let `θ ∈ 𝓞_K` generate `K`, let `ℓ` be prime with `ℓ ∤ disc(minpoly_ℤ θ)`,
  and let `s ∈ ℕ` with `ℓ ∣ minpoly_ℤ θ (s)`. Then there is a `QuadData` `Q` with
  `Q.𝔏 = (ℓ, θ − s)`, `Q.π θ = s` and `ℓ ∉ Q.𝔏²`. `QuadData` (`Sec5/QuadChar.lean`)
  bundles three things:
  - a surjective ring map `π : 𝓞_K → ZMod ℓ`;
  - its kernel, which is `𝔏`;
  - the field `rep`: every `x ≠ 0` is `ℓ^k a/b` with `a, b ∉ 𝔏`.
- **Comparison.**
  - (a) The source needs a degree-1 factor of `f` mod `ℓ` and squarefree `f̄`, and both follow.
  - (b) and (c) There are no constants.
  - (d) `disc(minpoly θ) = D(1, θ, …, θ^{n−1})`.
  - (e) Not applicable.
- **Derivation.**
  1. By Rem. 2.25, `disc f = [𝓞_K : ℤ[θ]]² Δ_K`, so `ℓ ∤ [𝓞_K : ℤ[θ]]`, and Rem. 3.43 applies
     with `a = ([𝓞_K : ℤ[θ]]²)`.
  2. `ℓ ∤ disc f` gives `disc f̄ ≠ 0` in `𝔽_ℓ` (since `f` is monic), so `f̄` is squarefree and
     every `eᵢ = 1`.
  3. `ℓ ∣ f(s)` makes `X − s` one of the `gᵢ`. So `𝔏 = (ℓ, θ − s)` is prime, with residue field
     `𝔽_ℓ` (`f = 1`) and `e = 1`.
  4. This gives `π` (surjective, kernel `𝔏`, `π θ = s`) and `ℓ ∉ 𝔏²`.
  5. For `rep`: with `k = ord_𝔏(x)` (`ord_𝔏 ℓ = 1`), `y = xℓ^{−k}` has `ord_𝔏 y = 0`. Since
     `(𝓞_K)_𝔏` is a DVR, `y = a/b` with `a, b ∈ 𝓞_K` and `b ∉ 𝔏`, and then `a ∉ 𝔏`.
- **Verdict.** IMPLIED (secondary: Milne ANT).

## C11 `riemannZetaNeZero` (`RiemannZetaNeZeroIoo`)

- **Locator.** NIST DLMF (Digital Library of Mathematical Functions), §25.2, eq. 25.2.3
  (dlmf.nist.gov/25.2.E3; Version 1.2.8, 2026-09-15). Open-access; DLMF's own source note gives
  Apostol (1976) p. 292.
  - Titchmarsh §2.2 and Edwards §1.8 give the same identity but were not accessed.
- **Source statement** (DLMF 25.2.3): `ζ(s) = (1 − 2^{1−s})⁻¹ ∑_{n=1}^∞ (−1)^{n−1} n^{−s}` for
  `ℜ s > 0`. Equivalently `η(s) = (1 − 2^{1−s}) ζ(s)` with `η(s) = ∑ (−1)^{n−1} n^{−s}`.
- **Lean statement.** `riemannZeta β ≠ 0` for real `β ∈ (0, 1)`.
- **Comparison.**
  - (a) Not applicable.
  - (b) and (c) There are no constants.
  - (d) `riemannZeta` is Mathlib's continuation. The identity holds on `Re s > 0`, `s ≠ 1`, by
    the identity theorem.
  - (e) Not applicable.
- **Derivation.**
  1. For `0 < β < 1`, `η(β) = ∑(−1)^{n−1} n^{−β}` is an alternating series with decreasing
     terms, so `η(β) ≥ 1 − 2^{−β} > 0`.
  2. `1 − 2^{1−β} < 0`.
  3. Hence `ζ(β) < 0`.
- **Verdict.** IMPLIED (secondary: NIST DLMF 25.2.3).

## C12 `absDiscrPowLe` (`AbsDiscrPowLe`)

- **Locator.** J. Neukirch, *Algebraic Number Theory*, GMW 322, Springer, 1999, Ch. III,
  Cor. (2.10), p. 202 (with (2.9), p. 201); D. Marcus, *Number Fields*, Ch. 2, Exercise 23(b).
  - Read against the physical copy at the University of Pittsburgh (Bevier Engineering Library),
    3 Dec 2026 (first printing, ISBN 3-540-65399-6).
  - Marcus Ex. 23(b) keeps the sign but is for the `αᵢβⱼ` basis (not necessarily integral), so it
    does not by itself give `|Δ_F|^{[L:F]} ≤ |Δ_L|`; Neukirch's ideal form is what is used. Milne
    v3.08 does not contain the tower formula (its Rem. 6.6(c), (19), p. 101, is for a compositum,
    not the tower `F ⊆ L`).
- **Source statement** (p. 201, (2.9); p. 202, (2.10)): (2.9) is `𝔡_{L|K} = N_{L|K}(𝔇_{L|K})`;
  (2.10), for a tower `K ⊆ L ⊆ M`, is `𝔡_{M|K} = 𝔡_{L|K}^{[M:L]} · N_{L|K}(𝔡_{M|L})`.
- **Lean statement.** `|Δ_F|^{[L:F]} ≤ |Δ_L|` for an intermediate field `F ⊆ L`.
- **Comparison.**
  - (a) The tower is Neukirch's with `K = ℚ`, `L = F`, `M = L` (Lean's `L`).
  - (b) and (c) No constants; `N(𝔡_{L/F}) ≥ 1` is a positive integer.
  - (d) Neukirch's identity is of ideals; this field is in absolute value, so the lost sign is
    irrelevant. The log — none here; the discriminants are Mathlib's `discr`.
  - (e) Not applicable.
- **Derivation.** (2.10) with `K = ℚ` gives `|Δ_L| = |Δ_F|^{[L:F]} · N(𝔡_{L/F})`; since
  `N(𝔡_{L/F})` is a positive integer, `|Δ_F|^{[L:F]} ≤ |Δ_L|`.
- **Verdict.** IMPLIED (primary).

## C13 `quadIsoOfDzetaEq` (`QuadIsoOfDzetaEq`)

- **Locator.** J. S. Milne, *Algebraic Number Theory*, v3.08 (2020), Corollary 8.39 (p. 150),
  with Theorem 8.38 (p. 149), Theorem 3.34 (p. 59) and the definition of "split" (p. 59).
  - This is a secondary source (secondary sources are accepted for C0′ and C9–C17).
    The copy read is v3.08 of July 19, 2020.
  - D. Marcus, *Number Fields*, Theorem 43, Corollary 5, and J. Neukirch, *Algebraic Number
    Theory*, Ch. VII, §5, were not accessed.
- **Source statement.**
  - p. 59: "A prime p is said to split (or split completely) in L if eᵢ = fᵢ = 1 for all i, and
    it said to be inert in L if pB is a prime ideal (so g = 1 = e)." "THEOREM 3.34 Let m be the
    degree of L over K, and let P₁, …, P_g be the prime ideals dividing p; then
    ∑ᵢ₌₁ᵍ eᵢfᵢ = m."
  - p. 149: "For any extension L/K of number fields, write Spl(L/K) for the set of primes that
    split completely in L". "THEOREM 8.38 If L and M are Galois over K, then
    L ⊂ M ⟺ Spl(L/K) ⊃ Spl(M/K)."
  - p. 150: "COROLLARY 8.39 If L and M are Galois over K, then L = M ⟺ Spl(M/K) = Spl(L/K)."
    The proof of 8.38 uses the Chebotarev density theorem (8.31, p. 147), which Milne states and
    refers to his CFT notes for.
- **Lean statement.** Under C0′, if quadratic `F₁` and `F₂` have `dzeta F₁ = dzeta F₂` on
  `ℂ ∖ {1}`, then `F₁ ≃ₐ[ℚ] F₂`.
- **Comparison.**
  - (a) Corollary 8.39 is applied with `K = ℚ`, which is a number field. A quadratic field is
    Galois over `ℚ`. Milne's `L = M` compares subfields of one field, so both fields are first
    embedded in `ℂ` (derivation, step 4).
  - (b) and (c) There are no constants.
  - (d) `dzeta F` equals Mathlib's `dedekindZeta F` on `Re s > 1` (`IsDedekindZetaCont`), whose
    `n`-th coefficient is the number of ideals of `𝓞_F` of absolute norm `n`. For `n = p` this
    is the number of primes over `p` with `f = 1`, because `𝓞_F/I` of prime order is a field.
    Milne's split is Mathlib-free: `eᵢ = fᵢ = 1` for every prime over `p`.
  - (e) Not applicable.
- **Derivation.**
  1. Under C0′, `dzeta Fᵢ = dedekindZeta Fᵢ` on `Re s > 1`, so the two Dirichlet series agree
     for all large real `s`. Both converge somewhere: `tendsto_sub_one_mul_dedekindZeta_nhdsGT`
     gives `(s − 1) ζ_F(s) → dedekindZeta_residue F ≠ 0` (`dedekindZeta_residue_ne_zero`) as
     `s → 1⁺`, and an `LSeries` that is not summable is `0`, so the series is summable at some
     real `s > 1`. Mathlib's lemma LSeries.eq_of_LSeries_eventually_eq (file
     `Mathlib/NumberTheory/LSeries/Injectivity.lean`, read at the pinned Mathlib; the project does
     not import it) then gives equal coefficients for every `n ≠ 0`.
  2. For a prime `p`, Theorem 3.34 with `m = 2` leaves three cases: split (`g = 2`,
     `e = f = 1`) gives two ideals of norm `p`; ramified (`e = 2`, `f = 1`) gives one; inert
     (`f = 2`) gives none. So `p` splits in `F` exactly when there are two ideals of norm `p`.
  3. By steps 1 and 2, Spl(F₁/ℚ) = Spl(F₂/ℚ).
  4. Choose embeddings `σᵢ : Fᵢ → ℂ`. The images are quadratic, so Galois, over `ℚ`, and the
     split primes are unchanged by `σᵢ`. Corollary 8.39 gives `σ₁(F₁) = σ₂(F₂)`, so
     `F₁ ≃ₐ[ℚ] F₂`.
- **Verdict.** IMPLIED (secondary: Milne ANT).

## C14 `inertIffNonsquare` (`InertIffNonsquare`)

- **Locator.** J. S. Milne, *Algebraic Number Theory*, v3.08 (2020), Theorem 3.41 (p. 62) and Remark
  3.43 (p. 63).
  - The statements are quoted under C10. Marcus Ch. 3 Thm 27 was not accessed.
- **Lean statement.** Suppose:
  - `𝔭` is a maximal ideal of `𝓞_K` with `2 ∉ 𝔭`;
  - `u ∈ 𝓞_K ∖ 𝔭` is not a square in `K`;
  - `[L:K] = 2` and `z ∈ L` with `z² = u`.

  Then `𝔭𝓞_L` is prime if and only if no `w ∈ 𝓞_K` has `w² ≡ u (mod 𝔭)`.
- **Comparison.**
  - (a) Apply the theorem with `A = 𝓞_K`, `B = 𝓞_L` and `α = z`. `z` is integral, its minimal
    polynomial is `X² − u` (irreducible since `u` is not a square), and `L = K(z)`.
    `D(1, z) = 4u` is prime to `𝔭`, so the ideal `a` of Rem. 3.43 is prime to `𝔭`.
  - (b) and (c) There are no constants.
  - (d) Residues of `𝓞_K` mod `𝔭` are exactly `𝓞_K/𝔭`.
  - (e) Not applicable.
- **Derivation.** `X² − ū` over the finite field `𝓞_K/𝔭` of odd characteristic has two cases.
  - It is irreducible if and only if `ū` is a non-square. Then `𝔭B = (𝔭, f(z)) = 𝔭B` (since `f(z) = 0`) is prime,
    that is, `𝔭` is inert.
  - Otherwise `X² − ū = (X − w̄)(X + w̄)` with distinct factors (`ū ≠ 0`, odd characteristic).
    Then `𝔭` splits and `𝔭B` is not prime.
- **Verdict.** IMPLIED (secondary: Milne ANT).

## C15 `notInertOfOddOrd` (`NotInertOfOddOrd`)

- **Locator.** J. S. Milne, *Algebraic Number Theory*, v3.08 (2020), Proposition 3.53 (p. 66).
- **Source statement.** "A polynomial X^m + a₁X^{m−1} + ⋯ + a_m, aᵢ ∈ A, is said to be Eisenstein
  relative to p if ord_p(a₁) > 0, …, ord_p(a_{m−1}) > 0, ord_p(a_m) = 1. PROPOSITION 3.53 Let
  f(X) ∈ A[X] be an Eisenstein polynomial with respect to p. Then f(X) is irreducible, and if α
  is a root of f(X), then p is totally ramified in K[α]; in fact pB = P^m with P = (p, α) and
  m = deg(f)."
- **Lean statement.** Suppose `𝔭` is a maximal ideal with `2 ∉ 𝔭`, `ϖ ∈ 𝔭 ∖ 𝔭²`, `w ∉ 𝔭`,
  `[L:K] = 2` and `z² = ϖw`. Then `𝔭𝓞_L` is not prime.
- **Comparison.**
  - (a) `X² − ϖw` is Eisenstein at `𝔭`: `a₁ = 0` and `ord_𝔭(ϖw) = 1`. Its root `z` generates
    `L`, because the polynomial is irreducible and `[L:K] = 2`.
  - (b) and (c) There are no constants.
  - (d) and (e) Not applicable.
- **Derivation.** `𝔭𝓞_L = 𝔓²`, and `𝔓²` is not prime. The hypothesis `2 ∉ 𝔭` is not needed.
- **Verdict.** IMPLIED (secondary: Milne ANT).

## C16 `absDiscrLeOfSq` (`AbsDiscrLeOfSq`)

- **Locator.** J. Neukirch, *Algebraic Number Theory*, GMW 322, Springer, 1999, Ch. III, (2.8) and
  (2.10), pp. 201–202; D. Marcus, *Number Fields*, Ch. 2, Exercise 23, and p. 25, Thm 6 (the
  trace-form definition of the discriminant).
  - Read against the physical copy at the University of Pittsburgh (Bevier Engineering Library),
    3 Dec 2026 (first printing, ISBN 3-540-65399-6).
  - Milne v3.08 does not contain the tower formula for bases or discriminants (see C12).
- **Source statement** (p. 201, (2.8)): the discriminant ideal `𝔡_{L|K}` is generated by the
  discriminants `d(α₁, …, α_n)` over the `K`-bases of `L` contained in `𝓞_L`, and an integral
  basis generates it as a principal ideal; so `𝔡_{L|K}` divides the discriminant of any
  `𝓞_K`-order in `𝓞_L`. (With the tower (2.10) quoted under C12.)
- **Lean statement.** Suppose `h ∈ 𝓞_K`, `h ≠ 0`, `h` is not a square in `K`, `[L:K] = 2` and
  `z² = h`. Then `|Δ_L| ≤ |Δ_K|² · |N_{𝓞K/ℤ}(4h)|`.
- **Comparison.**
  - (a) The hypotheses give `L = K(z)` with `z² = h` and minimal polynomial `X² − h` (irreducible
    because `h` is not a square), so `[L:K] = 2`.
  - (b) and (c) No constants.
  - (d) The discriminant is ideal/absolute-valued; `Algebra.norm ℤ` on `𝓞 K` equals
    `Algebra.norm ℚ` on `K` (checked in Lean, see below).
  - (e) Not applicable.
- **Derivation.**
  1. By (2.8) the relative discriminant ideal `𝔡_{L/K}` divides the discriminant of the order
     `𝓞_K[z]`, which is `disc(X² − h) = 4h`; so `𝔡_{L/K} ∣ (4h)` and `N(𝔡_{L/K}) ∣ N_{K/ℚ}(4h)`.
  2. By the tower (2.10) with `[L:K] = 2`, `|Δ_L| = |Δ_K|² · N(𝔡_{L/K})`.
  3. Hence `|Δ_L| ≤ |Δ_K|² · |N_{K/ℚ}(4h)|`.
- **Verdict.** IMPLIED (primary).

## C17 `discIndex` (`DiscIndexFormula`)

- **Locator.** J. S. Milne, *Algebraic Number Theory*, v3.08 (2020), (2.23) in the proof of
  Proposition 2.24 (pp. 33–34), Remark 2.25 (p. 34), and the index statement on p. 31.
  - Marcus, *Number Fields*, Ch. 2, Ex. 27(c), was not accessed.
- **Source statement.** p. 34: "D(γ₁, …, γ_m) = det(a_ij)² · D(β₁, …, β_m)" (2.23). p. 31: "In
  the case that A = Z, the index of N = Zf₁ + Zf₂ + ⋯ + Zf_n in M is |det(a_ij)| (assuming this
  is nonzero)."
- **Lean statement.** Let `b` and `b'` be ℚ-bases of `K` with `span_ℤ b' ⊆ span_ℤ b`. Then
  `Algebra.discr ℚ b' = (relIndex (span b') (span b))² · Algebra.discr ℚ b`.
- **Comparison.**
  - (a) `b'_j = ∑ a_ji b_i` with `a_ji ∈ ℤ`, by inclusion and ℚ-independence of `b`.
  - (b) and (c) There are no constants.
  - (d) `relIndex H G = [G : H ∩ G] = [G : H]` (`Mathlib/GroupTheory/Index.lean` at
    the pinned Mathlib). `Algebra.discr` is the determinant of the trace matrix, which is Milne's `D`.
  - (e) Not applicable.
- **Derivation.** `disc(b') = det(A)² disc(b)` by (2.23), and `|det A| = [G : H]` by p. 31.
- **Verdict.** IMPLIED (secondary: Milne ANT).

---

## Numeric checks (C2, C3, C5)

The script is `scripts/classical_small_cases.py`. It is pure Python plus numpy, reads no files,
and is run by hand from the repository root (it is not part of `scripts/status.sh`):
`python3 -I scripts/classical_small_cases.py`. Each run takes about 14 s and uses about 39 MB of
RAM. The primitive-character count is cross-checked against `∑_{d|r} μ(r/d)φ(d)`.

Red runs (`--plant c2`, `--plant c3`, `--plant c5`: one planted defect each; each named check
fails and the script exits 1):

```
--plant c2: C2 FAIL: 12460011 runs p<=q<=10^6, q-p<=2000, constant 1; min(bound - count) = -40.2161 at (p, q, count, bound) = (2, 1999, 303, 262.7838578834971)
--plant c3: C3 FAIL: 16670 primitive characters, 3<=r<=300, factor 0.5; min(bound - max|sum|) = -0.200594 at (r, max|sum|, bound) = (5, 2.0, 1.799406)
--plant c5: C5 FAIL: 14040 cases Q<=10, L<=40, M1 in {-7,0,5}, rhs Q^2; min relative margin = -3.900e+01 at (Q, L, M1, lhs, rhs) = (1, 40, -7, np.float64(1600.0), 40.0)
```

Real run (exit 0):

```
C2 PASS: 12460011 runs p<=q<=10^6, q-p<=2000, constant 2; min(bound - count) = 2.2133 at (p, q, count, bound) = (2, 7, 4, 6.213349345596119)
C3 PASS: 16670 primitive characters, 3<=r<=300, factor 1; min(bound - max|sum|) = 0.902852 at (r, max|sum|, bound) = (3, 1.0, 1.902852)
C5 PASS: 14040 cases Q<=10, L<=40, M1 in {-7,0,5}, rhs L-1+Q^2; min relative margin = 0.000e+00 at (Q, L, M1, lhs, rhs) = (1, 1, -7, np.float64(1.754434), 1.754434)
```

## Lean-side normalization

These checks were run once, from scratch files (not in the repository) elaborated with
`lake env lean` from the repository root.
- Green file: all four `example`s elaborate (exit 0).
  1. `(1 : DirichletCharacter ℂ 1) ∈ primChars 1`.
  2. `(1 : DirichletCharacter ℂ 2) ∉ primChars 2`.
  3. `χ.LFunction s = LSeries (fun n => χ n) s` for `1 < s.re`
     (`DirichletCharacter.LFunction_eq_LSeries`).
  4. `((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : K)` for `x : 𝓞 K`
     (`Algebra.coe_norm_int`).
- Red file: three planted variants all fail.
  - `1 ∈ primChars 2`: "decide proved that the proposition 1 = 2 is false".
  - The `LFunction` identity with `0 < s.re`: argument type mismatch.
  - The norm identity with `(x : K) ^ 2`: type mismatch.

## Sources to look up

No field is now taken on faith. For the paper's own citations of fields checked against another
source, this is what to confirm in a library copy; C7 and C9 are resolved (recorded here for
provenance).

1. **C7 — resolved**, now IMPLIED (primary). The original Lagarias–Odlyzko 1977 (Fröhlich volume,
   Academic Press), pp. 409–416, was read, and Theorem 1.3 (pp. 413–414) confirmed on every point:
   the explicit threshold `x ≥ exp(10 n_L (log d_L)²)` (eq. 1.6); coefficient `|C|/|G|` on
   `Li(x^{β₀})` (eq. 1.7); `Li(x) = ∫₂ˣ` (p. 410); `π_C` counts primes of `K` unramified in `L` with
   `N𝔭 ≤ x` (p. 409); β₀ the simple real zero in the Stark box (eq. 1.5); sole hypothesis
   `n_L > 1`; `c₃, c₄` absolute effectively computable.
2. **C1, C3** (paper citations only; the fields are already IMPLIED by the primaries).
   - Davenport Ch. 18, p. 113 (PNT with the de la Vallée Poussin error term).
   - Davenport Ch. 23 and Montgomery–Vaughan, *Multiplicative Number Theory I* (CUP 2007),
     Thm 9.18: does it give an explicit constant, or only `≪`?
3. **C9 — resolved**, now IMPLIED (secondary: Montgomery–Vaughan MNT I, Ch. 9): Theorem 9.13 for
   `χ_D` primitive of conductor `|D|`, the Notes to §9.3 for the factorization (see the C9 entry
   above). No library copy is outstanding. Optional upgrade to IMPLIED (primary) would need a source
   that *proves* the factorization — Neukirch, *ANT*, VII §8 (Cor. 8.6), or Washington,
   *Introduction to Cyclotomic Fields*, Thm 4.3 with the conductor–discriminant relation.
