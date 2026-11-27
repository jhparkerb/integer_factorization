import IntegerFactorization.Sec5.QuadChar
import IntegerFactorization.Alg.Lengths
import IntegerFactorization.ClassicalInputs

/-!
# Standard facts used in §5 that Mathlib lacks

Each lemma below is a textbook theorem (not new in the paper). The statements are fields of
`ClassicalInputs` (C10–C16); the lemmas here are one-line wrappers, so callers pass `hC`.
-/

namespace IntegerFactorization

open NumberField

variable {K : Type} [Field K] [NumberField K]

-- Source: Dedekind–Kummer theorem (Neukirch, ANT, I.8.3; Cohen, GTM 138, Thm 4.8.13;
-- Marcus, Number Fields, Thm 27) for the index-prime case `ℓ ∤ disc(minpoly θ)`, which implies
-- `ℓ ∤ [𝓞_K : ℤ[θ]]`.
/-- (`ℓ ∉ 𝔏²` says `ℓ` is a uniformizer at `𝔏`, i.e. `𝔏` is unramified.)
Let `θ ∈ 𝓞_K` generate `K`, `ℓ` a prime with `ℓ ∤ disc(minpoly_ℤ θ)` and `s` an integer with
`ℓ ∣ minpoly_ℤ θ (s)`. Then `𝔏 = (ℓ, θ − s)` is a prime of `𝓞_K` of residue degree one
(`𝓞_K/𝔏 ≅ 𝔽_ℓ` via `π` with `π θ = s`), and `ℓ` is a uniformizer at `𝔏` (`ord_𝔏(ℓ) = 1`:
`ℓ 𝓞_K = 𝔏 · 𝔞` with `𝔞 ⊄ 𝔏`), i.e. every `x ∈ K^×` is `ℓ^k a/b` with `a, b ∈ 𝓞_K ∖ 𝔏`. -/
theorem dedekindKummer (hC : ClassicalInputs)
    (θ : 𝓞 K) (_hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (ℓ s : ℕ)
    (_hℓ : ℓ.Prime) (_hnd : ¬ (ℓ : ℤ) ∣ discTilde θ)
    (_hs : (ℓ : ℤ) ∣ (minpoly ℤ θ).eval (s : ℤ)) :
    ∃ Q : QuadData K ℓ, Q.𝔏 = Ideal.span {(ℓ : 𝓞 K), θ - (s : 𝓞 K)} ∧ Q.π θ = (s : ZMod ℓ) ∧
      (ℓ : 𝓞 K) ∉ Q.𝔏 ^ 2 := by
  exact hC.dedekindKummer θ _hθ ℓ s _hℓ _hnd _hs

-- Source: `ζ(β) ≠ 0` for real `β ∈ (0, 1)` (indeed `ζ(β) < 0`): from the alternating series
-- `(1 − 2^{1−β}) ζ(β) = ∑ (−1)^{n−1} n^{−β} > 0` (Titchmarsh, *The theory of the Riemann
-- zeta-function*, §2.2; Edwards, *Riemann's zeta function*, §1.8). Not in Mathlib (which has
-- non-vanishing only for `1 ≤ Re s`).
/-- The Riemann zeta function has no real zero in `(0, 1)`. -/
theorem riemannZeta_ne_zero_of_mem_Ioo (hC : ClassicalInputs) {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    riemannZeta (β : ℂ) ≠ 0 := by
  exact hC.riemannZetaNeZero h0 h1

-- Source: discriminant tower formula `Δ_L = Δ_F^{[L:F]} · N_{F/ℚ}(𝔡_{L/F})` with
-- `N(𝔡_{L/F})` a positive integer (Neukirch, ANT, III, Cor. 2.10; Marcus, Number Fields,
-- Ch. 2, Ex. 11), so `|Δ_F|^{[L:F]} ≤ |Δ_L|`.
/-- `|Δ_F|^{[L:F]} ≤ |Δ_L|` for a subfield `F ⊆ L` of a number field. -/
theorem abs_discr_pow_le (hC : ClassicalInputs)
    {L : Type} [Field L] [NumberField L] (F : IntermediateField ℚ L) :
    |((discr F : ℤ) : ℝ)| ^ Module.finrank F L ≤ |((discr L : ℤ) : ℝ)| := by
  exact hC.absDiscrPowLe F

-- Source: a quadratic number field is determined (up to isomorphism) by its Dedekind zeta
-- function: `ζ_{F₁} = ζ_{F₂}` forces `ℚ(√D₁) ≅ ℚ(√D₂)`, since both have the same set of split
-- primes (Gassmann/Perlis/Bauer; for quadratic fields `ζ_F = ζ · L(·, χ_D)`, and `χ_D`, a real
-- primitive character, determines the fundamental discriminant `D`; Neukirch, ANT, VII, §5 and
-- VII (13.8)). `dzeta` is the chosen continuation, meaningful under `DedekindZetaContinuation`.
/-- Quadratic number fields with the same Dedekind zeta function are isomorphic. -/
theorem quad_iso_of_dzeta_eq (hC : ClassicalInputs)
    (_hZ : DedekindZetaContinuation) {F₁ F₂ : Type} [Field F₁]
    [NumberField F₁] [Field F₂] [NumberField F₂] (_h₁ : Module.finrank ℚ F₁ = 2)
    (_h₂ : Module.finrank ℚ F₂ = 2) (_h : ∀ s : ℂ, s ≠ 1 → dzeta F₁ s = dzeta F₂ s) :
    Nonempty (F₁ ≃ₐ[ℚ] F₂) := by
  exact hC.quadIsoOfDzetaEq _hZ _h₁ _h₂ _h

variable {L : Type} [Field L] [NumberField L] [Algebra K L]

-- Source: quadratic Dedekind–Kummer, unramified case. For `𝔭 ∤ 2u` and `L = K(√u)` of degree
-- `2` (`z² = u`), `𝔭` is inert in `L` iff `u` is a non-square modulo `𝔭`: `𝓞_K[z]` has index
-- prime to `𝔭` in `𝓞_L`, and `X² − u` is irreducible mod `𝔭` iff `u` is a non-square
-- (Neukirch, ANT, I (8.3); Marcus, Number Fields, Thm 27; Cohen, GTM 138, Thm 4.8.13).
/-- `𝔭` (odd, `u ∉ 𝔭`, `u` a non-square in `K`) is inert in `K(√u)` iff `u` is a non-square
mod `𝔭`. -/
theorem inert_iff_nonsquare (hC : ClassicalInputs)
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] (_h2 : (2 : 𝓞 K) ∉ 𝔭) (u : 𝓞 K)
    (_hu : u ∉ 𝔭) (_hns : ¬ ∃ w : K, w ^ 2 = (u : K)) (_hfr : Module.finrank K L = 2) (z : L)
    (_hz : z ^ 2 = algebraMap K L (u : K)) :
    (𝔭.map (algebraMap (𝓞 K) (𝓞 L))).IsPrime ↔ ¬ ∃ w : 𝓞 K, w ^ 2 - u ∈ 𝔭 := by
  exact hC.inertIffNonsquare 𝔭 _h2 u _hu _hns _hfr z _hz

-- Source: an odd prime `𝔭` and `z² = π w` with `π ∈ 𝔭 ∖ 𝔭²`, `w ∉ 𝔭` (so `ord_𝔭(z²) = 1`
-- is odd) ramify in `K(z)`: `X² − πw` is Eisenstein at `𝔭`, so `𝔭𝓞_L = 𝔓²` is not prime
-- (Neukirch, ANT, I (8.3); Marcus, Number Fields, Ch. 3, Thm 21).
/-- A prime `𝔭 ∌ 2` with `ord_𝔭 (z²)` odd is not inert in `K(z)`. -/
theorem not_inert_of_odd_ord (hC : ClassicalInputs)
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] (_h2 : (2 : 𝓞 K) ∉ 𝔭)
    (π w : 𝓞 K) (_hπ : π ∈ 𝔭) (_hπ2 : π ∉ 𝔭 ^ 2) (_hw : w ∉ 𝔭)
    (_hfr : Module.finrank K L = 2) (z : L) (_hz : z ^ 2 = algebraMap K L ((π * w : 𝓞 K) : K)) :
    ¬ (𝔭.map (algebraMap (𝓞 K) (𝓞 L))).IsPrime := by
  exact hC.notInertOfOddOrd 𝔭 _h2 π w _hπ _hπ2 _hw _hfr z _hz

-- Source: discriminant of a quadratic extension `L = K(z)`, `z² = h ∈ 𝓞_K`: the relative
-- discriminant ideal `𝔡_{L/K}` divides `disc(𝓞_K[z]/𝓞_K) = disc(X² − h) = 4h`
-- (Neukirch, ANT, III (2.9), (2.10) and I (2.12); Marcus, Number Fields, Ch. 2, Ex. 11), and the
-- tower formula `Δ_L = Δ_K² · N_{K/ℚ}(𝔡_{L/K})` (Neukirch, ANT, III, Cor. 2.10) then gives
-- `|Δ_L| ≤ |Δ_K|² |N_{K/ℚ}(4h)|` (the norm of an ideal dividing `4h 𝓞_K` is at most `|N(4h)|`).
/-- If `h ∈ 𝓞_K ∖ {0}` is not a square in `K` and `z² = h` in the quadratic extension `L/K`
(so `L = K(z)`), then `|Δ_L| ≤ |Δ_K|² |N_{K/ℚ}(4h)|`. -/
theorem abs_discr_le_of_sq (hC : ClassicalInputs)
    (h : 𝓞 K) (_hh : h ≠ 0) (_hfr : Module.finrank K L = 2)
    (_hns : ¬ ∃ w : K, w ^ 2 = (h : K)) (z : L) (_hz : z ^ 2 = algebraMap K L (h : K)) :
    |((discr L : ℤ) : ℝ)| ≤
      |((discr K : ℤ) : ℝ)| ^ 2 * |((Algebra.norm ℤ ((4 : 𝓞 K) * h) : ℤ) : ℝ)| := by
  exact hC.absDiscrLeOfSq h _hh _hfr _hns z _hz

end IntegerFactorization
