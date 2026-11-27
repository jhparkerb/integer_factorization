import Mathlib
import IntegerFactorization.Prop25

/-!
# Number-field inputs for P2.5(2) (`paper.txt:4336–4390`, PDF pp. 52–53)

* `ordO v x`: the `v`-adic valuation of `x ∈ K` (count of `v` in `x 𝓞_K`), and its agreement with
  the Jordan–Hölder length of `𝓞_{K,v}/(x)` (`ord_eq_ordO`).
* `VO K = V_{𝓞_K}` (all valuations even), the map `VO K → Cl(𝓞_K)`, `x 𝓞_K = 𝔞² ↦ [𝔞]`
  (`clMap`), with kernel `𝓞_K^× (K^×)²` (`exists_unit_of_clMap`).
* `[𝓞_K^× : (𝓞_K^×)²] ≤ 2^d` (Dirichlet; `units_cover`).
* `h_K ≤ √|Δ_K|^{d+1}` (Minkowski plus `#{𝔞 : N𝔞 = n} ≤ n^d`; `classNumber_le`).
* `|Δ_K| ≤ |Δ̃|` (`abs_discr_le`), at most `d` primes over each `p` (`ncard_primes_over_le`).
-/

namespace IntegerFactorization.ClassBound

open NumberField Polynomial IsDedekindDomain
open scoped nonZeroDivisors Real

/-! ### Generic index bounds -/

section Group

variable {G : Type*} [Group G]

/-- If every `g ∈ V` lies in `t H` for some `t ∈ T`, then `[V : H] ≤ #T` (and is finite). -/
theorem relIndex_le_of_cover {H V : Subgroup G} (hHV : H ≤ V) (T : Finset G)
    (hT : ∀ g ∈ V, ∃ t ∈ T, t⁻¹ * g ∈ H) : H.relIndex V ≠ 0 ∧ H.relIndex V ≤ T.card := by
  sorry

/-- The kernel of a homomorphism `V → M`, `M` finite, has index `≤ #M` in `V`. -/
theorem relIndex_ker_le {M : Type*} [Group M] [Finite M] (V : Subgroup G) (f : V →* M) :
    ((f.ker).map V.subtype).relIndex V ≠ 0 ∧ ((f.ker).map V.subtype).relIndex V ≤ Nat.card M := by
  sorry

end Group

variable {K : Type} [Field K] [NumberField K]

/-! ### Valuations of `𝓞_K` -/

/-- `ord_v(x)`, the exponent of `v` in the fractional ideal `x 𝓞_K` (`0` for `x = 0`). -/
noncomputable def ordO (v : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ :=
  FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ x)

theorem ordO_mul (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordO v (x * y) = ordO v x + ordO v y := by
  sorry

/-- The Jordan–Hölder length of `𝓞_{K,v}/(a)` is `ord_v(a)` ("every localization `𝓞_{K,𝔓}` is a
DVR whose Jordan–Hölder length equals `ord_𝔓`", `paper.txt:4333`). -/
theorem ord_eq_ordO (v : HeightOneSpectrum (𝓞 K)) {a : 𝓞 K} (ha : a ≠ 0) :
    ((Ring.ord (Localization.AtPrime v.asIdeal) (algebraMap (𝓞 K) _ a)).toNat : ℤ) =
      ordO v (a : K) := by
  sorry

/-- Every height-one prime of `𝓞_K` contains a rational prime. -/
theorem exists_prime_mem (v : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal := by
  sorry

/-- At most `d` primes of `𝓞_K` lie over a rational prime `p` (`paper.txt:4341`). -/
theorem ncard_primes_over_le (p : ℕ) (hp : p.Prime) :
    {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}.Finite ∧
    {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}.ncard ≤ Module.finrank ℚ K := by
  sorry

/-! ### `V_{𝓞_K}` and the class map (`paper.txt:4343–4349`) -/

variable (K) in
/-- `V_{𝓞_K} = {x ∈ K^× : ord_𝔓(x) even ∀ 𝔓}`. -/
def VO : Subgroup Kˣ where
  carrier := {x | ∀ v : HeightOneSpectrum (𝓞 K), Even (ordO v (x : K))}
  mul_mem' := by
    intro x y hx hy v
    rw [Units.val_mul, ordO_mul v x.ne_zero y.ne_zero]
    exact (hx v).add (hy v)
  one_mem' := by
    intro v
    simp [ordO, FractionalIdeal.count_one]
  inv_mem' := by
    intro x hx v
    have h := ordO_mul v x.ne_zero (inv_ne_zero x.ne_zero)
    rw [mul_inv_cancel₀ x.ne_zero] at h
    simp only [ordO, map_one, FractionalIdeal.count_one] at h
    rw [Units.val_inv_eq_inv_val]
    have : ordO v (x : K)⁻¹ = -ordO v (x : K) := by unfold ordO; omega
    rw [this]; exact (hx v).neg

theorem sq_mem_VO (z : Kˣ) : z ^ 2 ∈ VO K := by
  intro v
  rw [Units.val_pow_eq_pow_val, pow_two, ordO_mul v z.ne_zero z.ne_zero]
  exact ⟨_, rfl⟩

/-- `x 𝓞_K = 𝔞²` with `𝔞 = ∏ 𝔓^{ord_𝔓(x)/2}`; `x ↦ [𝔞] ∈ Cl(𝓞_K)`. -/
noncomputable def clMap : VO K →* ClassGroup (𝓞 K) := by
  sorry

theorem clMap_sq (z : Kˣ) : clMap ⟨z ^ 2, sq_mem_VO z⟩ = 1 := by
  sorry

/-- Kernel of the class map: `x = u z²` with `u ∈ 𝓞_K^×`. -/
theorem exists_unit_of_clMap (x : VO K) (h : clMap x = 1) :
    ∃ (u : (𝓞 K)ˣ) (z : Kˣ), (x : Kˣ) = Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u * z ^ 2 := by
  sorry

variable (K) in
/-- `dim_{𝔽₂} 𝓞_K^×/(𝓞_K^×)² = r₁ + r₂ ≤ d` (Dirichlet), as a covering of `𝓞_K^×` by `≤ 2^d`
square classes (`paper.txt:4350`). -/
theorem units_cover : ∃ T : Finset (𝓞 K)ˣ, T.card ≤ 2 ^ Module.finrank ℚ K ∧
    ∀ u : (𝓞 K)ˣ, ∃ t ∈ T, ∃ w : (𝓞 K)ˣ, u = t * w ^ 2 := by
  sorry

/-! ### Class number (`paper.txt:4350–4365`) -/

variable (K) in
/-- The Minkowski constant `(4/π)^{r₂} d!/d^d` is at most `1`. -/
theorem minkowski_const_le_one :
    (4 / π) ^ InfinitePlace.nrComplexPlaces K *
      ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K) ≤ 1 := by
  sorry

variable (K) in
/-- At most `n^d` ideals of `𝓞_K` have norm `n ≥ 1` (each contains `n 𝓞_K` and is
`n 𝓞_K + y 𝓞_K`, `y` determined mod `n`). -/
theorem card_ideal_absNorm_eq (n : ℕ) (hn : 0 < n) :
    {I : Ideal (𝓞 K) | Ideal.absNorm I = n}.Finite ∧
    {I : Ideal (𝓞 K) | Ideal.absNorm I = n}.ncard ≤ n ^ Module.finrank ℚ K := by
  sorry

variable (K) in
/-- `h_K ≤ √|Δ_K|^{d+1}`: Minkowski's bound and `∑_{n ≤ M} n^d ≤ M^{d+1}`. -/
theorem classNumber_le :
    (classNumber K : ℝ) ≤ √|(discr K : ℝ)| ^ (Module.finrank ℚ K + 1) := by
  sorry

/-! ### `|Δ_K| ≤ |Δ̃|` -/

/-- `|N_{K/ℚ}(f̃′(θ))| = |disc f̃|` (`Res(f̃, f̃′) = ∏ f̃′(θ_m)`). -/
theorem abs_norm_deriv (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    |Algebra.norm ℤ (aeval θ (derivative (minpoly ℤ θ)))| = |(minpoly ℤ θ).discr| := by
  sorry

/-- `|Δ_K| ≤ |Δ̃|`: the different divides `f̃′(θ) 𝓞_K` and has norm `|Δ_K|`. -/
theorem abs_discr_le (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    |discr K| ≤ |(minpoly ℤ θ).discr| := by
  sorry

end IntegerFactorization.ClassBound
