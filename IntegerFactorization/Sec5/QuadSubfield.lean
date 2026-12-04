module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

@[expose] public section

/-!
# A quadratic subfield of `K(√x)` determines `x` modulo squares (L5.1(3), PDF p. 42)

"Because `d` is odd, `K ∩ F_{[x]} = ℚ` and `L_{[x]} = K F_{[x]}`": if `K` has odd degree over `ℚ`,
`L = K(√x)` with `x ∈ K` a non-square, and `a ∈ L ∖ ℚ` has `a² ∈ ℚ`, then `x ≡ a²` modulo
squares of `K`. (Pure algebra; used for the injectivity in `stark_alg`.)
-/

namespace IntegerFactorization

open NumberField

section
variable {K : Type} [Field K] [NumberField K]

/-- A number field of odd degree has no element `k ∉ ℚ` with `k² ∈ ℚ`. -/
theorem no_quad_elt_of_odd (hodd : Odd (Module.finrank ℚ K)) (k : K) (r : ℚ)
    (hk : k ^ 2 = algebraMap ℚ K r) (hkQ : ∀ q : ℚ, k ≠ algebraMap ℚ K q) : False := by
  have hint : IsIntegral ℚ k := Algebra.IsIntegral.isIntegral k
  have hdeg : (minpoly ℚ k).natDegree = 2 := by
    have h1 : (minpoly ℚ k).natDegree ≤ 2 := by
      have hdvd : minpoly ℚ k ∣ Polynomial.X ^ 2 - Polynomial.C r :=
        minpoly.dvd ℚ k (by simp [hk])
      have := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_pow_sub_C_ne_zero (by norm_num) r)
      rwa [Polynomial.natDegree_X_pow_sub_C] at this
    have h2 : (minpoly ℚ k).natDegree ≠ 1 := by
      rw [Ne, minpoly.natDegree_eq_one_iff]
      rintro ⟨q, hq⟩
      exact hkQ q hq.symm
    have h3 : 0 < (minpoly ℚ k).natDegree := minpoly.natDegree_pos hint
    omega
  have h4 := IntermediateField.adjoin.finrank hint
  have h5 := Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ {k}) K
  rw [h4, hdeg] at h5
  obtain ⟨m, hm⟩ := hodd
  omega

end

section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsScalarTower ℚ K L]

/-- `L = K(√x)`, `K` of odd degree, `a ∈ L ∖ ℚ`, `a² = r ∈ ℚ`: then `x = v² r` with `v ∈ K`. -/
theorem sq_class_of_quad (hodd : Odd (Module.finrank ℚ K)) (hfr : Module.finrank K L = 2)
    (x : K) (hx : ∀ z : K, z ^ 2 ≠ x) (y : L) (hy : y ^ 2 = algebraMap K L x)
    (a : L) (r : ℚ) (ha : a ^ 2 = algebraMap ℚ L r) (haQ : ∀ q : ℚ, a ≠ algebraMap ℚ L q) :
    ∃ v : K, x = v ^ 2 * algebraMap ℚ K r := by
  have hrQ : algebraMap ℚ L r = algebraMap K L (algebraMap ℚ K r) :=
    IsScalarTower.algebraMap_apply ℚ K L r
  have haK : ∀ k : K, a ≠ algebraMap K L k := by
    intro k hk
    refine no_quad_elt_of_odd hodd k r ?_ ?_
    · apply (algebraMap K L).injective
      rw [map_pow, ← hk, ha, hrQ]
    · intro q hq
      exact haQ q (by rw [hk, hq, IsScalarTower.algebraMap_apply ℚ K L q])
  have hli : LinearIndependent K ![(1 : L), a] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have ht : t = 0 := by
      by_contra ht
      apply haK (-(s / t))
      have : t • a = -(s • (1 : L)) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hst
      rw [Algebra.smul_def, Algebra.smul_def, mul_one] at this
      have ht' : algebraMap K L t ≠ 0 := by simpa using ht
      rw [map_neg, map_div₀]
      field_simp
      linear_combination this
    refine ⟨?_, ht⟩
    rw [ht] at hst
    simpa using hst
  have hspan : Submodule.span K (Set.range ![(1 : L), a]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp [hfr])
  have hymem : y ∈ Submodule.span K (Set.range ![(1 : L), a]) := by rw [hspan]; trivial
  have hr : Set.range ![(1 : L), a] = {1, a} := by
    ext z; simp; tauto
  rw [hr] at hymem
  obtain ⟨u, w, huw⟩ := Submodule.mem_span_pair.1 hymem
  rw [Algebra.smul_def, Algebra.smul_def, mul_one] at huw
  -- `y = u + w a`, `y² = x`
  have h1 : algebraMap K L (u ^ 2 + w ^ 2 * algebraMap ℚ K r - x) +
      algebraMap K L (2 * u * w) * a = 0 := by
    have e : y ^ 2 = algebraMap K L x := hy
    rw [← huw] at e
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    rw [← hrQ]
    linear_combination e - algebraMap K L w ^ 2 * ha
  have h2 : (u ^ 2 + w ^ 2 * algebraMap ℚ K r - x) • (1 : L) + (2 * u * w) • a = 0 := by
    simpa [Algebra.smul_def] using h1
  obtain ⟨hs, ht⟩ := LinearIndependent.pair_iff.1 hli _ _ h2
  have huw0 : u * w = 0 := by
    have : (2 : K) * (u * w) = 0 := by rw [← mul_assoc]; exact ht
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by norm_num)
    · exact h
  rcases mul_eq_zero.1 huw0 with hu | hw
  · refine ⟨w, ?_⟩
    rw [hu] at hs
    linear_combination -hs
  · exfalso
    rw [hw] at hs
    exact hx u (by linear_combination hs)

end

section
variable {E : Type} [Field E] [NumberField E]

/-- A quadratic number field contains `a ∉ ℚ` with `a² ∈ ℚ`. -/
theorem quad_elt (h : Module.finrank ℚ E = 2) :
    ∃ a : E, (∀ q : ℚ, a ≠ algebraMap ℚ E q) ∧ ∃ r : ℚ, a ^ 2 = algebraMap ℚ E r := by
  -- an element `b ∉ ℚ`
  obtain ⟨b, hb⟩ : ∃ b : E, ∀ q : ℚ, b ≠ algebraMap ℚ E q := by
    by_contra hcon
    push Not at hcon
    have : Module.finrank ℚ E = 1 := by
      rw [finrank_eq_one_iff']
      refine ⟨1, one_ne_zero, fun w => ?_⟩
      obtain ⟨q, hq⟩ := hcon w
      exact ⟨q, by rw [hq, Algebra.smul_def, mul_one]⟩
    omega
  have hint : IsIntegral ℚ b := Algebra.IsIntegral.isIntegral b
  have hdeg : (minpoly ℚ b).natDegree = 2 := by
    have h4 := IntermediateField.adjoin.finrank hint
    have h5 := Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ {b}) E
    rw [h4, h] at h5
    have h2 : (minpoly ℚ b).natDegree ≠ 1 := by
      rw [Ne, minpoly.natDegree_eq_one_iff]
      rintro ⟨q, hq⟩
      exact hb q hq.symm
    have h3 : 0 < (minpoly ℚ b).natDegree := minpoly.natDegree_pos hint
    have h6 : (minpoly ℚ b).natDegree ∣ 2 := ⟨_, h5.symm⟩
    have := Nat.le_of_dvd (by norm_num) h6
    omega
  set m := minpoly ℚ b with hm
  have hmon : m.Monic := minpoly.monic hint
  have hform : m = Polynomial.X ^ 2 + Polynomial.C (m.coeff 1) * Polynomial.X +
      Polynomial.C (m.coeff 0) := by
    conv_lhs => rw [hmon.as_sum, hdeg]
    simp [Finset.sum_range_succ]
    ring
  have hb2 : b ^ 2 + algebraMap ℚ E (m.coeff 1) * b + algebraMap ℚ E (m.coeff 0) = 0 := by
    have := minpoly.aeval ℚ b
    rw [← hm] at this
    conv at this => lhs; rw [hform]
    simpa using this
  refine ⟨2 * b + algebraMap ℚ E (m.coeff 1), ?_, (m.coeff 1) ^ 2 - 4 * m.coeff 0, ?_⟩
  · intro q hq
    apply hb ((q - m.coeff 1) / 2)
    have : (2 : E) * b = algebraMap ℚ E q - algebraMap ℚ E (m.coeff 1) := by
      linear_combination hq
    simp only [map_div₀, map_sub, map_ofNat]
    field_simp
    linear_combination this
  · simp only [map_sub, map_pow, map_mul, map_ofNat]
    linear_combination 4 * hb2

end

/-- `K(√x)` for a non-square `x ∈ K`, as a number field of degree `2` over `K`. -/
theorem exists_sqrt_ext (K : Type) [Field K] [NumberField K] (x : K) (hx : ∀ z : K, z ^ 2 ≠ x) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      Module.finrank K L = 2 ∧ ∃ y : L, y ^ 2 = algebraMap K L x := by
  have hirr : Irreducible ((Polynomial.X : Polynomial K) ^ 2 - Polynomial.C x) :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two hx
  have : Fact (Irreducible ((Polynomial.X : Polynomial K) ^ 2 - Polynomial.C x)) := ⟨hirr⟩
  have hmon : ((Polynomial.X : Polynomial K) ^ 2 - Polynomial.C x).Monic :=
    Polynomial.monic_X_pow_sub_C x (by norm_num)
  have hfin : Module.Finite K (AdjoinRoot ((Polynomial.X : Polynomial K) ^ 2 - Polynomial.C x)) :=
    (AdjoinRoot.powerBasis hmon.ne_zero).finite
  have : NumberField (AdjoinRoot ((Polynomial.X : Polynomial K) ^ 2 - Polynomial.C x)) :=
    NumberField.of_module_finite K _
  refine ⟨AdjoinRoot ((Polynomial.X : Polynomial K) ^ 2 - Polynomial.C x), inferInstance,
    inferInstance, inferInstance, ?_, AdjoinRoot.root _, ?_⟩
  · rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank]
    simp [AdjoinRoot.powerBasis_dim]
  · have := AdjoinRoot.eval₂_root ((Polynomial.X : Polynomial K) ^ 2 - Polynomial.C x)
    simp at this
    rw [AdjoinRoot.algebraMap_eq]; linear_combination this

end IntegerFactorization
