module

public import IntegerFactorization.Prop23
public import IntegerFactorization.Prop25
public import IntegerFactorization.Alg.ClassBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# Proposition 2.5 — monogenic length valuations and square-obstruction dimension
(PDF pp. 9–10, proof pp. 52–53) — items P2.5(1), P2.5(2)

Setting: `K` is a number field, `θ ∈ 𝓞_K` generates `K`, and `A = ℤ[θ] ⊆ 𝓞_K`. The
conductor inclusion `f̃′(θ)𝓞_K ⊆ A` is `deriv_mul_ringOfIntegers_mem_adjoin` (`Prop25.lean`).
-/

namespace IntegerFactorization

open NumberField Polynomial

variable {K : Type} [Field K] [NumberField K]

/-- The monogenic order `A = ℤ[θ] ⊆ 𝓞_K`. -/
abbrev monoOrder (θ : 𝓞 K) : Subalgebra ℤ (𝓞 K) := Algebra.adjoin ℤ {θ}

/-- Jordan–Hölder length `l_{𝔭,R}(x) = length_{R_𝔭}(R_𝔭 / x R_𝔭)` at a prime `𝔭` of a ring `R`. -/
noncomputable def lenAt {R : Type} [CommRing R] (𝔭 : Ideal R) (h𝔭 : 𝔭.IsPrime) (x : R) : ℕ∞ :=
  haveI := h𝔭
  Module.length (Localization.AtPrime 𝔭)
    (Localization.AtPrime 𝔭 ⧸ Ideal.span {algebraMap R (Localization.AtPrime 𝔭) x})

/-- The extension of `l_{𝔭,A}` to `K`, `l(a/b) = l(a) − l(b)` (`0` on `0`). That it is a
well-defined homomorphism `K^× → ℤ` is P2.5(1). -/
noncomputable def lenK (θ : 𝓞 K) (𝔭 : Ideal (monoOrder θ)) (h𝔭 : 𝔭.IsPrime) (x : K) : ℤ := by
  classical
  exact if h : ∃ ab : monoOrder θ × monoOrder θ, ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧
      x = ((ab.1 : 𝓞 K) : K) / ((ab.2 : 𝓞 K) : K) then
    ((lenAt 𝔭 h𝔭 h.choose.1).toNat : ℤ) - (lenAt 𝔭 h𝔭 h.choose.2).toNat
  else 0

/-- `Δ̃ = disc(f̃)`, `f̃ = minpoly_ℤ θ`. -/
noncomputable def discTilde (θ : 𝓞 K) : ℤ := (minpoly ℤ θ).discr

/-! ### Lengths via Mathlib's order of vanishing `Ring.ord` -/

namespace Lengths

variable (θ : 𝓞 K)

instance : IsNoetherianRing (monoOrder θ) :=
  have : Algebra.FiniteType ℤ (monoOrder θ) := by infer_instance
  Algebra.FiniteType.isNoetherianRing ℤ _

instance : Ring.DimensionLEOne (monoOrder θ) := Ring.DimensionLEOne.of_isIntegral ℤ _

variable (𝔭 : Ideal (monoOrder θ)) [h𝔭 : 𝔭.IsPrime]

instance : Ring.DimensionLEOne (Localization.AtPrime 𝔭) :=
  Ring.DimensionLEOne.localization (Localization.AtPrime 𝔭) (M := 𝔭.primeCompl)
    (fun _x hx => mem_nonZeroDivisors_of_ne_zero (fun h => hx (h ▸ 𝔭.zero_mem)))

instance : Ring.KrullDimLE 1 (Localization.AtPrime 𝔭) :=
  .mk₁' fun _ hI hI' ↦ hI'.isMaximal hI

theorem lenAt_eq_ord (x : monoOrder θ) :
    lenAt 𝔭 h𝔭 x = Ring.ord (Localization.AtPrime 𝔭) (algebraMap _ (Localization.AtPrime 𝔭) x) :=
  rfl

theorem algebraMap_mem_nzd {x : monoOrder θ} (hx : x ≠ 0) :
    algebraMap _ (Localization.AtPrime 𝔭) x ∈ nonZeroDivisors (Localization.AtPrime 𝔭) := by
  apply mem_nonZeroDivisors_of_ne_zero
  intro h
  apply hx
  exact IsLocalization.injective (Localization.AtPrime 𝔭)
    (M := 𝔭.primeCompl) (fun y hy => mem_nonZeroDivisors_of_ne_zero
      (fun h0 => hy (h0 ▸ 𝔭.zero_mem))) (h.trans (map_zero _).symm)

theorem lenAt_ne_top {x : monoOrder θ} (hx : x ≠ 0) : lenAt 𝔭 h𝔭 x ≠ ⊤ := by
  rw [lenAt_eq_ord]; exact Ring.ord_ne_top (algebraMap_mem_nzd θ 𝔭 hx)

theorem lenAt_mul {x y : monoOrder θ} (hy : y ≠ 0) :
    lenAt 𝔭 h𝔭 (x * y) = lenAt 𝔭 h𝔭 x + lenAt 𝔭 h𝔭 y := by
  rw [lenAt_eq_ord, lenAt_eq_ord, lenAt_eq_ord, map_mul]
  exact Ring.ord_mul _ (algebraMap_mem_nzd θ 𝔭 hy)

theorem lenAt_one : lenAt 𝔭 h𝔭 (1 : monoOrder θ) = 0 := by
  rw [lenAt_eq_ord, map_one, Ring.ord_one]

/-- `lenK` is computed by any representation `x = a/b`. -/
theorem lenK_eq {x : K} {a b : monoOrder θ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : x = ((a : 𝓞 K) : K) / ((b : 𝓞 K) : K)) :
    lenK θ 𝔭 h𝔭 x = ((lenAt 𝔭 h𝔭 a).toNat : ℤ) - (lenAt 𝔭 h𝔭 b).toNat := by
  classical
  have hex : ∃ ab : monoOrder θ × monoOrder θ, ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧
      x = ((ab.1 : 𝓞 K) : K) / ((ab.2 : 𝓞 K) : K) := ⟨(a, b), ha, hb, hx⟩
  unfold lenK
  rw [dite_eq_left hex]
  obtain ⟨ha', hb', hx'⟩ := hex.choose_spec
  set a' := hex.choose.1
  set b' := hex.choose.2
  -- `a b' = a' b`
  have hinj : Function.Injective (fun z : monoOrder θ => ((z : 𝓞 K) : K)) := by
    intro u v h
    exact Subtype.ext (RingOfIntegers.coe_injective h)
  have hK : ∀ z : monoOrder θ, z ≠ 0 → ((z : 𝓞 K) : K) ≠ 0 := by
    intro z hz h; apply hz; apply hinj; simpa using h
  have hcross : a * b' = a' * b := by
    apply hinj
    simp only [MulMemClass.coe_mul, map_mul]
    have := hx.symm.trans hx'
    rw [div_eq_div_iff (hK b hb) (hK b' hb')] at this
    push_cast
    linear_combination this
  have e := congrArg (lenAt 𝔭 h𝔭) hcross
  rw [lenAt_mul θ 𝔭 hb', lenAt_mul θ 𝔭 hb] at e
  have t1 := lenAt_ne_top θ 𝔭 ha
  have t2 := lenAt_ne_top θ 𝔭 hb
  have t3 := lenAt_ne_top θ 𝔭 ha'
  have t4 := lenAt_ne_top θ 𝔭 hb'
  have e' := congrArg ENat.toNat e
  rw [ENat.toNat_add t1 t4, ENat.toNat_add t3 t2] at e'
  omega

omit h𝔭 in
/-- Every `x ∈ K` has `d x ∈ ℤ[θ]` for some positive integer `d`. -/
theorem exists_den (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (x : K) :
    ∃ d : ℕ, 0 < d ∧ ∃ a : monoOrder θ, ((a : 𝓞 K) : K) = d * x := by
  have hx : x ∈ Algebra.adjoin ℚ {(θ : K)} := hθ ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff] at hy; subst hy
    exact ⟨1, one_pos, ⟨θ, Algebra.subset_adjoin rfl⟩, by simp⟩
  | algebraMap q =>
    refine ⟨q.den, q.den_pos, (q.num : monoOrder θ), ?_⟩
    simp only [map_intCast, eq_ratCast]
    rw [← Rat.cast_natCast, ← Rat.cast_mul, mul_comm, Rat.mul_den_eq_num]; simp
  | add y z _ _ hy hz =>
    obtain ⟨d1, hd1, a1, ha1⟩ := hy
    obtain ⟨d2, hd2, a2, ha2⟩ := hz
    refine ⟨d1 * d2, Nat.mul_pos hd1 hd2, (d2 : monoOrder θ) * a1 + (d1 : monoOrder θ) * a2, ?_⟩
    simp only [AddMemClass.coe_add, MulMemClass.coe_mul, map_add, map_mul, map_natCast, ha1, ha2]
    push_cast; ring
  | mul y z _ _ hy hz =>
    obtain ⟨d1, hd1, a1, ha1⟩ := hy
    obtain ⟨d2, hd2, a2, ha2⟩ := hz
    refine ⟨d1 * d2, Nat.mul_pos hd1 hd2, a1 * a2, ?_⟩
    simp only [MulMemClass.coe_mul, map_mul, ha1, ha2]
    push_cast; ring

omit h𝔭 in
theorem exists_rep (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) {x : K} (hx : x ≠ 0) :
    ∃ a b : monoOrder θ, a ≠ 0 ∧ b ≠ 0 ∧ x = ((a : 𝓞 K) : K) / ((b : 𝓞 K) : K) := by
  obtain ⟨d, hd, a, ha⟩ := exists_den θ hθ x
  have hd' : ((d : monoOrder θ) : 𝓞 K) = (d : 𝓞 K) := by simp
  refine ⟨a, (d : monoOrder θ), ?_, ?_, ?_⟩
  · intro h; rw [h] at ha; simp at ha
    rcases ha with h | h
    · omega
    · exact hx h
  · intro h
    have : ((d : monoOrder θ) : 𝓞 K) = 0 := by rw [h]; rfl
    rw [hd'] at this
    have : ((d : 𝓞 K) : K) = 0 := by rw [this]; rfl
    simp at this; omega
  · rw [ha, hd']; push_cast
    have : (d : K) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp

end Lengths

open Lengths

/-- **P2.5(1)**, multiplicativity of `lenK` on `K^×` (split out so that `VA` is a subgroup). -/
theorem lenK_mul (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (𝔭 : Ideal (monoOrder θ))
    (h𝔭 : 𝔭.IsMaximal) (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    lenK θ 𝔭 h𝔭.isPrime (x * y) = lenK θ 𝔭 h𝔭.isPrime x + lenK θ 𝔭 h𝔭.isPrime y := by
  have := h𝔭.isPrime
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_rep θ hθ hx
  obtain ⟨a', b', ha', hb', rfl⟩ := exists_rep θ hθ hy
  rw [lenK_eq θ 𝔭 ha hb rfl, lenK_eq θ 𝔭 ha' hb' rfl,
    lenK_eq θ 𝔭 (mul_ne_zero ha ha') (mul_ne_zero hb hb') (by
      simp only [MulMemClass.coe_mul, map_mul]; push_cast; field_simp),
    lenAt_mul θ 𝔭 ha', lenAt_mul θ 𝔭 hb',
    ENat.toNat_add (lenAt_ne_top θ 𝔭 ha) (lenAt_ne_top θ 𝔭 ha'),
    ENat.toNat_add (lenAt_ne_top θ 𝔭 hb) (lenAt_ne_top θ 𝔭 hb')]
  push_cast; ring

/-- **P2.5(1)**, `lenK(1) = 0`. -/
theorem lenK_one (θ : 𝓞 K) (_hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (𝔭 : Ideal (monoOrder θ))
    (h𝔭 : 𝔭.IsMaximal) : lenK θ 𝔭 h𝔭.isPrime 1 = 0 := by
  have := h𝔭.isPrime
  rw [lenK_eq θ 𝔭 (a := 1) (b := 1) one_ne_zero one_ne_zero (by simp)]
  simp

theorem lenK_inv (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (𝔭 : Ideal (monoOrder θ))
    (h𝔭 : 𝔭.IsMaximal) (x : K) (hx : x ≠ 0) :
    lenK θ 𝔭 h𝔭.isPrime x⁻¹ = -lenK θ 𝔭 h𝔭.isPrime x := by
  have h := lenK_mul θ hθ 𝔭 h𝔭 x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, lenK_one θ hθ 𝔭 h𝔭] at h
  omega

/-! ### P2.5(1) at primes `p ∤ Δ̃`: comparison with `𝓞_K` (PDF p. 52) -/

namespace Lengths

instance (θ : 𝓞 K) : Algebra.IsIntegral (monoOrder θ) (𝓞 K) :=
  Algebra.IsIntegral.tower_top ℤ

omit [NumberField K] in
/-- If `p ∤ Δ̃ = disc(f̃)` and `p ∈ 𝔓`, then `f̃′(θ) ∉ 𝔓`: from the Bézout identity
`u f̃ + v f̃′ = Res(f̃, f̃′) = ±Δ̃` evaluated at `θ`. -/
theorem deriv_not_mem (θ : 𝓞 K) (p : ℕ) (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discTilde θ)
    (𝔓 : Ideal (𝓞 K)) [h𝔓 : 𝔓.IsPrime] (hp𝔓 : (p : 𝓞 K) ∈ 𝔓) :
    aeval θ (derivative (minpoly ℤ θ)) ∉ 𝔓 := by
  intro hmem
  set f := minpoly ℤ θ with hf
  have hint : IsIntegral ℤ θ := RingOfIntegers.isIntegral θ
  have hmon : f.Monic := minpoly.monic hint
  have hdeg : 0 < f.natDegree := minpoly.natDegree_pos hint
  obtain ⟨u, v, -, -, huv⟩ := exists_mul_add_mul_eq_C_resultant f (derivative f)
    (m := f.natDegree) (n := f.natDegree - 1) le_rfl (natDegree_derivative_le f)
    (Or.inl hdeg.ne')
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hdeg), hmon.leadingCoeff, mul_one] at huv
  set c : ℤ := (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr with hc
  have h1 := congrArg (aeval θ) huv
  rw [map_add, map_mul, map_mul, show aeval θ f = 0 from minpoly.aeval ℤ θ, zero_mul, zero_add,
    aeval_C, algebraMap_int_eq, eq_intCast] at h1
  have hD : ((c : ℤ) : 𝓞 K) ∈ 𝔓 := by
    rw [← h1]; exact 𝔓.mul_mem_right _ hmem
  have hD' : ((f.discr : ℤ) : 𝓞 K) ∈ 𝔓 := by
    rw [hc, Int.cast_mul] at hD
    rcases neg_one_pow_eq_or ℤ (f.natDegree * (f.natDegree - 1) / 2) with h | h <;>
      rw [h] at hD
    · simpa using hD
    · simpa using hD
  have hcop : IsCoprime (p : ℤ) f.discr :=
    (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hd
  obtain ⟨a, b, hab⟩ := hcop
  have : ((a * p + b * f.discr : ℤ) : 𝓞 K) ∈ 𝔓 := by
    push_cast
    exact 𝔓.add_mem (𝔓.mul_mem_left _ (by exact_mod_cast hp𝔓)) (𝔓.mul_mem_left _ hD')
  rw [hab, Int.cast_one] at this
  exact h𝔓.ne_top ((Ideal.eq_top_iff_one _).mpr this)

omit [NumberField K] in
/-- A conductor element `s` (`s 𝓞_K ⊆ A`) outside `𝔓₂` separates primes with the same
contraction: `𝔓₁ ∩ A = 𝔓₂ ∩ A → 𝔓₁ ⊆ 𝔓₂`. -/
theorem le_of_comap_eq (θ : 𝓞 K) (s : monoOrder θ) (hs : ∀ y : 𝓞 K, (s : 𝓞 K) * y ∈ monoOrder θ)
    (𝔓₁ 𝔓₂ : Ideal (𝓞 K)) [h₂ : 𝔓₂.IsPrime] (hs₂ : (s : 𝓞 K) ∉ 𝔓₂)
    (h : 𝔓₁.comap (monoOrder θ).val = 𝔓₂.comap (monoOrder θ).val) : 𝔓₁ ≤ 𝔓₂ := by
  intro y hy
  have h1 : (⟨_, hs y⟩ : monoOrder θ) ∈ 𝔓₁.comap (monoOrder θ).val := 𝔓₁.mul_mem_left _ hy
  rw [h] at h1
  exact (h₂.mem_or_mem h1).resolve_left hs₂

omit [NumberField K] in
/-- With a conductor element `s ∉ 𝔓`, `𝓞_{K,𝔓}` is the localization of `A` at `𝔓 ∩ A`
(`A_{(p)} = 𝓞_{K,(p)}`, PDF p. 52). -/
theorem isLocalization_atPrime (θ : 𝓞 K) (s : monoOrder θ)
    (hs : ∀ y : 𝓞 K, (s : 𝓞 K) * y ∈ monoOrder θ)
    (𝔓 : Ideal (𝓞 K)) [h𝔓 : 𝔓.IsPrime] (hs𝔓 : (s : 𝓞 K) ∉ 𝔓) :
    IsLocalization (𝔓.comap (monoOrder θ).val).primeCompl (Localization.AtPrime 𝔓) := by
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    rw [IsScalarTower.algebraMap_apply (monoOrder θ) (𝓞 K)]
    exact IsLocalization.map_units (M := 𝔓.primeCompl) _ ⟨(y : 𝓞 K), hy⟩
  · intro z
    obtain ⟨⟨a, ⟨t, ht⟩⟩, hz⟩ := IsLocalization.surj 𝔓.primeCompl z
    refine ⟨⟨⟨_, hs a⟩, ⟨⟨_, hs t⟩, ?_⟩⟩, ?_⟩
    · show (s : 𝓞 K) * t ∉ 𝔓
      exact fun h => (h𝔓.mem_or_mem h).elim hs𝔓 ht
    · simp only [IsScalarTower.algebraMap_apply (monoOrder θ) (𝓞 K) (Localization.AtPrime 𝔓)]
      simp only at hz
      change z * algebraMap (𝓞 K) _ ((s : 𝓞 K) * t) = algebraMap (𝓞 K) _ ((s : 𝓞 K) * a)
      rw [map_mul, map_mul, ← hz]; ring
  · intro x y hxy
    refine ⟨1, ?_⟩
    simp only [IsScalarTower.algebraMap_apply (monoOrder θ) (𝓞 K) (Localization.AtPrime 𝔓)] at hxy
    have := IsLocalization.injective (Localization.AtPrime 𝔓) (M := 𝔓.primeCompl)
      (fun y hy => mem_nonZeroDivisors_of_ne_zero (fun h0 => hy (h0 ▸ 𝔓.zero_mem))) hxy
    rw [Subtype.ext this]

/-- Lengths of `R/(r)` are invariant under ring isomorphisms. -/
theorem length_quot_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (r : R) :
    Module.length R (R ⧸ Ideal.span {r}) = Module.length S (S ⧸ Ideal.span {e r}) := by
  let _ : Algebra R S := e.toRingHom.toAlgebra
  let f : R ≃ₐ[R] S := AlgEquiv.ofRingEquiv (f := e) (fun _ => rfl)
  have hIJ : Ideal.span {e r} = (Ideal.span {r}).map (f : R →+* S) := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  rw [(Ideal.quotientEquivAlg (Ideal.span {r}) (Ideal.span {e r}) f hIJ).toLinearEquiv.length_eq]
  exact Module.length_eq_of_surjective (S := R) (R := S) e.surjective

omit [NumberField K] in
theorem lenAt_comap_eq (θ : 𝓞 K) (s : monoOrder θ)
    (hs : ∀ y : 𝓞 K, (s : 𝓞 K) * y ∈ monoOrder θ)
    (𝔓 : Ideal (𝓞 K)) (h𝔓 : 𝔓.IsPrime) (hs𝔓 : (s : 𝓞 K) ∉ 𝔓) (x : monoOrder θ) :
    lenAt (𝔓.comap (monoOrder θ).val) (h𝔓.comap _) x = lenAt 𝔓 h𝔓 (x : 𝓞 K) := by
  have := isLocalization_atPrime θ s hs 𝔓 hs𝔓
  let e := IsLocalization.algEquiv (𝔓.comap (monoOrder θ).val).primeCompl
    (Localization.AtPrime (𝔓.comap (monoOrder θ).val)) (Localization.AtPrime 𝔓)
  have hx : e.toRingEquiv (algebraMap _ (Localization.AtPrime (𝔓.comap (monoOrder θ).val)) x) =
      algebraMap (𝓞 K) (Localization.AtPrime 𝔓) (x : 𝓞 K) := by
    change e (algebraMap _ _ x) = _
    rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply (monoOrder θ) (𝓞 K)]
    rfl
  have h := length_quot_ringEquiv e.toRingEquiv
    (algebraMap _ (Localization.AtPrime (𝔓.comap (monoOrder θ).val)) x)
  rw [hx] at h
  exact h

end Lengths

/-- **P2.5(1)** lengths are finite and additive on `A ∖ 0`, extend to homomorphisms `K^× → ℤ`,
and for `p ∤ Δ̃` agree with the lengths (= valuations) of `𝓞_K` under the bijection
`𝔓 ↦ 𝔓 ∩ A`. -/
theorem lenAt_mul_and_comap_eq (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (∀ (𝔭 : Ideal (monoOrder θ)) (h𝔭 : 𝔭.IsMaximal) (x y : monoOrder θ), x ≠ 0 → y ≠ 0 →
      lenAt 𝔭 h𝔭.isPrime x ≠ ⊤ ∧
      lenAt 𝔭 h𝔭.isPrime (x * y) = lenAt 𝔭 h𝔭.isPrime x + lenAt 𝔭 h𝔭.isPrime y) ∧
    (∀ (𝔭 : Ideal (monoOrder θ)) (h𝔭 : 𝔭.IsMaximal),
      (∀ x y : K, x ≠ 0 → y ≠ 0 →
        lenK θ 𝔭 h𝔭.isPrime (x * y) = lenK θ 𝔭 h𝔭.isPrime x + lenK θ 𝔭 h𝔭.isPrime y) ∧
      ∀ a : monoOrder θ, a ≠ 0 →
        (lenK θ 𝔭 h𝔭.isPrime ((a : 𝓞 K) : K) : ℤ) = (lenAt 𝔭 h𝔭.isPrime a).toNat) ∧
    ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ discTilde θ →
      let ι := (monoOrder θ).val
      Set.BijOn (fun 𝔓 : Ideal (𝓞 K) => 𝔓.comap ι)
        {𝔓 | 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ (p : 𝓞 K) ∈ 𝔓}
        {𝔭 | 𝔭.IsMaximal ∧ (p : monoOrder θ) ∈ 𝔭} ∧
      ∀ (𝔓 : Ideal (𝓞 K)) (h𝔓 : 𝔓.IsPrime), 𝔓 ≠ ⊥ → (p : 𝓞 K) ∈ 𝔓 →
        ∀ x : monoOrder θ, x ≠ 0 →
          lenAt (𝔓.comap ι) (h𝔓.comap ι) x = lenAt 𝔓 h𝔓 (x : 𝓞 K) := by
  refine ⟨fun 𝔭 h𝔭 x y hx hy => ?_, fun 𝔭 h𝔭 => ⟨fun x y hx hy => lenK_mul θ hθ 𝔭 h𝔭 x y hx hy,
    fun a ha => ?_⟩, fun p hp hd => ?_⟩
  · have := h𝔭.isPrime
    exact ⟨lenAt_ne_top θ 𝔭 hx, lenAt_mul θ 𝔭 hy⟩
  · have := h𝔭.isPrime
    rw [lenK_eq θ 𝔭 ha one_ne_zero (by simp), lenAt_one]
    simp
  · intro ι
    set s : monoOrder θ := ⟨_, mul_one (aeval θ (derivative (minpoly ℤ θ))) ▸
      deriv_mul_ringOfIntegers_mem_adjoin K θ hθ 1⟩
    have hs : ∀ y : 𝓞 K, (s : 𝓞 K) * y ∈ monoOrder θ :=
      deriv_mul_ringOfIntegers_mem_adjoin K θ hθ
    have hs𝔓 : ∀ 𝔓 : Ideal (𝓞 K), 𝔓.IsPrime → (p : 𝓞 K) ∈ 𝔓 → (s : 𝓞 K) ∉ 𝔓 := by
      intro 𝔓 h𝔓 hp𝔓
      have := deriv_not_mem θ p hp hd 𝔓 hp𝔓
      simpa [s] using this
    refine ⟨⟨?_, ?_, ?_⟩, fun 𝔓 h𝔓 _ hp𝔓 x _ => lenAt_comap_eq θ s hs 𝔓 h𝔓 (hs𝔓 𝔓 h𝔓 hp𝔓) x⟩
    · rintro 𝔓 ⟨h𝔓, h0, hp𝔓⟩
      have := h𝔓.isMaximal h0
      exact ⟨Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap (monoOrder θ) (𝓞 K))
        (algebraMap_isIntegral_iff.mpr inferInstance) 𝔓, by simpa [ι] using hp𝔓⟩
    · rintro 𝔓₁ ⟨h₁, -, hp₁⟩ 𝔓₂ ⟨h₂, -, hp₂⟩ h
      exact le_antisymm (le_of_comap_eq θ s hs 𝔓₁ 𝔓₂ (hs𝔓 𝔓₂ h₂ hp₂) h)
        (le_of_comap_eq θ s hs 𝔓₂ 𝔓₁ (hs𝔓 𝔓₁ h₁ hp₁) h.symm)
    · rintro 𝔭 ⟨h𝔭, hp𝔭⟩
      obtain ⟨𝔓, h𝔓, hcomap⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K) 𝔭
        (by
          intro x hx
          have : (x : 𝓞 K) = 0 := hx
          rw [show x = 0 from Subtype.ext this]; exact 𝔭.zero_mem)
      refine ⟨𝔓, ⟨h𝔓.isPrime, ?_, ?_⟩, hcomap⟩
      · rintro rfl
        rw [← hcomap] at hp𝔭
        have : (p : monoOrder θ) ∈ (⊥ : Ideal (𝓞 K)).comap ι := hp𝔭
        simp only [Ideal.mem_comap, Ideal.mem_bot, map_natCast, ι] at this
        exact hp.ne_zero (by exact_mod_cast this)
      · rw [← hcomap] at hp𝔭
        have : (p : monoOrder θ) ∈ 𝔓.comap ι := hp𝔭
        simpa [ι] using this


/-- `V_A^{(c)} = {x ∈ K^× : l_{𝔭,A}(x) even for every maximal 𝔭 of A with char(A/𝔭) ∤ c}`.
`c = 1` gives `V_A` (Prop 2.5(2)); `c = c_{ι,d}` gives the enlarged group `V′_A` of
Lemma 5.1(2). -/
def VA (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (c : ℕ) : Subgroup Kˣ where
  carrier := {x | ∀ (𝔭 : Ideal (monoOrder θ)) (h𝔭 : 𝔭.IsMaximal),
    (∀ p : ℕ, p.Prime → (p : monoOrder θ) ∈ 𝔭 → ¬ p ∣ c) → Even (lenK θ 𝔭 h𝔭.isPrime x)}
  mul_mem' := by
    intro x y hx hy 𝔭 h𝔭 hc
    rw [Units.val_mul, lenK_mul θ hθ 𝔭 h𝔭 _ _ x.ne_zero y.ne_zero]
    exact (hx 𝔭 h𝔭 hc).add (hy 𝔭 h𝔭 hc)
  one_mem' := by
    intro 𝔭 h𝔭 _
    rw [Units.val_one, lenK_one θ hθ 𝔭 h𝔭]
    exact ⟨0, rfl⟩
  inv_mem' := by
    intro x hx 𝔭 h𝔭 hc
    rw [Units.val_inv_eq_inv_val, lenK_inv θ hθ 𝔭 h𝔭 _ x.ne_zero]
    exact (hx 𝔭 h𝔭 hc).neg

/-- `V/(K^×)²` for a subgroup `V ≤ K^×` containing the squares. -/
abbrev modSquares (V : Subgroup Kˣ) : Type := V ⧸ (sqSub Kˣ).subgroupOf V

/-! ### P2.5(2) assembly (PDF pp. 52–53) -/

namespace Lengths

open ClassBound IsDedekindDomain

/-- For `𝔓 = v` over `p ∤ Δ̃`, `l_{𝔓∩A}` on `K^×` is `ord_𝔓` (P2.5(1) and `ord_eq_ordO`). -/
theorem lenK_eq_ordO (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (v : HeightOneSpectrum (𝓞 K)) (p : ℕ) (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discTilde θ)
    (hpv : (p : 𝓞 K) ∈ v.asIdeal) (hmax : (v.asIdeal.comap (monoOrder θ).val).IsMaximal)
    {x : K} (hx : x ≠ 0) :
    lenK θ _ hmax.isPrime x = ordO v x := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_rep θ hθ hx
  have := hmax.isPrime
  rw [lenK_eq θ _ ha hb rfl]
  obtain ⟨_, hlen⟩ := (lenAt_mul_and_comap_eq θ hθ).2.2 p hp hd
  have ha' : (a : 𝓞 K) ≠ 0 := fun h => ha (Subtype.ext h)
  have hb' : (b : 𝓞 K) ≠ 0 := fun h => hb (Subtype.ext h)
  have hK : ∀ z : 𝓞 K, z ≠ 0 → (z : K) ≠ 0 := fun z hz h => hz (by exact_mod_cast h)
  rw [hlen v.asIdeal v.isPrime v.ne_bot hpv a ha, hlen v.asIdeal v.isPrime v.ne_bot hpv b hb]
  have e1 := ord_eq_ordO v ha'
  have e2 := ord_eq_ordO v hb'
  change ((Ring.ord _ _).toNat : ℤ) - ((Ring.ord _ _).toNat : ℤ) = _
  rw [e1, e2]
  have hm := ordO_mul v (div_ne_zero (hK _ ha') (hK _ hb')) (hK _ hb')
  rw [div_mul_cancel₀ _ (hK _ hb')] at hm
  omega

/-- Elements of `V_A` have even `ord_𝔓` at every `𝔓` over a prime `p ∤ Δ̃`. -/
theorem even_ordO_of_mem_VA (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {x : Kˣ} (hx : x ∈ VA θ hθ 1) (v : HeightOneSpectrum (𝓞 K)) (p : ℕ) (hp : p.Prime)
    (hd : ¬ (p : ℤ) ∣ discTilde θ) (hpv : (p : 𝓞 K) ∈ v.asIdeal) : Even (ordO v (x : K)) := by
  obtain ⟨⟨hmaps, -, -⟩, -⟩ := (lenAt_mul_and_comap_eq θ hθ).2.2 p hp hd
  have hmax : (v.asIdeal.comap (monoOrder θ).val).IsMaximal :=
    (hmaps ⟨v.isPrime, v.ne_bot, hpv⟩).1
  have h := hx _ hmax (fun q hq _ h1 => hq.one_lt.ne' (Nat.eq_one_of_dvd_one h1))
  rwa [lenK_eq_ordO θ hθ v p hp hd hpv hmax x.ne_zero] at h

/-- `S_Δ̃ = {𝔓 : 𝔓 ∣ Δ̃ 𝓞_K}`. -/
def Sbad (θ : 𝓞 K) : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ discTilde θ ∧ (p : 𝓞 K) ∈ v.asIdeal}

/-- `|S_Δ̃| ≤ d ω(|Δ̃|)` (PDF p. 52). -/
theorem Sbad_card (θ : 𝓞 K) (hD : discTilde θ ≠ 0) :
    (Sbad θ).Finite ∧
    (Sbad θ).ncard ≤ Module.finrank ℚ K * (discTilde θ).natAbs.primeFactors.card := by
  have hsub : Sbad θ = ⋃ p ∈ (discTilde θ).natAbs.primeFactors,
      {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal} := by
    ext v
    simp only [Sbad, Set.mem_ofPred_eq, Set.mem_iUnion, Nat.mem_primeFactors, exists_prop]
    constructor
    · rintro ⟨p, hp, hpd, hpv⟩
      exact ⟨p, ⟨hp, Int.natCast_dvd.mp hpd, Int.natAbs_ne_zero.mpr hD⟩, hpv⟩
    · rintro ⟨p, ⟨hp, hpd, -⟩, hpv⟩
      exact ⟨p, hp, Int.natCast_dvd.mpr hpd, hpv⟩
  rw [hsub]
  refine ⟨Set.Finite.biUnion (Finset.finite_toSet _) fun p hp =>
    (ncard_primes_over_le p (Nat.prime_of_mem_primeFactors hp)).1, ?_⟩
  refine (Finset.set_ncard_biUnion_le _ _).trans ?_
  rw [mul_comm]
  exact Finset.sum_le_card_nsmul _ _ _ fun p hp =>
    (ncard_primes_over_le p (Nat.prime_of_mem_primeFactors hp)).2

/-- `x ↦ (ord_𝔓(x) mod 2)_{𝔓 ∈ S_Δ̃}`. -/
noncomputable def parMap (θ : 𝓞 K) : Kˣ →* Multiplicative (Sbad θ → ZMod 2) where
  toFun x := Multiplicative.ofAdd fun v => ((ordO v.1 (x : K) : ℤ) : ZMod 2)
  map_one' := by
    ext v; simp [ordO, FractionalIdeal.count_one]
  map_mul' x y := by
    ext v
    rw [toAdd_mul, Units.val_mul]
    simp only [toAdd_ofAdd, Pi.add_apply]
    rw [ordO_mul v.1 x.ne_zero y.ne_zero, Int.cast_add]

/-- The final numeric step: `2^{d ω} · h_K · 2^d ≤ 2^{2d log₂(|Δ̃|+4)+d}` given
`2^ω ≤ |Δ̃|` and `h_K ≤ √|Δ̃|^{d+1}`. -/
theorem final_arith (d ω : ℕ) (hd : 1 ≤ d) (D h : ℝ) (hD : 1 ≤ D) (hω : (2 : ℝ) ^ ω ≤ D)
    (hh : h ≤ √D ^ (d + 1)) (hh0 : 0 ≤ h) :
    (2 : ℝ) ^ (d * ω) * h * 2 ^ d ≤ 2 ^ (2 * d * Real.logb 2 (D + 4) + d) := by
  have hD4 : 0 < D + 4 := by linarith
  have hR : (2 : ℝ) ^ (2 * d * Real.logb 2 (D + 4) + d) = (D + 4) ^ (2 * d) * 2 ^ d := by
    rw [Real.rpow_add (by norm_num), mul_comm (2 * (d : ℝ)), Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hD4]
    norm_cast
  rw [hR]
  have h1 : (2 : ℝ) ^ (d * ω) ≤ (D + 4) ^ d := by
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (hω.trans (by linarith)) _
  have hs1 : 1 ≤ √D := Real.one_le_sqrt.mpr hD
  have h2 : h ≤ (D + 4) ^ d := by
    refine hh.trans ?_
    calc √D ^ (d + 1) ≤ √D ^ (2 * d) := pow_le_pow_right₀ hs1 (by omega)
      _ = D ^ d := by rw [pow_mul, Real.sq_sqrt (by linarith)]
      _ ≤ (D + 4) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) _
  have : (2 : ℝ) ^ (d * ω) * h ≤ (D + 4) ^ (2 * d) := by
    rw [two_mul, pow_add]
    exact mul_le_mul h1 h2 hh0 (by positivity)
  exact mul_le_mul_of_nonneg_right this (by positivity)

/-- `2^{ω(n)} ≤ n`. -/
theorem two_pow_card_primeFactors_le {n : ℕ} (hn : n ≠ 0) : 2 ^ n.primeFactors.card ≤ n := by
  calc 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

end Lengths

open ClassBound

/-- **P2.5(2)** `(K^×)² ⊆ V_A` and `dim_{𝔽₂} V_A/(K^×)² ≤ 2d log₂(|Δ̃| + 4) + d`, stated as
`#(V_A/(K^×)²) ≤ 2^{2d log₂(|Δ̃|+4) + d}`. -/
theorem sqSub_le_VA_and_card_modSquares_le (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    sqSub Kˣ ≤ VA θ hθ 1 ∧ Finite (modSquares (VA θ hθ 1)) ∧
    (Nat.card (modSquares (VA θ hθ 1)) : ℝ) ≤
      2 ^ (2 * Module.finrank ℚ K * Real.logb 2 (|(discTilde θ : ℝ)| + 4) +
        Module.finrank ℚ K) := by
  classical
  have hsq : sqSub Kˣ ≤ VA θ hθ 1 := by
    intro x hx 𝔭 h𝔭 _
    obtain ⟨z, rfl⟩ := mem_sqSub.mp hx
    rw [Units.val_pow_eq_pow_val, pow_two, lenK_mul θ hθ 𝔭 h𝔭 _ _ z.ne_zero z.ne_zero]
    exact ⟨_, rfl⟩
  refine ⟨hsq, ?_⟩
  have hDK := abs_discr_le θ hθ
  have hD0 : discTilde θ ≠ 0 := by
    intro h
    unfold discTilde at h
    rw [h, abs_zero, abs_nonpos_iff] at hDK
    exact NumberField.discr_ne_zero K hDK
  obtain ⟨hSfin, hScard⟩ := Sbad_card θ hD0
  haveI : Finite (Sbad θ) := hSfin.to_subtype
  set sq := sqSub Kˣ with hsq_def
  set VA1 := VA θ hθ 1 with hVA1
  set W1 : Subgroup Kˣ := VA1 ⊓ (parMap θ).ker with hW1
  set W2 : Subgroup Kˣ := (clMap (K := K)).ker.map (VO K).subtype with hW2
  have hsqW2 : sq ≤ W2 := by
    intro x hx
    obtain ⟨z, rfl⟩ := mem_sqSub.mp hx
    exact ⟨⟨z ^ 2, sq_mem_VO z⟩, clMap_sq z, rfl⟩
  have hW2VO : W2 ≤ VO K := Subgroup.map_subtype_le _
  have hsqW1 : sq ≤ W1 := by
    intro x hx
    refine ⟨hsq hx, ?_⟩
    obtain ⟨z, rfl⟩ := mem_sqSub.mp hx
    change parMap θ (z ^ 2) = 1
    ext v
    show (((ordO v.1 ((z ^ 2 : Kˣ) : K)) : ℤ) : ZMod 2) = 0
    rw [Units.val_pow_eq_pow_val, pow_two, ordO_mul v.1 z.ne_zero z.ne_zero, ← two_mul,
      Int.cast_mul]
    exact mul_eq_zero_of_left (by decide) _
  have hW1VO : W1 ≤ VO K := by
    rintro x ⟨hxA, hxk⟩ v
    by_cases hv : v ∈ Sbad θ
    · have h0 := congrFun (congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hxk)) ⟨v, hv⟩
      simp only [parMap, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one,
        Pi.zero_apply] at h0
      exact even_iff_two_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0)
    · obtain ⟨p, hp, hpv⟩ := exists_prime_mem v
      exact even_ordO_of_mem_VA θ hθ hxA v p hp (fun h => hv ⟨p, hp, h, hpv⟩) hpv
  -- `[W₂ : (K^×)²] ≤ 2^d`
  obtain ⟨T, hTcard, hT⟩ := units_cover K
  obtain ⟨hcov0, hcov⟩ := relIndex_le_of_cover hsqW2
    (T.image (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K))) (by
      rintro g ⟨⟨g', hg'⟩, hker, rfl⟩
      obtain ⟨u, z, hz⟩ := exists_unit_of_clMap ⟨g', hg'⟩ hker
      obtain ⟨t, ht, w, rfl⟩ := hT u
      refine ⟨Units.map _ t, Finset.mem_image_of_mem _ ht, mem_sqSub.mpr
        ⟨Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) w * z, ?_⟩⟩
      simp only [Subgroup.coe_subtype] at hz ⊢
      rw [hz, map_mul, map_pow]
      rw [mul_pow]; group)
  -- `[V_𝓞 : W₂] ≤ h_K`
  obtain ⟨hcl0, hcl⟩ := relIndex_ker_le (VO K) (clMap (K := K))
  -- `[V_A : W₁] ≤ 2^{|S|}`
  obtain ⟨hpar0, hpar⟩ := relIndex_ker_le VA1 ((parMap θ).comp VA1.subtype)
  have hW1eq : (((parMap θ).comp VA1.subtype).ker).map VA1.subtype = W1 := by
    ext x
    simp only [Subgroup.mem_map, MonoidHom.mem_ker, MonoidHom.coe_comp, Subgroup.coe_subtype,
      Function.comp_apply, hW1, Subgroup.mem_inf]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩
  rw [hW1eq] at hpar0 hpar
  have hVO : sq.relIndex (VO K) = sq.relIndex W2 * W2.relIndex (VO K) :=
    (Subgroup.relIndex_mul_relIndex sq W2 (VO K) hsqW2 hW2VO).symm
  have hVO0 : sq.relIndex (VO K) ≠ 0 := by rw [hVO]; exact mul_ne_zero hcov0 hcl0
  have hW1le : sq.relIndex W1 ≤ sq.relIndex (VO K) := Subgroup.relIndex_le_of_le_right hW1VO hVO0
  have hW10 : sq.relIndex W1 ≠ 0 := fun h => hVO0 (Subgroup.relIndex_eq_zero_of_le_right hW1VO h)
  have hVA : sq.relIndex VA1 = sq.relIndex W1 * W1.relIndex VA1 :=
    (Subgroup.relIndex_mul_relIndex sq W1 VA1 hsqW1 inf_le_left).symm
  have hcard : Nat.card (modSquares VA1) = sq.relIndex VA1 := rfl
  have hc0 : Nat.card (modSquares VA1) ≠ 0 := by
    rw [hcard, hVA]; exact mul_ne_zero hW10 hpar0
  refine ⟨Nat.finite_of_card_ne_zero hc0, ?_⟩
  -- numeric bounds
  have hClass : Nat.card (ClassGroup (𝓞 K)) = classNumber K := Nat.card_eq_fintype_card
  have hMcard : Nat.card (Multiplicative (Sbad θ → ZMod 2)) = 2 ^ (Sbad θ).ncard := by
    show Nat.card (Sbad θ → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_coe_set_eq]
  have hTc : (T.image (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K))).card ≤
      2 ^ Module.finrank ℚ K := (Finset.card_image_le).trans hTcard
  have hnat : Nat.card (modSquares VA1) ≤
      2 ^ (Module.finrank ℚ K * (discTilde θ).natAbs.primeFactors.card) * classNumber K *
        2 ^ Module.finrank ℚ K := by
    rw [hcard, hVA]
    calc sq.relIndex W1 * W1.relIndex VA1
        ≤ (2 ^ Module.finrank ℚ K * classNumber K) *
            2 ^ (Module.finrank ℚ K * (discTilde θ).natAbs.primeFactors.card) := by
          apply Nat.mul_le_mul
          · refine hW1le.trans ?_
            rw [hVO]
            exact Nat.mul_le_mul (hcov.trans hTc) (hClass ▸ hcl)
          · refine hpar.trans ?_
            rw [hMcard]
            exact Nat.pow_le_pow_right (by norm_num) hScard
      _ = _ := by ring
  have hd1 : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hDabs : (1 : ℝ) ≤ |(discTilde θ : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hD0
  have hω : (2 : ℝ) ^ (discTilde θ).natAbs.primeFactors.card ≤ |(discTilde θ : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast two_pow_card_primeFactors_le (Int.natAbs_ne_zero.mpr hD0)
  have hh : (classNumber K : ℝ) ≤ √|(discTilde θ : ℝ)| ^ (Module.finrank ℚ K + 1) := by
    refine (classNumber_le K).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt ?_) _)
    rw [← Int.cast_abs, ← Int.cast_abs]; exact_mod_cast hDK
  calc (Nat.card (modSquares VA1) : ℝ)
      ≤ (2 : ℝ) ^ (Module.finrank ℚ K * (discTilde θ).natAbs.primeFactors.card) *
          classNumber K * 2 ^ Module.finrank ℚ K := by exact_mod_cast hnat
    _ ≤ _ := final_arith _ _ hd1 _ _ hDabs hω hh (Nat.cast_nonneg _)

/-! ### Propositions 2.5(1) and 2.5(2) in the paper's form -/

/-- Every element of `V/(V ∩ (K^×)²)` squares to `1`. -/
theorem modSquares_sq_eq_one (V : Subgroup Kˣ) (q : modSquares V) : q ^ 2 = 1 := by
  induction q using QuotientGroup.induction_on with
  | H v =>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact mem_sqSub.2 ⟨(v : Kˣ), rfl⟩

/-- `V/(V ∩ (K^×)²)` as an `𝔽₂`-vector space (written additively). -/
noncomputable instance modSquaresModule (V : Subgroup Kˣ) :
    Module (ZMod 2) (Additive (modSquares V)) :=
  AddCommGroup.zmodModule (n := 2) (G := Additive (modSquares V)) fun x => by
    change Additive.ofMul (Additive.toMul x ^ 2) = 0
    rw [modSquares_sq_eq_one]; rfl

/-- `dim_{𝔽₂} V/(V ∩ (K^×)²)`; for `V ⊇ (K^×)²` this is `dim_{𝔽₂} V/(K^×)²`. -/
noncomputable def dimF2Sq (V : Subgroup Kˣ) : ℕ :=
  Module.finrank (ZMod 2) (Additive (modSquares V))

/-- A finite `𝔽₂`-space has `2^{dim}` elements. -/
theorem card_modSquares_eq (V : Subgroup Kˣ) [Finite (modSquares V)] :
    Nat.card (modSquares V) = 2 ^ dimF2Sq V := by
  have : Finite (Additive (modSquares V)) := inferInstanceAs (Finite (modSquares V))
  have : Module.Finite (ZMod 2) (Additive (modSquares V)) := Module.Finite.of_finite
  have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive (modSquares V))
  rw [Nat.card_zmod] at h
  exact h

/-- `dim ≤ X` from `|V/(V ∩ (K^×)²)| ≤ 2^X`. -/
theorem dimF2Sq_le_of_card_le (V : Subgroup Kˣ) [Finite (modSquares V)] {X : ℝ}
    (h : (Nat.card (modSquares V) : ℝ) ≤ 2 ^ X) : (dimF2Sq V : ℝ) ≤ X := by
  rw [card_modSquares_eq] at h
  push_cast at h
  rwa [← Real.rpow_natCast, Real.rpow_le_rpow_left_iff (by norm_num)] at h

/-- `|V/(V ∩ (K^×)²)| ≤ 2^X` from `dim ≤ X`. -/
theorem card_le_of_dimF2Sq_le (V : Subgroup Kˣ) [Finite (modSquares V)] {X : ℝ}
    (h : (dimF2Sq V : ℝ) ≤ X) : (Nat.card (modSquares V) : ℝ) ≤ 2 ^ X := by
  rw [card_modSquares_eq]
  push_cast
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- **Proposition 2.5(1)** (PDF p. 10), for the monogenic order `A = ℤ[θ]` of a number field `K`
generated by `θ ∈ 𝓞_K` (the paper's `K = ℚ(α_rt)`, `θ = a_d α_rt` is the case
`f̃ = minpoly_ℤ θ`): for every maximal `𝔭` of `A`, the Jordan–Hölder length `l_{𝔭,A}` is finite
and additive on `A ∖ {0}`, and extends uniquely to a homomorphism `l_{𝔭,A} : K^× → ℤ` (`lenK`:
it is additive on `K^×` and agrees with `l_{𝔭,A}` on `A ∖ {0}`, and every such map is `lenK`).
For every prime `p ∤ Δ̃`: `A ⊗ ℤ_(p) = 𝓞_K ⊗ ℤ_(p)` (every `y ∈ 𝓞_K` has `m y ∈ A` for an
integer `m` prime to `p`), the maximal ideals of `A` containing `p` biject with the primes
`𝔓 ∣ p𝓞_K` (`𝔓 ↦ 𝔓 ∩ A`), and `l_{𝔓 ∩ A, A} = ord_𝔓` on `K^×`. -/
theorem prop_2_5_1 (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (∀ (𝔭 : Ideal (monoOrder θ)) (h𝔭 : 𝔭.IsMaximal) (x y : monoOrder θ), x ≠ 0 → y ≠ 0 →
      lenAt 𝔭 h𝔭.isPrime x ≠ ⊤ ∧
      lenAt 𝔭 h𝔭.isPrime (x * y) = lenAt 𝔭 h𝔭.isPrime x + lenAt 𝔭 h𝔭.isPrime y) ∧
    (∀ (𝔭 : Ideal (monoOrder θ)) (h𝔭 : 𝔭.IsMaximal),
      (∀ x y : K, x ≠ 0 → y ≠ 0 →
        lenK θ 𝔭 h𝔭.isPrime (x * y) = lenK θ 𝔭 h𝔭.isPrime x + lenK θ 𝔭 h𝔭.isPrime y) ∧
      (∀ a : monoOrder θ, a ≠ 0 →
        lenK θ 𝔭 h𝔭.isPrime ((a : 𝓞 K) : K) = (lenAt 𝔭 h𝔭.isPrime a).toNat) ∧
      ∀ φ : K → ℤ, (∀ x y : K, x ≠ 0 → y ≠ 0 → φ (x * y) = φ x + φ y) →
        (∀ a : monoOrder θ, a ≠ 0 → φ ((a : 𝓞 K) : K) = (lenAt 𝔭 h𝔭.isPrime a).toNat) →
        ∀ x : K, x ≠ 0 → φ x = lenK θ 𝔭 h𝔭.isPrime x) ∧
    ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ discTilde θ →
      (∀ y : 𝓞 K, ∃ m : ℕ, ¬ p ∣ m ∧ (m : 𝓞 K) * y ∈ monoOrder θ) ∧
      Set.BijOn (fun 𝔓 : Ideal (𝓞 K) => 𝔓.comap (monoOrder θ).val)
        {𝔓 | 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ (p : 𝓞 K) ∈ 𝔓}
        {𝔭 | 𝔭.IsMaximal ∧ (p : monoOrder θ) ∈ 𝔭} ∧
      ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)), (p : 𝓞 K) ∈ v.asIdeal →
        ∀ (hmax : (v.asIdeal.comap (monoOrder θ).val).IsMaximal) (x : K), x ≠ 0 →
          lenK θ _ hmax.isPrime x = ClassBound.ordO v x := by
  obtain ⟨h1, h2, h3⟩ := lenAt_mul_and_comap_eq θ hθ
  refine ⟨h1, fun 𝔭 h𝔭 => ⟨(h2 𝔭 h𝔭).1, (h2 𝔭 h𝔭).2, fun φ hφ hφA x hx => ?_⟩,
    fun p hp hd => ⟨fun y => ?_, (h3 p hp hd).1,
      fun v hpv hmax x hx => lenK_eq_ordO θ hθ v p hp hd hpv hmax hx⟩⟩
  · obtain ⟨a, b, ha, hb, rfl⟩ := exists_rep θ hθ hx
    have := h𝔭.isPrime
    have hb' : ((b : 𝓞 K) : K) ≠ 0 := fun h => hb (Subtype.ext (by exact_mod_cast h))
    have ha' : ((a : 𝓞 K) : K) ≠ 0 := fun h => ha (Subtype.ext (by exact_mod_cast h))
    have e := hφ _ _ (div_ne_zero ha' hb') hb'
    rw [div_mul_cancel₀ _ hb', hφA a ha, hφA b hb] at e
    rw [lenK_eq θ 𝔭 ha hb rfl]
    omega
  · -- `m = |N(f̃′(θ))| = |Δ̃|` lies in `f̃′(θ) 𝓞_K`, and `f̃′(θ) 𝓞_K ⊆ A`
    set s : 𝓞 K := aeval θ (derivative (minpoly ℤ θ))
    have hm := Ideal.absNorm_mem (Ideal.span {s})
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hm
    refine ⟨Ideal.absNorm (Ideal.span {s}), fun hpm => hd ?_, ?_⟩
    · rw [Ideal.absNorm_span_singleton] at hpm
      have habs := ClassBound.abs_norm_deriv θ hθ
      have : (p : ℤ) ∣ |Algebra.norm ℤ s| := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast hpm
      rw [habs] at this
      exact (dvd_abs _ _).1 this
    · rw [← ht, mul_comm t, mul_assoc]
      exact deriv_mul_ringOfIntegers_mem_adjoin K θ hθ (t * y)

/-- **Proposition 2.5(2)** (PDF p. 10), in the setting of `prop_2_5_1`:
`V_A = {x ∈ K^× : l_{𝔭,A}(x) ≡ 0 (mod 2) ∀ 𝔭 ∈ Max(A)}` (`VA θ hθ 1`) contains `(K^×)²`,
`dim_{𝔽₂} V_A/(K^×)² ≤ 2d log₂(|Δ̃| + 4) + d` (`d = [K : ℚ]`; the quotient is finite), and
`f̃′(θ) 𝓞_K ⊆ A`. -/
theorem prop_2_5_2 (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    sqSub Kˣ ≤ VA θ hθ 1 ∧ Finite (modSquares (VA θ hθ 1)) ∧
    (dimF2Sq (VA θ hθ 1) : ℝ) ≤
      2 * Module.finrank ℚ K * Real.logb 2 (|(discTilde θ : ℝ)| + 4) + Module.finrank ℚ K ∧
    ∀ y : 𝓞 K, aeval θ (derivative (minpoly ℤ θ)) * y ∈ monoOrder θ := by
  obtain ⟨hsq, hfin, hcard⟩ := sqSub_le_VA_and_card_modSquares_le θ hθ
  exact ⟨hsq, hfin, dimF2Sq_le_of_card_le _ hcard,
    deriv_mul_ringOfIntegers_mem_adjoin K θ hθ⟩

end IntegerFactorization
