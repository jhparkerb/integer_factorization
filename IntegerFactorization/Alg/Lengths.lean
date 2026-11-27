import IntegerFactorization.Prop23
import IntegerFactorization.Prop25

/-!
# Proposition 2.5 — monogenic length valuations and square-obstruction dimension
(`paper.txt:566–592`, proof `4325–4400`) — items P2.5(1), P2.5(2)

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
    (fun x hx => mem_nonZeroDivisors_of_ne_zero (fun h => hx (h ▸ 𝔭.zero_mem)))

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
  rw [dif_pos hex]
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
theorem lenK_one (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (𝔭 : Ideal (monoOrder θ))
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

/-! ### P2.5(1) at primes `p ∤ Δ̃`: comparison with `𝓞_K` (`paper.txt:4330–4333`, PDF p. 52) -/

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
(`A_{(p)} = 𝓞_{K,(p)}`, `paper.txt:4332`). -/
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
theorem prop_2_5_1 (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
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

/-- **P2.5(2)** `(K^×)² ⊆ V_A` and `dim_{𝔽₂} V_A/(K^×)² ≤ 2d log₂(|Δ̃| + 4) + d`, stated as
`#(V_A/(K^×)²) ≤ 2^{2d log₂(|Δ̃|+4) + d}`. -/
theorem prop_2_5_2 (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    sqSub Kˣ ≤ VA θ hθ 1 ∧ Finite (modSquares (VA θ hθ 1)) ∧
    (Nat.card (modSquares (VA θ hθ 1)) : ℝ) ≤
      2 ^ (2 * Module.finrank ℚ K * Real.logb 2 (|(discTilde θ : ℝ)| + 4) +
        Module.finrank ℚ K) := by
  sorry

end IntegerFactorization
