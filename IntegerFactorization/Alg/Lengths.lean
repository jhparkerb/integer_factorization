import IntegerFactorization.Prop23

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
  sorry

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
