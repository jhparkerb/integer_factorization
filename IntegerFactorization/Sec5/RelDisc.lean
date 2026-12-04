module

public import IntegerFactorization.Alg.ClassBound
public import IntegerFactorization.Alg.Lengths

@[expose] public section

/-!
# Lemma 5.1(2), discriminant part: ideal-theoretic helpers (PDF p. 42)

For `x ∈ K^×` whose valuation `ord_𝔓(x)` is even away from a nonzero integer `m`, there are
`α ∈ K^×` and `h ∈ 𝓞_K` with `h = x α²` and `|N(h)| ≤ |m|^d |Δ_K|`
(`x 𝓞_K = 𝔞 𝔟²`, Minkowski moves `𝔟` to an integral `𝔠`).
-/

namespace IntegerFactorization.RelDisc

open NumberField IsDedekindDomain ClassBound
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

theorem finite_odd (x : K) : {v : HeightOneSpectrum (𝓞 K) | Odd (ordO v x)}.Finite := by
  refine (Filter.eventually_cofinite.mp
    (FractionalIdeal.finite_factors (K := K)
      (FractionalIdeal.spanSingleton (𝓞 K)⁰ x))).subset ?_
  intro v hv h0
  have h1 : ordO v x = 0 := h0
  have h2 : Odd (ordO v x) := hv
  rw [h1] at h2
  exact absurd h2 (by simp)

/-- The squarefree part `𝔞 = ∏_{ord_𝔓(x) odd} 𝔓`. -/
noncomputable def sqfreePart (x : K) : Ideal (𝓞 K) :=
  ∏ v ∈ (finite_odd x).toFinset, v.asIdeal

theorem count_sqfreePart (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K v (sqfreePart x : FractionalIdeal (𝓞 K)⁰ K) =
      if Odd (ordO v x) then 1 else 0 := by
  classical
  unfold sqfreePart
  have : ((∏ w ∈ (finite_odd x).toFinset, w.asIdeal : Ideal (𝓞 K)) :
      FractionalIdeal (𝓞 K)⁰ K) =
      ∏ w ∈ (finite_odd x).toFinset, (w.asIdeal : FractionalIdeal (𝓞 K)⁰ K) :=
    map_prod (FractionalIdeal.coeIdealHom (𝓞 K)⁰ K) _ _
  rw [this, FractionalIdeal.count_prod K v _ _
    (fun w _ => FractionalIdeal.coeIdeal_ne_zero.mpr w.ne_bot)]
  simp_rw [FractionalIdeal.count_maximal]
  rw [Finset.sum_ite_eq' ]
  simp

/-- `x 𝓞_K = 𝔞 𝔟²` with `𝔞` squarefree, `𝔟 = ∏ 𝔓^{⌊ord_𝔓(x)/2⌋}` (PDF p. 42). -/
theorem span_eq_sqfree_mul_sq {x : K} (hx : x ≠ 0) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ x =
      (sqfreePart x : FractionalIdeal (𝓞 K)⁰ K) * sqrtIdeal x ^ 2 := by
  have hne : (sqfreePart x : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun v _ => v.ne_bot)
  have hb : sqrtIdeal x ^ 2 ≠ 0 := pow_ne_zero _ (sqrtIdeal_ne_zero x)
  refine count_ext (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) (mul_ne_zero hne hb)
    fun v => ?_
  rw [FractionalIdeal.count_mul K v hne hb, count_sqfreePart, FractionalIdeal.count_pow,
    count_sqrtIdeal, ← ordO_eq_count]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    push_cast; omega
  · rw [Int.not_odd_iff_even] at h
    obtain ⟨k, hk⟩ := h
    push_cast; omega

/-- Each prime `𝔓` with `ord_𝔓(x)` odd contains `m`, so `𝔞 ∣ m 𝓞_K`. -/
theorem sqfreePart_dvd {x : K} {m : 𝓞 K}
    (h : ∀ v : HeightOneSpectrum (𝓞 K), Odd (ordO v x) → m ∈ v.asIdeal) :
    sqfreePart x ∣ Ideal.span {m} := by
  refine Finset.prod_dvd_of_coprime ?_ fun v hv => ?_
  · intro v _ w _ hvw
    have hvw' : v.asIdeal ≠ w.asIdeal := fun e => hvw (HeightOneSpectrum.ext e)
    exact Ideal.isCoprime_iff_sup_eq.mpr
      (Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal hvw')
  · rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact h v (by simpa using hv)

/-- Minkowski: an integral ideal in the class of `𝔟 = sqrtIdeal x` of norm `≤ √|Δ_K|`, and
`c = 𝔟 · (α)` for some `α ∈ K^×` (PDF p. 42). -/
theorem exists_ideal_class (b : FractionalIdeal (𝓞 K)⁰ K) (hb : b ≠ 0) :
    ∃ (c : Ideal (𝓞 K)) (α : K), c ≠ ⊥ ∧ α ≠ 0 ∧
      (c : FractionalIdeal (𝓞 K)⁰ K) = b * FractionalIdeal.spanSingleton (𝓞 K)⁰ α ∧
      (Ideal.absNorm c : ℝ) ≤ √|(discr K : ℝ)| := by
  obtain ⟨c, hcC, hcN⟩ :=
    NumberField.exists_ideal_in_class_of_norm_le (K := K) (ClassGroup.mk K (Units.mk0 b hb))
  refine ⟨c, ?_⟩
  have hc0 : (c : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp c.2
  have hcf : ((c : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr hc0
  have h1 : ClassGroup.mk K (FractionalIdeal.mk0 K c * (Units.mk0 b hb)⁻¹) = 1 := by
    rw [map_mul, map_inv, ClassGroup.mk_mk0, hcC, mul_inv_cancel]
  rw [ClassGroup.mk_eq_one_iff] at h1
  obtain ⟨g, hg⟩ : ∃ g : K, (((FractionalIdeal.mk0 K c * (Units.mk0 b hb)⁻¹ :
      (FractionalIdeal (𝓞 K)⁰ K)ˣ)) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ g :=
    ⟨_, FractionalIdeal.eq_spanSingleton_of_principal _⟩
  rw [Units.val_mul, Units.val_inv_eq_inv_val, FractionalIdeal.coe_mk0, Units.val_mk0] at hg
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hg
    exact hcf (by simpa [hb] using hg)
  refine ⟨g, hc0, hg0, ?_, ?_⟩
  · rw [← hg, mul_comm, mul_assoc, inv_mul_cancel₀ hb, mul_one]
  · refine hcN.trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (minkowski_const_le_one K)

/-- `N(𝔞) ≤ |m|^d` for the squarefree part, when `m` lies in every odd prime. -/
theorem absNorm_sqfreePart_le {x : K} {m : ℤ} (hm : m ≠ 0)
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), Odd (ordO v x) → (m : 𝓞 K) ∈ v.asIdeal) :
    Ideal.absNorm (sqfreePart x) ≤ m.natAbs ^ Module.finrank ℚ K := by
  have h1 := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd (sqfreePart_dvd hS))
  rw [Ideal.absNorm_span_singleton, ← eq_intCast (algebraMap ℤ (𝓞 K)), Algebra.norm_algebraMap,
    RingOfIntegers.rank, Int.natAbs_pow] at h1
  exact Nat.le_of_dvd (pow_pos (Int.natAbs_pos.mpr hm) _) h1

/-- **L5.1(2), PDF p. 42**: if `ord_𝔓(x)` is even outside `m`, then `x α² = h ∈ 𝓞_K` with
`|N(h)| ≤ |m|^d |Δ_K|` (`h 𝓞_K = 𝔞 𝔠²`, `N(𝔞) ≤ |m|^d`, `N(𝔠)² ≤ |Δ_K|`). -/
theorem exists_integral_rep {x : K} (hx : x ≠ 0) {m : ℤ} (hm : m ≠ 0)
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), Odd (ordO v x) → (m : 𝓞 K) ∈ v.asIdeal) :
    ∃ α : K, α ≠ 0 ∧ ∃ h : 𝓞 K, h ≠ 0 ∧ (h : K) = x * α ^ 2 ∧
      |((Algebra.norm ℤ h : ℤ) : ℝ)| ≤ |(m : ℝ)| ^ Module.finrank ℚ K * |(discr K : ℝ)| := by
  obtain ⟨c, α, hc0, hα, hcα, hcN⟩ := exists_ideal_class (sqrtIdeal x) (sqrtIdeal_ne_zero x)
  refine ⟨α, hα, ?_⟩
  have hspan : FractionalIdeal.spanSingleton (𝓞 K)⁰ (x * α ^ 2) =
      ((sqfreePart x * c ^ 2 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [map_mul, map_pow, span_eq_sqfree_mul_sq hx, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.coeIdeal_pow, hcα]
    ring
  have hmem : x * α ^ 2 ∈ ((sqfreePart x * c ^ 2 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :=
    hspan ▸ FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ _
  obtain ⟨h, hhJ, hh⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hmem
  have hh' : (h : K) = x * α ^ 2 := hh
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hx (pow_ne_zero 2 hα) (by simpa using hh'.symm)
  refine ⟨h, hh0, hh', ?_⟩
  have hsp : Ideal.span {h} = sqfreePart x * c ^ 2 := by
    refine FractionalIdeal.coeIdeal_injective (K := K) ?_
    show ((Ideal.span {h} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
      ((sqfreePart x * c ^ 2 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
    rw [FractionalIdeal.coeIdeal_span_singleton, ← hspan]
    exact congrArg _ hh'
  have hN := congrArg Ideal.absNorm hsp
  rw [Ideal.absNorm_span_singleton, map_mul, map_pow] at hN
  have hA := absNorm_sqfreePart_le (x := x) hm hS
  have hC : ((Ideal.absNorm c : ℕ) : ℝ) ^ 2 ≤ |(discr K : ℝ)| := by
    calc ((Ideal.absNorm c : ℕ) : ℝ) ^ 2 ≤ √|(discr K : ℝ)| ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hcN 2
      _ = _ := Real.sq_sqrt (abs_nonneg _)
  have e : |((Algebra.norm ℤ h : ℤ) : ℝ)| =
      ((Ideal.absNorm (sqfreePart x) : ℕ) : ℝ) * ((Ideal.absNorm c : ℕ) : ℝ) ^ 2 := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, hN]
    push_cast
    rfl
  rw [e]
  have hA' : ((Ideal.absNorm (sqfreePart x) : ℕ) : ℝ) ≤ |(m : ℝ)| ^ Module.finrank ℚ K := by
    have : ((Ideal.absNorm (sqfreePart x) : ℕ) : ℝ) ≤ ((m.natAbs ^ Module.finrank ℚ K : ℕ) : ℝ) :=
      by exact_mod_cast hA
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs] at this
    exact this
  exact mul_le_mul hA' hC (by positivity) (by positivity)

open Lengths in
/-- Elements of `V_A^{(c)}` have even `ord_𝔓` at every `𝔓` over a prime `p ∤ c Δ̃`
(generalises `Lengths.even_ordO_of_mem_VA`, the case `c = 1`). -/
theorem even_ordO_of_mem_VA_c (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (c : ℕ)
    {x : Kˣ} (hx : x ∈ VA θ hθ c) (v : HeightOneSpectrum (𝓞 K)) (p : ℕ) (hp : p.Prime)
    (hd : ¬ (p : ℤ) ∣ discTilde θ) (hpc : ¬ p ∣ c) (hpv : (p : 𝓞 K) ∈ v.asIdeal) :
    Even (ordO v (x : K)) := by
  obtain ⟨-, ⟨hmaps, -, -⟩, -⟩ := (prop_2_5_1 θ hθ).2.2 p hp hd
  have hmax : (v.asIdeal.comap (monoOrder θ).val).IsMaximal :=
    (hmaps ⟨v.isPrime, v.ne_bot, hpv⟩).1
  have h := hx _ hmax (fun q hq hq𝔭 hqc => by
    have hqv : (q : 𝓞 K) ∈ v.asIdeal := by simpa using hq𝔭
    by_cases hqp : q = p
    · exact hpc (hqp ▸ hqc)
    · have hcop : IsCoprime (p : ℤ) (q : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hq).mpr (Ne.symm hqp))
      obtain ⟨a, b, hab⟩ := hcop.map (Int.castRingHom (𝓞 K))
      have : (1 : 𝓞 K) ∈ v.asIdeal := by
        rw [← hab]
        exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ (by simpa using hpv))
          (v.asIdeal.mul_mem_left _ (by simpa using hqv))
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this))
  rwa [lenK_eq_ordO θ hθ v p hp hd hpv hmax x.ne_zero] at h

end IntegerFactorization.RelDisc
