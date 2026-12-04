module

public import Mathlib.Algebra.AffineMonoid.Basic
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.RamificationInertia.Basic
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Adjoin.PowerBasis
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Presheaf
public import IntegerFactorization.Prop25

@[expose] public section

/-!
# Number-field inputs for P2.5(2) (PDF pp. 52–53)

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
  classical
  let f : (T.subtype (· ∈ V)) → V ⧸ H.subgroupOf V := fun t => QuotientGroup.mk (t.1 : V)
  have hf : Function.Surjective f := by
    rintro ⟨q⟩
    obtain ⟨t, ht, htg⟩ := hT q.1 q.2
    have htV : t ∈ V := by
      have : t = q.1 * (t⁻¹ * q.1)⁻¹ := by group
      rw [this]; exact V.mul_mem q.2 (V.inv_mem (hHV htg))
    refine ⟨⟨⟨t, htV⟩, Finset.mem_subtype.mpr ht⟩, ?_⟩
    change (QuotientGroup.mk _ : V ⧸ H.subgroupOf V) = QuotientGroup.mk q
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    simpa using htg
  have hfin : Finite (V ⧸ H.subgroupOf V) := Finite.of_surjective f hf
  refine ⟨?_, ?_⟩
  · exact Nat.card_pos.ne'
  · calc H.relIndex V = Nat.card (V ⧸ H.subgroupOf V) := rfl
      _ ≤ Nat.card (T.subtype (· ∈ V)) := Nat.card_le_card_of_surjective f hf
      _ = (T.subtype (· ∈ V)).card := Nat.card_eq_card_toFinset _ |>.trans (by simp)
      _ ≤ T.card := (Finset.card_subtype _ _).trans_le (Finset.card_filter_le _ _)

/-- The kernel of a homomorphism `V → M`, `M` finite, has index `≤ #M` in `V`. -/
theorem relIndex_ker_le {M : Type*} [Group M] [Finite M] (V : Subgroup G) (f : V →* M) :
    ((f.ker).map V.subtype).relIndex V ≠ 0 ∧ ((f.ker).map V.subtype).relIndex V ≤ Nat.card M := by
  have h : ((f.ker).map V.subtype).relIndex V = f.ker.index := by
    rw [Subgroup.relIndex, Subgroup.subgroupOf,
        Subgroup.comap_map_eq_self_of_injective V.subtype_injective]
  rw [h, Subgroup.index_ker]
  refine ⟨Nat.card_pos.ne', Nat.card_le_card_of_injective _ Subtype.val_injective⟩

end Group

variable {K : Type} [Field K] [NumberField K]

/-! ### Valuations of `𝓞_K` -/

/-- `ord_v(x)`, the exponent of `v` in the fractional ideal `x 𝓞_K` (`0` for `x = 0`). -/
noncomputable def ordO (v : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ :=
  FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ x)

theorem ordO_mul (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordO v (x * y) = ordO v x + ordO v y := by
  unfold ordO
  rw [map_mul]
  exact FractionalIdeal.count_mul K v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx)
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy)

/-- The Jordan–Hölder length of `𝓞_{K,v}/(a)` is `ord_v(a)` ("every localization `𝓞_{K,𝔓}` is a
DVR whose Jordan–Hölder length equals `ord_𝔓`", PDF p. 52). -/
theorem ord_eq_ordO (v : HeightOneSpectrum (𝓞 K)) {a : 𝓞 K} (ha : a ≠ 0) :
    ((Ring.ord (Localization.AtPrime v.asIdeal) (algebraMap (𝓞 K) _ a)).toNat : ℤ) =
      ordO v (a : K) := by
  let R := Localization.AtPrime v.asIdeal
  have hdvr : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) v.ne_bot R
  rw [Ring.ord_eq_addVal]
  set x := algebraMap (𝓞 K) R a with hx
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hprim : ∀ n : ℕ, n ≠ 0 → (v.asIdeal ^ n).IsPrimary := by
    intro n hn
    apply Ideal.isPrimary_of_isMaximal_radical
    rw [Ideal.radical_pow (I := v.asIdeal) hn, v.isPrime.radical]
    exact v.isMaximal
  have key : ∀ n : ℕ, (n : ℕ∞) ≤ IsDiscreteValuationRing.addVal R x ↔ a ∈ v.asIdeal ^ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [show (n : ℕ∞) = IsDiscreteValuationRing.addVal R (ϖ ^ n) by
      rw [IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hϖ]
      simp, IsDiscreteValuationRing.addVal_le_iff_dvd, ← Ideal.mem_span_singleton,
      ← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal v.asIdeal R, ← Ideal.map_pow]
    constructor
    · intro hxm
      have h := IsLocalization.under_map_of_isPrimary_disjoint (M := v.asIdeal.primeCompl) (S := R)
        (hprim n hn.ne') (by
          rw [Set.disjoint_left]
          intro y hy hyn
          exact hy (Ideal.pow_le_self hn.ne' hyn))
      rw [← h]
      exact hxm
    · intro han
      exact Ideal.mem_map_of_mem _ han
  have hspan : Ideal.span {a} ≠ 0 := by
    rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hcount : ordO v (a : K) =
      ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors : ℤ) := by
    unfold ordO
    rw [show (a : K) = algebraMap (𝓞 K) K a from rfl, ← FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.count_coeIdeal K v hspan]
  have key2 : ∀ n : ℕ, a ∈ v.asIdeal ^ n ↔ (n : ℤ) ≤ ordO v (a : K) := by
    intro n
    rw [← v.intValuation_le_pow_iff_mem, v.intValuation_if_neg ha, WithZero.exp_le_exp,
      neg_le_neg_iff, hcount]
  have hx0 : x ≠ 0 := by
    intro h0
    apply ha
    exact IsLocalization.injective R (M := v.asIdeal.primeCompl)
      (fun y hy => mem_nonZeroDivisors_of_ne_zero (fun h1 => hy (h1 ▸ v.asIdeal.zero_mem)))
      (h0.trans (map_zero _).symm)
  have htop : IsDiscreteValuationRing.addVal R x ≠ ⊤ := by
    rwa [Ne, IsDiscreteValuationRing.addVal_eq_top_iff]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
  have hC0 : 0 ≤ ordO v (a : K) := by rw [hcount]; exact Nat.cast_nonneg _
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le hC0
  have h1 := (key2 m).mp ((key m).mp hm.le)
  have h2 := (key c).mpr ((key2 c).mpr hc.ge)
  rw [← hm, ENat.toNat_natCast, hc]
  rw [← hm] at h2
  rw [hc] at h1
  have h2' : c ≤ m := by exact_mod_cast h2
  have h1' : m ≤ c := by exact_mod_cast h1
  rw [le_antisymm h1' h2']

/-- Every height-one prime of `𝓞_K` contains a rational prime. -/
theorem exists_prime_mem (v : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal := by
  set n := Ideal.absNorm v.asIdeal
  have hn0 : n ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hmem : (n : 𝓞 K) ∈ v.asIdeal := Ideal.absNorm_mem _
  rw [← Nat.prod_primeFactorsList hn0, Nat.cast_list_prod] at hmem
  obtain ⟨x, hx, hxv⟩ := (v.isPrime.multiset_prod_mem_iff_exists_mem
    (↑(List.map (Nat.cast : ℕ → 𝓞 K) n.primeFactorsList))).mp (by rwa [Multiset.prod_coe])
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hx)
  exact ⟨p, Nat.prime_of_mem_primeFactorsList hp, hxv⟩

set_option linter.deprecated false in
/-- At most `d` primes of `𝓞_K` lie over a rational prime `p` (PDF p. 52). -/
theorem ncard_primes_over_le (p : ℕ) (hp : p.Prime) :
    {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}.Finite ∧
    {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}.ncard ≤ Module.finrank ℚ K := by
  classical
  set P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hP0 : P ≠ ⊥ := by
    simp [P, hp.ne_zero]
  have hPm : P.IsMaximal := (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp) |>.isMaximal hP0
  have hcard := Ideal.card_primesOverFinset_le_finrank (𝓞 K) ℚ K hP0
  set F := IsDedekindDomain.primesOverFinset P (𝓞 K)
  have hmaps : ∀ v ∈ {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}, v.asIdeal ∈ F := by
    intro v hv
    rw [IsDedekindDomain.mem_primesOverFinset_iff hP0]
    refine ⟨v.isPrime, ⟨?_⟩⟩
    refine hPm.eq_of_le (Ideal.IsPrime.ne_top (Ideal.IsPrime.under ℤ v.asIdeal)) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change ((p : ℤ) : 𝓞 K) ∈ v.asIdeal
    exact_mod_cast hv
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal)
      {v | (p : 𝓞 K) ∈ v.asIdeal} := fun a _ b _ h => HeightOneSpectrum.ext h
  have hfin : {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}.Finite :=
    Set.Finite.of_finite_image (F.finite_toSet.subset (by
      rintro _ ⟨v, hv, rfl⟩; exact hmaps v hv)) hinj
  refine ⟨hfin, ?_⟩
  calc _ = ((fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) '' _).ncard :=
        hinj.ncard_image.symm
    _ ≤ (F : Set (Ideal (𝓞 K))).ncard := Set.ncard_le_ncard (by
        rintro _ ⟨v, hv, rfl⟩; exact hmaps v hv) F.finite_toSet
    _ = F.card := Set.ncard_coe_finset _
    _ ≤ _ := hcard

/-! ### `V_{𝓞_K}` and the class map (PDF p. 52) -/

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

/-- Fractional ideals of `𝓞_K`. -/
abbrev FI (K : Type) [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K

theorem count_ext {I J : FI K} (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), FractionalIdeal.count K v I = FractionalIdeal.count K v J) :
    I = J := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hI,
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hJ]
  simp_rw [h]

theorem ordO_cofinite (x : K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite, ordO v x / 2 = 0 := by
  filter_upwards [FractionalIdeal.finite_factors (K := K)
    (FractionalIdeal.spanSingleton (𝓞 K)⁰ x)] with v hv
  simp [ordO, hv]

/-- `𝔞 = ∏ 𝔓^{ord_𝔓(x)/2}`. -/
noncomputable def sqrtIdeal (x : K) : FI K :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), (v.asIdeal : FI K) ^ (ordO v x / 2)

theorem count_sqrtIdeal (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K v (sqrtIdeal x) = ordO v x / 2 :=
  FractionalIdeal.count_finprod K v _ (ordO_cofinite x)

theorem sqrtIdeal_ne_zero (x : K) : sqrtIdeal x ≠ 0 := by
  classical
  have hfin := Filter.eventually_cofinite.mp (ordO_cofinite (K := K) x)
  unfold sqrtIdeal
  rw [finprod_eq_prod_of_mulSupport_subset (s := hfin.toFinset)]
  · rw [Finset.prod_ne_zero_iff]
    intro v _
    exact zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)
  · intro v hv
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    intro h; apply hv; simp [h]

theorem ordO_eq_count (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    ordO v x = FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ x) := rfl

theorem sqrtIdeal_sq {x : K} (hx : x ≠ 0) (he : ∀ v, Even (ordO v x)) :
    sqrtIdeal x ^ 2 = FractionalIdeal.spanSingleton (𝓞 K)⁰ x := by
  refine count_ext (pow_ne_zero _ (sqrtIdeal_ne_zero x))
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) fun v => ?_
  rw [FractionalIdeal.count_pow, count_sqrtIdeal, ← ordO_eq_count]
  obtain ⟨m, hm⟩ := he v
  rw [hm]; push_cast; omega

theorem sqrtIdeal_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hex : ∀ v, Even (ordO v x))
    (hey : ∀ v, Even (ordO v y)) : sqrtIdeal (x * y) = sqrtIdeal x * sqrtIdeal y := by
  refine count_ext (sqrtIdeal_ne_zero _)
    (mul_ne_zero (sqrtIdeal_ne_zero x) (sqrtIdeal_ne_zero y)) fun v => ?_
  rw [FractionalIdeal.count_mul K v (sqrtIdeal_ne_zero x) (sqrtIdeal_ne_zero y),
    count_sqrtIdeal, count_sqrtIdeal, count_sqrtIdeal, ordO_mul v hx hy]
  obtain ⟨m, hm⟩ := hex v
  obtain ⟨n, hn⟩ := hey v
  rw [hm, hn]; omega

theorem sqrtIdeal_one : sqrtIdeal (1 : K) = 1 := by
  refine count_ext (sqrtIdeal_ne_zero _) one_ne_zero fun v => ?_
  rw [count_sqrtIdeal, FractionalIdeal.count_one]
  simp [ordO, FractionalIdeal.count_one]

theorem sqrtIdeal_sq_self {z : K} (hz : z ≠ 0) :
    sqrtIdeal (z ^ 2) = FractionalIdeal.spanSingleton (𝓞 K)⁰ z := by
  refine count_ext (sqrtIdeal_ne_zero _) (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hz)
    fun v => ?_
  rw [count_sqrtIdeal, ← ordO_eq_count, pow_two, ordO_mul v hz hz]
  omega

/-- `x 𝓞_K = 𝔞²` with `𝔞 = ∏ 𝔓^{ord_𝔓(x)/2}`; `x ↦ [𝔞] ∈ Cl(𝓞_K)`. -/
noncomputable def clMap : VO K →* ClassGroup (𝓞 K) where
  toFun x := ClassGroup.mk K (Units.mk0 (sqrtIdeal ((x : Kˣ) : K)) (sqrtIdeal_ne_zero _))
  map_one' := by
    rw [← map_one (ClassGroup.mk K)]
    congr 1
    ext1
    simp [sqrtIdeal_one]
  map_mul' x y := by
    rw [← map_mul]
    congr 1
    ext1
    simp only [Subgroup.coe_mul, Units.val_mul, Units.val_mk0]
    exact sqrtIdeal_mul x.1.ne_zero y.1.ne_zero x.2 y.2

theorem clMap_sq (z : Kˣ) : clMap ⟨z ^ 2, sq_mem_VO z⟩ = 1 := by
  change ClassGroup.mk K _ = 1
  rw [ClassGroup.mk_eq_one_iff]
  simp only [Units.val_mk0, Units.val_pow_eq_pow_val]
  rw [sqrtIdeal_sq_self z.ne_zero, FractionalIdeal.coeToSubmodule_spanSingleton]
  exact ⟨⟨z, rfl⟩⟩

/-- Kernel of the class map: `x = u z²` with `u ∈ 𝓞_K^×`. -/
theorem exists_unit_of_clMap (x : VO K) (h : clMap x = 1) :
    ∃ (u : (𝓞 K)ˣ) (z : Kˣ), (x : Kˣ) = Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u * z ^ 2 := by
  change ClassGroup.mk K _ = 1 at h
  rw [ClassGroup.mk_eq_one_iff, Units.val_mk0] at h
  have hg := FractionalIdeal.eq_spanSingleton_of_principal (sqrtIdeal ((x : Kˣ) : K))
  set g := Submodule.IsPrincipal.generator ((sqrtIdeal ((x : Kˣ) : K) : Submodule (𝓞 K) K))
  have hg0 : g ≠ 0 := by
    intro h0; apply sqrtIdeal_ne_zero ((x : Kˣ) : K); rw [hg, h0]; simp
  have hsq := sqrtIdeal_sq x.1.ne_zero x.2
  rw [hg, ← map_pow, FractionalIdeal.spanSingleton_eq_spanSingleton] at hsq
  obtain ⟨u, hu⟩ := hsq
  refine ⟨u, Units.mk0 g hg0, ?_⟩
  ext
  simp only [Units.val_mul, Units.coe_map, Units.val_pow_eq_pow_val, Units.val_mk0,
    MonoidHom.coe_ofClass]
  rw [← hu, Units.smul_def, Algebra.smul_def]

/-- `x^k = x^{k mod 2} (x^{⌊k/2⌋})²`. -/
theorem zpow_split {G : Type*} [CommGroup G] (x : G) (k : ℤ) :
    x ^ k = x ^ (k % 2).toNat * (x ^ (k / 2)) ^ 2 := by
  have h0 : 0 ≤ k % 2 := Int.emod_nonneg _ (by norm_num)
  rw [← zpow_natCast, Int.toNat_of_nonneg h0, ← zpow_natCast (x ^ (k / 2)), ← zpow_mul,
    ← zpow_add]
  congr 1
  push_cast
  omega

variable (K) in
/-- `dim_{𝔽₂} 𝓞_K^×/(𝓞_K^×)² = r₁ + r₂ ≤ d` (Dirichlet), as a covering of `𝓞_K^×` by `≤ 2^d`
square classes (PDF p. 52). -/
theorem units_cover : ∃ T : Finset (𝓞 K)ˣ, T.card ≤ 2 ^ Module.finrank ℚ K ∧
    ∀ u : (𝓞 K)ˣ, ∃ t ∈ T, ∃ w : (𝓞 K)ˣ, u = t * w ^ 2 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Units.torsion K)
  let F : Fin 2 × (Fin (Units.rank K) → Fin 2) → (𝓞 K)ˣ := fun ab =>
    ((g : (𝓞 K)ˣ) ^ (ab.1 : ℕ)) * ∏ i, Units.fundSystem K i ^ (ab.2 i : ℕ)
  refine ⟨Finset.univ.image F, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← pow_succ']
    apply Nat.pow_le_pow_right (by norm_num)
    have h1 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
    have h2 := InfinitePlace.card_add_two_mul_card_eq_rank K
    have h3 : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
    simp only [Units.rank]
    omega
  · intro u
    obtain ⟨⟨ζ, e⟩, hu, -⟩ := Units.exist_unique_eq_mul_prod (K := K) u
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg ζ)
    have hk2 : ∀ m : ℤ, (m % 2).toNat < 2 := fun m => by
      have := Int.emod_lt_of_pos m (by norm_num : (0:ℤ) < 2)
      have := Int.emod_nonneg m (by norm_num : (2:ℤ) ≠ 0)
      omega
    refine ⟨F (⟨(k % 2).toNat, hk2 k⟩, fun i => ⟨(e i % 2).toNat, hk2 (e i)⟩),
      Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (g : (𝓞 K)ˣ) ^ (k / 2) * ∏ i, Units.fundSystem K i ^ (e i / 2), ?_⟩
    rw [hu]
    simp only [F]
    rw [← hk, Subgroup.coe_zpow, zpow_split (g : (𝓞 K)ˣ) k]
    have hprod : ∏ i, Units.fundSystem K i ^ e i =
        (∏ i, Units.fundSystem K i ^ (e i % 2).toNat) *
          (∏ i, Units.fundSystem K i ^ (e i / 2)) ^ 2 := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => zpow_split _ _
    rw [hprod]
    simp only [mul_pow]
    exact mul_mul_mul_comm _ _ _ _

/-! ### Class number (PDF p. 52) -/

/-- `2^d (d+1)! ≤ (d+1)^{d+1}` (Bernoulli: `(1 + 1/(d+1))^{d+1} ≥ 2`). -/
theorem two_pow_mul_factorial_le (d : ℕ) :
    (2 : ℝ) ^ d * (d + 1).factorial ≤ ((d : ℝ) + 1) ^ (d + 1) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hb : (2 : ℝ) * ((d : ℝ) + 1) ^ (d + 1) ≤ ((d : ℝ) + 2) ^ (d + 1) := by
      have hd : (0 : ℝ) < d + 1 := by positivity
      have h := one_add_mul_le_pow (a := 1 / ((d : ℝ) + 1)) (by
        have : 0 ≤ 1 / ((d : ℝ) + 1) := by positivity
        linarith) (d + 1)
      have e : (1 : ℝ) + ((d + 1 : ℕ) : ℝ) * (1 / ((d : ℝ) + 1)) = 2 := by
        push_cast; field_simp; ring
      rw [e] at h
      have e2 : ((d : ℝ) + 2) ^ (d + 1) =
          ((d : ℝ) + 1) ^ (d + 1) * (1 + 1 / ((d : ℝ) + 1)) ^ (d + 1) := by
        rw [← mul_pow]; congr 1; field_simp; ring
      rw [e2]
      nlinarith [pow_pos hd (d + 1)]
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast
    calc (2 : ℝ) ^ d * 2 * (((d : ℝ) + 1 + 1) * ((d + 1).factorial : ℝ))
        = ((d : ℝ) + 2) * (2 * (2 ^ d * (d + 1).factorial)) := by ring
      _ ≤ ((d : ℝ) + 2) * (2 * ((d : ℝ) + 1) ^ (d + 1)) := by gcongr
      _ ≤ ((d : ℝ) + 2) * ((d : ℝ) + 2) ^ (d + 1) := by gcongr
      _ = ((d : ℝ) + 1 + 1) ^ (d + 1) * ((d : ℝ) + 1 + 1) := by ring

variable (K) in
/-- The Minkowski constant `(4/π)^{r₂} d!/d^d` is at most `1`. -/
theorem minkowski_const_le_one :
    (4 / π) ^ InfinitePlace.nrComplexPlaces K *
      ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K) ≤ 1 := by
  have hrank := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  generalize Module.finrank ℚ K = d at hrank hd ⊢
  generalize InfinitePlace.nrComplexPlaces K = r at hrank ⊢
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hr : r ≤ e := by omega
  have hpi : 4 / π ≤ 2 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
  have h1 : (4 / π) ^ r ≤ (2 : ℝ) ^ e :=
    (pow_le_pow_left₀ (by positivity) hpi r).trans (pow_le_pow_right₀ (by norm_num) hr)
  have h2 := two_pow_mul_factorial_le e
  have hpos : (0 : ℝ) < ((e + 1 : ℕ) : ℝ) ^ (e + 1) := by positivity
  rw [mul_div_assoc', div_le_one hpos]
  calc (4 / π) ^ r * ((e + 1).factorial : ℝ) ≤ 2 ^ e * (e + 1).factorial := by gcongr
    _ ≤ _ := by push_cast; exact h2

variable (K) in
/-- At most `n^d` ideals of `𝓞_K` have norm `n ≥ 1` (each contains `n 𝓞_K` and is
`n 𝓞_K + y 𝓞_K`, `y` determined mod `n`). -/
theorem card_ideal_absNorm_eq (n : ℕ) (hn : 0 < n) :
    {I : Ideal (𝓞 K) | Ideal.absNorm I = n}.Finite ∧
    {I : Ideal (𝓞 K) | Ideal.absNorm I = n}.ncard ≤ n ^ Module.finrank ℚ K := by
  classical
  set N : Ideal (𝓞 K) := Ideal.span {(n : 𝓞 K)}
  have hN0 : N ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hn.ne'
  have hNcard : Nat.card (𝓞 K ⧸ N) = n ^ Module.finrank ℚ K := by
    rw [← Ideal.absNorm_eq_natCard, Ideal.absNorm_span_singleton,
      show ((n : 𝓞 K)) = algebraMap ℤ (𝓞 K) (n : ℤ) by simp, Algebra.norm_algebraMap,
      RingOfIntegers.rank]
    simp
  have hfinQ : Finite (𝓞 K ⧸ N) := Nat.finite_of_card_ne_zero (by
    rw [hNcard]; exact pow_ne_zero _ hn.ne')
  have hy : ∀ I ∈ {I : Ideal (𝓞 K) | Ideal.absNorm I = n}, ∃ y, N ⊔ Ideal.span {y} = I := by
    intro I hI
    refine IsDedekindDomain.exists_sup_span_eq ?_ hN0
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have := Ideal.absNorm_mem I
    rw [show Ideal.absNorm I = n from hI] at this
    exact this
  let f : Ideal (𝓞 K) → 𝓞 K ⧸ N := fun I =>
    if h : ∃ y, N ⊔ Ideal.span {y} = I then Ideal.Quotient.mk N h.choose else 0
  have hinj : Set.InjOn f {I : Ideal (𝓞 K) | Ideal.absNorm I = n} := by
    intro I hI J hJ hIJ
    have hI' := hy I hI
    have hJ' := hy J hJ
    simp only [f, dite_eq_left hI', dite_eq_left hJ'] at hIJ
    rw [← hI'.choose_spec, ← hJ'.choose_spec]
    rw [Ideal.Quotient.eq] at hIJ
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      rw [Ideal.span_le, Set.singleton_subset_iff]
      have : hI'.choose = (hI'.choose - hJ'.choose) + hJ'.choose := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hIJ)
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    · refine sup_le le_sup_left ?_
      rw [Ideal.span_le, Set.singleton_subset_iff]
      have : hJ'.choose = hI'.choose - (hI'.choose - hJ'.choose) := by ring
      rw [this]
      exact Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        (Ideal.mem_sup_left hIJ)
  refine ⟨Set.Finite.of_finite_image ((Set.finite_univ).subset (Set.subset_univ _)) hinj, ?_⟩
  calc _ ≤ (Set.univ : Set (𝓞 K ⧸ N)).ncard :=
        Set.ncard_le_ncard_of_injOn f (fun _ _ => Set.mem_univ _) hinj
    _ = n ^ Module.finrank ℚ K := by rw [Set.ncard_univ, hNcard]

variable (K) in
/-- `h_K ≤ √|Δ_K|^{d+1}`: Minkowski's bound and `∑_{n ≤ M} n^d ≤ M^{d+1}`. -/
theorem classNumber_le :
    (classNumber K : ℝ) ≤ √|(discr K : ℝ)| ^ (Module.finrank ℚ K + 1) := by
  classical
  set d := Module.finrank ℚ K
  set M : ℝ := (4 / π) ^ InfinitePlace.nrComplexPlaces K *
    ((d.factorial : ℝ) / (d : ℝ) ^ d * √|(discr K : ℝ)|) with hM
  have hMle : M ≤ √|(discr K : ℝ)| := by
    rw [hM, ← mul_assoc]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (minkowski_const_le_one K)
  set B := ⌊M⌋₊
  choose g hg using fun C : ClassGroup (𝓞 K) => exists_ideal_in_class_of_norm_le C
  let G : ClassGroup (𝓞 K) → Ideal (𝓞 K) := fun C => (g C : Ideal (𝓞 K))
  have hGinj : Function.Injective G := by
    intro C D h
    have h' : g C = g D := Subtype.ext h
    rw [← (hg C).1, ← (hg D).1, h']
  have hsub : Set.range G ⊆ ⋃ m ∈ Finset.Icc 1 B, {I : Ideal (𝓞 K) | Ideal.absNorm I = m} := by
    rintro _ ⟨C, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Icc, exists_prop]
    refine ⟨Ideal.absNorm (G C), ⟨?_, ?_⟩, rfl⟩
    · exact Nat.one_le_iff_ne_zero.mpr fun h0 =>
        (mem_nonZeroDivisors_iff_ne_zero.mp (g C).2) (Ideal.absNorm_eq_zero_iff.mp h0)
    · exact Nat.le_floor (hg C).2
  have hcount : (classNumber K) ≤ B ^ (d + 1) := by
    calc classNumber K = Nat.card (ClassGroup (𝓞 K)) := (Nat.card_eq_fintype_card).symm
      _ = (Set.range G).ncard := (Set.ncard_range_of_injective hGinj).symm
      _ ≤ (⋃ m ∈ Finset.Icc 1 B, {I : Ideal (𝓞 K) | Ideal.absNorm I = m}).ncard :=
          Set.ncard_le_ncard hsub (Set.Finite.biUnion (Finset.finite_toSet _) fun m hm =>
            (card_ideal_absNorm_eq K m (Finset.mem_Icc.mp hm).1).1)
      _ ≤ ∑ m ∈ Finset.Icc 1 B, {I : Ideal (𝓞 K) | Ideal.absNorm I = m}.ncard :=
          Finset.set_ncard_biUnion_le _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 B, B ^ d := Finset.sum_le_sum fun m hm =>
          (card_ideal_absNorm_eq K m (Finset.mem_Icc.mp hm).1).2.trans
            (Nat.pow_le_pow_left (Finset.mem_Icc.mp hm).2 _)
      _ = B * B ^ d := by simp
      _ = B ^ (d + 1) := by ring
  have hM0 : 0 ≤ M := by positivity
  calc (classNumber K : ℝ) ≤ (B : ℝ) ^ (d + 1) := by exact_mod_cast hcount
    _ ≤ √|(discr K : ℝ)| ^ (d + 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.floor_le hM0).trans hMle) _

/-! ### `|Δ_K| ≤ |Δ̃|` -/

/-- `∏_σ h(σ θ) = ∏_{α root of f̃} h(α)` over the complex embeddings. -/
theorem prod_embeddings_eq (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (h : ℂ → ℂ) :
    ∏ σ : K →ₐ[ℚ] ℂ, h (σ (θ : K)) = (((minpoly ℤ θ).map (algebraMap ℤ ℂ)).roots.map h).prod := by
  classical
  have hint : IsIntegral ℚ (θ : K) := Algebra.IsIntegral.isIntegral _
  let pb := PowerBasis.ofAdjoinEqTop hint hθ
  have hroots : (minpoly ℚ pb.gen).aroots ℂ = ((minpoly ℤ θ).map (algebraMap ℤ ℂ)).roots := by
    rw [PowerBasis.ofAdjoinEqTop_gen, aroots,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (RingOfIntegers.isIntegral_coe θ),
      RingOfIntegers.minpoly_coe, Polynomial.map_map]
    rfl
  have hnd : ((minpoly ℚ pb.gen).aroots ℂ).Nodup :=
    nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable ℚ pb.gen))
  rw [Fintype.prod_equiv pb.liftEquiv' (fun σ => h (σ (θ : K))) (fun y => h y.1) (fun σ => rfl)]
  rw [← hroots, ← Finset.prod_subtype ((minpoly ℚ pb.gen).aroots ℂ).toFinset
    (fun _ => Multiset.mem_toFinset), Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    hnd.dedup]

/-- `f̃′(θ) ≠ 0` (separability in characteristic `0`). -/
theorem aeval_deriv_ne_zero (θ : 𝓞 K) : aeval θ (derivative (minpoly ℤ θ)) ≠ 0 := by
  intro h
  have hsep := Algebra.IsSeparable.isSeparable ℚ (θ : K)
  have hne := hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ (θ : K))
  apply hne
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (RingOfIntegers.isIntegral_coe θ),
    RingOfIntegers.minpoly_coe, derivative_map, aeval_map_algebraMap]
  have e := aeval_algebraMap_apply K θ (derivative (minpoly ℤ θ))
  rw [h, map_zero] at e
  exact e

/-- `|N_{K/ℚ}(f̃′(θ))| = |disc f̃|` (`Res(f̃, f̃′) = ∏ f̃′(θ_m)`). -/
theorem abs_norm_deriv (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    |Algebra.norm ℤ (aeval θ (derivative (minpoly ℤ θ)))| = |(minpoly ℤ θ).discr| := by
  set f := minpoly ℤ θ with hf
  have hint : IsIntegral ℤ θ := RingOfIntegers.isIntegral θ
  have hmon : f.Monic := minpoly.monic hint
  have hdeg : 0 < f.natDegree := minpoly.natDegree_pos hint
  set φ := algebraMap ℤ ℂ
  -- the resultant over `ℂ`
  have hres : (φ (resultant f (derivative f) f.natDegree (f.natDegree - 1)) : ℂ) =
      ((f.map φ).roots.map (fun α => (derivative f).eval₂ φ α)).prod := by
    rw [← resultant_map_map]
    have hdm : (f.map φ).natDegree = f.natDegree := hmon.natDegree_map φ
    have e := resultant_eq_prod_eval (f.map φ) ((derivative f).map φ) (f.natDegree - 1)
      ((natDegree_map_le).trans (natDegree_derivative_le f)) (IsAlgClosed.splits _)
    rw [hdm] at e
    rw [e, (hmon.map φ).leadingCoeff, one_pow, one_mul]
    congr 1
    refine Multiset.map_congr rfl fun α _ => ?_
    rw [eval_map]
  -- the norm over `ℂ`
  have hnorm : (φ (Algebra.norm ℤ (aeval θ (derivative f))) : ℂ) =
      ((f.map φ).roots.map (fun α => (derivative f).eval₂ φ α)).prod := by
    have h1 : (φ (Algebra.norm ℤ (aeval θ (derivative f))) : ℂ) =
        algebraMap ℚ ℂ (Algebra.norm ℚ ((aeval θ (derivative f) : 𝓞 K) : K)) := by
      rw [← Algebra.coe_norm_int]; simp [φ]
    rw [h1, Algebra.norm_eq_prod_embeddings ℚ ℂ, ← prod_embeddings_eq θ hθ]
    refine Finset.prod_congr rfl fun σ _ => ?_
    have : ((aeval θ (derivative f) : 𝓞 K) : K) = aeval (θ : K) (derivative f) := by
      exact (aeval_algebraMap_apply K θ (derivative f)).symm
    rw [this, aeval_def]
    change (σ : K →+* ℂ) _ = _
    rw [Polynomial.hom_eval₂]
    congr 1
    exact Subsingleton.elim _ _
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hdeg), hmon.leadingCoeff, mul_one]
    at hres
  have := hnorm.trans hres.symm
  have hz : Algebra.norm ℤ (aeval θ (derivative f)) =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr :=
    Int.cast_injective (α := ℂ) (by push_cast; simpa [φ] using this)
  rw [hz, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- `|Δ_K| ≤ |Δ̃|`: the different divides `f̃′(θ) 𝓞_K` and has norm `|Δ_K|`. -/
theorem abs_discr_le (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    |discr K| ≤ |(minpoly ℤ θ).discr| := by
  have hcd := conductor_mul_differentIdeal ℤ ℚ K θ hθ
  have hdvd : differentIdeal ℤ (𝓞 K) ∣ Ideal.span {aeval θ (derivative (minpoly ℤ θ))} :=
    ⟨conductor ℤ θ, by rw [← hcd, mul_comm]⟩
  have hN := map_dvd Ideal.absNorm hdvd
  rw [absNorm_differentIdeal K (𝓞 K), Ideal.absNorm_span_singleton] at hN
  have hne : Algebra.norm ℤ (aeval θ (derivative (minpoly ℤ θ))) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (aeval_deriv_ne_zero θ)
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hN
  rw [← abs_norm_deriv θ hθ, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast hle

end IntegerFactorization.ClassBound
