module

public import IntegerFactorization.Alg.Lengths

@[expose] public section

/-!
# The enlarged obstruction group `V′_A` (L5.1(2), PDF pp. 41–42)

`[V′_A : V_A] ≤ 2^{d ω(c)}`: the map `x ↦ (l_𝔭(x) mod 2)_{𝔭 ∋ p, p ∣ c}` on `V′_A` has kernel `V_A`
and at most `d` maximal ideals of `A = ℤ[θ]` lie over each prime `p`.
-/

namespace IntegerFactorization

open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

/-- `V_A ⊆ V_A^{(c)}`. -/
theorem VA_one_le (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (c : ℕ) :
    VA θ hθ 1 ≤ VA θ hθ c := fun _ hx 𝔭 h𝔭 _ =>
  hx 𝔭 h𝔭 (fun _ hq _ h1 => hq.one_lt.ne' (Nat.eq_one_of_dvd_one h1))

/-- At most `d` maximal ideals of `A = ℤ[θ]` contain a given rational prime (PDF p. 42). -/
theorem maxOver_card (θ : 𝓞 K) (p : ℕ) (hp : p.Prime) :
    {𝔭 : Ideal (monoOrder θ) | 𝔭.IsMaximal ∧ (p : monoOrder θ) ∈ 𝔭}.Finite ∧
    {𝔭 : Ideal (monoOrder θ) | 𝔭.IsMaximal ∧ (p : monoOrder θ) ∈ 𝔭}.ncard ≤
      Module.finrank ℚ K := by
  obtain ⟨hfin, hcard⟩ := ClassBound.ncard_primes_over_le (K := K) p hp
  set f : HeightOneSpectrum (𝓞 K) → Ideal (monoOrder θ) :=
    fun v => v.asIdeal.comap (monoOrder θ).val
  have hsub : {𝔭 : Ideal (monoOrder θ) | 𝔭.IsMaximal ∧ (p : monoOrder θ) ∈ 𝔭} ⊆
      f '' {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal} := by
    rintro 𝔭 ⟨h𝔭, hp𝔭⟩
    obtain ⟨𝔓, h𝔓, hcomap⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K) 𝔭
      (by
        intro x hx
        have : (x : 𝓞 K) = 0 := hx
        rw [show x = 0 from Subtype.ext this]; exact 𝔭.zero_mem)
    have hpP : (p : 𝓞 K) ∈ 𝔓 := by
      rw [← hcomap] at hp𝔭
      have : (p : monoOrder θ) ∈ 𝔓.comap (monoOrder θ).val := hp𝔭
      simpa using this
    have hne : 𝔓 ≠ ⊥ := by
      rintro rfl
      simp only [Ideal.mem_bot] at hpP
      exact hp.ne_zero (by exact_mod_cast hpP)
    exact ⟨⟨𝔓, h𝔓.isPrime, hne⟩, hpP, hcomap⟩
  have himg : (f '' {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}).Finite :=
    hfin.image f
  exact ⟨himg.subset hsub, (Set.ncard_le_ncard hsub himg).trans
    ((Set.ncard_image_le hfin).trans hcard)⟩

/-- The maximal ideals of `A` over a prime divisor of `c`. -/
def maxOverDvd (θ : 𝓞 K) (c : ℕ) : Set (Ideal (monoOrder θ)) :=
  {𝔭 | 𝔭.IsMaximal ∧ ∃ p ∈ c.primeFactors, (p : monoOrder θ) ∈ 𝔭}

theorem maxOverDvd_card (θ : 𝓞 K) (c : ℕ) :
    (maxOverDvd θ c).Finite ∧
      (maxOverDvd θ c).ncard ≤ Module.finrank ℚ K * c.primeFactors.card := by
  have hsub : maxOverDvd θ c = ⋃ p ∈ c.primeFactors,
      {𝔭 : Ideal (monoOrder θ) | 𝔭.IsMaximal ∧ (p : monoOrder θ) ∈ 𝔭} := by
    ext 𝔭
    simp only [maxOverDvd, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨h, p, hp, hm⟩; exact ⟨p, hp, h, hm⟩
    · rintro ⟨p, hp, h, hm⟩; exact ⟨h, p, hp, hm⟩
  rw [hsub]
  refine ⟨Set.Finite.biUnion (Finset.finite_toSet _) fun p hp =>
    (maxOver_card θ p (Nat.prime_of_mem_primeFactors hp)).1, ?_⟩
  refine (Finset.set_ncard_biUnion_le _ _).trans ?_
  rw [mul_comm]
  exact Finset.sum_le_card_nsmul _ _ _ fun p hp =>
    (maxOver_card θ p (Nat.prime_of_mem_primeFactors hp)).2

/-- `x ↦ (l_𝔭(x) mod 2)_{𝔭 ∈ maxOverDvd c}`. -/
noncomputable def parMapOverDvd (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (c : ℕ) :
    Kˣ →* Multiplicative (maxOverDvd θ c → ZMod 2) where
  toFun x := Multiplicative.ofAdd fun 𝔭 => ((lenK θ 𝔭.1 𝔭.2.1.isPrime (x : K) : ℤ) : ZMod 2)
  map_one' := by
    ext 𝔭
    simp [lenK_one θ hθ 𝔭.1 𝔭.2.1]
  map_mul' x y := by
    ext 𝔭
    rw [toAdd_mul, Units.val_mul]
    simp only [toAdd_ofAdd, Pi.add_apply]
    rw [lenK_mul θ hθ 𝔭.1 𝔭.2.1 _ _ x.ne_zero y.ne_zero, Int.cast_add]

/-- `[V′_A : V_A] ≤ 2^{d ω(c)}`, so `#(V′_A/(K^×)²) ≤ #(V_A/(K^×)²) · 2^{d ω(c)}`. -/
theorem card_modSquares_VA_le (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (c : ℕ)
    (hc : c ≠ 0) :
    Finite (modSquares (VA θ hθ c)) ∧
    Nat.card (modSquares (VA θ hθ c)) ≤ Nat.card (modSquares (VA θ hθ 1)) *
      2 ^ (Module.finrank ℚ K * c.primeFactors.card) := by
  classical
  obtain ⟨hsq, hfin1, -⟩ := prop_2_5_2 θ hθ
  obtain ⟨hSfin, hScard⟩ := maxOverDvd_card θ c
  have : Finite (maxOverDvd θ c) := hSfin.to_subtype
  set sq := sqSub Kˣ
  set V1 := VA θ hθ 1
  set Vc := VA θ hθ c
  have hle : V1 ≤ Vc := VA_one_le θ hθ c
  obtain ⟨hk0, hk⟩ := ClassBound.relIndex_ker_le Vc ((parMapOverDvd θ hθ c).comp Vc.subtype)
  have hker : (((parMapOverDvd θ hθ c).comp Vc.subtype).ker).map Vc.subtype = V1 := by
    ext x
    simp only [Subgroup.mem_map, MonoidHom.mem_ker, MonoidHom.coe_comp, Subgroup.coe_subtype,
      Function.comp_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      intro 𝔭 h𝔭 _
      by_cases h : ∀ p : ℕ, p.Prime → (p : monoOrder θ) ∈ 𝔭 → ¬ p ∣ c
      · exact y.2 𝔭 h𝔭 h
      · push Not at h
        obtain ⟨p, hp, hpm, hpc⟩ := h
        have hmem : 𝔭 ∈ maxOverDvd θ c :=
          ⟨h𝔭, p, Nat.mem_primeFactors.2 ⟨hp, hpc, hc⟩, hpm⟩
        have h0 := congrFun (congrArg Multiplicative.toAdd hy) ⟨𝔭, hmem⟩
        simp only [parMapOverDvd, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one,
          Pi.zero_apply] at h0
        exact even_iff_two_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0)
    · intro hx
      refine ⟨⟨x, hle hx⟩, ?_, rfl⟩
      ext ⟨𝔭, h𝔭, p, hp, hpm⟩
      have hev := hx 𝔭 h𝔭 (fun _ hq _ h1 => hq.one_lt.ne' (Nat.eq_one_of_dvd_one h1))
      show (((lenK θ 𝔭 h𝔭.isPrime (x : K) : ℤ)) : ZMod 2) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (even_iff_two_dvd.mp hev)
  rw [hker] at hk0 hk
  have hMcard : Nat.card (Multiplicative (maxOverDvd θ c → ZMod 2)) =
      2 ^ (maxOverDvd θ c).ncard := by
    show Nat.card (maxOverDvd θ c → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_coe_set_eq]
  have hmul : sq.relIndex Vc = sq.relIndex V1 * V1.relIndex Vc :=
    (Subgroup.relIndex_mul_relIndex sq V1 Vc hsq hle).symm
  have hc1 : Nat.card (modSquares V1) ≠ 0 := by
    have := hfin1; exact Nat.card_pos.ne'
  have hcard : ∀ V : Subgroup Kˣ, Nat.card (modSquares V) = sq.relIndex V := fun _ => rfl
  have hne : Nat.card (modSquares Vc) ≠ 0 := by
    rw [hcard, hmul]; exact mul_ne_zero (by rwa [hcard] at hc1) hk0
  refine ⟨Nat.finite_of_card_ne_zero hne, ?_⟩
  rw [hcard, hmul, hcard]
  refine Nat.mul_le_mul_left _ (hk.trans ?_)
  rw [hMcard]
  exact Nat.pow_le_pow_right (by norm_num) hScard

end IntegerFactorization
