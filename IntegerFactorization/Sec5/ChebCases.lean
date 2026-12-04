module

public import IntegerFactorization.ClassicalInputs
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

@[expose] public section

/-!
# The two cases of effective Chebotarev used in Lemma 5.1(3) (PDF pp. 42–43)

`ClassicalInputs.chebotarev` (C7, `EffectiveChebotarev`) states Proposition 2.6(5)(ii) for every
Galois `E/K` and every conjugacy class `C ⊆ Gal(E/K)`, counting the primes `𝔭` with
`ArtinSymbolEq K E 𝔭 C`. The proof of Lemma 5.1(3) applies it to `K_ι/K_ι` and to quadratic
`L_{[x]}/K_ι`. This file derives those two cases from the general statement
(`EffectiveChebotarev.trivial_and_quadratic`):

* for `[E : K] = 1`, every nonzero prime is unramified with Artin symbol the only class
  (`artinSymbolEq_of_finrank_eq_one`);
* for `[E : K] = 2` and `σ₀ ≠ 1`, a nonzero prime `𝔭` is inert (`𝔭 𝓞_E` prime) iff it is
  unramified with Artin symbol `{σ₀}` (`isPrime_map_iff_artinSymbolEq`), by the fundamental
  identity `g e f = 2` (`Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn`) and
  a Frobenius `σ` at an unramified prime has `σ = 1 ⟺ f(𝔓) = 1` (`frob_eq_one_iff`).

It also checks that `ArtinSymbolEq` picks one class per unramified prime (`exists_artinSymbolEq`,
`ArtinSymbolEq.unique`).
-/

namespace IntegerFactorization

open Real NumberField UniqueFactorizationMonoid

section Artin

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    [IsGalois K E]

/-- The identity is a Frobenius at `𝔓` iff `f(𝔓) = 1`. -/
theorem isArithFrobAt_one_iff (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥)
    (𝔓 : Ideal (𝓞 E)) [𝔓.IsPrime] [𝔓.LiesOver 𝔭] :
    IsArithFrobAt (𝓞 K) (1 : E ≃ₐ[K] E) 𝔓 ↔ 𝔓.inertiaDeg (𝓞 K) = 1 := by
  have hP : 𝔓.under (𝓞 K) = 𝔭 := (Ideal.LiesOver.over (P := 𝔓) (p := 𝔭)).symm
  have hcard := Ideal.absNorm_pow_inertiaDeg (R := 𝓞 K) (S := 𝓞 E) 𝔭 𝔓
  have h𝔓 : 𝔓 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot h𝔭 𝔓
  have : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h𝔓
  let : Field (𝓞 E ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  have : Finite (𝓞 E ⧸ 𝔓) := Ideal.finiteQuotientOfFreeOfNeBot 𝔓 h𝔓
  have : Fintype (𝓞 E ⧸ 𝔓) := Fintype.ofFinite _
  have hq : Nat.card (𝓞 K ⧸ 𝔓.under (𝓞 K)) = Ideal.absNorm 𝔭 := by
    rw [hP, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hQ : Nat.card (𝓞 E ⧸ 𝔓) = Ideal.absNorm 𝔓 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hq1 : 1 < Ideal.absNorm 𝔭 := by
    have h0 : Ideal.absNorm 𝔭 ≠ 0 := by rwa [ne_eq, Ideal.absNorm_eq_zero_iff]
    have h1 : Ideal.absNorm 𝔭 ≠ 1 := by
      rw [ne_eq, Ideal.absNorm_eq_one_iff]; exact Ideal.IsPrime.ne_top inferInstance
    omega
  constructor
  · intro H
    have hroot : ∀ y : 𝓞 E ⧸ 𝔓, y ^ Ideal.absNorm 𝔭 = y := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have := H x
      rw [← Ideal.Quotient.eq_zero_iff_mem] at this
      simp only [MulSemiringAction.toAlgHom_apply, one_smul, map_sub, map_pow, hq] at this
      exact (sub_eq_zero.1 this).symm
    open Polynomial in
    have hle : Fintype.card (𝓞 E ⧸ 𝔓) ≤ Ideal.absNorm 𝔭 := by
      have hne := Polynomial.X_pow_sub_X_ne_zero (R := 𝓞 E ⧸ 𝔓) hq1
      have hdeg := Polynomial.natDegree_X_pow_sub_X (R := 𝓞 E ⧸ 𝔓) hq1
      rw [← hdeg]
      refine Polynomial.card_le_degree_of_subset_roots (Z := Finset.univ) ?_
      intro y _
      rw [Polynomial.mem_roots hne]
      simp [hroot y]
    rw [← Nat.card_eq_fintype_card, hQ, ← hcard] at hle
    have hpos := Ideal.inertiaDeg_pos 𝔓 (𝓞 K)
    have : 𝔓.inertiaDeg (𝓞 K) ≤ 1 := by
      have := (Nat.pow_le_pow_iff_right hq1).1 (hle.trans (pow_one _).ge)
      exact this
    omega
  · intro hf x
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [MulSemiringAction.toAlgHom_apply, one_smul, map_sub, map_pow]
    rw [hq, sub_eq_zero, eq_comm]
    have : Fintype.card (𝓞 E ⧸ 𝔓) = Ideal.absNorm 𝔭 := by
      rw [← Nat.card_eq_fintype_card, hQ, ← hcard, hf, pow_one]
    rw [← this]
    exact FiniteField.pow_card _

/-- At a prime `𝔓` over an unramified `𝔭`, the Frobenius in `Gal(E/K)` is unique. -/
theorem frob_unique (𝔭 : Ideal (𝓞 K)) (hunr : Algebra.IsUnramifiedIn (𝓞 E) 𝔭)
    (𝔓 : Ideal (𝓞 E)) [𝔓.IsPrime] [h𝔓 : 𝔓.LiesOver 𝔭] {σ τ : E ≃ₐ[K] E}
    (hσ : IsArithFrobAt (𝓞 K) σ 𝔓) (hτ : IsArithFrobAt (𝓞 K) τ 𝔓) : σ = τ := by
  have : Algebra.IsUnramifiedAt (𝓞 K) 𝔓 := hunr 𝔓 inferInstance h𝔓
  have hle : 𝔓.primeCompl ≤ nonZeroDivisors (𝓞 E) := by
    intro x hx
    exact mem_nonZeroDivisors_of_ne_zero (fun h0 => hx (h0 ▸ 𝔓.zero_mem))
  have heq := AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hσ hτ hle
  have := (IsGaloisGroup.faithful (G := E ≃ₐ[K] E) (A := 𝓞 K) (B := 𝓞 E))
  apply FaithfulSMul.eq_of_smul_eq_smul (α := 𝓞 E)
  intro x
  exact DFunLike.congr_fun heq x

/-- At a prime over an unramified `𝔭`, a Frobenius is trivial iff `f(𝔓) = 1`. -/
theorem frob_eq_one_iff (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥)
    (hunr : Algebra.IsUnramifiedIn (𝓞 E) 𝔭)
    (𝔓 : Ideal (𝓞 E)) [𝔓.IsPrime] [𝔓.LiesOver 𝔭] {σ : E ≃ₐ[K] E}
    (hσ : IsArithFrobAt (𝓞 K) σ 𝔓) :
    σ = 1 ↔ 𝔓.inertiaDeg (𝓞 K) = 1 := by
  rw [← isArithFrobAt_one_iff 𝔭 h𝔭 𝔓]
  exact ⟨fun h => h ▸ hσ, fun h1 => frob_unique 𝔭 hunr 𝔓 hσ h1⟩

/-- A prime of `𝓞 E` over a nonzero prime `𝔭`, with a Frobenius there. -/
theorem exists_frob (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥) :
    ∃ 𝔓 : Ideal (𝓞 E), 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ σ : E ≃ₐ[K] E, IsArithFrobAt (𝓞 K) σ 𝔓 := by
  obtain ⟨⟨𝔓, h1, h2⟩⟩ := (inferInstance : Nonempty (𝔭.primesOver (𝓞 E)))
  have h𝔓 : 𝔓 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot h𝔭 𝔓
  have : Finite (𝓞 E ⧸ 𝔓) := Ideal.finiteQuotientOfFreeOfNeBot 𝔓 h𝔓
  exact ⟨𝔓, h1, h2, IsArithFrobAt.exists_of_isInvariant (𝓞 K) (E ≃ₐ[K] E) 𝔓⟩

/-- In `Gal(E/K)` with `[E : K] = 2`, any two elements `≠ 1` are equal. -/
theorem eq_of_ne_one_of_finrank_eq_two (hfr : Module.finrank K E = 2) {σ₀ τ : E ≃ₐ[K] E}
    (hσ₀ : σ₀ ≠ 1) (hτ : τ ≠ 1) : τ = σ₀ := by
  classical
  have hG : Nat.card (E ≃ₐ[K] E) = 2 := by rw [IsGalois.card_aut_eq_finrank, hfr]
  by_contra hne
  have : ({1, σ₀, τ} : Finset (E ≃ₐ[K] E)).card ≤ 2 := by
    rw [← hG, Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem (by simp [hσ₀.symm, hτ.symm]),
    Finset.card_pair (Ne.symm hne)] at this
  omega

/-- In `Gal(E/K)` with `[E : K] = 2`, the class of `σ₀ ≠ 1` is `{σ₀}`. -/
theorem mem_carrier_mk_iff_of_finrank_eq_two (hfr : Module.finrank K E = 2)
    {σ₀ : E ≃ₐ[K] E} (hσ₀ : σ₀ ≠ 1) (σ : E ≃ₐ[K] E) :
    σ ∈ (ConjClasses.mk σ₀).carrier ↔ σ = σ₀ := by
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
  constructor
  · intro hc
    refine eq_of_ne_one_of_finrank_eq_two hfr hσ₀ ?_
    rintro rfl
    exact hσ₀ (isConj_one_left.1 hc.symm)
  · rintro rfl; rfl

/-- For `[E : K] = 2`: a nonzero prime `𝔭` is inert iff it is unramified with Artin symbol the
class of a `σ₀ ≠ 1`. -/
theorem isPrime_map_iff_artinSymbolEq (hfr : Module.finrank K E = 2) (𝔭 : Ideal (𝓞 K))
    [h𝔭p : 𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥) {σ₀ : E ≃ₐ[K] E} (hσ₀ : σ₀ ≠ 1) :
    (𝔭.map (algebraMap (𝓞 K) (𝓞 E))).IsPrime ↔ ArtinSymbolEq K E 𝔭 (ConjClasses.mk σ₀) := by
  have hG : Nat.card (E ≃ₐ[K] E) = 2 := by rw [IsGalois.card_aut_eq_finrank, hfr]
  have hmem : ∀ σ : E ≃ₐ[K] E, σ ∈ (ConjClasses.mk σ₀).carrier ↔ σ ≠ 1 := by
    intro σ
    rw [mem_carrier_mk_iff_of_finrank_eq_two hfr hσ₀]
    exact ⟨fun h => h ▸ hσ₀, fun h => eq_of_ne_one_of_finrank_eq_two hfr hσ₀ h⟩
  have hmax : 𝔭.IsMaximal := h𝔭p.isMaximal h𝔭
  have hid := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn 𝔭 (𝓞 E)
    (E ≃ₐ[K] E)
  rw [hG] at hid
  have hI : 𝔭.map (algebraMap (𝓞 K) (𝓞 E)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot h𝔭
  constructor
  · intro hQ
    set 𝔔 := 𝔭.map (algebraMap (𝓞 K) (𝓞 E)) with h𝔔
    have hlo : 𝔔.LiesOver 𝔭 := ⟨(hmax.eq_of_le (Ideal.IsPrime.comap _).ne_top
      Ideal.le_comap_map)⟩
    have hQmax : 𝔔.IsMaximal := hQ.isMaximal hI
    have hall : ∀ 𝔓 : Ideal (𝓞 E), 𝔓.IsPrime → 𝔓.LiesOver 𝔭 → 𝔓 = 𝔔 := by
      intro 𝔓 hP hPl
      exact (hQmax.eq_of_le hP.ne_top
        (Ideal.map_le_iff_le_comap.2 (Ideal.LiesOver.over (P := 𝔓) (p := 𝔭)).le)).symm
    have he : 𝔔.ramificationIdx (𝓞 K) = 1 := by
      rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count 𝔭 𝔔 hI,
        normalizedFactors_irreducible (Ideal.prime_of_isPrime hI hQ).irreducible,
        normalize_eq]
      simp
    have hunr : Algebra.IsUnramifiedIn (𝓞 E) 𝔭 := by
      rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
      intro 𝔓 hP hPl
      rw [hall 𝔓 hP hPl]; exact he
    have hg : (𝔭.primesOver (𝓞 E)).ncard = 1 := by
      rw [Set.ncard_eq_one]
      exact ⟨𝔔, Set.eq_singleton_iff_unique_mem.2 ⟨⟨hQ, hlo⟩, fun 𝔓 h => hall 𝔓 h.1 h.2⟩⟩
    rw [hg, Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭 𝔔 (E ≃ₐ[K] E),
      Ideal.inertiaDegIn_eq_inertiaDeg 𝔭 𝔔 (E ≃ₐ[K] E), he] at hid
    have h𝔔0 : 𝔔 ≠ ⊥ := hI
    have : Finite (𝓞 E ⧸ 𝔔) := Ideal.finiteQuotientOfFreeOfNeBot 𝔔 h𝔔0
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) (E ≃ₐ[K] E) 𝔔
    refine ⟨hunr, 𝔔, hQ, hlo, σ, (hmem σ).2 ?_, hσ⟩
    rw [ne_eq, frob_eq_one_iff 𝔭 h𝔭 hunr 𝔔 hσ]
    omega
  · rintro ⟨hunr, 𝔓, hP, hlo, σ, hσC, hσ⟩
    have hf : 𝔓.inertiaDeg (𝓞 K) ≠ 1 := by
      rw [ne_eq, ← frob_eq_one_iff 𝔭 h𝔭 hunr 𝔓 hσ]; exact (hmem σ).1 hσC
    have he : 𝔓.ramificationIdx (𝓞 K) = 1 := hunr.ramificationIdx_eq_one hlo
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭 𝔓 (E ≃ₐ[K] E),
      Ideal.inertiaDegIn_eq_inertiaDeg 𝔭 𝔓 (E ≃ₐ[K] E), he, one_mul] at hid
    have hfpos := Ideal.inertiaDeg_pos 𝔓 (𝓞 K)
    have hg : (𝔭.primesOver (𝓞 E)).ncard = 1 := by
      rcases Nat.lt_or_ge (𝔭.primesOver (𝓞 E)).ncard 2 with h | h
      · interval_cases h' : (𝔭.primesOver (𝓞 E)).ncard
        · simp at hid
        · rfl
      · have : 2 * 2 ≤ (𝔭.primesOver (𝓞 E)).ncard * 𝔓.inertiaDeg (𝓞 K) :=
          Nat.mul_le_mul h (by omega)
        omega
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hg
    have hall : ∀ Q ∈ 𝔭.primesOver (𝓞 E), Q = 𝔓 := by
      intro Q hQ
      have h1 : Q = a := by rw [ha] at hQ; exact hQ
      have h2 : 𝔓 = a := by
        have : 𝔓 ∈ 𝔭.primesOver (𝓞 E) := ⟨hP, hlo⟩
        rw [ha] at this; exact this
      rw [h1, h2]
    -- the factorisation of `𝔭 𝓞_E` is `𝔓¹`
    have hcount : (normalizedFactors (𝔭.map (algebraMap (𝓞 K) (𝓞 E)))).count 𝔓 = 1 := by
      rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count 𝔭 𝔓 hI, he]
    have hfac : normalizedFactors (𝔭.map (algebraMap (𝓞 K) (𝓞 E))) = {𝔓} := by
      have hev : ∀ Q ∈ normalizedFactors (𝔭.map (algebraMap (𝓞 K) (𝓞 E))), 𝔓 = Q := by
        intro Q hQ
        have hQp : Q.IsPrime :=
          Ideal.isPrime_of_prime (prime_of_normalized_factor Q hQ)
        have hle : 𝔭.map (algebraMap (𝓞 K) (𝓞 E)) ≤ Q :=
          Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hQ)
        have hQlo : Q.LiesOver 𝔭 := ⟨hmax.eq_of_le (Ideal.IsPrime.comap _).ne_top
          (Ideal.map_le_iff_le_comap.1 hle)⟩
        exact (hall Q ⟨hQp, hQlo⟩).symm
      have hc : Multiset.card (normalizedFactors (𝔭.map (algebraMap (𝓞 K) (𝓞 E)))) = 1 := by
        rw [← Multiset.count_eq_card.2 hev, hcount]
      rw [Multiset.eq_replicate.2 ⟨hc, fun b hb => (hev b hb).symm⟩, Multiset.replicate_one]
    have := Ideal.prod_normalizedFactors_eq_self hI
    rw [hfac, Multiset.prod_singleton] at this
    rw [← this]; exact hP

/-- Every nonzero prime unramified in `E` has an Artin symbol. -/
theorem exists_artinSymbolEq (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥)
    (hunr : Algebra.IsUnramifiedIn (𝓞 E) 𝔭) : ∃ C, ArtinSymbolEq K E 𝔭 C := by
  obtain ⟨𝔓, hP, hlo, σ, hσ⟩ := exists_frob (E := E) 𝔭 h𝔭
  exact ⟨ConjClasses.mk σ, hunr, 𝔓, hP, hlo, σ, ConjClasses.mem_carrier_mk, hσ⟩

/-- The Artin symbol of an unramified prime is a single class. -/
theorem ArtinSymbolEq.unique {𝔭 : Ideal (𝓞 K)} {C C' : ConjClasses (E ≃ₐ[K] E)}
    (h : ArtinSymbolEq K E 𝔭 C) (h' : ArtinSymbolEq K E 𝔭 C') : C = C' := by
  obtain ⟨hunr, 𝔓, hP, hlo, σ, hσC, hσ⟩ := h
  obtain ⟨-, 𝔓', hP', hlo', σ', hσC', hσ'⟩ := h'
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup 𝔭 𝔓 𝔓' (E ≃ₐ[K] E)
  have hc := hσ.conj τ
  rw [hτ] at hc
  have hst : τ * σ * τ⁻¹ = σ' := frob_unique 𝔭 hunr 𝔓' hc hσ'
  rw [← ConjClasses.mem_carrier_iff_mk_eq.1 hσC, ← ConjClasses.mem_carrier_iff_mk_eq.1 hσC',
    ConjClasses.mk_eq_mk_iff_isConj, ← hst]
  exact isConj_iff.2 ⟨τ, rfl⟩

/-- If `[E : K] = 1`, every nonzero prime of `𝓞 K` is unramified in `E`, and its Artin symbol
is the only class. -/
theorem artinSymbolEq_of_finrank_eq_one (hfr : Module.finrank K E = 1) (𝔭 : Ideal (𝓞 K))
    [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥) (C : ConjClasses (E ≃ₐ[K] E)) : ArtinSymbolEq K E 𝔭 C := by
  have hG : Nat.card (E ≃ₐ[K] E) = 1 := by
    rw [IsGalois.card_aut_eq_finrank, hfr]
  have hid := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn 𝔭 (𝓞 E)
    (E ≃ₐ[K] E)
  rw [hG] at hid
  have hunr : Algebra.IsUnramifiedIn (𝓞 E) 𝔭 := by
    rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
    intro 𝔓 hP hPl
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭 𝔓 (E ≃ₐ[K] E)] at hid
    exact (mul_eq_one.1 (mul_eq_one.1 hid).2).1
  obtain ⟨𝔓, hP, hlo, σ, hσ⟩ := exists_frob (E := E) 𝔭 h𝔭
  refine ⟨hunr, 𝔓, hP, hlo, σ, ?_, hσ⟩
  have : Subsingleton (E ≃ₐ[K] E) := (Nat.card_eq_one_iff_unique.1 hG).1
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective C
  rw [ConjClasses.mem_carrier_iff_mk_eq, Subsingleton.elim σ g]

end Artin

/-- `primeIdealCount` depends only on the predicate at nonzero primes. -/
theorem primeIdealCount_congr (K : Type) [Field K] [NumberField K] (x : ℝ)
    {P Q : Ideal (𝓞 K) → Prop} (h : ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → 𝔭 ≠ ⊥ → (P 𝔭 ↔ Q 𝔭)) :
    primeIdealCount K x P = primeIdealCount K x Q := by
  unfold primeIdealCount
  exact Nat.card_congr (Equiv.subtypeEquivRight fun 𝔭 =>
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, (h 𝔭 h1 h2).1 h4⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, (h 𝔭 h1 h2).2 h4⟩⟩)

/-- **The two cases of Proposition 2.6(5)(ii) used in Lemma 5.1(3)**, derived from the general
statement `EffectiveChebotarev` (C7): (a) `E = K` (the class `{1}` of the trivial group; every
nonzero prime counts), and (b) `[E : K] = 2` with the class `{σ₀}`, `σ₀ ≠ 1`, whose primes are
the inert ones (`isPrime_map_iff_artinSymbolEq`); `|C|/|G|` is `1` and `1/2`. -/
theorem EffectiveChebotarev.trivial_and_quadratic (h : EffectiveChebotarev) :
    ∃ cLO > (0 : ℝ), ∃ CLO ≥ (1 : ℝ),
    (∀ (K : Type) [Field K] [NumberField K], 1 < Module.finrank ℚ K →
      ∀ x : ℝ, exp (10 * Module.finrank ℚ K * (log |(discr K : ℝ)|) ^ 2) ≤ x →
        |(primeIdealCount K x (fun _ => True) : ℝ) - Li x| ≤
          exceptionalTerm K x +
            CLO * x * exp (-cLO * (Module.finrank ℚ K : ℝ) ^ (-(1 : ℝ) / 2) * sqrt (log x))) ∧
    (∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E],
      Module.finrank K E = 2 →
      ∀ x : ℝ, exp (10 * Module.finrank ℚ E * (log |(discr E : ℝ)|) ^ 2) ≤ x →
        |(primeIdealCount K x (fun 𝔭 => (𝔭.map (algebraMap (𝓞 K) (𝓞 E))).IsPrime) : ℝ) -
            Li x / 2| ≤
          exceptionalTerm E x / 2 +
            CLO * x * exp (-cLO * (Module.finrank ℚ E : ℝ) ^ (-(1 : ℝ) / 2) * sqrt (log x))) := by
  obtain ⟨cLO, hcLO, CLO, hCLO, hG⟩ := h
  refine ⟨cLO, hcLO, CLO, hCLO, ?_, ?_⟩
  · intro K _ _ hK x hx
    have hone : Nat.card (K ≃ₐ[K] K) = 1 := by
      rw [IsGalois.card_aut_eq_finrank, Module.finrank_self]
    have hsub : Subsingleton (K ≃ₐ[K] K) := (Nat.card_eq_one_iff_unique.1 hone).1
    have hC : Nat.card (ConjClasses.mk (1 : K ≃ₐ[K] K)).carrier = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨inferInstance, ⟨⟨1, ConjClasses.mem_carrier_mk⟩⟩⟩
    have := hG K K hK (ConjClasses.mk 1) x hx
    rwa [hC, hone, primeIdealCount_congr K x (Q := fun _ => True)
      (fun 𝔭 _ h𝔭 => iff_true_intro
        (artinSymbolEq_of_finrank_eq_one (Module.finrank_self K) 𝔭 h𝔭 _)),
      Nat.cast_one, div_one, one_mul, one_mul] at this
  · intro K E _ _ _ _ _ hfr x hx
    have : Algebra.IsQuadraticExtension K E := ⟨hfr⟩
    have hG2 : Nat.card (E ≃ₐ[K] E) = 2 := by rw [IsGalois.card_aut_eq_finrank, hfr]
    have : Nontrivial (E ≃ₐ[K] E) := by
      rw [← Finite.one_lt_card_iff_nontrivial, hG2]; norm_num
    obtain ⟨σ₀, hσ₀⟩ := exists_ne (1 : E ≃ₐ[K] E)
    have hEQ : 1 < Module.finrank ℚ E := by
      rw [← Module.finrank_mul_finrank ℚ K E, hfr]
      have := Module.finrank_pos (R := ℚ) (M := K)
      omega
    have hC : Nat.card (ConjClasses.mk σ₀).carrier = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨σ₀, ConjClasses.mem_carrier_mk⟩⟩⟩
      rw [(mem_carrier_mk_iff_of_finrank_eq_two hfr hσ₀ a).1 a.2,
        (mem_carrier_mk_iff_of_finrank_eq_two hfr hσ₀ b).1 b.2]
    have := hG K E hEQ (ConjClasses.mk σ₀) x hx
    rw [hC, hG2, primeIdealCount_congr K x
      (Q := fun 𝔭 => (𝔭.map (algebraMap (𝓞 K) (𝓞 E))).IsPrime)
      (fun 𝔭 _ h𝔭 => (isPrime_map_iff_artinSymbolEq hfr 𝔭 h𝔭 hσ₀).symm)] at this
    convert this using 2 <;> push_cast <;> ring

end IntegerFactorization
