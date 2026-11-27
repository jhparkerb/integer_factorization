import Mathlib.RingTheory.Length
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Artinian.Module
import IntegerFactorization.Alg.Lengths

/-!
# Length at `𝔭₀` versus cardinality (PDF p. 42, "Proof of (1)")

General commutative-ring lemmas used by `FormField.len_pOf`.
-/

namespace IntegerFactorization

open Module

section CardLength

variable {A : Type} [CommRing A]

/-- A finite `A`-module killed by a power of a maximal ideal `𝔭` with `|A/𝔭| = p` has
`p^ℓ` elements, `ℓ` its length. -/
theorem card_eq_pow_length (𝔭 : Ideal A) [h𝔭 : 𝔭.IsMaximal] {p : ℕ}
    (hcard : Nat.card (A ⧸ 𝔭) = p) (k : ℕ) :
    ∀ (m : ℕ) (M : Type) [AddCommGroup M] [Module A M] [Finite M], Nat.card M = m →
      (∀ r ∈ 𝔭 ^ k, ∀ x : M, r • x = 0) → ∃ ℓ : ℕ, Module.length A M = ℓ ∧ Nat.card M = p ^ ℓ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro M _ _ _ hm hk
    by_cases hM : Subsingleton M
    · refine ⟨0, by simp [Module.length_eq_zero], ?_⟩
      simp [Nat.card_unique]
    · rw [not_subsingleton_iff_nontrivial] at hM
      have : IsArtinian A M := inferInstance
      obtain ⟨N, hNat⟩ := IsAtomic.exists_atom (Submodule A M)
      have hN : IsSimpleModule A N := isSimpleModule_iff_isAtom.2 hNat
      obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hN
      have hle : 𝔭 ^ k ≤ 𝔪 := by
        intro r hr
        have h0 : r • (e.symm 1) = 0 := Subtype.ext (hk r hr (e.symm 1 : M))
        have h1 : r • (1 : A ⧸ 𝔪) = 0 := by
          have := congrArg e h0
          rwa [map_smul, e.apply_symm_apply, map_zero] at this
        rw [Algebra.smul_def, mul_one] at h1
        exact (Ideal.Quotient.eq_zero_iff_mem).1 h1
      have hk0 : k ≠ 0 := by
        rintro rfl
        rw [pow_zero, Ideal.one_eq_top] at hle
        exact h𝔪.ne_top (top_le_iff.1 hle)
      have h𝔭𝔪 : 𝔭 = 𝔪 :=
        h𝔭.eq_of_le h𝔪.ne_top ((h𝔪.isPrime.pow_le_iff hk0).1 hle)
      subst h𝔭𝔪
      have hNcard : Nat.card N = p := by
        rw [Nat.card_congr e.toEquiv, hcard]
      have hp1 : 1 < p := by
        rw [← hcard]
        have : Nontrivial (A ⧸ 𝔭) := Ideal.Quotient.nontrivial_iff.2 h𝔭.ne_top
        have : Finite (A ⧸ 𝔭) := Finite.of_equiv N e.toEquiv
        exact Finite.one_lt_card
      have : Finite (M ⧸ N) := Finite.of_surjective _ N.mkQ_surjective
      have hmul := Submodule.card_eq_card_quotient_mul_card N
      have hpos : 0 < Nat.card (M ⧸ N) := Nat.card_pos
      have hlt : Nat.card (M ⧸ N) < m := by
        rw [hm, hNcard] at hmul
        nlinarith only [hmul, hp1, hpos]
      obtain ⟨ℓ, hℓ, hcℓ⟩ := ih _ hlt (M ⧸ N) rfl (by
        intro r hr x
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N x
        rw [← Submodule.Quotient.mk_smul, hk r hr y, Submodule.Quotient.mk_zero])
      refine ⟨ℓ + 1, ?_, ?_⟩
      · rw [Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype
          N.mkQ_surjective (LinearMap.exact_subtype_mkQ N), hℓ, Module.length_eq_one,
          add_comm]
        norm_cast
      · rw [hmul, hNcard, hcℓ]; ring

end CardLength

section Decomp

open IsArtinianRing

variable {R : Type} [CommRing R] [Finite R]

private theorem finite_maxSpec : Finite (MaximalSpectrum R) :=
  Finite.of_injective (fun I : MaximalSpectrum R => (I.asIdeal : Set R))
    (fun _ _ h => MaximalSpectrum.ext (SetLike.coe_injective h))

/-- Chinese remainder decomposition of a finite commutative ring at a maximal ideal `𝔮`. -/
theorem local_decomp (𝔮 : Ideal R) [h𝔮 : 𝔮.IsMaximal] :
    ∃ n0 : ℕ, ∀ n ≥ n0, (∃ s : R, s ∉ 𝔮 ∧ ∀ y ∈ 𝔮 ^ n, s ^ n * y = 0) ∧
      ∃ (c : ℕ), Nat.card R = Nat.card (R ⧸ 𝔮 ^ n) * c ∧
        ∀ q : ℕ, q.Prime → (∀ I : Ideal R, I.IsMaximal → I ≠ 𝔮 → ¬ q ∣ Nat.card (R ⧸ I ^ n)) →
          ¬ q ∣ c := by
  classical
  have := finite_maxSpec (R := R)
  have := Fintype.ofFinite (MaximalSpectrum R)
  obtain ⟨n0, hn0⟩ := isNilpotent_nilradical (R := R)
  refine ⟨n0, fun n hn => ?_⟩
  have hnil : nilradical R ^ n = ⊥ := by
    have := Ideal.pow_le_pow_right (I := nilradical R) hn
    rw [hn0] at this
    exact le_bot_iff.1 this
  have hinf : nilradical R ^ n = ⨅ I : MaximalSpectrum R, I.asIdeal ^ n :=
    nilradical_pow_eq_iInf R n
  let a : MaximalSpectrum R := ⟨𝔮, h𝔮⟩
  have hs : ∃ s : R, s ∉ 𝔮 ∧ ∀ I : MaximalSpectrum R, I ≠ a → s ∈ I.asIdeal := by
    let S : Finset (MaximalSpectrum R) := Finset.univ.filter (fun I => I ≠ a)
    have hnle : ¬ (∏ I ∈ S, I.asIdeal) ≤ 𝔮 := by
      rw [h𝔮.isPrime.prod_le]
      rintro ⟨I, hI, hle⟩
      have hIa : I ≠ a := (Finset.mem_filter.1 hI).2
      exact hIa (MaximalSpectrum.ext (I.isMaximal.eq_of_le h𝔮.ne_top hle))
    obtain ⟨s, hsP, hs𝔮⟩ := IsConcreteLE.not_le_iff_exists.1 hnle
    refine ⟨s, hs𝔮, fun I hI => ?_⟩
    have hmem : I ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hI⟩
    have h1 : (∏ J ∈ S, J.asIdeal) ≤ I.asIdeal :=
      Ideal.prod_le_inf.trans (Finset.inf_le (f := fun J : MaximalSpectrum R => J.asIdeal) hmem)
    exact h1 hsP
  obtain ⟨s, hs𝔮, hsI⟩ := hs
  refine ⟨⟨s, hs𝔮, fun y hy => ?_⟩, ?_⟩
  · have : s ^ n * y ∈ nilradical R ^ n := by
      rw [hinf, Submodule.mem_iInf]
      intro I
      by_cases hI : I = a
      · subst hI
        exact Ideal.mul_mem_left _ _ hy
      · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (hsI I hI) n)
    rwa [hnil, Ideal.mem_bot] at this
  · let e : R ≃+* (∀ I : MaximalSpectrum R, R ⧸ I.asIdeal ^ n) :=
      (RingEquiv.quotientBot R).symm.trans
        ((Ideal.quotEquivOfEq hnil.symm).trans (quotNilradicalPowEquivPi R n).toRingEquiv)
    have hcard : Nat.card R = ∏ I : MaximalSpectrum R, Nat.card (R ⧸ I.asIdeal ^ n) := by
      rw [← Nat.card_pi]; exact Nat.card_congr e.toEquiv
    refine ⟨∏ I : {I : MaximalSpectrum R // I ≠ a}, Nat.card (R ⧸ I.1.asIdeal ^ n), ?_, ?_⟩
    · rw [hcard, Fintype.prod_eq_mul_prod_subtype_ne _ a]
    · intro q hq hI hdvd
      obtain ⟨I, -, hdI⟩ := hq.prime.exists_mem_finset_dvd hdvd
      exact hI I.1.asIdeal I.1.isMaximal (fun h => I.2 (MaximalSpectrum.ext h)) hdI

/-- If `p ∉ I` for a maximal `I` of a finite ring, then `p ∤ |R/Iⁿ|` (`p` acts bijectively). -/
theorem not_dvd_card_quot_pow (I : Ideal R) [I.IsMaximal] {p : ℕ} (hp : p.Prime)
    (hpI : (p : R) ∉ I) (n : ℕ) : ¬ p ∣ Nat.card (R ⧸ I ^ n) := by
  intro hdvd
  have : Finite (R ⧸ I ^ n) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : Fintype (R ⧸ I ^ n) := Fintype.ofFinite _
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p (by rwa [Nat.card_eq_fintype_card] at hdvd)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hx
    exact hp.one_lt.ne hx
  have h1 : (p : R ⧸ I ^ n) * x = 0 := by
    rw [← nsmul_eq_mul, ← hx]; exact addOrderOf_nsmul_eq_zero x
  have hu : IsUnit (Ideal.Quotient.mk (I ^ n) (p : R)) :=
    Ideal.Quotient.isUnit_mk_pow_of_notMem I hpI
  apply hx0
  obtain ⟨u, hu⟩ := hu
  have h2 : (Ideal.Quotient.mk (I ^ n) (p : R)) * x = 0 := by simpa using h1
  rw [← hu] at h2
  have h3 := congrArg (fun z => ((↑u⁻¹ : (R ⧸ I ^ n)ˣ) : R ⧸ I ^ n) * z) h2
  simpa [← mul_assoc] using h3

end Decomp

section Main

variable {A : Type} [CommRing A]

/-- `lenAt 𝔭 γ` is the length of `A/(γ, 𝔭ⁿ)` for `n` large (`s` kills `𝔭ⁿ` modulo `γ`). -/
theorem lenAt_eq_length_quot (γ : A) (𝔭 : Ideal A) [h𝔭 : 𝔭.IsMaximal] (n : ℕ) (s : A)
    (hs : s ∉ 𝔭) (hsy : ∀ w ∈ 𝔭 ^ n, s ^ n * w ∈ Ideal.span {γ}) :
    lenAt 𝔭 h𝔭.isPrime γ = Module.length A (A ⧸ (Ideal.span {γ} ⊔ 𝔭 ^ n)) := by
  set J : Ideal A := Ideal.span {γ} ⊔ 𝔭 ^ n with hJ
  let L := Localization.AtPrime 𝔭
  let g : A →+* A ⧸ J := Ideal.Quotient.mk J
  have hg : ∀ x : 𝔭.primeCompl, IsUnit (g x) := by
    intro x
    have h1 := Ideal.Quotient.isUnit_mk_pow_of_notMem (I := 𝔭) (n := n) x.2
    have h2 := h1.map (Ideal.Quotient.factor (show 𝔭 ^ n ≤ J from le_sup_right))
    simpa [g] using h2
  let φ : L →+* A ⧸ J := IsLocalization.lift (M := 𝔭.primeCompl) hg
  have hφ : ∀ x : A, φ (algebraMap A L x) = g x := fun x => IsLocalization.lift_eq hg x
  have hφs : Function.Surjective φ := fun t => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
    exact ⟨algebraMap A L x, hφ x⟩
  have hkerφ : RingHom.ker φ = Ideal.span {algebraMap A L γ} := by
    apply le_antisymm
    · intro z hz
      obtain ⟨⟨x, t⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl z
      rw [RingHom.mem_ker] at hz
      have hx : g x = 0 := by
        have := congrArg (fun u => u * φ (algebraMap A L t)) hz
        simp only [zero_mul] at this
        rw [← map_mul, IsLocalization.mk'_spec, hφ] at this
        exact this
      have hxJ : x ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 hx
      obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 hxJ
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hy
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (hsy w hw)
      have hsn : s ^ n ∈ 𝔭.primeCompl := Submonoid.pow_mem _ hs n
      obtain ⟨b, hb⟩ := (IsLocalization.map_units L (⟨s ^ n, hsn⟩ : 𝔭.primeCompl)).exists_right_inv
      have hb' : algebraMap A L (s ^ n) * b = 1 := hb
      have hwL : algebraMap A L w = algebraMap A L u * algebraMap A L γ * b := by
        calc algebraMap A L w = algebraMap A L w * (algebraMap A L (s ^ n) * b) := by
              rw [hb', mul_one]
          _ = algebraMap A L (s ^ n * w) * b := by rw [map_mul]; ring
          _ = _ := by rw [← hu, map_mul]
      show IsLocalization.mk' L (a * γ + w) t ∈ _
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      refine Ideal.mul_mem_right _ _ ?_
      rw [map_add, hwL, map_mul]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)) ?_
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, hφ]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.subset_span rfl))
  letI : Algebra L (A ⧸ J) := φ.toAlgebra
  let f : L →ₐ[L] A ⧸ J := Algebra.ofId L (A ⧸ J)
  have hf : Function.Surjective f := hφs
  have hkerf : RingHom.ker f = Ideal.span {algebraMap A L γ} := hkerφ
  let e : (L ⧸ Ideal.span {algebraMap A L γ}) ≃ₐ[L] A ⧸ J :=
    (Ideal.quotientEquivAlgOfEq L hkerf.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hf)
  calc lenAt 𝔭 h𝔭.isPrime γ = Module.length L (L ⧸ Ideal.span {algebraMap A L γ}) := rfl
    _ = Module.length L (A ⧸ J) := e.toLinearEquiv.length_eq
    _ = Module.length (A ⧸ J) (A ⧸ J) := Module.length_eq_of_surjective hφs
    _ = Module.length A (A ⧸ J) :=
        (Module.length_eq_of_surjective (S := A) Ideal.Quotient.mk_surjective).symm

end Main

end IntegerFactorization
