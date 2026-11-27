import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import IntegerFactorization.Alg.Lengths
import IntegerFactorization.Sec5.VAprime
import IntegerFactorization.Sec5.FormField
import IntegerFactorization.Sec5.Standard
import IntegerFactorization.Sec5.LenPOf
import IntegerFactorization.Sec5.LenPOfIndex
import IntegerFactorization.Sec5.RelDisc
import IntegerFactorization.Params
import IntegerFactorization.Prop25
import IntegerFactorization.Sec3.Brun

/-!
# Lemma 5.1 — enlarged obstruction group and Stark–Chebotarev certification
(PDF pp. 41–43), and the coefficient bound of Lemma 5.2 (PDF p. 43)

Items L5.1(1), L5.1(2), L5.1(3) (probabilistic part), L5.2(bound). The sampler cost of
L5.1(3) and the algorithm of L5.2 are in `Sec5/Algorithms.lean`.

`FormField` packages the number field `K = ℚ(θ)` of a binary form
`f(X, Y) = ∑_{i ≤ d} cᵢ Xⁱ Y^{d−i}` with leading coefficient `c_d`, where `θ = c_d α` has monic
minimal polynomial `f̃(X) = c_d^{d−1} f(X/c_d, 1) = X^d + ∑_{i<d} cᵢ c_d^{d−1−i} Xⁱ`.
-/

namespace IntegerFactorization

open NumberField Polynomial Real

/-- `L_ch = 4⌈(L̂₁ + 1)²⌉ + 40`. -/
noncomputable def Lch (P : Params) : ℕ := 4 * ⌈(P.L1h + 1) ^ 2⌉₊ + 40

open Lengths in
/-- A prime `𝔭` has length `0` at an element outside it (the element is a unit in `A_𝔭`). -/
theorem lenAt_eq_zero_of_not_mem {K : Type} [Field K] [NumberField K] {θ : 𝓞 K}
    (𝔭 : Ideal (monoOrder θ)) (h𝔭 : 𝔭.IsPrime)
    {x : monoOrder θ} (hx : x ∉ 𝔭) : lenAt 𝔭 h𝔭 x = 0 := by
  haveI := h𝔭
  -- UNCHECKED: instance args of `lenAt_eq_ord` / `Ring.ord_of_isUnit`
  rw [Lengths.lenAt_eq_ord θ 𝔭 x]
  exact Ring.ord_of_isUnit
    ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime 𝔭) 𝔭 x).2 hx)

/-- If `x g = n` in `A`, `p ∈ 𝔭 ≠ ⊤` and `p ∤ n`, then `x ∉ 𝔭`. -/
theorem not_mem_of_mul_eq_int {A : Type*} [CommRing A] (𝔭 : Ideal A) (h𝔭 : 𝔭 ≠ ⊤) {p : ℕ}
    (hp : p.Prime) (hpm : (p : A) ∈ 𝔭) {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) (x g : A)
    (hx : x * g = (n : A)) : x ∉ 𝔭 := by
  intro hxm
  have hnm : (n : A) ∈ 𝔭 := hx ▸ 𝔭.mul_mem_right g hxm
  obtain ⟨u, v, huv⟩ := (Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hn
  have h1 : (1 : A) ∈ 𝔭 := by
    have := congrArg (Int.cast : ℤ → A) huv
    push_cast at this
    rw [← this]
    exact 𝔭.add_mem (𝔭.mul_mem_left _ hpm) (𝔭.mul_mem_left _ hnm)
  exact h𝔭 ((Ideal.eq_top_iff_one _).2 h1)

namespace FormField

variable (F : FormField)

/-- `s₀` reduces to `c_d a b⁻¹` in `𝔽_p`. -/
theorem sOf_cast (p : ℕ) [NeZero p] (a b : ℤ) :
    ((F.sOf p a b : ℕ) : ZMod p) = (F.cd : ZMod p) * (a : ZMod p) * ((b : ℤ) : ZMod p)⁻¹ :=
  ZMod.natCast_zmod_val _

/-- `f̃(t) = t^d + ∑_{i<d} cᵢ c_d^{d−1−i} tⁱ`, evaluated through any ring map. -/
theorem ftil_eval₂ {R : Type*} [CommRing R] (ι : ℤ →+* R) (t : R) :
    F.ftil.eval₂ ι t =
      t ^ F.d + ∑ i ∈ Finset.range F.d, ι (F.c i * F.cd ^ (F.d - 1 - i)) * t ^ i := by
  simp only [FormField.ftil, eval₂_add, eval₂_X_pow, Polynomial.eval₂_finsetSum, eval₂_mul,
    eval₂_C]

/-- Homogenization: `b^n (tⁿ + ∑_{i<n} cᵢ tⁱ) = (b t)ⁿ + ∑_{i<n} cᵢ b^{n−i} (b t)ⁱ`. -/
theorem hom_ident {R : Type*} [CommRing R] (n : ℕ) (cs : ℕ → R) (t b : R) :
    b ^ n * (t ^ n + ∑ i ∈ Finset.range n, cs i * t ^ i) =
      (b * t) ^ n + ∑ i ∈ Finset.range n, cs i * b ^ (n - i) * (b * t) ^ i := by
  rw [mul_add, mul_pow, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := (Finset.mem_range.1 hi).le
  have h : b ^ n = b ^ (n - i) * b ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
  rw [h, mul_pow]
  ring

/-- `F(c_d a, b) = c_d^{d−1} f(a, b)` with `F(U, V) = U^d + ∑ cᵢ c_d^{d−1−i} Uⁱ V^{d−i}`. -/
theorem F_ca (hd : 1 ≤ F.d) (a b : ℤ) :
    (F.cd * a) ^ F.d + ∑ i ∈ Finset.range F.d,
        (F.c i * F.cd ^ (F.d - 1 - i)) * b ^ (F.d - i) * (F.cd * a) ^ i
      = F.cd ^ (F.d - 1) * F.fab a b := by
  unfold FormField.fab
  have e : F.cd ^ (F.d - 1) * F.cd = F.cd ^ F.d := by
    rw [← pow_succ]; congr 1; omega
  have hlast : F.cd ^ (F.d - 1) * (F.c F.d * a ^ F.d * b ^ (F.d - F.d)) = (F.cd * a) ^ F.d := by
    show F.cd ^ (F.d - 1) * (F.cd * a ^ F.d * b ^ (F.d - F.d)) = (F.cd * a) ^ F.d
    rw [Nat.sub_self, pow_zero, mul_one, mul_pow, ← e]
    ring
  rw [Finset.sum_range_succ, mul_add, hlast, add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < F.d := Finset.mem_range.1 hi
  have h : F.cd ^ (F.d - 1) = F.cd ^ (F.d - 1 - i) * F.cd ^ i := by
    rw [← pow_add]; congr 1; omega
  rw [h, mul_pow]
  ring

/-- `f̃(θ) = 0` in `A`. -/
theorem aeval_θA_ftil (hF : F.Hyp) : aeval F.θA F.ftil = 0 := by
  apply Subtype.ext
  have h := Polynomial.aeval_algHom_apply (monoOrder F.θ).val F.θA F.ftil
  have h0 : aeval F.θ F.ftil = 0 := by rw [← hF.2.2.2.2.2]; exact minpoly.aeval ℤ F.θ
  exact h.symm.trans h0

/-- Evaluation `ℤ[X] → A`, `X ↦ θ`. -/
noncomputable def ψ : ℤ[X] →+* monoOrder F.θ := (aeval F.θA : ℤ[X] →ₐ[ℤ] monoOrder F.θ).toRingHom

theorem ψ_apply (q : ℤ[X]) : F.ψ q = aeval F.θA q := rfl

theorem ψ_surj : Function.Surjective F.ψ := by
  intro g
  have hmem : (g : 𝓞 F.K) ∈ (aeval F.θ : ℤ[X] →ₐ[ℤ] 𝓞 F.K).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact g.2
  obtain ⟨q, hq⟩ := hmem
  refine ⟨q, Subtype.ext ?_⟩
  have h := Polynomial.aeval_algHom_apply (monoOrder F.θ).val F.θA q
  exact h.symm.trans hq

/-- The kernel of `ψ` is generated by `f̃` (as `f̃ = minpoly_ℤ θ`). -/
theorem ftil_dvd_of_ψ (hF : F.Hyp) {β : ℤ[X]} (h : F.ψ β = 0) : F.ftil ∣ β := by
  have hint : IsIntegral ℤ F.θ := IsIntegral.of_finite ℤ F.θ
  rw [← hF.2.2.2.2.2]
  apply minpoly.isIntegrallyClosed_dvd hint
  have h' := Polynomial.aeval_algHom_apply (monoOrder F.θ).val F.θA β
  have h0 : (monoOrder F.θ).val (aeval F.θA β) = 0 := by
    rw [← F.ψ_apply β, h, map_zero]
  exact h'.trans h0

/-- `(p, θ − s) ⊆ A` is maximal when `p ∣ f̃(s)`. -/
theorem span_isMaximal (hF : F.Hyp) {p : ℕ} (hp : p.Prime) (s : ℕ)
    (hs : (p : ℤ) ∣ F.ftil.eval (s : ℤ)) :
    (Ideal.span {(p : monoOrder F.θ), F.θA - (s : monoOrder F.θ)}).IsMaximal := by
  haveI := Fact.mk hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let φ0 : ℤ[X] →+* ZMod p := Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) (s : ZMod p)
  have hφ0 : ∀ q : ℤ[X], φ0 q = ((q.eval (s : ℤ) : ℤ) : ZMod p) := by
    intro q
    have h1 : (s : ZMod p) = (Int.castRingHom (ZMod p)) (s : ℤ) := by simp
    show q.eval₂ (Int.castRingHom (ZMod p)) (s : ZMod p) = _
    rw [h1, Polynomial.eval₂_hom]
    try simp
  have hsurj : Function.Surjective φ0 := by
    intro z
    refine ⟨Polynomial.C (z.val : ℤ), ?_⟩
    rw [hφ0, Polynomial.eval_C, Int.cast_natCast, ZMod.natCast_zmod_val]
  set M : Ideal ℤ[X] := Ideal.span {Polynomial.C (p : ℤ), X - Polynomial.C (s : ℤ)} with hMdef
  have hM : RingHom.ker φ0 = M := by
    rw [hMdef]
    apply le_antisymm
    · intro q hq
      rw [RingHom.mem_ker, hφ0] at hq
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hq
      have e := Polynomial.modByMonic_add_div q (X - Polynomial.C (s : ℤ))
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, ht] at e
      rw [← e]
      refine Ideal.add_mem _ ?_ ?_
      · rw [Polynomial.C_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · exact Ideal.mul_mem_right _ _
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · rw [Ideal.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · simp [RingHom.mem_ker, φ0]
      · simp [RingHom.mem_ker, φ0]
  have hMmax : M.IsMaximal := by
    rw [← hM]; exact RingHom.ker_isMaximal_of_surjective φ0 hsurj
  have hmap : Ideal.span {(p : monoOrder F.θ), F.θA - (s : monoOrder F.θ)} = M.map F.ψ := by
    rw [hMdef, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    simp [ψ_apply]
  rw [hmap]
  rcases Ideal.map_eq_top_or_isMaximal_of_surjective F.ψ F.ψ_surj hMmax with htop | h
  · exfalso
    have hftil : F.ftil ∈ M := by
      rw [← hM, RingHom.mem_ker, hφ0]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hs
    have hkerle : RingHom.ker F.ψ ≤ M := by
      intro q hq
      obtain ⟨r, hr⟩ := F.ftil_dvd_of_ψ hF (RingHom.mem_ker.1 hq)
      rw [hr]
      exact Ideal.mul_mem_right _ _ hftil
    have h2 := Ideal.comap_map_of_surjective F.ψ F.ψ_surj M
    rw [htop, Ideal.comap_top, ← RingHom.ker_eq_comap_bot, sup_eq_left.2 hkerle] at h2
    exact hMmax.ne_top h2.symm
  · exact h

/-- Norm of `γ(a, b)` (PDF p. 42, "Proof of (1)"): `N(γ) = ∏_k (c_d a − b θ_k)
= b^d f̃(c_d a / b) = c_d^{d−1} f(a, b)`; for `b = 0` it is `(c_d a)^d = c_d^{d-1} f(a, 0)`. -/
theorem norm_γ (hF : F.Hyp) (a b : ℤ) :
    Algebra.norm ℤ (F.γ a b : 𝓞 F.K) = F.cd ^ (F.d - 1) * F.fab a b := by
  have hd1 : 1 ≤ F.d := by have := hF.2.2.2.1; omega
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int]
  -- UNCHECKED: coercion simp set for `𝓞 K → K` and `monoOrder → 𝓞 K`
  have hy : (((F.γ a b : monoOrder F.θ) : 𝓞 F.K) : F.K) =
      ((F.cd * a : ℤ) : ℚ) • (1 : F.K) - (b : ℚ) • (F.θ : F.K) := by
    rw [Rat.smul_def, Rat.smul_def]
    unfold FormField.γ FormField.θA
    simp
  have hint : IsIntegral ℚ (F.θ : F.K) := IsIntegral.of_finite ℚ _
  let pb : PowerBasis ℚ F.K := PowerBasis.ofAdjoinEqTop hint hF.1
  have hgen : pb.gen = (F.θ : F.K) := rfl
  have hn : pb.dim = F.d := by rw [← pb.finrank]; exact hF.2.1
  have hcp : (Algebra.leftMulMatrix pb.basis (F.θ : F.K)).charpoly = minpoly ℚ (F.θ : F.K) :=
    charpoly_leftMulMatrix pb
  have hmin : minpoly ℚ (F.θ : F.K) = F.ftil.map (algebraMap ℤ ℚ) := by
    have hint' : IsIntegral ℤ (F.θ : F.K) := RingOfIntegers.isIntegral_coe F.θ
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint']
    have h2 : minpoly ℤ (F.θ : F.K) = minpoly ℤ F.θ :=
      minpoly.algebraMap_eq (IsFractionRing.injective (𝓞 F.K) F.K) F.θ
    rw [h2, hF.2.2.2.2.2]
  rw [hy, Algebra.norm_eq_matrix_det pb.basis, map_sub, map_smul, map_smul, map_one]
  have e1 := congrArg (Int.cast : ℤ → ℚ) (F.F_ca hd1 a b)
  by_cases hb : b = 0
  · subst hb
    have hsum : ∑ i ∈ Finset.range F.d,
        (F.c i * F.cd ^ (F.d - 1 - i)) * (0 : ℤ) ^ (F.d - i) * (F.cd * a) ^ i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have : F.d - i ≠ 0 := by have := Finset.mem_range.1 hi; omega
      simp [zero_pow this]
    have e0 := F.F_ca hd1 a 0
    rw [hsum, add_zero] at e0
    rw [← e0]
    simp [Matrix.det_smul, hn]
  · have hbQ : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hb
    have hbt : (b : ℚ) * (((F.cd * a : ℤ) : ℚ) / b) = ((F.cd * a : ℤ) : ℚ) := by
      field_simp
    have hfac : ((F.cd * a : ℤ) : ℚ) • (1 : Matrix (Fin pb.dim) (Fin pb.dim) ℚ) -
        (b : ℚ) • Algebra.leftMulMatrix pb.basis (F.θ : F.K) =
        (b : ℚ) • ((((F.cd * a : ℤ) : ℚ) / b) • (1 : Matrix (Fin pb.dim) (Fin pb.dim) ℚ) -
          Algebra.leftMulMatrix pb.basis (F.θ : F.K)) := by
      rw [smul_sub, smul_smul, hbt]
    rw [hfac, Matrix.det_smul, Fintype.card_fin]
    have hdet : (((((F.cd * a : ℤ) : ℚ) / b) • (1 : Matrix (Fin pb.dim) (Fin pb.dim) ℚ) -
          Algebra.leftMulMatrix pb.basis (F.θ : F.K))).det =
        F.ftil.eval₂ (algebraMap ℤ ℚ) ((((F.cd * a : ℤ) : ℚ) / b)) := by
      rw [← Polynomial.eval_map, ← hmin, ← hcp, Matrix.eval_charpoly,
        Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    rw [hdet, F.ftil_eval₂, hn]
    have h1 := hom_ident F.d (fun i => (algebraMap ℤ ℚ) (F.c i * F.cd ^ (F.d - 1 - i)))
      ((((F.cd * a : ℤ) : ℚ) / b)) (b : ℚ)
    rw [hbt] at h1
    rw [h1]
    simp only [eq_intCast]
    push_cast at e1 ⊢
    linear_combination e1

/-- Cofactor: `γ(a, b) g = c_d^{d−1} f(a, b)` in `A` for some `g ∈ A`. Reason: with `F(U, V) =
U^d + ∑ cᵢ c_d^{d−1−i} Uⁱ V^{d−i}` we have `F(c_d a, b) = c_d^{d−1} f(a, b)`, and
`F(c_d a, b) − F(bX, b) = (c_d a − bX) g(X)` in `ℤ[X]` while `F(bX, b) = b^d f̃(X) = 0` in `A`. -/
theorem γ_cofactor (hF : F.Hyp) (a b : ℤ) :
    ∃ g : monoOrder F.θ, F.γ a b * g = ((F.cd ^ (F.d - 1) * F.fab a b : ℤ) : monoOrder F.θ) := by
  have hd1 : 1 ≤ F.d := by have := hF.2.2.2.1; omega
  have hroot : aeval F.θA F.ftil = 0 := F.aeval_θA_ftil hF
  let cs : ℕ → monoOrder F.θ := fun i => ((F.c i * F.cd ^ (F.d - 1 - i) : ℤ) : monoOrder F.θ)
  let P : (monoOrder F.θ)[X] := X ^ F.d + ∑ i ∈ Finset.range F.d,
    Polynomial.C (cs i * (b : monoOrder F.θ) ^ (F.d - i)) * X ^ i
  obtain ⟨g, hg⟩ := Polynomial.sub_dvd_eval_sub (((F.cd * a : ℤ) : monoOrder F.θ))
    ((b : monoOrder F.θ) * F.θA) P
  refine ⟨g, ?_⟩
  have hu : P.eval (((F.cd * a : ℤ) : monoOrder F.θ)) =
      ((F.cd ^ (F.d - 1) * F.fab a b : ℤ) : monoOrder F.θ) := by
    have h := congrArg (Int.cast : ℤ → monoOrder F.θ) (F.F_ca hd1 a b)
    simpa [P, cs, Polynomial.eval_finsetSum] using h
  have hv : P.eval ((b : monoOrder F.θ) * F.θA) = 0 := by
    have h1 := hom_ident F.d cs F.θA (b : monoOrder F.θ)
    have h2 : F.θA ^ F.d + ∑ i ∈ Finset.range F.d, cs i * F.θA ^ i = 0 := by
      have h3 := hroot
      rw [aeval_def, F.ftil_eval₂] at h3
      simpa [cs] using h3
    rw [h2, mul_zero] at h1
    simp only [P, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
    exact h1.symm
  rw [hu, hv, sub_zero] at hg
  exact hg.symm

/-- `p ∣ f(a, b)`, `p ∤ c_d`, `gcd(a, b) = 1` force `p ∤ b` (`f(a, b) ≡ c_d a^d mod b`). -/
theorem not_dvd_b (a b : ℤ) (hab : Int.gcd a b = 1) {p : ℕ} (hp : p.Prime)
    (hpc : ¬ (p : ℤ) ∣ F.cd) (hpf : (p : ℤ) ∣ F.fab a b) : ¬ (p : ℤ) ∣ b := by
  intro hpb
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hsum : (p : ℤ) ∣ ∑ i ∈ Finset.range F.d, F.c i * a ^ i * b ^ (F.d - i) := by
    apply Finset.dvd_sum
    intro i hi
    have hi' : i < F.d := Finset.mem_range.1 hi
    exact Dvd.dvd.mul_left (dvd_pow hpb (by omega)) _
  have hlast : (p : ℤ) ∣ F.c F.d * a ^ F.d := by
    have h := hpf
    unfold FormField.fab at h
    rw [Finset.sum_range_succ] at h
    simp only [Nat.sub_self, pow_zero, mul_one] at h
    exact (dvd_add_right hsum).1 h
  rcases hpp.dvd_or_dvd hlast with h | h
  · exact hpc h
  · have hpa : (p : ℤ) ∣ a := hpp.dvd_of_dvd_pow h
    -- UNCHECKED: exact form of `Int.dvd_gcd` and the cast `↑(Int.gcd a b)`
    have h2 := Int.dvd_gcd hpa hpb
    rw [hab] at h2
    have h3 : p ∣ 1 := by exact_mod_cast h2
    exact hp.one_lt.ne' (Nat.dvd_one.1 h3)

/-- `p ∣ f̃(s₀)` for `s₀ = c_d a b⁻¹ mod p` when `p ∣ f(a, b)`, `p ∤ c_d`, `gcd(a,b) = 1`. -/
theorem sOf_root (hF : F.Hyp) (a b : ℤ) (hab : Int.gcd a b = 1) {p : ℕ} (hp : p.Prime)
    (hpc : ¬ (p : ℤ) ∣ F.cd) (hpf : (p : ℤ) ∣ F.fab a b) :
    (p : ℤ) ∣ F.ftil.eval ((F.sOf p a b : ℕ) : ℤ) := by
  haveI := Fact.mk hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hd1 : 1 ≤ F.d := by have := hF.2.2.2.1; omega
  have hb0 : ((b : ℤ) : ZMod p) ≠ 0 := fun h =>
    F.not_dvd_b a b hab hp hpc hpf ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).1 h)
  set t : ZMod p := (F.cd : ZMod p) * (a : ZMod p) * ((b : ℤ) : ZMod p)⁻¹ with ht
  have hbt : ((b : ℤ) : ZMod p) * t = (F.cd : ZMod p) * (a : ZMod p) := by
    rw [ht, mul_left_comm, mul_inv_cancel₀ hb0, mul_one]
  have hts : (Int.castRingHom (ZMod p)) ((F.sOf p a b : ℕ) : ℤ) = t := by
    rw [eq_intCast, Int.cast_natCast]; exact F.sOf_cast p a b
  have hev := Polynomial.eval₂_hom (p := F.ftil) (Int.castRingHom (ZMod p))
    ((F.sOf p a b : ℕ) : ℤ)
  rw [hts] at hev
  have hroot : F.ftil.eval₂ (Int.castRingHom (ZMod p)) t = 0 := by
    rw [F.ftil_eval₂]
    have h1 := hom_ident F.d (fun i => (((F.c i * F.cd ^ (F.d - 1 - i) : ℤ)) : ZMod p)) t
      ((b : ℤ) : ZMod p)
    have E : ((b : ℤ) : ZMod p) ^ F.d *
        (t ^ F.d + ∑ i ∈ Finset.range F.d,
          (Int.castRingHom (ZMod p)) (F.c i * F.cd ^ (F.d - 1 - i)) * t ^ i) = 0 := by
      simp only [eq_intCast]
      rw [h1, hbt]
      have e1 := congrArg (Int.cast : ℤ → ZMod p) (F.F_ca hd1 a b)
      have e2 : ((F.fab a b : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hpf
      push_cast at e1 ⊢
      linear_combination e1 + ((F.cd : ZMod p) ^ (F.d - 1)) * e2
    rcases mul_eq_zero.1 E with h | h
    · exact absurd (pow_eq_zero_iff (by omega) |>.1 h) hb0
    · exact h
  have h3 : ((F.ftil.eval ((F.sOf p a b : ℕ) : ℤ) : ℤ) : ZMod p) = 0 := by
    have := hev.symm.trans hroot
    simpa using this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h3

/-- `𝔭₀ = (p, θ − s₀)` is a maximal ideal of `A` with `A/𝔭₀ ≅ 𝔽_p` (PDF p. 42);
needs `f̃(s₀) ≡ 0 (mod p)`, i.e. `b^d f̃(s₀) ≡ c_d^{d−1} f(a, b) ≡ 0`. -/
theorem pOf_isMaximal (hF : F.Hyp) (a b : ℤ) (hab : Int.gcd a b = 1) {p : ℕ} (hp : p.Prime)
    (hpc : ¬ (p : ℤ) ∣ F.cd) (hpf : (p : ℤ) ∣ F.fab a b) : (F.pOf p a b).IsMaximal := by
  unfold FormField.pOf
  exact F.span_isMaximal hF hp _ (F.sOf_root hF a b hab hp hpc hpf)

/-- Any maximal `𝔭 ∋ p` of `A` containing `γ(a, b)` equals `𝔭₀`: `b` is invertible mod `p`, so
`θ − s₀ ∈ 𝔭`, hence `𝔭₀ ⊆ 𝔭`, and `𝔭₀` is maximal (PDF p. 42). -/
theorem γ_not_mem_of_ne (hF : F.Hyp) (a b : ℤ) (hab : Int.gcd a b = 1) {p : ℕ} (hp : p.Prime)
    (hpc : ¬ (p : ℤ) ∣ F.cd) (hpf : (p : ℤ) ∣ F.fab a b)
    (𝔭 : Ideal (monoOrder F.θ)) (h𝔭 : 𝔭.IsMaximal) (hpm : (p : monoOrder F.θ) ∈ 𝔭)
    (hne : 𝔭 ≠ F.pOf p a b) : F.γ a b ∉ 𝔭 := by
  haveI := Fact.mk hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  intro hγ
  apply hne
  have hmax := F.pOf_isMaximal hF a b hab hp hpc hpf
  have hb0 : ((b : ℤ) : ZMod p) ≠ 0 := fun h =>
    F.not_dvd_b a b hab hp hpc hpf ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).1 h)
  obtain ⟨t, htv⟩ : ∃ t : ℕ, (t : ZMod p) = ((b : ℤ) : ZMod p)⁻¹ := ⟨_, ZMod.natCast_zmod_val _⟩
  have hbt : (((b * t - 1 : ℤ)) : ZMod p) = 0 := by
    push_cast
    rw [htv, mul_inv_cancel₀ hb0, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hbt
  have hsm : ((((F.sOf p a b : ℕ) : ℤ) - F.cd * a * t : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [F.sOf_cast p a b, htv]
    ring
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hsm
  have hbk : (b : monoOrder F.θ) * (t : monoOrder F.θ) =
      1 + (p : monoOrder F.θ) * (k : monoOrder F.θ) := by
    have h := congrArg (Int.cast : ℤ → monoOrder F.θ) hk
    push_cast at h
    linear_combination h
  have hsm' : ((F.sOf p a b : ℕ) : monoOrder F.θ) =
      (F.cd : monoOrder F.θ) * (a : monoOrder F.θ) * (t : monoOrder F.θ) +
        (p : monoOrder F.θ) * (m : monoOrder F.θ) := by
    have h := congrArg (Int.cast : ℤ → monoOrder F.θ) hm
    push_cast at h
    linear_combination h
  have key : F.θA - ((F.sOf p a b : ℕ) : monoOrder F.θ) =
      -(t : monoOrder F.θ) * F.γ a b - (p : monoOrder F.θ) * ((k : monoOrder F.θ) * F.θA + m) := by
    unfold FormField.γ
    push_cast
    linear_combination (-F.θA) * hbk - hsm'
  have hθ : F.θA - ((F.sOf p a b : ℕ) : monoOrder F.θ) ∈ 𝔭 := by
    rw [key]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hγ) (Ideal.mul_mem_right _ _ hpm)
  have hle : F.pOf p a b ≤ 𝔭 := by
    unfold FormField.pOf
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hpm
    · exact hθ
  exact (hmax.eq_of_le h𝔭.ne_top hle).symm

/-- `γ(a, b) ≠ 0` for coprime `(a, b)` (else `θ = c_d a / b ∈ ℚ`, or `c_d a = 0`). -/
theorem γ_coe_ne_zero (hF : F.Hyp) (a b : ℤ) (hab : Int.gcd a b = 1) :
    ((F.γ a b : monoOrder F.θ) : 𝓞 F.K) ≠ 0 := by
  intro h
  have hK : ((F.cd * a : ℤ) : F.K) = (b : F.K) * (F.θ : F.K) := by
    have h0 : (((F.γ a b : monoOrder F.θ) : 𝓞 F.K) : F.K) = 0 := by rw [h]; simp
    unfold FormField.γ FormField.θA at h0
    simp at h0
    have hθc : (algebraMap (𝓞 F.K) F.K) F.θ = (F.θ : F.K) := rfl
    rw [hθc] at h0
    push_cast
    linear_combination h0
  have hcd0 : (F.cd : ℤ) ≠ 0 := by have := hF.2.2.2.2.1; omega
  by_cases hb : b = 0
  · subst hb
    have h1 : ((F.cd * a : ℤ) : F.K) = 0 := by simpa using hK
    have h2 : F.cd * a = 0 := by exact_mod_cast h1
    have ha : a = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h hcd0
      · exact h
    subst ha
    simp at hab
  · have hbK : (b : F.K) ≠ 0 := by exact_mod_cast hb
    have hθ : (F.θ : F.K) = algebraMap ℚ F.K (((F.cd * a : ℤ) : ℚ) / b) := by
      rw [map_div₀]
      simp only [eq_ratCast, Rat.cast_intCast]
      field_simp
      linear_combination -hK
    have hle : Algebra.adjoin ℚ {(F.θ : F.K)} ≤ ⊥ := by
      refine Algebra.adjoin_le ?_
      rw [Set.singleton_subset_iff, SetLike.mem_coe, Algebra.mem_bot]
      exact ⟨_, hθ.symm⟩
    rw [hF.1] at hle
    have h1 : Module.finrank ℚ F.K = 1 :=
      Subalgebra.bot_eq_top_iff_finrank_eq_one.1 (top_le_iff.1 hle)
    have := hF.2.1
    have := hF.2.2.2.1
    omega

theorem fab_ne_zero (hF : F.Hyp) (a b : ℤ) (hab : Int.gcd a b = 1) : F.fab a b ≠ 0 := by
  intro h0
  have hn := F.norm_γ hF a b
  rw [h0, mul_zero] at hn
  exact F.γ_coe_ne_zero hF a b hab (Algebra.norm_eq_zero_iff.1 hn)

/-- `A/𝔭₀ ≅ 𝔽_p` and `γ(a, b) ∈ 𝔭₀` (PDF p. 42). -/
theorem pOf_card_and_mem (hF : F.Hyp) (a b : ℤ) (hab : Int.gcd a b = 1) {p : ℕ} (hp : p.Prime)
    (hpc : ¬ (p : ℤ) ∣ F.cd) (hpf : (p : ℤ) ∣ F.fab a b) :
    Nat.card (monoOrder F.θ ⧸ F.pOf p a b) = p ∧ F.γ a b ∈ F.pOf p a b := by
  haveI := Fact.mk hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hmax := F.pOf_isMaximal hF a b hab hp hpc hpf
  have hroot := F.sOf_root hF a b hab hp hpc hpf
  let φ0 : ℤ[X] →+* ZMod p :=
    Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) ((F.sOf p a b : ℕ) : ZMod p)
  have hφ0 : ∀ q : ℤ[X], φ0 q = ((q.eval ((F.sOf p a b : ℕ) : ℤ) : ℤ) : ZMod p) := by
    intro q
    have h1 : ((F.sOf p a b : ℕ) : ZMod p) =
        (Int.castRingHom (ZMod p)) ((F.sOf p a b : ℕ) : ℤ) := by simp
    show q.eval₂ (Int.castRingHom (ZMod p)) ((F.sOf p a b : ℕ) : ZMod p) = _
    rw [h1, Polynomial.eval₂_hom]
    try simp
  have hker : RingHom.ker F.ψ ≤ RingHom.ker φ0 := by
    intro q hq
    obtain ⟨r, hr⟩ := F.ftil_dvd_of_ψ hF (RingHom.mem_ker.1 hq)
    rw [RingHom.mem_ker, hr, map_mul, hφ0 F.ftil,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hroot, zero_mul]
  let ρ : monoOrder F.θ →+* ZMod p := RingHom.liftOfSurjective F.ψ F.ψ_surj ⟨φ0, hker⟩
  have hρ : ∀ q : ℤ[X], ρ (F.ψ q) = φ0 q := fun q =>
    RingHom.liftOfSurjective_comp_apply F.ψ F.ψ_surj ⟨φ0, hker⟩ q
  have hρθ : ρ F.θA = ((F.sOf p a b : ℕ) : ZMod p) := by
    have := hρ X
    rwa [show F.ψ X = F.θA by simp [ψ_apply], show φ0 X = ((F.sOf p a b : ℕ) : ZMod p) by
      simp [φ0]] at this
  have hρsurj : Function.Surjective ρ := fun z => ⟨F.ψ (Polynomial.C (z.val : ℤ)), by
    rw [hρ]; simp [φ0]⟩
  have hρnat : ρ (p : monoOrder F.θ) = 0 := by simp
  have hle : F.pOf p a b ≤ RingHom.ker ρ := by
    unfold FormField.pOf
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hρnat
    · show ρ _ = 0
      rw [map_sub, hρθ]; simp
  have hne : RingHom.ker ρ ≠ ⊤ := RingHom.ker_ne_top ρ
  have heq : F.pOf p a b = RingHom.ker ρ := hmax.eq_of_le hne hle
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective hρsurj).toEquiv).trans
      (Nat.card_zmod p)
  · rw [heq, RingHom.mem_ker]
    have hb0 : ((b : ℤ) : ZMod p) ≠ 0 := fun h =>
      F.not_dvd_b a b hab hp hpc hpf ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).1 h)
    unfold FormField.γ
    rw [map_sub, map_mul, hρθ, F.sOf_cast p a b]
    simp only [map_intCast]
    push_cast
    have h1 : (b : ZMod p) * (b : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hb0
    linear_combination (-(F.cd : ZMod p) * (a : ZMod p)) * h1

/-- The length at `𝔭₀`: `[A_{𝔭₀} : γ A_{𝔭₀}] = p^{v_p(c_d^{d−1} f(a,b))} = p^{v_p(f(a,b))}`, and the
residue field is `𝔽_p`, so the length is `v_p(f(a, b))` (PDF p. 42). `f(a, b) ≠ 0`
since `f̃` is irreducible of degree `≥ 3` (no rational root). -/
theorem len_pOf (hC : ClassicalInputs)
    (hF : F.Hyp) (a b : ℤ) (hab : Int.gcd a b = 1) {p : ℕ} (hp : p.Prime)
    (hpc : ¬ (p : ℤ) ∣ F.cd) (hpf : (p : ℤ) ∣ F.fab a b) (h₀ : (F.pOf p a b).IsMaximal) :
    lenAt (F.pOf p a b) h₀.isPrime (F.γ a b) = padicValInt p (F.fab a b) := by
  have hd1 : 1 ≤ F.d := by have := hF.2.2.2.1; omega
  have hcd0 : F.cd ≠ 0 := by have := hF.2.2.2.2.1; omega
  have hf0 := F.fab_ne_zero hF a b hab
  have hγ0 := F.γ_coe_ne_zero hF a b hab
  have hγ0' : F.γ a b ≠ 0 := fun h => hγ0 (by rw [h]; rfl)
  have hcardA := card_quot_span_eq_natAbs_norm hC.discIndex F.θ hF.1 (F.γ a b) hγ0
  rw [F.norm_γ hF a b] at hcardA
  obtain ⟨hcard, hγmem⟩ := F.pOf_card_and_mem hF a b hab hp hpc hpf
  have hne : (F.cd ^ (F.d - 1) * F.fab a b).natAbs ≠ 0 := by
    simpa [hcd0, hf0] using And.intro (pow_ne_zero (F.d - 1) hcd0) hf0
  haveI : Finite (monoOrder F.θ ⧸ Ideal.span {F.γ a b}) :=
    Nat.finite_of_card_ne_zero (by rw [hcardA]; exact hne)
  obtain ⟨ℓ, c, hℓ, hcc, hpc'⟩ := len_eq_of_card (F.γ a b) (F.pOf p a b) hp hcard hγmem
    (fun 𝔪 h𝔪 hγ hne' hpm => F.γ_not_mem_of_ne hF a b hab hp hpc hpf 𝔪 h𝔪 hpm hne' hγ)
  rw [hℓ]
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hne (by rw [← hcardA, hcc]; simp)
  have hval : padicValNat p (F.cd ^ (F.d - 1) * F.fab a b).natAbs = ℓ := by
    have := Fact.mk hp
    rw [← hcardA, hcc, Nat.padicValNat_def, Nat.multiplicity_mul (pow_ne_zero _ hp.ne_zero) hc0,
      Nat.multiplicity_prime_pow, Nat.multiplicity_eq_zero_iff.2 (Or.inr (Or.inr hpc')), add_zero]
  have hv2 : padicValNat p (F.cd ^ (F.d - 1) * F.fab a b).natAbs = padicValInt p (F.fab a b) := by
    have := Fact.mk hp
    have hcn : ¬ p ∣ F.cd.natAbs := fun h => hpc (Int.natCast_dvd.2 h)
    rw [Int.natAbs_mul, Int.natAbs_pow, Nat.padicValNat_def,
      Nat.multiplicity_mul (pow_ne_zero _ (Int.natAbs_ne_zero.2 hcd0))
        (Int.natAbs_ne_zero.2 hf0), Nat.multiplicity_pow,
      Nat.multiplicity_eq_zero_iff.2 (Or.inr (Or.inr hcn)), mul_zero, zero_add, padicValInt]
  rw [← hv2, hval]

end FormField

/-- **L5.1(1)** norm and local lengths of `γ(a, b)` away from `c_d`. -/
theorem lemma_5_1_1 (hC : ClassicalInputs)
    (F : FormField) (hF : F.Hyp) (a b : ℤ) (hab : Int.gcd a b = 1) :
    Algebra.norm ℤ (F.γ a b : 𝓞 F.K) = F.cd ^ (F.d - 1) * F.fab a b ∧
    ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ F.cd →
      (¬ (p : ℤ) ∣ F.fab a b → ∀ (𝔭 : Ideal (monoOrder F.θ)) (h𝔭 : 𝔭.IsMaximal),
        (p : monoOrder F.θ) ∈ 𝔭 → lenAt 𝔭 h𝔭.isPrime (F.γ a b) = 0) ∧
      ((p : ℤ) ∣ F.fab a b →
        ¬ (p : ℤ) ∣ b ∧
        let s₀ : ℕ := ((F.cd * a : ZMod p) * (b : ZMod p)⁻¹).val
        let 𝔭₀ : Ideal (monoOrder F.θ) := Ideal.span {(p : monoOrder F.θ), F.θA - s₀}
        ∃ h₀ : 𝔭₀.IsMaximal,
          lenAt 𝔭₀ h₀.isPrime (F.γ a b) = padicValInt p (F.fab a b) ∧
          ∀ (𝔭 : Ideal (monoOrder F.θ)) (h𝔭 : 𝔭.IsMaximal), (p : monoOrder F.θ) ∈ 𝔭 → 𝔭 ≠ 𝔭₀ →
            lenAt 𝔭 h𝔭.isPrime (F.γ a b) = 0) := by
  refine ⟨F.norm_γ hF a b, fun p hp hpc => ⟨?_, ?_⟩⟩
  · intro hpf 𝔭 h𝔭 hpm
    obtain ⟨g, hg⟩ := F.γ_cofactor hF a b
    have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    have hn : ¬ (p : ℤ) ∣ F.cd ^ (F.d - 1) * F.fab a b := fun h =>
      (hpp.dvd_or_dvd h).elim (fun h' => hpc (hpp.dvd_of_dvd_pow h')) hpf
    exact lenAt_eq_zero_of_not_mem 𝔭 h𝔭.isPrime
      (not_mem_of_mul_eq_int 𝔭 h𝔭.ne_top hp hpm hn _ g hg)
  · intro hpf
    refine ⟨F.not_dvd_b a b hab hp hpc hpf, ?_⟩
    intro s₀ 𝔭₀
    -- UNCHECKED: `s₀`, `𝔭₀` are let-variables defeq to `F.sOf p a b`, `F.pOf p a b`
    have h₀ := F.pOf_isMaximal hF a b hab hp hpc hpf
    exact ⟨h₀, F.len_pOf hC hF a b hab hp hpc hpf h₀,
      fun 𝔭 h𝔭 hpm hne => lenAt_eq_zero_of_not_mem 𝔭 h𝔭.isPrime
        (F.γ_not_mem_of_ne hF a b hab hp hpc hpf 𝔭 h𝔭 hpm hne)⟩

/-- The enlarged obstruction group `V′_A = V_A^{(c_d)}` and `H′ = V′_A/(K^×)²`. -/
abbrev FormField.VA' (F : FormField) (hF : F.Hyp) : Subgroup F.Kˣ :=
  VA F.θ hF.1 F.cd.toNat

/-- L5.1(2), dimension (PDF p. 41, proof p. 42): the map `x ↦ (l_𝔭(x) mod 2)_{𝔭 ∋ p, p ∣ c_d}`
`V′_A → 𝔽₂^{≤ d ω(c_d)}` has kernel `V_A`, so `D ≤ dim V_A/(K^×)² + d log₂ c_d`; then Prop
2.5(2). -/
theorem VA'_card_bound (F : FormField) (hF : F.Hyp) :
    Finite (modSquares (F.VA' hF)) ∧
    (Nat.card (modSquares (F.VA' hF)) : ℝ) ≤
      2 ^ (2 * F.d * logb 2 (|(discTilde F.θ : ℝ)| + 4) + F.d + F.d * logb 2 F.cd) := by
  have hcd1 : 1 ≤ F.cd := hF.2.2.2.2.1
  have hc0 : F.cd.toNat ≠ 0 := by omega
  obtain ⟨hfin, hle⟩ := card_modSquares_VA_le F.θ hF.1 F.cd.toNat hc0
  obtain ⟨-, -, hb⟩ := prop_2_5_2 F.θ hF.1
  refine ⟨hfin, ?_⟩
  have hd : Module.finrank ℚ F.K = F.d := hF.2.1
  have hb' : (Nat.card (modSquares (VA F.θ hF.1 1)) : ℝ) ≤
      2 ^ (2 * F.d * logb 2 (|(discTilde F.θ : ℝ)| + 4) + F.d) := by
    have e : ∀ n : ℕ, n = F.d → (Nat.card (modSquares (VA F.θ hF.1 1)) : ℝ) ≤
        2 ^ (2 * (n : ℝ) * logb 2 (|(discTilde F.θ : ℝ)| + 4) + n) →
        (Nat.card (modSquares (VA F.θ hF.1 1)) : ℝ) ≤
          2 ^ (2 * F.d * logb 2 (|(discTilde F.θ : ℝ)| + 4) + F.d) := by
      rintro n rfl h; exact h
    exact e _ hd hb
  have hω : (2 : ℝ) ^ F.cd.toNat.primeFactors.card ≤ (F.cd : ℝ) := by
    have := Lengths.two_pow_card_primeFactors_le hc0
    have h2 : ((2 ^ F.cd.toNat.primeFactors.card : ℕ) : ℝ) ≤ (F.cd.toNat : ℝ) := by
      exact_mod_cast this
    have h3 : (F.cd.toNat : ℝ) = (F.cd : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [h3] at h2; exact_mod_cast h2
  have hcdpos : (0 : ℝ) < F.cd := by exact_mod_cast hcd1
  have hpow : (2 : ℝ) ^ (F.d * F.cd.toNat.primeFactors.card) ≤ (2 : ℝ) ^ (F.d * logb 2 F.cd) := by
    have e : (2 : ℝ) ^ ((F.d : ℝ) * logb 2 F.cd) = (F.cd : ℝ) ^ F.d := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hcdpos,
        Real.rpow_natCast]
    rw [e, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hω _
  calc (Nat.card (modSquares (F.VA' hF)) : ℝ)
      ≤ ((Nat.card (modSquares (VA F.θ hF.1 1)) * 2 ^ (F.d * F.cd.toNat.primeFactors.card) :
          ℕ) : ℝ) := by
        have e : ∀ n : ℕ, n = F.d → Nat.card (modSquares (F.VA' hF)) ≤
            Nat.card (modSquares (VA F.θ hF.1 1)) * 2 ^ (n * F.cd.toNat.primeFactors.card) →
            Nat.card (modSquares (F.VA' hF)) ≤
              Nat.card (modSquares (VA F.θ hF.1 1)) * 2 ^ (F.d * F.cd.toNat.primeFactors.card) := by
          rintro n rfl h; exact h
        exact_mod_cast e _ hd hle
    _ = (Nat.card (modSquares (VA F.θ hF.1 1)) : ℝ) * 2 ^ (F.d * F.cd.toNat.primeFactors.card) := by
        push_cast; ring
    _ ≤ 2 ^ (2 * F.d * logb 2 (|(discTilde F.θ : ℝ)| + 4) + F.d) * 2 ^ (F.d * logb 2 F.cd) :=
        mul_le_mul hb' hpow (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by norm_num)]

/-- L5.1(2), discriminant (PDF p. 42): `x O_K = 𝔞 𝔟²` with `𝔞` squarefree dividing
`c_d Δ̃` (Prop 2.5(1)), Minkowski to move `𝔟` to an integral `𝔠` of norm `≤ |Δ̃|^{1/2}`, then
`D_{L/K} ∣ 4 𝔞 𝔠²`, so `|Δ_L| ≤ |Δ_K|² N(4𝔞𝔠²) ≤ 4^d c_d^d |Δ̃|^{d+3}`. -/
theorem relDisc_bound (hC : ClassicalInputs) (F : FormField) (hF : F.Hyp) :
    ∀ x ∈ F.VA' hF, x ∉ sqSub F.Kˣ →
      ∀ (L : Type) [Field L] [NumberField L] [Algebra F.K L], Module.finrank F.K L = 2 →
        (∃ y : L, y ^ 2 = algebraMap F.K L x) →
        Module.finrank ℚ L = 2 * F.d ∧
        (|(discr L : ℝ)|) ≤ 4 ^ F.d * (F.cd : ℝ) ^ F.d * |(discTilde F.θ : ℝ)| ^ (F.d + 3) := by
  intro x hx hxs L _ _ _ hfr ⟨y, hy⟩
  have hd : Module.finrank ℚ F.K = F.d := hF.2.1
  have hcd1 : 1 ≤ F.cd := hF.2.2.2.2.1
  refine ⟨by rw [← Module.finrank_mul_finrank ℚ F.K L, hd, hfr, mul_comm], ?_⟩
  have hD0 : discTilde F.θ ≠ 0 := by
    intro h
    have := ClassBound.abs_discr_le F.θ hF.1
    unfold discTilde at h
    rw [h, abs_zero, abs_nonpos_iff] at this
    exact NumberField.discr_ne_zero F.K this
  have hm : F.cd * discTilde F.θ ≠ 0 := mul_ne_zero (by omega) hD0
  -- `ord_𝔓(x)` is even away from `c_d Δ̃`
  have hS : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F.K), Odd (ClassBound.ordO v (x : F.K)) →
      ((F.cd * discTilde F.θ : ℤ) : 𝓞 F.K) ∈ v.asIdeal := by
    intro v hodd
    by_contra hn
    obtain ⟨p, hp, hpv⟩ := ClassBound.exists_prime_mem v
    have hpm : ¬ (p : ℤ) ∣ F.cd * discTilde F.θ := by
      rintro ⟨k, hk⟩
      apply hn
      rw [hk]
      push_cast
      exact v.asIdeal.mul_mem_right _ hpv
    have hpc : ¬ p ∣ F.cd.toNat := fun h => by
      have h1 : (p : ℤ) ∣ F.cd := by
        have := Int.natCast_dvd_natCast.mpr h
        rwa [Int.toNat_of_nonneg (by omega)] at this
      exact hpm (Dvd.dvd.mul_right h1 _)
    have hev := RelDisc.even_ordO_of_mem_VA_c F.θ hF.1 F.cd.toNat hx v p hp
      (fun h => hpm (Dvd.dvd.mul_left h _)) hpc hpv
    exact (Int.not_even_iff_odd.mpr hodd) hev
  obtain ⟨α, hα, h, hh0, hhx, hNb⟩ := RelDisc.exists_integral_rep x.ne_zero hm hS
  -- `h = x α²` is not a square
  have hns : ¬ ∃ w : F.K, w ^ 2 = (h : F.K) := by
    rintro ⟨w, hw⟩
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hh0 (by exact_mod_cast (by simpa using hw.symm : (h : F.K) = 0))
    apply hxs
    refine ⟨Units.mk0 (w / α) (div_ne_zero hw0 hα), ?_⟩
    ext
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, div_pow]
    rw [hw, hhx]
    field_simp
  have hz : (y * algebraMap F.K L α) ^ 2 = algebraMap F.K L (h : F.K) := by
    rw [hhx, mul_pow, hy, map_mul, map_pow]
  have hL := abs_discr_le_of_sq hC h hh0 hfr hns _ hz
  have hn4 : |((Algebra.norm ℤ ((4 : 𝓞 F.K) * h) : ℤ) : ℝ)| =
      4 ^ F.d * |((Algebra.norm ℤ h : ℤ) : ℝ)| := by
    rw [map_mul, show (4 : 𝓞 F.K) = algebraMap ℤ (𝓞 F.K) 4 by simp, Algebra.norm_algebraMap,
      NumberField.RingOfIntegers.rank, hd, Int.cast_mul, abs_mul]
    push_cast
    rw [abs_pow]
    norm_num
  have hDK : |((discr F.K : ℤ) : ℝ)| ≤ |(discTilde F.θ : ℝ)| := by
    have := ClassBound.abs_discr_le F.θ hF.1
    unfold discTilde
    exact_mod_cast this
  rw [hn4] at hL
  rw [hd] at hNb
  have hm' : |((F.cd * discTilde F.θ : ℤ) : ℝ)| = F.cd * |(discTilde F.θ : ℝ)| := by
    push_cast
    rw [abs_mul, abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ F.cd))]
  rw [hm'] at hNb
  set D := |((discr F.K : ℤ) : ℝ)|
  set T := |(discTilde F.θ : ℝ)|
  have hD0' : 0 ≤ D := abs_nonneg _
  have hT0 : 0 ≤ T := abs_nonneg _
  have hcd0 : (0 : ℝ) ≤ F.cd := by exact_mod_cast (by omega : 0 ≤ F.cd)
  calc |(discr L : ℝ)| ≤ D ^ 2 * (4 ^ F.d * |((Algebra.norm ℤ h : ℤ) : ℝ)|) := hL
    _ ≤ D ^ 2 * (4 ^ F.d * ((F.cd * T) ^ F.d * D)) := by gcongr
    _ ≤ T ^ 2 * (4 ^ F.d * ((F.cd * T) ^ F.d * T)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- **L5.1(2)** `D = dim H′ ≤ 2d log₂(|Δ̃|+4) + d + d log₂ c_d`, and every non-square
`x ∈ V′_A` gives a quadratic extension `L = K(√x)` with `|Δ_L| ≤ 4^d c_d^d |Δ̃|^{d+3}`. -/
theorem lemma_5_1_2 (hC : ClassicalInputs) (F : FormField) (hF : F.Hyp) :
    Finite (modSquares (F.VA' hF)) ∧
    (Nat.card (modSquares (F.VA' hF)) : ℝ) ≤
      2 ^ (2 * F.d * logb 2 (|(discTilde F.θ : ℝ)| + 4) + F.d + F.d * logb 2 F.cd) ∧
    ∀ x ∈ F.VA' hF, x ∉ sqSub F.Kˣ →
      ∀ (L : Type) [Field L] [NumberField L] [Algebra F.K L], Module.finrank F.K L = 2 →
        (∃ y : L, y ^ 2 = algebraMap F.K L x) →
        Module.finrank ℚ L = 2 * F.d ∧
        (|(discr L : ℝ)|) ≤ 4 ^ F.d * (F.cd : ℝ) ^ F.d * |(discTilde F.θ : ℝ)| ^ (F.d + 3) :=
  ⟨(VA'_card_bound F hF).1, (VA'_card_bound F hF).2, relDisc_bound hC F hF⟩

/-- Hadamard bound (PDF p. 42): `|Δ̃| = c_d^{(d−1)(d−2)} |disc f(X,1)| ≤ d^{3d} (2M)^{d²}`
when all `|cᵢ| ≤ 2M`. -/
theorem discTilde_abs_le (hC : ClassicalInputs) (F : FormField) (hF : F.Hyp) (M : ℕ) (hM : 1 ≤ M)
    (hc : ∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ)) :
    |(discTilde F.θ : ℝ)| ≤ (F.d : ℝ) ^ (3 * F.d) * (2 * (M : ℝ)) ^ (F.d ^ 2) := by
  sorry

/-- Parameter arithmetic (PDF p. 42): `2d log₂(d^{3d}(2M)^{d²} + 4) + d + d log₂ 2M ≪ d³ ln M
≍ (ln N)^{5/3} (ln ln N)^{-2/3} < (ln N)²`. -/
theorem size_numeric : EvParams fun P => 1 ≤ P.M ∧
    2 * (P.d : ℝ) * logb 2 ((P.d : ℝ) ^ (3 * P.d) * (2 * (P.M : ℝ)) ^ (P.d ^ 2) + 4) + P.d +
      P.d * logb 2 (2 * (P.M : ℝ)) ≤ log P.N ^ 2 := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 eventually_LargeN
  refine ⟨N₀, fun P hP hN => ?_⟩
  have hL : LargeN P.N := hN₀ P.N hN
  obtain ⟨-, hMup, hM1⟩ := Params.M_log hP hL
  obtain ⟨hdl, hdu⟩ := Params.d_near hP hL
  obtain ⟨hΛ8, hΛU, hu, -⟩ := Params.m_facts hP hL
  have hUbig : (10 : ℝ) ^ 6 ≤ Ups (P.N : ℝ) := hL.U
  have hlam : (10 : ℝ) ^ 4 ≤ Lambda13 (P.N : ℝ) := hL.lam
  refine ⟨by exact_mod_cast hM1, ?_⟩
  generalize Ups (P.N : ℝ) = U at hdl hdu hΛU hu hUbig
  generalize Lambda13 (P.N : ℝ) = Λ1 at hΛU hlam
  generalize Lambda23 (P.N : ℝ) = Λ at hΛ8 hΛU hu hMup
  generalize log (P.N : ℝ) = u at hu ⊢
  have hdpos : (0 : ℝ) < P.d := by linarith
  have hd1 : (1 : ℝ) ≤ P.d := by linarith
  have hdU : (P.d : ℝ) ≤ U := by linarith
  have hm0 : 0 ≤ log (P.M : ℝ) := Real.log_nonneg hM1
  have hM0 : (0 : ℝ) < P.M := by linarith
  have h2M : (1 : ℝ) ≤ 2 * P.M := by linarith
  have hXge : (1 : ℝ) ≤ (P.d : ℝ) ^ (3 * P.d) * (2 * (P.M : ℝ)) ^ (P.d ^ 2) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) (one_le_pow₀ h2M)
  have hlogX : log ((P.d : ℝ) ^ (3 * P.d) * (2 * (P.M : ℝ)) ^ (P.d ^ 2)) =
      3 * (P.d : ℝ) * log (P.d : ℝ) + (P.d : ℝ) ^ 2 * (log 2 + log (P.M : ℝ)) := by
    rw [Real.log_mul (pow_pos hdpos _).ne' (pow_pos (by linarith) _).ne', Real.log_pow,
      Real.log_pow, Real.log_mul (by norm_num) hM0.ne']
    push_cast; ring
  generalize (P.d : ℝ) ^ (3 * P.d) * (2 * (P.M : ℝ)) ^ (P.d ^ 2) = X at hXge hlogX ⊢
  have hlogd : log (P.d : ℝ) ≤ P.d := by
    have := Real.log_le_sub_one_of_pos hdpos; linarith
  have hl2a := Real.log_two_lt_d9
  have hl2b := Real.log_two_gt_d9
  have hl5 : log (5 : ℝ) ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5); linarith
  have hX0 : 0 < X := by linarith
  have hlogX4 : log (X + 4) ≤ log 5 + log X := by
    rw [← Real.log_mul (by norm_num) hX0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hlogX4nn : 0 ≤ log (X + 4) := Real.log_nonneg (by linarith)
  have hd2 : (1 : ℝ) ≤ (P.d : ℝ) ^ 2 := by nlinarith
  have hE1 : log (X + 4) ≤ (P.d : ℝ) ^ 2 * (log (P.M : ℝ) + 8) := by
    rw [hlogX] at hlogX4
    have h3 : 3 * (P.d : ℝ) * log (P.d : ℝ) ≤ 3 * (P.d : ℝ) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hlogd (by linarith : (0 : ℝ) ≤ 3 * P.d)]
    have h4 : (P.d : ℝ) ^ 2 * log 2 ≤ (P.d : ℝ) ^ 2 :=
      by nlinarith [mul_le_mul_of_nonneg_left (by linarith : log (2 : ℝ) ≤ 1) (sq_nonneg (P.d : ℝ))]
    nlinarith
  have hlogb : ∀ y : ℝ, 0 ≤ log y → logb 2 y ≤ 2 * log y := by
    intro y hy
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hy (by linarith : 0 ≤ log 2 - 1 / 2)]
  have hy1 : logb 2 (X + 4) ≤ 2 * log (X + 4) := hlogb _ hlogX4nn
  have hl2M : log (2 * (P.M : ℝ)) = log 2 + log (P.M : ℝ) := Real.log_mul (by norm_num) hM0.ne'
  have hy3 : logb 2 (2 * (P.M : ℝ)) ≤ 2 * (1 + log (P.M : ℝ)) := by
    have := hlogb (2 * (P.M : ℝ)) (Real.log_nonneg h2M)
    rw [hl2M] at this
    linarith
  have hD0 : (0 : ℝ) ≤ P.d := hdpos.le
  have hD3 : (P.d : ℝ) ≤ (P.d : ℝ) ^ 3 := by nlinarith
  have hm8 : (1 : ℝ) ≤ log (P.M : ℝ) + 8 := by linarith
  have hD3pos : (0 : ℝ) ≤ (P.d : ℝ) ^ 3 := by positivity
  have hterm1 : 2 * (P.d : ℝ) * logb 2 (X + 4) ≤ 4 * (P.d : ℝ) ^ 3 * (log (P.M : ℝ) + 8) :=
    calc 2 * (P.d : ℝ) * logb 2 (X + 4)
        ≤ 2 * (P.d : ℝ) * (2 * ((P.d : ℝ) ^ 2 * (log (P.M : ℝ) + 8))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 4 * (P.d : ℝ) ^ 3 * (log (P.M : ℝ) + 8) := by ring
  have hterm3 : (P.d : ℝ) * logb 2 (2 * (P.M : ℝ)) ≤ 2 * (P.d : ℝ) ^ 3 * (log (P.M : ℝ) + 8) := by
    have e1 := mul_le_mul_of_nonneg_left hy3 hD0
    have e2 := mul_le_mul_of_nonneg_left (by linarith : 1 + log (P.M : ℝ) ≤ log (P.M : ℝ) + 8) hD0
    have e3 := mul_le_mul_of_nonneg_right hD3 (by linarith : (0 : ℝ) ≤ log (P.M : ℝ) + 8)
    linarith
  have hterm2 : (P.d : ℝ) ≤ (P.d : ℝ) ^ 3 * (log (P.M : ℝ) + 8) := by
    linarith [mul_le_mul_of_nonneg_left hm8 hD3pos]
  have hsum : 2 * (P.d : ℝ) * logb 2 (X + 4) + P.d + P.d * logb 2 (2 * (P.M : ℝ)) ≤
      7 * ((P.d : ℝ) ^ 3 * (log (P.M : ℝ) + 8)) := by linarith
  have hm9 : log (P.M : ℝ) + 8 ≤ 9 * Λ := by linarith
  have hU3 : (P.d : ℝ) ^ 3 ≤ U ^ 3 := pow_le_pow_left₀ hD0 hdU 3
  have hB : (P.d : ℝ) ^ 3 * (log (P.M : ℝ) + 8) ≤ U ^ 3 * (9 * Λ) :=
    mul_le_mul hU3 hm9 (by linarith) (by positivity)
  have hu2 : u = U ^ 2 * Λ1 := by rw [hu, hΛU]; ring
  have hUU : U ^ 2 * 10 ^ 4 ≤ u := by
    rw [hu2]; exact mul_le_mul_of_nonneg_left hlam (sq_nonneg U)
  have hu0 : 0 ≤ u := le_trans (by positivity) hUU
  have hU3Λ : U ^ 3 * (9 * Λ) = 9 * (U ^ 2 * u) := by rw [hu]; ring
  have h63 : 63 * U ^ 2 ≤ u := by linarith [sq_nonneg U]
  have hfin : 7 * (U ^ 3 * (9 * Λ)) ≤ u ^ 2 := by
    rw [hU3Λ]
    have := mul_le_mul_of_nonneg_right h63 hu0
    linarith
  linarith

/-- **L5.1(2)**, size: under the coefficient bounds of Lemma 4.2(1), `D ≤ (ln N)²`. -/
theorem lemma_5_1_2_size (hC : ClassicalInputs)
    : EvParams fun P => ∀ F : FormField, ∀ hF : F.Hyp, F.d = P.d →
    (∀ i ≤ F.d, |F.c i| ≤ 2 * (P.M : ℤ)) →
    (Nat.card (modSquares (F.VA' hF)) : ℝ) ≤ 2 ^ (log P.N ^ 2) := by
  obtain ⟨N₀, h⟩ := size_numeric
  refine ⟨N₀, fun P hP hN F hF hd hc => ?_⟩
  obtain ⟨hM, hnum⟩ := h P hP hN
  have hcard := (VA'_card_bound F hF).2
  have hdisc := discTilde_abs_le hC F hF P.M hM hc
  have hcd1 : (1 : ℝ) ≤ F.cd := by exact_mod_cast hF.2.2.2.2.1
  -- UNCHECKED: `linarith`/`positivity`/`rw [hd] at hsum` matching of casts and rpow atoms
  have hcdZ : F.cd ≤ 2 * (P.M : ℤ) := (le_abs_self (F.c F.d)).trans (hc F.d le_rfl)
  have hcdle : (F.cd : ℝ) ≤ 2 * (P.M : ℝ) := by exact_mod_cast hcdZ
  have h2 : logb 2 (F.cd : ℝ) ≤ logb 2 (2 * (P.M : ℝ)) :=
    Real.logb_le_logb_of_le one_lt_two (by linarith) hcdle
  have h1 : logb 2 (|(discTilde F.θ : ℝ)| + 4) ≤
      logb 2 ((F.d : ℝ) ^ (3 * F.d) * (2 * (P.M : ℝ)) ^ (F.d ^ 2) + 4) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
  have hdpos : (0 : ℝ) ≤ F.d := Nat.cast_nonneg _
  have e1 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * F.d)
  have e2 := mul_le_mul_of_nonneg_left h2 hdpos
  have hexp : 2 * (F.d : ℝ) * logb 2 (|(discTilde F.θ : ℝ)| + 4) + F.d + F.d * logb 2 F.cd ≤
      log P.N ^ 2 := by
    have hsum : 2 * (F.d : ℝ) * logb 2 (|(discTilde F.θ : ℝ)| + 4) + F.d + F.d * logb 2 F.cd ≤
        2 * (F.d : ℝ) * logb 2 ((F.d : ℝ) ^ (3 * F.d) * (2 * (P.M : ℝ)) ^ (F.d ^ 2) + 4) + F.d +
          F.d * logb 2 (2 * (P.M : ℝ)) := by linarith
    refine hsum.trans ?_
    rw [hd]
    exact hnum
  exact hcard.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)

/-! ### Adleman quadratic characters -/

namespace FormField

variable (F : FormField)

/-- `𝔏 = (ℓ, θ − s) 𝓞_K`. -/
def charIdeal (ℓ s : ℕ) : Ideal (𝓞 F.K) := Ideal.span {(ℓ : 𝓞 F.K), F.θ - s}

/-- `χ̄_{ℓ,s}(x) = ((x ℓ^{−ord_𝔏 x} mod 𝔏)/ℓ)`: writing `x ℓ^{−k} = a/b` with `a, b ∉ 𝔏`, the
value is `1` if `ab` is a square mod `𝔏` and `−1` otherwise (see `qchar`). -/
noncomputable def charVal (ℓ s : ℕ) (x : F.K) : ℤ := qchar ℓ (F.charIdeal ℓ s) x

open Classical in
/-- `I_ch(ι) = {(ℓ, s) : ℓ prime, x_ch/2 < ℓ ≤ x_ch, ℓ ∤ 2NΔ̃, s < ℓ, f̃(s) ≡ 0 (mod ℓ)}`. -/
noncomputable def Ich (N xch : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc (xch / 2) xch ×ˢ Finset.range xch).filter fun ls =>
    ls.2 < ls.1 ∧ ls.1.Prime ∧ ¬ (ls.1 : ℤ) ∣ 2 * N * discTilde F.θ ∧ (ls.1 : ℤ) ∣
        F.ftil.eval (ls.2 : ℤ)

/-- The joint kernel `E = {[x] ∈ H′ : χ̄_{ℓ_j,s_j}([x]) = 1 ∀ j}` of a list of characters. -/
def jointKernel (hF : F.Hyp) {n : ℕ} (ls : Fin n → ℕ × ℕ) : Set (modSquares (F.VA' hF)) :=
  {q | ∀ x : F.VA' hF, (QuotientGroup.mk x : modSquares (F.VA' hF)) = q →
    ∀ j, F.charVal (ls j).1 (ls j).2 ((x : F.Kˣ) : F.K) = 1}

end FormField

namespace FormField

variable (F : FormField)

theorem πγ {ℓ s : ℕ} (Q : QuadData F.K ℓ) (hQπ : Q.π F.θ = (s : ZMod ℓ)) (a b : ℤ) :
    Q.π ((F.γ a b : monoOrder F.θ) : 𝓞 F.K) = ((F.cd * a - b * s : ℤ) : ZMod ℓ) := by
  have h : ((F.γ a b : monoOrder F.θ) : 𝓞 F.K) =
      ((F.cd * a : ℤ) : 𝓞 F.K) - (b : 𝓞 F.K) * F.θ := by
    unfold FormField.γ FormField.θA
    push_cast
    rfl
  rw [h, map_sub, map_mul, map_intCast, map_intCast, hQπ]
  push_cast
  ring

end FormField

open FormField in
theorem char_core (hC : ClassicalInputs) (F : FormField) (hF : F.Hyp) (N xch Q₀ : ℕ) (ℓ s : ℕ)
    (hls : (ℓ, s) ∈ F.Ich N xch) (hℓ : Q₀ < ℓ) (hcd : F.cd < ℓ) :
    (∀ x y : F.VA' hF, qchar ℓ (F.charIdeal ℓ s) (((x * y : F.VA' hF) : F.Kˣ) : F.K) =
      qchar ℓ (F.charIdeal ℓ s) ((x : F.Kˣ) : F.K) *
        qchar ℓ (F.charIdeal ℓ s) ((y : F.Kˣ) : F.K)) ∧
    (∀ x : F.VA' hF, qchar ℓ (F.charIdeal ℓ s) ((x : F.Kˣ) : F.K) = 1 ∨
      qchar ℓ (F.charIdeal ℓ s) ((x : F.Kˣ) : F.K) = -1) ∧
    (∀ x : F.Kˣ, x ∈ sqSub F.Kˣ → qchar ℓ (F.charIdeal ℓ s) (x : F.K) = 1) ∧
    ∀ (m : ℕ) (ab : Fin m → ℤ × ℤ) (σ : Fin m → ℤ), (∀ ν, σ ν = 1 ∨ σ ν = -1) →
      (∀ ν, Int.gcd (ab ν).1 (ab ν).2 = 1) →
      (∀ ν, ∀ p ∈ (F.fab (ab ν).1 (ab ν).2).natAbs.primeFactors, p ≤ Q₀ ∨ (p : ℤ) ∣ F.cd) →
      qchar ℓ (F.charIdeal ℓ s) (∏ ν, F.γK (ab ν).1 (ab ν).2 ^ σ ν) =
        ∏ ν, jacobiSym (F.cd * (ab ν).1 - (ab ν).2 * s) ℓ := by
  simp only [FormField.Ich, Finset.mem_filter] at hls
  obtain ⟨-, -, hp, hnd, hs⟩ := hls
  have hnd' : ¬ (ℓ : ℤ) ∣ discTilde F.θ := fun h => hnd (Dvd.dvd.mul_left h _)
  have hs' : (ℓ : ℤ) ∣ (minpoly ℤ F.θ).eval (s : ℤ) := by rw [hF.2.2.2.2.2]; exact hs
  obtain ⟨Q, hQ, hQπ, -⟩ := dedekindKummer hC F.θ hF.1 ℓ s hp hnd' hs'
  haveI : Fact ℓ.Prime := ⟨hp⟩
  have hQ' : Q.𝔏 = F.charIdeal ℓ s := hQ
  rw [← hQ']
  have hcd1 : 1 ≤ F.cd := hF.2.2.2.2.1
  have hℓcd : ¬ (ℓ : ℤ) ∣ F.cd := fun h => by
    have := Int.le_of_dvd (by omega) h; omega
  refine ⟨fun x y => ?_, fun x => Q.qchar_pm x.1.ne_zero, fun x hx => ?_, ?_⟩
  · have : (((x * y : F.VA' hF) : F.Kˣ) : F.K) = ((x : F.Kˣ) : F.K) * ((y : F.Kˣ) : F.K) := by
      simp
    rw [this]; exact Q.qchar_mul x.1.ne_zero y.1.ne_zero
  · obtain ⟨z, rfl⟩ := mem_sqSub.1 hx
    rw [Units.val_pow_eq_pow_val]; exact Q.qchar_sq z.ne_zero
  · intro m ab σ hσ hgcd hpf
    have hγℓ : ∀ ν, ((F.γ (ab ν).1 (ab ν).2 : monoOrder F.θ) : 𝓞 F.K) ∉ Q.𝔏 := by
      intro ν
      obtain ⟨g, hg⟩ := F.γ_cofactor hF (ab ν).1 (ab ν).2
      have hg' := congrArg (fun z : monoOrder F.θ => (z : 𝓞 F.K)) hg
      simp only [MulMemClass.coe_mul] at hg'
      have hne : Q.𝔏 ≠ ⊤ := by
        rw [Ne, Ideal.eq_top_iff_one, Q.mem_iff]; simp
      refine not_mem_of_mul_eq_int Q.𝔏 hne hp Q.ℓ_mem ?_ _ (g : 𝓞 F.K) (by push_cast; exact hg')
      intro hd
      have hpp : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.1 hp
      rcases hpp.dvd_or_dvd hd with h1 | h1
      · exact hℓcd (hpp.dvd_of_dvd_pow h1)
      · have hf0 := F.fab_ne_zero hF _ _ (hgcd ν)
        have hmem : ℓ ∈ (F.fab (ab ν).1 (ab ν).2).natAbs.primeFactors :=
          Nat.mem_primeFactors.2 ⟨hp, Int.natCast_dvd.1 h1, Int.natAbs_ne_zero.2 hf0⟩
        rcases hpf ν ℓ hmem with h2 | h2
        · omega
        · exact hℓcd h2
    have hval : ∀ ν, qchar ℓ Q.𝔏 (F.γK (ab ν).1 (ab ν).2 ^ σ ν) =
        jacobiSym (F.cd * (ab ν).1 - (ab ν).2 * s) ℓ := by
      intro ν
      have hγK : F.γK (ab ν).1 (ab ν).2 ≠ 0 := fun h =>
        F.γ_coe_ne_zero hF _ _ (hgcd ν) (RingOfIntegers.coe_eq_zero_iff.1 h)
      have h0 : qchar ℓ Q.𝔏 (F.γK (ab ν).1 (ab ν).2) =
          jacobiSym (F.cd * (ab ν).1 - (ab ν).2 * s) ℓ := by
        unfold FormField.γK
        rw [Q.qchar_unit (hγℓ ν), F.πγ Q hQπ, ← jacobiSym.legendreSym.to_jacobiSym]
        rfl
      rcases hσ ν with h | h
      · rw [h, zpow_one]; exact h0
      · rw [h, zpow_neg_one, Q.qchar_inv hγK]; exact h0
    rw [Q.qchar_prod Finset.univ (fun ν => F.γK (ab ν).1 (ab ν).2 ^ σ ν) fun ν _ =>
      zpow_ne_zero _ (fun h => F.γ_coe_ne_zero hF _ _ (hgcd ν)
        (RingOfIntegers.coe_eq_zero_iff.1 h))]
    exact Finset.prod_congr rfl fun ν _ => hval ν


/-- **L5.1(3)**, algebraic part: for `(ℓ, s) ∈ I_ch` with `ℓ > max(Q₀, c_d)`, `χ̄_{ℓ,s}` is a
well-defined homomorphism `H′ → {±1}`, and on products of `γ(a_ν, b_ν)^{±1}` whose norms have prime
factors in `[1, Q₀] ∪ {p ∣ c_d}` it equals `∏ ((c_d a_ν − b_ν s)/ℓ)` (Legendre = Jacobi symbol, `ℓ`
prime). -/
theorem lemma_5_1_3_char (hC : ClassicalInputs)
    (F : FormField) (hF : F.Hyp) (N xch Q₀ : ℕ) (ℓ s : ℕ)
    (hls : (ℓ, s) ∈ F.Ich N xch) (hℓ : Q₀ < ℓ) (hcd : F.cd < ℓ) :
    (∀ x y : F.VA' hF, F.charVal ℓ s (((x * y : F.VA' hF) : F.Kˣ) : F.K) =
      F.charVal ℓ s ((x : F.Kˣ) : F.K) * F.charVal ℓ s ((y : F.Kˣ) : F.K)) ∧
    (∀ x : F.VA' hF, F.charVal ℓ s ((x : F.Kˣ) : F.K) = 1 ∨
      F.charVal ℓ s ((x : F.Kˣ) : F.K) = -1) ∧
    (∀ x : F.Kˣ, x ∈ sqSub F.Kˣ → F.charVal ℓ s (x : F.K) = 1) ∧
    ∀ (m : ℕ) (ab : Fin m → ℤ × ℤ) (σ : Fin m → ℤ), (∀ ν, σ ν = 1 ∨ σ ν = -1) →
      (∀ ν, Int.gcd (ab ν).1 (ab ν).2 = 1) →
      (∀ ν, ∀ p ∈ (F.fab (ab ν).1 (ab ν).2).natAbs.primeFactors, p ≤ Q₀ ∨ (p : ℤ) ∣ F.cd) →
      F.charVal ℓ s (∏ ν, F.γK (ab ν).1 (ab ν).2 ^ σ ν) =
        ∏ ν, jacobiSym (F.cd * (ab ν).1 - (ab ν).2 * s) ℓ :=
  char_core hC F hF N xch Q₀ ℓ s hls hℓ hcd

-- **L5.1(3)**, certification: `lemma_5_1_3_cert` is in `Sec5/Lemma513.lean`.

namespace FormField

variable (F : FormField)

theorem ftil_degree_lt : (∑ i ∈ Finset.range F.d,
    Polynomial.C (F.c i * F.cd ^ (F.d - 1 - i)) * (X : ℤ[X]) ^ i).degree < F.d := by
  rw [Finset.sum_range]
  exact degree_sum_fin_lt (fun i : Fin F.d => F.c i * F.cd ^ (F.d - 1 - i))

theorem ftil_monic : F.ftil.Monic := by
  unfold FormField.ftil
  -- UNCHECKED: `monic_X_pow_add` argument form
  exact monic_X_pow_add (F.ftil_degree_lt)

theorem ftil_degree : F.ftil.degree = F.d := by
  unfold FormField.ftil
  rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact F.ftil_degree_lt), degree_X_pow]

/-- Integrality (PDF p. 43): `(y/f̃′(θ))² ∈ A ⊆ 𝓞_K`, so `y/f̃′(θ) ∈ 𝓞_K` and
`y ∈ f̃′(θ) 𝓞_K ⊆ ℤ[θ]`. -/
theorem exists_mem_of_sq (hF : F.Hyp) {Mfac : ℕ} (ab : Fin Mfac → ℤ × ℤ) (y : F.K)
    (hy : y ^ 2 = ((aeval F.θ (derivative F.ftil) : 𝓞 F.K) : F.K) ^ 2 *
      ∏ ν, F.γK (ab ν).1 (ab ν).2) :
    ∃ g : monoOrder F.θ, ((g : 𝓞 F.K) : F.K) = y := by
  classical
  set D : 𝓞 F.K := aeval F.θ (derivative F.ftil) with hD
  by_cases hD0 : D = 0
  · refine ⟨0, ?_⟩
    have h0 : ((D : 𝓞 F.K) : F.K) = 0 := by rw [hD0]; simp
    rw [h0] at hy
    have h2 : y ^ 2 = 0 := by simpa using hy
    have hy0 : y = 0 := (pow_eq_zero_iff two_ne_zero).1 h2
    simp [hy0]
  · have hDK : ((D : 𝓞 F.K) : F.K) ≠ 0 := fun h => hD0 (RingOfIntegers.coe_eq_zero_iff.1 h)
    set z : F.K := y / ((D : 𝓞 F.K) : F.K) with hz
    -- UNCHECKED: `RingOfIntegers.coe_eq_zero_iff` stated with `algebraMap`; `⟨z, hint⟩ : 𝓞 K`;
    -- `push_cast` for `coe_mul`; `hF.1` vs `algebraMap` form in
    -- `deriv_mul_ringOfIntegers_mem_adjoin`
    have hz2 : z ^ 2 = ∏ ν, F.γK (ab ν).1 (ab ν).2 := by
      rw [hz, div_pow, hy]; field_simp
    have hint : IsIntegral ℤ z := by
      refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
      rw [hz2]
      exact IsIntegral.prod _ fun ν _ => RingOfIntegers.isIntegral_coe _
    let z' : 𝓞 F.K := ⟨z, hint⟩
    have hmem := deriv_mul_ringOfIntegers_mem_adjoin F.K F.θ hF.1 z'
    rw [hF.2.2.2.2.2] at hmem
    refine ⟨⟨D * z', hmem⟩, ?_⟩
    show (((D * z' : 𝓞 F.K)) : F.K) = y
    have : (((D * z' : 𝓞 F.K)) : F.K) = ((D : 𝓞 F.K) : F.K) * z := by push_cast; rfl
    rw [this, hz]; field_simp

/-- Every `g ∈ ℤ[θ]` is `β(θ)` with `β ∈ ℤ[X]`, `deg β < d` (reduce modulo the monic `f̃`). -/
theorem exists_reduced (hF : F.Hyp) (g : monoOrder F.θ) :
    ∃ β : ℤ[X], β.degree < F.d ∧ aeval F.θ β = (g : 𝓞 F.K) := by
  have hmem : (g : 𝓞 F.K) ∈ (aeval F.θ : ℤ[X] →ₐ[ℤ] 𝓞 F.K).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact g.2
  obtain ⟨p, hp⟩ := hmem
  have hroot : aeval F.θ F.ftil = 0 := by
    rw [← hF.2.2.2.2.2]; exact minpoly.aeval ℤ F.θ
  refine ⟨p %ₘ F.ftil, ?_, ?_⟩
  · have := degree_modByMonic_lt p F.ftil_monic
    rwa [F.ftil_degree] at this
  · rw [aeval_modByMonic_eq_self_of_root hroot]; exact hp

/-- Lagrange interpolation bound (PDF p. 43): the reduced `β` with `β(θ) = y`,
`y² = f̃′(θ)² ∏ γ(a_ν, b_ν)`, has `|b_j| ≤ 2^{B_bit}`. Roots satisfy `|θ_s| ≤ (2M)^d`,
`|f̃′(θ_s)| ≤ d (2M)^{d²}`, `|f̃′(θ_s)|⁻¹ ≤ (d(2M)^{d²})^{d−1}` (as `∏ |f̃′(θ_s)| = |Δ̃| ≥ 1`),
`|β(θ_s)| ≤ d (2M)^{d²} (2N (2M)^d)^{M_fac/2}`, and
`β = ∑_s β(θ_s) f̃′(θ_s)⁻¹ ∏_{t ≠ s} (X − θ_t)`. -/
theorem coeff_bound_reduced (hC : ClassicalInputs) (hF : F.Hyp) (N M : ℕ) (hM : 1 ≤ M)
    (hc : ∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ))
    (Mfac : ℕ) (ab : Fin Mfac → ℤ × ℤ)
    (hab : ∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧ (ab ν).2 ≤ N ∧
      Int.gcd (ab ν).1 (ab ν).2 = 1)
    (y : F.K)
    (hy : y ^ 2 = ((aeval F.θ (derivative F.ftil) : 𝓞 F.K) : F.K) ^ 2 *
      ∏ ν, F.γK (ab ν).1 (ab ν).2)
    (β : ℤ[X]) (hβ : β.degree < F.d) (hβy : y = ((aeval F.θ β : 𝓞 F.K) : F.K)) :
    ∀ j, |β.coeff j| ≤ 2 ^ Bbit F.d M N Mfac := by
  sorry

end FormField

/-- **L5.2(bound)** integrality and the Lagrange-interpolation coefficient bound: if
`Γ̃ = f̃′(θ)² ∏_ν (c_d a_ν − b_ν θ)` is a square in `K`, its square roots are `β(θ)` with
`β ∈ ℤ[X]`, `deg β < d`, `|b_j| ≤ 2^{B_bit}`,
`B_bit = ⌈4d³ log₂(2dM) + M_fac (log₂(2N) + d log₂(2M))⌉`. -/
theorem lemma_5_2_bound (hC : ClassicalInputs) (F : FormField) (hF : F.Hyp) (N M : ℕ) (hM : 1 ≤ M)
    (hc : ∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ))
    (Mfac : ℕ) (ab : Fin Mfac → ℤ × ℤ)
    (hab : ∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧ (ab ν).2 ≤ N ∧
      Int.gcd (ab ν).1 (ab ν).2 = 1)
    (y : F.K)
    (hy : y ^ 2 = ((aeval F.θ (derivative F.ftil) : 𝓞 F.K) : F.K) ^ 2 *
      ∏ ν, F.γK (ab ν).1 (ab ν).2) :
    let Bbit : ℕ := ⌈4 * (F.d : ℝ) ^ 3 * logb 2 (2 * F.d * M) +
      Mfac * (logb 2 (2 * N) + F.d * logb 2 (2 * M))⌉₊
    ∃ β : ℤ[X], β.degree < F.d ∧ (∀ j, |β.coeff j| ≤ 2 ^ Bbit) ∧
      y = ((aeval F.θ β : 𝓞 F.K) : F.K) := by
  intro Bbit
  -- UNCHECKED: `Bbit` (let) is defeq to `FormField.Bbit F.d M N Mfac` for the final `exact`
  obtain ⟨g, hg⟩ := F.exists_mem_of_sq hF ab y hy
  obtain ⟨β, hβdeg, hβ⟩ := F.exists_reduced hF g
  have hβy : y = ((aeval F.θ β : 𝓞 F.K) : F.K) := by rw [hβ]; exact hg.symm
  exact ⟨β, hβdeg, F.coeff_bound_reduced hC hF N M hM hc Mfac ab hab y hy β hβdeg hβy, hβy⟩

end IntegerFactorization
