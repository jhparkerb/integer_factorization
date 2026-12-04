module

public import IntegerFactorization.Sec5.Certification

@[expose] public section

/-!
# Lemma 5.2, integrality and the Lagrange coefficient bound (PDF p. 43)

The first paragraph of the proof of Lemma 5.2 (PDF p. 43): "*Integrality and Lagrange coefficient
bound.* Suppose `Γ̃ = y²` with `y ∈ K_ι^×`. Then `(y/f̃′_ι(θ_ι))² ∈ A_ι ⊆ 𝒪_{K_ι}`, so
`y/f̃′_ι(θ_ι) ∈ 𝒪_{K_ι}` by integral closure, and `y ∈ f̃′_ι(θ_ι)𝒪_{K_ι} ⊆ ℤ[θ_ι]` by
Proposition 2.5(2). Write `y = β(θ_ι) = ∑_{j=0}^{d−1} b_j θ_ι^j` (`b_j ∈ ℤ`). … Lagrange
interpolation … therefore implies `|b_j| ≤ 2^{B_bit}` for all `0 ≤ j ≤ d − 1`."

* `FormField.Γpoly`: `Γ̃` as a polynomial, `f̃′(X)² ∏_ν (c_d a_ν − b_ν X) ∈ ℤ[X]`
  (`aeval_Γpoly`: its value at `θ` is `Γ̃`).
* `FormField.exists_small_root`: if `Γ̃` is a square in `K`, it is `β(θ)²` for some `β ∈ ℤ[X]`
  with `deg β < d` and `|b_j| ≤ 2^{B_bit}`.
-/

namespace IntegerFactorization

open Polynomial NumberField

namespace FormField

variable (F : FormField)

/-- `Γ̃ = f̃′(θ)² ∏_ν (c_d a_ν − b_ν θ)` (PDF p. 43). -/
noncomputable def Γtil {m : ℕ} (ab : Fin m → ℤ × ℤ) : F.K :=
  ((aeval F.θ (derivative F.ftil) : 𝓞 F.K) : F.K) ^ 2 * ∏ ν, F.γK (ab ν).1 (ab ν).2

/-- `Γ̃(X) = f̃′(X)² ∏_ν (c_d a_ν − b_ν X) ∈ ℤ[X]` (PDF p. 43). -/
noncomputable def Γpoly {m : ℕ} (ab : Fin m → ℤ × ℤ) : ℤ[X] :=
  derivative F.ftil ^ 2 * ∏ ν, (C (F.cd * (ab ν).1) - C (ab ν).2 * X)

theorem aeval_Γpoly {m : ℕ} (ab : Fin m → ℤ × ℤ) :
    ((aeval F.θ (F.Γpoly ab) : 𝓞 F.K) : F.K) = F.Γtil ab := by
  unfold Γpoly Γtil γK γ θA
  simp [map_mul, map_pow, map_prod]

/-- **Integrality and Lagrange coefficient bound** (PDF p. 43, proof of Lemma 5.2): if `Γ̃` is a
square in `K`, then `Γ̃ = β(θ)²` with `β ∈ ℤ[X]`, `deg β < d` and `|b_j| ≤ 2^{B_bit}`. -/
theorem exists_small_root (hF : F.Hyp) (N M : ℕ) (hM : 1 ≤ M)
    (hc : ∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ)) (m : ℕ) (ab : Fin m → ℤ × ℤ)
    (hab : ∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧ (ab ν).2 ≤ N ∧
      Int.gcd (ab ν).1 (ab ν).2 = 1)
    (hsq : ∃ y : F.K, y ^ 2 = F.Γtil ab) :
    ∃ β : ℤ[X], β.degree < F.d ∧ (∀ j, |β.coeff j| ≤ 2 ^ Bbit F.d M N m) ∧
      ((aeval F.θ β : 𝓞 F.K) : F.K) ^ 2 = F.Γtil ab := by
  obtain ⟨y, hy⟩ := hsq
  set D : 𝓞 F.K := aeval F.θ (derivative F.ftil)
  set P : 𝓞 F.K := ∏ ν, F.γ (ab ν).1 (ab ν).2
  have hmin : minpoly ℤ F.θ = F.ftil := hF.2.2.2.2.2
  have hD0 : (D : F.K) ≠ 0 := by
    have := ClassBound.aeval_deriv_ne_zero F.θ
    rw [hmin] at this
    exact_mod_cast this
  have hP : ((P : 𝓞 F.K) : F.K) = ∏ ν, F.γK (ab ν).1 (ab ν).2 := by
    simp [P, γK]
  -- `z = y / f̃′(θ)` has `z² = ∏ γ ∈ 𝓞_K`, so `z ∈ 𝓞_K` (integral closure)
  set z : F.K := y / D
  have hz2 : z ^ 2 = ((P : 𝓞 F.K) : F.K) := by
    rw [hP, div_pow, hy, Γtil]
    field_simp
    ring
  have hzint : IsIntegral ℤ z := by
    have h : IsIntegral ℤ (z ^ 2) := by rw [hz2]; exact RingOfIntegers.isIntegral_coe P
    exact IsIntegral.of_pow (by norm_num) h
  set z' : 𝓞 F.K := ⟨z, (mem_integralClosure_iff ℤ F.K).2 hzint⟩
  -- `y = f̃′(θ) z ∈ ℤ[θ]` (Proposition 2.5(2))
  have hmem : aeval F.θ (derivative (minpoly ℤ F.θ)) * z' ∈ Algebra.adjoin ℤ {F.θ} :=
    (prop_2_5_2 F.θ hF.1).2.2.2 z'
  rw [hmin, Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨q, hq⟩ := hmem
  have hyq : y = ((aeval F.θ q : 𝓞 F.K) : F.K) := by
    have : (aeval F.θ q : 𝓞 F.K) = D * z' := hq
    rw [this]
    push_cast
    show y = (D : F.K) * z
    simp only [z]
    field_simp
  -- reduce modulo the monic `f̃`
  have hmon : F.ftil.Monic := F.ftil_monic
  set β := q %ₘ F.ftil
  have hβθ : (aeval F.θ β : 𝓞 F.K) = aeval F.θ q := by
    have h0 : aeval F.θ F.ftil = 0 := by rw [← hmin]; exact minpoly.aeval ℤ F.θ
    conv_rhs => rw [← modByMonic_add_div q F.ftil]
    simp [h0, β]
  have hdeg : β.degree < F.d := by
    have := degree_modByMonic_lt q hmon
    rwa [F.ftil_degree] at this
  have hyβ : y = ((aeval F.θ β : 𝓞 F.K) : F.K) := by rw [hβθ]; exact hyq
  refine ⟨β, hdeg, ?_, by rw [← hyβ, hy]⟩
  exact F.coeff_bound_core hF N M hM hc m ab hab y (by rw [hy]; rfl) β hdeg hyβ

end FormField

end IntegerFactorization
