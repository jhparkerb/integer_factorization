import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import IntegerFactorization.Sec5.FormField

/-!
# Lagrange-interpolation coefficient bound (Lemma 5.2, PDF p. 43)

Pure complex-analytic part: coefficients of `∏_{t ∈ s} (X − x_t)` and of a polynomial of
degree `< n` recovered from its values at `n` distinct nodes.
-/

namespace IntegerFactorization

open Polynomial Finset

/-- Coefficientwise majorant of `∏_{t ∈ s} (X − C (x t))`: `∏ (X + C ‖x t‖)` has nonnegative
coefficients dominating the norms. -/
theorem nodal_coeff_majorant {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℂ) :
    (∀ j, 0 ≤ (∏ t ∈ s, (X + C ‖x t‖) : ℝ[X]).coeff j) ∧
    ∀ j, ‖(∏ t ∈ s, (X - C (x t)) : ℂ[X]).coeff j‖ ≤ (∏ t ∈ s, (X + C ‖x t‖) : ℝ[X]).coeff j := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun j => ?_, fun j => ?_⟩ <;> simp only [prod_empty, coeff_one] <;>
      split_ifs <;> simp
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [prod_insert ha, prod_insert ha]
    set q : ℝ[X] := ∏ t ∈ s, (X + C ‖x t‖)
    set p : ℂ[X] := ∏ t ∈ s, (X - C (x t))
    constructor
    · intro j
      rcases j with _ | j
      · simp only [add_mul, coeff_add, coeff_X_mul_zero, coeff_C_mul, zero_add]
        exact mul_nonneg (norm_nonneg _) (ih1 0)
      · simp only [add_mul, coeff_add, coeff_X_mul, coeff_C_mul]
        exact add_nonneg (ih1 j) (mul_nonneg (norm_nonneg _) (ih1 _))
    · intro j
      rcases j with _ | j
      · simp only [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub, norm_neg,
          add_mul, coeff_add, zero_add, norm_mul]
        gcongr
        exact ih2 0
      · simp only [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, add_mul, coeff_add]
        calc ‖p.coeff j - x a * p.coeff (j + 1)‖ ≤ ‖p.coeff j‖ + ‖x a * p.coeff (j + 1)‖ :=
              norm_sub_le _ _
          _ ≤ q.coeff j + ‖x a‖ * q.coeff (j + 1) := by
              rw [norm_mul]; gcongr <;> [exact ih2 j; exact ih2 _]

/-- `‖coeff_j ∏_{t ∈ s} (X − x_t)‖ ≤ ∏_{t ∈ s} (1 + ‖x_t‖)`. -/
theorem nodal_coeff_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℂ) (j : ℕ) :
    ‖(∏ t ∈ s, (X - C (x t)) : ℂ[X]).coeff j‖ ≤ ∏ t ∈ s, (1 + ‖x t‖) := by
  obtain ⟨h1, h2⟩ := nodal_coeff_majorant s x
  refine (h2 j).trans ?_
  set q : ℝ[X] := ∏ t ∈ s, (X + C ‖x t‖)
  have hev : q.eval 1 = ∏ t ∈ s, (1 + ‖x t‖) := by simp [q, eval_prod]
  rw [← hev, eval_eq_sum_range' (n := q.natDegree + 1 + j) (by omega)]
  calc q.coeff j = q.coeff j * 1 ^ j := by simp
    _ ≤ ∑ i ∈ range (q.natDegree + 1 + j), q.coeff i * 1 ^ i :=
        single_le_sum (f := fun i => q.coeff i * 1 ^ i) (fun i _ => by simpa using h1 i)
          (mem_range.2 (by omega))

/-- Lagrange interpolation coefficient bound: if `β` has degree `< n` and takes at the `n`
distinct nodes `v σ` (roots of the monic `f = ∏ (X − v σ)`) values with
`‖β(v σ)‖ ≤ W ‖f′(v σ)‖`, and `‖v σ‖ ≤ T`, then `‖β_j‖ ≤ n W (1 + T)^{n−1}`. -/
theorem lagrange_coeff_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ)
    (hv : Function.Injective v) (f β : ℂ[X]) (hf : f = Lagrange.nodal univ v)
    (hβ : β.degree < Fintype.card ι) (W T : ℝ) (hW0 : 0 ≤ W) (hT0 : 0 ≤ T)
    (hT : ∀ σ, ‖v σ‖ ≤ T)
    (hW : ∀ σ, ‖eval (v σ) β‖ ≤ W * ‖eval (v σ) (derivative f)‖) (j : ℕ) :
    ‖β.coeff j‖ ≤ Fintype.card ι * W * (1 + T) ^ (Fintype.card ι - 1) := by
  have hβe : β = Lagrange.interpolate univ v (fun σ => eval (v σ) β) :=
    Lagrange.eq_interpolate hv.injOn (by simpa using hβ)
  rw [hβe, Lagrange.interpolate_eq_sum, Polynomial.finsetSum_coeff]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ σ, ‖(C (eval (v σ) β / ∏ τ ∈ univ.erase σ, (v σ - v τ)) *
        ∏ τ ∈ univ.erase σ, (X - C (v τ))).coeff j‖
      ≤ ∑ _σ : ι, W * (1 + T) ^ (Fintype.card ι - 1) := by
        refine sum_le_sum fun σ _ => ?_
        have hD : ∏ τ ∈ univ.erase σ, (v σ - v τ) = eval (v σ) (derivative f) := by
          rw [hf, Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ σ), Lagrange.eval_nodal]
        rw [coeff_C_mul, norm_mul, hD]
        have h1 : ‖eval (v σ) β / eval (v σ) (derivative f)‖ ≤ W := by
          by_cases h0 : eval (v σ) (derivative f) = 0
          · simpa [h0] using hW0
          · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 h0)]; exact hW σ
        have h2 : ‖(∏ τ ∈ univ.erase σ, (X - C (v τ)) : ℂ[X]).coeff j‖ ≤
            (1 + T) ^ (Fintype.card ι - 1) := by
          refine (nodal_coeff_le _ v j).trans ?_
          calc ∏ τ ∈ univ.erase σ, (1 + ‖v τ‖) ≤ ∏ _τ ∈ univ.erase σ, (1 + T) := by
                gcongr with τ; exact hT τ
            _ = (1 + T) ^ (Fintype.card ι - 1) := by
                rw [prod_const, card_erase_of_mem (mem_univ σ), card_univ]
        exact mul_le_mul h1 h2 (norm_nonneg _) hW0
    _ = Fintype.card ι * W * (1 + T) ^ (Fintype.card ι - 1) := by
        simp [mul_assoc]

namespace FormField

open NumberField

variable (F : FormField)

theorem cb_ftil_degree_lt : (∑ i ∈ Finset.range F.d,
    Polynomial.C (F.c i * F.cd ^ (F.d - 1 - i)) * (X : ℤ[X]) ^ i).degree < F.d := by
  rw [Finset.sum_range]
  exact degree_sum_fin_lt (fun i : Fin F.d => F.c i * F.cd ^ (F.d - 1 - i))

theorem cb_ftil_monic : F.ftil.Monic := by
  unfold FormField.ftil
  exact monic_X_pow_add (F.cb_ftil_degree_lt)

theorem cb_ftil_degree : F.ftil.degree = F.d := by
  unfold FormField.ftil
  rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact F.cb_ftil_degree_lt),
    degree_X_pow]

theorem cb_coeff_ftil {i : ℕ} (hi : i < F.d) :
    F.ftil.coeff i = F.c i * F.cd ^ (F.d - 1 - i) := by
  unfold FormField.ftil
  rw [coeff_add, coeff_X_pow, if_neg (by omega), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [hi]

/-- Embeddings evaluate integer polynomials at `θ` to values of the mapped polynomial. -/
theorem cb_eval_map (σ : F.K →+* ℂ) (q : ℤ[X]) :
    σ (aeval (F.θ : F.K) q) = eval (σ (F.θ : F.K)) (q.map (Int.castRingHom ℂ)) := by
  rw [aeval_def, eval_map, hom_eval₂]
  congr 1 <;> exact RingHom.ext_int _ _

theorem cb_eval_map' (σ : F.K →+* ℂ) (q : ℤ[X]) :
    σ ((aeval F.θ q : 𝓞 F.K) : F.K) =
      eval (σ (F.θ : F.K)) (q.map (Int.castRingHom ℂ)) := by
  rw [← F.cb_eval_map σ q]
  congr 1
  exact (aeval_algebraMap_apply F.K F.θ q).symm

theorem cb_inj (hF : F.Hyp) : Function.Injective (fun σ : F.K →+* ℂ => σ (F.θ : F.K)) := by
  intro σ τ h
  have h2 : σ.toRatAlgHom = τ.toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top hF.1 ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact h
  ext x
  simpa using AlgHom.congr_fun h2 x

theorem cb_nodal (hF : F.Hyp) :
    Lagrange.nodal Finset.univ (fun σ : F.K →+* ℂ => σ (F.θ : F.K)) =
      F.ftil.map (Int.castRingHom ℂ) := by
  have hcard : (Finset.univ : Finset (F.K →+* ℂ)).card = F.d := by
    rw [Finset.card_univ, NumberField.Embeddings.card F.K ℂ]; exact hF.2.1
  have hm : (F.ftil.map (Int.castRingHom ℂ)).Monic := F.cb_ftil_monic.map _
  have hdeg : (F.ftil.map (Int.castRingHom ℂ)).degree = F.d := by
    rw [degree_map_eq_of_injective (RingHom.injective_int _), F.cb_ftil_degree]
  have hn : (Lagrange.nodal Finset.univ (fun σ : F.K →+* ℂ => σ (F.θ : F.K))).Monic := by
    rw [Lagrange.nodal_eq]
    exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  symm
  have himg : (Finset.univ.image (fun σ : F.K →+* ℂ => σ (F.θ : F.K))).card = F.d := by
    rw [Finset.card_image_of_injective _ (F.cb_inj hF), hcard]
  refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
    (s := Finset.univ.image (fun σ : F.K →+* ℂ => σ (F.θ : F.K))) ?_ ?_
  · rw [himg]
    have := degree_sub_lt (p := F.ftil.map (Int.castRingHom ℂ))
      (q := Lagrange.nodal Finset.univ (fun σ : F.K →+* ℂ => σ (F.θ : F.K)))
      (by rw [hdeg, Lagrange.degree_nodal, hcard]) hm.ne_zero
      (by rw [hm.leadingCoeff, hn.leadingCoeff])
    rwa [hdeg] at this
  · intro x hx
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.1 hx
    have hroot : aeval F.θ F.ftil = 0 := by
      rw [← hF.2.2.2.2.2]; exact minpoly.aeval ℤ F.θ
    rw [← F.cb_eval_map' σ, hroot, Lagrange.eval_nodal]
    simp only [ZeroMemClass.coe_zero, map_zero]
    exact (Finset.prod_eq_zero (Finset.mem_univ σ) (sub_self _)).symm

end FormField

end IntegerFactorization
