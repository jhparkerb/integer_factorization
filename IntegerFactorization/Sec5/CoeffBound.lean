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

theorem cb_coeff_abs_le {M : ℕ} (hM : 1 ≤ M) (hc : ∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ))
    {i : ℕ} (hi : i < F.d) : |F.ftil.coeff i| ≤ (2 * (M : ℤ)) ^ F.d := by
  rw [F.cb_coeff_ftil hi, abs_mul, abs_pow]
  have hB : (1 : ℤ) ≤ 2 * M := by omega
  have h1 := hc i hi.le
  have h2 : |F.cd| ≤ 2 * (M : ℤ) := hc F.d le_rfl
  calc |F.c i| * |F.cd| ^ (F.d - 1 - i) ≤ (2 * (M : ℤ)) * (2 * (M : ℤ)) ^ (F.d - 1 - i) := by
        gcongr
    _ = (2 * (M : ℤ)) ^ (F.d - i) := by
        rw [← pow_succ']; congr 1; omega
    _ ≤ (2 * (M : ℤ)) ^ F.d := pow_le_pow_right₀ hB (by omega)

/-- Cauchy bound on the roots: `‖θ_σ‖ ≤ 1 + (2M)^d`. -/
theorem cb_root_bound (hF : F.Hyp) {M : ℕ} (hM : 1 ≤ M) (hc : ∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ))
    (σ : F.K →+* ℂ) : ‖σ (F.θ : F.K)‖ ≤ 1 + (2 * (M : ℝ)) ^ F.d := by
  have hm : (F.ftil.map (Int.castRingHom ℂ)).Monic := F.cb_ftil_monic.map _
  have hroot : (F.ftil.map (Int.castRingHom ℂ)).IsRoot (σ (F.θ : F.K)) := by
    have hr : aeval F.θ F.ftil = 0 := by
      rw [← hF.2.2.2.2.2]; exact minpoly.aeval ℤ F.θ
    rw [IsRoot.def, ← F.cb_eval_map' σ, hr]; simp
  have hlt := IsRoot.norm_lt_cauchyBound hm.ne_zero hroot
  have hnd : (F.ftil.map (Int.castRingHom ℂ)).natDegree = F.d := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_eq_of_degree_eq_some
      F.cb_ftil_degree]
  have hcb : cauchyBound (F.ftil.map (Int.castRingHom ℂ)) ≤
      ((((2 * M) ^ F.d : ℕ)) : NNReal) + 1 := by
    unfold cauchyBound
    rw [hm.leadingCoeff]
    simp only [nnnorm_one, div_one, hnd]
    gcongr
    refine Finset.sup_le fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [coeff_map, ← NNReal.coe_le_coe]
    simp only [coe_nnnorm, eq_intCast, Complex.norm_intCast, NNReal.coe_natCast]
    have := F.cb_coeff_abs_le hM hc hi
    have h2 : ((|F.ftil.coeff i| : ℤ) : ℝ) ≤ (((2 * (M : ℤ)) ^ F.d : ℤ) : ℝ) := by
      exact_mod_cast this
    push_cast at h2 ⊢
    simpa using h2
  have h3 := lt_of_lt_of_le hlt hcb
  rw [← NNReal.coe_lt_coe] at h3
  simp only [coe_nnnorm, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h3
  push_cast at h3
  linarith only [h3]

end FormField

/-- Arithmetic of the final bound (PDF p. 43): `d (2N (2M)^d)^{M_fac} (2 + (2M)^d)^{d−1} ≤
2^{B_bit}`. -/
theorem cb_numeric {d M N Mfac : ℕ} (hd : 3 ≤ d) (hM : 1 ≤ M) (hN : Mfac = 0 ∨ 1 ≤ N) :
    (d : ℝ) * (2 * N * (2 * (M : ℝ)) ^ d) ^ Mfac * (2 + (2 * (M : ℝ)) ^ d) ^ (d - 1) ≤
      (2 : ℝ) ^ (FormField.Bbit d M N Mfac) := by
  set E : ℝ := 2 * d * M with hE
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hE6 : 6 ≤ E := by rw [hE]; nlinarith only [hd', hM']
  have hB1 : 2 ≤ 2 * (M : ℝ) := by linarith only [hM']
  have hEB : 2 * (M : ℝ) ≤ E := by rw [hE]; nlinarith only [hd', hM']
  have hdE : (d : ℝ) ≤ E := by rw [hE]; nlinarith only [hd', hM']
  -- the `d`-part
  have h1 : (d : ℝ) * (2 + (2 * (M : ℝ)) ^ d) ^ (d - 1) ≤ E ^ (4 * d ^ 3) := by
    have h2 : 2 + (2 * (M : ℝ)) ^ d ≤ E ^ (d + 1) := by
      have : (2 * (M : ℝ)) ^ d ≤ E ^ d := by gcongr
      have h3 : E ^ d ≥ 2 := by
        calc (2 : ℝ) ≤ E := by linarith only [hE6]
          _ = E ^ 1 := (pow_one _).symm
          _ ≤ E ^ d := pow_le_pow_right₀ (by linarith only [hE6]) (by omega)
      have h4 : E ^ d * 2 ≤ E ^ d * E := by gcongr; linarith only [hE6]
      rw [pow_succ]; linarith only [this, h3, h4]
    have h5 : (2 + (2 * (M : ℝ)) ^ d) ^ (d - 1) ≤ (E ^ (d + 1)) ^ (d - 1) := by
      gcongr
    have h6 : (E ^ (d + 1)) ^ (d - 1) = E ^ ((d + 1) * (d - 1)) := by rw [← pow_mul]
    have h7 : (d : ℝ) * E ^ ((d + 1) * (d - 1)) ≤ E ^ (4 * d ^ 3) := by
      calc (d : ℝ) * E ^ ((d + 1) * (d - 1)) ≤ E * E ^ ((d + 1) * (d - 1)) := by gcongr
        _ = E ^ ((d + 1) * (d - 1) + 1) := (pow_succ' _ _).symm
        _ ≤ E ^ (4 * d ^ 3) := by
            refine pow_le_pow_right₀ (by linarith only [hE6]) ?_
            obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
            have : (k + 3 + 1) * (k + 3 - 1) + 1 = (k + 3) ^ 2 := by
              rw [show k + 3 - 1 = k + 2 by omega]; ring
            rw [this]
            calc (k + 3) ^ 2 ≤ (k + 3) ^ 2 * (4 * (k + 3)) :=
                  Nat.le_mul_of_pos_right _ (by omega)
              _ = 4 * (k + 3) ^ 3 := by ring
    calc (d : ℝ) * (2 + (2 * (M : ℝ)) ^ d) ^ (d - 1) ≤ d * E ^ ((d + 1) * (d - 1)) := by
          rw [← h6]; gcongr
      _ ≤ _ := h7
  have hlog : ∀ x : ℝ, 0 < x → (2 : ℝ) ^ Real.logb 2 x = x := fun x hx =>
    Real.rpow_logb (by norm_num) (by norm_num) hx
  have hA : (2 : ℝ) ^ (4 * (d : ℝ) ^ 3 * Real.logb 2 (2 * d * M)) = E ^ (4 * d ^ 3) := by
    have : 4 * (d : ℝ) ^ 3 * Real.logb 2 (2 * d * M) =
        Real.logb 2 (2 * d * M) * ((4 * d ^ 3 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_mul_natCast (by norm_num), hlog _ (by linarith only [hE6, hE])]
  have hceil : ∀ x : ℝ, (2 : ℝ) ^ x ≤ (2 : ℝ) ^ (⌈x⌉₊) := fun x => by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil x)
  have hpos : (0 : ℝ) ≤ E ^ (4 * d ^ 3) := by positivity
  rcases hN with h0 | hN
  · subst h0
    have h2 := hceil (4 * (d : ℝ) ^ 3 * Real.logb 2 (2 * d * M) +
      ((0 : ℕ) : ℝ) * (Real.logb 2 (2 * N) + d * Real.logb 2 (2 * M)))
    simp only [Nat.cast_zero, zero_mul, add_zero, hA] at h2
    unfold FormField.Bbit
    simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one]
    exact h1.trans h2
  · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hB : (2 : ℝ) ^ ((Mfac : ℝ) * (Real.logb 2 (2 * N) +
        d * Real.logb 2 (2 * M))) = (2 * N * (2 * (M : ℝ)) ^ d) ^ Mfac := by
      have : (Mfac : ℝ) * (Real.logb 2 (2 * N) + d * Real.logb 2 (2 * M)) =
          (Real.logb 2 (2 * N) + d * Real.logb 2 (2 * M)) * (Mfac : ℕ) := by ring
      rw [this, Real.rpow_mul_natCast (by norm_num), Real.rpow_add (by norm_num),
        hlog _ (by linarith only [hN']), mul_comm (d : ℝ), Real.rpow_mul_natCast (by norm_num),
        hlog _ (by linarith only [hM'])]
    have h2 := hceil (4 * (d : ℝ) ^ 3 * Real.logb 2 (2 * d * M) +
      (Mfac : ℝ) * (Real.logb 2 (2 * N) + d * Real.logb 2 (2 * M)))
    rw [Real.rpow_add (by norm_num), hA, hB] at h2
    unfold FormField.Bbit
    calc (d : ℝ) * (2 * N * (2 * (M : ℝ)) ^ d) ^ Mfac * (2 + (2 * (M : ℝ)) ^ d) ^ (d - 1)
        = ((d : ℝ) * (2 + (2 * (M : ℝ)) ^ d) ^ (d - 1)) *
          (2 * N * (2 * (M : ℝ)) ^ d) ^ Mfac := by ring
      _ ≤ E ^ (4 * d ^ 3) * (2 * N * (2 * (M : ℝ)) ^ d) ^ Mfac := by
          gcongr
      _ ≤ _ := h2

namespace FormField

open NumberField

variable (F : FormField)

theorem cb_γK (a b : ℤ) :
    F.γK a b = ((F.cd * a : ℤ) : F.K) - (b : F.K) * (F.θ : F.K) := by
  unfold FormField.γK FormField.γ FormField.θA
  simp

/-- `‖σ(γ(a, b))‖ ≤ 2 N (2M)^d` for `1 ≤ a, b ≤ N` and `‖σ θ‖ ≤ 1 + (2M)^d`. -/
theorem cb_γ_bound {M N : ℕ} (hd : 3 ≤ F.d) (hM : 1 ≤ M) (hcd : 1 ≤ F.cd ∧ F.cd ≤ 2 * (M : ℤ))
    {a b : ℤ} (ha : 1 ≤ a ∧ a ≤ N) (hb : 1 ≤ b ∧ b ≤ N) (σ : F.K →+* ℂ)
    (hθ : ‖σ (F.θ : F.K)‖ ≤ 1 + (2 * (M : ℝ)) ^ F.d) :
    ‖σ (F.γK a b)‖ ≤ 2 * N * (2 * (M : ℝ)) ^ F.d := by
  rw [F.cb_γK, map_sub, map_mul, map_intCast, map_intCast]
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : (1 : ℝ) ≤ F.cd := by exact_mod_cast hcd.1
  have h2 : (F.cd : ℝ) ≤ 2 * M := by exact_mod_cast hcd.2
  have h3 : (1 : ℝ) ≤ a := by exact_mod_cast ha.1
  have h4 : (a : ℝ) ≤ N := by exact_mod_cast ha.2
  have h5 : (1 : ℝ) ≤ b := by exact_mod_cast hb.1
  have h6 : (b : ℝ) ≤ N := by exact_mod_cast hb.2
  have hBd : 2 * (M : ℝ) + 1 ≤ (2 * (M : ℝ)) ^ F.d := by
    have h7 : (2 * (M : ℝ)) ^ 2 ≤ (2 * (M : ℝ)) ^ F.d :=
      pow_le_pow_right₀ (by linarith only [hM']) (by omega)
    nlinarith only [h7, hM']
  calc ‖((F.cd * a : ℤ) : ℂ) - (b : ℂ) * σ (F.θ : F.K)‖
      ≤ ‖((F.cd * a : ℤ) : ℂ)‖ + ‖(b : ℂ)‖ * ‖σ (F.θ : F.K)‖ := by
        rw [← norm_mul]; exact norm_sub_le _ _
    _ ≤ (F.cd : ℝ) * a + b * (1 + (2 * (M : ℝ)) ^ F.d) := by
        rw [Complex.norm_intCast, Complex.norm_intCast, Int.cast_mul,
          abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        gcongr
    _ ≤ 2 * (M : ℝ) * N + N * (1 + (2 * (M : ℝ)) ^ F.d) := by
        have : (F.cd : ℝ) * a ≤ 2 * M * N := by gcongr
        have : (b : ℝ) * (1 + (2 * (M : ℝ)) ^ F.d) ≤ N * (1 + (2 * (M : ℝ)) ^ F.d) := by gcongr
        linarith only [this, ‹(F.cd : ℝ) * a ≤ 2 * M * N›]
    _ ≤ 2 * N * (2 * (M : ℝ)) ^ F.d := by
        have : (0 : ℝ) ≤ N := by linarith only [h5, h6]
        nlinarith only [hBd, this]

/-- Lagrange interpolation bound (PDF p. 43, proof of Lemma 5.2), without the weak lower bound
on `|f̃′(θ_s)|`: `β(θ_s)/f̃′(θ_s) = y_s / f̃′(θ_s)` has modulus `∏ |γ_s|^{1/2}`. -/
theorem coeff_bound_core (hF : F.Hyp) (N M : ℕ) (hM : 1 ≤ M)
    (hc : ∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ))
    (Mfac : ℕ) (ab : Fin Mfac → ℤ × ℤ)
    (hab : ∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧ (ab ν).2 ≤ N ∧
      Int.gcd (ab ν).1 (ab ν).2 = 1)
    (y : F.K)
    (hy : y ^ 2 = ((aeval F.θ (derivative F.ftil) : 𝓞 F.K) : F.K) ^ 2 *
      ∏ ν, F.γK (ab ν).1 (ab ν).2)
    (β : ℤ[X]) (hβ : β.degree < F.d) (hβy : y = ((aeval F.θ β : 𝓞 F.K) : F.K)) :
    ∀ j, |β.coeff j| ≤ 2 ^ Bbit F.d M N Mfac := by
  classical
  intro j
  have hd3 : 3 ≤ F.d := hF.2.2.2.1
  have hN : Mfac = 0 ∨ 1 ≤ N := by
    rcases Nat.eq_zero_or_pos Mfac with h | h
    · exact Or.inl h
    · have := hab ⟨0, h⟩
      right; omega
  have hcd : 1 ≤ F.cd ∧ F.cd ≤ 2 * (M : ℤ) := ⟨hF.2.2.2.2.1, (le_abs_self _).trans (hc F.d le_rfl)⟩
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set G : ℝ := 2 * N * (2 * (M : ℝ)) ^ F.d with hG
  set R : ℝ := G ^ Mfac with hR
  have hR1 : 1 ≤ R := by
    rcases hN with h | h
    · simp [hR, h]
    · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast h
      have : (1 : ℝ) ≤ (2 * (M : ℝ)) ^ F.d := one_le_pow₀ (by linarith only [hM'])
      exact one_le_pow₀ (by rw [hG]; nlinarith only [hN', this])
  have hW : ∀ σ : F.K →+* ℂ, ‖eval (σ (F.θ : F.K)) (β.map (Int.castRingHom ℂ))‖ ≤
      R * ‖eval (σ (F.θ : F.K)) (derivative (F.ftil.map (Int.castRingHom ℂ)))‖ := by
    intro σ
    rw [derivative_map, ← F.cb_eval_map' σ, ← F.cb_eval_map' σ, ← hβy]
    have hy2 := congrArg σ hy
    rw [map_pow, map_mul, map_pow, map_prod] at hy2
    have hP : ∏ ν, ‖σ (F.γK (ab ν).1 (ab ν).2)‖ ≤ R := by
      calc ∏ ν, ‖σ (F.γK (ab ν).1 (ab ν).2)‖ ≤ ∏ _ν : Fin Mfac, G := by
            gcongr with ν
            obtain ⟨h1, h2, h3, h4, -⟩ := hab ν
            exact F.cb_γ_bound hd3 hM hcd ⟨h1, h2⟩ ⟨h3, h4⟩ σ (F.cb_root_bound hF hM hc σ)
        _ = R := by simp [hR]
    have hsq : ‖σ y‖ ^ 2 ≤ (R * ‖σ ((aeval F.θ (derivative F.ftil) : 𝓞 F.K) : F.K)‖) ^ 2 := by
      have := congrArg norm hy2
      rw [norm_pow, norm_mul, norm_pow, norm_prod] at this
      rw [this, mul_pow]
      have h0 := sq_nonneg ‖σ ((aeval F.θ (derivative F.ftil) : 𝓞 F.K) : F.K)‖
      have hP2 : ∏ ν, ‖σ (F.γK (ab ν).1 (ab ν).2)‖ ≤ R ^ 2 :=
        hP.trans (by nlinarith only [hR1])
      calc ‖σ ((aeval F.θ (derivative F.ftil) : 𝓞 F.K) : F.K)‖ ^ 2 *
            ∏ ν, ‖σ (F.γK (ab ν).1 (ab ν).2)‖
          ≤ ‖σ ((aeval F.θ (derivative F.ftil) : 𝓞 F.K) : F.K)‖ ^ 2 * R ^ 2 :=
            mul_le_mul_of_nonneg_left hP2 h0
        _ = _ := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 hsq
  have hcard : Fintype.card (F.K →+* ℂ) = F.d := by
    rw [NumberField.Embeddings.card F.K ℂ]; exact hF.2.1
  have hβC : (β.map (Int.castRingHom ℂ)).degree < Fintype.card (F.K →+* ℂ) :=
    lt_of_le_of_lt degree_map_le (by rw [hcard]; exact hβ)
  have hB0 : (0 : ℝ) ≤ 1 + (2 * (M : ℝ)) ^ F.d := by positivity
  have hlag := lagrange_coeff_bound (fun σ : F.K →+* ℂ => σ (F.θ : F.K)) (F.cb_inj hF)
    (F.ftil.map (Int.castRingHom ℂ)) (β.map (Int.castRingHom ℂ)) (F.cb_nodal hF).symm hβC R
    (1 + (2 * (M : ℝ)) ^ F.d) (by linarith only [hR1]) hB0
    (fun σ => F.cb_root_bound hF hM hc σ) hW j
  rw [hcard, coeff_map, eq_intCast, Complex.norm_intCast] at hlag
  have hnum := cb_numeric (N := N) (Mfac := Mfac) hd3 hM hN
  have hfin : ((|β.coeff j| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ Bbit F.d M N Mfac : ℤ) : ℝ) := by
    push_cast
    refine hlag.trans (le_trans (le_of_eq ?_) hnum)
    rw [hR, hG]; ring_nf
  exact_mod_cast hfin

end FormField

end IntegerFactorization
