module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import IntegerFactorization.Sec5.Hadamard
public import IntegerFactorization.Sec5.FormField

@[expose] public section

/-!
# Hadamard bound for the discriminant of `f̃` (PDF p. 42)

`|Δ̃| ≤ d^{3d} (2M)^{d²}`: Hadamard's inequality (`abs_det_le_prod_sqrt`) applied to the
Sylvester matrix of `(f̃, f̃′)` after scaling rows and columns by powers of `B = 2M`.
-/

namespace IntegerFactorization

open Polynomial Matrix

/-- Scaled Hadamard: if `|A_{ij}| B^{u_i} ≤ x B^{w_j}` then
`|det A| B^{∑ u} ≤ B^{∑ w} (√n x)^n`. -/
theorem abs_det_mul_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {B : ℝ} (hB : 0 < B)
    (u w : Fin n → ℕ) {x : ℝ} (hx : ∀ i j, |A i j| * B ^ u i ≤ x * B ^ w j) :
    |A.det| * B ^ (∑ i, u i) ≤ B ^ (∑ j, w j) * (√n * x) ^ n := by
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => B ^ u i * A i j / B ^ w j
  have hS : S.det = (∏ i, B ^ u i) * (∏ j, (B ^ w j)⁻¹) * A.det := by
    have h1 : S = Matrix.of fun i j => (B ^ u i) *
        (Matrix.of (fun i j => (B ^ w j)⁻¹ * A i j) i j) := by
      ext i j; simp [S]; ring
    rw [h1, det_mul_column, det_mul_row, mul_assoc]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hBp : ∀ k : ℕ, 0 < B ^ k := fun k => pow_pos hB k
  have hSij : ∀ i j, |S i j| ≤ x := by
    intro i j
    simp only [S, Matrix.of_apply]
    rw [abs_div, abs_mul, abs_of_pos (hBp _), abs_of_pos (hBp _), div_le_iff₀ (hBp _)]
    linarith only [hx i j, mul_comm |A i j| (B ^ u i)]
  have hx0 : 0 ≤ x := le_trans (abs_nonneg _) (hSij ⟨0, hn⟩ ⟨0, hn⟩)
  have hcol : ∀ j, √(∑ i, S i j ^ 2) ≤ √n * x := by
    intro j
    rw [show √(n : ℝ) * x = √((n : ℝ) * x ^ 2) by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hx0]]
    apply Real.sqrt_le_sqrt
    calc ∑ i, S i j ^ 2 ≤ ∑ _i : Fin n, x ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hSij i j) 2
      _ = n * x ^ 2 := by simp
  have hH : |S.det| ≤ (√n * x) ^ n := by
    calc |S.det| ≤ ∏ j, √(∑ i, S i j ^ 2) := abs_det_le_prod_sqrt S
      _ ≤ ∏ _j : Fin n, (√n * x) := by
          exact Finset.prod_le_prod₀ (fun j _ => Real.sqrt_nonneg _) (fun j _ => hcol j)
      _ = (√n * x) ^ n := by simp
  have hP1 : 0 < ∏ i, B ^ u i := Finset.prod_pos fun i _ => hBp _
  have hP2 : 0 < ∏ j, (B ^ w j)⁻¹ := Finset.prod_pos fun i _ => inv_pos.2 (hBp _)
  have hP2' : ∏ j, (B ^ w j)⁻¹ = (B ^ (∑ j, w j))⁻¹ := by
    rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hS, abs_mul, abs_mul, abs_of_pos hP1, abs_of_pos hP2, hP2', Finset.prod_pow_eq_pow_sum] at hH
  have hBw := hBp (∑ j, w j)
  have : (B ^ ∑ i, u i) * (B ^ ∑ j, w j)⁻¹ * |A.det| * B ^ (∑ j, w j) ≤
      (√n * x) ^ n * B ^ (∑ j, w j) := by gcongr
  have e : (B ^ ∑ i, u i) * (B ^ ∑ j, w j)⁻¹ * |A.det| * B ^ (∑ j, w j) =
      |A.det| * B ^ (∑ i, u i) := by field_simp
  rw [e] at this
  linarith only [this, mul_comm ((√n * x) ^ n) (B ^ (∑ j, w j))]

/-- The column weights `0, 1, …, d−1, 1, 2, …, d−1` of the Sylvester matrix of `(f, f′)`. -/
def colWt (d : ℕ) : Fin (d + (d - 1)) → ℕ :=
  Fin.addCases (fun j => (j : ℕ)) (fun j => (j : ℕ) + 1)

/-- Entry bound for the Sylvester matrix of `(P, P′)`, `deg P = d`, `|P_k| ≤ B^{d−k}`. -/
theorem sylvester_entry_le (P : ℤ[X]) (d : ℕ) (hd : 1 ≤ d) (hdeg : P.natDegree = d) {B : ℝ}
    (hB : 1 ≤ B) (hc : ∀ k ≤ d, |(P.coeff k : ℝ)| ≤ B ^ (d - k)) (i j : Fin (d + (d - 1))) :
    |((sylvester P (derivative P) d (d - 1) i j : ℤ) : ℝ)| * B ^ (i : ℕ) ≤
      d * B ^ (colWt d j + (d - 1)) := by
  have hB0 : 0 < B := by linarith only [hB]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : ∀ k : ℕ, 0 < B ^ k := fun k => pow_pos hB0 k
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, colWt, Set.mem_Icc]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      obtain ⟨m, hm⟩ : ∃ m, (i : ℕ) = m + j₁ := ⟨i - j₁, by omega⟩
      have hmi : (i : ℕ) - j₁ = m := by omega
      rw [hmi, coeff_derivative]
      have hc1 := hc (m + 1) (by omega)
      push_cast
      rw [abs_mul, hm, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      have hm1 : ((m : ℝ) + 1) ≤ d := by exact_mod_cast (by omega : m + 1 ≤ d)
      have e : B ^ (d - (m + 1)) * B ^ (m + (j₁ : ℕ)) = B ^ ((j₁ : ℕ) + (d - 1)) := by
        rw [← pow_add]; congr 1; omega
      have h3 : |(P.coeff (m + 1) : ℝ)| * B ^ (m + (j₁ : ℕ)) ≤ B ^ ((j₁ : ℕ) + (d - 1)) := by
        rw [← e]; exact mul_le_mul_of_nonneg_right hc1 (hpos _).le
      calc |(P.coeff (m + 1) : ℝ)| * ((m : ℝ) + 1) * B ^ (m + (j₁ : ℕ))
          = ((m : ℝ) + 1) * (|(P.coeff (m + 1) : ℝ)| * B ^ (m + (j₁ : ℕ))) := by ring
        _ ≤ d * B ^ ((j₁ : ℕ) + (d - 1)) := by gcongr
    · simp only [Int.cast_zero, abs_zero, zero_mul]; positivity
  | right j₁ =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right, colWt, Set.mem_Icc]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      obtain ⟨m, hm⟩ : ∃ m, (i : ℕ) = m + j₁ := ⟨i - j₁, by omega⟩
      have hmi : (i : ℕ) - j₁ = m := by omega
      rw [hmi, hm]
      have hc1 := hc m (by omega)
      have e : B ^ (d - m) * B ^ (m + (j₁ : ℕ)) = B ^ ((j₁ : ℕ) + d) := by
        rw [← pow_add]; congr 1; omega
      have h3 : |(P.coeff m : ℝ)| * B ^ (m + (j₁ : ℕ)) ≤ B ^ ((j₁ : ℕ) + d) := by
        rw [← e]; exact mul_le_mul_of_nonneg_right hc1 (hpos _).le
      have e2 : (j₁ : ℕ) + 1 + (d - 1) = (j₁ : ℕ) + d := by omega
      rw [e2]
      calc _ ≤ B ^ ((j₁ : ℕ) + d) := h3
        _ = 1 * B ^ ((j₁ : ℕ) + d) := (one_mul _).symm
        _ ≤ _ := by gcongr
    · simp only [Int.cast_zero, abs_zero, zero_mul]; positivity

/-- Bookkeeping of the exponent sums: `∑ w = ∑ u + d (d − 1)`. -/
theorem sum_weights (d : ℕ) (hd : 1 ≤ d) :
    ∑ i : Fin (d + (d - 1)), (i : ℕ) + d * (d - 1) =
      ∑ j : Fin (d + (d - 1)), (colWt d j + (d - 1)) := by
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h1 : ∑ j : Fin (d + (d - 1)), colWt d j = d * (d - 1) := by
    rw [Fin.sum_univ_add]
    simp only [colWt]
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [Fin.sum_univ_eq_sum_range (fun i => i) d,
      Fin.sum_univ_eq_sum_range (fun i => i + 1) (d - 1), Finset.sum_add_distrib]
    have h2 := Finset.sum_range_id_mul_two d
    have h3 := Finset.sum_range_id_mul_two (d - 1)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h2 h3 ⊢
    rcases e with _ | e
    · simp
    · simp only [Nat.add_sub_cancel] at h3
      nlinarith only [h2, h3]
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => i) (d + (d - 1))]
  have h4 := Finset.sum_range_id_mul_two (d + (d - 1))
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h5 : (e + 1 + (e + 1 - 1) - 1) = 2 * e := by omega
  rw [h5] at h4
  simp only [Nat.add_sub_cancel] at h4 ⊢
  nlinarith only [h4]

/-- `(√(2d−1) d)^{2d−1} ≤ 2^d d^{3d}`. -/
theorem sqrt_pow_le (d : ℕ) (hd : 1 ≤ d) :
    (√((d + (d - 1) : ℕ) : ℝ) * d) ^ (d + (d - 1)) ≤ 2 ^ d * (d : ℝ) ^ (3 * d) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hn : ((e + 1 + e : ℕ) : ℝ) ≤ 2 * ((e + 1 : ℕ) : ℝ) := by push_cast; linarith only
  have hn1 : (1 : ℝ) ≤ ((e + 1 + e : ℕ) : ℝ) := by
    have : 1 ≤ e + 1 + e := by omega
    exact_mod_cast this
  have hd1 : (1 : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos e
  set n : ℝ := ((e + 1 + e : ℕ) : ℝ) with hnd
  set D : ℝ := ((e + 1 : ℕ) : ℝ) with hDd
  have hsq : √n ^ 2 = n := Real.sq_sqrt (by linarith only [hn1])
  have hsn : √n ≤ n := by
    calc √n ≤ √n * √n := le_mul_of_one_le_right (Real.sqrt_nonneg _)
          (by rw [Real.one_le_sqrt]; exact hn1)
      _ = n := Real.mul_self_sqrt (by linarith only [hn1])
  have hnpow : (e + 1 + e) = 2 * e + 1 := by omega
  rw [mul_pow, hnpow, pow_succ, pow_mul, hsq]
  have h1 : n ^ e * √n ≤ (2 * D) ^ (e + 1) := by
    calc n ^ e * √n ≤ n ^ e * n := by gcongr
      _ = n ^ (e + 1) := (pow_succ _ _).symm
      _ ≤ (2 * D) ^ (e + 1) := by gcongr
  have h2 : D ^ (2 * e + 1) ≤ D ^ (2 * (e + 1)) := pow_le_pow_right₀ hd1 (by omega)
  calc n ^ e * √n * D ^ (2 * e + 1) ≤ (2 * D) ^ (e + 1) * D ^ (2 * (e + 1)) := by gcongr
    _ = 2 ^ (e + 1) * D ^ (3 * (e + 1)) := by
      rw [mul_pow, mul_assoc, ← pow_add]; congr 2; omega

/-- **Hadamard bound for the discriminant** of a monic `P ∈ ℤ[X]` of degree `d ≥ 1` with
`|P_k| ≤ B^{d−k}` (`B ≥ 2`): `|disc P| ≤ d^{3d} B^{d²}`. -/
theorem abs_discr_le (P : ℤ[X]) (d : ℕ) (hd : 1 ≤ d) (hmon : P.Monic) (hdeg : P.natDegree = d)
    {B : ℝ} (hB : 2 ≤ B) (hc : ∀ k ≤ d, |(P.coeff k : ℝ)| ≤ B ^ (d - k)) :
    |(P.discr : ℝ)| ≤ (d : ℝ) ^ (3 * d) * B ^ (d ^ 2) := by
  have hB0 : 0 < B := by linarith only [hB]
  have hdpos : 0 < P.degree := by
    rw [degree_eq_natDegree hmon.ne_zero, hdeg]; exact_mod_cast hd
  have hres := resultant_deriv hdpos
  rw [hdeg, hmon.leadingCoeff, mul_one] at hres
  have habs : |P.discr| = |(sylvester P (derivative P) d (d - 1)).det| := by
    have := congrArg abs hres
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at this
    rw [← this]; rfl
  set A : Matrix (Fin (d + (d - 1))) (Fin (d + (d - 1))) ℝ :=
    (sylvester P (derivative P) d (d - 1)).map (Int.cast : ℤ → ℝ) with hA
  have hdet : A.det = ((sylvester P (derivative P) d (d - 1)).det : ℝ) := by
    rw [hA]; exact ((Int.castRingHom ℝ).map_det _).symm
  have hx : ∀ i j, |A i j| * B ^ (fun i : Fin (d + (d - 1)) => (i : ℕ)) i ≤
      d * B ^ ((fun j : Fin (d + (d - 1)) => colWt d j + (d - 1)) j) := by
    intro i j
    exact sylvester_entry_le P d hd hdeg (by linarith only [hB]) hc i j
  have hmain := abs_det_mul_le A hB0 (fun i => (i : ℕ)) (fun j => colWt d j + (d - 1)) hx
  have hsum := sum_weights d hd
  rw [← hsum, pow_add] at hmain
  have hpos : 0 < B ^ (∑ i : Fin (d + (d - 1)), (i : ℕ)) := pow_pos hB0 _
  have h1 : |A.det| ≤ B ^ (d * (d - 1)) * (√((d + (d - 1) : ℕ) : ℝ) * d) ^ (d + (d - 1)) := by
    have : |A.det| * B ^ (∑ i : Fin (d + (d - 1)), (i : ℕ)) ≤
        (B ^ (d * (d - 1)) * (√((d + (d - 1) : ℕ) : ℝ) * d) ^ (d + (d - 1))) *
          B ^ (∑ i : Fin (d + (d - 1)), (i : ℕ)) := by
      simpa only [Fintype.card_fin, mul_comm, mul_left_comm, mul_assoc] using hmain
    exact le_of_mul_le_mul_right this hpos
  have h2 := sqrt_pow_le d hd
  have hB2 : (2 : ℝ) ^ d ≤ B ^ d := pow_le_pow_left₀ (by norm_num) hB d
  have hd2 : d ^ 2 = d * (d - 1) + d := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  rw [← Int.cast_abs, habs, Int.cast_abs]
  calc |((sylvester P (derivative P) d (d - 1)).det : ℝ)| = |A.det| := by rw [hdet]
    _ ≤ B ^ (d * (d - 1)) * (√((d + (d - 1) : ℕ) : ℝ) * d) ^ (d + (d - 1)) := h1
    _ ≤ B ^ (d * (d - 1)) * (2 ^ d * (d : ℝ) ^ (3 * d)) := by gcongr
    _ ≤ B ^ (d * (d - 1)) * (B ^ d * (d : ℝ) ^ (3 * d)) := by gcongr
    _ = (d : ℝ) ^ (3 * d) * B ^ (d ^ 2) := by rw [hd2, pow_add]; ring

namespace FormField

variable (F : FormField)

theorem ftil_degree_lt : (∑ i ∈ Finset.range F.d,
    Polynomial.C (F.c i * F.cd ^ (F.d - 1 - i)) * (X : ℤ[X]) ^ i).degree < F.d := by
  rw [Finset.sum_range]
  exact degree_sum_fin_lt (fun i : Fin F.d => F.c i * F.cd ^ (F.d - 1 - i))

theorem ftil_monic : F.ftil.Monic := by
  unfold FormField.ftil
  exact monic_X_pow_add (F.ftil_degree_lt)

theorem ftil_degree : F.ftil.degree = F.d := by
  unfold FormField.ftil
  rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact F.ftil_degree_lt), degree_X_pow]

/-- Coefficients of `f̃`. -/
theorem ftil_coeff (k : ℕ) : F.ftil.coeff k =
    if k = F.d then 1 else if k < F.d then F.c k * F.cd ^ (F.d - 1 - k) else 0 := by
  unfold FormField.ftil
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range]
  by_cases h1 : k = F.d
  · subst h1; simp
  · by_cases h2 : k < F.d <;> simp [h1, h2]

/-- **Hadamard bound** (PDF p. 42): `|Δ̃| = c_d^{(d−1)(d−2)} |disc f(X,1)| ≤ d^{3d} (2M)^{d²}`
when all `|cᵢ| ≤ 2M`. -/
theorem discTilde_abs_le (hF : F.Hyp) (M : ℕ) (hM : 1 ≤ M)
    (hc : ∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ)) :
    |(discTilde F.θ : ℝ)| ≤ (F.d : ℝ) ^ (3 * F.d) * (2 * (M : ℝ)) ^ (F.d ^ 2) := by
  have hd3 := hF.2.2.2.1
  have hB : (2 : ℝ) ≤ 2 * (M : ℝ) := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith only [this]
  have hdeg : F.ftil.natDegree = F.d := natDegree_eq_of_degree_eq_some F.ftil_degree
  have hcd1 : (1 : ℝ) ≤ F.cd := by exact_mod_cast hF.2.2.2.2.1
  have hcdB : (F.cd : ℝ) ≤ 2 * M := by exact_mod_cast hc F.d le_rfl |>.trans' (le_abs_self _)
  rw [discTilde, hF.2.2.2.2.2]
  refine abs_discr_le F.ftil F.d (by omega) F.ftil_monic hdeg hB ?_
  intro k hk
  rw [F.ftil_coeff k]
  by_cases h1 : k = F.d
  · subst h1; simp
  · have h2 : k < F.d := lt_of_le_of_ne hk h1
    simp only [h1, h2, ite_false, ite_true]
    push_cast
    rw [abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ F.cd by linarith only [hcd1])]
    have hck : |(F.c k : ℝ)| ≤ 2 * M := by exact_mod_cast hc k hk
    have : F.cd ^ (F.d - 1 - k) ≤ ((2 : ℝ) * M) ^ (F.d - 1 - k) := by
      gcongr
    calc |(F.c k : ℝ)| * (F.cd : ℝ) ^ (F.d - 1 - k)
        ≤ (2 * M) * ((2 : ℝ) * M) ^ (F.d - 1 - k) := by gcongr
      _ = (2 * (M : ℝ)) ^ (F.d - k) := by
        rw [← pow_succ']; congr 1; omega

end FormField

end IntegerFactorization
