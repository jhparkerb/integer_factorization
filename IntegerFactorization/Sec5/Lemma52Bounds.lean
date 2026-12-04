module

public import IntegerFactorization.Sec5.Lemma52Alg

@[expose] public section

/-!
# Lemma 5.2: the sizes the algorithm handles (PDF pp. 43–44)

Facts used to bound the cost of the algorithm of Lemma 5.2:

* `B_bit = ⌈log₂ Q⌉` (`Bbit_eq_clog`) for the integer
  `Q = (2dM)^{4d³} (2N)^{M_fac} (2M)^{d M_fac}` (PDF p. 43: "`B_bit := ⌈4d³ log₂(2dM) +
  M_fac(log₂(2N) + d log₂(2M))⌉`"), so `Q ≤ 2^{B_bit}`; and `⌈log₂ Q⌉ = bit length of Q − 1`
  (`size_pred_eq_clog`).
* `K` (minimal with `3^{2^K} > 2^{B_bit+2}`, p. 43): `1 ≤ K ≤ B_bit + 2`, `2^K ≤ 2B_bit + 4`,
  `3^{2^K} ≤ 2^{2B_bit + 4}`.
* Coefficient bounds over `ℤ` (`CB h P`: every coefficient of `P` has absolute value `≤ h`): for a
  product by a linear factor, a product, the derivative, and the remainder by a monic polynomial
  (`cb_modByMonic`: a degree `< d + k` polynomial loses at most a factor `(1 + H)^k`); hence the
  coefficients of `Γ̃(X) mod f̃` are at most `Q³` (`cb_Γrem`).
-/

namespace IntegerFactorization

open Polynomial Real

namespace HenselSqrt

/-! ### `Q` and `B_bit` -/

/-- `Q = (2dM)^{4d³} (2N)^{M_fac} (2M)^{d M_fac}`, so that `B_bit = ⌈log₂ Q⌉`. -/
def Qv (d M N m : ℕ) : ℕ := (2 * d * M) ^ (4 * d ^ 3) * (2 * N) ^ m * (2 * M) ^ (d * m)

theorem Bbit_eq_clog {d M N m : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (hN : m = 0 ∨ 1 ≤ N) :
    FormField.Bbit d M N m = Nat.clog 2 (Qv d M N m) := by
  rw [← Real.natCeil_logb_natCast]
  unfold FormField.Bbit Qv
  congr 1
  have h1 : ((2 * d * M : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : (((2 * N) ^ m : ℕ) : ℝ) ≠ 0 := by
    rcases hN with rfl | hN
    · simp
    · positivity
  have h3 : ((2 * M : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  push_cast at h1 h2 h3
  rw [Real.logb_mul (mul_ne_zero (pow_ne_zero _ h1) h2) (pow_ne_zero _ h3),
    Real.logb_mul (pow_ne_zero _ h1) h2, Real.logb_pow, Real.logb_pow, Real.logb_pow]
  push_cast
  ring

theorem size_pred_eq_clog {Q : ℕ} (hQ : 1 ≤ Q) : (Q - 1).size = Nat.clog 2 Q := by
  refine le_antisymm ?_ ?_
  · rw [Nat.size_le]
    have := Nat.le_pow_clog (by norm_num : 1 < 2) Q
    omega
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have := Nat.lt_size_self (Q - 1)
    omega

theorem le_two_pow_clog (Q : ℕ) : Q ≤ 2 ^ Nat.clog 2 Q := Nat.le_pow_clog (by norm_num) Q

theorem Qv_pos {d M N m : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (hN : m = 0 ∨ 1 ≤ N) :
    1 ≤ Qv d M N m := by
  unfold Qv
  have h1 : 1 ≤ (2 * d * M) ^ (4 * d ^ 3) := Nat.one_le_pow _ _ (by positivity)
  have h2 : 1 ≤ (2 * N) ^ m := by
    rcases hN with rfl | hN
    · simp
    · exact Nat.one_le_pow _ _ (by omega)
  have h3 : 1 ≤ (2 * M) ^ (d * m) := Nat.one_le_pow _ _ (by omega)
  calc 1 = 1 * 1 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

/-! ### `K` -/

/-- `K`, minimal with `3^{2^K} > 2^{B+2}` (PDF p. 43). -/
noncomputable def Kf (B : ℕ) : ℕ := Nat.find (exists_K B)

theorem Kf_spec (B : ℕ) : 2 ^ (B + 2) < 3 ^ 2 ^ Kf B := Nat.find_spec (exists_K B)

theorem Kf_min (B : ℕ) {k : ℕ} (hk : k < Kf B) : ¬ 2 ^ (B + 2) < 3 ^ 2 ^ k :=
  Nat.find_min (exists_K B) hk

theorem Kf_le (B : ℕ) : Kf B ≤ B + 2 :=
  Nat.find_min' (exists_K B) (lt_of_lt_of_le (Nat.pow_lt_pow_left (by norm_num) (by omega))
    (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le))

theorem one_le_Kf (B : ℕ) : 1 ≤ Kf B := K_pos B

/-- `3^{2^{K−1}} ≤ 2^{B+2}`. -/
theorem three_pow_pred_le (B : ℕ) : 3 ^ 2 ^ (Kf B - 1) ≤ 2 ^ (B + 2) := by
  have := Kf_min B (show Kf B - 1 < Kf B by have := one_le_Kf B; omega)
  omega

theorem two_pow_Kf_le (B : ℕ) : 2 ^ Kf B ≤ 2 * B + 4 := by
  have h := three_pow_pred_le B
  have h2 : 2 ^ 2 ^ (Kf B - 1) ≤ 2 ^ (B + 2) :=
    le_trans (Nat.pow_le_pow_left (by norm_num) _) h
  have h3 : 2 ^ (Kf B - 1) ≤ B + 2 := (Nat.pow_le_pow_iff_right (by norm_num)).1 h2
  have h4 : 2 ^ Kf B = 2 * 2 ^ (Kf B - 1) := by
    rw [← pow_succ']; congr 1; have := one_le_Kf B; omega
  omega

theorem three_pow_Kf_le (B : ℕ) : 3 ^ 2 ^ Kf B ≤ 2 ^ (2 * B + 4) := by
  have h := three_pow_pred_le B
  have h4 : 2 ^ Kf B = 2 ^ (Kf B - 1) * 2 := by
    rw [← pow_succ]; congr 1; have := one_le_Kf B; omega
  rw [h4, pow_mul]
  calc (3 ^ 2 ^ (Kf B - 1)) ^ 2 ≤ (2 ^ (B + 2)) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 2 ^ (2 * B + 4) := by rw [← pow_mul]; ring_nf

/-! ### Coefficient bounds -/

/-- Every coefficient of `P` has absolute value at most `h`. -/
def CB (h : ℕ) (P : ℤ[X]) : Prop := ∀ j, (P.coeff j).natAbs ≤ h

theorem CB.mono {h h' : ℕ} {P : ℤ[X]} (hP : CB h P) (hh : h ≤ h') : CB h' P :=
  fun j => (hP j).trans hh

theorem cb_one : CB 1 (1 : ℤ[X]) := by
  intro j; rw [coeff_one]; split_ifs <;> simp

/-- A product by a linear factor `u − v X`. -/
theorem cb_mul_lin {h : ℕ} {P : ℤ[X]} (hP : CB h P) (u v : ℤ) :
    CB (h * (u.natAbs + v.natAbs)) (P * (C u - C v * X)) := by
  intro j
  have e : P * (C u - C v * X) = P * C u - P * X * C v := by ring
  rw [e, coeff_sub, coeff_mul_C, coeff_mul_C]
  have h1 : ((P * X).coeff j).natAbs ≤ h := by
    rcases j with _ | j
    · simp
    · rw [coeff_mul_X]; exact hP j
  have h2 := Int.natAbs_sub_le (P.coeff j * u) ((P * X).coeff j * v)
  rw [Int.natAbs_mul, Int.natAbs_mul] at h2
  have h3 := Nat.mul_le_mul (hP j) (le_refl u.natAbs)
  have h4 := Nat.mul_le_mul h1 (le_refl v.natAbs)
  nlinarith

theorem cb_prod_lin {ι : Type*} (s : Finset ι) (u v : ι → ℤ) :
    CB (∏ i ∈ s, ((u i).natAbs + (v i).natAbs)) (∏ i ∈ s, (C (u i) - C (v i) * X)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cb_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    convert cb_mul_lin ih (u a) (v a) using 1 <;> ring

/-- A product, the first factor of degree `< n`. -/
theorem cb_mul {h h' n : ℕ} {P Q : ℤ[X]} (hP : CB h P) (hn : P.natDegree < n) (hQ : CB h' Q) :
    CB (n * h * h') (P * Q) := by
  intro j
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (j + 1), (P.coeff k * Q.coeff (j - k)).natAbs ≤
      if k < n then h * h' else 0 := by
    intro k _
    split_ifs with hk
    · rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hP k) (hQ _)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have : ((Finset.range (j + 1)).filter (· < n)).card ≤ n := by
    calc ((Finset.range (j + 1)).filter (· < n)).card ≤ (Finset.range n).card :=
          Finset.card_le_card fun k hk => by simp at hk ⊢; exact hk.2
      _ = n := Finset.card_range n
  calc ((Finset.range (j + 1)).filter (· < n)).card * (h * h') ≤ n * (h * h') :=
        Nat.mul_le_mul_right _ this
    _ = n * h * h' := by ring

/-- The derivative of a polynomial of degree `≤ d`. -/
theorem cb_derivative {H d : ℕ} {f : ℤ[X]} (hf : CB H f) (hd : f.natDegree ≤ d) :
    CB (d * H) (derivative f) := by
  intro j
  rw [coeff_derivative]
  by_cases hj : j + 1 ≤ d
  · rw [Int.natAbs_mul]
    have : ((j : ℤ) + 1).natAbs = j + 1 := by omega
    rw [this, mul_comm d]
    exact Nat.mul_le_mul (hf _) hj
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

/-- **The remainder by a monic `f`** (coefficients `≤ H`) of a polynomial of degree
`< deg f + k` with coefficients `≤ h`: coefficients `≤ h (1 + H)^k` (each step
`P ↦ P − lead(P) X^j f` grows them by at most a factor `1 + H`). -/
theorem cb_modByMonic {f : ℤ[X]} (hf : f.Monic) {H : ℕ} (hfH : CB H f) :
    ∀ (k : ℕ) {h : ℕ} {P : ℤ[X]}, CB h P → P.natDegree < f.natDegree + k →
      CB (h * (1 + H) ^ k) (P %ₘ f)
  | 0, h, P, hP, hdeg => by
    have hlt : P.degree < f.degree := by
      rw [degree_eq_natDegree hf.ne_zero]
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by simpa using hdeg))
    rw [(modByMonic_eq_self_iff hf).2 hlt]
    simpa using hP
  | k + 1, h, P, hP, hdeg => by
    by_cases hlt : P.natDegree < f.natDegree + k
    · exact (cb_modByMonic hf hfH k hP hlt).mono
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    by_cases hP0 : P = 0
    · subst hP0; intro j; simp
    by_cases hfk : f.natDegree + k = 0
    · have hf1 : f = 1 := eq_one_of_monic_natDegree_zero hf (by omega)
      subst hf1; rw [modByMonic_one]; intro j; simp
    have heq : P.natDegree = f.natDegree + k := by omega
    set c := P.leadingCoeff with hc
    set P' := P - C c * X ^ k * f
    have hmod : P' %ₘ f = P %ₘ f := by
      refine modByMonic_eq_of_dvd_sub hf ⟨-(C c * X ^ k), ?_⟩
      simp only [P']; ring
    have hcf : CB (h * (1 + H)) P' := by
      intro j
      simp only [P', coeff_sub]
      have h1 : ((C c * X ^ k * f).coeff j).natAbs ≤ h * H := by
        rw [mul_assoc, coeff_C_mul, Int.natAbs_mul]
        refine Nat.mul_le_mul (hP P.natDegree) ?_
        rw [mul_comm (X ^ k) f, coeff_mul_X_pow']
        split_ifs
        · exact hfH _
        · simp
      have h2 := Int.natAbs_sub_le (P.coeff j) ((C c * X ^ k * f).coeff j)
      have h3 := hP j
      nlinarith
    have hdeg' : P'.natDegree < f.natDegree + k := by
      have : P'.natDegree ≤ f.natDegree + k - 1 := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro N hN
        simp only [P', coeff_sub, mul_assoc, coeff_C_mul]
        rw [mul_comm (X ^ k) f, coeff_mul_X_pow', ite_eq_left (by omega)]
        rcases (show N = f.natDegree + k ∨ f.natDegree + k < N by omega) with rfl | hlt2
        · rw [show f.natDegree + k - k = f.natDegree by omega, hf.coeff_natDegree, hc,
            Polynomial.leadingCoeff, heq]
          ring
        · rw [coeff_eq_zero_of_natDegree_lt (by omega),
            coeff_eq_zero_of_natDegree_lt (p := f) (by omega)]
          ring
      omega
    rw [← hmod]
    have := cb_modByMonic hf hfH k hcf hdeg'
    rw [pow_succ', ← mul_assoc]
    exact this

/-! ### Numeric bounds by `Q` -/

section Numeric

variable {d M N m : ℕ}

theorem X_ge (_hd : 1 ≤ d) (hM : 1 ≤ M) : 2 ≤ 2 * d * M ∧ 2 * M ≤ 2 * d * M ∧ d ≤ 2 * d * M ∧
    2 * d ≤ 2 * d * M := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem A_le_Qv (hN : m = 0 ∨ 1 ≤ N) (_hd : 1 ≤ d) (hM : 1 ≤ M) :
    (2 * d * M) ^ (4 * d ^ 3) ≤ Qv d M N m := by
  unfold Qv
  have h2 : 1 ≤ (2 * N) ^ m := by
    rcases hN with rfl | hN
    · simp
    · exact Nat.one_le_pow _ _ (by omega)
  have h3 : 1 ≤ (2 * M) ^ (d * m) := Nat.one_le_pow _ _ (by omega)
  calc (2 * d * M) ^ (4 * d ^ 3) = (2 * d * M) ^ (4 * d ^ 3) * 1 * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h2) h3

theorem Bn_le_Qv (hd : 1 ≤ d) (hM : 1 ≤ M) : (2 * N) ^ m ≤ Qv d M N m := by
  unfold Qv
  have h1 : 1 ≤ (2 * d * M) ^ (4 * d ^ 3) := Nat.one_le_pow _ _ (by positivity)
  have h3 : 1 ≤ (2 * M) ^ (d * m) := Nat.one_le_pow _ _ (by omega)
  calc (2 * N) ^ m = 1 * (2 * N) ^ m * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h3

theorem Cm_le_Qv (hN : m = 0 ∨ 1 ≤ N) (hd : 1 ≤ d) (hM : 1 ≤ M) :
    (2 * M) ^ (d * m) ≤ Qv d M N m := by
  unfold Qv
  have h1 : 1 ≤ (2 * d * M) ^ (4 * d ^ 3) := Nat.one_le_pow _ _ (by positivity)
  have h2 : 1 ≤ (2 * N) ^ m := by
    rcases hN with rfl | hN
    · simp
    · exact Nat.one_le_pow _ _ (by omega)
  calc (2 * M) ^ (d * m) = 1 * 1 * (2 * M) ^ (d * m) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) le_rfl

theorem le_pow_self_of_two_le {x : ℕ} (hx : 2 ≤ x) (n : ℕ) : n ≤ x ^ n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hx n)

/-- `H = (2M)^d`, the bound on the coefficients of `f̃` (PDF p. 43), is at most `Q`. -/
theorem H_le_Qv (hN : m = 0 ∨ 1 ≤ N) (hd : 1 ≤ d) (hM : 1 ≤ M) :
    (2 * M) ^ d ≤ Qv d M N m := by
  obtain ⟨hX2, hXM, -, -⟩ := X_ge hd hM
  calc (2 * M) ^ d ≤ (2 * d * M) ^ d := Nat.pow_le_pow_left hXM d
    _ ≤ (2 * d * M) ^ (4 * d ^ 3) := Nat.pow_le_pow_right (by omega) (by
        have := Nat.le_self_pow (show 3 ≠ 0 by norm_num) d; omega)
    _ ≤ _ := A_le_Qv hN hd hM

/-- `1 + H ≤ (2M)^{d+1}`. -/
theorem one_add_H_le (hM : 1 ≤ M) : 1 + (2 * M) ^ d ≤ (2 * M) ^ (d + 1) := by
  have h1 : 1 ≤ (2 * M) ^ d := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  nlinarith

/-- `(1 + H)^{2d} ≤ Q` (`d ≥ 2`). -/
theorem one_add_H_pow_le (hN : m = 0 ∨ 1 ≤ N) (hd : 2 ≤ d) (hM : 1 ≤ M) :
    (1 + (2 * M) ^ d) ^ (2 * d) ≤ Qv d M N m := by
  obtain ⟨hX2, hXM, -, -⟩ := X_ge (d := d) (by omega) hM
  calc (1 + (2 * M) ^ d) ^ (2 * d) ≤ ((2 * M) ^ (d + 1)) ^ (2 * d) :=
        Nat.pow_le_pow_left (one_add_H_le hM) _
    _ ≤ ((2 * d * M) ^ (d + 1)) ^ (2 * d) := Nat.pow_le_pow_left (Nat.pow_le_pow_left hXM _) _
    _ = (2 * d * M) ^ ((d + 1) * (2 * d)) := by rw [← pow_mul]
    _ ≤ (2 * d * M) ^ (4 * d ^ 3) := Nat.pow_le_pow_right (by omega) (by
        obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
        ring_nf; nlinarith [sq_nonneg k])
    _ ≤ _ := A_le_Qv hN (by omega) hM

/-- `d³(1+H)² ≤ Q` (`d ≥ 2`): the coefficients of `f̃′²` before the reduction by `f̃`
(`Primitives.detB_gamListC`). -/
theorem d_cube_one_add_H_sq_le (hN : m = 0 ∨ 1 ≤ N) (hd : 2 ≤ d) (hM : 1 ≤ M) :
    d ^ 3 * (1 + (2 * M) ^ d) ^ 2 ≤ Qv d M N m := by
  obtain ⟨hX2, hXM, hdX, -⟩ := X_ge (d := d) (by omega) hM
  have h1 : d ^ 3 ≤ (2 * d * M) ^ 3 := Nat.pow_le_pow_left hdX 3
  have h2 : (1 + (2 * M) ^ d) ^ 2 ≤ ((2 * d * M) ^ (d + 1)) ^ 2 :=
    Nat.pow_le_pow_left ((one_add_H_le hM).trans (Nat.pow_le_pow_left hXM _)) 2
  calc d ^ 3 * (1 + (2 * M) ^ d) ^ 2 ≤ (2 * d * M) ^ 3 * ((2 * d * M) ^ (d + 1)) ^ 2 :=
        Nat.mul_le_mul h1 h2
    _ = (2 * d * M) ^ (2 * d + 5) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ (2 * d * M) ^ (4 * d ^ 3) := Nat.pow_le_pow_right (by omega) (by
        obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
        ring_nf; nlinarith [sq_nonneg k])
    _ ≤ _ := A_le_Qv hN (by omega) hM

/-- `2V(1 + V) ≤ W³` for `V = H(2MN + 1)` and `W = 2NH` when `8M² ≤ H`: one linear-factor update
multiplies the coefficient bound by at most the cube of the factor `W` by which `Q` grows with
one more pair (`Primitives.detB_gamListC`). -/
theorem growth_le_cube {H : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hH : 8 * M ^ 2 ≤ H) :
    2 * (H * (2 * M * N + 1)) * (1 + H * (2 * M * N + 1)) ≤ (2 * N * H) ^ 3 := by
  have hH1 : 1 ≤ H := by nlinarith
  have h1 : 2 * M * N + 1 ≤ 4 * M * N := by nlinarith
  have hV : H * (2 * M * N + 1) ≤ 4 * (M * N * H) := by
    calc H * (2 * M * N + 1) ≤ H * (4 * M * N) := Nat.mul_le_mul_left _ h1
      _ = 4 * (M * N * H) := by ring
  have hV1 : 1 ≤ 4 * (M * N * H) := by nlinarith
  calc 2 * (H * (2 * M * N + 1)) * (1 + H * (2 * M * N + 1))
      ≤ 2 * (4 * (M * N * H)) * (2 * (4 * (M * N * H))) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hV) (by omega)
    _ = 8 * (8 * M ^ 2) * (N ^ 2 * H ^ 2) := by ring
    _ ≤ 8 * (N * H) * (N ^ 2 * H ^ 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hH.trans (Nat.le_mul_of_pos_left H hN)))
    _ = (2 * N * H) ^ 3 := by ring

/-- `W^{M_fac} ≤ Q` for `W = (2N)(2M)^d`, the factor by which `Q` grows with one more pair
(`Primitives.detB_gamListC`). -/
theorem W_pow_le_Qv (hd : 1 ≤ d) (hM : 1 ≤ M) : (2 * N * (2 * M) ^ d) ^ m ≤ Qv d M N m := by
  have h1 : 1 ≤ (2 * d * M) ^ (4 * d ^ 3) := Nat.one_le_pow _ _ (by positivity)
  rw [mul_pow, ← pow_mul]
  unfold Qv
  calc (2 * N) ^ m * (2 * M) ^ (d * m) = 1 * (2 * N) ^ m * (2 * M) ^ (d * m) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) le_rfl

/-- The arithmetic of the bound on `Γ̃(X) mod f̃`: with `H = (2M)^d`,
`2d·d·(dH)²·(4MN)^{M_fac}·(1+H)^{d−1+M_fac} ≤ Q³` (`d ≥ 2`). -/
theorem Γrem_numeric (hN : m = 0 ∨ 1 ≤ N) (hd : 2 ≤ d) (hM : 1 ≤ M) :
    2 * d * d * (d * (2 * M) ^ d) * (d * (2 * M) ^ d) * (4 * M * N) ^ m *
      (1 + (2 * M) ^ d) ^ (d - 1 + m) ≤ Qv d M N m ^ 3 := by
  set X := 2 * d * M with hXdef
  set H := (2 * M) ^ d with hHdef
  obtain ⟨hX2, hXM, hdX, h2dX⟩ := X_ge (d := d) (by omega) hM
  have hHX : H ≤ X ^ d := Nat.pow_le_pow_left hXM d
  have h1H : 1 + H ≤ X ^ (d + 1) :=
    (one_add_H_le hM).trans (Nat.pow_le_pow_left hXM _)
  -- the `d`-part
  have hi : 2 * d * d * (d * H) * (d * H) * (1 + H) ^ (d - 1) ≤ X ^ (4 * d ^ 3) := by
    have hdH : d * H ≤ X ^ (d + 1) := by
      rw [pow_succ']; exact Nat.mul_le_mul hdX hHX
    calc 2 * d * d * (d * H) * (d * H) * (1 + H) ^ (d - 1)
        ≤ X * X * X ^ (d + 1) * X ^ (d + 1) * (X ^ (d + 1)) ^ (d - 1) := by
          gcongr
      _ = X ^ (2 + 2 * (d + 1) + (d + 1) * (d - 1)) := by
          rw [← pow_mul]; ring
      _ ≤ X ^ (4 * d ^ 3) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
          rw [show k + 2 - 1 = k + 1 by omega]
          ring_nf; nlinarith
  -- the `M_fac`-part
  have hii : (4 * M * N) ^ m * (1 + H) ^ m ≤ (2 * N) ^ m * ((2 * M) ^ (d * m)) ^ 3 := by
    have e : 4 * M * N = (2 * N) * (2 * M) := by ring
    calc (4 * M * N) ^ m * (1 + H) ^ m ≤ ((2 * N) * (2 * M)) ^ m * ((2 * M) ^ (d + 1)) ^ m := by
          rw [e]; gcongr; exact one_add_H_le hM
      _ = (2 * N) ^ m * (2 * M) ^ ((d + 2) * m) := by
          rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]; congr 2; ring
      _ ≤ (2 * N) ^ m * (2 * M) ^ (d * m * 3) := by
          refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_)
          have := Nat.mul_le_mul_right m (show d + 2 ≤ 3 * d by omega)
          linarith
      _ = (2 * N) ^ m * ((2 * M) ^ (d * m)) ^ 3 := by rw [pow_mul]
  have hA1 : 1 ≤ X ^ (4 * d ^ 3) := Nat.one_le_pow _ _ (by omega)
  have hB1 : 1 ≤ (2 * N) ^ m := by
    rcases hN with rfl | hN
    · simp
    · exact Nat.one_le_pow _ _ (by omega)
  have hQ : Qv d M N m = X ^ (4 * d ^ 3) * (2 * N) ^ m * (2 * M) ^ (d * m) := rfl
  calc 2 * d * d * (d * H) * (d * H) * (4 * M * N) ^ m * (1 + H) ^ (d - 1 + m)
      = (2 * d * d * (d * H) * (d * H) * (1 + H) ^ (d - 1)) *
          ((4 * M * N) ^ m * (1 + H) ^ m) := by rw [pow_add]; ring
    _ ≤ X ^ (4 * d ^ 3) * ((2 * N) ^ m * ((2 * M) ^ (d * m)) ^ 3) := Nat.mul_le_mul hi hii
    _ ≤ (X ^ (4 * d ^ 3)) ^ 3 * (((2 * N) ^ m) ^ 3 * ((2 * M) ^ (d * m)) ^ 3) :=
        Nat.mul_le_mul (Nat.le_self_pow (by norm_num : 3 ≠ 0) _)
          (Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num : 3 ≠ 0) _))
    _ = Qv d M N m ^ 3 := by rw [hQ]; ring

end Numeric

end HenselSqrt

namespace FormField

open HenselSqrt

variable (F : FormField)

/-- The coefficients of `f̃` are at most `H = (2M)^d` (PDF p. 43: "`max |c_{ι,d}^{d−1−i} c_{ι,i}|
≤ (2M)^d`"). -/
theorem cb_ftil {M : ℕ} (hM : 1 ≤ M) (hc : ∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ)) :
    CB ((2 * M) ^ F.d) F.ftil := by
  intro i
  rcases lt_trichotomy i F.d with hi | rfl | hi
  · have := F.cb_coeff_abs_le hM hc hi
    zify
    exact this
  · rw [F.ftil_coeff, ite_eq_left rfl]; simp; exact Nat.one_le_pow _ _ (by omega)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [F.natDegree_ftil]; exact hi)]; simp

theorem natDegree_Γpoly_le {m : ℕ} (ab : Fin m → ℤ × ℤ) :
    (F.Γpoly ab).natDegree ≤ 2 * (F.d - 1) + m := by
  unfold Γpoly
  have h1 : (derivative F.ftil ^ 2).natDegree ≤ 2 * (F.d - 1) := by
    have h := natDegree_derivative_le F.ftil
    rw [F.natDegree_ftil] at h
    calc (derivative F.ftil ^ 2).natDegree ≤ 2 * (derivative F.ftil).natDegree :=
          natDegree_pow_le
      _ ≤ 2 * (F.d - 1) := Nat.mul_le_mul_left 2 h
  have h2 : (∏ ν, (C (F.cd * (ab ν).1) - C (ab ν).2 * X)).natDegree ≤ m := by
    calc (∏ ν, (C (F.cd * (ab ν).1) - C (ab ν).2 * X)).natDegree
        ≤ ∑ ν, (C (F.cd * (ab ν).1) - C (ab ν).2 * X).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _ν : Fin m, 1 := Finset.sum_le_sum (f := fun ν =>
            (C (F.cd * (ab ν).1) - C (ab ν).2 * X).natDegree) fun ν _ => by
            refine (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; omega) ?_)
            exact (natDegree_C_mul_le _ _).trans natDegree_X_le
      _ = m := by simp
  exact natDegree_mul_le.trans (add_le_add h1 h2)

/-- **The coefficients of `Γ̃(X) mod f̃` are at most `Q³`.** -/
theorem cb_Γrem (hF : F.Hyp) {N M : ℕ} (hM : 1 ≤ M) (hc : ∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ))
    {m : ℕ} (ab : Fin m → ℤ × ℤ)
    (hab : ∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧ (ab ν).2 ≤ N)
    (hN : m = 0 ∨ 1 ≤ N) :
    CB (Qv F.d M N m ^ 3) (F.Γpoly ab %ₘ F.ftil) := by
  have hd3 : 3 ≤ F.d := hF.2.2.2.1
  set H := (2 * M) ^ F.d
  have hfH := F.cb_ftil hM hc
  have hdf : (derivative F.ftil).natDegree < F.d := by
    have := natDegree_derivative_le F.ftil
    rw [F.natDegree_ftil] at this; omega
  have hD : CB (F.d * H) (derivative F.ftil) :=
    cb_derivative hfH (by rw [F.natDegree_ftil])
  have hD2 : CB (F.d * (F.d * H) * (F.d * H)) (derivative F.ftil ^ 2) := by
    rw [sq]; exact cb_mul hD hdf hD
  have hD2deg : (derivative F.ftil ^ 2).natDegree < 2 * F.d := by
    refine (natDegree_pow_le).trans_lt ?_; omega
  have hP := cb_prod_lin (Finset.univ : Finset (Fin m)) (fun ν => F.cd * (ab ν).1)
    (fun ν => (ab ν).2)
  have hcd : |F.cd| ≤ 2 * (M : ℤ) := hc F.d le_rfl
  have hPi : ∏ ν, ((F.cd * (ab ν).1).natAbs + ((ab ν).2).natAbs) ≤ (4 * M * N) ^ m := by
    have := Finset.prod_le_pow_card (Finset.univ : Finset (Fin m))
      (fun ν => (F.cd * (ab ν).1).natAbs + ((ab ν).2).natAbs) (4 * M * N) (fun ν _ => by
        obtain ⟨h1, h2, h3, h4⟩ := hab ν
        rw [Int.natAbs_mul]
        have hcd' : F.cd.natAbs ≤ 2 * M := by
          rw [Int.abs_eq_natAbs] at hcd; omega
        have ha : ((ab ν).1).natAbs ≤ N := by omega
        have hb : ((ab ν).2).natAbs ≤ N := by omega
        have : F.cd.natAbs * ((ab ν).1).natAbs ≤ 2 * M * N := Nat.mul_le_mul hcd' ha
        nlinarith)
    simpa using this
  have hG : CB (2 * F.d * (F.d * (F.d * H) * (F.d * H)) * (4 * M * N) ^ m) (F.Γpoly ab) :=
    (cb_mul hD2 hD2deg hP).mono (Nat.mul_le_mul_left _ hPi)
  have hGdeg : (F.Γpoly ab).natDegree < F.ftil.natDegree + (F.d - 1 + m) := by
    have := F.natDegree_Γpoly_le ab
    rw [F.natDegree_ftil]; omega
  refine (cb_modByMonic F.ftil_monic hfH (F.d - 1 + m) hG hGdeg).mono ?_
  have := Γrem_numeric (d := F.d) (M := M) (N := N) (m := m) hN (by omega) hM
  calc 2 * F.d * (F.d * (F.d * H) * (F.d * H)) * (4 * M * N) ^ m * (1 + H) ^ (F.d - 1 + m)
      = 2 * F.d * F.d * (F.d * H) * (F.d * H) * (4 * M * N) ^ m * (1 + H) ^ (F.d - 1 + m) := by
        ring
    _ ≤ _ := this

end FormField

end IntegerFactorization
