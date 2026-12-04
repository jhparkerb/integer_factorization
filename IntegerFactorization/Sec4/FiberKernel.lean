module

public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The evaluation kernel of Lemma 4.2(3) (PDF p. 30–31, proof of (3))

For pairwise non-collinear primitive pairs `v_s = (a_s, b_s)` (`s ∈ S`), the vectors
`h ∈ ℤ^{d+1}` with `∑ᵢ hᵢ a_sⁱ b_s^{d-i} = 0` for all `s ∈ S` are exactly the coefficient vectors
of `P_S(X) · Q(X)` with `P_S = ∏ (b_s X − a_s)` and `deg Q ≤ d − |S|`
(`exists_poly_of_vanish`, `homEval_of_mul`). The linear isomorphism `Tvec` has the
sup-norm bounds `‖T u‖∞ ≤ ‖u‖∞ ∏ (a_s + b_s)` and `‖u‖∞ ≤ ‖T u‖∞ ∏ 3/(2 a_s)`
(`abs_coeff_pv_mul_le`, `abs_coeff_le_of_mul`).
-/

namespace IntegerFactorization.FiberKernel

open Polynomial Finset

variable {ι : Type*} [DecidableEq ι]

/-- The linear form `v₂ X − v₁` (the paper's `v_{s,2} X − v_{s,1} Y` with `Y = 1`). -/
noncomputable def linForm (v : ℤ × ℤ) : ℤ[X] := C v.2 * X - C v.1

/-- `P_S(X) = ∏_{s ∈ S} (v_{s,2} X − v_{s,1})`. -/
noncomputable def pv (v : ι → ℤ × ℤ) (S : Finset ι) : ℤ[X] := ∏ s ∈ S, linForm (v s)

theorem coeff_linForm_mul_succ (v : ℤ × ℤ) (W : ℤ[X]) (k : ℕ) :
    (linForm v * W).coeff (k + 1) = v.2 * W.coeff k - v.1 * W.coeff (k + 1) := by
  rw [linForm, sub_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_C_mul]

theorem coeff_linForm_mul_zero (v : ℤ × ℤ) (W : ℤ[X]) :
    (linForm v * W).coeff 0 = -(v.1 * W.coeff 0) := by
  rw [linForm, sub_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_C_mul]
  simp

/-- One factor: `‖(v₂X − v₁) W‖∞ ≤ (|v₁| + |v₂|) ‖W‖∞`. -/
theorem abs_coeff_linForm_mul_le (v : ℤ × ℤ) (W : ℤ[X]) (M : ℤ) (hW : ∀ k, |W.coeff k| ≤ M) :
    ∀ k, |(linForm v * W).coeff k| ≤ (|v.1| + |v.2|) * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hW 0)
  intro k
  cases k with
  | zero =>
    rw [coeff_linForm_mul_zero, abs_neg, abs_mul]
    nlinarith [abs_nonneg v.1, abs_nonneg v.2, hW 0, abs_nonneg (W.coeff 0)]
  | succ k =>
    rw [coeff_linForm_mul_succ]
    calc |v.2 * W.coeff k - v.1 * W.coeff (k + 1)|
        ≤ |v.2 * W.coeff k| + |v.1 * W.coeff (k + 1)| := abs_sub _ _
      _ = |v.2| * |W.coeff k| + |v.1| * |W.coeff (k + 1)| := by rw [abs_mul, abs_mul]
      _ ≤ |v.2| * M + |v.1| * M := by
          gcongr <;> [exact hW k; exact hW (k + 1)]
      _ = _ := by ring

/-- `‖P_S U‖∞ ≤ (∏ (|v₁| + |v₂|)) ‖U‖∞`. -/
theorem abs_coeff_pv_mul_le (v : ι → ℤ × ℤ) (S : Finset ι) (U : ℤ[X]) (M : ℤ)
    (hU : ∀ k, |U.coeff k| ≤ M) :
    ∀ k, |(pv v S * U).coeff k| ≤ (∏ s ∈ S, (|(v s).1| + |(v s).2|)) * M := by
  induction S using Finset.induction_on with
  | empty => simpa [pv] using hU
  | insert a S ha ih =>
    have h1 := abs_coeff_linForm_mul_le (v a) (pv v S * U) _ ih
    intro k
    have := h1 k
    rw [pv, prod_insert ha, mul_assoc, prod_insert ha]
    rw [pv] at this
    simpa [mul_assoc] using this

/-- One factor, converse: `|(v₂X − v₁) Q|∞ ≤ a` and `3 v₂ ≤ v₁` give `‖Q‖∞ ≤ 3a/(2 v₁)`. -/
theorem abs_coeff_le_of_linForm_mul (v : ℤ × ℤ) (hv2 : 0 < v.2) (hv : 3 * v.2 ≤ v.1)
    (Q : ℤ[X]) (a : ℝ) (hQ : ∀ k, |((linForm v * Q).coeff k : ℝ)| ≤ a) :
    ∀ k, 2 * (v.1 : ℝ) * |(Q.coeff k : ℝ)| ≤ 3 * a := by
  have hv1 : (0 : ℝ) < v.1 := by exact_mod_cast (by omega : 0 < v.1)
  have hv3 : 3 * (v.2 : ℝ) ≤ v.1 := by exact_mod_cast hv
  have hv2' : (0 : ℝ) < v.2 := by exact_mod_cast hv2
  intro k
  induction k with
  | zero =>
    have h := hQ 0
    rw [coeff_linForm_mul_zero] at h
    push_cast at h
    rw [abs_neg, abs_mul, abs_of_pos hv1] at h
    nlinarith [abs_nonneg ((Q.coeff 0 : ℤ) : ℝ)]
  | succ k ih =>
    have h := hQ (k + 1)
    rw [coeff_linForm_mul_succ] at h
    push_cast at h
    have h2 : (v.1 : ℝ) * |(Q.coeff (k + 1) : ℝ)| ≤ v.2 * |(Q.coeff k : ℝ)| + a := by
      have e : (v.1 : ℝ) * (Q.coeff (k + 1) : ℝ) =
          v.2 * Q.coeff k - (v.2 * Q.coeff k - v.1 * Q.coeff (k + 1) : ℝ) := by ring
      rw [← abs_of_pos hv1, ← abs_mul, e]
      calc _ ≤ |(v.2 : ℝ) * Q.coeff k| + |(v.2 * Q.coeff k - v.1 * Q.coeff (k + 1) : ℝ)| :=
            abs_sub _ _
        _ ≤ _ := by rw [abs_mul, abs_of_pos hv2']; linarith
    nlinarith [abs_nonneg ((Q.coeff k : ℤ) : ℝ), abs_nonneg ((Q.coeff (k + 1) : ℤ) : ℝ)]

/-- Converse bound: `‖Q‖∞ ≤ ‖P_S Q‖∞ ∏ 3/(2 v_{s,1})`. -/
theorem abs_coeff_le_of_mul (v : ι → ℤ × ℤ) (S : Finset ι)
    (hv2 : ∀ s ∈ S, 0 < (v s).2) (hv : ∀ s ∈ S, 3 * (v s).2 ≤ (v s).1)
    (Q : ℤ[X]) (a : ℝ) (hQ : ∀ k, |((pv v S * Q).coeff k : ℝ)| ≤ a) :
    ∀ k, |(Q.coeff k : ℝ)| ≤ a * ∏ s ∈ S, (3 / (2 * ((v s).1 : ℝ))) := by
  induction S using Finset.induction_on generalizing a with
  | empty => simpa [pv] using hQ
  | insert s S hs ih =>
    have hs2 := hv2 s (mem_insert_self _ _)
    have hs3 := hv s (mem_insert_self _ _)
    have hv1 : (0 : ℝ) < (v s).1 := by exact_mod_cast (by omega : 0 < (v s).1)
    have hY : ∀ k, |((pv v S * Q).coeff k : ℝ)| ≤ 3 * a / (2 * (v s).1) := by
      intro k
      have h1 := abs_coeff_le_of_linForm_mul (v s) hs2 hs3 (pv v S * Q) a (by
        rw [pv, prod_insert hs, mul_assoc] at hQ; exact hQ) k
      rw [le_div_iff₀ (by positivity)]; linarith
    have := ih (fun t ht => hv2 t (mem_insert_of_mem ht)) (fun t ht => hv t (mem_insert_of_mem ht))
      _ hY
    intro k
    refine (this k).trans (le_of_eq ?_)
    rw [prod_insert hs]; ring

/-- Evaluation of the coefficient vector at `(a, b)`, in homogeneous form. -/
def homEval {d : ℕ} (h : Fin (d + 1) → ℤ) (v : ℤ × ℤ) : ℤ :=
  ∑ i, h i * v.1 ^ (i : ℕ) * v.2 ^ (d - i)

/-- The polynomial `∑ hᵢ Xⁱ`. -/
noncomputable def vecPoly {n : ℕ} (h : Fin n → ℤ) : ℤ[X] :=
  ∑ i, C (h i) * X ^ (i : ℕ)

theorem coeff_vecPoly {n : ℕ} (h : Fin n → ℤ) (i : Fin n) :
    (vecPoly h).coeff i = h i := by
  simp only [vecPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have : (i : ℕ) ≠ j := fun e => hj (Fin.ext e.symm)
    simp [this]
  · simp

theorem natDegree_vecPoly_le {d : ℕ} (h : Fin (d + 1) → ℤ) : (vecPoly h).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 i.2)

/-- `b^d · g(a/b) = ∑ gᵢ aⁱ b^{d−i}` for `deg g ≤ d`. -/
theorem homEval_eq {d : ℕ} (h : Fin (d + 1) → ℤ) (v : ℤ × ℤ) (hb : v.2 ≠ 0) :
    (homEval h v : ℚ) = (v.2 : ℚ) ^ d * ((vecPoly h).map (Int.castRingHom ℚ)).eval
      ((v.1 : ℚ) / v.2) := by
  simp only [homEval, vecPoly, Polynomial.map_sum, eval_finsetSum, Polynomial.map_mul,
    map_C, Polynomial.map_pow, map_X, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb' : (v.2 : ℚ) ≠ 0 := by exact_mod_cast hb
  have : (v.2 : ℚ) ^ d = v.2 ^ (d - i) * v.2 ^ (i : ℕ) := by
    rw [← pow_add]; congr 1; have := i.2; omega
  rw [this, div_pow]
  simp only [eq_intCast]
  field_simp

theorem coeff_linForm_one (v : ℤ × ℤ) : (linForm v).coeff 1 = v.2 := by
  rw [linForm, coeff_sub, coeff_C_mul, coeff_X_one, coeff_C]; simp

theorem coeff_linForm_zero (v : ℤ × ℤ) : (linForm v).coeff 0 = -v.1 := by
  rw [linForm, coeff_sub, coeff_C_mul, coeff_X_zero, coeff_C]; simp

theorem linForm_ne_zero (v : ℤ × ℤ) (hv : v.2 ≠ 0) : linForm v ≠ 0 := by
  intro h
  have := coeff_linForm_one v
  rw [h] at this
  simp at this
  exact hv this.symm

theorem natDegree_linForm (v : ℤ × ℤ) (hv : v.2 ≠ 0) : (linForm v).natDegree = 1 := by
  rw [linForm, sub_eq_add_neg, ← C_neg]
  have := natDegree_linear (a := v.2) (b := -v.1) hv
  simpa [add_comm, mul_comm] using this

theorem linForm_isPrimitive (v : ℤ × ℤ) (hg : Int.gcd v.1 v.2 = 1) :
    (linForm v).IsPrimitive := by
  intro r hr
  have h1 : r ∣ v.2 := by
    have := (C_dvd_iff_dvd_coeff r _).1 hr 1
    rwa [coeff_linForm_one] at this
  have h0 : r ∣ v.1 := by
    have := (C_dvd_iff_dvd_coeff r _).1 hr 0
    rwa [coeff_linForm_zero, dvd_neg] at this
  have : r ∣ (Int.gcd v.1 v.2 : ℤ) := Int.dvd_coe_gcd h0 h1
  rw [hg] at this
  exact isUnit_of_dvd_one (by simpa using this)

theorem pv_isPrimitive (v : ι → ℤ × ℤ) (S : Finset ι) (hg : ∀ s ∈ S, Int.gcd (v s).1 (v s).2 = 1) :
    (pv v S).IsPrimitive := by
  induction S using Finset.induction_on with
  | empty => simp [pv]
  | insert a S ha ih =>
    rw [pv, prod_insert ha]
    exact (linForm_isPrimitive _ (hg a (mem_insert_self _ _))).mul
      (ih fun s hs => hg s (mem_insert_of_mem hs))

theorem pv_ne_zero (v : ι → ℤ × ℤ) (S : Finset ι) (hb : ∀ s ∈ S, (v s).2 ≠ 0) :
    pv v S ≠ 0 :=
  prod_ne_zero_iff.2 fun s hs => linForm_ne_zero _ (hb s hs)

theorem natDegree_pv (v : ι → ℤ × ℤ) (S : Finset ι) (hb : ∀ s ∈ S, (v s).2 ≠ 0) :
    (pv v S).natDegree = S.card := by
  rw [pv, natDegree_prod _ _ fun s hs => linForm_ne_zero _ (hb s hs)]
  rw [sum_congr rfl fun s hs => natDegree_linForm _ (hb s hs)]
  simp

/-- A coefficient vector divisible by `P_S` vanishes at every `v_s`. -/
theorem homEval_of_mul {d : ℕ} (v : ι → ℤ × ℤ) (S : Finset ι) (hb : ∀ s ∈ S, (v s).2 ≠ 0)
    (h : Fin (d + 1) → ℤ) (Q : ℤ[X]) (hQ : vecPoly h = pv v S * Q) :
    ∀ s ∈ S, homEval h (v s) = 0 := by
  intro s hs
  have hb' : ((v s).2 : ℚ) ≠ 0 := by exact_mod_cast hb s hs
  have hl : ((linForm (v s)).map (Int.castRingHom ℚ)).eval (((v s).1 : ℚ) / (v s).2) = 0 := by
    simp only [linForm, Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, eval_sub, eval_mul,
      eval_C, eval_X]
    simp only [eq_intCast]
    field_simp; ring
  have h1 : ((homEval h (v s) : ℤ) : ℚ) = 0 := by
    rw [homEval_eq h _ (hb s hs), hQ, Polynomial.map_mul, eval_mul, pv,
      ← Finset.mul_prod_erase S _ hs, Polynomial.map_mul, eval_mul, hl]
    simp
  exact_mod_cast h1

/-- A coefficient vector vanishing at all `v_s` is divisible by `P_S` in `ℤ[X]`. -/
theorem exists_poly_of_vanish {d : ℕ} (v : ι → ℤ × ℤ) (S : Finset ι)
    (hg : ∀ s ∈ S, Int.gcd (v s).1 (v s).2 = 1) (hb : ∀ s ∈ S, 0 < (v s).2)
    (hnc : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (v s).1 * (v t).2 ≠ (v s).2 * (v t).1)
    (hd : S.card ≤ d) (h : Fin (d + 1) → ℤ) (hz : ∀ s ∈ S, homEval h (v s) = 0) :
    ∃ Q : ℤ[X], Q.natDegree ≤ d - S.card ∧ vecPoly h = pv v S * Q := by
  have hb' : ∀ s ∈ S, (v s).2 ≠ 0 := fun s hs => (hb s hs).ne'
  by_cases hg0 : vecPoly h = 0
  · exact ⟨0, by simp, by simp [hg0]⟩
  set f : ι → ℚ := fun s => ((v s).1 : ℚ) / (v s).2 with hf
  have hinj : Set.InjOn f S := by
    intro s hs t ht hst
    by_contra hne
    apply hnc s hs t ht hne
    have h2 : ((v s).2 : ℚ) ≠ 0 := by exact_mod_cast hb' s hs
    have h3 : ((v t).2 : ℚ) ≠ 0 := by exact_mod_cast hb' t ht
    simp only [hf] at hst
    rw [div_eq_div_iff h2 h3] at hst
    have h4 : (v s).1 * (v t).2 = (v t).1 * (v s).2 := by exact_mod_cast hst
    linarith
  set gq : ℚ[X] := (vecPoly h).map (Int.castRingHom ℚ) with hgq
  have hgq0 : gq ≠ 0 := by
    exact (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hg0
  have hsub : (S.image f).val ≤ gq.roots := by
    rw [Multiset.le_iff_subset (S.image f).nodup]
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finset.mem_def.2 hx)
    rw [mem_roots hgq0, IsRoot]
    have := homEval_eq h (v s) (hb' s hs)
    rw [hz s hs] at this
    have hpow : ((v s).2 : ℚ) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb' s hs)
    simpa [hpow, hgq, hf] using this.symm
  have hdvdq : ((S.image f).val.map fun a => X - C a).prod ∣ gq :=
    (Multiset.prod_X_sub_C_dvd_iff_le_roots hgq0 _).2 hsub
  have hpvq : (pv v S).map (Int.castRingHom ℚ) =
      C (∏ s ∈ S, ((v s).2 : ℚ)) * ((S.image f).val.map fun a => X - C a).prod := by
    have hc : (∏ s ∈ S, ((v s).2 : ℚ)) ≠ 0 :=
      prod_ne_zero_iff.2 fun s hs => by exact_mod_cast hb' s hs
    have hl : ∀ s ∈ S, (linForm (v s)).map (Int.castRingHom ℚ) =
        C ((v s).2 : ℚ) * (X - C (f s)) := by
      intro s hs
      have hbs : ((v s).2 : ℚ) ≠ 0 := by exact_mod_cast hb' s hs
      simp only [linForm, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, map_X, hf]
      simp only [eq_intCast]
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hbs]
    rw [pv, Polynomial.map_prod, prod_congr rfl hl, prod_mul_distrib, ← map_prod C]
    congr 1
    show _ = ∏ x ∈ S.image f, (X - C x)
    rw [prod_image hinj]
  have hdvdZ : pv v S ∣ vecPoly h := by
    rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (pv_isPrimitive v S hg), hpvq]
    have hc : (∏ s ∈ S, ((v s).2 : ℚ)) ≠ 0 :=
      prod_ne_zero_iff.2 fun s hs => by exact_mod_cast hb' s hs
    exact ((isUnit_C.2 (Ne.isUnit hc)).mul_left_dvd).2 hdvdq
  obtain ⟨Q, hQ⟩ := hdvdZ
  refine ⟨Q, ?_, hQ⟩
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ; exact hg0 hQ
  have := natDegree_vecPoly_le h
  rw [hQ, natDegree_mul (pv_ne_zero v S hb') hQ0, natDegree_pv v S hb'] at this
  omega

/-! ### The parametrization `T_V` -/

theorem natDegree_vecPoly_lt {n : ℕ} (h : Fin n → ℤ) (hn : 0 < n) :
    (vecPoly h).natDegree < n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact Nat.lt_succ_of_le (natDegree_vecPoly_le h)

theorem coeff_vecPoly_of_le {n : ℕ} (h : Fin n → ℤ) (k : ℕ) (hk : n ≤ k) :
    (vecPoly h).coeff k = 0 := by
  simp only [vecPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  refine Finset.sum_eq_zero fun j _ => ?_
  have : k ≠ j := by have := j.2; omega
  simp [this]

/-- The coefficient vector `u ↦ (P_S · U)` (as a vector of length `d + 1`). -/
noncomputable def Tvec (v : ι → ℤ × ℤ) (S : Finset ι) (n d : ℕ) :
    (Fin n → ℤ) →+ (Fin (d + 1) → ℤ) where
  toFun u i := (pv v S * vecPoly u).coeff i
  map_zero' := by ext i; simp [vecPoly]
  map_add' u u' := by
    ext i
    simp only [vecPoly, Pi.add_apply, C_add, add_mul, Finset.sum_add_distrib, mul_add, coeff_add]

section Iso

variable (v : ι → ℤ × ℤ) (S : Finset ι) {d : ℕ}

theorem coeff_pv_mul_vecPoly_of_ge (hb : ∀ s ∈ S, (v s).2 ≠ 0) (hd : S.card ≤ d)
    (u : Fin (d + 1 - S.card) → ℤ) (k : ℕ) (hk : d + 1 ≤ k) :
    (pv v S * vecPoly u).coeff k = 0 := by
  have hn : 0 < d + 1 - S.card := by omega
  by_cases hu : vecPoly u = 0
  · simp [hu]
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_mul (pv_ne_zero v S hb) hu, natDegree_pv v S hb]
  have := natDegree_vecPoly_lt u hn
  omega

/-- `P_S · U` is the polynomial of the coefficient vector `T u`. -/
theorem pv_mul_eq_vecPoly (hb : ∀ s ∈ S, (v s).2 ≠ 0) (hd : S.card ≤ d)
    (u : Fin (d + 1 - S.card) → ℤ) :
    pv v S * vecPoly u = vecPoly (Tvec v S (d + 1 - S.card) d u) := by
  ext k
  by_cases hk : k < d + 1
  · rw [show k = ((⟨k, hk⟩ : Fin (d + 1)) : ℕ) from rfl, coeff_vecPoly]; rfl
  · rw [coeff_vecPoly_of_le _ _ (by omega), coeff_pv_mul_vecPoly_of_ge v S hb hd u k (by omega)]

theorem Tvec_injective (hb : ∀ s ∈ S, (v s).2 ≠ 0) (hd : S.card ≤ d) :
    Function.Injective (Tvec v S (d + 1 - S.card) d) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h1 := pv_mul_eq_vecPoly v S hb hd u
  rw [hu] at h1
  have h2 : vecPoly (0 : Fin (d + 1) → ℤ) = 0 := by simp [vecPoly]
  rw [h2] at h1
  have h3 := (mul_eq_zero.1 h1).resolve_left (pv_ne_zero v S hb)
  ext j
  have := coeff_vecPoly u j
  rw [h3] at this
  simpa using this.symm

/-- **The kernel is the image of `T`** (PDF p. 31). -/
theorem vanish_iff_mem_range (hg : ∀ s ∈ S, Int.gcd (v s).1 (v s).2 = 1)
    (hb : ∀ s ∈ S, 0 < (v s).2)
    (hnc : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (v s).1 * (v t).2 ≠ (v s).2 * (v t).1)
    (hd : S.card ≤ d) (h : Fin (d + 1) → ℤ) :
    (∀ s ∈ S, homEval h (v s) = 0) ↔ ∃ u, Tvec v S (d + 1 - S.card) d u = h := by
  have hb' : ∀ s ∈ S, (v s).2 ≠ 0 := fun s hs => (hb s hs).ne'
  constructor
  · intro hz
    obtain ⟨Q, hQd, hQ⟩ := exists_poly_of_vanish v S hg hb hnc hd h hz
    refine ⟨fun j => Q.coeff j, ?_⟩
    have hQe : vecPoly (fun j : Fin (d + 1 - S.card) => Q.coeff j) = Q := by
      ext k
      by_cases hk : k < d + 1 - S.card
      · rw [show k = ((⟨k, hk⟩ : Fin (d + 1 - S.card)) : ℕ) from rfl, coeff_vecPoly]
      · rw [coeff_vecPoly_of_le _ _ (by omega)]
        exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    have := pv_mul_eq_vecPoly v S hb' hd (fun j : Fin (d + 1 - S.card) => Q.coeff j)
    rw [hQe, ← hQ] at this
    ext i
    have h2 := congrArg (fun p => p.coeff i) this
    simp only [coeff_vecPoly] at h2
    exact h2.symm
  · rintro ⟨u, rfl⟩
    refine homEval_of_mul v S hb' _ (vecPoly u) ?_
    rw [← pv_mul_eq_vecPoly v S hb' hd u]

theorem abs_Tvec_le (hd : S.card ≤ d)
    (u : Fin (d + 1 - S.card) → ℤ) (M : ℤ) (hu : ∀ j, |u j| ≤ M) (i : Fin (d + 1)) :
    |Tvec v S (d + 1 - S.card) d u i| ≤ (∏ s ∈ S, (|(v s).1| + |(v s).2|)) * M := by
  have hM : 0 ≤ M := by
    have hn : 0 < d + 1 - S.card := by omega
    exact (abs_nonneg _).trans (hu ⟨0, hn⟩)
  refine abs_coeff_pv_mul_le v S (vecPoly u) M ?_ i
  intro k
  by_cases hk : k < d + 1 - S.card
  · rw [show k = ((⟨k, hk⟩ : Fin (d + 1 - S.card)) : ℕ) from rfl, coeff_vecPoly]; exact hu _
  · rw [coeff_vecPoly_of_le _ _ (by omega)]; simpa using hM

theorem abs_le_of_Tvec_le (hb : ∀ s ∈ S, 0 < (v s).2) (hv : ∀ s ∈ S, 3 * (v s).2 ≤ (v s).1)
    (hd : S.card ≤ d) (u : Fin (d + 1 - S.card) → ℤ) (a : ℝ)
    (hu : ∀ i, |((Tvec v S (d + 1 - S.card) d u i : ℤ) : ℝ)| ≤ a) (j : Fin (d + 1 - S.card)) :
    |(u j : ℝ)| ≤ a * ∏ s ∈ S, (3 / (2 * ((v s).1 : ℝ))) := by
  have hb' : ∀ s ∈ S, (v s).2 ≠ 0 := fun s hs => (hb s hs).ne'
  have ha : 0 ≤ a := (abs_nonneg _).trans (hu 0)
  have := abs_coeff_le_of_mul v S hb hv (vecPoly u) a (by
    intro k
    by_cases hk : k < d + 1
    · rw [pv_mul_eq_vecPoly v S hb' hd u, show k = ((⟨k, hk⟩ : Fin (d + 1)) : ℕ) from rfl,
        coeff_vecPoly]
      exact hu _
    · rw [coeff_pv_mul_vecPoly_of_ge v S hb' hd u k (by omega)]; simpa using ha) j
  rwa [coeff_vecPoly] at this

theorem homEval_one {n : ℕ} (h : Fin (n + 1) → ℤ) (a : ℤ) :
    homEval h (a, 1) = ∑ i, h i * a ^ (i : ℕ) := by
  simp [homEval]

theorem eval_vecPoly {n : ℕ} (h : Fin n → ℤ) (a : ℤ) :
    (vecPoly h).eval a = ∑ i, h i * a ^ (i : ℕ) := by
  simp [vecPoly, eval_finsetSum]

theorem eval_pv (a : ℤ) : (pv v S).eval a = ∏ s ∈ S, ((v s).2 * a - (v s).1) := by
  simp [pv, linForm, eval_prod]

/-- `∑ᵢ (T u)ᵢ aⁱ = P_S(a) · ∑ⱼ uⱼ aʲ`. -/
theorem sum_Tvec (hb : ∀ s ∈ S, (v s).2 ≠ 0) (hd : S.card ≤ d)
    (u : Fin (d + 1 - S.card) → ℤ) (a : ℤ) :
    ∑ i, Tvec v S (d + 1 - S.card) d u i * a ^ (i : ℕ) =
      (∏ s ∈ S, ((v s).2 * a - (v s).1)) * ∑ j, u j * a ^ (j : ℕ) := by
  rw [← eval_pv, ← eval_vecPoly u, ← eval_vecPoly, ← pv_mul_eq_vecPoly v S hb hd u, eval_mul]

end Iso

end IntegerFactorization.FiberKernel
