module

public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Presheaf
public import IntegerFactorization.Lattice.GSProj

@[expose] public section

/-!
# Gram determinants, integrality and the integral Gram–Schmidt recurrence (part 2)

* `dd_eq_det`: `dd b l` is the determinant of the Gram matrix of `b 0, …, b (l-1)`.
* For integer vectors, `dd b l • proj b l x` is an integer vector (Cramer's rule), hence
  `U b l x y ∈ ℤ`.
* `Uz`, `dz`: the computable integer recurrence; `Uz_eq`: it computes `U` and `dd`.
-/

namespace IntegerFactorization.LLL

open InnerProductSpace Finset Submodule Matrix

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y
local notation "gs" => gramSchmidt ℝ

section Det

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lower unitriangular coefficient matrix `b = T b*` on the first `l` vectors. -/
noncomputable def triMat (b : ℕ → E) (l : ℕ) : Matrix (Fin l) (Fin l) ℝ := Matrix.of fun i k =>
  if (k : ℕ) < i then gsMu b i k else if k = i then 1 else 0

theorem triMat_apply (b : ℕ → E) (l : ℕ) (i k : Fin l) :
    triMat b l i k = if (k : ℕ) < i then gsMu b i k else if k = i then 1 else 0 := rfl

theorem triMat_decomp (b : ℕ → E) (l : ℕ) (i : Fin l) :
    b i = ∑ k : Fin l, triMat b l i k • gs b k := by
  rw [gs_decomp b (i : ℕ)]
  have hf : ∀ k : Fin l, triMat b l i k • gs b k =
      (fun k : ℕ => if k < i then gsMu b i k • gs b k else if k = i then gs b k else 0) k := by
    intro k
    simp only [triMat_apply]
    split_ifs with h1 h2 h3 h3 <;> first | rfl | simp_all
    exact absurd (Fin.ext h3) h2
  rw [Fintype.sum_congr _ _ hf, Fin.sum_univ_eq_sum_range
    (fun k : ℕ => if k < i then gsMu b i k • gs b k else if k = i then gs b k else 0)]
  have hil : (i : ℕ) + 1 ≤ l := i.2
  rw [← Finset.sum_range_add_sum_Ico _ hil, Finset.sum_range_succ]
  rw [Finset.sum_eq_zero (s := Ico _ l) (fun k hk => by
    rw [Finset.mem_Ico] at hk; rw [ite_eq_right (by omega), ite_eq_right (by omega)])]
  rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, add_zero, add_comm]
  congr 1
  rw [show (Iio (i : ℕ)) = range i by ext; simp]
  exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_left (Finset.mem_range.1 hk)]

theorem gram_eq_tri (b : ℕ → E) (l : ℕ) :
    gram ℝ (fun i : Fin l => b i) =
      triMat b l * diagonal (fun k : Fin l => ‖gs b k‖ ^ 2) * (triMat b l)ᵀ := by
  ext i i'
  rw [gram_apply, triMat_decomp b l i, triMat_decomp b l i', Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_smul_left, inner_sum]
  rw [Finset.sum_eq_single k]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq]; simp; ring
  · intro k' _ hk'
    rw [inner_smul_right, gramSchmidt_orthogonal ℝ b
      (fun h => hk' (Fin.ext h).symm), mul_zero]
  · simp

theorem triMat_det (b : ℕ → E) (l : ℕ) : (triMat b l).det = 1 := by
  rw [det_of_isLowerTriangular]
  · exact Finset.prod_eq_one fun i _ => by simp [triMat_apply]
  · intro i k hik
    simp only [triMat_apply]
    have : ¬ (k : ℕ) < i := by
      have : i < k := hik; rw [Fin.lt_def] at this; omega
    rw [ite_eq_right this, ite_eq_right (by intro h; subst h; exact lt_irrefl _ hik)]

/-- `dd` is the Gram determinant. -/
theorem dd_eq_det (b : ℕ → E) (l : ℕ) : dd b l = (gram ℝ (fun i : Fin l => b i)).det := by
  rw [gram_eq_tri, det_mul, det_mul, det_transpose, triMat_det, det_diagonal, dd,
    ← Fin.prod_univ_eq_prod_range (fun k => ‖gs b k‖ ^ 2)]
  ring

end Det

/-! ### Integer vectors -/

variable {m : ℕ}

/-- The real vector of an integer vector. -/
def toE (x : Fin m → ℤ) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun s => (x s : ℝ))

/-- Integer dot product. -/
def ipz (x y : Fin m → ℤ) : ℤ := ∑ s, x s * y s

theorem inner_toE (x y : Fin m → ℤ) : ⟪toE x, toE y⟫ = (ipz x y : ℝ) := by
  simp [toE, ipz, PiLp.inner_apply, mul_comm]

theorem toE_sub (x y : Fin m → ℤ) : toE (x - y) = toE x - toE y := by
  ext s; simp [toE]

theorem toE_smul (c : ℤ) (x : Fin m → ℤ) : toE (c • x) = (c : ℝ) • toE x := by
  ext s; simp [toE]

theorem toE_sum {ι : Type*} (s : Finset ι) (f : ι → Fin m → ℤ) :
    toE (∑ i ∈ s, f i) = ∑ i ∈ s, toE (f i) := by
  ext t; simp [toE]

/-- Integer Gram matrix. -/
def gramZ (bz : ℕ → Fin m → ℤ) (l : ℕ) : Matrix (Fin l) (Fin l) ℤ := fun i k => ipz (bz i) (bz k)

theorem gram_toE (bz : ℕ → Fin m → ℤ) (l : ℕ) :
    gram ℝ (fun i : Fin l => toE (bz i)) = (gramZ bz l).map (Int.cast : ℤ → ℝ) := by
  ext i k; simp [gram_apply, gramZ, inner_toE]

theorem dd_int (bz : ℕ → Fin m → ℤ) (l : ℕ) :
    dd (fun i => toE (bz i)) l = ((gramZ bz l).det : ℝ) := by
  rw [dd_eq_det, gram_toE, ← Int.cast_det]

/-- Cramer: `dd • proj x` is an integer vector. -/
theorem dd_smul_proj_int (bz : ℕ → Fin m → ℤ) (l : ℕ) (x : Fin m → ℤ) :
    ∃ w : Fin m → ℤ, dd (fun i => toE (bz i)) l • proj (fun i => toE (bz i)) l (toE x) = toE w := by
  set b : ℕ → EuclideanSpace ℝ (Fin m) := fun i => toE (bz i)
  set Gz := gramZ bz l
  set G : Matrix (Fin l) (Fin l) ℝ := Gz.map (Int.cast : ℤ → ℝ)
  have hdd : dd b l = (Gz.det : ℝ) := dd_int bz l
  by_cases h0 : Gz.det = 0
  · refine ⟨0, ?_⟩; rw [hdd, h0]; ext s; simp [toE]
  have hG : G.det = (Gz.det : ℝ) := (Int.cast_det Gz).symm
  have hG0 : G.det ≠ 0 := by rw [hG]; exact_mod_cast h0
  set vz : Fin l → ℤ := fun i => ipz (bz i) x
  set v : Fin l → ℝ := fun i => (vz i : ℝ)
  set c : Fin l → ℝ := G⁻¹ *ᵥ v
  have hproj : proj b l (toE x) = toE x - ∑ i : Fin l, c i • b i := by
    apply proj_eq_of
    · rw [mem_K_orth_iff]
      intro i hi
      rw [inner_sub_right, inner_sum]
      have hGc : G *ᵥ c = v := by
        simp only [c, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hG0), one_mulVec]
      have := congrFun hGc ⟨i, hi⟩
      simp only [mulVec, dotProduct, G, map_apply, Gz, gramZ, v, vz] at this
      simp only [inner_smul_right, b, inner_toE]
      rw [← this]; simp [mul_comm]
    · simp only [sub_sub_cancel]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem_K i.2)
  -- `det G • G⁻¹ = adj G`
  have hadj : (G.det : ℝ) • G⁻¹ = G.adjugate := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hG0, one_smul]
  have hadjz : G.adjugate = (Gz.adjugate).map (Int.cast : ℤ → ℝ) := by
    have := RingHom.map_adjugate (Int.castRingHom ℝ) Gz
    simpa [G] using this.symm
  refine ⟨Gz.det • x - ∑ i : Fin l, (Gz.adjugate *ᵥ vz) i • bz i, ?_⟩
  rw [hproj, hdd, smul_sub, Finset.smul_sum, toE_sub, toE_smul, toE_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul, toE_smul]
  congr 1
  have : (Gz.det : ℝ) * c i = (G.adjugate *ᵥ v) i := by
    rw [← hG, ← hadj]; simp [c, smul_mulVec]
  rw [this, hadjz]
  simp [mulVec, dotProduct, v]

/-- `U` takes integer values on integer vectors. -/
theorem U_int (bz : ℕ → Fin m → ℤ) (l : ℕ) (x y : Fin m → ℤ) :
    ∃ k : ℤ, U (fun i => toE (bz i)) l (toE x) (toE y) = k := by
  obtain ⟨w, hw⟩ := dd_smul_proj_int bz l x
  refine ⟨ipz w y, ?_⟩
  rw [U, ← inner_proj_left, ← real_inner_smul_left, hw, inner_toE]

/-! ### The computable recurrence -/

/-- Integral Gram–Schmidt: `Uz bz l x y = U_l(x, y)`. -/
def Uz (bz : ℕ → Fin m → ℤ) : ℕ → (Fin m → ℤ) → (Fin m → ℤ) → ℤ
  | 0, x, y => ipz x y
  | l + 1, x, y =>
      (Uz bz l (bz l) (bz l) * Uz bz l x y - Uz bz l x (bz l) * Uz bz l y (bz l)) /
        (match l with
          | 0 => 1
          | l' + 1 => Uz bz l' (bz l') (bz l'))

/-- `dz bz l = d_l`. -/
def dz (bz : ℕ → Fin m → ℤ) : ℕ → ℤ
  | 0 => 1
  | l + 1 => Uz bz l (bz l) (bz l)

theorem Uz_succ (bz : ℕ → Fin m → ℤ) (l : ℕ) (x y : Fin m → ℤ) :
    Uz bz (l + 1) x y =
      (dz bz (l + 1) * Uz bz l x y - Uz bz l x (bz l) * Uz bz l y (bz l)) / dz bz l := by
  cases l <;> rfl

/-- The integer recurrence computes `U` and `dd`. -/
theorem Uz_eq (bz : ℕ → Fin m → ℤ) (l : ℕ) :
    (dz bz l : ℝ) = dd (fun i => toE (bz i)) l ∧
    ∀ x y, (Uz bz l x y : ℝ) = U (fun i => toE (bz i)) l (toE x) (toE y) := by
  set b : ℕ → EuclideanSpace ℝ (Fin m) := fun i => toE (bz i)
  induction l with
  | zero =>
    refine ⟨by simp [dz, dd_zero], fun x y => ?_⟩
    simp [Uz, U, dd_zero, proj_zero_index, inner_toE]
  | succ l ih =>
    obtain ⟨hd, hU⟩ := ih
    have hd' : (dz bz (l + 1) : ℝ) = dd b (l + 1) := by
      rw [dz, hU, ← U_self]
    refine ⟨hd', fun x y => ?_⟩
    obtain ⟨k, hk⟩ := U_int bz (l + 1) x y
    have hnum : (dz bz (l + 1) * Uz bz l x y - Uz bz l x (bz l) * Uz bz l y (bz l) : ℤ) =
        dz bz l * k := by
      have := U_succ b l (toE x) (toE y)
      rw [U_self, hk] at this
      have h2 : ((dz bz (l + 1) * Uz bz l x y - Uz bz l x (bz l) * Uz bz l y (bz l) : ℤ) : ℝ) =
          ((dz bz l * k : ℤ) : ℝ) := by
        push_cast; rw [hd', hU, hU, hU, hd]; exact this.symm
      exact_mod_cast h2
    rw [Uz_succ, hnum, hk]
    by_cases h0 : dz bz l = 0
    · have : dd b (l + 1) = 0 := by rw [dd_succ, ← hd, h0]; simp
      rw [h0]; simp only [zero_mul, Int.ediv_zero, Int.cast_zero]
      rw [← hk, U, this, zero_mul]
    · rw [Int.mul_ediv_cancel_left _ h0]

end IntegerFactorization.LLL
