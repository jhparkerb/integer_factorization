import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import IntegerFactorization.Prop22LLL

/-!
# Gram–Schmidt data via projections (T0.4b, part 1)

For a family `b : ℕ → E` (only the first `n` entries matter), `K b l` is the span of
`b 0, …, b (l-1)` and `proj b l x` is the projection of `x` onto `(K b l)ᗮ`. Then
`gramSchmidt ℝ b l = proj b l (b l)`, and

* `dd b l = ∏_{i<l} ‖b*ᵢ‖²` (the `l`-th Gram determinant),
* `U b l x y = dd b l * ⟪proj b l x, proj b l y⟫`

satisfy the fraction-free recurrence
`dd b l * U b (l+1) x y = U b l (b l) (b l) * U b l x y - U b l x (b l) * U b l y (b l)`.
These are the quantities computed by the integral LLL algorithm.
-/

namespace IntegerFactorization.LLL

open InnerProductSpace Finset Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y
local notation "gs" => gramSchmidt ℝ

/-- Span of the first `l` vectors. -/
noncomputable def K (b : ℕ → E) (l : ℕ) : Submodule ℝ E := span ℝ (b '' Set.Iio l)

instance (b : ℕ → E) (l : ℕ) : FiniteDimensional ℝ (K b l) :=
  FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio l).image b)

/-- Projection onto the orthogonal complement of `K b l`. -/
noncomputable def proj (b : ℕ → E) (l : ℕ) (x : E) : E := x - (K b l).starProjection x

theorem mem_K {b : ℕ → E} {l i : ℕ} (h : i < l) : b i ∈ K b l :=
  subset_span ⟨i, h, rfl⟩

theorem K_mono (b : ℕ → E) {l l' : ℕ} (h : l ≤ l') : K b l ≤ K b l' :=
  span_mono (Set.image_mono (Set.Iio_subset_Iio h))

theorem mem_K_orth_iff {b : ℕ → E} {l : ℕ} {z : E} :
    z ∈ (K b l)ᗮ ↔ ∀ i < l, ⟪b i, z⟫ = 0 := by
  constructor
  · intro hz i hi; exact (mem_orthogonal _ _).1 hz _ (mem_K hi)
  · intro h
    rw [mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨i, hi, rfl⟩ := hx; exact h i hi
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]

theorem proj_mem_orth (b : ℕ → E) (l : ℕ) (x : E) : proj b l x ∈ (K b l)ᗮ :=
  sub_starProjection_mem_orthogonal x

theorem sub_proj_mem (b : ℕ → E) (l : ℕ) (x : E) : x - proj b l x ∈ K b l := by
  simp [proj]

/-- Characterization of `proj`. -/
theorem proj_eq_of {b : ℕ → E} {l : ℕ} {x z : E} (hz : z ∈ (K b l)ᗮ) (hxz : x - z ∈ K b l) :
    proj b l x = z := by
  have : (K b l).starProjection x = x - z :=
    eq_starProjection_of_mem_orthogonal hxz (by simpa using hz)
  simp [proj, this]

theorem inner_proj_left (b : ℕ → E) (l : ℕ) (x y : E) : ⟪proj b l x, y⟫ =
    ⟪proj b l x, proj b l y⟫ := by
  have h1 : ⟪proj b l x, y - proj b l y⟫ = 0 := by
    rw [real_inner_comm]; exact (mem_orthogonal _ _).1 (proj_mem_orth b l x) _ (sub_proj_mem b l y)
  rw [inner_sub_right, sub_eq_zero] at h1; exact h1

theorem inner_proj_comm (b : ℕ → E) (l : ℕ) (x y : E) : ⟪proj b l x, y⟫ = ⟪x, proj b l y⟫ := by
  rw [inner_proj_left, real_inner_comm (proj b l y) x, inner_proj_left b l y x, real_inner_comm]

theorem proj_add (b : ℕ → E) (l : ℕ) (x y : E) : proj b l (x + y) = proj b l x + proj b l y := by
  simp [proj, map_add]; abel

theorem proj_smul (b : ℕ → E) (l : ℕ) (c : ℝ) (x : E) : proj b l (c • x) = c • proj b l x := by
  simp [proj, map_smul, smul_sub]

theorem proj_sub (b : ℕ → E) (l : ℕ) (x y : E) : proj b l (x - y) = proj b l x - proj b l y := by
  simp [proj, map_sub]; abel

theorem proj_of_mem {b : ℕ → E} {l : ℕ} {x : E} (hx : x ∈ K b l) : proj b l x = 0 :=
  proj_eq_of (zero_mem _) (by simpa using hx)

theorem proj_zero_index (b : ℕ → E) (x : E) : proj b 0 x = x :=
  proj_eq_of (by rw [mem_K_orth_iff]; intro i hi; omega) (by simp)

/-- `K` only depends on the first `l` vectors. -/
theorem K_congr {b b' : ℕ → E} {l : ℕ} (h : ∀ i < l, b i = b' i) : K b l = K b' l := by
  unfold K; congr 1; ext x; constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, (h i hi).symm⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, h i hi⟩

theorem proj_congr {b b' : ℕ → E} {l : ℕ} (h : K b l = K b' l) (x : E) :
    proj b l x = proj b' l x := by
  apply proj_eq_of
  · rw [h]; exact proj_mem_orth _ _ _
  · rw [h]; exact sub_proj_mem _ _ _

/-- Mathlib's Gram–Schmidt vector is the projection of `b l`. -/
theorem gs_eq_proj (b : ℕ → E) (l : ℕ) : gramSchmidt ℝ b l = proj b l (b l) := by
  symm
  apply proj_eq_of
  · rw [mem_K_orth_iff]
    intro i hi
    have hmem : b i ∈ span ℝ (gramSchmidt ℝ b '' Set.Iio l) := by
      rw [span_gramSchmidt_Iio]; exact subset_span ⟨i, hi, rfl⟩
    rw [real_inner_comm]
    refine (mem_orthogonal' _ _).1 ?_ _ hmem
    rw [mem_orthogonal']
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      exact gramSchmidt_orthogonal ℝ b (ne_of_gt hk)
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]
  · have : b l - gramSchmidt ℝ b l = ∑ i ∈ Iio l, gsMu b l i • gramSchmidt ℝ b i := by
      rw [gs_decomp b l]; abel
    rw [this]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
    have : gramSchmidt ℝ b i ∈ span ℝ (gramSchmidt ℝ b '' Set.Iio l) :=
      subset_span ⟨i, by simpa using hi, rfl⟩
    rwa [span_gramSchmidt_Iio] at this


theorem gs_mem_orth (b : ℕ → E) (l : ℕ) : gs b l ∈ (K b l)ᗮ := by
  rw [gs_eq_proj]; exact proj_mem_orth _ _ _

theorem gs_mem_K (b : ℕ → E) (l : ℕ) : gs b l ∈ K b (l + 1) := by
  have h1 : b l - gs b l ∈ K b (l + 1) := by
    rw [gs_eq_proj]; exact K_mono b (Nat.le_succ l) (sub_proj_mem b l _)
  have h2 : b l ∈ K b (l + 1) := mem_K (Nat.lt_succ_self l)
  simpa using Submodule.sub_mem _ h2 h1

theorem inner_gs_proj (b : ℕ → E) (l : ℕ) (x : E) : ⟪gs b l, proj b l x⟫ = ⟪gs b l, x⟫ := by
  rw [gs_eq_proj, inner_proj_left b l (b l) x]

/-- One step of the projection recurrence. -/
theorem proj_succ (b : ℕ → E) (l : ℕ) (x : E) :
    proj b (l + 1) x = proj b l x - (⟪gs b l, x⟫ / ‖gs b l‖ ^ 2) • gs b l := by
  apply proj_eq_of
  · rw [mem_K_orth_iff]
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [inner_sub_right, inner_smul_right,
        (mem_K_orth_iff.1 (proj_mem_orth b l x)) i hi,
        (mem_K_orth_iff.1 (gs_mem_orth b l)) i hi]; simp
    · rw [inner_sub_right, inner_smul_right, real_inner_comm, inner_proj_comm, ← gs_eq_proj]
      rw [show ⟪b i, gs b i⟫ = ‖gs b i‖ ^ 2 by rw [real_inner_comm]; exact inner_gs_self b i]
      rw [real_inner_comm x]
      by_cases h0 : gs b i = 0
      · simp [h0]
      · have : ‖gs b i‖ ≠ 0 := norm_ne_zero_iff.2 h0
        field_simp; ring
  · have : x - (proj b l x - (⟪gs b l, x⟫ / ‖gs b l‖ ^ 2) • gs b l) =
        (x - proj b l x) + (⟪gs b l, x⟫ / ‖gs b l‖ ^ 2) • gs b l := by abel
    rw [this]
    exact Submodule.add_mem _ (K_mono b (Nat.le_succ l) (sub_proj_mem b l x))
      (Submodule.smul_mem _ _ (gs_mem_K b l))

/-! ### Gram determinants and the fraction-free quantities -/

/-- `dd b l = ∏_{i<l} ‖b*ᵢ‖²`. -/
noncomputable def dd (b : ℕ → E) (l : ℕ) : ℝ := ∏ i ∈ range l, ‖gs b i‖ ^ 2

/-- `U b l x y = dd b l ⟪proj x, proj y⟫`. -/
noncomputable def U (b : ℕ → E) (l : ℕ) (x y : E) : ℝ := dd b l * ⟪proj b l x, proj b l y⟫

theorem dd_zero (b : ℕ → E) : dd b 0 = 1 := by simp [dd]

theorem dd_succ (b : ℕ → E) (l : ℕ) : dd b (l + 1) = dd b l * ‖gs b l‖ ^ 2 := by
  simp [dd, prod_range_succ]

theorem dd_nonneg (b : ℕ → E) (l : ℕ) : 0 ≤ dd b l := prod_nonneg fun _ _ => by positivity

theorem U_self (b : ℕ → E) (l : ℕ) : U b l (b l) (b l) = dd b (l + 1) := by
  rw [U, dd_succ, ← gs_eq_proj, real_inner_self_eq_norm_sq]

theorem U_gs (b : ℕ → E) (l : ℕ) (x : E) : U b l x (b l) = dd b l * ⟪gs b l, x⟫ := by
  rw [U, ← inner_proj_left, inner_proj_comm, ← gs_eq_proj, real_inner_comm]

theorem U_comm (b : ℕ → E) (l : ℕ) (x y : E) : U b l x y = U b l y x := by
  rw [U, U, real_inner_comm]

/-- The fraction-free recurrence. -/
theorem U_succ (b : ℕ → E) (l : ℕ) (x y : E) :
    dd b l * U b (l + 1) x y =
      U b l (b l) (b l) * U b l x y - U b l x (b l) * U b l y (b l) := by
  rw [U_self, U_gs, U_gs, U, U, dd_succ, proj_succ, proj_succ]
  have hxg : ⟪proj b l x, gs b l⟫ = ⟪gs b l, x⟫ := by rw [real_inner_comm, inner_gs_proj]
  have hyg : ⟪gs b l, proj b l y⟫ = ⟪gs b l, y⟫ := inner_gs_proj b l y
  set g := gs b l
  by_cases h0 : g = 0
  · simp [h0]
  · have hn : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 h0
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, real_inner_self_eq_norm_sq, hxg, hyg]
    field_simp
    ring

/-- `μ_{ji} = U_i(b_j, b_i) / d_{i+1}` (when `d_i ≠ 0`). -/
theorem gsMu_eq (b : ℕ → E) (j i : ℕ) (hd : dd b i ≠ 0) :
    gsMu b j i = U b i (b j) (b i) / dd b (i + 1) := by
  rw [U_gs, dd_succ, gsMu]
  by_cases h0 : ‖gs b i‖ = 0
  · simp [h0]
  · field_simp

end IntegerFactorization.LLL
