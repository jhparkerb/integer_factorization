module

public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Data.Nat.Size
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Interval.Finset.Box
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Presheaf
public import IntegerFactorization.Prop22LLL
public import IntegerFactorization.Lattice.LLLTerm

@[expose] public section

/-!
# Proposition 2.2(1), its sublattice variant, and 2.2(2) — parallelepipeds and coset box counts

PDF pp. 8–9, proof pp. 49–50; items P2.2(1), P2.2(2).
-/

namespace IntegerFactorization

open Finset

variable {n : ℕ}

/-- `polyForm` as a `ℤ`-linear map. -/
noncomputable def polyFormLin (N m : ℤ) : (Fin n → ℤ) →ₗ[ℤ] ZMod N.toNat :=
  AddMonoidHom.toIntLinearMap
    { toFun := polyForm N m
      map_zero' := by simp [polyForm]
      map_add' := by intro x y; simp [polyForm, Finset.sum_add_distrib, add_mul] }

theorem polyFormLin_apply (N m : ℤ) (h : Fin n → ℤ) : polyFormLin N m h = polyForm N m h := rfl

theorem mem_ker_polyFormLin (N m : ℤ) (hN : 0 < N) (h : Fin n → ℤ) :
    h ∈ LinearMap.ker (polyFormLin N m) ↔ InLambda N m h := by
  rw [LinearMap.mem_ker, polyFormLin_apply, InLambda, polyForm, ← Int.cast_sum,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Int.toNat_of_nonneg hN.le]

/-- **P2.2(1)**, determinant part: a `ℤ`-basis of `Λₙ` has `|det| = N`. -/
theorem lambda_det (N m : ℤ) (hN : 0 < N) (hn : 0 < n) (B : Fin n → Fin n → ℤ)
    (hmem : ∀ i, InLambda N m (B i))
    (hspan : ∀ h : Fin n → ℤ, InLambda N m h → ∃ c : Fin n → ℤ, ∀ s, h s = ∑ i, c i * B i s)
    (hind : LinearIndependent ℤ B) : |(Matrix.of B).det| = N := by
  set Λ := LinearMap.ker (polyFormLin (n := n) N m)
  let v : Fin n → Λ := fun i => ⟨B i, (mem_ker_polyFormLin N m hN _).2 (hmem i)⟩
  have hv : LinearIndependent ℤ v := LinearIndependent.of_comp Λ.subtype hind
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    rintro ⟨x, hx⟩ -
    obtain ⟨c, hc⟩ := hspan x ((mem_ker_polyFormLin N m hN _).1 hx)
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, ?_⟩
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, v]
    funext s; rw [hc s]; simp [Finset.sum_apply]
  let bN := Module.Basis.mk hv hsp
  have h1 := Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin n)) Λ bN
  have hcomp : ((↑) ∘ bN : Fin n → Fin n → ℤ) = B := by
    funext i; simp [bN, v]
  rw [hcomp, Pi.basisFun_det_apply] at h1
  have hq : Nat.card ((Fin n → ℤ) ⧸ Λ) = N.toNat := by
    rw [Nat.card_congr ((polyFormLin N m).quotKerEquivOfSurjective
      (polyForm_surjective N m hn)).toEquiv, Nat.card_zmod]
  rw [hq] at h1
  rw [Int.abs_eq_natAbs, h1, Int.toNat_of_nonneg hN.le]

/-- **P2.2(1), sublattice variant**, sup-norm bound for a sublattice `S ⊇ q₁ Λₙ` with `(3/4)`-LLL
basis `B`:
`sup_{z ∈ P} ‖z‖_∞ ≤ n 2^{(n+1)/2} q₁ G` (PDF p. 31). -/
theorem lll_tile_sup_le_of_scaled_lambda_sub (N G m : ℤ) (q1 : ℕ) (hq1 : 0 < q1) (hn : 2 ≤ n)
    (hG : 1 ≤ G)
    (hdualΛ : ∀ y : Fin n → ℝ, InDual N m y → y ≠ 0 → ∃ s, 1 / (4 * (G : ℝ)) ≤ |y s|)
    (S : (Fin n → ℤ) → Prop) (hsub : ∀ h, InLambda N m h → S fun s => (q1 : ℤ) * h s)
    (B : Fin n → Fin n → ℤ)
    (hspan : ∀ h : Fin n → ℤ, S h → ∃ c : Fin n → ℤ, ∀ s, h s = ∑ i, c i * B i s)
    (hli : LinearIndependent ℝ (fun i => (WithLp.toLp 2 (fun s => (B i s : ℝ)) :
      EuclideanSpace ℝ (Fin n))))
    (hLLL : LLLReduced (fun i => (WithLp.toLp 2 (fun s => (B i s : ℝ)) :
      EuclideanSpace ℝ (Fin n)))) :
    ∀ θ : Fin n → ℝ, (∀ j, -(1 / 2) ≤ θ j ∧ θ j < 1 / 2) → ∀ s,
      |∑ j, θ j * (B j s : ℝ)| ≤ n * 2 ^ (((n : ℝ) + 1) / 2) * (q1 * G) := by
  intro θ hθ s
  have hGr : (1 : ℝ) ≤ G := by exact_mod_cast hG
  set K : ℝ := 2 ^ (((n : ℝ) + 1) / 2)
  have hK : K ^ 2 = 2 ^ (n + 1) := by
    simp only [K]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show (((n : ℝ) + 1) / 2 * ((2 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hK0 : 0 < K := by positivity
  have hq1r : (0 : ℝ) < q1 := by exact_mod_cast hq1
  have hrow : ∀ j, |(B j s : ℝ)| ≤ 2 * K * (q1 * G) := by
    intro j
    have h := lll_norm_sq_le_of_scaled_lambda_sub N G m q1 hq1 hn hG hdualΛ S hsub B hspan hli
      hLLL j
    set b : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun s => (B j s : ℝ))
    have hbs : |(B j s : ℝ)| ≤ ‖b‖ := by
      have := PiLp.norm_apply_le b s; simpa [b] using this
    have h2 : ‖b‖ ^ 2 ≤ (2 * K * (q1 * G)) ^ 2 := by
      refine h.trans (le_of_eq ?_)
      rw [show (2 * K * ((q1 : ℝ) * G)) ^ 2 = 4 * K ^ 2 * (q1 * G) ^ 2 by ring, hK]
      have : (2 : ℝ) ^ (n - 1) * 16 = 2 ^ 2 * 2 ^ (n + 1) := by
        rw [← pow_add, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
      linear_combination ((q1 : ℝ) * G) ^ 2 * this
    have : ‖b‖ ≤ 2 * K * (q1 * G) := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
    linarith
  calc |∑ j, θ j * (B j s : ℝ)| ≤ ∑ j, |θ j * (B j s : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, (1 / 2) * (2 * K * (q1 * G)) := by
        apply Finset.sum_le_sum; intro j _
        rw [abs_mul]
        have : |θ j| ≤ 1 / 2 := abs_le.2 ⟨(hθ j).1, (hθ j).2.le⟩
        exact mul_le_mul this (hrow j) (abs_nonneg _) (by norm_num)
    _ = n * K * (q1 * G) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ### Tiling of `ℝⁿ` by translates of the fundamental parallelepiped -/

section Tiles

open MeasureTheory

/-- The matrix whose `j`-th column is the basis vector `B j`. -/
noncomputable def tileMat (B : Fin n → Fin n → ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun s j => (B j s : ℝ)

theorem tileMat_mulVec (B : Fin n → Fin n → ℤ) (θ : Fin n → ℝ) (s : Fin n) :
    (tileMat B).mulVec θ s = ∑ j, θ j * (B j s : ℝ) := by
  first
    | (simp only [tileMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
       exact Finset.sum_congr rfl fun j _ => mul_comm _ _)
    | simp [tileMat, Matrix.mulVec, dotProduct, mul_comm]

theorem det_tileMat (B : Fin n → Fin n → ℤ) :
    (tileMat B).det = (((Matrix.of B).det : ℤ) : ℝ) := by
  have h : tileMat B = ((Matrix.of B).map (Int.cast : ℤ → ℝ)).transpose := by
    ext s j; simp [tileMat]
  rw [h, Matrix.det_transpose]
  first
    | exact (RingHom.map_det (Int.castRingHom ℝ) (Matrix.of B)).symm
    | simpa using (RingHom.map_det (Int.castRingHom ℝ) (Matrix.of B)).symm

theorem tileMat_mulVec_inv (B : Fin n → Fin n → ℤ) (hdet : (tileMat B).det ≠ 0)
    (v : Fin n → ℝ) : (tileMat B).mulVec ((tileMat B)⁻¹.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
    Matrix.one_mulVec]

theorem tileMat_inv_mulVec (B : Fin n → Fin n → ℤ) (hdet : (tileMat B).det ≠ 0)
    (v : Fin n → ℝ) : (tileMat B)⁻¹.mulVec ((tileMat B).mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
    Matrix.one_mulVec]

/-- Integer vectors with nonzero determinant are `ℝ`-independent. -/
theorem real_li_of_det (B : Fin n → Fin n → ℤ) (hdet : (Matrix.of B).det ≠ 0) :
    LinearIndependent ℝ (fun i => (WithLp.toLp 2 (fun s => (B i s : ℝ)) :
      EuclideanSpace ℝ (Fin n))) := by
  have h1 : LinearIndependent ℝ (fun j => (fun s => (B j s : ℝ) : Fin n → ℝ)) :=
    Matrix.linearIndependent_cols_of_det_ne_zero (A := tileMat B)
      (by rw [det_tileMat]; exact_mod_cast hdet)
  first
    | exact LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap h1
    | exact LinearIndependent.of_comp
        (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.toLinearMap h1

/-- A `ℤ`-basis of `Λₙ` is `ℝ`-independent (via `|det| = N`). -/
theorem real_li_of_lattice_basis (N m : ℤ) (hN : 0 < N) (hn : 0 < n) (B : Fin n → Fin n → ℤ)
    (hmem : ∀ i, InLambda N m (B i))
    (hspan : ∀ h : Fin n → ℤ, InLambda N m h → ∃ c : Fin n → ℤ, ∀ s, h s = ∑ i, c i * B i s)
    (hind : LinearIndependent ℤ B) :
    LinearIndependent ℝ (fun i => (WithLp.toLp 2 (fun s => (B i s : ℝ)) :
      EuclideanSpace ℝ (Fin n))) := by
  refine real_li_of_det B ?_
  intro h
  have := lambda_det N m hN hn B hmem hspan hind
  rw [h, abs_zero] at this
  omega

/-- `Λₙ` has rank `n`. -/
theorem finrank_lambda (N m : ℤ) (hN : 0 < N) (hn : 0 < n) :
    Module.finrank ℤ (LinearMap.ker (polyFormLin (n := n) N m)) = n := by
  haveI : NeZero N.toNat := ⟨by omega⟩
  have hfin : Finite ((Fin n → ℤ) ⧸ LinearMap.ker (polyFormLin (n := n) N m)) :=
    Finite.of_equiv (ZMod N.toNat) ((polyFormLin (n := n) N m).quotKerEquivOfSurjective
      (polyForm_surjective N m hn)).symm.toEquiv
  have := (Submodule.finiteQuotient_iff (LinearMap.ker (polyFormLin (n := n) N m))).1 hfin
  rw [this]
  simp

/-- `n` vectors of `Λₙ` generating it are `ℤ`-independent. -/
theorem lattice_basis_ind (N m : ℤ) (hN : 0 < N) (hn : 0 < n) (B : Fin n → Fin n → ℤ)
    (hmem : ∀ i, InLambda N m (B i))
    (hspan : ∀ h : Fin n → ℤ, InLambda N m h → ∃ c : Fin n → ℤ, ∀ s, h s = ∑ i, c i * B i s) :
    LinearIndependent ℤ B := by
  set Λ := LinearMap.ker (polyFormLin (n := n) N m)
  have hrank : Module.finrank ℤ Λ = n := finrank_lambda N m hN hn
  let v : Fin n → Λ := fun i => ⟨B i, (mem_ker_polyFormLin N m hN _).2 (hmem i)⟩
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    rintro ⟨x, hx⟩ -
    obtain ⟨c, hc⟩ := hspan x ((mem_ker_polyFormLin N m hN _).1 hx)
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, ?_⟩
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, v]
    funext s; rw [hc s]; simp [Finset.sum_apply]
  have hv : LinearIndependent ℤ v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hsp (by rw [hrank, Fintype.card_fin])
  exact hv.map' Λ.subtype (Submodule.ker_subtype Λ)

/-- The cube `[-1/2, 1/2)ⁿ`. -/
noncomputable def tileQ (n : ℕ) : Set (Fin n → ℝ) := Set.pi Set.univ fun _ =>
    Set.Ico (-(1 / 2) : ℝ) (1 / 2)

theorem mem_tileQ {θ : Fin n → ℝ} : θ ∈ tileQ n ↔ ∀ j, -(1 / 2 : ℝ) ≤ θ j ∧ θ j < 1 / 2 := by
  first
    | simp only [tileQ, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
    | simp [tileQ, Set.mem_pi]

theorem measurableSet_tileQ : MeasurableSet (tileQ n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem volume_tileQ : volume (tileQ n) = 1 := by
  rw [tileQ, Real.volume_pi_Ico]
  refine Finset.prod_eq_one fun i _ => ?_
  norm_num

/-- The fundamental parallelepiped `P = {Σ θ_j B_j : θ ∈ [-1/2,1/2)ⁿ}`. -/
noncomputable def tileP (B : Fin n → Fin n → ℤ) : Set (Fin n → ℝ) :=
  (Matrix.toLin' (tileMat B)⁻¹) ⁻¹' tileQ n

/-- The tile `c + P`. -/
noncomputable def tileAt (B : Fin n → Fin n → ℤ) (c : Fin n → ℤ) : Set (Fin n → ℝ) :=
  (fun x => (fun s => -(c s : ℝ)) + x) ⁻¹' tileP B

theorem mem_tileAt_iff (B : Fin n → Fin n → ℤ) (hdet : (tileMat B).det ≠ 0)
    (c : Fin n → ℤ) (x : Fin n → ℝ) :
    x ∈ tileAt B c ↔ ∃ θ : Fin n → ℝ, (∀ j, -(1 / 2 : ℝ) ≤ θ j ∧ θ j < 1 / 2) ∧
      ∀ s, x s = (c s : ℝ) + ∑ j, θ j * (B j s : ℝ) := by
  constructor
  · intro hx
    have hx' : (Matrix.toLin' (tileMat B)⁻¹) ((fun s => -(c s : ℝ)) + x) ∈ tileQ n := hx
    rw [Matrix.toLin'_apply] at hx'
    refine ⟨(tileMat B)⁻¹.mulVec ((fun s => -(c s : ℝ)) + x), mem_tileQ.1 hx', fun s => ?_⟩
    have h := congrFun (tileMat_mulVec_inv B hdet ((fun s => -(c s : ℝ)) + x)) s
    rw [tileMat_mulVec] at h
    simp only [Pi.add_apply] at h
    linarith
  · rintro ⟨θ, hθ, hx⟩
    have hv : (fun s => -(c s : ℝ)) + x = (tileMat B).mulVec θ := by
      funext s
      simp only [Pi.add_apply, tileMat_mulVec]
      rw [hx s]; ring
    show (Matrix.toLin' (tileMat B)⁻¹) ((fun s => -(c s : ℝ)) + x) ∈ tileQ n
    rw [Matrix.toLin'_apply, hv, tileMat_inv_mulVec B hdet]
    exact mem_tileQ.2 hθ

theorem measurableSet_tileAt (B : Fin n → Fin n → ℤ) (c : Fin n → ℤ) :
    MeasurableSet (tileAt B c) := by
  have hP : MeasurableSet ((Matrix.toLin' (tileMat B)⁻¹) ⁻¹' tileQ n) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' (tileMat B)⁻¹)).measurable
      measurableSet_tileQ
  exact (measurable_const_add _) hP

theorem volume_tileAt (B : Fin n → Fin n → ℤ) (hdet : (tileMat B).det ≠ 0) (c : Fin n → ℤ) :
    volume (tileAt B c) = ENNReal.ofReal |(tileMat B).det| := by
  have hu : IsUnit (tileMat B).det := isUnit_iff_ne_zero.2 hdet
  have hdet' : LinearMap.det (Matrix.toLin' (tileMat B)⁻¹) ≠ 0 := by
    rw [LinearMap.det_toLin']
    intro h0
    have := Matrix.det_nonsing_inv_mul_det _ hu
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  rw [tileAt, measure_preimage_add, tileP, Measure.addHaar_preimage_linearMap volume hdet',
    volume_tileQ, mul_one, LinearMap.det_toLin',
    inv_eq_of_mul_eq_one_right (Matrix.det_nonsing_inv_mul_det _ hu)]

/-- Every point of the tile `c + P` is within `η` of `c` (sup norm). -/
theorem tileAt_dist (B : Fin n → Fin n → ℤ) (hdet : (tileMat B).det ≠ 0) (η : ℝ)
    (hη : ∀ θ : Fin n → ℝ, (∀ j, -(1 / 2 : ℝ) ≤ θ j ∧ θ j < 1 / 2) → ∀ s,
      |∑ j, θ j * (B j s : ℝ)| ≤ η)
    {c : Fin n → ℤ} {x : Fin n → ℝ} (hx : x ∈ tileAt B c) (s : Fin n) :
    |x s - c s| ≤ η := by
  obtain ⟨θ, hθ, hxθ⟩ := (mem_tileAt_iff B hdet c x).1 hx
  have h := hη θ hθ s
  have e : x s - (c s : ℝ) = ∑ j, θ j * (B j s : ℝ) := by rw [hxθ s]; ring
  rwa [e]

/-- Every real point lies in a tile `c + P` with `c` in the coset. -/
theorem tile_cover (N m rN : ℤ) (hn : 0 < n) (B : Fin n → Fin n → ℤ)
    (hdet : (tileMat B).det ≠ 0) (hmem : ∀ i, InLambda N m (B i)) (x : Fin n → ℝ) :
    ∃ c : Fin n → ℤ, N ∣ ∑ i, c i * m ^ (i : ℕ) - rN ∧ x ∈ tileAt B c := by
  obtain ⟨c0, hc0sum⟩ : ∃ c0 : Fin n → ℤ, ∑ s, c0 s * m ^ (s : ℕ) = rN := by
    refine ⟨fun s => if (s : ℕ) = 0 then rN else 0, ?_⟩
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp
    · intro s _ hs
      have : (s : ℕ) ≠ 0 := fun h => hs (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨θ0, hθ0⟩ : ∃ θ0 : Fin n → ℝ, ∀ s, ∑ j, θ0 j * (B j s : ℝ) = x s - (c0 s : ℝ) := by
    refine ⟨(tileMat B)⁻¹.mulVec (fun s => x s - (c0 s : ℝ)), fun s => ?_⟩
    have h := congrFun (tileMat_mulVec_inv B hdet (fun s => x s - (c0 s : ℝ))) s
    rwa [tileMat_mulVec] at h
  obtain ⟨k, hk⟩ : ∃ k : Fin n → ℤ, ∀ j, (k j : ℝ) ≤ θ0 j + 1 / 2 ∧ θ0 j + 1 / 2 < k j + 1 :=
    ⟨fun j => ⌊θ0 j + 1 / 2⌋, fun j => ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩
  refine ⟨fun s => c0 s + ∑ j, k j * B j s, ?_, ?_⟩
  · show N ∣ ∑ i, (c0 i + ∑ j, k j * B j i) * m ^ (i : ℕ) - rN
    have e : ∑ i, (c0 i + ∑ j, k j * B j i) * m ^ (i : ℕ) - rN
        = ∑ j, k j * ∑ i, B j i * m ^ (i : ℕ) := by
      have h1 : ∑ i, (c0 i + ∑ j, k j * B j i) * m ^ (i : ℕ)
          = ∑ i, c0 i * m ^ (i : ℕ) + ∑ i, ∑ j, k j * B j i * m ^ (i : ℕ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [add_mul, Finset.sum_mul]
      rw [h1, hc0sum, Finset.sum_comm, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [e]
    exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_left (hmem j) _
  · rw [mem_tileAt_iff B hdet]
    refine ⟨fun j => θ0 j - k j, fun j => ?_, fun s => ?_⟩
    · show -(1 / 2 : ℝ) ≤ θ0 j - k j ∧ θ0 j - k j < 1 / 2
      constructor <;> linarith [(hk j).1, (hk j).2]
    · show x s = (((c0 s + ∑ j, k j * B j s : ℤ)) : ℝ) + ∑ j, (θ0 j - k j) * (B j s : ℝ)
      have h1 : ∑ j, (θ0 j - k j) * (B j s : ℝ)
          = ∑ j, θ0 j * (B j s : ℝ) - ∑ j, (k j : ℝ) * (B j s : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have h2 := hθ0 s
      push_cast
      linarith

/-- The tiles `c + P`, `c` in the coset, are pairwise disjoint. -/
theorem tile_unique (N m rN : ℤ) (B : Fin n → Fin n → ℤ) (hdet : (tileMat B).det ≠ 0)
    (hspan : ∀ h : Fin n → ℤ, InLambda N m h → ∃ c : Fin n → ℤ, ∀ s, h s = ∑ i, c i * B i s)
    {c c' : Fin n → ℤ} (hc : N ∣ ∑ i, c i * m ^ (i : ℕ) - rN)
    (hc' : N ∣ ∑ i, c' i * m ^ (i : ℕ) - rN)
    {x : Fin n → ℝ} (hx : x ∈ tileAt B c) (hx' : x ∈ tileAt B c') : c = c' := by
  obtain ⟨θ, hθ, hxθ⟩ := (mem_tileAt_iff B hdet c x).1 hx
  obtain ⟨θ', hθ', hxθ'⟩ := (mem_tileAt_iff B hdet c' x).1 hx'
  have hΛ : InLambda N m (fun s => c' s - c s) := by
    have e : ∑ s, (c' s - c s) * m ^ (s : ℕ)
        = (∑ s, c' s * m ^ (s : ℕ) - rN) - (∑ s, c s * m ^ (s : ℕ) - rN) := by
      simp only [sub_mul, Finset.sum_sub_distrib]; ring
    show N ∣ ∑ s, (c' s - c s) * m ^ (s : ℕ)
    rw [e]; exact dvd_sub hc' hc
  obtain ⟨e, he⟩ := hspan _ hΛ
  have hδ : ∀ s, ∑ j, ((θ j - θ' j) - (e j : ℝ)) * (B j s : ℝ) = 0 := by
    intro s
    have h1 := hxθ s
    have h2 := hxθ' s
    have h3 : (c' s : ℝ) - (c s : ℝ) = ∑ j, (e j : ℝ) * (B j s : ℝ) := by
      have := congrArg (Int.cast : ℤ → ℝ) (he s)
      push_cast at this
      exact this
    have h4 : ∑ j, ((θ j - θ' j) - (e j : ℝ)) * (B j s : ℝ)
        = ∑ j, θ j * (B j s : ℝ) - ∑ j, θ' j * (B j s : ℝ) - ∑ j, (e j : ℝ) * (B j s : ℝ) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hδ0 : (fun j => (θ j - θ' j) - (e j : ℝ)) = 0 := by
    have h1 : (tileMat B).mulVec (fun j => (θ j - θ' j) - (e j : ℝ)) = 0 := by
      funext s
      rw [tileMat_mulVec]
      exact hδ s
    have h2 := congrArg (Matrix.mulVec (tileMat B)⁻¹) h1
    rwa [tileMat_inv_mulVec B hdet, Matrix.mulVec_zero] at h2
  have hej : ∀ j, e j = 0 := by
    intro j
    have h' : (θ j - θ' j) - (e j : ℝ) = 0 := congrFun hδ0 j
    have a := hθ j
    have b := hθ' j
    have h1 : (e j : ℝ) < 1 := by linarith [a.1, a.2, b.1, b.2]
    have h2 : (-1 : ℝ) < e j := by linarith [a.1, a.2, b.1, b.2]
    have h1' : e j < 1 := by exact_mod_cast h1
    have h2' : -1 < e j := by exact_mod_cast h2
    omega
  funext s
  have h := he s
  simp only [hej, zero_mul, Finset.sum_const_zero] at h
  omega

end Tiles

/-- `Λₙ = {h ∈ ℤⁿ : ∑ hₛ m^s ≡ 0 (mod N)}` as a subgroup of `ℤⁿ`: the kernel of `polyFormLin`. -/
noncomputable def lambdaSub (N m : ℤ) : AddSubgroup (Fin n → ℤ) :=
  (polyFormLin (n := n) N m).toAddMonoidHom.ker

/-- `[ℤⁿ : Λₙ] = N`: `Λₙ` is the kernel of the surjection `polyForm` onto `ℤ/Nℤ`. -/
theorem index_lambdaSub (N m : ℤ) (hn : 0 < n) : (lambdaSub (n := n) N m).index = N.toNat := by
  rw [lambdaSub, AddSubgroup.index_ker]
  have hsurj : Function.Surjective (polyFormLin (n := n) N m).toAddMonoidHom :=
    polyForm_surjective N m hn
  rw [AddMonoidHom.range_eq_top.2 hsurj, AddSubgroup.card_top, Nat.card_zmod]

/-- **Proposition 2.2(1)** (PDF p. 8), dual-lattice and LLL bound. For `n ≥ 2` with
`g₁^{n−1} > N/2`: `[ℤⁿ : Λₙ] = N`; every `y ∈ Λₙ* ∖ {0}` has `‖y‖_∞ ≥ 1/(4G)`; and every
`(3/4)`-LLL-reduced basis `(b₁, …, bₙ)` of `Λₙ` (rows of `B`) has `det = ±N`,
`max_j ‖b_j‖₂ ≤ 2^{(n+3)/2} G`, and its fundamental parallelepiped `P_n` (`tileAt B 0`) has
`Vol_n(P_n) = N` and `sup_{z ∈ P_n} ‖z‖_∞ ≤ n 2^{(n+1)/2} G`. The hypotheses are weaker than the
paper's: `N ≥ 1` and `G ≥ 1` (the paper has `N ≥ 3`, `G ≥ 2`), any `m` with `g₁ m ≡ g₀ (mod N)`,
and `gcd(g₁, N) = 1` is not needed. -/
theorem prop_2_2_1 (N G g₀ g₁ m : ℤ) (hn : 2 ≤ n) (hN : 0 < N) (hG : 1 ≤ G)
    (hg₀ : 1 ≤ g₀ ∧ g₀ ≤ 2 * G) (hg₁ : 1 ≤ g₁ ∧ g₁ ≤ 2 * G) (hcop : IsCoprime g₀ g₁)
    (hm : N ∣ g₁ * m - g₀) (hbig : N < 2 * g₁ ^ (n - 1)) :
    ((lambdaSub (n := n) N m).index : ℤ) = N ∧
    (∀ y : Fin n → ℝ, InDual N m y → y ≠ 0 → ∃ s, 1 / (4 * (G : ℝ)) ≤ |y s|) ∧
    ∀ B : Fin n → Fin n → ℤ, (∀ i, InLambda N m (B i)) →
      (∀ h : Fin n → ℤ, InLambda N m h → ∃ c : Fin n → ℤ, ∀ s, h s = ∑ i, c i * B i s) →
      LinearIndependent ℝ (fun i => (WithLp.toLp 2 (fun s => (B i s : ℝ)) :
        EuclideanSpace ℝ (Fin n))) →
      LLLReduced (fun i => (WithLp.toLp 2 (fun s => (B i s : ℝ)) :
        EuclideanSpace ℝ (Fin n))) →
      |(Matrix.of B).det| = N ∧
      (∀ j, ‖(WithLp.toLp 2 (fun s => (B j s : ℝ)) : EuclideanSpace ℝ (Fin n))‖ ≤
        2 ^ (((n : ℝ) + 3) / 2) * G) ∧
      MeasureTheory.volume (tileAt B 0) = ENNReal.ofReal N ∧
      ∀ θ : Fin n → ℝ, (∀ j, -(1 / 2) ≤ θ j ∧ θ j < 1 / 2) → ∀ s,
        |∑ j, θ j * (B j s : ℝ)| ≤ n * 2 ^ (((n : ℝ) + 1) / 2) * G := by
  have hdual : ∀ y : Fin n → ℝ, InDual N m y → y ≠ 0 → ∃ s, 1 / (4 * (G : ℝ)) ≤ |y s| :=
    fun y hy hy0 => dual_sup_norm_ge N G g₀ g₁ m hn hG hg₀ hg₁ hcop hm hbig hN y hy hy0
  refine ⟨by rw [index_lambdaSub N m (by omega), Int.toNat_of_nonneg hN.le], hdual,
    fun B hmem hspan hli hLLL => ?_⟩
  have hind : LinearIndependent ℤ B := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg i
    have := hli (fun i => (g i : ℝ)) (by
      ext s
      have := congrFun hg s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, PiLp.zero_apply]
      exact_mod_cast this) i
    exact_mod_cast this
  have hdetN := lambda_det N m hN (by omega) B hmem hspan hind
  have hdet : (tileMat B).det ≠ 0 := by
    rw [det_tileMat]
    intro h
    have : (Matrix.of B).det = 0 := by exact_mod_cast h
    rw [this, abs_zero] at hdetN; omega
  refine ⟨hdetN, fun j => ?_, ?_, ?_⟩
  · have h := lll_norm_sq_le_of_scaled_lambda_sub N G m 1 one_pos hn hG hdual (InLambda N m)
      (fun h hh => by simpa using hh) B hspan hli hLLL j
    have hK : (2 ^ (((n : ℝ) + 3) / 2) : ℝ) ^ 2 = 2 ^ (n + 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [show (((n : ℝ) + 3) / 2 * ((2 : ℕ) : ℝ)) = ((n + 3 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hGr : (0 : ℝ) ≤ G := by exact_mod_cast (by omega : (0 : ℤ) ≤ G)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h.trans ?_)
    rw [mul_pow (2 ^ (((n : ℝ) + 3) / 2) : ℝ), hK]
    have : (2 : ℝ) ^ (n - 1) * 16 = 2 ^ (n + 3) := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
    push_cast
    nlinarith [sq_nonneg (G : ℝ)]
  · rw [volume_tileAt B hdet, det_tileMat, ← Int.cast_abs, hdetN]
  · have := lll_tile_sup_le_of_scaled_lambda_sub N G m 1 one_pos hn hG hdual (InLambda N m)
      (fun h hh => by simpa using hh) B hspan hli hLLL
    simpa using this

/-! ### Existence of an LLL-reduced basis of `Λₙ` -/

/-- `Λₙ` has an LLL-reduced `ℤ`-basis (output of the LLL algorithm run on any basis). -/
theorem exists_lll_basis (N m : ℤ) (hN : 0 < N) (hn : 0 < n) :
    ∃ B : Fin n → Fin n → ℤ, (∀ i, InLambda N m (B i)) ∧
      (∀ h : Fin n → ℤ, InLambda N m h → ∃ c : Fin n → ℤ, ∀ s, h s = ∑ i, c i * B i s) ∧
      LinearIndependent ℝ (fun i => (WithLp.toLp 2 (fun s => (B i s : ℝ)) :
        EuclideanSpace ℝ (Fin n))) ∧
      LLLReduced (fun i => (WithLp.toLp 2 (fun s => (B i s : ℝ)) :
        EuclideanSpace ℝ (Fin n))) := by
  set Λ := LinearMap.ker (polyFormLin (n := n) N m) with hΛ
  have hrank : Module.finrank ℤ Λ = n := finrank_lambda N m hN hn
  let b0 : Module.Basis (Fin n) ℤ Λ := Module.finBasisOfFinrankEq ℤ Λ hrank
  let B0 : Fin n → Fin n → ℤ := fun i => (b0 i : Fin n → ℤ)
  have hB0mem : ∀ i, InLambda N m (B0 i) :=
    fun i => (mem_ker_polyFormLin N m hN _).1 (b0 i).2
  have hB0span : ∀ h : Fin n → ℤ, InLambda N m h →
      ∃ c : Fin n → ℤ, ∀ s, h s = ∑ i, c i * B0 i s := by
    intro h hh
    have hhΛ : h ∈ Λ := (mem_ker_polyFormLin N m hN h).2 hh
    refine ⟨fun i => b0.repr ⟨h, hhΛ⟩ i, fun s => ?_⟩
    have := congrArg (fun y : Λ => (y : Fin n → ℤ) s) (b0.sum_repr ⟨h, hhΛ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    exact this.symm
  have hB0ind : LinearIndependent ℤ B0 :=
    b0.linearIndependent.map' Λ.subtype (Submodule.ker_subtype Λ)
  have hB0li := real_li_of_lattice_basis N m hN hn B0 hB0mem hB0span hB0ind
  let bz : ℕ → Fin n → ℤ := fun i => if h : i < n then B0 ⟨i, h⟩ else 0
  have hbz : ∀ i : Fin n, bz i = B0 i := fun i => by
    simp only [bz]; rw [dite_eq_left i.2]
  have hP : LLL.Pos n bz := by
    refine LLL.Pos_of_li ?_
    have e : (fun i : Fin n => LLL.bR bz i) = fun i =>
        (WithLp.toLp 2 (fun s => (B0 i s : ℝ)) : EuclideanSpace ℝ (Fin n)) := by
      funext i
      simp only [LLL.bR, LLL.toE, hbz]
    rw [e]; exact hB0li
  obtain ⟨out, hlat, hred⟩ : ∃ out : ℕ → Fin n → ℤ, LLL.latt n out = LLL.latt n bz ∧
      LLLReduced (fun i : Fin n => LLL.bR out i) := by
    obtain ⟨-, -, h2, h3⟩ := LLL.lll_correct hP
    exact ⟨_, h2, h3⟩
  have hlatt_le : LLL.latt n bz ≤ Λ := by
    show Submodule.span ℤ (bz '' Set.Iio n) ≤ Λ
    apply Submodule.span_le.2
    rintro x ⟨i, hi, rfl⟩
    have hi' : i < n := hi
    have : bz i = B0 ⟨i, hi'⟩ := by simp only [bz]; rw [dite_eq_left hi']
    rw [this]
    exact (b0 ⟨i, hi'⟩).2
  have hΛle : Λ ≤ LLL.latt n bz := by
    intro h hh
    obtain ⟨c, hc⟩ := hB0span h ((mem_ker_polyFormLin N m hN h).1 hh)
    have e : h = ∑ i : Fin n, c i • bz (i : ℕ) := by
      funext s
      rw [hc s, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hbz i]
      simp
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(i : ℕ), Set.mem_Iio.2 i.2, rfl⟩)
  have hLlat : ∀ h, InLambda N m h ↔ h ∈ LLL.latt n out := by
    intro h
    rw [hlat]
    constructor
    · intro hh; exact hΛle ((mem_ker_polyFormLin N m hN h).2 hh)
    · intro hh; exact (mem_ker_polyFormLin N m hN h).1 (hlatt_le hh)
  have hmemO : ∀ i : Fin n, InLambda N m (fun s => out (i : ℕ) s) := fun i =>
    (hLlat _).2 (Submodule.subset_span ⟨(i : ℕ), Set.mem_Iio.2 i.2, rfl⟩)
  have hspanO : ∀ h : Fin n → ℤ, InLambda N m h →
      ∃ c : Fin n → ℤ, ∀ s, h s = ∑ i : Fin n, c i * out (i : ℕ) s := by
    intro h hh
    have h1 := (hLlat h).1 hh
    have e : out '' Set.Iio n = Set.range fun i : Fin n => out (i : ℕ) := by
      ext x; constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨i, i.2, rfl⟩
    rw [LLL.latt, e] at h1
    rw [Submodule.mem_span_range_iff_exists_fun] at h1
    obtain ⟨c, hc⟩ := h1
    refine ⟨c, fun s => ?_⟩
    rw [← hc, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hindO : LinearIndependent ℤ (fun (i : Fin n) (s : Fin n) => out (i : ℕ) s) :=
    lattice_basis_ind N m hN hn (fun i s => out (i : ℕ) s) hmemO hspanO
  exact ⟨fun i s => out (i : ℕ) s, hmemO, hspanO,
    real_li_of_lattice_basis N m hN hn (fun i s => out (i : ℕ) s) hmemO hspanO hindO, hred⟩

/-! ### Box counting by tiling -/

section BoxCount

open MeasureTheory

/-- The integer points of the box `∏ [A_i, B_i]` lying in the coset `L_{n,N}(rN)`. -/
def boxCoset (N m rN : ℤ) (A Bd : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun i => Icc (A i) (Bd i)).filter
    fun c => N ∣ ∑ i : Fin n, c i * m ^ (i : ℕ) - rN

/-- Sandwich: `∏(W_i - 2η) ≤ N · |L ∩ B₀| ≤ ∏(W_i + 2η)`. -/
theorem box_count_bounds (N m rN : ℤ) (hN : 0 < N) (hn : 0 < n) (B : Fin n → Fin n → ℤ)
    (hmem : ∀ i, InLambda N m (B i))
    (hspan : ∀ h : Fin n → ℤ, InLambda N m h → ∃ c : Fin n → ℤ, ∀ s, h s = ∑ i, c i * B i s)
    (hdetN : |(Matrix.of B).det| = N) (η : ℝ)
    (hη : ∀ θ : Fin n → ℝ, (∀ j, -(1 / 2 : ℝ) ≤ θ j ∧ θ j < 1 / 2) → ∀ s,
      |∑ j, θ j * (B j s : ℝ)| ≤ η)
    (A Bd : Fin n → ℤ) (hW : ∀ i, 2 * η ≤ (Bd i : ℝ) - A i) :
    ∏ i, (((Bd i : ℝ) - A i) - 2 * η) ≤ (N : ℝ) * (boxCoset N m rN A Bd).card ∧
      (N : ℝ) * (boxCoset N m rN A Bd).card ≤ ∏ i, (((Bd i : ℝ) - A i) + 2 * η) := by
  have hdB : (Matrix.of B).det ≠ 0 := by
    intro h; rw [h, abs_zero] at hdetN; omega
  have hdet : (tileMat B).det ≠ 0 := by
    rw [det_tileMat]; exact_mod_cast hdB
  have hvol : ∀ c, volume (tileAt B c) = ENNReal.ofReal N := by
    intro c
    rw [volume_tileAt B hdet, det_tileMat, ← Int.cast_abs, hdetN]
  have hη0 : 0 ≤ η :=
    le_trans (abs_nonneg _) (hη (fun _ => 0) (fun j => ⟨by norm_num, by norm_num⟩) ⟨0, hn⟩)
  obtain ⟨C, hCdef⟩ : ∃ C, C = boxCoset N m rN A Bd := ⟨_, rfl⟩
  rw [← hCdef]
  have hCmem : ∀ c ∈ C, (∀ s, A s ≤ c s ∧ c s ≤ Bd s) ∧
      N ∣ ∑ i, c i * m ^ (i : ℕ) - rN := by
    intro c hc
    rw [hCdef] at hc
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
    exact ⟨fun s => Finset.mem_Icc.1 (Fintype.mem_piFinset.1 h1 s), h2⟩
  have hCmem' : ∀ c : Fin n → ℤ, (∀ s, A s ≤ c s ∧ c s ≤ Bd s) →
      N ∣ ∑ i, c i * m ^ (i : ℕ) - rN → c ∈ C := by
    intro c h1 h2
    rw [hCdef]
    exact Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun s => Finset.mem_Icc.2 (h1 s), h2⟩
  have hsumvol : ∑ c ∈ C, volume (tileAt B c) = (C.card : ENNReal) * ENNReal.ofReal N := by
    rw [Finset.sum_congr rfl fun c _ => hvol c, Finset.sum_const, nsmul_eq_mul]
  constructor
  · -- lower bound
    have hsub : Set.Icc (fun i => (A i : ℝ) + η) (fun i => (Bd i : ℝ) - η) ⊆
        ⋃ c ∈ C, tileAt B c := by
      intro x hx
      obtain ⟨c, hc, hxc⟩ := tile_cover N m rN hn B hdet hmem x
      refine Set.mem_iUnion₂.2 ⟨c, ?_, hxc⟩
      refine hCmem' c (fun s => ?_) hc
      have h2 := abs_le.1 (tileAt_dist B hdet η hη hxc s)
      have h4 : (A s : ℝ) + η ≤ x s := hx.1 s
      have h5 : x s ≤ (Bd s : ℝ) - η := hx.2 s
      constructor
      · have : (A s : ℝ) ≤ c s := by linarith [h2.2]
        exact_mod_cast this
      · have : (c s : ℝ) ≤ Bd s := by linarith [h2.1]
        exact_mod_cast this
    have hle : ENNReal.ofReal (∏ i, (((Bd i : ℝ) - η) - ((A i : ℝ) + η))) ≤
        (C.card : ENNReal) * ENNReal.ofReal N := by
      calc ENNReal.ofReal (∏ i, (((Bd i : ℝ) - η) - ((A i : ℝ) + η)))
          = ∏ i, ENNReal.ofReal (((Bd i : ℝ) - η) - ((A i : ℝ) + η)) :=
            ENNReal.ofReal_prod_of_nonneg fun i _ => by linarith [hW i]
        _ = volume (Set.Icc (fun i => (A i : ℝ) + η) (fun i => (Bd i : ℝ) - η)) :=
            Real.volume_Icc_pi.symm
        _ ≤ volume (⋃ c ∈ C, tileAt B c) := measure_mono hsub
        _ ≤ ∑ c ∈ C, volume (tileAt B c) := measure_biUnion_finset_le (μ := volume) C _
        _ = (C.card : ENNReal) * ENNReal.ofReal N := hsumvol
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle
    have hnn : 0 ≤ (C.card : ℝ) * N :=
      mul_nonneg (Nat.cast_nonneg _) (Int.cast_nonneg hN.le)
    have := (ENNReal.ofReal_le_ofReal_iff hnn).1 hle
    calc ∏ i, (((Bd i : ℝ) - A i) - 2 * η)
        = ∏ i, (((Bd i : ℝ) - η) - ((A i : ℝ) + η)) :=
          Finset.prod_congr rfl fun i _ => by ring
      _ ≤ (C.card : ℝ) * N := this
      _ = (N : ℝ) * C.card := mul_comm _ _
  · -- upper bound
    have hdisj : Set.PairwiseDisjoint (↑C : Set (Fin n → ℤ)) (tileAt B) := by
      intro c hc c' hc' hne
      refine Set.disjoint_left.2 fun x hx hx' => hne ?_
      exact tile_unique N m rN B hdet hspan (hCmem c hc).2 (hCmem c' hc').2 hx hx'
    have hsub : (⋃ c ∈ C, tileAt B c) ⊆
        Set.Icc (fun i => (A i : ℝ) - η) (fun i => (Bd i : ℝ) + η) := by
      intro x hx
      obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
      have h2 : ∀ s, -η ≤ x s - c s ∧ x s - c s ≤ η :=
        fun s => abs_le.1 (tileAt_dist B hdet η hη hxc s)
      refine ⟨fun s => ?_, fun s => ?_⟩
      · have h3 : (A s : ℝ) ≤ c s := by exact_mod_cast ((hCmem c hc).1 s).1
        show (A s : ℝ) - η ≤ x s
        linarith [(h2 s).1]
      · have h3 : (c s : ℝ) ≤ Bd s := by exact_mod_cast ((hCmem c hc).1 s).2
        show x s ≤ (Bd s : ℝ) + η
        linarith [(h2 s).2]
    have hle : (C.card : ENNReal) * ENNReal.ofReal N ≤
        ENNReal.ofReal (∏ i, (((Bd i : ℝ) + η) - ((A i : ℝ) - η))) := by
      calc (C.card : ENNReal) * ENNReal.ofReal N
          = ∑ c ∈ C, volume (tileAt B c) := hsumvol.symm
        _ = volume (⋃ c ∈ C, tileAt B c) :=
            (measure_biUnion_finset hdisj fun c _ => measurableSet_tileAt B c).symm
        _ ≤ volume (Set.Icc (fun i => (A i : ℝ) - η) (fun i => (Bd i : ℝ) + η)) :=
            measure_mono hsub
        _ = ∏ i, ENNReal.ofReal (((Bd i : ℝ) + η) - ((A i : ℝ) - η)) := Real.volume_Icc_pi
        _ = ENNReal.ofReal (∏ i, (((Bd i : ℝ) + η) - ((A i : ℝ) - η))) :=
            (ENNReal.ofReal_prod_of_nonneg fun i _ => by linarith [hW i]).symm
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle
    have hnn : 0 ≤ ∏ i, (((Bd i : ℝ) + η) - ((A i : ℝ) - η)) :=
      Finset.prod_nonneg fun i _ => by linarith [hW i]
    have := (ENNReal.ofReal_le_ofReal_iff hnn).1 hle
    calc (N : ℝ) * C.card = (C.card : ℝ) * N := mul_comm _ _
      _ ≤ ∏ i, (((Bd i : ℝ) + η) - ((A i : ℝ) - η)) := this
      _ = ∏ i, (((Bd i : ℝ) - A i) + 2 * η) := Finset.prod_congr rfl fun i _ => by ring

end BoxCount

/-! ### The real-number estimates -/

theorem box_real_ineq (d : ℕ) (hd : 2 ≤ d) (η Wm N M0 cnt : ℝ) (w : Fin d → ℝ)
    (hN : 0 < N) (hη : 1 ≤ η) (h16 : 16 * d * η ≤ Wm) (hw : ∀ i, Wm ≤ w i)
    (hM0 : M0 = ∏ i, (w i + 1))
    (hlow : ∏ i, (w i - 2 * η) ≤ N * cnt) (hup : N * cnt ≤ ∏ i, (w i + 2 * η)) :
    M0 / N * (1 - 6 * d * η / Wm) ≤ cnt ∧ cnt ≤ M0 / N * (1 + 16 * d * η / (3 * Wm)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdη : 32 * η ≤ 16 * d * η := by nlinarith
  have hWm : 0 < Wm := by linarith
  have hWm0 : Wm ≠ 0 := hWm.ne'
  have hwpos : ∀ i, 0 < w i := fun i => lt_of_lt_of_le hWm (hw i)
  have hM0nn : 0 ≤ M0 := by
    rw [hM0]; exact Finset.prod_nonneg fun i _ => by linarith [hwpos i]
  have hdη1 : (d : ℝ) ≤ d * η := by nlinarith
  constructor
  · obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (2 * η + 1) / Wm := ⟨_, rfl⟩
    have hWz : Wm * z = 2 * η + 1 := by rw [hz]; field_simp
    have hz0 : 0 ≤ z := by rw [hz]; exact div_nonneg (by linarith) hWm.le
    have hdz : (d : ℝ) * z ≤ 3 / 16 := by
      have h1 : (d : ℝ) * z * Wm = d * (2 * η + 1) := by
        rw [mul_assoc, mul_comm z Wm, hWz]
      refine le_of_mul_le_mul_right ?_ hWm
      rw [h1]; nlinarith
    have hz1 : z ≤ 3 / 16 := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d - 1) hz0]
    have hterm : ∀ i, (w i + 1) * (1 - z) ≤ w i - 2 * η := by
      intro i
      have : Wm * z ≤ (w i + 1) * z := by
        nlinarith [mul_nonneg hz0 (by linarith [hw i] : 0 ≤ w i + 1 - Wm)]
      nlinarith
    have hprod_le : ∏ i, ((w i + 1) * (1 - z)) ≤ ∏ i, (w i - 2 * η) :=
      Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by linarith [hwpos i]) (by linarith))
        (fun i _ => hterm i)
    have hprod_eq : ∏ i : Fin d, ((w i + 1) * (1 - z)) = M0 * (1 - z) ^ d := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hM0]
    have hb : 1 - d * z ≤ (1 - z) ^ d := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -z by linarith) d
      calc 1 - (d : ℝ) * z = 1 + d * -z := by ring
        _ ≤ (1 + -z) ^ d := this
        _ = (1 - z) ^ d := by ring
    have hdz6 : (d : ℝ) * z ≤ 6 * d * η / Wm := by
      have e : (d : ℝ) * z = d * (2 * η + 1) / Wm := by rw [hz]; ring
      rw [e]
      exact div_le_div_of_nonneg_right (by nlinarith) hWm.le
    have hT : M0 * (1 - 6 * d * η / Wm) ≤ M0 * (1 - d * z) :=
      mul_le_mul_of_nonneg_left (by linarith) hM0nn
    have hT2 : M0 * (1 - d * z) ≤ M0 * (1 - z) ^ d := mul_le_mul_of_nonneg_left hb hM0nn
    rw [div_mul_eq_mul_div, div_le_iff₀ hN]
    nlinarith [hlow, hprod_le, hprod_eq, hT, hT2]
  · obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 2 * η / Wm := ⟨_, rfl⟩
    have hWy : Wm * y = 2 * η := by rw [hy]; field_simp
    have hy0 : 0 ≤ y := by rw [hy]; exact div_nonneg (by linarith) hWm.le
    have hdy : (d : ℝ) * y ≤ 1 / 8 := by
      have h1 : (d : ℝ) * y * Wm = d * (2 * η) := by
        rw [mul_assoc, mul_comm y Wm, hWy]
      refine le_of_mul_le_mul_right ?_ hWm
      rw [h1]; nlinarith
    have hy1 : y ≤ 1 / 8 := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d - 1) hy0]
    have hb : 1 - d * y ≤ (1 - y) ^ d := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -y by linarith) d
      calc 1 - (d : ℝ) * y = 1 + d * -y := by ring
        _ ≤ (1 + -y) ^ d := this
        _ = (1 - y) ^ d := by ring
    have h2 : (1 + y) ^ d * (1 - y) ^ d ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith [sq_nonneg y])
    have hp : (1 + y) ^ d * (1 - d * y) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hb (pow_nonneg (by linarith) _)) h2
    have hp2 : (1 + y) ^ d ≤ 1 + 8 / 3 * (d * y) := by
      by_contra hcon
      push Not at hcon
      have hx0 : 0 ≤ (d : ℝ) * y := mul_nonneg (by linarith) hy0
      have h3 := mul_pos (sub_pos.2 hcon) (by linarith : (0 : ℝ) < 1 - d * y)
      nlinarith [mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ 5 - 8 * (d * y))]
    have hterm : ∀ i, w i + 2 * η ≤ (w i + 1) * (1 + y) := by
      intro i
      nlinarith [mul_nonneg hy0 (by linarith [hw i] : 0 ≤ w i + 1 - Wm)]
    have hprod_le : ∏ i, (w i + 2 * η) ≤ ∏ i, ((w i + 1) * (1 + y)) :=
      Finset.prod_le_prod₀ (fun i _ => by linarith [hwpos i]) (fun i _ => hterm i)
    have hprod_eq : ∏ i : Fin d, ((w i + 1) * (1 + y)) = M0 * (1 + y) ^ d := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hM0]
    have h16' : 16 * (d : ℝ) * η / (3 * Wm) = 8 / 3 * (d * y) := by
      rw [hy]; field_simp; ring
    have hT : M0 * (1 + y) ^ d ≤ M0 * (1 + 16 * d * η / (3 * Wm)) := by
      rw [h16']; exact mul_le_mul_of_nonneg_left hp2 hM0nn
    rw [div_mul_eq_mul_div, le_div_iff₀ hN]
    nlinarith [hup, hprod_le, hprod_eq, hT]

/-- **P2.2(2)** box counts on arbitrary cosets: for a box `B₀ = ∏ [A_i, B_i]` with
`W_min ≥ 16 d₀ η`, `η = d₀ 2^{(d₀+1)/2} G`, and every residue `r_N`,
`(M₀/N)(1 − 6d₀η/W_min) ≤ |L_{d₀,N}(r_N) ∩ B₀| ≤ (M₀/N)(1 + 16d₀η/(3W_min))`. -/
theorem prop22_box (N G g₀ g₁ m : ℤ) (d₀ : ℕ) (hN : 3 ≤ N) (hd : 2 ≤ d₀) (hG : 2 ≤ G)
    (hg₀ : 1 ≤ g₀ ∧ g₀ ≤ 2 * G) (hg₁ : 1 ≤ g₁ ∧ g₁ ≤ 2 * G) (hcop : IsCoprime g₀ g₁)
    (_hcopN : IsCoprime g₁ N) (hm : N ∣ g₁ * m - g₀) (hbig : N < 2 * g₁ ^ (d₀ - 1))
    (A Bd : Fin d₀ → ℤ) (_hAB : ∀ i, A i < Bd i) (rN : ℤ) :
    let η : ℝ := d₀ * 2 ^ (((d₀ : ℝ) + 1) / 2) * G
    let Wmin : ℤ := univ.inf' (univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) fun i => Bd i - A i
    let M₀ : ℤ := ∏ i, (Bd i - A i + 1)
    let cnt : ℕ := ((Fintype.piFinset fun i => Icc (A i) (Bd i)).filter
      fun c => N ∣ ∑ i : Fin d₀, c i * m ^ (i : ℕ) - rN).card
    16 * d₀ * η ≤ Wmin →
    (M₀ : ℝ) / N * (1 - 6 * d₀ * η / Wmin) ≤ cnt ∧
      (cnt : ℝ) ≤ (M₀ : ℝ) / N * (1 + 16 * d₀ * η / (3 * Wmin)) := by
  intro η Wmin M₀ cnt h16
  have hd0 : 0 < d₀ := by omega
  have hN0 : 0 < N := by omega
  obtain ⟨B, hmem, hspan, hli, hLLL⟩ := exists_lll_basis (n := d₀) N m hN0 hd0
  obtain ⟨hdet, -, -, hbound⟩ := (prop_2_2_1 (n := d₀) N G g₀ g₁ m hd hN0 (by omega) hg₀ hg₁
    hcop hm hbig).2.2 B hmem hspan hli hLLL
  have hd2 : (2 : ℝ) ≤ d₀ := by exact_mod_cast hd
  have hηdef : η = (d₀ : ℝ) * 2 ^ (((d₀ : ℝ) + 1) / 2) * G := rfl
  have hη1 : (1 : ℝ) ≤ η := by
    have hK : (1 : ℝ) ≤ 2 ^ (((d₀ : ℝ) + 1) / 2) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hG2 : (2 : ℝ) ≤ G := by exact_mod_cast hG
    have h1 := mul_le_mul hd2 hK zero_le_one (by linarith : (0 : ℝ) ≤ d₀)
    have h2 := mul_le_mul h1 hG2 (by norm_num) (by linarith)
    rw [hηdef]; linarith
  have hWle : ∀ i, Wmin ≤ Bd i - A i := fun i =>
    Finset.inf'_le (fun i => Bd i - A i) (Finset.mem_univ i)
  have hw : ∀ i, (Wmin : ℝ) ≤ ((Bd i : ℝ) - A i) := fun i => by exact_mod_cast hWle i
  have h32 : 32 * η ≤ 16 * (d₀ : ℝ) * η := by nlinarith
  have hW2 : ∀ i, 2 * η ≤ (Bd i : ℝ) - A i := fun i => by linarith [hw i, h16, h32, hη1]
  obtain ⟨hlow, hup⟩ := box_count_bounds N m rN hN0 hd0 B hmem hspan hdet η hbound A Bd hW2
  have hM0 : (M₀ : ℝ) = ∏ i, (((Bd i : ℝ) - A i) + 1) := by
    first
      | (simp only [M₀]; push_cast; rfl)
      | (simp only [M₀]; push_cast)
      | simp [M₀]
  exact box_real_ineq d₀ hd η (Wmin : ℝ) (N : ℝ) (M₀ : ℝ) (cnt : ℝ)
    (fun i => (Bd i : ℝ) - A i) (by exact_mod_cast hN0) hη1 h16 hw hM0 hlow hup

end IntegerFactorization
