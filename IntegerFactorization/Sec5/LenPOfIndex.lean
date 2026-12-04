module

public import Mathlib.RingTheory.Adjoin.PowerBasis
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Discriminant
public import IntegerFactorization.ClassicalInputs
public import IntegerFactorization.Alg.Lengths

@[expose] public section

/-!
# `|A/γA| = |N(γ)|` from the index formula `disc(H) = [G : H]² disc(G)` (PDF p. 42)

For `A = ℤ[θ] ⊆ 𝓞_K` with `ℚ(θ) = K` and `0 ≠ γ ∈ A`: apply `DiscIndexFormula` (C17) to
`G = A` and `H = γA`, using `disc(γ b) = N(γ)² disc(b)`.
-/

namespace IntegerFactorization

open NumberField Module Matrix

section MulDiscr

variable {K : Type} [Field K] [NumberField K]

/-- `disc(γ b) = N(γ)² disc(b)` for a `ℚ`-basis `b` of `K`. -/
theorem discr_mul_basis {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K) (γ : K) :
    Algebra.discr ℚ (fun i => γ * b i) = (Algebra.norm ℚ γ) ^ 2 * Algebra.discr ℚ b := by
  have h1 : (fun i => γ * b i) =
      b ᵥ* (Algebra.leftMulMatrix b γ).map (algebraMap ℚ K) := by
    funext i
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
    conv_lhs => rw [← b.sum_repr (γ * b i)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Algebra.smul_def, mul_comm]
  rw [h1, Algebra.discr_of_matrix_vecMul, ← Algebra.norm_eq_matrix_det b γ]

end MulDiscr

section Index

variable {K : Type} [Field K] [NumberField K]

/-- The degree of `minpoly ℤ θ` is `[K : ℚ]` when `ℚ(θ) = K`. -/
theorem natDegree_minpoly_int (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (minpoly ℤ θ).natDegree = Module.finrank ℚ K := by
  have hint : IsIntegral ℤ θ := Algebra.IsIntegral.isIntegral θ
  have h1 : minpoly ℚ (algebraMap (𝓞 K) K θ) = (minpoly ℤ θ).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions ℚ K hint
  have hintQ : IsIntegral ℚ (θ : K) := IsIntegral.of_finite ℚ _
  have h3 := (PowerBasis.ofAdjoinEqTop hintQ hθ).finrank
  rw [PowerBasis.ofAdjoinEqTop_dim, show (θ : K) = algebraMap (𝓞 K) K θ from rfl, h1,
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int] at h3
  exact h3.symm

/-- `|A/γA| = |N(γ)|` (via `DiscIndexFormula`). -/
theorem card_quot_span_eq_natAbs_norm (hD : DiscIndexFormula) (θ : 𝓞 K)
    (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (γ : monoOrder θ) (hγ : (γ : 𝓞 K) ≠ 0) :
    Nat.card (monoOrder θ ⧸ Ideal.span {γ}) = (Algebra.norm ℤ (γ : 𝓞 K)).natAbs := by
  classical
  have hint : IsIntegral ℤ θ := Algebra.IsIntegral.isIntegral θ
  let pbA := Algebra.adjoin.powerBasis' hint
  let B := pbA.basis
  let Φ : monoOrder θ →ₗ[ℤ] K :=
    (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap ∘ₗ (monoOrder θ).val.toLinearMap
  have hΦ : Function.Injective Φ := fun x y h =>
    Subtype.ext (IsFractionRing.injective (𝓞 K) K (by simpa [Φ] using h))
  have hdim : pbA.dim = Module.finrank ℚ K := by
    rw [← natDegree_minpoly_int θ hθ]
    rfl
  have hliZ : LinearIndependent ℤ (Φ ∘ B) := B.linearIndependent.map' Φ (LinearMap.ker_eq_bot.2 hΦ)
  have hliQ : LinearIndependent ℚ (Φ ∘ B) := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hliZ
  have : Nonempty (Fin pbA.dim) := ⟨⟨0, by rw [hdim]; exact Module.finrank_pos⟩⟩
  let b₀ : Basis (Fin pbA.dim) ℚ K :=
    basisOfLinearIndependentOfCardEqFinrank hliQ (by simp [hdim])
  have hb₀ : ∀ i, b₀ i = Φ (B i) := fun i => by
    simp [b₀, basisOfLinearIndependentOfCardEqFinrank]
  let bh : Basis (Fin (Module.finrank ℚ K)) ℚ K := b₀.reindex (finCongr hdim)
  set γK : K := ((γ : 𝓞 K) : K) with hγKdef
  have hγK : γK ≠ 0 := fun h => hγ (IsFractionRing.injective (𝓞 K) K (by simpa [γK] using h))
  let e : K ≃ₗ[ℚ] K := DistribMulAction.toLinearEquiv ℚ K (Units.mk0 γK hγK)
  let bm : Basis (Fin (Module.finrank ℚ K)) ℚ K := bh.map e
  have hbm : ∀ i, bm i = γK * bh i := fun i => by simp [bm, e]
  have hbh : ∀ i, bh i = Φ (B (finCongr hdim.symm i)) := fun i => by
    simp [bh, hb₀]
  have hΦmul : ∀ x y : monoOrder θ, Φ (x * y) = Φ x * Φ y := fun x y => by simp [Φ]
  -- the ideal `γA` as a `ℤ`-submodule
  let I : Submodule ℤ (monoOrder θ) := (Ideal.span {γ}).restrictScalars ℤ
  have hG : Submodule.span ℤ (Set.range bh) = Submodule.map Φ ⊤ := by
    have : Set.range bh = Φ '' Set.range B := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, ⟨_, rfl⟩, (hbh i).symm⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨finCongr hdim j, by rw [hbh]; simp⟩
    rw [this, ← Submodule.map_span, B.span_eq]
  have hIJ : I = Submodule.span ℤ (Set.range fun j => γ * B j) := by
    apply le_antisymm
    · have key : ∀ a : monoOrder θ, a ∈ Submodule.span ℤ (Set.range B) →
          a * γ ∈ Submodule.span ℤ (Set.range fun j => γ * B j) := by
        intro a ha
        induction ha using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          exact Submodule.subset_span ⟨j, mul_comm _ _⟩
        | zero => simp
        | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
        | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
      intro x hx
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      exact key a (by rw [B.span_eq]; trivial)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hH : Submodule.span ℤ (Set.range bm) = Submodule.map Φ I := by
    have : Set.range bm = Φ '' Set.range fun j => γ * B j := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨γ * B (finCongr hdim.symm i), ⟨_, rfl⟩, ?_⟩
        rw [hΦmul, hbm, hbh]; rfl
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        refine ⟨finCongr hdim j, ?_⟩
        rw [hbm, hbh, hΦmul]; simp [hγKdef, Φ]
    rw [this, ← Submodule.map_span, hIJ]
  have hle : Submodule.span ℤ (Set.range bm) ≤ Submodule.span ℤ (Set.range bh) := by
    rw [hG, hH]; exact Submodule.map_mono le_top
  have hidx := hD K bh bm hle
  have hidx' : (AddSubgroup.relIndex (Submodule.span ℤ (Set.range bm)).toAddSubgroup
        (Submodule.span ℤ (Set.range bh)).toAddSubgroup) =
        Nat.card (monoOrder θ ⧸ Ideal.span {γ}) := by
    rw [hG, hH, Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup]
    rw [AddSubgroup.relIndex_map_map_of_injective _ _ hΦ, Submodule.top_toAddSubgroup,
      AddSubgroup.relIndex_top_right]
    rfl
  have hdisc : Algebra.discr ℚ bm = (Algebra.norm ℚ γK) ^ 2 * Algebra.discr ℚ bh := by
    have : (⇑bm) = fun i => γK * bh i := funext hbm
    rw [this]; exact discr_mul_basis bh γK
  have hnz : Algebra.discr ℚ bh ≠ 0 := Algebra.discr_not_zero_of_basis ℚ bh
  rw [hdisc, hidx'] at hidx
  have hsq := mul_right_cancel₀ hnz hidx
  have hN : Algebra.norm ℚ γK = ((Algebra.norm ℤ (γ : 𝓞 K) : ℤ) : ℚ) :=
    (Algebra.coe_norm_int (γ : 𝓞 K)).symm
  rw [hN] at hsq
  apply Nat.cast_injective (R := ℚ)
  have habs := sq_eq_sq_iff_abs_eq_abs _ _ |>.1 hsq.symm
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at habs
  rw [habs]
  simp

end Index

end IntegerFactorization
