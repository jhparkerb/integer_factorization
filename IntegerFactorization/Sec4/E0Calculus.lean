module

public import IntegerFactorization.Sec4.Concentration

@[expose] public section

/-!
# Algebra of the one-sided expectation `E0`

Monotonicity, linearity, constants, indicators (`E0_ind` is in `Concentration.lean`) and the
good-set bounds, stated once for Lemmas 4.4(1) and 4.4(2).
-/

namespace IntegerFactorization

namespace PolyCtx

variable (C : PolyCtx)

theorem E0_mono {U : Finset C.Vec} {φ ψ : C.Vec → ℝ} (h : ∀ c ∈ U, φ c ≤ ψ c) :
    C.E0 U φ ≤ C.E0 U ψ := by
  unfold E0
  apply div_le_div_of_nonneg_right _ (C.Z0_nonneg U)
  exact Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (h c hc) (C.GLap_nonneg c)

theorem E0_add (U : Finset C.Vec) (φ ψ : C.Vec → ℝ) :
    C.E0 U (fun c => φ c + ψ c) = C.E0 U φ + C.E0 U ψ := by
  unfold E0; simp only [mul_add, Finset.sum_add_distrib, add_div]

theorem E0_const_mul (U : Finset C.Vec) (a : ℝ) (φ : C.Vec → ℝ) :
    C.E0 U (fun c => a * φ c) = a * C.E0 U φ := by
  unfold E0
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by ring

theorem E0_sum {ι : Type} (s : Finset ι) (U : Finset C.Vec) (φ : ι → C.Vec → ℝ) :
    C.E0 U (fun c => ∑ i ∈ s, φ i c) = ∑ i ∈ s, C.E0 U (φ i) := by
  unfold E0
  rw [← Finset.sum_div]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem E0_zero_fun (U : Finset C.Vec) : C.E0 U (fun _ => 0) = 0 := by unfold E0; simp

theorem E0_nonneg {U : Finset C.Vec} {φ : C.Vec → ℝ} (h : ∀ c ∈ U, 0 ≤ φ c) :
    0 ≤ C.E0 U φ := by
  rw [← C.E0_zero_fun U]; exact C.E0_mono h

theorem E0_of_Z0_eq_zero {U : Finset C.Vec} (h : C.Z0 U = 0) (φ : C.Vec → ℝ) :
    C.E0 U φ = 0 := by
  unfold E0; simp [h]

theorem E0_one {U : Finset C.Vec} (hU : C.Z0 U ≠ 0) : C.E0 U (fun _ => 1) = 1 := by
  unfold E0; simp only [mul_one]; exact div_self hU

theorem E0_const {U : Finset C.Vec} (hZ : C.Z0 U ≠ 0) (k : ℝ) :
    C.E0 U (fun _ => k) = k := by
  have := C.E0_const_mul U k (fun _ => 1)
  simp only [mul_one] at this
  rw [this, C.E0_one hZ, mul_one]

/-- Upper bound on a good set `G`, with the exceptional mass `P₀(U ∖ G)`. -/
theorem E0_good_le (G : Finset C.Vec) {U : Finset C.Vec} (hU : U ⊆ C.Bt)
    {A B : C.Vec → ℝ} (hAB : ∀ c ∈ U, c ∈ G → A c ≤ B c) (hA1 : ∀ c, A c ≤ 1)
    (hB0 : ∀ c, 0 ≤ B c) : C.E0 U A ≤ C.E0 U B + C.P0 U (C.Bt \ G) := by
  classical
  rw [← C.E0_ind U (C.Bt \ G), ← C.E0_add]
  apply C.E0_mono
  intro c hc
  show A c ≤ B c + (if c ∈ C.Bt \ G then 1 else 0)
  by_cases hcore : c ∈ G
  · have : ¬ (c ∈ C.Bt \ G) := fun h => (Finset.mem_sdiff.1 h).2 hcore
    rw [ite_eq_right this, add_zero]
    exact hAB c hc hcore
  · have hcB : c ∈ C.Bt \ G := Finset.mem_sdiff.2 ⟨hU hc, hcore⟩
    rw [ite_eq_left hcB]
    linarith [hA1 c, hB0 c]

/-- Lower bound on a good set `G`. -/
theorem E0_good_ge (G : Finset C.Vec) {U : Finset C.Vec} (hU : U ⊆ C.Bt) (hZ : C.Z0 U ≠ 0)
    {A : C.Vec → ℝ} {k : ℝ} (hA0 : ∀ c, 0 ≤ A c) (h : ∀ c ∈ U, c ∈ G → k ≤ A c) :
    k * (1 - C.P0 U (C.Bt \ G)) ≤ C.E0 U A := by
  classical
  have h2 : C.E0 U (fun c => k + (-k) * (if c ∈ C.Bt \ G then 1 else 0)) =
      k - k * C.P0 U (C.Bt \ G) := by
    rw [C.E0_add, C.E0_const hZ, C.E0_const_mul, C.E0_ind]; ring
  have h1 : C.E0 U (fun c => k + (-k) * (if c ∈ C.Bt \ G then 1 else 0)) ≤ C.E0 U A := by
    apply C.E0_mono
    intro c hc
    by_cases hcore : c ∈ G
    · have : ¬ (c ∈ C.Bt \ G) := fun h => (Finset.mem_sdiff.1 h).2 hcore
      rw [ite_eq_right this]
      have := h c hc hcore
      linarith
    · have hcB : c ∈ C.Bt \ G := Finset.mem_sdiff.2 ⟨hU hc, hcore⟩
      rw [ite_eq_left hcB]
      linarith [hA0 c]
  linarith

end PolyCtx

end IntegerFactorization
