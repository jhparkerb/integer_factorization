module

public import IntegerFactorization.Sec4.FiberParam
public import IntegerFactorization.Sec4.FiberCount

@[expose] public section

/-!
# L4.2(3)(a): the two counting estimates (PDF p. 31, "For (a)")

* `slice_lower_gen` (and `slice_lower_gen_of_l1_le_mul`):
  `Z₀(F_w) ≥ e^{-5Λ₀/16} (2U_in+1)^m ((2U_in+1)/q₁ − 1)` when `c̃* ∈ B̃_core`
  and `(d+1) ∏(4/3 v₁) U_in ≤ W/16`;
* `slice_upper_gen`: `Z₀(F_w ∖ B̃_mid) ≤ e^{-Λ₀/2} (2U_out+1)^m ((2U_out+1)/q₁ + 1)` when every
  point of the slice is `c̃* + T u` with `‖u‖∞ ≤ U_out`.
-/

namespace IntegerFactorization

open Finset Real

namespace PolyCtx

variable (C : PolyCtx)

theorem natAbs_le_l1 (c : C.Vec) (i : Fin (C.d + 1)) : (c i).natAbs ≤ C.l1 c :=
  Finset.single_le_sum (f := fun i => (c i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem mem_Bt_of_l1_le {c : C.Vec} (h : C.l1 c ≤ C.P.W) : c ∈ C.Bt :=
  C.mem_Bt_iff.2 (C.linf_le_iff.2 fun i => (C.natAbs_le_l1 c i).trans h)

theorem l1_le_of_abs_le (δ : C.Vec) (a : ℝ) (h : ∀ i, |(δ i : ℝ)| ≤ a) :
    (C.l1 δ : ℝ) ≤ (C.d + 1) * a := by
  unfold l1
  push_cast
  calc ∑ i, ((δ i).natAbs : ℝ) ≤ ∑ _i : Fin (C.d + 1), a :=
        Finset.sum_le_sum fun i _ => by
          have := h i
          rwa [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at this
    _ = (C.d + 1) * a := by simp

theorem αLap_mul_W (hW : 0 < C.P.W) : C.αLap * C.P.W = C.P.Λ0 := by
  unfold αLap
  have : (C.P.W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  field_simp

theorem GLap_ge {c : C.Vec} (hc : c ∈ C.Bt) {L : ℝ} (h : (C.l1 c : ℝ) ≤ L) :
    exp (-C.αLap * L) ≤ C.GLap c := by
  unfold GLap
  rw [ite_eq_left hc]
  apply exp_le_exp.2
  have := C.αLap_nonneg
  nlinarith

theorem GLap_le_of_not_mid (hW : 0 < C.P.W) {c : C.Vec} (hc : c ∈ C.Bt) (hm : c ∉ C.Bmid) :
    C.GLap c ≤ exp (-(C.P.Λ0 : ℝ) / 2) := by
  unfold GLap
  rw [ite_eq_left hc]
  apply exp_le_exp.2
  have h2 : C.P.W < 2 * C.l1 c := by
    by_contra h
    exact hm (Finset.mem_filter.2 ⟨hc, by omega⟩)
  have h2' : (C.P.W : ℝ) < 2 * C.l1 c := by exact_mod_cast h2
  have hα := C.αLap_nonneg
  have hαW := C.αLap_mul_W hW
  nlinarith

theorem Z0_image_ge {n : ℕ} (T : (Fin n → ℤ) →+ C.Vec) (hT : Function.Injective T) (c0 : C.Vec)
    (S : Finset (Fin n → ℤ)) (L : ℝ)
    (hS : ∀ u ∈ S, c0 + T u ∈ C.Bt ∧ (C.l1 (c0 + T u) : ℝ) ≤ L)
    (U : Finset C.Vec) (hU : S.image (fun u => c0 + T u) ⊆ U) :
    exp (-C.αLap * L) * S.card ≤ C.Z0 U := by
  have hinj : Function.Injective fun u => c0 + T u := fun a b h => hT (add_left_cancel h)
  calc exp (-C.αLap * L) * S.card = ∑ _u ∈ S, exp (-C.αLap * L) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ u ∈ S, C.GLap (c0 + T u) :=
        Finset.sum_le_sum fun u hu => C.GLap_ge (hS u hu).1 (hS u hu).2
    _ = ∑ c ∈ S.image (fun u => c0 + T u), C.GLap c :=
        (Finset.sum_image (fun a _ b _ h => hinj h)).symm
    _ ≤ C.Z0 U :=
        Finset.sum_le_sum_of_subset_of_nonneg hU fun c _ _ => C.GLap_nonneg c

theorem Z0_le_card (hW : 0 < C.P.W) (A : Finset C.Vec) (hA : ∀ c ∈ A, c ∈ C.Bt ∧ c ∉ C.Bmid) :
    C.Z0 A ≤ exp (-(C.P.Λ0 : ℝ) / 2) * A.card := by
  unfold Z0
  calc ∑ c ∈ A, C.GLap c ≤ ∑ _c ∈ A, exp (-(C.P.Λ0 : ℝ) / 2) :=
        Finset.sum_le_sum fun c hc => C.GLap_le_of_not_mid hW (hA c hc).1 (hA c hc).2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Lower bound for the slice (the lattice points with `‖u‖∞ ≤ U_in` lie in
`B̃_{s₀} + B̃_{1/16}`, where `‖c̃₀‖₁ ≤ s₀ W`, `s₀ ≤ 15/16`). -/
theorem slice_lower_gen_of_l1_le_mul (hW : 0 < C.P.W) {n m : ℕ} (hm : n = m + 1) (T : (Fin n →
    ℤ) →+ C.Vec)
    (hT : Function.Injective T) (Pup : ℝ)
    (hup : ∀ (u : Fin n → ℤ) (M : ℤ), (∀ j, |u j| ≤ M) → ∀ i, |(T u i : ℝ)| ≤ Pup * M)
    (c0 : C.Vec) (s0 : ℝ) (hs0 : s0 ≤ 15 / 16) (hc0 : (C.l1 c0 : ℝ) ≤ s0 * C.P.W) (q1 : ℕ)
    (hq : 0 < q1) (ρ : ℤ) (Ui : ℕ)
    (hUi : ((C.d : ℝ) + 1) * (Pup * Ui) ≤ C.P.W / 16) (U : Finset C.Vec)
    (hU : ∀ u : Fin n → ℤ, (q1 : ℤ) ∣ ∑ j, u j * ρ ^ (j : ℕ) → (∀ j, |u j| ≤ Ui) →
      c0 + T u ∈ C.Bt → c0 + T u ∈ U) :
    exp (-((s0 + 1 / 16) * (C.P.Λ0 : ℝ))) *
        ((2 * Ui + 1 : ℝ) ^ m * ((2 * Ui + 1 : ℝ) / q1 - 1)) ≤ C.Z0 U := by
  subst hm
  have hS : ∀ u ∈ congBox m q1 ρ Ui, c0 + T u ∈ C.Bt ∧
      (C.l1 (c0 + T u) : ℝ) ≤ (s0 + 1 / 16) * C.P.W := by
    intro u hu
    simp only [congBox, mem_filter, Fintype.mem_piFinset, mem_Icc] at hu
    have hb : ∀ j, |u j| ≤ (Ui : ℤ) := fun j => abs_le.2 (hu.1 j)
    have h1 := C.l1_le_of_abs_le (T u) (Pup * Ui) (fun i => by
      have := hup u Ui hb i
      simpa using this)
    have h2 : (C.l1 (c0 + T u) : ℝ) ≤ C.l1 c0 + C.l1 (T u) := by
      exact_mod_cast C.l1_add_le_add c0 (T u)
    have h4 : (C.l1 (c0 + T u) : ℝ) ≤ (s0 + 1 / 16) * C.P.W := by linarith
    refine ⟨C.mem_Bt_of_l1_le ?_, h4⟩
    have : (C.l1 (c0 + T u) : ℝ) ≤ C.P.W := by
      have : (0 : ℝ) ≤ C.P.W := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast this
  have h := C.Z0_image_ge T hT c0 (congBox m q1 ρ Ui) ((s0 + 1 / 16) * C.P.W) hS U (by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
    simp only [congBox, mem_filter, Fintype.mem_piFinset, mem_Icc] at hu
    exact hU u hu.2 (fun j => abs_le.2 (hu.1 j)) (hS u (by
      simp only [congBox, mem_filter, Fintype.mem_piFinset, mem_Icc]; exact hu)).1)
  have e : -C.αLap * ((s0 + 1 / 16) * C.P.W) = -((s0 + 1 / 16) * (C.P.Λ0 : ℝ)) := by
    have := C.αLap_mul_W hW
    linear_combination (-(s0 + 1 / 16)) * this
  rw [e] at h
  refine le_trans ?_ h
  exact mul_le_mul_of_nonneg_left (card_cong_box m q1 hq ρ Ui).1 (exp_pos _).le

/-- Lower bound for the slice (the lattice points with `‖u‖∞ ≤ U_in` lie in `B̃_core + B̃_{1/16}`).
-/
theorem slice_lower_gen (hW : 0 < C.P.W) {n m : ℕ} (hm : n = m + 1) (T : (Fin n → ℤ) →+ C.Vec)
    (hT : Function.Injective T) (Pup : ℝ)
    (hup : ∀ (u : Fin n → ℤ) (M : ℤ), (∀ j, |u j| ≤ M) → ∀ i, |(T u i : ℝ)| ≤ Pup * M)
    (c0 : C.Vec) (hc0 : 4 * C.l1 c0 ≤ C.P.W) (q1 : ℕ) (hq : 0 < q1) (ρ : ℤ) (Ui : ℕ)
    (hUi : ((C.d : ℝ) + 1) * (Pup * Ui) ≤ C.P.W / 16) (U : Finset C.Vec)
    (hU : ∀ u : Fin n → ℤ, (q1 : ℤ) ∣ ∑ j, u j * ρ ^ (j : ℕ) → (∀ j, |u j| ≤ Ui) →
      c0 + T u ∈ C.Bt → c0 + T u ∈ U) :
    exp (-5 * (C.P.Λ0 : ℝ) / 16) * ((2 * Ui + 1 : ℝ) ^ m * ((2 * Ui + 1 : ℝ) / q1 - 1)) ≤
      C.Z0 U := by
  have h4 : (4 : ℝ) * C.l1 c0 ≤ C.P.W := by exact_mod_cast hc0
  have := C.slice_lower_gen_of_l1_le_mul hW hm T hT Pup hup c0 (1 / 4) (by norm_num)
      (by linarith) q1 hq ρ Ui
    hUi U hU
  have e : -((1 / 4 + 1 / 16 : ℝ) * (C.P.Λ0 : ℝ)) = -5 * (C.P.Λ0 : ℝ) / 16 := by ring
  rwa [e] at this

/-- Upper bound for the part of the slice outside `B̃_mid`. -/
theorem slice_upper_gen (hW : 0 < C.P.W) {n m : ℕ} (hm : n = m + 1) (T : (Fin n → ℤ) →+ C.Vec)
    (c0 : C.Vec) (q1 : ℕ) (hq : 0 < q1) (ρ : ℤ) (Uo : ℕ) (A : Finset C.Vec)
    (hA : ∀ c ∈ A, c ∈ C.Bt ∧ c ∉ C.Bmid ∧ ∃ u : Fin n → ℤ,
      (q1 : ℤ) ∣ ∑ j, u j * ρ ^ (j : ℕ) ∧ (∀ j, |u j| ≤ Uo) ∧ c = c0 + T u) :
    C.Z0 A ≤ exp (-(C.P.Λ0 : ℝ) / 2) * ((2 * Uo + 1 : ℝ) ^ m * ((2 * Uo + 1 : ℝ) / q1 + 1)) := by
  subst hm
  have hsub : A ⊆ (congBox m q1 ρ Uo).image (fun u => c0 + T u) := by
    intro c hc
    obtain ⟨-, -, u, hd, hb, rfl⟩ := hA c hc
    refine Finset.mem_image.2 ⟨u, ?_, rfl⟩
    simp only [congBox, mem_filter, Fintype.mem_piFinset, mem_Icc]
    exact ⟨fun j => abs_le.1 (hb j), hd⟩
  have hcard : (A.card : ℝ) ≤ (2 * Uo + 1 : ℝ) ^ m * ((2 * Uo + 1 : ℝ) / q1 + 1) := by
    refine le_trans ?_ (card_cong_box m q1 hq ρ Uo).2
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  refine (C.Z0_le_card hW A fun c hc => ⟨(hA c hc).1, (hA c hc).2.1⟩).trans ?_
  exact mul_le_mul_of_nonneg_left hcard (exp_pos _).le

end PolyCtx

end IntegerFactorization
