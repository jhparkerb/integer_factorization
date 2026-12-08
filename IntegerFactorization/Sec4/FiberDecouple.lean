module

public import IntegerFactorization.Sec4.FiberLattice
public import IntegerFactorization.Sec4.FiberTail

@[expose] public section

/-!
# L4.2(3)(b): decoupling the mod-`N` condition from a fiber (PDF p. 31, "For (b)")

The mod-`N` class of the lattice parameter `u` is moved around by short vectors of `L_q`
(`short_rep_sub`), which change `G_Lap` by a factor `e^{±ε}` only; points near the boundary of
`B̃` carry weight `≤ e^{-15Λ₀/16}`; their number in the class is taken as a hypothesis `cX`
(the count itself is `card_classBox_le` in `FiberLattice.lean`).
-/

namespace IntegerFactorization

open Finset Real

/-- Averaging over the `N` classes: if every `u ∈ Y ⊆ S` can be moved to any class by adding
`v t` (staying in `S`, and changing the weight by at most the factor `E`), then the class `t₀` of
`S` carries `1/N` of the weight of `Y` up to the factor `E`. -/
theorem avg_shift {α : Type*} [AddCommGroup α] [DecidableEq α] {N : ℕ} [NeZero N]
    (poly : α →+ ZMod N) (w : α → ℝ) (hw0 : ∀ u, 0 ≤ w u) (t0 : ZMod N) (v : ZMod N → α)
    (hv : ∀ t, poly (v t) = t) (E : ℝ) (hE0 : 0 ≤ E) (S Y : Finset α)
    (hsh : ∀ u ∈ Y, ∀ t, u + v t ∈ S)
    (hE : ∀ u ∈ Y, ∀ t, w u ≤ E * w (u + v t) ∧ w (u + v t) ≤ E * w u) :
    ∑ u ∈ Y, w u ≤ N * E * ∑ u ∈ S.filter (fun u => poly u = t0), w u ∧
      N * ∑ u ∈ Y.filter (fun u => poly u = t0), w u ≤ E * ∑ u ∈ S, w u := by
  have inj : ∀ t : ZMod N, Function.Injective fun u : α => u + v t := fun t a b h =>
    add_right_cancel h
  constructor
  · have h1 : ∀ t : ZMod N, ∑ u ∈ Y.filter (fun u => poly u = t), w u ≤
        E * ∑ u ∈ S.filter (fun u => poly u = t0), w u := by
      intro t
      calc ∑ u ∈ Y.filter (fun u => poly u = t), w u
          ≤ ∑ u ∈ Y.filter (fun u => poly u = t), E * w (u + v (t0 - t)) :=
            Finset.sum_le_sum fun u hu => (hE u (Finset.mem_filter.1 hu).1 _).1
        _ = E * ∑ c ∈ (Y.filter (fun u => poly u = t)).image (fun u => u + v (t0 - t)), w c := by
            rw [Finset.sum_image fun a _ b _ h => inj _ h, Finset.mul_sum]
        _ ≤ E * ∑ u ∈ S.filter (fun u => poly u = t0), w u := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
              fun c _ _ => hw0 c) hE0
            intro c hc
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
            obtain ⟨hY, hpt⟩ := Finset.mem_filter.1 hu
            refine Finset.mem_filter.2 ⟨hsh u hY _, ?_⟩
            rw [map_add, hv, hpt]; ring
    calc ∑ u ∈ Y, w u = ∑ t : ZMod N, ∑ u ∈ Y.filter (fun u => poly u = t), w u :=
          (Finset.sum_fiberwise Y (fun u => poly u) w).symm
      _ ≤ ∑ _t : ZMod N, E * ∑ u ∈ S.filter (fun u => poly u = t0), w u :=
          Finset.sum_le_sum fun t _ => h1 t
      _ = N * E * ∑ u ∈ S.filter (fun u => poly u = t0), w u := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
  · have h1 : ∀ t : ZMod N, ∑ u ∈ Y.filter (fun u => poly u = t0), w u ≤
        E * ∑ u ∈ S.filter (fun u => poly u = t), w u := by
      intro t
      calc ∑ u ∈ Y.filter (fun u => poly u = t0), w u
          ≤ ∑ u ∈ Y.filter (fun u => poly u = t0), E * w (u + v (t - t0)) :=
            Finset.sum_le_sum fun u hu => (hE u (Finset.mem_filter.1 hu).1 _).1
        _ = E * ∑ c ∈ (Y.filter (fun u => poly u = t0)).image (fun u => u + v (t - t0)), w c := by
            rw [Finset.sum_image fun a _ b _ h => inj _ h, Finset.mul_sum]
        _ ≤ E * ∑ u ∈ S.filter (fun u => poly u = t), w u := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
              fun c _ _ => hw0 c) hE0
            intro c hc
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
            obtain ⟨hY, hpt⟩ := Finset.mem_filter.1 hu
            refine Finset.mem_filter.2 ⟨hsh u hY _, ?_⟩
            rw [map_add, hv, hpt]; ring
    calc (N : ℝ) * ∑ u ∈ Y.filter (fun u => poly u = t0), w u
        = ∑ _t : ZMod N, ∑ u ∈ Y.filter (fun u => poly u = t0), w u := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ ≤ ∑ t : ZMod N, E * ∑ u ∈ S.filter (fun u => poly u = t), w u :=
          Finset.sum_le_sum fun t _ => h1 t
      _ = E * ∑ u ∈ S, w u := by
          rw [← Finset.mul_sum, Finset.sum_fiberwise S (fun u => poly u) w]


namespace PolyCtx

variable (C : PolyCtx)

theorem mem_Bt_of_abs_le {c : C.Vec} (h : ∀ i, |(c i : ℝ)| ≤ C.P.W) : c ∈ C.Bt := by
  refine C.mem_Bt_iff.2 (C.linf_le_iff.2 fun i => ?_)
  have := h i
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at this
  exact_mod_cast this

theorem abs_le_l1 (c : C.Vec) (i : Fin (C.d + 1)) : |(c i : ℝ)| ≤ C.l1 c := by
  have := C.natAbs_le_l1 c i
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast this

/-- `u ↦ ∑ uⱼ m_Nʲ mod N` as a group homomorphism on the lattice parameter. -/
def polyU (n : ℕ) : (Fin n → ℤ) →+ ZMod C.N where
  toFun u := ((∑ i, u i * (C.mN : ℤ) ^ (i : ℕ) : ℤ) : ZMod C.N)
  map_zero' := by simp
  map_add' u u' := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Int.cast_add]

end PolyCtx

namespace PolyCtx

variable (C : PolyCtx)

/-- The core of (b) (PDF p. 31): for the slice `Sl = B̃ ∩ (c₀ + T(L_q))`, if every class of `u`
mod `N` has a representative in `L_q` with `‖T v‖∞ ≤ η_T ≤ W/16`, then the class of `L̃_N` carries
`1/N` of the weight up to the factor `e^{ε}`, `ε = (d+1) η_T Λ₀/W`, and an error from the points
with `‖c̃‖∞ > 15W/16` (weight `≤ e^{-15Λ₀/16}`; `cX` bounds the number of those in the class). -/
theorem decouple_slice [NeZero C.N] (hW : 0 < C.P.W) {n m : ℕ} (hm : n = m + 1)
    (T : (Fin n → ℤ) →+ C.Vec) (hT : Function.Injective T) (c0 : C.Vec) (q1 : ℕ) (hq : 0 < q1)
    (ρ ρN : ℤ) (Sl : Finset C.Vec)
    (hsl : ∀ c, c ∈ Sl ↔ c ∈ C.Bt ∧ ∃ u, c = c0 + T u ∧ (q1 : ℤ) ∣ ∑ j, u j * ρ ^ (j : ℕ))
    (hLN : ∀ u, C.InLN (c0 + T u) ↔ (C.N : ℤ) ∣ ∑ j, u j * (C.mN : ℤ) ^ (j : ℕ) - ρN)
    (Uo : ℕ) (hUo : ∀ u : Fin n → ℤ, (q1 : ℤ) ∣ ∑ j, u j * ρ ^ (j : ℕ) → c0 + T u ∈ C.Bt →
      ∀ j, |u j| ≤ Uo)
    (ηT : ℝ) (_hη0 : 0 ≤ ηT) (hηW : 16 * ηT ≤ C.P.W)
    (hvs : ∀ t : ZMod C.N, ∃ v : Fin n → ℤ, (q1 : ℤ) ∣ ∑ j, v j * ρ ^ (j : ℕ) ∧
      C.polyU n v = t ∧ ∀ i, |((T v i : ℤ) : ℝ)| ≤ ηT)
    (cX : ℝ) (hX : ((classBox n C.N q1 C.mN ρ ρN Uo).card : ℝ) ≤ cX) :
    C.Z0 (Sl ∩ C.LNBt) ≤ exp (((C.d : ℝ) + 1) * ηT * C.αLap) * C.Z0 Sl / C.N +
        exp (-(15 * (C.P.Λ0 : ℝ) / 16)) * cX ∧
      C.Z0 Sl ≤ C.N * exp (((C.d : ℝ) + 1) * ηT * C.αLap) * C.Z0 (Sl ∩ C.LNBt) +
        exp (-(15 * (C.P.Λ0 : ℝ) / 16)) * ((2 * Uo + 1 : ℝ) ^ m * ((2 * Uo + 1 : ℝ) / q1 + 1)) := by
  classical
  subst hm
  set E := exp (((C.d : ℝ) + 1) * ηT * C.αLap) with hEdef
  set a := exp (-(15 * (C.P.Λ0 : ℝ) / 16)) with hadef
  have ha0 : 0 ≤ a := (exp_pos _).le
  have hE0 : 0 ≤ E := (exp_pos _).le
  have hα := C.αLap_nonneg
  have hNpos : (0 : ℝ) < C.N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne C.N)
  set w : (Fin (m + 1) → ℤ) → ℝ := fun u => exp (-C.αLap * (C.l1 (c0 + T u) : ℝ)) with hwdef
  have hw0 : ∀ u, 0 ≤ w u := fun u => (exp_pos _).le
  set S : Finset (Fin (m + 1) → ℤ) :=
    (Fintype.piFinset fun _ : Fin (m + 1) => Icc (-(Uo : ℤ)) Uo).filter
      (fun u => (q1 : ℤ) ∣ ∑ j, u j * ρ ^ (j : ℕ) ∧ c0 + T u ∈ C.Bt) with hSdef
  have hmemS : ∀ u, u ∈ S ↔ (q1 : ℤ) ∣ ∑ j, u j * ρ ^ (j : ℕ) ∧ c0 + T u ∈ C.Bt := by
    intro u
    simp only [hSdef, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    exact ⟨fun h => h.2, fun h => ⟨fun j => abs_le.1 (hUo u h.1 h.2 j), h⟩⟩
  have hSl : Sl = S.image (fun u => c0 + T u) := by
    ext c
    rw [hsl]
    simp only [Finset.mem_image, hmemS]
    constructor
    · rintro ⟨hc, u, rfl, hd⟩
      exact ⟨u, ⟨hd, hc⟩, rfl⟩
    · rintro ⟨u, ⟨hd, hc⟩, rfl⟩
      exact ⟨hc, u, rfl, hd⟩
  have hinj : Function.Injective fun u => c0 + T u := fun a b h => hT (add_left_cancel h)
  have hGw : ∀ u ∈ S, C.GLap (c0 + T u) = w u := by
    intro u hu
    unfold GLap
    rw [ite_eq_left ((hmemS u).1 hu).2]
  have hZ : C.Z0 Sl = ∑ u ∈ S, w u := by
    rw [hSl, Z0, Finset.sum_image fun a _ b _ h => hinj h]
    exact Finset.sum_congr rfl hGw
  set t0 : ZMod C.N := ((ρN : ℤ) : ZMod C.N) with ht0
  have hpoly : ∀ u, C.polyU (m + 1) u = t0 ↔
      (C.N : ℤ) ∣ ∑ j, u j * (C.mN : ℤ) ^ (j : ℕ) - ρN := by
    intro u
    show (((∑ i, u i * (C.mN : ℤ) ^ (i : ℕ) : ℤ)) : ZMod C.N) = ((ρN : ℤ) : ZMod C.N) ↔ _
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]
  have hLNsl : Sl ∩ C.LNBt = (S.filter (fun u => C.polyU (m + 1) u = t0)).image
      (fun u => c0 + T u) := by
    ext c
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, hSl]
    constructor
    · rintro ⟨hc, hl⟩
      obtain ⟨u, hu, rfl⟩ := hc
      have hl' : C.InLN (c0 + T u) := (Finset.mem_filter.1 hl).2
      exact ⟨u, ⟨hu, (hpoly u).2 ((hLN u).1 hl')⟩, rfl⟩
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      exact ⟨⟨u, hu1, rfl⟩,
        Finset.mem_filter.2 ⟨((hmemS u).1 hu1).2, (hLN u).2 ((hpoly u).1 hu2)⟩⟩
  have hZX : C.Z0 (Sl ∩ C.LNBt) = ∑ u ∈ S.filter (fun u => C.polyU (m + 1) u = t0), w u := by
    rw [hLNsl, Z0, Finset.sum_image fun a _ b _ h => hinj h]
    exact Finset.sum_congr rfl fun u hu => hGw u (Finset.mem_filter.1 hu).1
  choose v hv1 hv2 hv3 using hvs
  set Y := S.filter (fun u => ∀ i, |((c0 + T u) i : ℝ)| ≤ C.P.W - ηT) with hYdef
  have hYS : Y ⊆ S := Finset.filter_subset _ _
  have hsh : ∀ u ∈ Y, ∀ t, u + v t ∈ S := by
    intro u hu t
    obtain ⟨huS, huY⟩ := Finset.mem_filter.1 hu
    obtain ⟨hd, -⟩ := (hmemS u).1 huS
    rw [hmemS]
    refine ⟨?_, ?_⟩
    · have : ∑ j, (u + v t) j * ρ ^ (j : ℕ) =
          ∑ j, u j * ρ ^ (j : ℕ) + ∑ j, v t j * ρ ^ (j : ℕ) := by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [this]
      exact dvd_add hd (hv1 t)
    · rw [map_add, ← add_assoc]
      refine C.mem_Bt_of_abs_le fun i => ?_
      have h1 := abs_le.1 (huY i)
      have h2 := abs_le.1 (hv3 t i)
      simp only [Pi.add_apply, Int.cast_add] at h1 ⊢
      exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hEw : ∀ u ∈ Y, ∀ t, w u ≤ E * w (u + v t) ∧ w (u + v t) ≤ E * w u := by
    intro u _ t
    have hl := C.l1_le_of_abs_le (T (v t)) ηT (hv3 t)
    have e : c0 + T (u + v t) = (c0 + T u) + T (v t) := by rw [map_add, add_assoc]
    have h1 := C.l1_add_le_add (c0 + T u) (T (v t))
    have h2 := C.l1_le_l1_add_add (c0 + T u) (T (v t))
    have h1' : (C.l1 ((c0 + T u) + T (v t)) : ℝ) ≤ C.l1 (c0 + T u) + C.l1 (T (v t)) := by
      exact_mod_cast h1
    have h2' : (C.l1 (c0 + T u) : ℝ) ≤ C.l1 ((c0 + T u) + T (v t)) + C.l1 (T (v t)) := by
      exact_mod_cast h2
    simp only [hwdef, e, hEdef, ← Real.exp_add]
    constructor
    · refine exp_le_exp.2 ?_
      nlinarith only [mul_le_mul_of_nonneg_left h1' hα, mul_le_mul_of_nonneg_left hl hα]
    · refine exp_le_exp.2 ?_
      nlinarith only [mul_le_mul_of_nonneg_left h2' hα, mul_le_mul_of_nonneg_left hl hα]
  obtain ⟨hA, hB⟩ := avg_shift (C.polyU (m + 1)) w hw0 t0 v hv2 E hE0 S Y hsh hEw
  -- outer points
  have hout : ∀ u ∈ S \ Y, w u ≤ a := by
    intro u hu
    obtain ⟨huS, huY⟩ := Finset.mem_sdiff.1 hu
    have : ¬ ∀ i, |((c0 + T u) i : ℝ)| ≤ C.P.W - ηT := fun h =>
      huY (Finset.mem_filter.2 ⟨huS, h⟩)
    push Not at this
    obtain ⟨i, hi⟩ := this
    have hl := C.abs_le_l1 (c0 + T u) i
    have hαW := C.αLap_mul_W hW
    simp only [hwdef, hadef]
    refine exp_le_exp.2 ?_
    have h15 : (15 : ℝ) / 16 * C.P.W ≤ C.l1 (c0 + T u) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left h15 hα, hαW]
  have hcS : ((S.card : ℕ) : ℝ) ≤ (2 * Uo + 1 : ℝ) ^ m * ((2 * Uo + 1 : ℝ) / q1 + 1) := by
    refine le_trans ?_ (card_cong_box m q1 hq ρ Uo).2
    refine Nat.cast_le.2 (Finset.card_le_card fun u hu => ?_)
    simp only [congBox, hSdef, Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, hu.2.1⟩
  have hcX : (((S.filter (fun u => C.polyU (m + 1) u = t0)).card : ℕ) : ℝ) ≤ cX := by
    refine le_trans ?_ hX
    refine Nat.cast_le.2 (Finset.card_le_card fun u hu => ?_)
    obtain ⟨huS, hpu⟩ := Finset.mem_filter.1 hu
    have hu' := Finset.mem_filter.1 huS
    simp only [classBox, Finset.mem_filter]
    exact ⟨hu'.1, (hpoly u).1 hpu, ((hmemS u).1 huS).1⟩
  have hXY : (S.filter (fun u => C.polyU (m + 1) u = t0)) ∩ Y =
      Y.filter (fun u => C.polyU (m + 1) u = t0) := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_filter, hYdef]
    tauto
  have hsplitS := Finset.sum_sdiff (f := w) hYS
  have hsplitX := Finset.sum_inter_add_sum_sdiff (S.filter (fun u => C.polyU (m + 1) u = t0)) Y w
  rw [hXY] at hsplitX
  have hoS : ∑ u ∈ S \ Y, w u ≤ a * ((2 * Uo + 1 : ℝ) ^ m * ((2 * Uo + 1 : ℝ) / q1 + 1)) := by
    have h := Finset.sum_le_card_nsmul (S \ Y) w a hout
    rw [nsmul_eq_mul] at h
    have hc : (((S \ Y).card : ℕ) : ℝ) ≤ (S.card : ℝ) :=
      Nat.cast_le.2 (Finset.card_le_card Finset.sdiff_subset)
    calc ∑ u ∈ S \ Y, w u ≤ ((S \ Y).card : ℝ) * a := h
      _ ≤ (S.card : ℝ) * a := mul_le_mul_of_nonneg_right hc ha0
      _ = a * (S.card : ℝ) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hcS ha0
  have hoX : ∑ u ∈ (S.filter (fun u => C.polyU (m + 1) u = t0)) \ Y, w u ≤ a * cX := by
    have hsub : (S.filter (fun u => C.polyU (m + 1) u = t0)) \ Y ⊆ S \ Y :=
      Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) le_rfl
    have h := Finset.sum_le_card_nsmul ((S.filter (fun u => C.polyU (m + 1) u = t0)) \ Y) w a
      fun u hu => hout u (hsub hu)
    rw [nsmul_eq_mul] at h
    have hc : ((((S.filter (fun u => C.polyU (m + 1) u = t0)) \ Y).card : ℕ) : ℝ) ≤ cX :=
      le_trans (Nat.cast_le.2 (Finset.card_le_card Finset.sdiff_subset)) hcX
    calc _ ≤ _ := h
      _ ≤ cX * a := mul_le_mul_of_nonneg_right hc ha0
      _ = a * cX := mul_comm _ _
  rw [hZ, hZX]
  constructor
  · have h1 : ∑ u ∈ Y.filter (fun u => C.polyU (m + 1) u = t0), w u ≤
        E * (∑ u ∈ S, w u) / C.N := by
      rw [le_div_iff₀ hNpos]
      linarith only [hB]
    linarith only [h1, hoX, hsplitX]
  · linarith only [hA, hoS, hsplitS]

end PolyCtx

end IntegerFactorization
