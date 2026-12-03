import IntegerFactorization.Sec6.DescentTreeComp
import IntegerFactorization.Sec6.GboxDraw

/-!
# The per-proposal cost of the box sampler of Lemma 3.6(2) (PDF pp. 24–25)

Lemma 3.6(2) (PDF p. 24): "When `(q, r_q)` is non-skewed, an exact rejection sampler draws from
`Unif(Λ_{q,r_q} ∩ B_q)` with per-proposal acceptance probability `≥ 1/825`, taking `O((ln N)²)`
time and deterministic `O(ln N)` space per proposal." A proposal (`DescCtx.boxPropC`) is the two
coordinate draws `u_i ∼ Unif({0, …, 2K_i})` (proof, PDF p. 25: "Drawing
`(x₁, x₂) ∼ Unif([−K₁, K₁] × [−K₂, K₂])`"; §2.1 capped uniform primitive, expected time and
deterministic space `O(log₂(K+1))`, PDF p. 8) and the rest of the proposal (`boxPtC`, charged
within the stated `C (lg N)²` time and `C lg N` space, the field `boxPoint` of `StatedStepCosts`).
With `2K_i + 1 ≤ N` (`K_i = ⌊2E_q/‖v_i‖₂⌋ ≤ 2E_q`, `E_q < q`, Lemma 2.8(3)) the composed charges
are `≤ 3C (lg N)²` expected time
(`expTime_boxPropC_le`) and `≤ 3C lg N` space on every coin sequence (`space_boxPropC_le`).

The non-skewness test (`nonSkewC`) is one charge within the stated `C (lg N)³` time and `C lg N`
space (the field `nonSkew` of `StatedStepCosts`); the paper's derivation of that cost from
Proposition 2.3(1) is `Primitives.time_lgC_basis_le` and `Primitives.space_lgC_basis_le`
(`Sec6/LagrangeGaussComp.lean`).
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Primitives

variable (prim : Primitives)

/-- The capped uniform draw's space and its value's size are `≤ C lg K`. -/
theorem drawU_space_le {K T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T) (ω : ℕ → Bool) :
    (prim.drawU K T).space ω ≤ ((prim.C * lg K : ℕ) : ℕ∞) ∧
      ∀ v, (prim.drawU K T).out ω = some v → Sized.bits v ≤ prim.C * lg K := by
  rw [prim.drawU_eq K T hK hT]
  obtain ⟨v, hv, hb, hs⟩ := (prim.uniformCapped K T hK hT).2.1.2.2 ω
  exact ⟨hs, fun v' hv' => by rw [hv] at hv'; cases hv'; exact hb⟩

end Primitives

namespace DescCtx

variable (X : DescCtx) (prim : Primitives)

/-- **One box proposal has expected time `O((ln N)²)`** (Lemma 3.6(2), PDF p. 24): `≤ 3C (lg N)²`
when `2K_i + 1 ≤ N`. -/
theorem expTime_boxPropC_le [StatedStepCosts prim.C] (E : ℤ) (bd : BoxData) (hT : 1 ≤ X.C.P.Tel)
    (hK₁ : 2 * bd.2.1.toNat + 1 ≤ X.C.N) (hK₂ : 2 * bd.2.2.toNat + 1 ≤ X.C.N) :
    (X.boxPropAt prim E bd).expTime ≤ ((3 * (prim.C * lg X.C.N ^ 2) : ℕ) : ℝ≥0∞) := by
  have hl : lg X.C.N ≤ lg X.C.N ^ 2 := Nat.le_self_pow (by norm_num) _
  have k1 : prim.C * lg (2 * bd.2.1.toNat + 1) ≤ prim.C * lg X.C.N ^ 2 :=
    Nat.mul_le_mul_left _ ((lg_mono hK₁).trans hl)
  have k2 : prim.C * lg (2 * bd.2.2.toNat + 1) ≤ prim.C * lg X.C.N ^ 2 :=
    Nat.mul_le_mul_left _ ((lg_mono hK₂).trans hl)
  unfold boxPropAt boxPropC
  refine (prim.expTime_drawU_bind_le _ _ (by omega) hT
      (B := ((prim.C * lg (2 * bd.2.2.toNat + 1) + prim.C * lg X.C.N ^ 2 : ℕ) : ℝ≥0∞))
      (fun o => ?_) (fun o _ => ?_)).trans ?_
  · rcases o with _ | u₁
    · exact Comp.meas_pure _
    · refine Comp.meas_bind (prim.meas_drawU _ _) fun o₂ => ?_
      rcases o₂ with _ | u₂
      · exact Comp.meas_pure _
      · exact (X.ok_boxPtC prim _ _ _ _).1
  · rcases o with _ | u₁
    · rw [Comp.expTime_pure]; exact zero_le
    · refine (prim.expTime_drawU_bind_le _ _ (by omega) hT
        (B := ((prim.C * lg X.C.N ^ 2 : ℕ) : ℝ≥0∞)) (fun o => ?_) (fun o _ => ?_)).trans ?_
      · rcases o with _ | u₂
        · exact Comp.meas_pure _
        · exact (X.ok_boxPtC prim _ _ _ _).1
      · rcases o with _ | u₂
        · rw [Comp.expTime_pure]; exact zero_le
        · show (X.boxPtC prim E bd u₁ u₂).expTime ≤ _
          exact Comp.expTime_le_of_time_le fun ω => StatedCost.time_charge_le _ _ ω
      · push_cast; exact le_rfl
  · rw [← Nat.cast_add]
    exact_mod_cast (by omega : prim.C * lg (2 * bd.2.1.toNat + 1) +
      (prim.C * lg (2 * bd.2.2.toNat + 1) + prim.C * lg X.C.N ^ 2) ≤
        3 * (prim.C * lg X.C.N ^ 2))

/-- **One box proposal runs in deterministic space `O(ln N)`** (Lemma 3.6(2), PDF p. 24):
`≤ 3C lg N` on every coin sequence when `2K_i + 1 ≤ N`. -/
theorem space_boxPropC_le [StatedStepCosts prim.C] (E : ℤ) (bd : BoxData) (hT : 1 ≤ X.C.P.Tel)
    (hK₁ : 2 * bd.2.1.toNat + 1 ≤ X.C.N) (hK₂ : 2 * bd.2.2.toNat + 1 ≤ X.C.N) (ω : ℕ → Bool) :
    (X.boxPropAt prim E bd).space ω ≤ ((3 * (prim.C * lg X.C.N)) : ℕ) := by
  have k1 : prim.C * lg (2 * bd.2.1.toNat + 1) ≤ prim.C * lg X.C.N :=
    Nat.mul_le_mul_left _ (lg_mono hK₁)
  have k2 : prim.C * lg (2 * bd.2.2.toNat + 1) ≤ prim.C * lg X.C.N :=
    Nat.mul_le_mul_left _ (lg_mono hK₂)
  unfold boxPropAt boxPropC
  refine Comp.space_bind_le (fun ω' => ((prim.drawU_space_le (by omega) hT ω').1).trans
    (by exact_mod_cast (by omega : prim.C * lg (2 * bd.2.1.toNat + 1) ≤
      3 * (prim.C * lg X.C.N)))) (fun ω₁ o₁ ho₁ ω₂ => ?_) ω
  have hb₁ := (prim.drawU_space_le (by omega) hT ω₁).2 o₁ ho₁
  rcases o₁ with _ | u₁
  · simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
    exact_mod_cast (by omega : Sized.bits (none : Option ℕ) ≤ 3 * (prim.C * lg X.C.N))
  · simp only
    have hin : (prim.drawU (2 * bd.2.2.toNat + 1) X.C.P.Tel >>=ᶜ fun o₂ => match o₂ with
        | none => Comp.pure none
        | some u₂ => X.boxPtC prim E bd u₁ u₂).space ω₂ ≤ ((2 * (prim.C * lg X.C.N)) : ℕ) := by
      refine Comp.space_bind_le (fun ω' => ((prim.drawU_space_le (by omega) hT ω').1).trans
        (by exact_mod_cast (by omega : prim.C * lg (2 * bd.2.2.toNat + 1) ≤
          2 * (prim.C * lg X.C.N)))) (fun ω₃ o₂ ho₂ ω₄ => ?_) ω₂
      have hb₂ := (prim.drawU_space_le (by omega) hT ω₃).2 o₂ ho₂
      rcases o₂ with _ | u₂
      · simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
        exact_mod_cast (by omega : Sized.bits (none : Option ℕ) ≤ 2 * (prim.C * lg X.C.N))
      · simp only [boxPtC, Comp.space, Comp.charge, Option.elim_some]
        rw [← Nat.cast_add]
        have := (StatedStepCosts.boxPoint (C := prim.C) X.C.N).space_le
        exact_mod_cast (by omega : Sized.bits (some u₂) +
          (StatedStepCosts.boxPoint (C := prim.C) X.C.N).space ≤ 2 * (prim.C * lg X.C.N))
    calc ((Sized.bits (some u₁) : ℕ) : ℕ∞) + _ ≤
        ((Sized.bits (some u₁) : ℕ) : ℕ∞) + ((2 * (prim.C * lg X.C.N)) : ℕ) := by
          gcongr; exact hin
      _ ≤ ((3 * (prim.C * lg X.C.N)) : ℕ) := by
        rw [← Nat.cast_add]
        exact_mod_cast (by omega : Sized.bits (some u₁) + 2 * (prim.C * lg X.C.N) ≤
          3 * (prim.C * lg X.C.N))

end DescCtx

end IntegerFactorization
