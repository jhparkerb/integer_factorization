import IntegerFactorization.Sec6.DescentCostFrame
import IntegerFactorization.Sec6.DescentTreeValues

/-!
# Counted costs of the steps of `DescentTree` (Definition 4.5, PDF pp. 38–39)

Each §2.1 primitive (`add`, `mul`, `divmod`, `xgcd`, PDF p. 7: "`O(n²)` bit operations and
`O(n)` space") on operands below `2^B` costs one unit `V` of time and of space when
`C B² ≤ V` and `7(B + 1) + C B ≤ V` (`Primitives.UnitOK`); the helpers of `DescentTree`
(`subC`, `divC`, `dvdC`, `gcdC`, `resC`, `powC`, `fsqrtC`) are counted from them, and the loops of
Definition 4.5 from their passes (`Comp.cst_iterate`).
-/

namespace IntegerFactorization

open MeasureTheory LapCost
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Primitives

/-- The unit `V` covers one §2.1 arithmetic step on operands below `2^B` (time `C B²`, space
`C B`) and the small state of the loops built from them (`7 (B + 1)`). -/
structure UnitOK (prim : Primitives) (B V : ℕ) : Prop where
  one_le : 1 ≤ B
  time : prim.C * B ^ 2 ≤ V
  space : 7 * (B + 1) + prim.C * B ≤ V

variable (prim : Primitives) {B V : ℕ} {S₂ : ℝ≥0∞} {T : ℕ∞}

open _root_.IntegerFactorization.Comp

theorem UnitOK.cost {prim : Primitives} (h : prim.UnitOK B V) {a b : ℤ} (ha : a.natAbs < 2 ^ B)
    (hb : b.natAbs < 2 ^ B) :
    prim.C * max (ilg a) (ilg b) ^ 2 ≤ 1 * V ∧ prim.C * max (ilg a) (ilg b) ≤ 1 * V := by
  obtain ⟨h1, h2⟩ := prim.cost_le h.one_le ha hb
  have := h.space
  have := h.time
  exact ⟨by omega, by omega⟩

theorem UnitOK.bits_int {prim : Primitives} (h : prim.UnitOK B V) {a : ℤ}
    (ha : a.natAbs < 2 ^ B) : Sized.bits a ≤ 1 * V := by
  have := bits_int_le ha; have := h.space; omega

theorem UnitOK.bits_pair {prim : Primitives} (h : prim.UnitOK B V) {a b : ℤ}
    (ha : a.natAbs < 2 ^ B) (hb : b.natAbs < 2 ^ B) : Sized.bits (a, b) ≤ 1 * V := by
  have := bits_int_le ha; have := bits_int_le hb; have := h.space
  show Sized.bits a + Sized.bits b ≤ 1 * V
  omega

theorem cst_add (h : prim.UnitOK B V) {a b : ℤ} (ha : a.natAbs < 2 ^ B)
    (hb : b.natAbs < 2 ^ B) : (prim.add a b).run.Cst V S₂ T 1 0 1 (· = a + b) :=
  DetCost.cst _ (h.cost ha hb).1 (h.cost ha hb).2

theorem cst_mul (h : prim.UnitOK B V) {a b : ℤ} (ha : a.natAbs < 2 ^ B)
    (hb : b.natAbs < 2 ^ B) : (prim.mul a b).run.Cst V S₂ T 1 0 1 (· = a * b) :=
  DetCost.cst _ (h.cost ha hb).1 (h.cost ha hb).2

theorem cst_subC (h : prim.UnitOK B V) {a b : ℤ} (ha : a.natAbs < 2 ^ B)
    (hb : b.natAbs < 2 ^ B) : (prim.subC a b).Cst V S₂ T 1 0 1 (· = a - b) := by
  have hb' : (-b).natAbs < 2 ^ B := by rwa [Int.natAbs_neg]
  exact (DetCost.cst (prim.add a (-b)) (h.cost ha hb').1 (h.cost ha hb').2).weaken
    fun x hx => by rw [hx, sub_eq_add_neg]

theorem cst_xgcd (h : prim.UnitOK B V) {a b : ℤ} (ha : a.natAbs < 2 ^ B)
    (hb : b.natAbs < 2 ^ B) : (prim.xgcd a b).run.Cst V S₂ T 1 0 1 (· = (prim.xgcd a b).val) :=
  DetCost.cst _ (h.cost ha hb).1 (h.cost ha hb).2

/-- `ilg (a / b) ≤`, `ilg (a % b) ≤` the operands. -/
theorem natAbs_ediv_lt {a b : ℤ} (ha : a.natAbs < 2 ^ B) : (a / b).natAbs < 2 ^ B :=
  lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs a b) ha

theorem natAbs_emod_lt {a b : ℤ} (ha : a.natAbs < 2 ^ B) (hb : b.natAbs < 2 ^ B) :
    (a % b).natAbs < 2 ^ B := by
  by_cases hb0 : b = 0
  · subst hb0; simpa using ha
  · have h1 := Int.emod_nonneg a hb0
    have h2 := Int.emod_lt a hb0
    omega

theorem cst_divC (h : prim.UnitOK B V) {a b : ℤ} (ha : a.natAbs < 2 ^ B)
    (hb : b.natAbs < 2 ^ B) : (prim.divC a b).Cst V S₂ T 1 0 1 (· = (a / b, a % b)) := by
  unfold divC
  split
  · next h0 => subst h0; exact cst_pure' (by simp)
  · next h0 => exact DetCost.cst _ (h.cost ha hb).1 (h.cost ha hb).2

theorem bits_divmod (h : prim.UnitOK B V) {a b : ℤ} (ha : a.natAbs < 2 ^ B)
    (hb : b.natAbs < 2 ^ B) : Sized.bits (a / b, a % b) ≤ 1 * V := by
  have := bits_int_le (natAbs_ediv_lt (b := b) ha)
  have := bits_int_le (natAbs_emod_lt ha hb)
  have := h.space
  show Sized.bits (a / b) + Sized.bits (a % b) ≤ 1 * V
  omega

theorem cst_dvdC (h : prim.UnitOK B V) {p n : ℤ} (hp : p.natAbs < 2 ^ B)
    (hn : n.natAbs < 2 ^ B) : (prim.dvdC p n).Cst V S₂ T 1 0 1 (· = decide (p ∣ n)) := by
  unfold dvdC
  refine ((prim.cst_divC h hn hp).bind_det (prim.bits_divmod h hn hp)
    (cst_pure (Q := (· = decide (p ∣ n))) ?_)).mono le_rfl le_rfl (by simp) fun _ h => h
  exact decide_eq_decide.2 Int.dvd_iff_emod_eq_zero.symm

theorem cst_gcdC (h : prim.UnitOK B V) {a b : ℤ} (ha : a.natAbs < 2 ^ B)
    (hb : b.natAbs < 2 ^ B) : (prim.gcdC a b).Cst V S₂ T 1 0 1 (· = Int.gcd a b) := by
  unfold gcdC
  have hfit := (prim.xgcd a b).cost.fits
  refine ((prim.cst_xgcd h ha hb).bind_det (m := 1) (hfit.trans (h.cost ha hb).2)
    (cst_pure (Q := (· = Int.gcd a b)) (prim.xgcd a b).spec.1)).mono le_rfl le_rfl
    (by simp) fun _ h => h

/-- `a b⁻¹ mod p` (`resC`: `xgcd`, `mul`, `divC`) for operands below `2^E`, `(C+1) E ≤ B`: three
units, and the result is `< p`. -/
theorem cst_resC (h : prim.UnitOK B V) {E : ℕ} (hE : 1 ≤ E) (hEB : (prim.C + 1) * E ≤ B)
    {a b : ℤ} {p : ℕ} (hp : 0 < p) (ha : a.natAbs < 2 ^ E) (hb : b.natAbs < 2 ^ E)
    (hpE : p < 2 ^ E) : (prim.resC a b p).Cst V S₂ T 3 0 3 (· < p) := by
  have hEB' : E ≤ B := le_trans (by nlinarith) hEB
  have hpE' : (p : ℤ).natAbs < 2 ^ E := natAbs_natCast_lt hpE
  have hs := prim.xgcd_s_lt hE hb hpE'
  unfold resC
  have hfit := (prim.xgcd b p).cost.fits
  have hs' : (prim.xgcd b p).val.2.1.natAbs < 2 ^ B :=
    natAbs_mono hs (le_trans (by nlinarith) hEB)
  have hx : (a * (prim.xgcd b p).val.2.1).natAbs < 2 ^ B :=
    natAbs_mono (natAbs_mul_lt ha hs) (by nlinarith)
  have h0 : (0 : ℤ) < p := by exact_mod_cast hp
  have hlast : (prim.divC (a * (prim.xgcd b p).val.2.1) p >>=ᶜ fun qr =>
      Comp.pure qr.2.toNat).Cst V S₂ T 1 0 1 (· < p) := by
    refine ((prim.cst_divC h hx (natAbs_mono hpE' hEB')).bind_det (m := 1)
      (prim.bits_divmod h hx (natAbs_mono hpE' hEB')) (cst_pure (Q := (· < p)) ?_)).mono le_rfl
      le_rfl (by simp) fun _ h => h
    have h1 := Int.emod_nonneg (a * (prim.xgcd b p).val.2.1) h0.ne'
    have h2 := Int.emod_lt_of_pos (a * (prim.xgcd b p).val.2.1) h0
    omega
  have hmid := (prim.cst_mul h (natAbs_mono ha hEB') hs').bind_det (m := 1)
    (f := fun x => prim.divC x p >>=ᶜ fun qr => Comp.pure qr.2.toNat) (h.bits_int hx) hlast
  have hall := (prim.cst_xgcd h (natAbs_mono hb hEB') (natAbs_mono hpE' hEB')).bind_det (m := 1)
    (f := fun v => (prim.mul a v.2.1).run >>=ᶜ fun x => prim.divC x p >>=ᶜ fun qr =>
      Comp.pure qr.2.toNat)
    (hfit.trans (h.cost (natAbs_mono hb hEB') (natAbs_mono hpE' hEB')).2) hmid
  exact hall.mono (by omega) le_rfl (by omega) fun _ h => h

/-- `aᵏ` by `k` multiplications (`powC`), every power below `2^B`. -/
theorem cst_powC (h : prim.UnitOK B V) (a : ℤ) (k : ℕ) (hpow : ∀ j ≤ k, (a ^ j).natAbs < 2 ^ B) :
    (prim.powC a k).Cst V S₂ T k 0 1 (· = a ^ k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [powC, List.replicate_zero, iterate_nil, pow_zero]
    exact cst_pure' (Q := fun x => x = 1) rfl
  · have ha : a.natAbs < 2 ^ B := by simpa using hpow 1 hk
    refine (prim.detB_powC a k h.one_le ha hpow).cst (prim.meas_powC a k) ?_ ?_
    · exact Nat.mul_le_mul_left _ h.time
    · have := h.space; omega

end Primitives

end IntegerFactorization
