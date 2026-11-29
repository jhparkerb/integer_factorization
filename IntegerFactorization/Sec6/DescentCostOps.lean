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
    exact cst_pure_eq
  · have ha : a.natAbs < 2 ^ B := by simpa using hpow 1 hk
    refine (prim.detB_powC a k h.one_le ha hpow).cst (prim.meas_powC a k) ?_ ?_
    · exact Nat.mul_le_mul_left _ h.time
    · have := h.space; omega

/-- A step charged `(ln N)^{O(1)}` (Lemma 2.8, Lemma 3.5(1); `polyLogC`). -/
theorem cst_polyLogC {α : Type} (N : ℕ) (v : α) (h : prim.C * lg N ^ prim.C ≤ V) :
    (prim.polyLogC N v).Cst V S₂ T 1 0 1 (· = v) :=
  cst_charge _ _ _ (by omega) (by omega)

/-- The capped Bernoulli coin (§2.1, PDF p. 8: expected time and deterministic space
`O(log₂(Q+1))`). -/
theorem cst_drawB (P Q T' : ℕ) (h : prim.C * lg Q ≤ V) :
    (prim.drawB P Q T').Cst V S₂ T 1 0 1 fun _ => True := by
  unfold drawB
  split
  · next hh =>
    obtain ⟨⟨hm, he, hv⟩, -⟩ := (prim.bernoulli P Q T' hh.1 hh.2.1 hh.2.2).2
    refine ⟨hm, he.trans ?_, fun ω => ?_⟩
    · simp only [Nat.cast_zero, zero_mul, add_zero, one_mul]; exact_mod_cast h
    · obtain ⟨v, hv1, -, hv3⟩ := hv ω
      rcases hc : (prim.bernoulli P Q T' hh.1 hh.2.1 hh.2.2).1 ω with _ | ⟨x, k⟩
      · simp [Comp.out, hc] at hv1
      · refine ⟨x, k, rfl, trivial, ?_⟩
        simp only [Comp.space, hc, Option.elim_some] at hv3
        exact le_add_right (hv3.trans (by exact_mod_cast (show prim.C * lg Q ≤ 1 * V by omega)))
  · exact cst_pure' trivial

theorem csqrtV_le {X : ℤ} (h0 : 0 < X) :
    1 ≤ LatDraw.csqrtV X X.toNat 0 X ∧ LatDraw.csqrtV X X.toNat 0 X ≤ X := by
  obtain ⟨h1, h2, h3⟩ := LatDraw.csqrtV_spec X X.toNat 0 X le_rfl h0 (by simpa using h0)
    (by nlinarith) (by omega)
  refine ⟨h1, ?_⟩
  by_contra hc
  push Not at hc
  nlinarith

/-- `⌊√X⌋` (`fsqrtC`: the binary search `csqrtC`, one `mul`, one subtraction) for
`|X| < 2^{E_X}`, `2E_X + 2 ≤ B`. -/
theorem cst_fsqrtC (h : prim.UnitOK B V) (X : ℤ) {EX : ℕ} (hX : X.natAbs < 2 ^ EX)
    (hB : 2 * EX + 2 ≤ B) :
    (prim.fsqrtC X).Cst V S₂ T (3 * EX + 2) 0 3 (· = (Nat.sqrt X.toNat : ℤ)) := by
  have hsp := h.space
  have htm := h.time
  refine Cst.of_allOut (Comp.allOut_of_out (prim.out_fsqrtC X)) ?_
  unfold fsqrtC
  split
  · exact cst_pure' trivial
  · next h0 =>
    push Not at h0
    have hcs := prim.detB_csqrtC X hX hB X.toNat (lo := 0) (hi := X)
      ⟨le_rfl, h0.le, le_rfl⟩
    obtain ⟨hc1, hc2⟩ := csqrtV_le h0
    set c := LatDraw.csqrtV X X.toNat 0 X with hcdef
    have hcE : c.natAbs < 2 ^ EX := by omega
    have hpot : csqPot (0, X) ≤ EX := by
      unfold csqPot
      refine Nat.size_le.2 (lt_of_le_of_lt ?_ (show X.toNat < 2 ^ EX by omega))
      simp only; omega
    have hcc : (c * c).natAbs < 2 ^ B :=
      natAbs_mono (natAbs_mul_lt hcE hcE) (by omega)
    have hcB : c.natAbs < 2 ^ B := natAbs_mono hcE (by omega)
    have hcsC : (prim.csqrtC X X.toNat 0 X).Cst V S₂ T (3 * EX) 0 1 (· = c) :=
      hcs.cst (prim.meas_csqrtC X _ _ _)
        (by
          calc csqPot (0, X) * (3 * (prim.C * B ^ 2)) ≤ EX * (3 * V) :=
                Nat.mul_le_mul hpot (by omega)
            _ = 3 * EX * V := by ring)
        (by omega)
    have hrest : ((prim.mul c c).run >>=ᶜ fun c2 =>
        if c2 ≤ X then Comp.pure c else prim.subC c 1).Cst V S₂ T 2 0 2 fun _ => True := by
      refine ((prim.cst_mul h hcB hcB).bind_det (m := 1) (a₂ := 1) (k₂ := 0) (n₂ := 1)
        (R := fun _ => True)
        (h.bits_int hcc) (f := fun c2 => if c2 ≤ X then Comp.pure c else prim.subC c 1)
        ?_).mono le_rfl le_rfl
        (by omega) fun _ _ => trivial
      refine cst_ite (fun _ => cst_pure' trivial) fun _ => ?_
      exact (prim.cst_subC h hcB (by simpa using (show (1 : ℕ) < 2 ^ B from
        Nat.one_lt_two_pow (by have := h.one_le; omega)))).weaken fun _ _ => trivial
    exact (hcsC.bind_det (m := 1) (h.bits_int hcB) hrest).mono (by omega) le_rfl (by omega)
      fun _ _ => trivial

end Primitives

namespace DescCtx

variable (prim : Primitives) {B V : ℕ} {S₂ : ℝ≥0∞} {T : ℕ∞}

open _root_.IntegerFactorization.Comp Primitives

theorem natAbs_lt_of_le {x : ℤ} {y : ℕ} {e : ℕ} (h : x.natAbs ≤ y) (hy : y < 2 ^ e) :
    x.natAbs < 2 ^ e := lt_of_le_of_lt h hy

/-- `K = ⌊√⌊4E²/‖v‖²⌋⌋` (`kC`: four `mul`, one `add`, `divC`, `fsqrtC`). -/
theorem cst_kC (h : prim.UnitOK B V) {Ek : ℕ} (hEB : 4 * Ek + 8 ≤ B) {E : ℤ} {v : ℤ × ℤ}
    (hE : E.natAbs < 2 ^ Ek) (hv1 : v.1.natAbs < 2 ^ Ek) (hv2 : v.2.natAbs < 2 ^ Ek) :
    (kC prim E v).Cst V S₂ T (6 * Ek + 17) 0 9 (· = kVal E v) := by
  refine Cst.of_allOut (Comp.allOut_of_out (out_kC prim E v)) ?_
  unfold kC
  have m1 : (v.1 * v.1).natAbs < 2 ^ (2 * Ek) := by
    have := natAbs_mul_lt hv1 hv1; rwa [← two_mul] at this
  have m2 : (v.2 * v.2).natAbs < 2 ^ (2 * Ek) := by
    have := natAbs_mul_lt hv2 hv2; rwa [← two_mul] at this
  have m3 : (v.1 * v.1 + v.2 * v.2).natAbs < 2 ^ (2 * Ek + 1) := natAbs_add_lt m1 m2
  have h4 : (4 : ℤ).natAbs < 2 ^ 3 := by norm_num
  have m4 : (4 * E).natAbs < 2 ^ (3 + Ek) := natAbs_mul_lt h4 hE
  have m5 : (4 * E * E).natAbs < 2 ^ (3 + Ek + Ek) := natAbs_mul_lt m4 hE
  have m6 : (4 * E * E / (v.1 * v.1 + v.2 * v.2)).natAbs < 2 ^ (2 * Ek + 3) :=
    natAbs_mono (natAbs_ediv_lt (b := v.1 * v.1 + v.2 * v.2) m5) (by omega)
  have b1 := h.bits_int (natAbs_mono m1 (by omega))
  have b2 := h.bits_int (natAbs_mono m2 (by omega))
  have b3 := h.bits_int (natAbs_mono m3 (by omega))
  have b4 := h.bits_int (natAbs_mono m4 (by omega))
  have b5 := h.bits_int (natAbs_mono m5 (by omega))
  refine (prim.cst_mul h (natAbs_mono hv1 (by omega)) (natAbs_mono hv1 (by omega))).bind_det_sub
    (m := 1) b1 ?_ (by omega) (by omega) (by omega)
  refine (prim.cst_mul h (natAbs_mono hv2 (by omega)) (natAbs_mono hv2 (by omega))).bind_det_sub
    (m := 1) b2 ?_ (by omega) (by omega) (by omega)
  refine (prim.cst_add h (natAbs_mono m1 (by omega)) (natAbs_mono m2 (by omega))).bind_det_sub
    (m := 1) b3 ?_ (by omega) (by omega) (by omega)
  refine (prim.cst_mul h (natAbs_mono h4 (by omega)) (natAbs_mono hE (by omega))).bind_det_sub
    (m := 1) b4 ?_ (by omega) (by omega) (by omega)
  refine (prim.cst_mul h (natAbs_mono m4 (by omega)) (natAbs_mono hE (by omega))).bind_det_sub
    (m := 1) b5 ?_ (by omega) (by omega) (by omega)
  refine (prim.cst_divC h (natAbs_mono m5 (by omega)) (natAbs_mono m3 (by omega))).bind_det_sub
    (m := 1) (prim.bits_divmod h (natAbs_mono m5 (by omega)) (natAbs_mono m3 (by omega))) ?_
    (by omega) (by omega) (by omega)
  exact (prim.cst_fsqrtC h _ m6 (by omega)).mono (by omega) le_rfl (by omega) fun _ _ => trivial

/-- The sampler's setup `(K₁, K₂)` (`boxSetupC`, two `kC`). -/
theorem cst_boxSetupC (h : prim.UnitOK B V) {Ek : ℕ} (hEB : 4 * Ek + 8 ≤ B) {E : ℤ}
    {v : (ℤ × ℤ) × (ℤ × ℤ)} (hE : E.natAbs < 2 ^ Ek) (hv11 : v.1.1.natAbs < 2 ^ Ek)
    (hv12 : v.1.2.natAbs < 2 ^ Ek) (hv21 : v.2.1.natAbs < 2 ^ Ek)
    (hv22 : v.2.2.natAbs < 2 ^ Ek) (hk : 2 * (kVal E v.1).natAbs + 2 < 2 ^ B)
    (hk' : 2 * (kVal E v.2).natAbs + 2 < 2 ^ B) :
    (boxSetupC prim v E).Cst V S₂ T (12 * Ek + 34) 0 10 (· = (v, (kVal E v.1, kVal E v.2))) := by
  unfold boxSetupC
  have hb1 : Sized.bits (kVal E v.1) ≤ 1 * V := h.bits_int (by omega)
  have hb2 : Sized.bits (kVal E v.2) ≤ 1 * V := h.bits_int (by omega)
  refine (cst_kC prim h hEB hE hv11 hv12).bind_det_sub (m := 1) hb1 ?_ (by omega) (by omega)
    (by omega)
  refine (cst_kC prim h hEB hE hv21 hv22).bind_det_sub (m := 1) hb2 ?_ (by omega) (by omega)
    (by omega)
  exact cst_pure_eq

/-- The magnitudes in Horner's rule after `j` coefficients. -/
theorem horner_mono {A Ew j k : ℕ} (_hA : 1 ≤ A) (hEw : 1 ≤ Ew) (hj : j ≤ k) :
    (j + 2) * A * Ew ^ (j + 1) ≤ (k + 2) * A * Ew ^ (k + 1) :=
  Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.pow_le_pow_right hEw (by omega))

/-- **Homogeneous Horner** (`hornerC`: per coefficient three `mul` and one `add`), with
coefficients `|cf i| ≤ A`, `|a|, |b| ≤ E_w` and `(k + 2) A E_w^{k+1} < 2^B`: `4k` units. -/
theorem cst_hornerC (h : prim.UnitOK B V) (cf : ℕ → ℤ) (a b : ℤ) (k : ℕ) {A Ew : ℕ}
    (hA1 : 1 ≤ A) (hEw : 1 ≤ Ew) (hA : ∀ i, (cf i).natAbs ≤ A) (ha : a.natAbs ≤ Ew)
    (hb : b.natAbs ≤ Ew) (hbig : (k + 2) * A * Ew ^ (k + 1) < 2 ^ B) :
    (prim.hornerC cf a b k (cf k) 1).Cst V S₂ T (4 * k) 0 5 fun _ => True := by
  have hsp := h.space
  set Big := (k + 2) * A * Ew ^ (k + 1) with hBig
  have hle : ∀ j, j ≤ k → (j + 2) * A * Ew ^ (j + 1) ≤ Big := fun j hj => horner_mono hA1 hEw hj
  have hpowle : ∀ j, j ≤ k + 1 → Ew ^ j ≤ Big := fun j hj => by
    calc Ew ^ j ≤ Ew ^ (k + 1) := Nat.pow_le_pow_right hEw hj
      _ = 1 * 1 * Ew ^ (k + 1) := by ring
      _ ≤ Big := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hA1) le_rfl
  have hEwB : Ew ≤ Big := by simpa using hpowle 1 (by omega)
  have hAB : A ≤ Big := by
    calc A = 1 * A * 1 := by ring
      _ ≤ Big := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.one_le_pow _ _ hEw)
  let I : List ℕ → ℤ × ℤ → Prop := fun xs s => xs.length ≤ k ∧
    s.2.natAbs ≤ Ew ^ (k - xs.length) ∧ s.1.natAbs ≤ (k - xs.length + 1) * A * Ew ^ (k - xs.length)
  have hIB : ∀ xs s, I xs s → s.1.natAbs ≤ Big ∧ s.2.natAbs ≤ Big := by
    intro xs s ⟨h1, h2, h3⟩
    refine ⟨h3.trans ?_, h2.trans (hpowle _ (by omega))⟩
    calc (k - xs.length + 1) * A * Ew ^ (k - xs.length)
        ≤ (k - xs.length + 2) * A * Ew ^ (k - xs.length + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.pow_le_pow_right hEw (by omega))
      _ ≤ Big := hle _ (by omega)
  have hbits : ∀ xs s, I xs s → Sized.bits s ≤ 1 * V := fun xs s hs =>
    h.bits_pair (lt_of_le_of_lt (hIB xs s hs).1 hbig) (lt_of_le_of_lt (hIB xs s hs).2 hbig)
  have hit := cst_iterate_gen (V := V) (S₂ := S₂) (T := T) (step := prim.hornerPass cf a b) I
    (a := 4) (k := 0) (n := 4) hbits (fun i xs s hs => by
      obtain ⟨h1, h2, h3⟩ := hs
      simp only [List.length_cons] at h1 h2 h3
      set j := k - (xs.length + 1) with hj
      have hj' : k - xs.length = j + 1 := by omega
      have e1 : (s.2 * b).natAbs ≤ Ew ^ (j + 1) := by
        rw [Int.natAbs_mul, pow_succ]; exact Nat.mul_le_mul h2 hb
      have e2 : (s.1 * a).natAbs ≤ (j + 1) * A * Ew ^ (j + 1) := by
        rw [Int.natAbs_mul, pow_succ, ← mul_assoc]; exact Nat.mul_le_mul h3 ha
      have e3 : (cf i * (s.2 * b)).natAbs ≤ A * Ew ^ (j + 1) := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hA i) e1
      have e4 : (s.1 * a + cf i * (s.2 * b)).natAbs ≤ (j + 2) * A * Ew ^ (j + 1) := by
        refine (Int.natAbs_add_le _ _).trans ?_
        have : (j + 2) * A * Ew ^ (j + 1) = (j + 1) * A * Ew ^ (j + 1) + A * Ew ^ (j + 1) := by
          ring
        omega
      have hj2 : j + 1 ≤ k := by omega
      have l1 : (s.2 * b).natAbs < 2 ^ B := lt_of_le_of_lt (e1.trans (hpowle _ (by omega))) hbig
      have l2 : (s.1 * a).natAbs < 2 ^ B := by
        refine lt_of_le_of_lt (e2.trans ?_) hbig
        exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) le_rfl).trans (hle j (by omega))
      have l3 : (cf i * (s.2 * b)).natAbs < 2 ^ B := by
        refine lt_of_le_of_lt (e3.trans ?_) hbig
        exact (Nat.mul_le_mul (by nlinarith) le_rfl).trans (hle j (by omega))
      have l4 : (s.1 * a + cf i * (s.2 * b)).natAbs < 2 ^ B :=
        lt_of_le_of_lt (e4.trans (hle j (by omega))) hbig
      have hs1 : s.1.natAbs < 2 ^ B := by
        refine lt_of_le_of_lt (h3.trans ?_) hbig
        calc (k - (xs.length + 1) + 1) * A * Ew ^ (k - (xs.length + 1))
            ≤ (j + 2) * A * Ew ^ (j + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
                (Nat.pow_le_pow_right hEw (by omega))
          _ ≤ Big := hle j (by omega)
      have hs2 : s.2.natAbs < 2 ^ B :=
        lt_of_le_of_lt (h2.trans (hpowle _ (by omega))) hbig
      have hcf : (cf i).natAbs < 2 ^ B := lt_of_le_of_lt ((hA i).trans hAB) hbig
      have hbB : b.natAbs < 2 ^ B := lt_of_le_of_lt (hb.trans hEwB) hbig
      have haB : a.natAbs < 2 ^ B := lt_of_le_of_lt (ha.trans hEwB) hbig
      unfold hornerPass
      refine (prim.cst_mul h hs2 hbB).bind_det_sub (m := 1) (h.bits_int l1) ?_ (by omega)
        (by omega) (by omega)
      refine (prim.cst_mul h hs1 haB).bind_det_sub (m := 1) (h.bits_int l2) ?_ (by omega)
        (by omega) (by omega)
      refine (prim.cst_mul h hcf l1).bind_det_sub (m := 1) (h.bits_int l3) ?_ (by omega)
        (by omega) (by omega)
      refine (prim.cst_add h l2 l3).bind_det_sub (m := 1) (h.bits_int l4) ?_ (by omega)
        (by omega) (by omega)
      refine cst_pure' ⟨by omega, ?_, ?_⟩
      · show (s.2 * b).natAbs ≤ Ew ^ (k - xs.length); rw [hj']; exact e1
      · show (s.1 * a + cf i * (s.2 * b)).natAbs ≤ (k - xs.length + 1) * A * Ew ^ (k - xs.length)
        rw [hj']; exact e4)
    (List.range k).reverse (cf k, 1) ⟨by simp, by simp, by simpa using hA k⟩
  simp only [List.length_reverse, List.length_range] at hit
  unfold hornerC
  exact (hit.bind (m := 1) (fun s hs => hbits _ s hs) (fun s _ => cst_pure (Q := fun _ => True)
    trivial)).mono (by omega) (by simp) (by omega) fun _ _ => trivial

variable (X : DescCtx)

/-- The box proposal's outputs pass the box test. -/
theorem allOut_boxPropC (E : ℤ) (bd : BoxData) :
    (X.boxPropC prim E bd).AllOut fun o => ∀ w, o = some (some w) → boxTest E w := by
  unfold boxPropC
  refine Comp.allOut_bind_any fun o₁ => ?_
  rcases o₁ with _ | u₁
  · exact Comp.allOut_pure (by intro a ha; cases ha)
  dsimp only
  refine Comp.allOut_bind_any fun o₂ => ?_
  rcases o₂ with _ | u₂
  · exact Comp.allOut_pure (by intro a ha; cases ha)
  dsimp only
  intro ω o ho a ha
  rw [X.out_boxPtC prim] at ho
  cases ho
  split_ifs at ha with ht
  · cases ha; exact ht
  · cases ha

/-- **One box proposal** (Lemma 3.6(2), PDF p. 24: "`O((ln N)²)` time and deterministic `O(ln N)`
space per proposal"): one unit, for `2K_i + 1 ≤ N`. -/
theorem cst_boxPropC (E : ℤ) (bd : BoxData) (hT : 1 ≤ X.C.P.Tel)
    (hK₁ : 2 * bd.2.1.toNat + 1 ≤ X.C.N) (hK₂ : 2 * bd.2.2.toNat + 1 ≤ X.C.N)
    (hV : 3 * (prim.C * lg X.C.N ^ 2) ≤ V) (hV' : 3 * (prim.C * lg X.C.N) ≤ V) :
    (X.boxPropC prim E bd).Cst V S₂ T 1 0 1 fun o => ∀ w, o = some (some w) → boxTest E w := by
  refine ⟨(X.ok_boxPropC prim E bd).1, ?_, fun ω => ?_⟩
  · refine (X.expTime_boxPropC_le prim E bd hT hK₁ hK₂).trans ?_
    simp only [Nat.cast_zero, zero_mul, add_zero, one_mul]; exact_mod_cast hV
  · obtain ⟨⟨x, q⟩, hx⟩ := Option.isSome_iff_exists.1 ((X.ok_boxPropC prim E bd).2 ω)
    refine ⟨x, q, hx, X.allOut_boxPropC prim E bd ω x (by simp [Comp.out, hx]), ?_⟩
    have := X.space_boxPropC_le prim E bd hT hK₁ hK₂ ω
    simp only [Comp.space, hx, Option.elim_some] at this
    exact le_add_right (this.trans (by exact_mod_cast (show 3 * (prim.C * lg X.C.N) ≤ 1 * V by
      omega)))

/-- **The capped draw `a ∼ Unif(Λ_{q,r_q} ∩ B_q)`** ("capped at `⌈10⁴(L̂₁+1)³⌉` proposals",
PDF p. 38): `T_box` units; its output passes the box test. -/
theorem cst_boxDrawC (h : prim.UnitOK B V) (E : ℤ) (bd : BoxData) (hE0 : 0 ≤ E)
    (hEB : E.natAbs < 2 ^ B) (hT : 1 ≤ X.C.P.Tel)
    (hK₁ : 2 * bd.2.1.toNat + 1 ≤ X.C.N) (hK₂ : 2 * bd.2.2.toNat + 1 ≤ X.C.N)
    (hV : 3 * (prim.C * lg X.C.N ^ 2) ≤ V) (hV' : 3 * (prim.C * lg X.C.N) ≤ V) :
    (X.boxDrawC prim E bd).Cst V S₂ T X.C.P.Tbox 0 2 fun o => ∀ w, o = some w → boxTest E w := by
  have hsp := h.space
  unfold boxDrawC
  refine (cst_capLoop X.C.P.Tbox (fun o => ∀ w, o = some (some w) → boxTest E w)
    (by intro w hw; cases hw) (m := 1) (fun s hs => ?_)
    (X.cst_boxPropC prim E bd hT hK₁ hK₂ hV hV')).mono (by simp) (by simp) le_rfl
    fun o ho w hw => ho w hw w rfl
  rcases s with _ | _ | w
  · show 1 + 0 ≤ 1 * V; omega
  · show 1 + (1 + 0) ≤ 1 * V; omega
  · obtain ⟨t1, t2, t3, t4⟩ := hs w rfl
    have h1 : w.1.natAbs < 2 ^ B := by omega
    have h2 : w.2.natAbs < 2 ^ B := by omega
    have := bits_int_le h1
    have := bits_int_le h2
    show 1 + (1 + (Sized.bits w.1 + Sized.bits w.2)) ≤ 1 * V
    omega

end DescCtx

end IntegerFactorization
