module

public import IntegerFactorization.Sec6.ParamBComp
public import IntegerFactorization.Sec6.EqTtryComp
import IntegerFactorization.AuditAttr

@[expose] public section

/-!
# The tuned pair `(y*, u₀)` from the §2.1 primitives (Lemma 2.8, PDF pp. 11–13)

The step `tunedC` of the capped descent tree (`Sec6/DescentTreeComp.lean`) is charged through the
`tuned` field of `StatedStepCosts`. This file computes `(u₀(X*, Y_k), y*(X*, Y_k))`
(`Params.tuned`) from the stored parameter record `P` and the §2.1 primitives, so the field can be
removed (as `EqTtryComp.lean` did for `E_q` / `T_try`).

Everything is computed at scale `2^{P_log}` on integer numerators, as in `EqTtryComp.lean`:

* `ln̂ x` (`P.lnh`) by `lnDyC` (the numerator `lnDyNum`, `lnDy_eq_num`);
* `Q₀` (`P.Q0`) by the binary search `rootFloorC`;
* `J` (`P.J`) by a bounded `mul` loop (the `eH0C` pattern);
* `Y_k` (`P.Y`), `Y_j` (`P.Yfun`) from `ℓ̂_Q` and `expFloorC`;
* `y_{k,ℓ}` (`P.ygrid`) by `expScaleFloorC` at a negative argument;
* `u₀`, `ℓ*` (`P.u0raw`, `P.ℓstar`) by dyadic ceil/floor-division.

Built bottom-up; the operand-size bundle `Tuned.Coarse` discharges each evaluator's cost
hypothesis from `Params.Spec`. Cost bounds, `Coarse`, the rewiring of `DescCtx.tunedC`, and the
removal of the field remain to be done (`docs/plans/tuned-params-v2.md`).
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open _root_.IntegerFactorization.Comp

namespace Primitives

variable (prim : Primitives)

/-- `⌊a/b⌋` for integers with `b > 0`, by one `divmod` (the quotient `a / b` is `Int.ediv`, which
is the floor when `b > 0`). -/
noncomputable def floorDivIntC (a b : ℤ) (hb : b ≠ 0) : Comp ℤ :=
  (prim.divmod a b hb).run >>=ᶜ fun qr => Comp.pure qr.1

/-- `⌈a/b⌉` for integers with `b > 0`, by one `divmod` and a conditional `add` (mirrors
`ceilDivNatC`). -/
noncomputable def ceilDivIntC (a b : ℤ) (hb : b ≠ 0) : Comp ℤ :=
  (prim.divmod a b hb).run >>=ᶜ fun qr =>
    if qr.2 = 0 then Comp.pure qr.1
    else (prim.add qr.1 1).run >>=ᶜ fun c => Comp.pure c

end Primitives

namespace Tuned

open Primitives FixedPoint

variable (prim : Primitives) (P : Params)

/-! ### Signed division wrappers -/

theorem out_floorDivIntC (a b : ℤ) (hb : b ≠ 0) (ω : ℕ → Bool) :
    (prim.floorDivIntC a b hb).out ω = some (a / b) := by
  unfold Primitives.floorDivIntC
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
  rfl

theorem ok_floorDivIntC (a b : ℤ) (hb : b ≠ 0) : (prim.floorDivIntC a b hb).Ok := by
  unfold Primitives.floorDivIntC
  exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _

/-- Integer `ediv` is the rational floor of the quotient when `b > 0`. -/
theorem ediv_eq_rat_floor (m b : ℤ) (hb : 0 < b) : m / b = ⌊(m : ℚ) / (b : ℚ)⌋ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = (n : ℤ) := ⟨b.toNat, by rw [Int.toNat_of_nonneg hb.le]⟩
  rw [show ((n : ℤ) : ℚ) = ((n : ℕ) : ℚ) by push_cast; ring, Rat.floor_intCast_div_natCast]

/-- `⌊a/b⌋` as a rational floor when `b > 0`. -/
theorem out_floorDivIntC_eq (a b : ℤ) (hb : 0 < b) (ω : ℕ → Bool) :
    (prim.floorDivIntC a b hb.ne').out ω = some (⌊(a : ℚ) / (b : ℚ)⌋) := by
  rw [out_floorDivIntC, ediv_eq_rat_floor a b hb]

theorem out_ceilDivIntC (a b : ℤ) (hb : b ≠ 0) (ω : ℕ → Bool) :
    (prim.ceilDivIntC a b hb).out ω = some (a / b + (if a % b = 0 then 0 else 1)) := by
  unfold Primitives.ceilDivIntC
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
  by_cases hz : (a / b, a % b).2 = 0
  · rw [if_pos hz]
    have hr : a % b = 0 := hz
    simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq, hr, if_pos]
    ring
  · rw [if_neg hz]
    have hr : a % b ≠ 0 := hz
    rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
    simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq, if_neg hr]

theorem ok_ceilDivIntC (a b : ℤ) (hb : b ≠ 0) : (prim.ceilDivIntC a b hb).Ok := by
  unfold Primitives.ceilDivIntC
  refine Comp.ok_bind (DetCost.ok_run _) fun qr => ?_
  split
  · exact Comp.ok_pure _
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _

/-- The integer `a / b + (if a % b = 0 then 0 else 1)` is `⌈a/b⌉` when `b > 0`. -/
theorem ceilDivInt_val (a b : ℤ) (hb : 0 < b) :
    a / b + (if a % b = 0 then 0 else 1) = ⌈(a : ℚ) / (b : ℚ)⌉ := by
  have hceil : ⌈(a : ℚ) / (b : ℚ)⌉ = -((-a) / b) := by
    rw [ediv_eq_rat_floor (-a) b hb, Int.cast_neg, neg_div, Int.floor_neg, neg_neg]
  rw [hceil]
  have h1 := Int.mul_ediv_add_emod a b
  by_cases hr : a % b = 0
  · rw [if_pos hr]; rw [hr] at h1
    have key : (-a) / b = -(a / b) := by
      have heq : (-a) = 0 + b * (-(a / b)) := by linear_combination h1
      rw [heq, Int.add_mul_ediv_left _ _ hb.ne', Int.zero_ediv, zero_add]
    rw [key]; ring
  · rw [if_neg hr]
    have hrpos : 0 < a % b := lt_of_le_of_ne (Int.emod_nonneg a hb.ne') (Ne.symm hr)
    have hml := Int.emod_lt_of_pos a hb
    have key : (-a) / b = -(a / b) - 1 := by
      have heq : (-a) = (b - a % b) + b * (-(a / b) - 1) := by linear_combination h1
      rw [heq, Int.add_mul_ediv_left _ _ hb.ne',
        Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]
    rw [key]; ring

/-- Cost of `floorDivIntC`: one `divmod`, time `2(C E²)`, space `5(E+1) + C E`, under
`a, b` fitting in `E` bits. -/
theorem detB_floorDivIntC {a b : ℤ} {E : ℕ} (hb : b ≠ 0) (hE : 2 ≤ E)
    (ha : a.natAbs < 2 ^ E) (hb' : b.natAbs < 2 ^ E) :
    Comp.DetB (prim.floorDivIntC a b hb) (a / b)
      (2 * (prim.C * E ^ 2)) (5 * (E + 1) + prim.C * E) := by
  have h1 : (a / b).natAbs < 2 ^ E := lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs _ _) ha
  have h2 : (a % b).natAbs < 2 ^ E := by
    have he := Int.emod_lt a hb
    have hn := Int.emod_nonneg a hb
    have h2' : (a % b).natAbs < b.natAbs := by
      have h2'' : ((a % b).natAbs : ℤ) = a % b := Int.natAbs_of_nonneg hn
      have h2''' : ((a % b).natAbs : ℤ) < (b.natAbs : ℤ) := by rw [h2'']; exact he
      exact_mod_cast h2'''
    exact lt_of_lt_of_le h2' hb'.le
  have b1 := LapCost.bits_int_le h1
  have b2 := LapCost.bits_int_le h2
  unfold Primitives.floorDivIntC
  refine (prim.detB_divmod hb (by omega) ha hb').bind_le (t₂ := 0) (s₂ := 0) ?_ ?_ ?_
  · dsimp only
    exact (Comp.detB_pure (a / b)).mono (Nat.zero_le _) (Nat.zero_le _)
  · nlinarith [Nat.zero_le (prim.C * E ^ 2)]
  · change max (prim.C * E) (Sized.bits (a / b) + Sized.bits (a % b) + 0) ≤ 5 * (E + 1) + prim.C * E
    omega

/-- Cost of `ceilDivIntC`: one `divmod` and at most one `add`, time `2(C E²)`,
space `5(E+1) + C E`, under `a, b` fitting in `E` bits. -/
theorem detB_ceilDivIntC {a b : ℤ} {E : ℕ} (hb : b ≠ 0) (hE : 2 ≤ E)
    (ha : a.natAbs < 2 ^ E) (hb' : b.natAbs < 2 ^ E) :
    Comp.DetB (prim.ceilDivIntC a b hb) (a / b + (if a % b = 0 then 0 else 1))
      (2 * (prim.C * E ^ 2)) (5 * (E + 1) + prim.C * E) := by
  have h1 : (a / b).natAbs < 2 ^ E := lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs _ _) ha
  have h2 : (a % b).natAbs < 2 ^ E := by
    have he := Int.emod_lt a hb
    have hn := Int.emod_nonneg a hb
    have h2' : (a % b).natAbs < b.natAbs := by
      have h2'' : ((a % b).natAbs : ℤ) = a % b := Int.natAbs_of_nonneg hn
      have h2''' : ((a % b).natAbs : ℤ) < (b.natAbs : ℤ) := by rw [h2'']; exact he
      exact_mod_cast h2'''
    exact lt_of_lt_of_le h2' hb'.le
  have b1 := LapCost.bits_int_le h1
  have b2 := LapCost.bits_int_le h2
  by_cases hz : (a / b, a % b).2 = 0
  · have hdet : Comp.DetB (prim.ceilDivIntC a b hb) (a / b)
        (2 * (prim.C * E ^ 2)) (5 * (E + 1) + prim.C * E) := by
      unfold Primitives.ceilDivIntC
      refine (prim.detB_divmod hb (by omega) ha hb').bind_le (t₂ := prim.C * E ^ 2) (s₂ := 0)
        ?_ ?_ ?_
      · dsimp only
        rw [if_pos hz]
        exact (Comp.detB_pure (a / b)).mono (Nat.zero_le _) (Nat.zero_le _)
      · nlinarith [Nat.zero_le (prim.C * E ^ 2)]
      · change max (prim.C * E) (Sized.bits (a / b) + Sized.bits (a % b) + 0)
          ≤ 5 * (E + 1) + prim.C * E
        omega
    exact hdet.of_out (fun ω => out_ceilDivIntC prim a b hb ω)
  · have hdet : Comp.DetB (prim.ceilDivIntC a b hb) (a / b + 1)
        (2 * (prim.C * E ^ 2)) (5 * (E + 1) + prim.C * E) := by
      unfold Primitives.ceilDivIntC
      refine (prim.detB_divmod hb (by omega) ha hb').bind_le (t₂ := prim.C * E ^ 2)
        (s₂ := 3 * (E + 1) + prim.C * E) ?_ ?_ ?_
      · dsimp only
        rw [if_neg hz]
        refine (prim.detB_add (by omega) h1
            (by simpa using Nat.one_lt_two_pow (show E ≠ 0 by omega))).bind_le
          (t₂ := 0) (s₂ := E + 1)
          ((Comp.detB_pure (a / b + 1)).mono (Nat.zero_le _) (Nat.zero_le _)) ?_ ?_
        · exact (Nat.add_zero (prim.C * E ^ 2)).le
        · have hb3 : Sized.bits (a / b + 1) ≤ 2 * E := by
            show ((a / b + 1).natAbs).size + 1 ≤ 2 * E
            have ha1 : (a / b + 1).natAbs ≤ (a / b).natAbs + 1 := Int.natAbs_add_le _ _
            have hle : (a / b + 1).natAbs ≤ 2 ^ E := le_trans ha1 (by omega)
            have ha2 : (a / b + 1).natAbs < 2 ^ (E + 1) :=
              lt_of_le_of_lt hle (Nat.pow_lt_pow_right (by norm_num) (by omega))
            have ha3 : ((a / b + 1).natAbs).size ≤ E + 1 := Nat.size_le.2 ha2
            omega
          change max (prim.C * E) (Sized.bits (a / b + 1) + (E + 1)) ≤ 3 * (E + 1) + prim.C * E
          omega
      · nlinarith [Nat.zero_le (prim.C * E ^ 2)]
      · change max (prim.C * E)
          (Sized.bits (a / b) + Sized.bits (a % b) + (3 * (E + 1) + prim.C * E))
            ≤ 5 * (E + 1) + prim.C * E
        omega
    exact hdet.of_out (fun ω => out_ceilDivIntC prim a b hb ω)

/-! ### `ln̂ x` (the keystone): `P.lnh x = lnDyNum P_log x.num x.den / 2^{P_log}` -/

/-- `ln̂ x` as the integer numerator `lnDyNum P_log x.num x.den` at scale `2^{P_log}`, by `lnDyC`
(`L` is the bit budget of the binary-search on the integer part). For `x ≥ 1` the rational value
is `P.lnh x = (lnhC / 2^{P_log} : ℚ)` (`lnhC_eq`). -/
@[glue_allow Params.Plog rPrec]
noncomputable def lnhC (x : ℚ) (L : ℕ) : Comp ℤ :=
  prim.lnDyC P.Plog x.num (x.den : ℤ) (by exact_mod_cast x.den_nz) L

theorem ok_lnhC (x : ℚ) (L : ℕ) : (Tuned.lnhC prim P x L).Ok := by
  unfold lnhC; exact prim.ok_lnDyC _ _ _ _ _

/-- The value bridge: for `x ≥ 1`, `P.lnh x = lnDyNum P_log x.num x.den / 2^{P_log}` (`lnhC`'s
numerator, scaled). -/
theorem lnhC_eq (x : ℚ) (hx : 1 ≤ x) :
    ((FixedPoint.lnDyNum P.Plog x.num.toNat x.den : ℤ) : ℚ) / 2 ^ P.Plog = P.lnh x := by
  rw [Params.lnh, FixedPoint.lnDy_eq_num hx]

/-- **`lnhC`**: value `lnDyNum P_log x.num x.den`, same cost as `detB_lnDyC`, under the operand
bound `LnFixBound` and the rounding-headroom `hRh` for `x.num / x.den` (discharged by `Coarse`). -/
theorem detB_lnhC {x : ℚ} (hx : 0 ≤ x.num) {L E : ℕ}
    (huL : x.num.toNat < 2 ^ L) (hvL : x.den < 2 ^ L) (hLE : L + 2 ≤ E)
    (hlf : LnFixBound (lnPrec P.Plog x.num.toNat x.den) x.num.toNat x.den E)
    (hRh : (((lnFix (lnPrec P.Plog x.num.toNat x.den) x.num.toNat x.den : ℕ) : ℤ) +
      2 ^ (lnPrec P.Plog x.num.toNat x.den - P.Plog - 1)).natAbs < 2 ^ E) :
    DetB (Tuned.lnhC prim P x L) (FixedPoint.lnDyNum P.Plog x.num.toNat x.den)
      ((3 * L + 16 * lnPrec P.Plog x.num.toNat x.den + 16) * (prim.C * E ^ 2))
      (23 * (E + 1) + prim.C * E) := by
  have hdn : ((x.den : ℕ) : ℤ) ≠ 0 := by exact_mod_cast x.den_nz
  have hcnum : x.num = ((x.num.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hx).symm
  have hmain := prim.detB_lnDyC (P := P.Plog) (U := x.num.toNat) (V := x.den) hdn
    (L := L) (E := E) (Nat.one_le_iff_ne_zero.2 x.den_nz) huL hvL hLE hlf hRh
  unfold lnhC
  rw [hcnum]
  exact hmain

/-! ### The coarse operand bound for `lnhC` at a scale `u/v < 2^k`

`detB_lnhC` needs `LnFixBound` and the rounding headroom `hRh`. `ParamBComp` discharges these for
the two fixed scales of the `B(N₂)` chain (`lnFixBound_one`/`two`, `lnFixRh_one`/`two`); the `tuned`
step needs them for the descent scales `X* = num/den` and `Y_k`, so we prove them once, generically
in the bit length `k` of the scale and the coarse exponent `E`. The single hypothesis
`(k + 2)(2 W + 1) < E` (`W = lnPrec P u v`) dominates every operand of `lnFixC`: the worst is the
denominator of the main `atanh`, `(2W+1)(u + 2^m v + 1)^{2W+1} < 2^{(k+2)(2W+1)}`. -/

/-- **`LnFixBound` at a generic scale**: for `1 ≤ v ≤ u < 2^k` and a coarse `E` with
`(k + 2)(2 lnPrec P u v + 1) < E`, every operand of `lnFixC (lnPrec P u v) u v` stays below `2^E`
(so `detB_lnFixC`/`detB_lnhC` apply). -/
theorem lnFixBound_gen {P u v k E : ℕ} (hv : 1 ≤ v) (hvu : v ≤ u) (hu : u < 2 ^ k)
    (hE : (k + 2) * (2 * FixedPoint.lnPrec P u v + 1) < E) :
    LnFixBound (FixedPoint.lnPrec P u v) u v E := by
  set W := FixedPoint.lnPrec P u v with hWdef
  set m := FixedPoint.log2Floor u v with hmdef
  obtain ⟨hbu, htop⟩ := FixedPoint.log2Floor_spec hv hvu
  rw [← hmdef] at hbu htop
  have hu1 : 1 ≤ u := le_trans hv hvu
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exfalso; rw [pow_zero] at hu; omega
    · exact h
  have hW10 : 10 ≤ W := by rw [hWdef]; unfold FixedPoint.lnPrec; omega
  have h2mu : 2 ^ m ≤ u := le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < v)) hbu
  have hmk : m < k := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt h2mu hu)
  -- the single dominating inequality, in the two omega atoms `k*(2W+1)` and `(2W+1)`
  have hE2 : k * (2 * W + 1) + 2 * (2 * W + 1) < E := by
    have he : (k + 2) * (2 * W + 1) = k * (2 * W + 1) + 2 * (2 * W + 1) := by ring
    rw [he] at hE; exact hE
  have hkA : k ≤ k * (2 * W + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hSA : 2 * W + 1 ≤ k * (2 * W + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have h2kA : 2 * k ≤ k * (2 * W + 1) := by
    have h := Nat.mul_le_mul (le_refl k) (show 2 ≤ 2 * W + 1 by omega); omega
  have hk1S : (k + 1) * (2 * W + 1) = k * (2 * W + 1) + (2 * W + 1) := by ring
  -- scale bounds on the main atanh operands `a = u - 2^m v`, `b = u + 2^m v`
  have haLt : u - 2 ^ m * v < 2 ^ k := lt_of_le_of_lt (Nat.sub_le u _) hu
  have h2k1 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hbLt : u + 2 ^ m * v < 2 ^ (k + 1) := by omega
  have h4k : (2 : ℕ) ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
  refine { hv := hv, hvu := hvu, hW := ?_, ops := ?_, one := ?_, main := ?_, sum := ?_ }
  · omega
  · refine lt_of_lt_of_le (show 2 ^ m * v + u + 1 < 2 ^ (k + 2) by omega)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  · refine { hb := by norm_num, hW := by omega, aE := ?_, bE := ?_, num := ?_, den := ?_ }
    · exact lt_of_lt_of_le (show (1 : ℕ) * 1 + 1 < 2 ^ 2 by norm_num)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (show (3 : ℕ) * 3 + 3 < 2 ^ 4 by norm_num)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact mul_lt_two_pow₃ (le_refl (2 ^ W))
        (pow_le_two_pow (show (1 : ℕ) + 1 ≤ 2 ^ 1 by norm_num) (2 * W + 1))
        (le_two_pow (W + 1)) (by omega)
    · exact mul_lt_two_pow₂ (le_two_pow (2 * W + 1))
        (pow_le_two_pow (show (3 : ℕ) + 1 ≤ 2 ^ 2 by norm_num) (2 * W + 1)) (by omega)
  · refine { hb := by omega, hW := by omega, aE := ?_, bE := ?_, num := ?_, den := ?_ }
    · have he : (u - 2 ^ m * v) * (u - 2 ^ m * v) + (u - 2 ^ m * v)
          = (u - 2 ^ m * v) * ((u - 2 ^ m * v) + 1) := by ring
      rw [he]
      exact mul_lt_two_pow₂ haLt.le (show u - 2 ^ m * v + 1 ≤ 2 ^ k by omega) (by omega)
    · have he : (u + 2 ^ m * v) * (u + 2 ^ m * v) + (u + 2 ^ m * v)
          = (u + 2 ^ m * v) * ((u + 2 ^ m * v) + 1) := by ring
      rw [he]
      exact mul_lt_two_pow₂ hbLt.le (show u + 2 ^ m * v + 1 ≤ 2 ^ (k + 1) by omega) (by omega)
    · exact mul_lt_two_pow₃ (le_refl (2 ^ W))
        (pow_le_two_pow (show u - 2 ^ m * v + 1 ≤ 2 ^ k by omega) (2 * W + 1))
        (le_two_pow (W + 1)) (by omega)
    · exact mul_lt_two_pow₂ (le_two_pow (2 * W + 1))
        (pow_le_two_pow (show u + 2 ^ m * v + 1 ≤ 2 ^ (k + 1) by omega) (2 * W + 1))
        (by rw [hk1S]; omega)
  · exact mul_lt_two_pow₂ (le_refl (2 ^ (W + 1)))
      (le_trans (show m + 1 ≤ k by omega) (le_two_pow k)) (by omega)

/-- **The rounding headroom at a generic scale**: `lnFix (lnPrec P u v) u v + 2^{W-P-1}` stays
below `2^E` under the same hypothesis as `lnFixBound_gen`. -/
theorem lnFixRh_gen {P u v k E : ℕ} (hv : 1 ≤ v) (hvu : v ≤ u) (hu : u < 2 ^ k)
    (hE : (k + 2) * (2 * FixedPoint.lnPrec P u v + 1) < E) :
    (((FixedPoint.lnFix (FixedPoint.lnPrec P u v) u v : ℕ) : ℤ) +
      2 ^ (FixedPoint.lnPrec P u v - P - 1)).natAbs < 2 ^ E := by
  set W := FixedPoint.lnPrec P u v with hWdef
  set m := FixedPoint.log2Floor u v with hmdef
  obtain ⟨hbu, htop⟩ := FixedPoint.log2Floor_spec hv hvu
  rw [← hmdef] at hbu htop
  have hu1 : 1 ≤ u := le_trans hv hvu
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exfalso; rw [pow_zero] at hu; omega
    · exact h
  have hW10 : 10 ≤ W := by rw [hWdef]; unfold FixedPoint.lnPrec; omega
  have h2mu : 2 ^ m ≤ u := le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < v)) hbu
  have hmk : m < k := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt h2mu hu)
  have hE2 : k * (2 * W + 1) + 2 * (2 * W + 1) < E := by
    have he : (k + 2) * (2 * W + 1) = k * (2 * W + 1) + 2 * (2 * W + 1) := by ring
    rw [he] at hE; exact hE
  have hkA : k ≤ k * (2 * W + 1) := Nat.le_mul_of_pos_right _ (by omega)
  -- `lnFix W u v ≤ 2^{W+1}(m+1) ≤ 2^{W+k+2}`, and `2^{W-P-1} ≤ 2^{W+k+2}`
  have hfix : FixedPoint.lnFix W u v ≤ 2 ^ (W + 1) * (m + 1) := FixedPoint.lnFix_le hv hvu
  have hm1 : m + 1 ≤ 2 ^ (k + 1) := le_trans (by omega : m + 1 ≤ k + 1) (le_two_pow (k + 1))
  have h1 : 2 ^ (W + 1) * (m + 1) ≤ 2 ^ (W + 1) * 2 ^ (k + 1) :=
    Nat.mul_le_mul_left _ hm1
  have hcomb : 2 ^ (W + 1) * 2 ^ (k + 1) = 2 ^ (W + k + 2) := by rw [← pow_add]; congr 1; omega
  have h2 : (2 : ℕ) ^ (W - P - 1) < 2 ^ (W + k + 2) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hi : 0 < (2 : ℕ) ^ (W + k + 2) := Nat.two_pow_pos _
  have hsum : FixedPoint.lnFix W u v + 2 ^ (W - P - 1) < 2 ^ (W + k + 3) := by
    have h5 : (2 : ℕ) ^ (W + k + 3) = 2 * 2 ^ (W + k + 2) := by rw [pow_succ]; ring
    omega
  have hcast : ((FixedPoint.lnFix W u v : ℕ) : ℤ) + 2 ^ (W - P - 1)
      = ((FixedPoint.lnFix W u v + 2 ^ (W - P - 1) : ℕ) : ℤ) := by push_cast; ring
  rw [hcast, Int.natAbs_natCast]
  exact lt_of_lt_of_le hsum (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- **`lnhC` at a coarse `E`**: packages `lnFixBound_gen`/`lnFixRh_gen` into the hypotheses of
`detB_lnhC`. For `1 ≤ x` (so `x.den ≤ x.num.toNat`), reduced numerator below `2^k`, and coarse `E`
with `(k+2)(2 lnPrec P_log x.num x.den + 1) < E`. -/
theorem detB_lnhC_coarse {x : ℚ} {L k E : ℕ} (hx1 : 1 ≤ x)
    (huk : x.num.toNat < 2 ^ k)
    (huL : x.num.toNat < 2 ^ L) (hvL : x.den < 2 ^ L) (hLE : L + 2 ≤ E)
    (hbig : (k + 2) * (2 * FixedPoint.lnPrec P.Plog x.num.toNat x.den + 1) < E) :
    DetB (Tuned.lnhC prim P x L) (FixedPoint.lnDyNum P.Plog x.num.toNat x.den)
      ((3 * L + 16 * FixedPoint.lnPrec P.Plog x.num.toNat x.den + 16) * (prim.C * E ^ 2))
      (23 * (E + 1) + prim.C * E) := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hnum0 : 0 ≤ x.num := (Rat.num_pos.mpr hxpos).le
  have hv1 : 1 ≤ x.den := Nat.one_le_iff_ne_zero.mpr x.den_nz
  have hden0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hxd : x * (x.den : ℚ) = (x.num : ℚ) := by
    rw [eq_comm, ← div_eq_iff hden0]; exact Rat.num_div_den x
  have hvu : x.den ≤ x.num.toNat := by
    have hdQ : (0 : ℚ) ≤ (x.den : ℚ) := by positivity
    have h1 : (x.den : ℚ) ≤ (x.num : ℚ) :=
      calc (x.den : ℚ) = 1 * x.den := (one_mul _).symm
        _ ≤ x * x.den := mul_le_mul_of_nonneg_right hx1 hdQ
        _ = x.num := hxd
    have h2 : (x.den : ℤ) ≤ x.num := by exact_mod_cast h1
    have hcast := Int.toNat_of_nonneg hnum0
    omega
  exact detB_lnhC prim P hnum0 huL hvL hLE
    (lnFixBound_gen hv1 hvu huk hbig) (lnFixRh_gen hv1 hvu huk hbig)

/-! ### The coarse operand bound for the `expDy` scaling series (`ygridC`)

`detB_ygridC` needs a `ScaleBound` for the truncated `exp` series. As with `LnFixBound`, we prove it
generically in the bit lengths of the operands `W, c, d, n` (and the scaling factors `an, ad`), so
the `ygrid` call instantiates it. The new ingredient over `lnFixBound_gen` is the factorial in the
series denominator, bounded by `n! ≤ n^n ≤ 2^{kn · n}` (`Nat.factorial_le_pow`). -/

/-- **`ExpBound` at generic operand sizes.** `c + 1 ≤ 2^kc`, `d + 1 ≤ 2^kd`, `n ≤ nB`,
`n + 1 ≤ 2^kn`, with a coarse `E` dominating each series bound. -/
theorem expBound_gen {W c d n E nB kc kd kn : ℕ}
    (hd1 : 1 ≤ d) (hWE : W + 2 ≤ E)
    (hc : c + 1 ≤ 2 ^ kc) (hd : d + 1 ≤ 2 ^ kd) (hn : n ≤ nB) (hn1 : n + 1 ≤ 2 ^ kn)
    (hcE : kc ≤ E) (hdE : kd ≤ E)
    (hnumE : W + kc * nB + kn < E) (hdenE : kd * nB + kn * nB + kn < E) :
    ExpBound W c d n E := by
  have hkcn : kc * n ≤ kc * nB := Nat.mul_le_mul_left _ hn
  have hkdn : kd * n ≤ kd * nB := Nat.mul_le_mul_left _ hn
  have hknn : kn * n ≤ kn * nB := Nat.mul_le_mul_left _ hn
  have hnpow : n ≤ 2 ^ kn := by omega
  refine { hd := hd1, hW := hWE, cE := ?_, dE := ?_, num := ?_, den := ?_ }
  · exact lt_of_lt_of_le (by omega : c < 2 ^ kc) (Nat.pow_le_pow_right (by norm_num) hcE)
  · exact lt_of_lt_of_le (by omega : d < 2 ^ kd) (Nat.pow_le_pow_right (by norm_num) hdE)
  · exact mul_lt_two_pow₃ (le_refl (2 ^ W)) (pow_le_two_pow hc n) hn1 (by omega)
  · exact mul_lt_two_pow₃ (pow_le_two_pow hd n)
      (le_trans (Nat.factorial_le_pow n) (pow_le_two_pow hnpow n)) hn1 (by omega)

/-- `expSum + 2^W ≤ 2 (2^W (c+1)^n (n+1))`: the scaling-series sum bound (from `expSum_le`). -/
theorem expSum_add_pow_le (W c d n : ℕ) :
    FixedPoint.expSum W c d n + 2 ^ W ≤ 2 * (2 ^ W * (c + 1) ^ n * (n + 1)) := by
  have h1 := Primitives.expSum_le W c d n
  have h2 : 2 ^ W ≤ 2 ^ W * (c + 1) ^ n :=
    Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have h3 : n * (2 ^ W * (c + 1) ^ n) ≤ 2 ^ W * (c + 1) ^ n * (n + 1) := by
    have h0 : 0 ≤ 2 ^ W * (c + 1) ^ n := by positivity
    simpa [mul_comm] using mul_le_mul_of_nonneg_right (Nat.le_succ n) h0
  have h5 : 2 ^ W ≤ 2 ^ W * (c + 1) ^ n * (n + 1) :=
    le_trans h2 (Nat.le_mul_of_pos_right _ (by omega))
  omega

/-- **`ScaleBound` at generic operand sizes.** Builds `ExpBound` internally and bounds the scaled
numerator/denominator. `an + 1 ≤ 2^ka`, `ad + 1 ≤ 2^kad`. -/
theorem scaleBound_gen {W c d n E nB kc kd kn an ad ka kad : ℕ}
    (hd1 : 1 ≤ d) (hn1pos : 1 ≤ n) (had1 : 1 ≤ ad) (hWE : W + 2 ≤ E)
    (hc : c + 1 ≤ 2 ^ kc) (hd : d + 1 ≤ 2 ^ kd) (hn : n ≤ nB) (hn1 : n + 1 ≤ 2 ^ kn)
    (han : an + 1 ≤ 2 ^ ka) (had : ad + 1 ≤ 2 ^ kad)
    (hcE : kc ≤ E) (hdE : kd ≤ E) (hanE : ka ≤ E) (hadE : kad ≤ E)
    (hnumE : W + kc * nB + kn < E) (hdenE : kd * nB + kn * nB + kn < E)
    (hsnumE : ka + 1 + (W + kc * nB + kn) < E) (hsdenE : kad + 1 + (W + kc * nB + kn) < E) :
    ScaleBound W c d n E an ad := by
  have hP : 2 ^ W * (c + 1) ^ n * (n + 1) ≤ 2 ^ (W + kc * nB + kn) := by
    have hb1 : (c + 1) ^ n ≤ 2 ^ (kc * nB) :=
      le_trans (pow_le_two_pow hc n) (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hn))
    have hb2 : n + 1 ≤ 2 ^ kn := hn1
    calc 2 ^ W * (c + 1) ^ n * (n + 1) ≤ 2 ^ W * 2 ^ (kc * nB) * 2 ^ kn :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hb1) hb2
      _ = 2 ^ (W + kc * nB + kn) := by rw [← pow_add, ← pow_add]
  have hsum := expSum_add_pow_le W c d n
  have key : ∀ a ha : ℕ, a + 1 ≤ 2 ^ ha → ha + 1 + (W + kc * nB + kn) < E →
      a * (FixedPoint.expSum W c d n + 2 ^ W) < 2 ^ E := by
    intro a ha hab habE
    have h1 : a * (FixedPoint.expSum W c d n + 2 ^ W)
        ≤ 2 ^ (ha + 1) * 2 ^ (W + kc * nB + kn) := by
      calc a * (FixedPoint.expSum W c d n + 2 ^ W)
            ≤ a * (2 * (2 ^ W * (c + 1) ^ n * (n + 1))) := Nat.mul_le_mul_left _ hsum
        _ = 2 * a * (2 ^ W * (c + 1) ^ n * (n + 1)) := by ring
        _ ≤ 2 ^ (ha + 1) * 2 ^ (W + kc * nB + kn) :=
            Nat.mul_le_mul (by rw [pow_succ]; omega) hP
    exact lt_of_le_of_lt h1 (by rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
  refine ⟨expBound_gen hd1 hWE hc hd hn hn1 hcE hdE hnumE hdenE, hn1pos, had1, ?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by omega : an < 2 ^ ka) (Nat.pow_le_pow_right (by norm_num) hanE)
  · exact lt_of_lt_of_le (by omega : ad < 2 ^ kad) (Nat.pow_le_pow_right (by norm_num) hadE)
  · exact key an ka han hsnumE
  · exact key ad kad had hsdenE

/-! ### `Q₀ = max{q : 4 q^{2 r₀} ≤ N}` by the integer root `rootFloorC (2 r₀) ⌊N/4⌋` -/

/-- `Q₀` is the integer `2r₀`-th root of `⌊N/4⌋` (`4 q^{2r₀} ≤ N ⟺ q^{2r₀} ≤ ⌊N/4⌋`). -/
theorem Q0_eq_rootFloor (hr : 1 ≤ P.r0) (hN : 4 ≤ P.N) :
    P.Q0 = rootFloor (2 * P.r0) (P.N / 4) := by
  refine rootFloor_eq_of_spec (by omega) ?_ ?_
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    have := P.Q0_spec hN; omega
  · rw [Nat.div_lt_iff_lt_mul (by norm_num)]
    have := P.Q0_succ hr; omega

/-- `Q₀` from the §2.1 primitives: `⌊N/4⌋` by one `divmod`, then the binary-search root
`rootFloorC (2 r₀)`. -/
noncomputable def Q0C (L : ℕ) : Comp ℤ :=
  (prim.divmod (P.N : ℤ) 4 (by norm_num)).run >>=ᶜ fun qr =>
  prim.rootFloorC (2 * P.r0) qr.1 L

theorem ok_Q0C (L : ℕ) : (Tuned.Q0C prim P L).Ok := by
  unfold Q0C
  exact Comp.ok_bind (DetCost.ok_run _) fun _ => prim.ok_rootFloorC _ _ _

/-- The quotient `(N : ℤ)/4` has `toNat = N/4`. -/
theorem N_ediv_four_toNat : ((P.N : ℤ) / 4).toNat = P.N / 4 := by
  have h : ((P.N : ℤ) / 4) = ((P.N / 4 : ℕ) : ℤ) := by rw [Int.natCast_ediv]; norm_num
  rw [h, Int.toNat_natCast]

theorem out_Q0C (L : ℕ) (hr : 1 ≤ P.r0) (hN : 4 ≤ P.N)
    (hAL : (P.N : ℤ) / 4 < 2 ^ (L * (2 * P.r0))) (ω : ℕ → Bool) :
    (Tuned.Q0C prim P L).out ω = some ((P.Q0 : ℕ) : ℤ) := by
  unfold Q0C
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some,
    EqTtry.FixedPoint.out_rootFloorC prim (by omega) (by positivity) hAL]
  rw [N_ediv_four_toNat, ← Q0_eq_rootFloor P hr hN]

/-! ### `y_{k,ℓ} = ⌊(max 1 Y_k) · expDy P_log (−ℓ/(10 u_cap))⌋` by `expScaleFloorC` -/

/-- The (negative) exponent of the tuned grid at offset `ℓ`. -/
noncomputable def ygT (ℓ : ℕ) : ℚ := -((ℓ : ℚ) / (10 * P.ucap))

/-- `y_{k,ℓ}` from the §2.1 primitives: the scaled exponential `expScaleFloorC` at the negative
argument `ygT ℓ`, numerator `max 1 Y_k` and denominator `1`. -/
@[glue_allow HAdd.hAdd@Nat rPrec, glue_allow FixedPoint.expM rPrec,
  glue_allow FixedPoint.expW rPrec, glue_allow Params.Plog rPrec, glue_allow Tuned.ygT rYgArg,
  glue_allow Neg.neg@Rat rYgArg, glue_allow Max.max@Nat rGuard]
noncomputable def ygridC (yk ℓ : ℕ) : Comp ℤ :=
  prim.expScaleFloorC (expW P.Plog (ygT P ℓ)) ((-(ygT P ℓ)).num.toNat : ℤ) ((-(ygT P ℓ)).den : ℤ)
    (expM (ygT P ℓ) + expW P.Plog (ygT P ℓ) + 2) ((max 1 yk : ℕ) : ℤ) ((1 : ℕ) : ℤ) true

theorem ok_ygridC (yk ℓ : ℕ) : (Tuned.ygridC prim P yk ℓ).Ok := by
  unfold ygridC; exact prim.ok_expScaleFloorC _ _ _ _ _ _ _

/-- The raw tuned-grid value; equals `P.ygrid k ℓ` when `yk = P.Y k`. -/
noncomputable def ygridVal (yk ℓ : ℕ) : ℕ :=
  ⌊((max 1 yk : ℕ) : ℚ) * FixedPoint.expDy P.Plog (ygT P ℓ)⌋₊

theorem ygridVal_eq (k ℓ : ℕ) : ygridVal P (P.Y k) ℓ = P.ygrid k ℓ := by
  unfold ygridVal ygT Params.ygrid
  rw [Nat.cast_max, Nat.cast_one]

/-- `ygridC`'s value is `ygridVal`, cost from `detB_expScaleFloorC`, under the scaling operand
bound (and `ℓ > 0`, `u_cap > 0`, so the exponent is negative). -/
theorem detB_ygridC {yk ℓ E : ℕ} (hℓ : 0 < ℓ) (huc : 0 < P.ucap)
    (hsc : ScaleBound (expW P.Plog (ygT P ℓ)) (-(ygT P ℓ)).num.toNat (-(ygT P ℓ)).den
      (expM (ygT P ℓ) + expW P.Plog (ygT P ℓ) + 2) E (max 1 yk) 1) :
    DetB (Tuned.ygridC prim P yk ℓ) ((ygridVal P yk ℓ : ℕ) : ℤ)
      ((2 * expW P.Plog (ygT P ℓ) + 6 * (expM (ygT P ℓ) + expW P.Plog (ygT P ℓ) + 2) + 3)
        * (prim.C * E ^ 2)) (12 * (E + 1) + prim.C * E) := by
  have ht : ¬ (0 ≤ ygT P ℓ) := by
    unfold ygT
    rw [neg_nonneg, not_le]
    have h10 : (0 : ℚ) < 10 * P.ucap := by
      have : (0 : ℚ) < (P.ucap : ℚ) := by exact_mod_cast huc
      linarith
    exact div_pos (by exact_mod_cast hℓ) h10
  have hmain := prim.detB_expScaleFloorC hsc true
  have hexp : FixedPoint.expSumAt P.Plog (ygT P ℓ)
      = expSum (expW P.Plog (ygT P ℓ)) (-(ygT P ℓ)).num.toNat (-(ygT P ℓ)).den
        (expM (ygT P ℓ) + expW P.Plog (ygT P ℓ) + 2) := by
    unfold FixedPoint.expSumAt
    rw [abs_of_neg (lt_of_not_ge ht)]
  have hgrid : ygridVal P yk ℓ = (((max 1 yk : ℕ) : ℤ) * 2 ^ expW P.Plog (ygT P ℓ) /
      (((1 : ℕ) : ℤ) * ((expSum (expW P.Plog (ygT P ℓ)) (-(ygT P ℓ)).num.toNat (-(ygT P ℓ)).den
        (expM (ygT P ℓ) + expW P.Plog (ygT P ℓ) + 2) : ℕ) : ℤ))).toNat := by
    unfold ygridVal
    rw [show ((max 1 yk : ℕ) : ℚ) * FixedPoint.expDy P.Plog (ygT P ℓ)
        = (((max 1 yk : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) * FixedPoint.expDy P.Plog (ygT P ℓ) by
      rw [Nat.cast_one, div_one]]
    rw [FixedPoint.scaleFloor_neg (P := P.Plog) ht (max 1 yk) 1, hexp]
  unfold ygridC
  refine hmain.of_eq ?_
  simp only [if_true]
  rw [hgrid, Int.toNat_of_nonneg (by apply Int.ediv_nonneg (by positivity); positivity)]

/-- **`ygridC` at a coarse `E`** (the `ℓ > 0` branch): packages `scaleBound_gen` into `detB_ygridC`.
Derives `1 ≤ den`, `1 ≤ n`, and the `ad = 1` data internally; the scale bit-bounds on `expW`,
the reduced `num.toNat`/`den` of `ygT`, `n` and `max 1 yk` are the caller's obligations (discharged
by `Coarse` from `ℓ`, `u_cap`, `P_log`). -/
theorem detB_ygridC_coarse {yk ℓ E nB kc kd kn ka : ℕ} (hℓ : 0 < ℓ) (huc : 0 < P.ucap)
    (hc : (-(ygT P ℓ)).num.toNat + 1 ≤ 2 ^ kc) (hd : (-(ygT P ℓ)).den + 1 ≤ 2 ^ kd)
    (hn : expM (ygT P ℓ) + expW P.Plog (ygT P ℓ) + 2 ≤ nB)
    (hn1 : expM (ygT P ℓ) + expW P.Plog (ygT P ℓ) + 2 + 1 ≤ 2 ^ kn)
    (han : max 1 yk + 1 ≤ 2 ^ ka) (hWE : expW P.Plog (ygT P ℓ) + 2 ≤ E)
    (hcE : kc ≤ E) (hdE : kd ≤ E) (hanE : ka ≤ E) (h1E : 1 ≤ E)
    (hnumE : expW P.Plog (ygT P ℓ) + kc * nB + kn < E)
    (hdenE : kd * nB + kn * nB + kn < E)
    (hsnumE : ka + 1 + (expW P.Plog (ygT P ℓ) + kc * nB + kn) < E)
    (hsdenE : 1 + 1 + (expW P.Plog (ygT P ℓ) + kc * nB + kn) < E) :
    DetB (Tuned.ygridC prim P yk ℓ) ((ygridVal P yk ℓ : ℕ) : ℤ)
      ((2 * expW P.Plog (ygT P ℓ) + 6 * (expM (ygT P ℓ) + expW P.Plog (ygT P ℓ) + 2) + 3)
        * (prim.C * E ^ 2)) (12 * (E + 1) + prim.C * E) :=
  detB_ygridC prim P hℓ huc
    (scaleBound_gen (d := (-(ygT P ℓ)).den) (ad := 1) (kad := 1)
      (Nat.one_le_iff_ne_zero.mpr (-(ygT P ℓ)).den_nz) (by omega) le_rfl hWE
      hc hd hn hn1 han (by norm_num) hcE hdE hanE h1E hnumE hdenE hsnumE hsdenE)

/-- The exponential series at `t = 0` is just its constant term: `expSum W 0 1 n = 2^W`
(`n ≥ 1`). -/
theorem expSum_zero_one {W n : ℕ} (hn : 1 ≤ n) : FixedPoint.expSum W 0 1 n = 2 ^ W := by
  unfold FixedPoint.expSum
  rw [Finset.sum_eq_single 0]
  · simp [FixedPoint.expTerm]
  · intro i _ hi
    simp [FixedPoint.expTerm, Nat.zero_pow (Nat.pos_of_ne_zero hi)]
  · intro h
    exact absurd (Finset.mem_range.2 hn) h

/-- **`ygridC` at `ℓ = 0`**: `ygT P 0 = 0`, so the series collapses to `2^W` and the value is
`max 1 yk` (both scaleFloor branches coincide). Companion to `detB_ygridC_coarse` for the guard's
`ℓ* = 0` case. -/
theorem detB_ygridC_zero {yk E : ℕ}
    (hsc : ScaleBound (expW P.Plog (ygT P 0)) (-(ygT P 0)).num.toNat (-(ygT P 0)).den
      (expM (ygT P 0) + expW P.Plog (ygT P 0) + 2) E (max 1 yk) 1) :
    DetB (Tuned.ygridC prim P yk 0) ((ygridVal P yk 0 : ℕ) : ℤ)
      ((2 * expW P.Plog (ygT P 0) + 6 * (expM (ygT P 0) + expW P.Plog (ygT P 0) + 2) + 3)
        * (prim.C * E ^ 2)) (12 * (E + 1) + prim.C * E) := by
  have hz : ygT P 0 = 0 := by unfold ygT; simp
  have hc0 : (-(ygT P 0)).num.toNat = 0 := by rw [hz]; simp
  have hd1 : (-(ygT P 0)).den = 1 := by rw [hz]; simp
  have hES : FixedPoint.expSum (expW P.Plog (ygT P 0)) ((-(ygT P 0)).num.toNat)
      ((-(ygT P 0)).den) (expM (ygT P 0) + expW P.Plog (ygT P 0) + 2)
      = 2 ^ expW P.Plog (ygT P 0) := by
    rw [hc0, hd1]; exact expSum_zero_one (by omega)
  have hsa : FixedPoint.expSumAt P.Plog (ygT P 0) = 2 ^ expW P.Plog (ygT P 0) := by
    rw [hz]
    unfold FixedPoint.expSumAt
    rw [abs_zero, Rat.num_zero, Int.toNat_zero, Rat.den_zero]
    exact expSum_zero_one (by omega)
  have hexpdy : FixedPoint.expDy P.Plog (ygT P 0) = 1 := by
    rw [FixedPoint.expDy_eq_expSumAt, if_pos hz.ge, hsa, Nat.cast_pow, Nat.cast_two,
      div_self (by positivity)]
  have hgv : (ygridVal P yk 0 : ℤ) = ((max 1 yk : ℕ) : ℤ) := by
    unfold ygridVal
    rw [hexpdy, mul_one, Nat.floor_natCast]
  have hmain := prim.detB_expScaleFloorC hsc true
  unfold ygridC
  refine hmain.of_eq ?_
  simp only [if_true]
  rw [hES, Nat.cast_one, one_mul, Nat.cast_pow, Nat.cast_two,
    Int.mul_ediv_cancel _ (by positivity : (2 : ℤ) ^ expW P.Plog (ygT P 0) ≠ 0), hgv]

/-! ### `κ̂₀` read off the stored dyadic field `κ0h` as a scaled integer -/

/-- A dyadic rational `q` (at scale `Q`) recovered from the scaled integer
`q.num·2^Q / q.den`: `q.den ∣ 2^Q`, so the division is exact and dividing by `2^Q` returns `q`. -/
theorem dyadic_scale_eq {Q : ℕ} {q : ℚ} (h : IsDyadic Q q) :
    (((q.num * 2 ^ Q) / (q.den : ℤ) : ℤ) : ℚ) / 2 ^ Q = q := by
  have hdvdP : (q.den : ℤ) ∣ (2 : ℤ) ^ Q := by
    have hqa : ((q * 2 ^ Q).num : ℚ) = q * 2 ^ Q := Rat.intCast_num_of_den_eq_one h
    have hq : q = Rat.divInt (q * 2 ^ Q).num ((2 : ℤ) ^ Q) := by
      rw [Rat.divInt_eq_div]; push_cast; rw [hqa]; field_simp
    have hdv := Rat.den_dvd (q * 2 ^ Q).num ((2 : ℤ) ^ Q)
    rwa [← hq] at hdv
  obtain ⟨m, hm⟩ : (q.den : ℤ) ∣ q.num * 2 ^ Q := Dvd.dvd.mul_left hdvdP q.num
  have hden0 : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [hm, Int.mul_ediv_cancel_left _ hden0]
  have h2 : (2 : ℚ) ^ Q ≠ 0 := by positivity
  have hmq : (q.num : ℚ) * 2 ^ Q = (q.den : ℚ) * (m : ℚ) := by exact_mod_cast hm
  have hdq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [div_eq_iff h2, ← Rat.num_div_den q]
  field_simp
  linear_combination -hmq

/-- `κ̂₀` as the scaled integer `κ0h.num·2^{Plog} / κ0h.den`: `pow2C`, one `mul`, one `divmod`. -/
@[glue_allow Params.Plog rPrec]
noncomputable def kappa0C : Comp ℤ :=
  prim.pow2C P.Plog >>=ᶜ fun D =>
  (prim.mul P.κ0h.num D).run >>=ᶜ fun m =>
  (prim.divmod m (P.κ0h.den : ℤ) (by exact_mod_cast P.κ0h.den_nz)).run >>=ᶜ fun qr =>
  Comp.pure qr.1

theorem ok_kappa0C : (Tuned.kappa0C prim P).Ok := by
  unfold kappa0C
  exact Comp.ok_bind (prim.ok_pow2C _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _

theorem out_kappa0C (ω : ℕ → Bool) :
    (Tuned.kappa0C prim P).out ω = some ((P.κ0h.num * 2 ^ P.Plog) / (P.κ0h.den : ℤ)) := by
  unfold kappa0C
  rw [Comp.out_bind, Primitives.out_pow2C prim, Option.bind_some,
    Comp.out_bind, DetCost.out_run, Option.bind_some,
    Comp.out_bind, DetCost.out_run, Option.bind_some]
  rfl

/-- The scaled integer `kappa0C` returns, divided by `2^{Plog}`, is `κ0h` (under its dyadicity). -/
theorem kappa0C_eq (h : IsDyadic P.Plog P.κ0h) :
    (((P.κ0h.num * 2 ^ P.Plog) / (P.κ0h.den : ℤ) : ℤ) : ℚ) / 2 ^ P.Plog = P.κ0h :=
  dyadic_scale_eq h

/-- Cost of `kappa0C`: one `pow2C`, one `mul`, one `divmod`. Time `(Plog+3)(C E²)`,
space `7(E+1) + C E`, under `κ0h.num`, `κ0h.den`, `κ0h.num·2^{Plog}` fitting in `E` bits. -/
theorem detB_kappa0C {E : ℕ} (hE : 2 ≤ E) (hP : P.Plog + 2 ≤ E)
    (hnum : P.κ0h.num.natAbs < 2 ^ E) (hden : (P.κ0h.den : ℤ).natAbs < 2 ^ E)
    (hm : (P.κ0h.num * 2 ^ P.Plog).natAbs < 2 ^ E) :
    Comp.DetB (Tuned.kappa0C prim P) (P.κ0h.num * 2 ^ P.Plog / (P.κ0h.den : ℤ))
      ((P.Plog + 3) * (prim.C * E ^ 2)) (7 * (E + 1) + prim.C * E) := by
  have hden0 : (P.κ0h.den : ℤ) ≠ 0 := by exact_mod_cast P.κ0h.den_nz
  have hPE : ((2 : ℤ) ^ P.Plog).natAbs < 2 ^ E := by
    rw [Primitives.two_pow_natAbs]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have bP := LapCost.bits_int_le hPE
  have bm := LapCost.bits_int_le hm
  unfold kappa0C
  refine (prim.detB_pow2C P.Plog (by omega)).bind_le (t₂ := 3 * (prim.C * E ^ 2))
    (s₂ := 6 * (E + 1) + prim.C * E) ?_ ?_ ?_
  · refine (prim.detB_mul (by omega) hnum hPE).bind_le (t₂ := 2 * (prim.C * E ^ 2))
      (s₂ := 5 * (E + 1) + prim.C * E) ?_ ?_ ?_
    · exact detB_floorDivIntC prim hden0 hE hm hden
    · nlinarith [Nat.zero_le (prim.C * E ^ 2)]
    · change max (prim.C * E) (Sized.bits (P.κ0h.num * 2 ^ P.Plog) + (5 * (E + 1) + prim.C * E))
        ≤ 6 * (E + 1) + prim.C * E
      omega
  · ring_nf; nlinarith [Nat.zero_le (prim.C * E ^ 2)]
  · change max (E + 1 + prim.C * E) (Sized.bits ((2 : ℤ) ^ P.Plog) + (6 * (E + 1) + prim.C * E))
      ≤ 7 * (E + 1) + prim.C * E
    omega

/-- The `.out` value of `lnhC` under the operand bounds (extracted from `detB_lnhC`). -/
theorem out_lnhC {x : ℚ} (hx : 0 ≤ x.num) {L E : ℕ}
    (huL : x.num.toNat < 2 ^ L) (hvL : x.den < 2 ^ L) (hLE : L + 2 ≤ E)
    (hlf : LnFixBound (lnPrec P.Plog x.num.toNat x.den) x.num.toNat x.den E)
    (hRh : (((lnFix (lnPrec P.Plog x.num.toNat x.den) x.num.toNat x.den : ℕ) : ℤ) +
      2 ^ (lnPrec P.Plog x.num.toNat x.den - P.Plog - 1)).natAbs < 2 ^ E) (ω : ℕ → Bool) :
    (Tuned.lnhC prim P x L).out ω = some (FixedPoint.lnDyNum P.Plog x.num.toNat x.den) :=
  (detB_lnhC prim P hx huL hvL hLE hlf hRh).out ω

/-! ### `u₀(X, Y_k) = ⌈ln̂ X / (4(ln̂ Y_k − ½))⌉` as a dyadic ceil-division -/

/-- The raw `u₀` value for an explicit `Y_k = yk`; `= P.u0raw X k` when `yk = P.Y k`. -/
noncomputable def u0rawVal (X : ℚ) (yk : ℕ) : ℤ :=
  ⌈P.lnh X / (4 * (P.lnh (yk : ℚ) - 1 / 2))⌉

theorem u0rawVal_eq (X : ℚ) (k : ℕ) : u0rawVal P X (P.Y k) = P.u0raw X k := rfl

/-- `u₀` from the primitives: `ln̂ X` and `ln̂ Y_k` as numerators (scale `2^{Plog}`), the charged
subtraction `b − 2^{Plog−1}` (the `−½` becomes `−2^{Plog−1}` at scale), then the ceil-division
`⌈a / (4(b − 2^{Plog−1}))⌉`; the literal multiple `4·bh` is uncharged. -/
@[glue_allow HMul.hMul@Int rLitMul, glue_allow HSub.hSub@Nat rPrec,
  glue_allow Params.Plog rPrec, glue_allow Nat.cast@Rat rTunedArg]
noncomputable def u0C (X : ℚ) (yk Lx Ly : ℕ) : Comp ℤ :=
  Tuned.lnhC prim P X Lx >>=ᶜ fun a =>
  Tuned.lnhC prim P (yk : ℚ) Ly >>=ᶜ fun b =>
  prim.pow2C (P.Plog - 1) >>=ᶜ fun h =>
  prim.subC b h >>=ᶜ fun bh =>
  if hD : (0 : ℤ) < 4 * bh then prim.ceilDivIntC a (4 * bh) hD.ne'
  else Comp.pure 0

theorem ok_u0C (X : ℚ) (yk Lx Ly : ℕ) : (Tuned.u0C prim P X yk Lx Ly).Ok := by
  unfold u0C
  refine Comp.ok_bind (ok_lnhC prim P _ _) fun _ => Comp.ok_bind (ok_lnhC prim P _ _) fun _ =>
    Comp.ok_bind (prim.ok_pow2C _) fun h => Comp.ok_bind (prim.ok_subC _ _) fun _ => ?_
  split
  · exact ok_ceilDivIntC prim _ _ _
  · exact Comp.ok_pure _

theorem out_u0C (X : ℚ) (yk Lx Ly : ℕ) (hX1 : 1 ≤ X) (hyk1 : 1 ≤ yk) (hP1 : 1 ≤ P.Plog)
    (hXout : ∀ ω, (Tuned.lnhC prim P X Lx).out ω
      = some (FixedPoint.lnDyNum P.Plog X.num.toNat X.den))
    (hYout : ∀ ω, (Tuned.lnhC prim P (yk : ℚ) Ly).out ω
      = some (FixedPoint.lnDyNum P.Plog (yk : ℚ).num.toNat (yk : ℚ).den))
    (hD : (0 : ℤ) < 4 * (FixedPoint.lnDyNum P.Plog (yk : ℚ).num.toNat (yk : ℚ).den
      - 2 ^ (P.Plog - 1))) (ω : ℕ → Bool) :
    (Tuned.u0C prim P X yk Lx Ly).out ω = some (u0rawVal P X yk) := by
  unfold u0C
  rw [Comp.out_bind, hXout, Option.bind_some, Comp.out_bind, hYout, Option.bind_some,
    Comp.out_bind, Primitives.out_pow2C prim, Option.bind_some,
    Comp.out_bind, Primitives.out_subC, Option.bind_some, dif_pos hD,
    out_ceilDivIntC, ceilDivInt_val _ _ hD]
  unfold u0rawVal
  congr 2
  have ha := lnhC_eq P X hX1
  have hb := lnhC_eq P (yk : ℚ) (by exact_mod_cast hyk1)
  have hT0 : (0 : ℚ) < 2 ^ P.Plog := by positivity
  have hhalf : (2 : ℚ) ^ (P.Plog - 1) = (2 : ℚ) ^ P.Plog / 2 := by
    rw [eq_div_iff (two_ne_zero), ← pow_succ]; congr 1; omega
  have hDQ : (0 : ℚ) < 4 * ((FixedPoint.lnDyNum P.Plog (yk : ℚ).num.toNat (yk : ℚ).den : ℚ)
      - (2 : ℚ) ^ (P.Plog - 1)) := by exact_mod_cast hD
  rw [hhalf] at hDQ
  have hd2 : (0 : ℚ) < 4 * ((FixedPoint.lnDyNum P.Plog (yk : ℚ).num.toNat (yk : ℚ).den : ℚ)
      / 2 ^ P.Plog - 1 / 2) := by
    rw [show (4 : ℚ) * ((FixedPoint.lnDyNum P.Plog (yk : ℚ).num.toNat (yk : ℚ).den : ℚ)
        / 2 ^ P.Plog - 1 / 2)
        = (4 * ((FixedPoint.lnDyNum P.Plog (yk : ℚ).num.toNat (yk : ℚ).den : ℚ)
          - 2 ^ P.Plog / 2)) / 2 ^ P.Plog by field_simp]
    exact div_pos hDQ hT0
  rw [← ha, ← hb]
  push_cast
  rw [hhalf, div_eq_div_iff (ne_of_gt hDQ) (ne_of_gt hd2)]
  field_simp

/-- Cost of `u0C`: two `lnhC` (costs tX/tY, spaces sX/sY passed in as `DetB` facts),
one `pow2C`, one `ceilDivIntC`. -/
theorem detB_u0C {X : ℚ} {yk Lx Ly E tX sX tY sY : ℕ} (hX1 : 1 ≤ X) (hyk1 : 1 ≤ yk)
    (hP1 : 1 ≤ P.Plog) (hE : 2 ≤ E) (hPE : P.Plog + 1 ≤ E)
    (hlnX : Comp.DetB (Tuned.lnhC prim P X Lx)
      (FixedPoint.lnDyNum P.Plog X.num.toNat X.den) tX sX)
    (hlnY : Comp.DetB (Tuned.lnhC prim P (yk : ℚ) Ly)
      (FixedPoint.lnDyNum P.Plog (yk : ℚ).num.toNat (yk : ℚ).den) tY sY)
    (hD : (0 : ℤ) < 4 * (FixedPoint.lnDyNum P.Plog (yk : ℚ).num.toNat (yk : ℚ).den
      - 2 ^ (P.Plog - 1)))
    (haE : (FixedPoint.lnDyNum P.Plog X.num.toNat X.den).natAbs < 2 ^ E)
    (hbE : (FixedPoint.lnDyNum P.Plog (yk : ℚ).num.toNat (yk : ℚ).den).natAbs < 2 ^ E)
    (hbhE : (FixedPoint.lnDyNum P.Plog (yk : ℚ).num.toNat (yk : ℚ).den
      - 2 ^ (P.Plog - 1)).natAbs < 2 ^ E)
    (hdivE : (4 * (FixedPoint.lnDyNum P.Plog (yk : ℚ).num.toNat (yk : ℚ).den
      - 2 ^ (P.Plog - 1))).natAbs < 2 ^ E) :
    Comp.DetB (Tuned.u0C prim P X yk Lx Ly) (u0rawVal P X yk)
      (tX + (tY + ((P.Plog - 1) * (prim.C * E ^ 2) + 3 * (prim.C * E ^ 2))))
      (max sX ((E + 1) + max sY (8 * (E + 1) + prim.C * E))) := by
  have ba := LapCost.bits_int_le haE
  have bb := LapCost.bits_int_le hbE
  have hP1E : ((2 : ℤ) ^ (P.Plog - 1)).natAbs < 2 ^ E := by
    rw [Primitives.two_pow_natAbs]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have bP := LapCost.bits_int_le hP1E
  have hdet : Comp.DetB (Tuned.u0C prim P X yk Lx Ly)
      (FixedPoint.lnDyNum P.Plog X.num.toNat X.den /
          (4 * (FixedPoint.lnDyNum P.Plog (yk : ℚ).num.toNat (yk : ℚ).den - 2 ^ (P.Plog - 1)))
        + (if FixedPoint.lnDyNum P.Plog X.num.toNat X.den %
              (4 * (FixedPoint.lnDyNum P.Plog (yk : ℚ).num.toNat (yk : ℚ).den
                - 2 ^ (P.Plog - 1))) = 0 then 0 else 1))
      (tX + (tY + ((P.Plog - 1) * (prim.C * E ^ 2) + 3 * (prim.C * E ^ 2))))
      (max sX ((E + 1) + max sY (8 * (E + 1) + prim.C * E))) := by
    unfold u0C
    refine hlnX.bind_le (t₂ := tY + ((P.Plog - 1) * (prim.C * E ^ 2) + 3 * (prim.C * E ^ 2)))
      (s₂ := max sY (8 * (E + 1) + prim.C * E)) ?_ (le_refl _) ?_
    · refine hlnY.bind_le (t₂ := (P.Plog - 1) * (prim.C * E ^ 2) + 3 * (prim.C * E ^ 2))
        (s₂ := 7 * (E + 1) + prim.C * E) ?_ (le_refl _) ?_
      · refine (prim.detB_pow2C (P.Plog - 1) (by omega)).bind_le
          (t₂ := 3 * (prim.C * E ^ 2)) (s₂ := 6 * (E + 1) + prim.C * E) ?_ (le_refl _) ?_
        · refine (prim.detB_subC (by omega) hbE hP1E).bind_le
            (t₂ := 2 * (prim.C * E ^ 2)) (s₂ := 5 * (E + 1) + prim.C * E) ?_ (by omega) ?_
          · rw [dif_pos hD]
            exact detB_ceilDivIntC prim hD.ne' hE haE hdivE
          · change max (prim.C * E) (Sized.bits (FixedPoint.lnDyNum P.Plog (yk : ℚ).num.toNat
              (yk : ℚ).den - 2 ^ (P.Plog - 1)) + (5 * (E + 1) + prim.C * E))
              ≤ 6 * (E + 1) + prim.C * E
            have bh := LapCost.bits_int_le hbhE
            omega
        · change max (E + 1 + prim.C * E)
            (Sized.bits ((2 : ℤ) ^ (P.Plog - 1)) + (6 * (E + 1) + prim.C * E))
            ≤ 7 * (E + 1) + prim.C * E
          omega
      · change max sY (Sized.bits (FixedPoint.lnDyNum P.Plog (yk : ℚ).num.toNat (yk : ℚ).den)
          + (7 * (E + 1) + prim.C * E)) ≤ max sY (8 * (E + 1) + prim.C * E)
        exact max_le_max (le_refl _) (by omega)
    · change max sX (Sized.bits (FixedPoint.lnDyNum P.Plog X.num.toNat X.den)
        + max sY (8 * (E + 1) + prim.C * E)) ≤ max sX ((E + 1) + max sY (8 * (E + 1) + prim.C * E))
      exact max_le_max (le_refl _) (by omega)
  refine hdet.of_out (fun ω => ?_)
  rw [out_u0C prim P X yk Lx Ly hX1 hyk1 hP1 hlnX.out hlnY.out hD ω]

/-! ### `ℓ*(X, Y_k) = ⌊10 u_cap (ln̂ Y_k − κ̂₀ − ln̂ X/(4 u₀))⌋` as a floor-division -/

/-- The raw `ℓ*` value for explicit `Y_k = yk` and `u₀ = u0`; `= P.ℓstar X k` when `yk = P.Y k`
and `u0 = P.u0raw X k`. -/
noncomputable def lstarRawVal (X : ℚ) (yk : ℕ) (u0 : ℤ) : ℤ :=
  ⌊10 * (P.ucap : ℚ) * (P.lnh (yk : ℚ) - P.κ0h - P.lnh X / (4 * (u0 : ℚ)))⌋

theorem lstarRawVal_eq (X : ℚ) (k : ℕ) : lstarRawVal P X (P.Y k) (P.u0raw X k) = P.ℓstar X k := rfl

/-- `ℓ*` from the primitives: scale everything to `2^{Plog}` (`a = ln̂ X`, `b = ln̂ Y_k`,
`c = κ̂₀`, `u₀`), then the floor-division `⌊10 u_cap (4 u₀(b − c) − a) / (4 u₀ 2^{Plog})⌋`. Every
product of two operands and every subtraction is a charged §2.1 step (`subC`, `mul`); the
literal multiples `4·p`, `10·u_cap`, `4·den` are uncharged. -/
@[glue_allow HMul.hMul@Int rLitMul, glue_allow Params.Plog rPrec,
  glue_allow Params.ucap rParamRead, glue_allow Nat.cast@Rat rTunedArg]
noncomputable def lstarC (X : ℚ) (yk Lx Ly : ℕ) : Comp ℤ :=
  Tuned.lnhC prim P X Lx >>=ᶜ fun a =>
  Tuned.lnhC prim P (yk : ℚ) Ly >>=ᶜ fun b =>
  Tuned.kappa0C prim P >>=ᶜ fun c =>
  Tuned.u0C prim P X yk Lx Ly >>=ᶜ fun u0 =>
  prim.pow2C P.Plog >>=ᶜ fun D =>
  prim.subC b c >>=ᶜ fun bc =>
  (prim.mul u0 bc).run >>=ᶜ fun p =>
  prim.subC (4 * p) a >>=ᶜ fun q =>
  (prim.mul (10 * (P.ucap : ℤ)) q).run >>=ᶜ fun num =>
  (prim.mul u0 D).run >>=ᶜ fun den =>
  if hden : (0 : ℤ) < 4 * den then prim.floorDivIntC num (4 * den) hden.ne'
  else Comp.pure 0

theorem ok_lstarC (X : ℚ) (yk Lx Ly : ℕ) : (Tuned.lstarC prim P X yk Lx Ly).Ok := by
  unfold lstarC
  refine Comp.ok_bind (ok_lnhC prim P _ _) fun _ => Comp.ok_bind (ok_lnhC prim P _ _) fun _ =>
    Comp.ok_bind (ok_kappa0C prim P) fun _ => Comp.ok_bind (ok_u0C prim P _ _ _ _) fun _ =>
    Comp.ok_bind (prim.ok_pow2C _) fun D => Comp.ok_bind (prim.ok_subC _ _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_subC _ _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ => ?_
  split
  · exact ok_floorDivIntC prim _ _ _
  · exact Comp.ok_pure _

theorem out_lstarC (X : ℚ) (yk Lx Ly : ℕ) (hX1 : 1 ≤ X) (hyk1 : 1 ≤ yk)
    (hκ : IsDyadic P.Plog P.κ0h) (u0 : ℤ) (hu0 : 0 < u0)
    (hXout : ∀ ω, (Tuned.lnhC prim P X Lx).out ω
      = some (FixedPoint.lnDyNum P.Plog X.num.toNat X.den))
    (hYout : ∀ ω, (Tuned.lnhC prim P (yk : ℚ) Ly).out ω
      = some (FixedPoint.lnDyNum P.Plog (yk : ℚ).num.toNat (yk : ℚ).den))
    (hu0out : ∀ ω, (Tuned.u0C prim P X yk Lx Ly).out ω = some u0) (ω : ℕ → Bool) :
    (Tuned.lstarC prim P X yk Lx Ly).out ω = some (lstarRawVal P X yk u0) := by
  have hP0 : (0 : ℤ) < 2 ^ P.Plog := by positivity
  have hden : (0 : ℤ) < 4 * (u0 * 2 ^ P.Plog) := by positivity
  unfold lstarC
  rw [Comp.out_bind, hXout, Option.bind_some, Comp.out_bind, hYout, Option.bind_some,
    Comp.out_bind, out_kappa0C prim P, Option.bind_some, Comp.out_bind, hu0out, Option.bind_some,
    Comp.out_bind, Primitives.out_pow2C prim, Option.bind_some,
    Comp.out_bind, Primitives.out_subC, Option.bind_some,
    Comp.out_bind, DetCost.out_run, Option.bind_some,
    Comp.out_bind, Primitives.out_subC, Option.bind_some,
    Comp.out_bind, DetCost.out_run, Option.bind_some,
    Comp.out_bind, DetCost.out_run, Option.bind_some]
  rw [dif_pos hden, out_floorDivIntC_eq prim _ _ hden]
  congr 1
  unfold lstarRawVal
  have ha := lnhC_eq P X hX1
  have hb := lnhC_eq P (yk : ℚ) (by exact_mod_cast hyk1)
  have hc := kappa0C_eq P hκ
  have hP0' : (2 : ℚ) ^ P.Plog ≠ 0 := by positivity
  have hu0' : (u0 : ℚ) ≠ 0 := by exact_mod_cast hu0.ne'
  have ha2 := (div_eq_iff hP0').mp ha
  have hb2 := (div_eq_iff hP0').mp hb
  have hc2 := (div_eq_iff hP0').mp hc
  congr 1
  push_cast [ha2, hb2, hc2]
  field_simp

/-- Cost of `lstarC`: two `lnhC`, one `kappa0C`, one `u0C` (all as `DetB` facts), one `pow2C`,
two `subC`, three `mul`, one `floorDivIntC`. `a`, `b`, `c` are the scaled integers `ln̂ X`,
`ln̂ Y_k`, `κ̂₀`; every operand of the five charged steps is below `2^E`. -/
theorem detB_lstarC {X : ℚ} {yk Lx Ly E : ℕ} {u0 a b c : ℤ} {tX sX tY sY tK sK tU sU : ℕ}
    (hX1 : 1 ≤ X) (hyk1 : 1 ≤ yk) (hκ : IsDyadic P.Plog P.κ0h) (hu0 : 0 < u0)
    (hE : 2 ≤ E) (hP : P.Plog + 2 ≤ E)
    (ha : a = FixedPoint.lnDyNum P.Plog X.num.toNat X.den)
    (hb : b = FixedPoint.lnDyNum P.Plog (yk : ℚ).num.toNat (yk : ℚ).den)
    (hc : c = P.κ0h.num * 2 ^ P.Plog / (P.κ0h.den : ℤ))
    (hlnX : Comp.DetB (Tuned.lnhC prim P X Lx) a tX sX)
    (hlnY : Comp.DetB (Tuned.lnhC prim P (yk : ℚ) Ly) b tY sY)
    (hK : Comp.DetB (Tuned.kappa0C prim P) c tK sK)
    (hU : Comp.DetB (Tuned.u0C prim P X yk Lx Ly) u0 tU sU)
    (hnumE : (10 * (P.ucap : ℤ) * (4 * (u0 * (b - c)) - a)).natAbs < 2 ^ E)
    (hdenE : (4 * (u0 * 2 ^ P.Plog)).natAbs < 2 ^ E) (hu0E : u0.natAbs < 2 ^ E)
    (hcE : c.natAbs < 2 ^ E) (haE : a.natAbs < 2 ^ E) (hbE : b.natAbs < 2 ^ E)
    (hbcE : (b - c).natAbs < 2 ^ E) (h4pE : (4 * (u0 * (b - c))).natAbs < 2 ^ E)
    (hqE : (4 * (u0 * (b - c)) - a).natAbs < 2 ^ E) (h10E : (10 * (P.ucap : ℤ)).natAbs < 2 ^ E) :
    Comp.DetB (Tuned.lstarC prim P X yk Lx Ly) (lstarRawVal P X yk u0)
      (tX + (tY + (tK + (tU + (P.Plog * (prim.C * E ^ 2) + 7 * (prim.C * E ^ 2))))))
      (max sX ((E + 1) + max sY ((E + 1) + max sK ((E + 1) +
        max sU (12 * (E + 1) + prim.C * E))))) := by
  have hden0 : (0 : ℤ) < 4 * (u0 * 2 ^ P.Plog) := by positivity
  have hE1 : 1 ≤ E := by omega
  have hpE : (u0 * (b - c)).natAbs < 2 ^ E := by
    have : (4 * (u0 * (b - c))).natAbs = 4 * (u0 * (b - c)).natAbs := by
      rw [Int.natAbs_mul]; rfl
    omega
  have hdE : (u0 * 2 ^ P.Plog).natAbs < 2 ^ E := by
    have : (4 * (u0 * 2 ^ P.Plog)).natAbs = 4 * (u0 * 2 ^ P.Plog).natAbs := by
      rw [Int.natAbs_mul]; rfl
    omega
  have ba := LapCost.bits_int_le haE
  have bb := LapCost.bits_int_le hbE
  have bc := LapCost.bits_int_le hcE
  have bu := LapCost.bits_int_le hu0E
  have bbc := LapCost.bits_int_le hbcE
  have bp := LapCost.bits_int_le hpE
  have bq := LapCost.bits_int_le hqE
  have bn := LapCost.bits_int_le (show (10 * (P.ucap : ℤ) * (4 * (u0 * (b - c)) - a)).natAbs
    < 2 ^ E from hnumE)
  have bd := LapCost.bits_int_le hdE
  have hPE : ((2 : ℤ) ^ P.Plog).natAbs < 2 ^ E := by
    rw [Primitives.two_pow_natAbs]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have bP := LapCost.bits_int_le hPE
  have hdet : Comp.DetB (Tuned.lstarC prim P X yk Lx Ly)
      (10 * (P.ucap : ℤ) * (4 * (u0 * (b - c)) - a) / (4 * (u0 * 2 ^ P.Plog)))
      (tX + (tY + (tK + (tU + (P.Plog * (prim.C * E ^ 2) + 7 * (prim.C * E ^ 2))))))
      (max sX ((E + 1) + max sY ((E + 1) + max sK ((E + 1) +
        max sU (12 * (E + 1) + prim.C * E))))) := by
    unfold lstarC
    refine hlnX.bind_le (s₂ := max sY ((E + 1) + max sK ((E + 1) +
        max sU (12 * (E + 1) + prim.C * E)))) ?_ (le_refl _) ?_
    · refine hlnY.bind_le (s₂ := max sK ((E + 1) + max sU (12 * (E + 1) + prim.C * E)))
        ?_ (le_refl _) ?_
      · refine hK.bind_le (s₂ := max sU (12 * (E + 1) + prim.C * E)) ?_ (le_refl _) ?_
        · refine hU.bind_le (s₂ := 11 * (E + 1) + prim.C * E) ?_ (le_refl _) ?_
          · refine (prim.detB_pow2C P.Plog (by omega)).bind_le
              (t₂ := 7 * (prim.C * E ^ 2)) (s₂ := 10 * (E + 1) + prim.C * E) ?_ (le_refl _) ?_
            · refine (prim.detB_subC hE1 hbE hcE).bind_le (t₂ := 6 * (prim.C * E ^ 2))
                (s₂ := 9 * (E + 1) + prim.C * E) ?_ (by omega) ?_
              · refine (prim.detB_mul hE1 hu0E hbcE).bind_le (t₂ := 5 * (prim.C * E ^ 2))
                  (s₂ := 8 * (E + 1) + prim.C * E) ?_ (by omega) ?_
                · refine (prim.detB_subC hE1 h4pE haE).bind_le (t₂ := 4 * (prim.C * E ^ 2))
                    (s₂ := 7 * (E + 1) + prim.C * E) ?_ (by omega) ?_
                  · refine (prim.detB_mul hE1 h10E hqE).bind_le (t₂ := 3 * (prim.C * E ^ 2))
                      (s₂ := 6 * (E + 1) + prim.C * E) ?_ (by omega) ?_
                    · refine (prim.detB_mul hE1 hu0E hPE).bind_le (t₂ := 2 * (prim.C * E ^ 2))
                        (s₂ := 5 * (E + 1) + prim.C * E) ?_ (by omega) ?_
                      · rw [dif_pos hden0]
                        exact detB_floorDivIntC prim hden0.ne' hE hnumE hdenE
                      · change max (prim.C * E) (Sized.bits (u0 * 2 ^ P.Plog) +
                          (5 * (E + 1) + prim.C * E)) ≤ 6 * (E + 1) + prim.C * E
                        omega
                    · change max (prim.C * E) (Sized.bits (10 * (P.ucap : ℤ) *
                        (4 * (u0 * (b - c)) - a)) + (6 * (E + 1) + prim.C * E))
                        ≤ 7 * (E + 1) + prim.C * E
                      omega
                  · change max (prim.C * E) (Sized.bits (4 * (u0 * (b - c)) - a) +
                      (7 * (E + 1) + prim.C * E)) ≤ 8 * (E + 1) + prim.C * E
                    omega
                · change max (prim.C * E) (Sized.bits (u0 * (b - c)) +
                    (8 * (E + 1) + prim.C * E)) ≤ 9 * (E + 1) + prim.C * E
                  omega
              · change max (prim.C * E) (Sized.bits (b - c) + (9 * (E + 1) + prim.C * E))
                  ≤ 10 * (E + 1) + prim.C * E
                omega
            · change max (E + 1 + prim.C * E)
                (Sized.bits ((2 : ℤ) ^ P.Plog) + (10 * (E + 1) + prim.C * E))
                ≤ 11 * (E + 1) + prim.C * E
              omega
          · exact max_le_max (le_refl _) (by omega)
        · exact max_le_max (le_refl _) (by omega)
      · exact max_le_max (le_refl _) (by omega)
    · exact max_le_max (le_refl _) (by omega)
  subst ha hb hc
  refine hdet.of_out (fun ω => ?_)
  rw [out_lstarC prim P X yk Lx Ly hX1 hyk1 hκ u0 hu0 hlnX.out hlnY.out hU.out ω]

/-! ### The tuned pair `(u₀, y*)` of Definition 2.7(3) -/

/-- The range guard of `Params.tuned` on its inputs: `2 ≤ X ≤ N`, `2 ≤ k ≤ J`, `4 ≤ Y_k`
(free comparisons of the input and stored parameters). -/
abbrev TunedIn (X : ℚ) (k : ℕ) : Prop :=
  2 ≤ X ∧ X ≤ (P.N : ℚ) ∧ 2 ≤ k ∧ k ≤ P.J ∧ 4 ≤ P.Y k

/-- The range guard of `Params.tuned` on the computed `u₀`, `ℓ*`: `10 ≤ u₀`, `0 ≤ ℓ* ≤ L_grid`
(free comparisons of computed integers with stored parameters). -/
abbrev TunedOut (u0 ls : ℤ) : Prop := (10 : ℤ) ≤ u0 ∧ (0 : ℤ) ≤ ls ∧ ls ≤ (P.Lgrid : ℤ)

/-- `Params.tuned` split along the two guards. -/
theorem tuned_eq (X : ℚ) (k : ℕ) :
    P.tuned X k = if TunedIn P X k then
      (if TunedOut P (P.u0raw X k) (P.ℓstar X k) then
        ((P.u0raw X k).toNat, P.ygrid k (P.ℓstar X k).toNat) else (10, 0)) else (10, 0) := by
  classical
  unfold Params.tuned
  by_cases h0 : TunedIn P X k
  · by_cases h1 : TunedOut P (P.u0raw X k) (P.ℓstar X k)
    · rw [if_pos h0, if_pos h1, if_pos]
      exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2, h1⟩
    · rw [if_pos h0, if_neg h1, if_neg]
      rintro ⟨a, b, c, d, e, f, g, h⟩
      exact h1 ⟨f, g, h⟩
  · rw [if_neg h0, if_neg]
    rintro ⟨a, b, c, d, e, -⟩
    exact h0 ⟨a, b, c, d, e⟩

/-- `tunedC`: outside the range guard `TunedIn` the sentinel `(10, 0)` (nothing is evaluated);
inside, evaluate `u₀` and `ℓ*` from the primitives and, only if they are in range (`TunedOut`),
the grid point `y* = y_{k, ℓ*}`, returning `((u₀).toNat, y*)` (else the sentinel `(10, 0)`).
The guards compare against the parameters `P.J`, `P.Y k`, `P.N`, `P.Lgrid` directly (free
comparisons / loop control, not charged work); evaluating `y_{k,ℓ}` only for `ℓ ≤ L_grid` keeps
its series length polylogarithmic. -/
@[glue_allow Params.Lgrid rParamRead, glue_allow Nat.cast@Rat rTunedArg,
  glue_allow Rat.instDecidableLe rGuard]
noncomputable def tunedC (X : ℚ) (k Lx Ly : ℕ) : Comp (ℕ × ℕ) :=
  if TunedIn P X k then
    Tuned.u0C prim P X (P.Y k) Lx Ly >>=ᶜ fun u0 =>
    Tuned.lstarC prim P X (P.Y k) Lx Ly >>=ᶜ fun ls =>
    if TunedOut P u0 ls then
      Tuned.ygridC prim P (P.Y k) ls.toNat >>=ᶜ fun yg => Comp.pure (u0.toNat, yg.toNat)
    else Comp.pure (10, 0)
  else Comp.pure (10, 0)

theorem ok_tunedC (X : ℚ) (k Lx Ly : ℕ) : (Tuned.tunedC prim P X k Lx Ly).Ok := by
  unfold tunedC
  split
  · refine Comp.ok_bind (ok_u0C prim P _ _ _ _) fun _ => Comp.ok_bind (ok_lstarC prim P _ _ _ _)
      fun _ => ?_
    split
    · exact Comp.ok_bind (ok_ygridC prim P _ _) fun _ => Comp.ok_pure _
    · exact Comp.ok_pure _
  · exact Comp.ok_pure _

/-- Cost of `tunedC` inside the range guard: one `u0C`, one `lstarC` (as `DetB` facts) and, if
`ℓ*` is in range, one `ygridC` (the `DetB` fact `hYg` is needed only then), then a free guard.
Time `tU + tL + tG`, space telescoped. The value is `Params.tuned`. -/
theorem detB_tunedC {X : ℚ} {k Lx Ly E : ℕ} {tU sU tL sL tG sG : ℕ} (hin : TunedIn P X k)
    (hU : Comp.DetB (Tuned.u0C prim P X (P.Y k) Lx Ly) (P.u0raw X k) tU sU)
    (hL : Comp.DetB (Tuned.lstarC prim P X (P.Y k) Lx Ly) (P.ℓstar X k) tL sL)
    (hYg : TunedOut P (P.u0raw X k) (P.ℓstar X k) →
      Comp.DetB (Tuned.ygridC prim P (P.Y k) (P.ℓstar X k).toNat)
        ((P.ygrid k (P.ℓstar X k).toNat : ℕ) : ℤ) tG sG)
    (hu0E : (P.u0raw X k).natAbs < 2 ^ E) (hlsE : (P.ℓstar X k).natAbs < 2 ^ E)
    (hygE : TunedOut P (P.u0raw X k) (P.ℓstar X k) →
      ((P.ygrid k (P.ℓstar X k).toNat : ℕ) : ℤ).natAbs < 2 ^ E) :
    Comp.DetB (Tuned.tunedC prim P X k Lx Ly) (P.tuned X k)
      (tU + (tL + tG))
      (max sU ((E + 1) + max sL ((E + 1) + max sG (E + 1)))) := by
  have bu := LapCost.bits_int_le hu0E
  have bl := LapCost.bits_int_le hlsE
  rw [tuned_eq, if_pos hin]
  unfold tunedC
  rw [if_pos hin]
  refine hU.bind_le (t₂ := tL + tG) (s₂ := max sL ((E + 1) + max sG (E + 1)))
    ?_ (by omega) (max_le_max (le_refl _) (by omega))
  refine hL.bind_le (t₂ := tG) (s₂ := max sG (E + 1)) ?_ (by omega)
    (max_le_max (le_refl _) (by omega))
  by_cases hg : TunedOut P (P.u0raw X k) (P.ℓstar X k)
  · rw [if_pos hg, if_pos hg]
    have bg := LapCost.bits_int_le (hygE hg)
    refine (hYg hg).bind_le (t₂ := 0) (s₂ := 0) ?_ (by omega) ?_
    · exact (Comp.detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
    · change max sG (Sized.bits ((P.ygrid k (P.ℓstar X k).toNat : ℕ) : ℤ) + 0) ≤ max sG (E + 1)
      exact max_le_max (le_refl _) (by omega)
  · rw [if_neg hg, if_neg hg]
    exact (Comp.detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)

/-! ### Coarse assembly: `u₀`, `ℓ*`, `tuned` at a single operand bound `E` -/

/-- **`u0C` at a coarse `E`**: builds the two `lnhC` facts (`detB_lnhC_coarse`) and feeds them to
`detB_u0C`. The scale bit-bounds are the caller's obligations (discharged by `Coarse`). -/
theorem detB_u0C_coarse {X : ℚ} {k Lx Ly E kX kY : ℕ}
    (hX1 : 1 ≤ X) (hYk1 : 1 ≤ P.Y k) (hP1 : 1 ≤ P.Plog) (hE : 2 ≤ E) (hPE : P.Plog + 1 ≤ E)
    (hukX : X.num.toNat < 2 ^ kX) (huLX : X.num.toNat < 2 ^ Lx) (hvLX : X.den < 2 ^ Lx)
    (hLEX : Lx + 2 ≤ E)
    (hbigX : (kX + 2) * (2 * FixedPoint.lnPrec P.Plog X.num.toNat X.den + 1) < E)
    (hukY : ((P.Y k : ℚ)).num.toNat < 2 ^ kY) (huLY : ((P.Y k : ℚ)).num.toNat < 2 ^ Ly)
    (hvLY : ((P.Y k : ℚ)).den < 2 ^ Ly) (hLEY : Ly + 2 ≤ E)
    (hbigY : (kY + 2) * (2 * FixedPoint.lnPrec P.Plog ((P.Y k : ℚ)).num.toNat
      ((P.Y k : ℚ)).den + 1) < E)
    (hD : (0 : ℤ) < 4 * (FixedPoint.lnDyNum P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den
      - 2 ^ (P.Plog - 1)))
    (haE : (FixedPoint.lnDyNum P.Plog X.num.toNat X.den).natAbs < 2 ^ E)
    (hbE : (FixedPoint.lnDyNum P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den).natAbs < 2 ^ E)
    (hbhE : (FixedPoint.lnDyNum P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den
      - 2 ^ (P.Plog - 1)).natAbs < 2 ^ E)
    (hdivE : (4 * (FixedPoint.lnDyNum P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den
      - 2 ^ (P.Plog - 1))).natAbs < 2 ^ E) :
    Comp.DetB (Tuned.u0C prim P X (P.Y k) Lx Ly) (P.u0raw X k)
      ((3 * Lx + 16 * FixedPoint.lnPrec P.Plog X.num.toNat X.den + 16) * (prim.C * E ^ 2)
        + ((3 * Ly + 16 * FixedPoint.lnPrec P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den
            + 16) * (prim.C * E ^ 2)
          + ((P.Plog - 1) * (prim.C * E ^ 2) + 3 * (prim.C * E ^ 2))))
      (max (23 * (E + 1) + prim.C * E)
        ((E + 1) + max (23 * (E + 1) + prim.C * E) (8 * (E + 1) + prim.C * E))) :=
  detB_u0C prim P hX1 hYk1 hP1 hE hPE
    (detB_lnhC_coarse prim P hX1 hukX huLX hvLX hLEX hbigX)
    (detB_lnhC_coarse prim P (by exact_mod_cast hYk1) hukY huLY hvLY hLEY hbigY)
    hD haE hbE hbhE hdivE

/-- **`lstarC` at a coarse `E`**: builds the two `lnhC` facts and `kappa0C`, takes the `u0C` fact
`hU`, and feeds them to `detB_lstarC`. -/
theorem detB_lstarC_coarse {X : ℚ} {k Lx Ly E kX kY : ℕ} {u0 a b c : ℤ} {tU sU : ℕ}
    (hX1 : 1 ≤ X) (hYk1 : 1 ≤ P.Y k) (hκ : IsDyadic P.Plog P.κ0h) (hu0 : 0 < u0)
    (hE : 2 ≤ E) (hP : P.Plog + 2 ≤ E)
    (hukX : X.num.toNat < 2 ^ kX) (huLX : X.num.toNat < 2 ^ Lx) (hvLX : X.den < 2 ^ Lx)
    (hLEX : Lx + 2 ≤ E)
    (hbigX : (kX + 2) * (2 * FixedPoint.lnPrec P.Plog X.num.toNat X.den + 1) < E)
    (hukY : ((P.Y k : ℚ)).num.toNat < 2 ^ kY) (huLY : ((P.Y k : ℚ)).num.toNat < 2 ^ Ly)
    (hvLY : ((P.Y k : ℚ)).den < 2 ^ Ly) (hLEY : Ly + 2 ≤ E)
    (hbigY : (kY + 2) * (2 * FixedPoint.lnPrec P.Plog ((P.Y k : ℚ)).num.toNat
      ((P.Y k : ℚ)).den + 1) < E)
    (hnum : P.κ0h.num.natAbs < 2 ^ E) (hden : (P.κ0h.den : ℤ).natAbs < 2 ^ E)
    (hm : (P.κ0h.num * 2 ^ P.Plog).natAbs < 2 ^ E)
    (hU : Comp.DetB (Tuned.u0C prim P X (P.Y k) Lx Ly) u0 tU sU)
    (ha : a = FixedPoint.lnDyNum P.Plog X.num.toNat X.den)
    (hb : b = FixedPoint.lnDyNum P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den)
    (hc : c = P.κ0h.num * 2 ^ P.Plog / (P.κ0h.den : ℤ))
    (hnumE : (10 * (P.ucap : ℤ) * (4 * (u0 * (b - c)) - a)).natAbs < 2 ^ E)
    (hdenE : (4 * (u0 * 2 ^ P.Plog)).natAbs < 2 ^ E) (hu0E : u0.natAbs < 2 ^ E)
    (hcE : c.natAbs < 2 ^ E) (haE : a.natAbs < 2 ^ E) (hbE : b.natAbs < 2 ^ E)
    (hbcE : (b - c).natAbs < 2 ^ E) (h4pE : (4 * (u0 * (b - c))).natAbs < 2 ^ E)
    (hqE : (4 * (u0 * (b - c)) - a).natAbs < 2 ^ E)
    (h10E : (10 * (P.ucap : ℤ)).natAbs < 2 ^ E) :
    Comp.DetB (Tuned.lstarC prim P X (P.Y k) Lx Ly) (lstarRawVal P X (P.Y k) u0)
      ((3 * Lx + 16 * FixedPoint.lnPrec P.Plog X.num.toNat X.den + 16) * (prim.C * E ^ 2)
        + ((3 * Ly + 16 * FixedPoint.lnPrec P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den
            + 16) * (prim.C * E ^ 2)
          + ((P.Plog + 3) * (prim.C * E ^ 2)
            + (tU + (P.Plog * (prim.C * E ^ 2) + 7 * (prim.C * E ^ 2))))))
      (max (23 * (E + 1) + prim.C * E) ((E + 1) + max (23 * (E + 1) + prim.C * E)
        ((E + 1) + max (7 * (E + 1) + prim.C * E) ((E + 1) +
          max sU (12 * (E + 1) + prim.C * E))))) := by
  subst ha hb hc
  exact detB_lstarC prim P hX1 hYk1 hκ hu0 hE hP rfl rfl rfl
    (detB_lnhC_coarse prim P hX1 hukX huLX hvLX hLEX hbigX)
    (detB_lnhC_coarse prim P (by exact_mod_cast hYk1) hukY huLY hvLY hLEY hbigY)
    (detB_kappa0C prim P hE hP hnum hden hm) hU hnumE hdenE hu0E hcE haE hbE
    hbcE h4pE hqE h10E

/-- **`tunedC` at a coarse `E`**: the full assembly. Builds `u0C` and `lstarC` from their coarse
wrappers and composes with the supplied `ygridC` fact `hYg` (which carries the `ℓ*=0` case split)
via `detB_tunedC`. Value `P.tuned X k`. Scale/operand bit-bounds are the caller's obligations. -/
theorem detB_tunedC_coarse {X : ℚ} {k Lx Ly E kX kY : ℕ} {a b c : ℤ} {tG sG : ℕ}
    (hin : TunedIn P X k)
    (hX1 : 1 ≤ X) (hYk1 : 1 ≤ P.Y k) (hP1 : 1 ≤ P.Plog) (hE : 2 ≤ E) (hP : P.Plog + 2 ≤ E)
    (hκ : IsDyadic P.Plog P.κ0h) (hu0pos : 0 < P.u0raw X k)
    (hukX : X.num.toNat < 2 ^ kX) (huLX : X.num.toNat < 2 ^ Lx) (hvLX : X.den < 2 ^ Lx)
    (hLEX : Lx + 2 ≤ E)
    (hbigX : (kX + 2) * (2 * FixedPoint.lnPrec P.Plog X.num.toNat X.den + 1) < E)
    (hukY : ((P.Y k : ℚ)).num.toNat < 2 ^ kY) (huLY : ((P.Y k : ℚ)).num.toNat < 2 ^ Ly)
    (hvLY : ((P.Y k : ℚ)).den < 2 ^ Ly) (hLEY : Ly + 2 ≤ E)
    (hbigY : (kY + 2) * (2 * FixedPoint.lnPrec P.Plog ((P.Y k : ℚ)).num.toNat
      ((P.Y k : ℚ)).den + 1) < E)
    (hnum : P.κ0h.num.natAbs < 2 ^ E) (hden : (P.κ0h.den : ℤ).natAbs < 2 ^ E)
    (hm : (P.κ0h.num * 2 ^ P.Plog).natAbs < 2 ^ E)
    (hD : (0 : ℤ) < 4 * (FixedPoint.lnDyNum P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den
      - 2 ^ (P.Plog - 1)))
    (haE : (FixedPoint.lnDyNum P.Plog X.num.toNat X.den).natAbs < 2 ^ E)
    (hbE : (FixedPoint.lnDyNum P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den).natAbs < 2 ^ E)
    (hbhE : (FixedPoint.lnDyNum P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den
      - 2 ^ (P.Plog - 1)).natAbs < 2 ^ E)
    (hdivE : (4 * (FixedPoint.lnDyNum P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den
      - 2 ^ (P.Plog - 1))).natAbs < 2 ^ E)
    (ha : a = FixedPoint.lnDyNum P.Plog X.num.toNat X.den)
    (hb : b = FixedPoint.lnDyNum P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den)
    (hc : c = P.κ0h.num * 2 ^ P.Plog / (P.κ0h.den : ℤ))
    (hnumE : (10 * (P.ucap : ℤ) * (4 * (P.u0raw X k * (b - c)) - a)).natAbs < 2 ^ E)
    (hdenE : (4 * (P.u0raw X k * 2 ^ P.Plog)).natAbs < 2 ^ E)
    (hcE : c.natAbs < 2 ^ E) (hbcE : (b - c).natAbs < 2 ^ E)
    (h4pE : (4 * (P.u0raw X k * (b - c))).natAbs < 2 ^ E)
    (hqE : (4 * (P.u0raw X k * (b - c)) - a).natAbs < 2 ^ E)
    (h10E : (10 * (P.ucap : ℤ)).natAbs < 2 ^ E)
    (hYg : TunedOut P (P.u0raw X k) (P.ℓstar X k) →
      Comp.DetB (Tuned.ygridC prim P (P.Y k) (P.ℓstar X k).toNat)
        ((P.ygrid k (P.ℓstar X k).toNat : ℕ) : ℤ) tG sG)
    (hu0out : (P.u0raw X k).natAbs < 2 ^ E) (hlsout : (P.ℓstar X k).natAbs < 2 ^ E)
    (hygout : TunedOut P (P.u0raw X k) (P.ℓstar X k) →
      ((P.ygrid k (P.ℓstar X k).toNat : ℕ) : ℤ).natAbs < 2 ^ E) :
    Comp.DetB (Tuned.tunedC prim P X k Lx Ly) (P.tuned X k)
      ((3 * Lx + 16 * FixedPoint.lnPrec P.Plog X.num.toNat X.den + 16) * (prim.C * E ^ 2) +
          ((3 * Ly + 16 * FixedPoint.lnPrec P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den + 16)
                * (prim.C * E ^ 2) +
            ((P.Plog - 1) * (prim.C * E ^ 2) + 3 * (prim.C * E ^ 2))) +
        ((3 * Lx + 16 * FixedPoint.lnPrec P.Plog X.num.toNat X.den + 16) * (prim.C * E ^ 2) +
            ((3 * Ly + 16 * FixedPoint.lnPrec P.Plog ((P.Y k : ℚ)).num.toNat ((P.Y k : ℚ)).den + 16)
                  * (prim.C * E ^ 2) +
              ((P.Plog + 3) * (prim.C * E ^ 2) +
                ((3 * Lx + 16 * FixedPoint.lnPrec P.Plog X.num.toNat X.den + 16)
                      * (prim.C * E ^ 2) +
                    ((3 * Ly + 16 * FixedPoint.lnPrec P.Plog ((P.Y k : ℚ)).num.toNat
                          ((P.Y k : ℚ)).den + 16) * (prim.C * E ^ 2) +
                      ((P.Plog - 1) * (prim.C * E ^ 2) + 3 * (prim.C * E ^ 2))) +
                  (P.Plog * (prim.C * E ^ 2) + 7 * (prim.C * E ^ 2))))) +
          tG))
      (max (max (23 * (E + 1) + prim.C * E)
            (E + 1 + max (23 * (E + 1) + prim.C * E) (8 * (E + 1) + prim.C * E)))
        (E + 1 +
          max
            (max (23 * (E + 1) + prim.C * E)
              (E + 1 +
                max (23 * (E + 1) + prim.C * E)
                  (E + 1 +
                    max (7 * (E + 1) + prim.C * E)
                      (E + 1 +
                        max
                          (max (23 * (E + 1) + prim.C * E)
                            (E + 1 + max (23 * (E + 1) + prim.C * E) (8 * (E + 1) + prim.C * E)))
                          (12 * (E + 1) + prim.C * E)))))
            (E + 1 + max sG (E + 1)))) := by
  have hU := detB_u0C_coarse prim P hX1 hYk1 hP1 hE (by omega) hukX huLX hvLX hLEX hbigX
    hukY huLY hvLY hLEY hbigY hD haE hbE hbhE hdivE
  have hL := detB_lstarC_coarse prim P hX1 hYk1 hκ hu0pos hE hP hukX huLX hvLX hLEX hbigX
    hukY huLY hvLY hLEY hbigY hnum hden hm hU ha hb hc hnumE hdenE hu0out hcE
    (by rw [ha]; exact haE) (by rw [hb]; exact hbE) hbcE h4pE hqE h10E
  exact detB_tunedC prim P hin hU hL hYg hu0out hlsout hygout

end Tuned

end IntegerFactorization
