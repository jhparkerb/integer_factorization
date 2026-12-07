module

public import IntegerFactorization.Sec6.FixedPointComp
import IntegerFactorization.AuditAttr

@[expose] public section

/-!
# The fixed-point routines of Lemma 2.8 as computations (proof of Lemma 2.8, PDF pp. 12–13)

`Params/FixedPoint.lean` holds the values the algorithm of Lemma 2.8 computes and their error
analysis; `Sec6/FixedPointComp.lean` computes the two series (`Primitives.expSumC`,
`Primitives.atanhSumC`) from the §2.1 primitives. This file computes the rest of that library
from the same primitives, each routine with a value lemma (it returns exactly the
`FixedPoint` value, so the error analysis applies unchanged) and a `Comp.DetB` cost polynomial in
the precision and the operand bit bound:

* `Primitives.log2FloorC`: `m = ⌊log₂(u/v)⌋` with `2^m`, by one `divmod` and a halving loop
  (`l2Pass`), the counter and the power advanced with it; `detB_log2FloorC`.
* `Primitives.roundDyC`: the numerator of `FixedPoint.roundDy P W R`
  (`⌊(R + 2^{W−P−1})/2^{W−P}⌋`, the nearest multiple of `2^{−P}` to `R/2^W`); `detB_roundDyC`.
* `Primitives.lnFixC`: `FixedPoint.lnFix W u v = 2m·atanhSum W 1 3 W + 2·atanhSum W (u − 2^m v)
  (u + 2^m v) W`, the paper's reduction `ln(u/v) = m ln 2 + ln s` (p. 12); `detB_lnFixC`.
* `Primitives.lnDyC`: the numerator of `ln̂(u/v)` at precision `P` (`FixedPoint.lnDy`), and
  `Primitives.halfLn2DyC`: the numerator of `κ̂₀ = FixedPoint.halfLn2Dy P`.
* `Primitives.powC`, `Primitives.rootFloorC`: `⌊A^{1/k}⌋` by the paper's binary search on `k`-th
  powers (pp. 12–13), one `divmod`, one `add` and `k` `mul` per bit (`rfPass`), **not**
  `Nat.findGreatest`; `Primitives.rootDyC` is that search on the `2^{−30}` grid
  (`FixedPoint.rootDy`).
* `Primitives.reduce2C`: a dyadic `R/2^P` in lowest terms, the numerator and denominator
  `FixedPoint.expDy` and `FixedPoint.lnDy` read off a rational.
* `Primitives.expCeilC`, `Primitives.expFloorC`: `⌈expDy P t⌉`, `⌊expDy P t⌋` (`expCeil`,
  `expFloor`), the integer roundings of the
  exponential series.
* `Primitives.expScaleCeilC`, `Primitives.expScaleFloorC`: `⌈a · expDy P t⌉`, `⌊a · expDy P t⌋`
  for a rational `a = an/ad ≥ 0` and **either sign of `t`**, the reciprocal branch
  `2^W / expSum` of `expDy` included (the flag `neg`); the series, then two `mul` on the
  numerator and the denominator and one `divmod`. `FixedPoint.scaleCeil_nonneg`,
  `FixedPoint.scaleCeil_neg`, `FixedPoint.scaleFloor_nonneg`, `FixedPoint.scaleFloor_neg` are
  their values, and `detB_expScaleCeilC`, `detB_expScaleFloorC` their cost.
* `FixedPoint.rootFloor_two`: `Nat.sqrt` is the same binary search at `k = 2`, so `sqrtDy`
  (`FixedPoint.sqrtDy_eq_rootFloor`) is `rootFloorC`, not a search of its own.

Every integer these routines handle is charged to a §2.1 primitive. The precisions and loop
lengths (`W`, the number of terms, the fuel of a loop that stops by its own test) are counters
(`docs/costs.md` §A, loop control).
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open _root_.IntegerFactorization.Comp LapCost

namespace FixedPoint

/-! ### The halving loop of `⌊log₂(u/v)⌋` -/

/-- One pass of the halving loop on the state `(y, k, 2^k)`. -/
def l2Step (s : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  if s.1 ≤ 1 then s else (s.1 / 2, s.2.1 + 1, 2 * s.2.2)

/-- After `j` passes from `(q, 0, 1)`: the state is `(Y, K, 2^K)` with
`K + ⌊log₂ Y⌋ = ⌊log₂ q⌋` and `Y ≤ max 1 (q / 2^j)`. -/
def L2Inv (q j : ℕ) (s : ℤ × ℤ × ℤ) : Prop :=
  ∃ Y K : ℕ, s = ((Y : ℤ), (K : ℤ), 2 ^ K) ∧ K + Nat.log 2 Y = Nat.log 2 q ∧
    Y ≤ max 1 (q / 2 ^ j)

theorem log2_le_of_lt {q L : ℕ} (hq : q < 2 ^ L) : Nat.log 2 q ≤ L := by
  by_cases hq0 : q = 0
  · rw [hq0]; simp
  · exact (Nat.log_lt_of_lt_pow hq0 hq).le

theorem L2Inv.start (q : ℕ) : L2Inv q 0 ((q : ℤ), 0, 1) :=
  ⟨q, 0, by norm_num, by simp, by simp⟩

theorem L2Inv.step {q j : ℕ} {s : ℤ × ℤ × ℤ} (h : L2Inv q j s) : L2Inv q (j + 1) (l2Step s) := by
  obtain ⟨Y, K, rfl, hK, hY⟩ := h
  by_cases h1 : Y ≤ 1
  · have h2 : ((Y : ℤ)) ≤ 1 := by exact_mod_cast h1
    refine ⟨Y, K, ?_, hK, by omega⟩
    unfold l2Step
    split_ifs with hc
    · rfl
    · exact absurd h2 hc
  · have h2 : ¬ ((Y : ℤ)) ≤ 1 := by
      simp only [not_le]
      exact_mod_cast (by omega : 1 < Y)
    refine ⟨Y / 2, K + 1, ?_, ?_, ?_⟩
    · unfold l2Step
      split_ifs with hc
      · exact absurd hc h2
      · refine Prod.ext ?_ (Prod.ext (by push_cast; ring) (by push_cast; ring))
        show (Y : ℤ) / 2 = ((Y / 2 : ℕ) : ℤ)
        omega
    · have hd : Nat.log 2 (Y / 2) = Nat.log 2 Y - 1 := Nat.log_div_base 2 Y
      have hp : 0 < Nat.log 2 Y := Nat.log_pos (by norm_num) (by omega)
      omega
    · have hq : 2 ≤ q / 2 ^ j := by
        rcases le_or_gt (q / 2 ^ j) 1 with hc | hc
        · simp only [max_eq_left hc] at hY; omega
        · omega
      calc Y / 2 ≤ (q / 2 ^ j) / 2 := Nat.div_le_div_right (by omega)
        _ = q / 2 ^ (j + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
        _ ≤ max 1 (q / 2 ^ (j + 1)) := le_max_right _ _

theorem L2Inv.final {q L : ℕ} {s : ℤ × ℤ × ℤ} (h : L2Inv q L s) (hq : q < 2 ^ L) :
    s.2 = (((Nat.log 2 q : ℕ) : ℤ), 2 ^ Nat.log 2 q) := by
  obtain ⟨Y, K, rfl, hK, hY⟩ := h
  rw [Nat.div_eq_of_lt hq] at hY
  have hY1 : Y ≤ 1 := by simpa using hY
  have hz : Nat.log 2 Y = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hY1 with rfl | rfl <;> simp
  have hKq : K = Nat.log 2 q := by omega
  subst hKq
  rfl

/-- The halving loop keeps `y ≤ max 1 q` and `k ≤ ⌊log₂ q⌋`. -/
theorem L2Inv.bounds {q j : ℕ} {s : ℤ × ℤ × ℤ} (h : L2Inv q j s) :
    ∃ Y K : ℕ, s = ((Y : ℤ), (K : ℤ), 2 ^ K) ∧ Y ≤ max 1 q ∧ K ≤ Nat.log 2 q := by
  obtain ⟨Y, K, rfl, hK, hY⟩ := h
  have : q / 2 ^ j ≤ q := Nat.div_le_self _ _
  exact ⟨Y, K, rfl, by omega, by omega⟩

/-! ### The binary search on `k`-th powers -/

/-- One pass of the binary search: halve the step `b`, and take `c + b/2` if its `k`-th power is
still `≤ A`. -/
def rfStep (k : ℕ) (A : ℤ) (s : ℤ × ℤ) : ℤ × ℤ :=
  (if (s.1 + s.2 / 2) ^ k ≤ A then s.1 + s.2 / 2 else s.1, s.2 / 2)

/-- After `j` passes on `[0, 2^L)`: `c^k ≤ A < (c + b)^k` with `b = 2^{L−j}`. -/
def RfInv (k : ℕ) (A : ℤ) (L j : ℕ) (s : ℤ × ℤ) : Prop :=
  ∃ c : ℕ, s = ((c : ℤ), 2 ^ (L - j)) ∧ (c : ℤ) ^ k ≤ A ∧ A < ((c : ℤ) + 2 ^ (L - j)) ^ k

theorem RfInv.start {k : ℕ} (hk : 1 ≤ k) {A : ℤ} (hA : 0 ≤ A) {L : ℕ} (hAL : A < 2 ^ (L * k)) :
    RfInv k A L 0 (0, 2 ^ L) := by
  refine ⟨0, by simp, by simpa [zero_pow (by omega : k ≠ 0)] using hA, ?_⟩
  simpa [pow_mul] using hAL

theorem RfInv.step {k : ℕ} {A : ℤ} {L j : ℕ} (hj : j < L) {s : ℤ × ℤ}
    (h : RfInv k A L j s) : RfInv k A L (j + 1) (rfStep k A s) := by
  obtain ⟨c, rfl, h1, h2⟩ := h
  have he : L - j = (L - (j + 1)) + 1 := by omega
  have hb : (2 : ℤ) ^ (L - j) / 2 = 2 ^ (L - (j + 1)) := by
    rw [he, pow_succ]; omega
  unfold rfStep
  simp only [hb]
  by_cases hc : ((c : ℤ) + 2 ^ (L - (j + 1))) ^ k ≤ A
  · refine ⟨c + 2 ^ (L - (j + 1)), ?_, by push_cast; exact hc, ?_⟩
    · refine Prod.ext ?_ rfl
      show (if ((c : ℤ) + 2 ^ (L - (j + 1))) ^ k ≤ A then (c : ℤ) + 2 ^ (L - (j + 1)) else (c : ℤ))
        = ((c + 2 ^ (L - (j + 1)) : ℕ) : ℤ)
      split_ifs
      push_cast; ring
    · have e : ((c : ℤ) + 2 ^ (L - (j + 1))) + 2 ^ (L - (j + 1)) = (c : ℤ) + 2 ^ (L - j) := by
        rw [he, pow_succ]; ring
      push_cast
      rw [e]
      exact h2
  · refine ⟨c, ?_, h1, by omega⟩
    refine Prod.ext ?_ rfl
    show (if ((c : ℤ) + 2 ^ (L - (j + 1))) ^ k ≤ A then (c : ℤ) + 2 ^ (L - (j + 1)) else (c : ℤ))
      = ((c : ℕ) : ℤ)
    split_ifs
    rfl

/-- `c^k ≤ A < (c + 1)^k` pins `c` down: it is `rootFloor k A`. -/
theorem rootFloor_eq_of_spec {k : ℕ} (hk : 1 ≤ k) {A c : ℕ} (h1 : c ^ k ≤ A)
    (h2 : A < (c + 1) ^ k) : c = rootFloor k A := by
  obtain ⟨d1, d2⟩ := rootFloor_spec hk A
  set d := rootFloor k A
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : (c + 1) ^ k ≤ d ^ k := Nat.pow_le_pow_left (by omega) k
    omega
  · have : (d + 1) ^ k ≤ c ^ k := Nat.pow_le_pow_left (by omega) k
    omega

theorem RfInv.final {k : ℕ} (hk : 1 ≤ k) {A : ℤ} {L : ℕ} {s : ℤ × ℤ}
    (h : RfInv k A L L s) : s.1 = ((rootFloor k A.toNat : ℕ) : ℤ) := by
  obtain ⟨c, rfl, h1, h2⟩ := h
  simp only [Nat.sub_self, pow_zero] at h1 h2
  have hA : 0 ≤ A := le_trans (by positivity) h1
  have e1 : c ^ k ≤ A.toNat := by
    have : ((c ^ k : ℕ) : ℤ) ≤ A := by push_cast; exact h1
    omega
  have e2 : A.toNat < (c + 1) ^ k := by
    have : A < (((c + 1) ^ k : ℕ) : ℤ) := by push_cast; exact h2
    omega
  exact congrArg _ (rootFloor_eq_of_spec hk e1 e2)

/-! ### A size bound for the `atanh` series -/

/-- `atanh z ≤ 1` for `0 ≤ z ≤ 1/3`. -/
theorem atanhR_le_one {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 3) : atanhR z ≤ 1 := by
  have hz : (0 : ℝ) < 1 - z := by linarith
  have ha : Real.log (1 + z) ≤ z := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + z by linarith)
    linarith
  have hb : -Real.log (1 - z) ≤ z / (1 - z) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 - z)⁻¹ by positivity)
    rw [Real.log_inv] at h
    have he : (1 - z)⁻¹ - 1 = z / (1 - z) := by field_simp; ring
    linarith [he ▸ h]
  have hc : z / (1 - z) ≤ 1 := by
    rw [div_le_one hz]; linarith
  unfold atanhR
  linarith

/-- **`atanhSum W a b W ≤ 2^W`** for `0 < b`, `3a ≤ b` (the series sums to `atanh(a/b) ≤ 1`). -/
theorem atanhSum_le_two_pow {W a b : ℕ} (hb : 0 < b) (hab : 3 * a ≤ b) :
    atanhSum W a b W ≤ 2 ^ W := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have h0 : (0 : ℝ) ≤ (a : ℝ) / b := by positivity
  have h1 : (a : ℝ) / b ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hbR (by norm_num)]
    have : (3 * a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  have h := (atanhSum_err (W := W) hb hab).1
  have h2 := atanhR_le_one h0 h1
  have h3 : (atanhSum W a b W : ℝ) ≤ 2 ^ W := by
    have : (2 : ℝ) ^ W * atanhR ((a : ℝ) / b) ≤ 2 ^ W * 1 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  exact_mod_cast h3

/-! ### The numerators the routines return -/

/-- `roundDy P W R` is the value of the numerator `Primitives.roundDyC` returns, on the grid
`2^{−P}ℤ`. -/
theorem roundDy_eq_div (P W : ℕ) (R : ℤ) :
    roundDy P W R = (((R + 2 ^ (W - P - 1)) / 2 ^ (W - P) : ℤ) : ℚ) / 2 ^ P := rfl

/-- The integer `roundDyC` returns for `ln̂(u/v)` at precision `P`: `lnDy P (u/v) = ·/2^P`. -/
def lnDyNum (P u v : ℕ) : ℤ :=
  ((lnFix (lnPrec P u v) u v : ℕ) + 2 ^ (lnPrec P u v - P - 1)) / 2 ^ (lnPrec P u v - P)

theorem lnDy_eq_num {P : ℕ} {x : ℚ} (hx : 1 ≤ x) :
    lnDy P x = ((lnDyNum P x.num.toNat x.den : ℤ) : ℚ) / 2 ^ P := by
  unfold lnDy lnDyNum
  split_ifs
  exact roundDy_eq_div _ _ _

/-- The integer `halfLn2DyC` returns for `κ̂₀`: `halfLn2Dy P = ·/2^P`. -/
def halfLn2Num (P : ℕ) : ℤ :=
  ((lnFix (lnPrec P 2 1) 2 1 : ℕ) + 2 ^ (lnPrec P 2 1 + 1 - P - 1)) / 2 ^ (lnPrec P 2 1 + 1 - P)

theorem halfLn2Dy_eq_num (P : ℕ) :
    halfLn2Dy P = ((halfLn2Num P : ℤ) : ℚ) / 2 ^ P := roundDy_eq_div _ _ _

/-! ### Stripping the factors of two of a dyadic -/

/-- `R/2^P` in lowest terms: halve `R` while it is even, at most `P` times. -/
def strip2 : ℤ → ℕ → ℤ × ℕ
  | R, 0 => (R, 0)
  | R, (P + 1) => if R % 2 = 0 then strip2 (R / 2) P else (R, P + 1)

theorem strip2_succ_even {R : ℤ} {P : ℕ} (h : R % 2 = 0) :
    strip2 R (P + 1) = strip2 (R / 2) P := by
  rw [show strip2 R (P + 1) = if R % 2 = 0 then strip2 (R / 2) P else (R, P + 1) from rfl]
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

theorem strip2_succ_odd {R : ℤ} {P : ℕ} (h : ¬ (R % 2 = 0)) :
    strip2 R (P + 1) = (R, P + 1) := by
  rw [show strip2 R (P + 1) = if R % 2 = 0 then strip2 (R / 2) P else (R, P + 1) from rfl]
  exact ite_eq_right_of_eq_false _ _ (eq_false h)

theorem strip2_le : ∀ (P : ℕ) (R : ℤ), (strip2 R P).2 ≤ P
  | 0, R => le_rfl
  | P + 1, R => by
    unfold strip2
    split_ifs
    · exact (strip2_le P (R / 2)).trans (by omega)
    · exact le_rfl

theorem strip2_spec : ∀ (P : ℕ) (R : ℤ),
    (strip2 R P).1 * 2 ^ (P - (strip2 R P).2) = R
  | 0, R => by simp [strip2]
  | P + 1, R => by
    unfold strip2
    split_ifs with h
    · have hle := strip2_le P (R / 2)
      have he : P + 1 - (strip2 (R / 2) P).2 = (P - (strip2 (R / 2) P).2) + 1 := by omega
      rw [he, pow_succ, ← mul_assoc, strip2_spec P (R / 2)]
      omega
    · simp

theorem strip2_odd : ∀ (P : ℕ) (R : ℤ),
    (strip2 R P).2 = 0 ∨ ¬ (2 ∣ (strip2 R P).1)
  | 0, R => Or.inl rfl
  | P + 1, R => by
    unfold strip2
    split_ifs with h
    · exact strip2_odd P (R / 2)
    · exact Or.inr (by omega)

/-- One pass of the reduction of `R/2^j` to lowest terms: halve `R` and `j` while `R` is
even. -/
def r2Step (s : ℤ × ℤ) : ℤ × ℤ :=
  if s.2 = 0 ∨ s.1 % 2 ≠ 0 then s else (s.1 / 2, s.2 - 1)

/-- The reduction keeps `|R'| ≤ |R|` and `j ≤ P`. -/
def R2Inv (R : ℤ) (P : ℕ) (s : ℤ × ℤ) : Prop :=
  ∃ (R' : ℤ) (j : ℕ), s = (R', (j : ℤ)) ∧ R'.natAbs ≤ R.natAbs ∧ j ≤ P

theorem R2Inv.start (R : ℤ) (P : ℕ) : R2Inv R P (R, (P : ℤ)) := ⟨R, P, rfl, le_rfl, le_rfl⟩

theorem R2Inv.step {R : ℤ} {P : ℕ} {s : ℤ × ℤ} (h : R2Inv R P s) :
    R2Inv R P (r2Step s) := by
  obtain ⟨R', j, rfl, hR, hj⟩ := h
  unfold r2Step
  split_ifs with hc
  · exact ⟨R', j, rfl, hR, hj⟩
  · refine ⟨R' / 2, j - 1, ?_, ?_, by omega⟩
    · refine Prod.ext rfl ?_
      have hj0 : j ≠ 0 := by
        intro h0; exact hc (Or.inl (by simp [h0]))
      show ((j : ℤ)) - 1 = ((j - 1 : ℕ) : ℤ)
      omega
    · have := Int.natAbs_ediv_le_natAbs R' 2
      omega

/-- Odd states are fixed points of the reduction. -/
theorem r2Step_fix : ∀ (n : ℕ) {s : ℤ × ℤ}, r2Step s = s →
    (List.replicate n ()).foldl (fun s _ => r2Step s) s = s
  | 0, s, _ => by simp
  | n + 1, s, h => by
    rw [List.replicate_succ, List.foldl_cons, h]
    exact r2Step_fix n h

theorem foldl_r2Step : ∀ (P : ℕ) (R : ℤ),
    (List.replicate P ()).foldl (fun s _ => r2Step s) (R, (P : ℤ)) =
      ((strip2 R P).1, (((strip2 R P).2 : ℕ) : ℤ))
  | 0, R => by simp [strip2]
  | P + 1, R => by
    rw [List.replicate_succ, List.foldl_cons]
    by_cases h : R % 2 = 0
    · have hst : r2Step (R, ((P + 1 : ℕ) : ℤ)) = (R / 2, (P : ℤ)) := by
        unfold r2Step
        split_ifs with hc
        · exact absurd hc (by push Not; exact ⟨by push_cast; omega, h⟩)
        · refine Prod.ext rfl ?_
          push_cast
          ring
      rw [hst, foldl_r2Step P (R / 2), strip2_succ_even h]
    · have hfix : r2Step (R, ((P + 1 : ℕ) : ℤ)) = (R, ((P + 1 : ℕ) : ℤ)) := by
        unfold r2Step
        split_ifs with hc
        · rfl
        · exact absurd (Or.inr h) hc
      rw [hfix, r2Step_fix P hfix, strip2_succ_odd h]

/-- `R/2^j` with `R` odd or `j = 0` is a rational in lowest terms: its numerator and
denominator are `R` and `2^j`. -/
theorem num_den_of_strip {R : ℤ} {j : ℕ} (h : j = 0 ∨ ¬ (2 ∣ R)) :
    (((R : ℚ)) / 2 ^ j).num = R ∧ (((R : ℚ)) / 2 ^ j).den = 2 ^ j := by
  have hcop : Nat.Coprime R.natAbs (((2 : ℤ)) ^ j).natAbs := by
    rw [Primitives.two_pow_natAbs]
    rcases h with rfl | h
    · simp
    · refine Nat.Coprime.pow_right _ (((Nat.prime_two.coprime_iff_not_dvd).2 ?_).symm)
      intro hd
      exact h (Int.natAbs_dvd_natAbs.1 hd)
  have hb0 : (0 : ℤ) < 2 ^ j := by positivity
  have he : ((R : ℚ)) / 2 ^ j = ((R : ℚ)) / ((((2 : ℤ) ^ j : ℤ)) : ℚ) := by push_cast; ring
  rw [he]
  refine ⟨Rat.num_div_eq_of_coprime hb0 hcop, ?_⟩
  have hd := Rat.den_div_eq_of_coprime hb0 hcop
  have e2 : ((2 : ℤ)) ^ j = ((2 ^ j : ℕ) : ℤ) := by push_cast; ring
  rw [e2] at hd
  exact_mod_cast hd

/-! ### Ceilings and sizes -/

/-- `⌈p/2^q⌉₊` is the integer `−((−p)/2^q)` the routines return. -/
theorem natCeil_div_pow2 (p : ℤ) (q : ℕ) :
    ⌈((p : ℚ)) / 2 ^ q⌉₊ = (-((-p) / 2 ^ q)).toNat := by
  have hd : ((p : ℚ)) / 2 ^ q = ((p : ℤ) : ℚ) / ((2 ^ q : ℕ) : ℚ) := by push_cast; ring
  rw [← Int.ceil_toNat, hd, Rat.ceil_intCast_div_natCast]
  norm_num

/-- `⌈eᵗ⌉` for `t ≥ 0` is the integer `expCeilC` returns. -/
theorem expCeil_eq_num (P : ℕ) {t : ℚ} (ht : 0 ≤ t) :
    _root_.IntegerFactorization.expCeil P t =
      (-((-((expSum (expW P t) t.num.toNat t.den (expM t + expW P t + 2) : ℕ) : ℤ))
        / 2 ^ expW P t)).toNat := by
  unfold _root_.IntegerFactorization.expCeil expDy
  rw [ite_eq_left ht, abs_of_nonneg ht]
  simpa using natCeil_div_pow2
    ((expSum (expW P t) t.num.toNat t.den (expM t + expW P t + 2) : ℕ) : ℤ) (expW P t)

/-- `m = ⌈2|t|⌉` for `t ≥ 0` is the integer the routine returns. -/
theorem expM_eq_num {t : ℚ} (ht : 0 ≤ t) :
    expM t = (-((-(2 * t.num)) / (t.den : ℤ))).toNat := by
  unfold expM
  rw [abs_of_nonneg ht]
  have h : 2 * t = ((2 * t.num : ℤ) : ℚ) / ((t.den : ℕ) : ℚ) := by
    rw [show ((2 * t.num : ℤ) : ℚ) = 2 * (t.num : ℚ) from by push_cast; ring, mul_div_assoc,
      Rat.num_div_den]
  rw [h, ← Int.ceil_toNat, Rat.ceil_intCast_div_natCast]

/-- `⌊eᵗ⌋` for `t ≥ 0` is the natural number `expFloorC` returns. -/
theorem expFloor_eq_num (P : ℕ) {t : ℚ} (ht : 0 ≤ t) :
    _root_.IntegerFactorization.expFloor P t =
      expSum (expW P t) t.num.toNat t.den (expM t + expW P t + 2) / 2 ^ expW P t := by
  unfold _root_.IntegerFactorization.expFloor expDy
  rw [ite_eq_left ht, abs_of_nonneg ht]
  have hd : ((expSum (expW P t) t.num.toNat t.den (expM t + expW P t + 2) : ℕ) : ℚ)
      / 2 ^ expW P t
      = ((expSum (expW P t) t.num.toNat t.den (expM t + expW P t + 2) : ℕ) : ℚ)
        / ((2 ^ expW P t : ℕ) : ℚ) := by push_cast; ring
  rw [hd, Nat.floor_div_eq_div]

/-- `P_log = ⌈60·(C/2^30)² + 40⌉` is the integer the routine returns. -/
theorem plog_eq_num (C : ℤ) :
    ⌈60 * (((C : ℚ)) / 2 ^ 30) ^ 2 + 40⌉₊ =
      (-((-(60 * C ^ 2 + 40 * 2 ^ 60)) / 2 ^ 60)).toNat := by
  have h : 60 * (((C : ℚ)) / 2 ^ 30) ^ 2 + 40 = ((60 * C ^ 2 + 40 * 2 ^ 60 : ℤ) : ℚ) / 2 ^ 60 := by
    push_cast
    ring
  rw [h]
  exact natCeil_div_pow2 _ _

/-- `R/2^P` and its reduced form `strip2 R P` are the same rational. -/
theorem strip2_eq_div (P : ℕ) (R : ℤ) :
    ((R : ℚ)) / 2 ^ P = (((strip2 R P).1 : ℚ)) / 2 ^ (strip2 R P).2 := by
  have hle := strip2_le P R
  have hs := strip2_spec P R
  set R' := (strip2 R P).1 with hR'
  set j := (strip2 R P).2 with hj
  have he : (P - j) + j = P := by omega
  rw [div_eq_div_iff (by positivity) (by positivity), ← hs]
  push_cast
  rw [mul_assoc, ← pow_add, he]

/-- The partial result of the binary search is below `2^L`. -/
theorem rfInv_lt {k : ℕ} (hk : 1 ≤ k) {A : ℤ} {L j : ℕ} {s : ℤ × ℤ} (h : RfInv k A L j s)
    (hAL : A < 2 ^ (L * k)) : ∃ c : ℕ, s = ((c : ℤ), 2 ^ (L - j)) ∧ c < 2 ^ L := by
  obtain ⟨c, rfl, h1, h2⟩ := h
  refine ⟨c, rfl, ?_⟩
  have hlt : ((c : ℤ)) ^ k < (((2 : ℤ)) ^ L) ^ k := by
    rw [← pow_mul]
    exact lt_of_le_of_lt h1 hAL
  have hcn : (c : ℤ) ^ k < ((2 ^ L : ℕ) : ℤ) ^ k := by push_cast at hlt ⊢; exact hlt
  have : c ^ k < (2 ^ L) ^ k := by exact_mod_cast hcn
  exact lt_of_pow_lt_pow_left₀ k (Nat.zero_le _) this

/-- `rootDy k A` is the value of the integer `rootDyC` returns on the grid `2^{−30}ℤ`. -/
theorem rootDy_eq_num {k : ℕ} {num : ℤ} (hnum : 0 ≤ num) {s : ℕ} (hs : 30 * k ≤ s) :
    rootDy k (((num : ℚ)) / 2 ^ s) =
      ((rootFloor k (num / 2 ^ (s - 30 * k)).toNat : ℕ) : ℚ) / 2 ^ 30 := by
  set N := num.toNat with hN
  have hnN : num = (N : ℤ) := (Int.toNat_of_nonneg hnum).symm
  have he : (s - 30 * k) + 30 * k = s := by omega
  have hsplit : (2 : ℚ) ^ s = 2 ^ (s - 30 * k) * 2 ^ (30 * k) := by rw [← pow_add, he]
  have hA : ((num : ℚ)) / 2 ^ s * 2 ^ (30 * k) = ((N : ℕ) : ℚ) / ((2 ^ (s - 30 * k) : ℕ) : ℚ) := by
    rw [hnN]
    push_cast
    rw [hsplit, ← div_div, div_mul_cancel₀ _ (by positivity : ((2 : ℚ)) ^ (30 * k) ≠ 0)]
  have hfl : ⌊((num : ℚ)) / 2 ^ s * 2 ^ (30 * k)⌋₊ = (num / 2 ^ (s - 30 * k)).toNat := by
    rw [hA, Nat.floor_div_eq_div]
    rw [hnN]
    have : ((N : ℤ)) / 2 ^ (s - 30 * k) = ((N / 2 ^ (s - 30 * k) : ℕ) : ℤ) :=
      (Nat.ToInt.div_congr rfl (by push_cast; ring)).symm
    rw [this, Int.toNat_natCast]
  unfold rootDy
  rw [hfl]

/-- `lnFix` is below `2^{W+1}(m+1)`. -/
theorem lnFix_le {W u v : ℕ} (hv : 1 ≤ v) (hvu : v ≤ u) :
    lnFix W u v ≤ 2 ^ (W + 1) * (log2Floor u v + 1) := by
  set m := log2Floor u v with hm
  obtain ⟨hm1, hm2⟩ := log2Floor_spec hv hvu
  rw [← hm] at hm1 hm2
  have hA1 : atanhSum W 1 3 W ≤ 2 ^ W := atanhSum_le_two_pow (by norm_num) (by norm_num)
  have hBpos : 0 < u + 2 ^ m * v := by omega
  have hab : 3 * (u - 2 ^ m * v) ≤ u + 2 ^ m * v := by
    have e : (2 : ℕ) ^ (m + 1) * v = 2 * (2 ^ m * v) := by ring
    omega
  have hA2 : atanhSum W (u - 2 ^ m * v) (u + 2 ^ m * v) W ≤ 2 ^ W :=
    atanhSum_le_two_pow hBpos hab
  have e : lnFix W u v = 2 * m * atanhSum W 1 3 W +
      2 * atanhSum W (u - 2 ^ m * v) (u + 2 ^ m * v) W := rfl
  have hb1 : 2 * m * atanhSum W 1 3 W ≤ 2 ^ (W + 1) * m := by
    calc 2 * m * atanhSum W 1 3 W ≤ 2 * m * 2 ^ W := Nat.mul_le_mul_left _ hA1
      _ = 2 ^ (W + 1) * m := by rw [pow_succ]; ring
  have hb2 : 2 * atanhSum W (u - 2 ^ m * v) (u + 2 ^ m * v) W ≤ 2 ^ (W + 1) := by
    calc 2 * atanhSum W (u - 2 ^ m * v) (u + 2 ^ m * v) W ≤ 2 * 2 ^ W :=
          Nat.mul_le_mul_left _ hA2
      _ = 2 ^ (W + 1) := by rw [pow_succ]; ring
  have : 2 ^ (W + 1) * m + 2 ^ (W + 1) = 2 ^ (W + 1) * (m + 1) := by ring
  omega

theorem lnDyNum_nonneg (P u v : ℕ) : 0 ≤ lnDyNum P u v :=
  Int.ediv_nonneg (by positivity) (by positivity)

/-- The integer `lnDyC` returns is below `2^{P+1}(m+1) + 1`. -/
theorem lnDyNum_le (P : ℕ) {u v : ℕ} (hv : 1 ≤ v) (hvu : v ≤ u) :
    lnDyNum P u v ≤ 2 ^ (P + 1) * (log2Floor u v + 1) + 1 := by
  set m := log2Floor u v with hm
  have hw1 : lnPrec P u v - P - 1 = P + m + 9 := by unfold lnPrec; omega
  have hw2 : lnPrec P u v - P = P + m + 10 := by unfold lnPrec; omega
  have hwe : lnPrec P u v + 1 = 2 * P + m + 11 := by unfold lnPrec; omega
  have hD : (0 : ℤ) < 2 ^ (P + m + 10) := by positivity
  have hlfN : lnFix (lnPrec P u v) u v ≤ 2 ^ (2 * P + m + 11) * (m + 1) := by
    have h := lnFix_le (W := lnPrec P u v) hv hvu
    rw [← hm, hwe] at h
    exact h
  have hlf : ((lnFix (lnPrec P u v) u v : ℕ) : ℤ) ≤ 2 ^ (2 * P + m + 11) * (m + 1) := by
    exact_mod_cast hlfN
  have e : ((2 : ℤ) ^ (P + 1) * (m + 1) + 1) * 2 ^ (P + m + 10)
      = 2 ^ (2 * P + m + 11) * (m + 1) + 2 ^ (P + m + 10) := by
    have e1 : (2 : ℤ) ^ (P + 1) * 2 ^ (P + m + 10) = 2 ^ (2 * P + m + 11) := by
      rw [← pow_add]
      congr 1
      omega
    calc ((2 : ℤ) ^ (P + 1) * (m + 1) + 1) * 2 ^ (P + m + 10)
        = 2 ^ (P + 1) * 2 ^ (P + m + 10) * (m + 1) + 2 ^ (P + m + 10) := by ring
      _ = 2 ^ (2 * P + m + 11) * (m + 1) + 2 ^ (P + m + 10) := by rw [e1]
  have e2 : (2 : ℤ) ^ (P + m + 9) ≤ 2 ^ (P + m + 10) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have key : ((lnFix (lnPrec P u v) u v : ℕ) : ℤ) + 2 ^ (P + m + 9)
      ≤ (2 ^ (P + 1) * (m + 1) + 1) * 2 ^ (P + m + 10) := by omega
  unfold lnDyNum
  rw [hw1, hw2]
  calc (((lnFix (lnPrec P u v) u v : ℕ) : ℤ) + 2 ^ (P + m + 9)) / 2 ^ (P + m + 10)
      ≤ ((2 ^ (P + 1) * (m + 1) + 1) * 2 ^ (P + m + 10)) / 2 ^ (P + m + 10) :=
        Int.ediv_le_ediv hD key
    _ = 2 ^ (P + 1) * (m + 1) + 1 := Int.mul_ediv_cancel _ (by positivity)

/-! ### `⌈a eᵗ⌉` and `⌊a eᵗ⌋` for a rational `a ≥ 0` and either sign of `t` -/

/-- The truncated series `expDy P t` is built from: `expSum` at `|t|`, precision `2^{−expW P t}`,
`expM t + expW P t + 2` terms. -/
def expSumAt (P : ℕ) (t : ℚ) : ℕ :=
  expSum (expW P t) |t|.num.toNat |t|.den (expM t + expW P t + 2)

theorem expDy_eq_expSumAt (P : ℕ) (t : ℚ) :
    expDy P t = if 0 ≤ t then (expSumAt P t : ℚ) / 2 ^ expW P t
      else 2 ^ expW P t / (expSumAt P t : ℚ) := rfl

/-- **`2^W ≤ expSum W c d n`** for `n ≥ 1`: the term `i = 0` of the series is `2^W`. -/
theorem two_pow_le_expSum {W c d n : ℕ} (hn : 1 ≤ n) : 2 ^ W ≤ expSum W c d n := by
  have h0 : expTerm W c d 0 = 2 ^ W := by simp [expTerm]
  calc 2 ^ W = expTerm W c d 0 := h0.symm
    _ ≤ expSum W c d n :=
        Finset.single_le_sum (f := expTerm W c d) (fun i _ => Nat.zero_le _)
          (Finset.mem_range.2 hn)

/-- `a · expDy P t` for `a = an/ad ≥ 0` and `t ≥ 0`: the numerator and denominator
`expScaleCeilC` and `expScaleFloorC` form by their two `mul`. -/
theorem scale_eq_div_nonneg (P : ℕ) {t : ℚ} (ht : 0 ≤ t) (an ad : ℕ) :
    ((an : ℚ) / ad) * expDy P t
      = ((an * expSumAt P t : ℕ) : ℚ) / ((ad * 2 ^ expW P t : ℕ) : ℚ) := by
  rw [expDy_eq_expSumAt, ite_eq_left ht]
  push_cast
  rw [div_mul_div_comm]

/-- `a · expDy P t` for `a = an/ad ≥ 0` and `t < 0`, where `expDy` is the reciprocal
`2^W / expSum`: the numerator and denominator the two `mul` form. -/
theorem scale_eq_div_neg (P : ℕ) {t : ℚ} (ht : ¬ 0 ≤ t) (an ad : ℕ) :
    ((an : ℚ) / ad) * expDy P t
      = ((an * 2 ^ expW P t : ℕ) : ℚ) / ((ad * expSumAt P t : ℕ) : ℚ) := by
  rw [expDy_eq_expSumAt, ite_eq_right ht]
  push_cast
  rw [div_mul_div_comm]

/-- `⌈p/q⌉₊` for naturals `p`, `q` is the integer `−((−p)/q)` the routines return. -/
theorem natCeil_natDiv (p q : ℕ) : ⌈((p : ℚ)) / (q : ℚ)⌉₊ = (-((-(p : ℤ)) / (q : ℤ))).toNat := by
  rw [show ((p : ℕ) : ℚ) = (((p : ℕ) : ℤ) : ℚ) by push_cast; ring, ← Int.ceil_toNat,
    Rat.ceil_intCast_div_natCast]

/-- `⌊p/q⌋₊` for naturals `p`, `q` is the integer `p/q` the routines return. -/
theorem natFloor_natDiv (p q : ℕ) : ⌊((p : ℚ)) / (q : ℚ)⌋₊ = ((p : ℤ) / (q : ℤ)).toNat := by
  rw [Nat.floor_div_eq_div, ← Int.natCast_div, Int.toNat_natCast]

/-- **`⌈a · expDy P t⌉₊` for `t ≥ 0`**: the integer `expScaleCeilC` returns at `neg = false`. -/
theorem scaleCeil_nonneg (P : ℕ) {t : ℚ} (ht : 0 ≤ t) (an ad : ℕ) :
    ⌈((an : ℚ) / ad) * expDy P t⌉₊
      = (-((-((an : ℤ) * ((expSumAt P t : ℕ) : ℤ))) / ((ad : ℤ) * 2 ^ expW P t))).toNat := by
  rw [scale_eq_div_nonneg P ht, natCeil_natDiv]
  push_cast
  ring_nf

/-- **`⌈a · expDy P t⌉₊` for `t < 0`**: the integer `expScaleCeilC` returns at `neg = true`,
from the reciprocal branch `2^W / expSum` of `expDy`. -/
theorem scaleCeil_neg (P : ℕ) {t : ℚ} (ht : ¬ 0 ≤ t) (an ad : ℕ) :
    ⌈((an : ℚ) / ad) * expDy P t⌉₊
      = (-((-((an : ℤ) * 2 ^ expW P t)) / ((ad : ℤ) * ((expSumAt P t : ℕ) : ℤ)))).toNat := by
  rw [scale_eq_div_neg P ht, natCeil_natDiv]
  push_cast
  ring_nf

/-- **`⌊a · expDy P t⌋₊` for `t ≥ 0`**: the integer `expScaleFloorC` returns at `neg = false`. -/
theorem scaleFloor_nonneg (P : ℕ) {t : ℚ} (ht : 0 ≤ t) (an ad : ℕ) :
    ⌊((an : ℚ) / ad) * expDy P t⌋₊
      = (((an : ℤ) * ((expSumAt P t : ℕ) : ℤ)) / ((ad : ℤ) * 2 ^ expW P t)).toNat := by
  rw [scale_eq_div_nonneg P ht, natFloor_natDiv]
  push_cast
  ring_nf

/-- **`⌊a · expDy P t⌋₊` for `t < 0`**: the integer `expScaleFloorC` returns at `neg = true`. -/
theorem scaleFloor_neg (P : ℕ) {t : ℚ} (ht : ¬ 0 ≤ t) (an ad : ℕ) :
    ⌊((an : ℚ) / ad) * expDy P t⌋₊
      = (((an : ℤ) * 2 ^ expW P t) / ((ad : ℤ) * ((expSumAt P t : ℕ) : ℤ))).toNat := by
  rw [scale_eq_div_neg P ht, natFloor_natDiv]
  push_cast
  ring_nf

/-- **`Nat.sqrt` is `rootFloor` at `k = 2`**: the paper's binary search on squares, not a
separate search (proof of Lemma 2.8, PDF p. 13). -/
theorem rootFloor_two (A : ℕ) : rootFloor 2 A = Nat.sqrt A :=
  (rootFloor_eq_of_spec (by norm_num) (by rw [pow_two]; exact Nat.sqrt_le A)
    (by rw [pow_two]; exact Nat.lt_succ_sqrt A)).symm

/-- `√q` to `2^{−K}` from below (`sqrtDy`, proof of Lemma 2.8, PDF p. 13) is the value of the
binary search at `k = 2`, which `rootFloorC` runs. -/
theorem sqrtDy_eq_rootFloor (K q : ℕ) :
    _root_.IntegerFactorization.sqrtDy K q = ((rootFloor 2 (q * 4 ^ K) : ℕ) : ℚ) / 2 ^ K := by
  rw [rootFloor_two]
  rfl

end FixedPoint

namespace Primitives

variable (prim : Primitives)

open FixedPoint

/-! ### `⌊log₂(u/v)⌋` -/

/-- One pass of `log2FloorC` (`l2Step` by §2.1 `divmod`, `add`, `mul`). -/
noncomputable def l2Pass (_ : Unit) (s : ℤ × ℤ × ℤ) : Comp (ℤ × ℤ × ℤ) :=
  if s.1 ≤ 1 then Comp.pure s else
  (prim.divmod s.1 2 (by norm_num)).run >>=ᶜ fun qr =>
  (prim.add s.2.1 1).run >>=ᶜ fun k =>
  (prim.mul 2 s.2.2).run >>=ᶜ fun p =>
  Comp.pure (qr.1, k, p)

/-- **`m = ⌊log₂(u/v)⌋` with `2^m`** (the reduction of PDF p. 12): one `divmod` for `⌊u/v⌋`, then
`L` passes of the halving loop, which stops by its own test `y ≤ 1`. -/
noncomputable def log2FloorC (u v : ℤ) (hv : v ≠ 0) (L : ℕ) : Comp (ℤ × ℤ) :=
  (prim.divmod u v hv).run >>=ᶜ fun qr =>
  Comp.iterate prim.l2Pass (List.replicate L ()) (qr.1, 0, 1) >>=ᶜ fun s =>
  Comp.pure s.2

theorem ok_l2Pass (u : Unit) (s : ℤ × ℤ × ℤ) : (prim.l2Pass u s).Ok := by
  rw [l2Pass]
  split
  · exact Comp.ok_pure _
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
      Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _

theorem ok_log2FloorC (u v : ℤ) (hv : v ≠ 0) (L : ℕ) : (prim.log2FloorC u v hv L).Ok := by
  rw [log2FloorC]
  refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind ?_ fun _ => Comp.ok_pure _
  exact Comp.ok_iterate prim.ok_l2Pass _ _

/-- One pass of the halving loop: `divmod` by `2`, `add` on the counter, `mul` by `2` on the
power. -/
theorem detB_l2Pass {q L E : ℕ} (hq : q < 2 ^ L) (hLE : L + 2 ≤ E) {j : ℕ} {s : ℤ × ℤ × ℤ}
    (h : L2Inv q j s) :
    DetB (prim.l2Pass () s) (l2Step s) (3 * (prim.C * E ^ 2)) (4 * (E + 1) + prim.C * E) := by
  obtain ⟨Y, K, rfl, hYm, hKm⟩ := h.bounds
  have hE1 : 1 ≤ E := by omega
  have hEE : E < 2 ^ E := Nat.lt_two_pow_self
  have hlogL : Nat.log 2 q ≤ L := log2_le_of_lt hq
  have hKL : K ≤ L := le_trans hKm hlogL
  have hqE : q < 2 ^ E := lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1E : (1 : ℕ) < 2 ^ E := Nat.one_lt_two_pow (by omega)
  have hYE : Y < 2 ^ E := by omega
  have hYi : ((Y : ℤ)).natAbs < 2 ^ E := natAbs_cast_lt rfl hYE
  have hKi : ((K : ℤ)).natAbs < 2 ^ E := natAbs_cast_lt rfl (by omega)
  have hpi : (((2 : ℤ)) ^ K).natAbs < 2 ^ E := by
    rw [two_pow_natAbs]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have htwo : ((2 : ℤ)).natAbs < 2 ^ E := two_natAbs_lt (by omega)
  have hone : ((1 : ℤ)).natAbs < 2 ^ E := natAbs_cast_lt (by norm_num) h1E
  dsimp only [l2Pass, l2Step]
  split_ifs with hc
  · exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
  · have hd0 : (0 : ℤ) < 2 := by norm_num
    have hq2 : (((Y : ℤ)) / 2).natAbs < 2 ^ E :=
      lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs _ _) hYi
    have hK1 : (((K : ℤ)) + 1).natAbs < 2 ^ E :=
      natAbs_cast_lt (a := K + 1) (by push_cast; ring) (by omega)
    have hp2 : (((2 : ℤ)) * 2 ^ K).natAbs < 2 ^ E := by
      have e : ((2 : ℤ)) * 2 ^ K = 2 ^ (K + 1) := by rw [pow_succ]; ring
      rw [e, two_pow_natAbs]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have e1 := bits_divmod_le hYi hd0 htwo
    have e2 := bits_int_le hK1
    have e3 := bits_int_le hp2
    set T := prim.C * E ^ 2
    set U := prim.C * E
    refine (prim.detB_divmod hd0.ne' hE1 hYi htwo).bind_le (t₂ := 2 * T) (s₂ := 2 * (E + 1) + U)
      ?_ (by omega) (by omega)
    refine (prim.detB_add hE1 hKi hone).bind_le (t₂ := T) (s₂ := (E + 1) + U) ?_
      (by omega) (by omega)
    refine (prim.detB_mul hE1 htwo hpi).bind_le (t₂ := 0) (s₂ := 0) (detB_pure _)
      (by omega) (by omega)

theorem add_mul_le {a b c T : ℕ} (h : a + b ≤ c) : a * T + b * T ≤ c * T := by
  rw [← Nat.add_mul]; exact Nat.mul_le_mul h le_rfl

theorem one_add_mul_le {b c T : ℕ} (h : 1 + b ≤ c) : T + b * T ≤ c * T := by
  calc T + b * T = (1 + b) * T := by ring
    _ ≤ c * T := Nat.mul_le_mul h le_rfl

theorem mul_add_one_le {a c T : ℕ} (h : a + 1 ≤ c) : a * T + T ≤ c * T := by
  calc a * T + T = (a + 1) * T := by ring
    _ ≤ c * T := Nat.mul_le_mul_right _ h

theorem bits_three_le {a b c : ℤ} {E : ℕ} (ha : a.natAbs < 2 ^ E) (hb : b.natAbs < 2 ^ E)
    (hc : c.natAbs < 2 ^ E) : Sized.bits (a, b, c) ≤ 3 * (E + 1) := by
  have := bits_int_le ha; have := bits_int_le hb; have := bits_int_le hc
  show Sized.bits a + (Sized.bits b + Sized.bits c) ≤ _
  omega

theorem bits_two_le {a b : ℤ} {E : ℕ} (ha : a.natAbs < 2 ^ E) (hb : b.natAbs < 2 ^ E) :
    Sized.bits ((a, b) : ℤ × ℤ) ≤ 2 * (E + 1) := by
  have h1 := bits_int_le ha
  have h2 := bits_int_le hb
  show Sized.bits a + Sized.bits b ≤ _
  omega

theorem detB_log2FloorC {u v : ℤ} (hv : v ≠ 0) {L E : ℕ} (hu : 0 ≤ u) (hv1 : 1 ≤ v)
    (huL : u.toNat < 2 ^ L) (hvL : v.toNat < 2 ^ L) (hLE : L + 2 ≤ E) :
    DetB (prim.log2FloorC u v hv L)
      (((log2Floor u.toNat v.toNat : ℕ) : ℤ), 2 ^ log2Floor u.toNat v.toNat)
      ((1 + 3 * L) * (prim.C * E ^ 2)) (11 * (E + 1) + prim.C * E) := by
  have hE1 : 1 ≤ E := by omega
  have hEE : E < 2 ^ E := Nat.lt_two_pow_self
  set U := u.toNat with hU
  set V := v.toNat with hV
  have huU : u = (U : ℤ) := (Int.toNat_of_nonneg hu).symm
  have hvV : v = (V : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  set q := U / V with hqd
  have hdiv : u / v = (q : ℤ) := by
    rw [huU, hvV, hqd]; exact (Nat.ToInt.div_congr rfl rfl).symm
  have hq : q < 2 ^ L := lt_of_le_of_lt (Nat.div_le_self _ _) huL
  have hUE : U < 2 ^ E := lt_of_lt_of_le huL (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hVE : V < 2 ^ E := lt_of_lt_of_le hvL (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hun : u.natAbs < 2 ^ E := natAbs_cast_lt huU hUE
  have hvn : v.natAbs < 2 ^ E := natAbs_cast_lt hvV hVE
  have hlf : log2Floor U V = Nat.log 2 q := rfl
  have hfin : L2Inv q L ((List.replicate L ()).foldl (fun s _ => l2Step s) ((q : ℤ), 0, 1)) := by
    have := foldl_inv (fun _ (s : ℤ × ℤ × ℤ) => l2Step s) (L2Inv q) L
      (fun k _ s _ hs => hs.step) (List.replicate L ()) 0 _ (by simp) (L2Inv.start q)
    simpa using this
  have hbf : Sized.bits ((List.replicate L ()).foldl (fun s _ => l2Step s) ((q : ℤ), 0, 1))
      ≤ 3 * (E + 1) := by
    obtain ⟨Y, K, he, hY, hK⟩ := hfin.bounds
    have hqE : q < 2 ^ E := lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h1E : (1 : ℕ) < 2 ^ E := Nat.one_lt_two_pow (by omega)
    have hlogL : Nat.log 2 q ≤ L := log2_le_of_lt hq
    rw [he]
    refine bits_three_le (natAbs_cast_lt rfl (by omega : Y < 2 ^ E))
      (natAbs_cast_lt rfl (by omega : K < 2 ^ E)) ?_
    rw [two_pow_natAbs]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hit := DetB.iterate (step := prim.l2Pass) (fun _ (s : ℤ × ℤ × ℤ) => l2Step s)
    (L2Inv q) L (3 * (prim.C * E ^ 2)) (7 * (E + 1) + prim.C * E)
    (fun k x s hk hs => ⟨hs.step, 4 * (E + 1) + prim.C * E, prim.detB_l2Pass hq hLE hs, by
      obtain ⟨Y, K, he, hY, hK⟩ := hs.bounds
      have hqE : q < 2 ^ E := lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h1E : (1 : ℕ) < 2 ^ E := Nat.one_lt_two_pow (by omega)
      have hlogL : Nat.log 2 q ≤ L := log2_le_of_lt hq
      rw [he]
      have := bits_three_le (a := (Y : ℤ)) (b := (K : ℤ)) (c := (2 : ℤ) ^ K) (E := E)
        (natAbs_cast_lt rfl (by omega : Y < 2 ^ E)) (natAbs_cast_lt rfl (by omega : K < 2 ^ E))
        (by rw [two_pow_natAbs]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
      omega⟩)
    (List.replicate L ()) 0 ((q : ℤ), 0, 1) (by simp) (L2Inv.start q)
  simp only [List.length_replicate] at hit
  have hcont := hit.bind (f := fun s : ℤ × ℤ × ℤ => Comp.pure s.2)
    (detB_pure ((List.replicate L ()).foldl (fun s _ => l2Step s) ((q : ℤ), 0, 1)).2)
  rw [hfin.final hq, ← hlf] at hcont
  have hqr := bits_divmod_le hun (show (0 : ℤ) < v by omega) hvn
  rw [log2FloorC]
  refine (prim.detB_divmod hv hE1 hun hvn).bind_le (t₂ := L * (3 * (prim.C * E ^ 2)))
    (s₂ := 7 * (E + 1) + prim.C * E) ?_ (by ring_nf; omega) (by omega)
  show DetB (Comp.iterate prim.l2Pass (List.replicate L ()) ((u / v, u % v).1, 0, 1) >>=ᶜ
      fun s => Comp.pure s.2) _ _ _
  dsimp only
  rw [hdiv]
  exact hcont.mono le_rfl (by omega)

/-! ### Rounding to the nearest multiple of `2^{−P}` -/

/-- **The numerator of `roundDy P W R`**: `⌊(R + 2^{W−P−1})/2^{W−P}⌋`, by two `pow2C`, one `add`
and one `divmod`. -/
@[glue_allow HSub.hSub@Nat rPrec]
noncomputable def roundDyC (P W : ℕ) (R : ℤ) : Comp ℤ :=
  prim.pow2C (W - P - 1) >>=ᶜ fun h =>
  (prim.add R h).run >>=ᶜ fun Rh =>
  prim.pow2C (W - P) >>=ᶜ fun D =>
  if hD : D = 0 then Comp.pure 0 else
  (prim.divmod Rh D hD).run >>=ᶜ fun qr =>
  Comp.pure qr.1

theorem ok_roundDyC (P W : ℕ) (R : ℤ) : (prim.roundDyC P W R).Ok := by
  rw [roundDyC]
  refine Comp.ok_bind (prim.ok_pow2C _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (prim.ok_pow2C _) fun D => ?_
  split
  · exact Comp.ok_pure _
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _

/-- **`roundDyC`**: value `⌊(R + 2^{W−P−1})/2^{W−P}⌋`, time `(2 + 2W) C E²`,
space `6(E + 1) + C E`. -/
theorem detB_roundDyC {P W E : ℕ} {R : ℤ} (hW : W + 2 ≤ E) (hR : R.natAbs < 2 ^ E)
    (hRh : (R + 2 ^ (W - P - 1)).natAbs < 2 ^ E) :
    DetB (prim.roundDyC P W R) ((R + 2 ^ (W - P - 1)) / 2 ^ (W - P))
      ((2 + 2 * W) * (prim.C * E ^ 2)) (6 * (E + 1) + prim.C * E) := by
  have hE1 : 1 ≤ E := by omega
  have hA : (((2 : ℤ)) ^ (W - P - 1)).natAbs < 2 ^ E := by
    rw [two_pow_natAbs]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hD : (((2 : ℤ)) ^ (W - P)).natAbs < 2 ^ E := by
    rw [two_pow_natAbs]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hD0 : (0 : ℤ) < 2 ^ (W - P) := by positivity
  have e1 := bits_int_le hA
  have e2 := bits_int_le hRh
  have e3 := bits_int_le hD
  have e4 := bits_divmod_le hRh hD0 hD
  rw [roundDyC]
  refine (prim.detB_pow2C (E := E) (W - P - 1) (by omega)).bind_le
    (t₂ := (1 + (W - P) + 1) * (prim.C * E ^ 2)) (s₂ := 5 * (E + 1) + prim.C * E) ?_
    (add_mul_le (by omega)) (by omega)
  refine (prim.detB_add hE1 hR hA).bind_le
    (t₂ := ((W - P) + 1) * (prim.C * E ^ 2)) (s₂ := 4 * (E + 1) + prim.C * E) ?_
    (one_add_mul_le (by omega)) (by omega)
  refine (prim.detB_pow2C (E := E) (W - P) (by omega)).bind_le
    (t₂ := prim.C * E ^ 2) (s₂ := 3 * (E + 1) + prim.C * E) ?_
    (mul_add_one_le (by omega)) (by omega)
  simp only [hD0.ne', dite_eq_right, not_false_eq_true]
  exact (prim.detB_divmod hD0.ne' hE1 hRh hD).bind_le (t₂ := 0) (s₂ := 0) (detB_pure _)
    (by omega) (by omega)

/-! ### `ln(u/v)` in fixed point -/

/-- **`lnFix W u v`** (PDF p. 12): `2m·atanh(1/3)` and `2·atanh((u − 2^m v)/(u + 2^m v))` at
precision `2^{−W}`, from `m = ⌊log₂(u/v)⌋` and `p = 2^m`. -/
noncomputable def lnFixC (W : ℕ) (u v m p : ℤ) : Comp ℤ :=
  (prim.mul p v).run >>=ᶜ fun pv =>
  prim.subC u pv >>=ᶜ fun a =>
  (prim.add u pv).run >>=ᶜ fun b =>
  prim.atanhSumC W 1 3 W >>=ᶜ fun A1 =>
  prim.atanhSumC W a b W >>=ᶜ fun A2 =>
  (prim.mul 2 m).run >>=ᶜ fun m2 =>
  (prim.mul m2 A1).run >>=ᶜ fun t1 =>
  (prim.mul 2 A2).run >>=ᶜ fun t2 =>
  (prim.add t1 t2).run

/-- The operands of `lnFixC` stay below `2^E`. -/
structure LnFixBound (W u v E : ℕ) : Prop where
  hv : 1 ≤ v
  hvu : v ≤ u
  hW : W + 2 ≤ E
  ops : 2 ^ log2Floor u v * v + u + 1 < 2 ^ E
  one : AtanhBound W 1 3 W E
  main : AtanhBound W (u - 2 ^ log2Floor u v * v) (u + 2 ^ log2Floor u v * v) W E
  sum : 2 ^ (W + 1) * (log2Floor u v + 1) < 2 ^ E

/-- `lnFix W u v` itself stays below `2^E`. -/
theorem LnFixBound.lnFix_lt {W u v E : ℕ} (h : LnFixBound W u v E) : lnFix W u v < 2 ^ E :=
  lt_of_le_of_lt (lnFix_le h.hv h.hvu) h.sum

theorem ok_lnFixC (W : ℕ) (u v m p : ℤ) : (prim.lnFixC W u v m p).Ok := by
  rw [lnFixC]
  exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_subC _ _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_atanhSumC _ _ _ _) fun _ =>
    Comp.ok_bind (prim.ok_atanhSumC _ _ _ _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    DetCost.ok_run _

/-- **`lnFixC`**: value `lnFix W u v`, time `(14W + 13) C E²`, space `20(E + 1) + C E`. -/
theorem detB_lnFixC {W u v E : ℕ} (h : LnFixBound W u v E) :
    DetB (prim.lnFixC W u v (log2Floor u v) (2 ^ log2Floor u v)) (lnFix W u v : ℤ)
      ((14 * W + 13) * (prim.C * E ^ 2)) (20 * (E + 1) + prim.C * E) := by
  have hres := h.lnFix_lt
  obtain ⟨hv, hvu, hW, hops, hone, hmain, hsum⟩ := h
  have hE1 : 1 ≤ E := by omega
  have hEE : E < 2 ^ E := Nat.lt_two_pow_self
  have eres : ((lnFix W u v : ℕ) : ℤ) =
      2 * ((log2Floor u v : ℕ) : ℤ) * ((atanhSum W 1 3 W : ℕ) : ℤ) +
        2 * ((atanhSum W (u - 2 ^ log2Floor u v * v) (u + 2 ^ log2Floor u v * v) W : ℕ) : ℤ) := by
    unfold lnFix; push_cast; ring
  set m := log2Floor u v with hm
  obtain ⟨hm1, hm2⟩ := log2Floor_spec hv hvu
  rw [← hm] at hm1 hm2
  have hA1 : atanhSum W 1 3 W ≤ 2 ^ W := atanhSum_le_two_pow (by norm_num) (by norm_num)
  have hBpos : 0 < u + 2 ^ m * v := by omega
  have hab : 3 * (u - 2 ^ m * v) ≤ u + 2 ^ m * v := by
    have e : (2 : ℕ) ^ (m + 1) * v = 2 * (2 ^ m * v) := by ring
    omega
  have hA2 : atanhSum W (u - 2 ^ m * v) (u + 2 ^ m * v) W ≤ 2 ^ W :=
    atanhSum_le_two_pow hBpos hab
  have hpow : 2 ^ m ≤ 2 ^ m * v := Nat.le_mul_of_pos_right _ (by omega)
  have hpvE : 2 ^ m * v < 2 ^ E := by omega
  have hpl : 2 ^ m < 2 ^ E := lt_of_le_of_lt hpow hpvE
  have hmlt : m < E := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hpl
  have hWp : 2 ≤ 2 ^ (W + 1) := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (W + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hWE : 2 ^ W < 2 ^ E := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2m1 : 2 * (m + 1) ≤ 2 ^ (W + 1) * (m + 1) := Nat.mul_le_mul_right _ hWp
  have hm1E : m + 1 < 2 ^ E := by omega
  have ht1 : 2 * m * atanhSum W 1 3 W < 2 ^ E := by
    calc 2 * m * atanhSum W 1 3 W ≤ 2 * m * 2 ^ W := Nat.mul_le_mul_left _ hA1
      _ = 2 ^ (W + 1) * m := by rw [pow_succ]; ring
      _ ≤ 2 ^ (W + 1) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
      _ < 2 ^ E := hsum
  have ht2 : 2 * atanhSum W (u - 2 ^ m * v) (u + 2 ^ m * v) W < 2 ^ E := by
    calc 2 * atanhSum W (u - 2 ^ m * v) (u + 2 ^ m * v) W ≤ 2 * 2 ^ W :=
          Nat.mul_le_mul_left _ hA2
      _ = 2 ^ (W + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (W + 1) * (m + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ < 2 ^ E := hsum
  have huE : u < 2 ^ E := by omega
  have hvE : v < 2 ^ E := by omega
  have hAE : u - 2 ^ m * v < 2 ^ E := by omega
  have hBE : u + 2 ^ m * v < 2 ^ E := by omega
  have hmE : m < 2 ^ E := by omega
  have h2mE : 2 * m < 2 ^ E := by omega
  have hA1E : atanhSum W 1 3 W < 2 ^ E := by omega
  have hA2E : atanhSum W (u - 2 ^ m * v) (u + 2 ^ m * v) W < 2 ^ E := by omega
  set A : ℕ := u - 2 ^ m * v with hAdef
  set B : ℕ := u + 2 ^ m * v with hBdef
  -- the operands in `ℤ`
  have hZp : (((2 : ℤ)) ^ m).natAbs < 2 ^ E := by rw [two_pow_natAbs]; exact hpl
  have hZv : ((v : ℤ)).natAbs < 2 ^ E := natAbs_cast_lt rfl hvE
  have hZu : ((u : ℤ)).natAbs < 2 ^ E := natAbs_cast_lt rfl huE
  have hZpv : (((2 ^ m * v : ℕ) : ℤ)).natAbs < 2 ^ E := natAbs_cast_lt rfl hpvE
  have hZA : (((A : ℕ) : ℤ)).natAbs < 2 ^ E := natAbs_cast_lt rfl hAE
  have hZB : (((B : ℕ) : ℤ)).natAbs < 2 ^ E := natAbs_cast_lt rfl hBE
  have hZ2 : ((2 : ℤ)).natAbs < 2 ^ E := two_natAbs_lt (by omega)
  have hZm : (((m : ℕ) : ℤ)).natAbs < 2 ^ E := natAbs_cast_lt rfl hmE
  have hZA1 : (((atanhSum W 1 3 W : ℕ) : ℤ)).natAbs < 2 ^ E :=
    natAbs_cast_lt rfl hA1E
  have hZA2 : (((atanhSum W A B W : ℕ) : ℤ)).natAbs < 2 ^ E :=
    natAbs_cast_lt rfl hA2E
  have hZ2m : (((2 : ℤ)) * ((m : ℕ) : ℤ)).natAbs < 2 ^ E :=
    natAbs_cast_lt (a := 2 * m) (by push_cast; ring) h2mE
  have hZt1 : ((2 : ℤ) * ((m : ℕ) : ℤ) * ((atanhSum W 1 3 W : ℕ) : ℤ)).natAbs < 2 ^ E :=
    natAbs_cast_lt (a := 2 * m * atanhSum W 1 3 W) (by push_cast; ring) ht1
  have hZt2 : ((2 : ℤ) * ((atanhSum W A B W : ℕ) : ℤ)).natAbs < 2 ^ E :=
    natAbs_cast_lt (a := 2 * atanhSum W A B W) (by push_cast; ring) ht2
  -- the value equalities
  have epv : ((2 : ℤ)) ^ m * ((v : ℕ) : ℤ) = (((2 ^ m * v : ℕ)) : ℤ) := by push_cast; ring
  have ea : ((u : ℕ) : ℤ) - (((2 ^ m * v : ℕ)) : ℤ) = ((A : ℕ) : ℤ) := by
    rw [hAdef, Nat.cast_sub hm1]
  have eb : ((u : ℕ) : ℤ) + (((2 ^ m * v : ℕ)) : ℤ) = ((B : ℕ) : ℤ) := by
    rw [hBdef]; push_cast; ring
  have e0 : Sized.bits (((2 : ℤ)) ^ m * ((v : ℕ) : ℤ)) ≤ E + 1 :=
    bits_int_le (by rw [epv]; exact hZpv)
  have e0a : Sized.bits (((u : ℕ) : ℤ) - (((2 ^ m * v : ℕ)) : ℤ)) ≤ E + 1 :=
    bits_int_le (by rw [ea]; exact hZA)
  have e0b : Sized.bits (((u : ℕ) : ℤ) + (((2 ^ m * v : ℕ)) : ℤ)) ≤ E + 1 :=
    bits_int_le (by rw [eb]; exact hZB)
  have hat1 := prim.detB_atanhSumC hone
  have hat2 := prim.detB_atanhSumC hmain
  simp only [Nat.cast_one, Nat.cast_ofNat] at hat1
  have e1 := bits_int_le hZpv
  have e2 := bits_int_le hZA
  have e3 := bits_int_le hZB
  have e4 := bits_int_le hZA1
  have e5 := bits_int_le hZA2
  have e6 := bits_int_le hZ2m
  have e7 := bits_int_le hZt1
  have e8 := bits_int_le hZt2
  rw [lnFixC, eres]
  refine (prim.detB_mul hE1 hZp hZv).bind_le (t₂ := (14 * W + 12) * (prim.C * E ^ 2))
    (s₂ := 19 * (E + 1) + prim.C * E) ?_ (one_add_mul_le (by omega)) (by omega)
  rw [epv]
  refine (prim.detB_subC hE1 hZu hZpv).bind_le (t₂ := (14 * W + 11) * (prim.C * E ^ 2))
    (s₂ := 18 * (E + 1) + prim.C * E) ?_ (one_add_mul_le (by omega)) (by omega)
  rw [ea]
  refine (prim.detB_add hE1 hZu hZpv).bind_le (t₂ := (14 * W + 10) * (prim.C * E ^ 2))
    (s₂ := 17 * (E + 1) + prim.C * E) ?_ (one_add_mul_le (by omega)) (by omega)
  rw [eb]
  refine hat1.bind_le (t₂ := (7 * W + 7) * (prim.C * E ^ 2))
    (s₂ := 16 * (E + 1) + prim.C * E) ?_ (add_mul_le (by omega)) (by omega)
  refine hat2.bind_le (t₂ := 4 * (prim.C * E ^ 2))
    (s₂ := 4 * (E + 1) + prim.C * E) ?_ (add_mul_le (by omega)) (by omega)
  refine (prim.detB_mul hE1 hZ2 hZm).bind_le (t₂ := 3 * (prim.C * E ^ 2))
    (s₂ := 3 * (E + 1) + prim.C * E) ?_ (one_add_mul_le (by omega)) (by omega)
  refine (prim.detB_mul hE1 hZ2m hZA1).bind_le (t₂ := 2 * (prim.C * E ^ 2))
    (s₂ := 2 * (E + 1) + prim.C * E) ?_ (one_add_mul_le (by omega)) (by omega)
  refine (prim.detB_mul hE1 hZ2 hZA2).bind_le (t₂ := prim.C * E ^ 2)
    (s₂ := (E + 1) + prim.C * E) ?_ (le_of_eq (by ring)) (by omega)
  exact (prim.detB_add hE1 hZt1 hZt2).mono le_rfl (by omega)

/-! ### `ln̂ x` at precision `P` -/

/-- **`ln̂(u/v)` at precision `P`** (Definition 2.7(1), PDF p. 11): `⌊log₂(u/v)⌋`, then `lnFix` at
the working precision `lnPrec P u v = 2P + ⌊log₂(u/v)⌋ + 10`, rounded to `2^{−P}ℤ`. Returns the
numerator: `lnDy P (u/v) = ·/2^P` (`FixedPoint.lnDy_eq_num`). -/
@[glue_allow HAdd.hAdd@Nat rPrec, glue_allow HMul.hMul@Nat rPrec]
noncomputable def lnDyC (P : ℕ) (u v : ℤ) (hv : v ≠ 0) (L : ℕ) : Comp ℤ :=
  prim.log2FloorC u v hv L >>=ᶜ fun mp =>
  prim.lnFixC (2 * P + mp.1.toNat + 10) u v mp.1 mp.2 >>=ᶜ fun R =>
  prim.roundDyC P (2 * P + mp.1.toNat + 10) R

theorem ok_lnDyC (P : ℕ) (u v : ℤ) (hv : v ≠ 0) (L : ℕ) : (prim.lnDyC P u v hv L).Ok := by
  rw [lnDyC]
  exact Comp.ok_bind (prim.ok_log2FloorC _ _ _ _) fun _ =>
    Comp.ok_bind (prim.ok_lnFixC _ _ _ _ _) fun _ => prim.ok_roundDyC _ _ _

/-- **`lnDyC`**: value `lnDyNum P u v`, time `(3L + 16·lnPrec P u v + 16) C E²`,
space `23(E + 1) + C E`. -/
theorem detB_lnDyC {P U V : ℕ} (hV : ((V : ℕ) : ℤ) ≠ 0) {L E : ℕ} (hv1 : 1 ≤ V)
    (huL : U < 2 ^ L) (hvL : V < 2 ^ L) (hLE : L + 2 ≤ E)
    (hlf : LnFixBound (lnPrec P U V) U V E)
    (hRh : (((lnFix (lnPrec P U V) U V : ℕ) : ℤ) +
      2 ^ (lnPrec P U V - P - 1)).natAbs < 2 ^ E) :
    DetB (prim.lnDyC P (U : ℤ) (V : ℤ) hV L) (lnDyNum P U V)
      ((3 * L + 16 * lnPrec P U V + 16) * (prim.C * E ^ 2))
      (23 * (E + 1) + prim.C * E) := by
  have hE1 : 1 ≤ E := by omega
  have hlog := prim.detB_log2FloorC (u := (U : ℤ)) (v := (V : ℤ)) hV (L := L) (E := E)
    (by positivity) (by exact_mod_cast hv1) (by simpa using huL) (by simpa using hvL) hLE
  simp only [Int.toNat_natCast] at hlog
  have hfix := prim.detB_lnFixC hlf
  have hW : 2 * P + (((log2Floor U V : ℕ) : ℤ)).toNat + 10 = lnPrec P U V := by
    rw [Int.toNat_natCast]; rfl
  have hrnd := prim.detB_roundDyC (P := P) (W := lnPrec P U V) (E := E)
    (R := ((lnFix (lnPrec P U V) U V : ℕ) : ℤ)) hlf.hW
    (natAbs_cast_lt rfl hlf.lnFix_lt) hRh
  have hops := hlf.ops
  have hpv : 2 ^ log2Floor U V ≤ 2 ^ log2Floor U V * V := Nat.le_mul_of_pos_right _ (by omega)
  have hmlt : log2Floor U V < 2 ^ log2Floor U V := Nat.lt_two_pow_self
  have hbp : Sized.bits (((log2Floor U V : ℕ) : ℤ), ((2 : ℤ)) ^ log2Floor U V) ≤ 2 * (E + 1) :=
    bits_two_le (natAbs_cast_lt (a := log2Floor U V) rfl (by omega))
      (by rw [two_pow_natAbs]; omega)
  have hbR := bits_int_le (natAbs_cast_lt (a := lnFix (lnPrec P U V) U V) rfl hlf.lnFix_lt)
  rw [lnDyC]
  refine hlog.bind_le (t₂ := (16 * lnPrec P U V + 15) * (prim.C * E ^ 2))
    (s₂ := 21 * (E + 1) + prim.C * E) ?_ (add_mul_le (by omega)) (by omega)
  dsimp only
  rw [hW]
  refine hfix.bind_le (t₂ := (2 + 2 * lnPrec P U V) * (prim.C * E ^ 2))
    (s₂ := 20 * (E + 1) + prim.C * E) ?_ (add_mul_le (by omega)) (by omega)
  exact hrnd.mono le_rfl (by omega)

/-- **`κ̂₀ = ½ ln 2` at precision `P`** (Definition 2.7(1)), the same routine at `u/v = 2`. -/
@[glue_allow HAdd.hAdd@Nat rPrec, glue_allow HMul.hMul@Nat rPrec]
noncomputable def halfLn2DyC (P : ℕ) : Comp ℤ :=
  prim.log2FloorC 2 1 one_ne_zero 2 >>=ᶜ fun mp =>
  prim.lnFixC (2 * P + mp.1.toNat + 10) 2 1 mp.1 mp.2 >>=ᶜ fun R =>
  prim.roundDyC P (2 * P + mp.1.toNat + 11) R

/-- **`halfLn2DyC`**: value `halfLn2Num P`, time `(16·lnPrec P 2 1 + 24) C E²`,
space `23(E + 1) + C E`. -/
theorem detB_halfLn2DyC {P E : ℕ} (hE : lnPrec P 2 1 + 3 ≤ E)
    (hlf : LnFixBound (lnPrec P 2 1) 2 1 E)
    (hRh : (((lnFix (lnPrec P 2 1) 2 1 : ℕ) : ℤ) +
      2 ^ (lnPrec P 2 1 + 1 - P - 1)).natAbs < 2 ^ E) :
    DetB (prim.halfLn2DyC P) (halfLn2Num P)
      ((16 * lnPrec P 2 1 + 24) * (prim.C * E ^ 2)) (23 * (E + 1) + prim.C * E) := by
  have hPpos : 10 ≤ lnPrec P 2 1 := by unfold lnPrec; omega
  have hE1 : 1 ≤ E := by omega
  have hlog := prim.detB_log2FloorC (u := (2 : ℤ)) (v := (1 : ℤ)) one_ne_zero (L := 2) (E := E)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
  rw [show ((2 : ℤ)).toNat = 2 from rfl, show ((1 : ℤ)).toNat = 1 from rfl] at hlog
  have hfix := prim.detB_lnFixC hlf
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at hfix
  have hW : 2 * P + (((log2Floor 2 1 : ℕ) : ℤ)).toNat + 10 = lnPrec P 2 1 := by
    rw [Int.toNat_natCast]; rfl
  have hW1 : 2 * P + (((log2Floor 2 1 : ℕ) : ℤ)).toNat + 11 = lnPrec P 2 1 + 1 := by
    rw [Int.toNat_natCast]; unfold lnPrec; omega
  have hRlt : lnFix (lnPrec P 2 1) 2 1 < 2 ^ E := hlf.lnFix_lt
  have hrnd := prim.detB_roundDyC (P := P) (W := lnPrec P 2 1 + 1) (E := E)
    (R := ((lnFix (lnPrec P 2 1) 2 1 : ℕ) : ℤ)) (by have := hlf.hW; omega)
    (natAbs_cast_lt rfl hRlt) hRh
  have hops := hlf.ops
  have hpv : 2 ^ log2Floor 2 1 ≤ 2 ^ log2Floor 2 1 * 1 := by omega
  have hmlt : log2Floor 2 1 < 2 ^ log2Floor 2 1 := Nat.lt_two_pow_self
  have hbp : Sized.bits (((log2Floor 2 1 : ℕ) : ℤ), ((2 : ℤ)) ^ log2Floor 2 1) ≤ 2 * (E + 1) :=
    bits_two_le (natAbs_cast_lt (a := log2Floor 2 1) rfl (by omega))
      (by rw [two_pow_natAbs]; omega)
  have hbR := bits_int_le (natAbs_cast_lt (a := lnFix (lnPrec P 2 1) 2 1) rfl hRlt)
  rw [halfLn2DyC]
  refine hlog.bind_le (t₂ := (16 * lnPrec P 2 1 + 17) * (prim.C * E ^ 2))
    (s₂ := 21 * (E + 1) + prim.C * E) ?_ (add_mul_le (by omega)) (by omega)
  dsimp only
  rw [hW, hW1]
  refine hfix.bind_le (t₂ := (2 + 2 * (lnPrec P 2 1 + 1)) * (prim.C * E ^ 2))
    (s₂ := 20 * (E + 1) + prim.C * E) ?_ (add_mul_le (by omega)) (by omega)
  exact hrnd.mono le_rfl (by omega)

/-! ### The binary search for `⌊A^{1/k}⌋` -/

/-- One pass of the binary search (`rfStep` by §2.1 `divmod`, `add` and `k` `mul`). -/
noncomputable def rfPass (k : ℕ) (A : ℤ) (_ : Unit) (s : ℤ × ℤ) : Comp (ℤ × ℤ) :=
  (prim.divmod s.2 2 (by norm_num)).run >>=ᶜ fun hb =>
  (prim.add s.1 hb.1).run >>=ᶜ fun c1 =>
  prim.powC c1 k >>=ᶜ fun y =>
  Comp.pure (if y ≤ A then c1 else s.1, hb.1)

/-- **`⌊A^{1/k}⌋` by binary search on `k`-th powers** (proof of Lemma 2.8, PDF pp. 12–13): `L`
passes, each one `divmod` (halve the step), one `add` and `k` `mul` (the trial `k`-th power).
Not `Nat.findGreatest`: the comparison drives a search of `L` passes. -/
noncomputable def rootFloorC (k : ℕ) (A : ℤ) (L : ℕ) : Comp ℤ :=
  prim.pow2C L >>=ᶜ fun b =>
  Comp.iterate (prim.rfPass k A) (List.replicate L ()) (0, b) >>=ᶜ fun s =>
  Comp.pure s.1

theorem ok_rfPass (k : ℕ) (A : ℤ) (u : Unit) (s : ℤ × ℤ) : (prim.rfPass k A u s).Ok := by
  rw [rfPass]
  exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (prim.ok_powC _ _) fun _ => Comp.ok_pure _

theorem ok_rootFloorC (k : ℕ) (A : ℤ) (L : ℕ) : (prim.rootFloorC k A L).Ok := by
  rw [rootFloorC]
  refine Comp.ok_bind (prim.ok_pow2C _) fun _ => Comp.ok_bind ?_ fun _ => Comp.ok_pure _
  exact Comp.ok_iterate (prim.ok_rfPass _ _) _ _

/-- One pass of the binary search: `divmod` (halve the step), `add`, and `k` `mul`. -/
theorem detB_rfPass {k : ℕ} (hk : 1 ≤ k) {A : ℤ} {L E : ℕ} (hAL : A < 2 ^ (L * k))
    (hE : (L + 1) * k + 1 ≤ E) {j : ℕ} (hj : j < L) {s : ℤ × ℤ} (h : RfInv k A L j s) :
    DetB (prim.rfPass k A () s) (rfStep k A s) ((2 + k) * (prim.C * E ^ 2))
      (4 * (E + 1) + prim.C * E) := by
  obtain ⟨c, rfl, hcL⟩ := rfInv_lt hk h hAL
  have hLE : L + 2 ≤ E := by
    have : (L + 1) * 1 ≤ (L + 1) * k := Nat.mul_le_mul_left _ hk
    omega
  have hE1 : 1 ≤ E := by omega
  have hbhalf : ((2 : ℤ)) ^ (L - j) / 2 = 2 ^ (L - j - 1) := by
    obtain ⟨t, ht⟩ : ∃ t, L - j = t + 1 := ⟨L - j - 1, by omega⟩
    have ht2 : L - j - 1 = t := by omega
    rw [ht2, ht, pow_succ]
    omega
  have hbE : (((2 : ℤ)) ^ (L - j)).natAbs < 2 ^ E := by
    rw [two_pow_natAbs]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hhE : ((((2 : ℤ)) ^ (L - j)) / 2).natAbs < 2 ^ E := by
    rw [hbhalf, two_pow_natAbs]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have htwo : ((2 : ℤ)).natAbs < 2 ^ E := two_natAbs_lt (by omega)
  have hcE : (((c : ℕ) : ℤ)).natAbs < 2 ^ E :=
    natAbs_cast_lt (E := E) (a := c) rfl
      (lt_of_lt_of_le hcL (Nat.pow_le_pow_right (by norm_num) (by omega : L ≤ E)))
  have hc1L : c + 2 ^ (L - j - 1) < 2 ^ (L + 1) := by
    have h1 : 2 ^ (L - j - 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [pow_succ]; ring
    omega
  have hpow : ∀ i ≤ k, (((c : ℤ) + ((2 : ℤ)) ^ (L - j) / 2) ^ i).natAbs < 2 ^ E := by
    intro i hi
    rw [hbhalf]
    refine natAbs_cast_lt (E := E) (a := (c + 2 ^ (L - j - 1)) ^ i) (by push_cast; ring) ?_
    calc (c + 2 ^ (L - j - 1)) ^ i ≤ (2 ^ (L + 1)) ^ i := Nat.pow_le_pow_left hc1L.le i
      _ ≤ (2 ^ (L + 1)) ^ k := Nat.pow_le_pow_right Nat.one_le_two_pow hi
      _ = 2 ^ ((L + 1) * k) := by rw [← pow_mul]
      _ < 2 ^ E := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hc1E : ((c : ℤ) + ((2 : ℤ)) ^ (L - j) / 2).natAbs < 2 ^ E := by
    simpa using hpow 1 hk
  have hpk := hpow k le_rfl
  have hsel : (if ((c : ℤ) + ((2 : ℤ)) ^ (L - j) / 2) ^ k ≤ A
      then (c : ℤ) + ((2 : ℤ)) ^ (L - j) / 2 else (c : ℤ)).natAbs < 2 ^ E := by
    split_ifs
    · exact hc1E
    · exact hcE
  have e1 := bits_divmod_le hbE (show (0 : ℤ) < 2 by norm_num) htwo
  have e2 := bits_int_le hc1E
  have e3 := bits_int_le hpk
  have e4 := bits_int_le hsel
  have e5 := bits_int_le hhE
  dsimp only [rfPass, rfStep]
  refine (prim.detB_divmod (by norm_num) hE1 hbE htwo).bind_le
    (t₂ := (1 + k) * (prim.C * E ^ 2)) (s₂ := 2 * (E + 1) + prim.C * E) ?_
    (one_add_mul_le (by omega)) (by omega)
  dsimp only
  refine (prim.detB_add hE1 hcE hhE).bind_le (t₂ := k * (prim.C * E ^ 2))
    (s₂ := (E + 1) + prim.C * E) ?_ ?_ ?_
  · exact (prim.detB_powC _ k hE1 hc1E hpow).bind_le (t₂ := 0) (s₂ := 0) (detB_pure _)
      (by omega) (by omega)
  · exact one_add_mul_le (by omega)
  · omega

/-- **`rootFloorC`**: value `⌊A^{1/k}⌋`, time `L(3 + k) C E²`, space `8(E + 1) + C E`. -/
theorem detB_rootFloorC {k : ℕ} (hk : 1 ≤ k) {A : ℤ} (hA0 : 0 ≤ A) {L E : ℕ}
    (hAL : A < 2 ^ (L * k)) (hE : (L + 1) * k + 1 ≤ E) :
    DetB (prim.rootFloorC k A L) ((rootFloor k A.toNat : ℕ) : ℤ)
      (L * ((3 + k) * (prim.C * E ^ 2))) (8 * (E + 1) + prim.C * E) := by
  have hLE : L + 2 ≤ E := by
    have : (L + 1) * 1 ≤ (L + 1) * k := Nat.mul_le_mul_left _ hk
    omega
  have hE1 : 1 ≤ E := by omega
  have hbits : ∀ {j : ℕ} {s : ℤ × ℤ}, RfInv k A L j s → Sized.bits s ≤ 2 * (E + 1) := by
    intro j s hs
    obtain ⟨c, rfl, hcL⟩ := rfInv_lt hk hs hAL
    have h1 := bits_int_le (natAbs_cast_lt (a := c) (z := ((c : ℕ) : ℤ)) rfl
      (lt_of_lt_of_le hcL (Nat.pow_le_pow_right (by norm_num) (by omega : L ≤ E))))
    have h2 := bits_int_le (show (((2 : ℤ)) ^ (L - j)).natAbs < 2 ^ E by
      rw [Primitives.two_pow_natAbs]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega))
    show Sized.bits ((c : ℕ) : ℤ) + Sized.bits (((2 : ℤ)) ^ (L - j)) ≤ _
    omega
  have hfin : RfInv k A L L
      ((List.replicate L ()).foldl (fun s _ => rfStep k A s) (0, (2 : ℤ) ^ L)) := by
    have := foldl_inv (fun _ (s : ℤ × ℤ) => rfStep k A s) (RfInv k A L) L
      (fun i _ s hi hs => hs.step hi) (List.replicate L ()) 0 _ (by simp)
      (RfInv.start hk hA0 hAL)
    simpa using this
  have hit := DetB.iterate (step := prim.rfPass k A) (fun _ (s : ℤ × ℤ) => rfStep k A s)
    (RfInv k A L) L ((2 + k) * (prim.C * E ^ 2)) (6 * (E + 1) + prim.C * E)
    (fun i x s hi hs => ⟨hs.step hi, 4 * (E + 1) + prim.C * E,
      prim.detB_rfPass hk hAL hE hi hs, by have := hbits hs; omega⟩)
    (List.replicate L ()) 0 (0, (2 : ℤ) ^ L) (by simp) (RfInv.start hk hA0 hAL)
  simp only [List.length_replicate] at hit
  have hcont := hit.bind (f := fun s : ℤ × ℤ => Comp.pure s.1)
    (detB_pure ((List.replicate L ()).foldl (fun s _ => rfStep k A s) (0, (2 : ℤ) ^ L)).1)
  rw [hfin.final hk] at hcont
  have hb2 : Sized.bits ((2 : ℤ) ^ L) ≤ E + 1 :=
    bits_int_le (show (((2 : ℤ)) ^ L).natAbs < 2 ^ E by
      rw [Primitives.two_pow_natAbs]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hbf := hbits hfin
  rw [rootFloorC]
  refine (prim.detB_pow2C (E := E) L (by omega)).bind_le
    (t₂ := L * ((2 + k) * (prim.C * E ^ 2))) (s₂ := 7 * (E + 1) + prim.C * E) ?_ ?_ (by omega)
  · exact hcont.mono le_rfl (by omega)
  · exact le_of_eq (by ring)

/-- **`rootDy k A` for a dyadic `A = num/2^s`** (`30k ≤ s`): the search on the `2^{−30}` grid,
`⌊A 2^{30k}⌋ = ⌊num/2^{s−30k}⌋`. -/
@[glue_allow HMul.hMul@Nat rPrec, glue_allow HSub.hSub@Nat rPrec]
noncomputable def rootDyC (k : ℕ) (num : ℤ) (s L : ℕ) : Comp ℤ :=
  prim.pow2C (s - 30 * k) >>=ᶜ fun D =>
  if hD : D = 0 then Comp.pure 0 else
  (prim.divmod num D hD).run >>=ᶜ fun qr =>
  prim.rootFloorC k qr.1 L

theorem ok_rootDyC (k : ℕ) (num : ℤ) (s L : ℕ) : (prim.rootDyC k num s L).Ok := by
  rw [rootDyC]
  refine Comp.ok_bind (prim.ok_pow2C _) fun D => ?_
  split
  · exact Comp.ok_pure _
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ => prim.ok_rootFloorC _ _ _

/-- **`rootDyC`**: value `⌊⌊num/2^{s−30k}⌋^{1/k}⌋`, time `(s + L(3 + k) + 1) C E²`,
space `11(E + 1) + C E`. -/
theorem detB_rootDyC {k : ℕ} (hk : 1 ≤ k) {num : ℤ} (hnum : 0 ≤ num) {s L E : ℕ}
    (hs : 30 * k ≤ s) (hsE : s + 2 ≤ E) (hn : num.natAbs < 2 ^ E)
    (hAL : num / 2 ^ (s - 30 * k) < 2 ^ (L * k)) (hE : (L + 1) * k + 1 ≤ E) :
    DetB (prim.rootDyC k num s L) ((rootFloor k (num / 2 ^ (s - 30 * k)).toNat : ℕ) : ℤ)
      ((s + L * (3 + k) + 1) * (prim.C * E ^ 2)) (11 * (E + 1) + prim.C * E) := by
  have hE1 : 1 ≤ E := by omega
  have hD : (((2 : ℤ)) ^ (s - 30 * k)).natAbs < 2 ^ E := by
    rw [Primitives.two_pow_natAbs]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hD0 : (0 : ℤ) < 2 ^ (s - 30 * k) := by positivity
  have hq0 : 0 ≤ num / 2 ^ (s - 30 * k) := Int.ediv_nonneg hnum hD0.le
  have hroot := prim.detB_rootFloorC hk hq0 hAL hE
  have e1 := bits_int_le hD
  have e2 := bits_divmod_le hn hD0 hD
  rw [rootDyC]
  refine (prim.detB_pow2C (E := E) (s - 30 * k) (by omega)).bind_le
    (t₂ := (1 + L * (3 + k)) * (prim.C * E ^ 2)) (s₂ := 10 * (E + 1) + prim.C * E) ?_
    (add_mul_le (by omega)) (by omega)
  simp only [hD0.ne', dite_eq_right, not_false_eq_true]
  refine (prim.detB_divmod hD0.ne' hE1 hn hD).bind_le
    (t₂ := L * (3 + k) * (prim.C * E ^ 2)) (s₂ := 8 * (E + 1) + prim.C * E) ?_
    (one_add_mul_le (by omega)) (by omega)
  exact hroot.mono (le_of_eq (by ring)) (by omega)

/-! ### A dyadic in lowest terms -/

/-- One pass of the reduction to lowest terms (`r2Step` by §2.1 `divmod` and `add`). -/
noncomputable def r2Pass (_ : Unit) (s : ℤ × ℤ) : Comp (ℤ × ℤ) :=
  if hj : s.2 = 0 then Comp.pure s else
  (prim.divmod s.1 2 (by norm_num)).run >>=ᶜ fun qr =>
  if qr.2 = 0 then prim.subC s.2 1 >>=ᶜ fun j => Comp.pure (qr.1, j) else Comp.pure s

/-- **`R/2^P` in lowest terms**: `P` passes, each halving `R` while it is even
(`FixedPoint.strip2`). `FixedPoint.num_den_of_strip` reads the numerator and denominator of the
rational off the result. -/
noncomputable def reduce2C (R : ℤ) (P : ℕ) : Comp (ℤ × ℤ) :=
  Comp.iterate prim.r2Pass (List.replicate P ()) (R, (P : ℤ))

theorem ok_r2Pass (u : Unit) (s : ℤ × ℤ) : (prim.r2Pass u s).Ok := by
  rw [r2Pass]
  split
  · exact Comp.ok_pure _
  · refine Comp.ok_bind (DetCost.ok_run _) fun qr => ?_
    split
    · exact Comp.ok_bind (prim.ok_subC _ _) fun _ => Comp.ok_pure _
    · exact Comp.ok_pure _

theorem ok_reduce2C (R : ℤ) (P : ℕ) : (prim.reduce2C R P).Ok := by
  rw [reduce2C]
  exact Comp.ok_iterate prim.ok_r2Pass _ _

/-- One pass of the reduction: `divmod` by `2` and, when the remainder is zero, `add` on the
counter. -/
theorem detB_r2Pass {R : ℤ} {P E : ℕ} (hR : R.natAbs < 2 ^ E) (hP : P < 2 ^ E) (hE : 2 ≤ E)
    {s : ℤ × ℤ} (h : R2Inv R P s) :
    DetB (prim.r2Pass () s) (r2Step s) (3 * (prim.C * E ^ 2)) (4 * (E + 1) + prim.C * E) := by
  obtain ⟨R', j, rfl, hR', hj⟩ := h
  have hE1 : 1 ≤ E := by omega
  have hR'E : (R').natAbs < 2 ^ E := by omega
  have hjE : (((j : ℕ) : ℤ)).natAbs < 2 ^ E := natAbs_cast_lt rfl (by omega)
  have htwo : ((2 : ℤ)).natAbs < 2 ^ E := two_natAbs_lt (by omega)
  have hone : ((1 : ℤ)).natAbs < 2 ^ E :=
    natAbs_cast_lt (by norm_num) (Nat.one_lt_two_pow (by omega : E ≠ 0))
  have hq : (R' / 2).natAbs < 2 ^ E := lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs _ _) hR'E
  have hj1 : (((j : ℕ) : ℤ) - 1).natAbs < 2 ^ E := by
    have h1 : ((j : ℕ) : ℤ) - 1 = ((j : ℤ)) - 1 := rfl
    have h2 : (((j : ℤ)) - 1).natAbs ≤ j + 1 := by omega
    omega
  have e1 := bits_divmod_le hR'E (show (0 : ℤ) < 2 by norm_num) htwo
  have e2 := bits_int_le hj1
  dsimp only [r2Pass, r2Step]
  by_cases hz : ((j : ℕ) : ℤ) = 0
  · rw [dite_eq_left hz, ite_eq_left (Or.inl hz)]
    exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
  · rw [dite_eq_right hz]
    by_cases hpar : R' % 2 = 0
    · rw [ite_eq_right (by push Not; exact ⟨hz, hpar⟩)]
      refine (prim.detB_divmod (by norm_num) hE1 hR'E htwo).bind_le
        (t₂ := 2 * (prim.C * E ^ 2)) (s₂ := 2 * (E + 1) + prim.C * E) ?_
        (one_add_mul_le (by omega)) (by omega)
      dsimp only
      rw [ite_eq_left hpar]
      exact (prim.detB_subC hE1 hjE hone).bind_le (t₂ := 0) (s₂ := 0) (detB_pure _)
        (by omega) (by omega)
    · rw [ite_eq_left (Or.inr hpar)]
      refine (prim.detB_divmod (by norm_num) hE1 hR'E htwo).bind_le
        (t₂ := 2 * (prim.C * E ^ 2)) (s₂ := 2 * (E + 1) + prim.C * E) ?_
        (one_add_mul_le (by omega)) (by omega)
      dsimp only
      rw [ite_eq_right hpar]
      exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)

/-- **`reduce2C`**: value `strip2 R P`, time `3P C E²`, space `6(E + 1) + C E`. -/
theorem detB_reduce2C {R : ℤ} {P E : ℕ} (hR : R.natAbs < 2 ^ E) (hP : P < 2 ^ E) (hE : 2 ≤ E) :
    DetB (prim.reduce2C R P) ((strip2 R P).1, (((strip2 R P).2 : ℕ) : ℤ))
      (P * (3 * (prim.C * E ^ 2))) (6 * (E + 1) + prim.C * E) := by
  have hbits : ∀ {s : ℤ × ℤ}, R2Inv R P s → Sized.bits s ≤ 2 * (E + 1) := by
    intro s hs
    obtain ⟨R', j, rfl, hR', hj⟩ := hs
    have h1 := bits_int_le (show (R').natAbs < 2 ^ E by omega)
    have h2 := bits_int_le (natAbs_cast_lt (E := E) (a := j) (z := ((j : ℕ) : ℤ)) rfl (by omega))
    show Sized.bits R' + Sized.bits (((j : ℕ) : ℤ)) ≤ _
    omega
  have hit := DetB.iterate (step := prim.r2Pass) (fun _ (s : ℤ × ℤ) => r2Step s)
    (fun _ s => R2Inv R P s) P (3 * (prim.C * E ^ 2)) (6 * (E + 1) + prim.C * E)
    (fun i x s hi hs => ⟨hs.step, 4 * (E + 1) + prim.C * E,
      prim.detB_r2Pass hR hP hE hs, by have := hbits hs; omega⟩)
    (List.replicate P ()) 0 (R, (P : ℤ)) (by simp) (R2Inv.start R P)
  simp only [List.length_replicate] at hit
  rw [foldl_r2Step] at hit
  exact hit

/-! ### `⌈eᵗ⌉` -/

/-- **`⌈expDy P t⌉` for `t = c/d ≥ 0`** (`expCeil`): the truncated series at precision
`2^{−W}` (`expSumC`), then the integer ceiling `⌈S/2^W⌉ = −⌊(−S)/2^W⌋`. -/
noncomputable def expCeilC (W : ℕ) (c d : ℤ) (n : ℕ) : Comp ℤ :=
  prim.expSumC W c d n >>=ᶜ fun S =>
  prim.pow2C W >>=ᶜ fun D =>
  if hD : D = 0 then Comp.pure 0 else
  (prim.divmod (-S) D hD).run >>=ᶜ fun qr =>
  Comp.pure (-qr.1)

theorem ok_expCeilC (W : ℕ) (c d : ℤ) (n : ℕ) : (prim.expCeilC W c d n).Ok := by
  rw [expCeilC]
  refine Comp.ok_bind (prim.ok_expSumC _ _ _ _) fun _ =>
    Comp.ok_bind (prim.ok_pow2C _) fun D => ?_
  split
  · exact Comp.ok_pure _
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _

/-- **`expCeilC`**: value `⌈expSum W c d n / 2^W⌉`, time `(2W + 6n + 1) C E²`,
space `15(E + 1) + C E`. -/
theorem detB_expCeilC {W c d n E : ℕ} (h : ExpBound W c d n E) :
    DetB (prim.expCeilC W c d n) (-((-((expSum W c d n : ℕ) : ℤ)) / 2 ^ W))
      ((2 * W + 6 * n + 1) * (prim.C * E ^ 2)) (15 * (E + 1) + prim.C * E) := by
  have hE1 : 1 ≤ E := by have := h.hW; omega
  have hsum := prim.detB_expSumC h
  obtain ⟨-, -, hS, -⟩ := h.state_lt (le_refl n)
  have hSE : (((expSum W c d n : ℕ) : ℤ)).natAbs < 2 ^ E := natAbs_cast_lt rfl hS
  have hSN : ((-((expSum W c d n : ℕ) : ℤ))).natAbs < 2 ^ E := by
    rw [Int.natAbs_neg]; exact hSE
  have hD : (((2 : ℤ)) ^ W).natAbs < 2 ^ E := by
    rw [two_pow_natAbs]
    exact Nat.pow_lt_pow_right (by norm_num) (by have := h.hW; omega)
  have hD0 : (0 : ℤ) < 2 ^ W := by positivity
  have e1 := bits_int_le hSE
  have e2 := bits_int_le hD
  have e3 := bits_divmod_le hSN hD0 hD
  rw [expCeilC]
  refine hsum.bind_le (t₂ := (W + 1) * (prim.C * E ^ 2)) (s₂ := 14 * (E + 1) + prim.C * E) ?_
    (add_mul_le (by omega)) (by omega)
  refine (prim.detB_pow2C (E := E) W (by have := h.hW; omega)).bind_le
    (t₂ := prim.C * E ^ 2) (s₂ := 13 * (E + 1) + prim.C * E) ?_ (le_of_eq (by ring)) (by omega)
  simp only [hD0.ne', dite_eq_right, not_false_eq_true]
  exact (prim.detB_divmod hD0.ne' hE1 hSN hD).bind_le (t₂ := 0) (s₂ := 0) (detB_pure _)
    (by omega) (by omega)

/-- **`⌊expDy P t⌋` for `t = c/d ≥ 0`** (`expFloor`): the truncated series at precision `2^{−W}`
(`expSumC`), then the integer floor `⌊S/2^W⌋`. -/
noncomputable def expFloorC (W : ℕ) (c d : ℤ) (n : ℕ) : Comp ℤ :=
  prim.expSumC W c d n >>=ᶜ fun S =>
  prim.pow2C W >>=ᶜ fun D =>
  if hD : D = 0 then Comp.pure 0 else
  (prim.divmod S D hD).run >>=ᶜ fun qr =>
  Comp.pure qr.1

/-- **`expFloorC`**: value `⌊expSum W c d n / 2^W⌋`, time `(2W + 6n + 1) C E²`,
space `15(E + 1) + C E`. -/
theorem detB_expFloorC {W c d n E : ℕ} (h : ExpBound W c d n E) :
    DetB (prim.expFloorC W c d n) (((expSum W c d n : ℕ) : ℤ) / 2 ^ W)
      ((2 * W + 6 * n + 1) * (prim.C * E ^ 2)) (15 * (E + 1) + prim.C * E) := by
  have hE1 : 1 ≤ E := by have := h.hW; omega
  have hsum := prim.detB_expSumC h
  obtain ⟨-, -, hS, -⟩ := h.state_lt (le_refl n)
  have hSE : (((expSum W c d n : ℕ) : ℤ)).natAbs < 2 ^ E := natAbs_cast_lt rfl hS
  have hD : (((2 : ℤ)) ^ W).natAbs < 2 ^ E := by
    rw [two_pow_natAbs]
    exact Nat.pow_lt_pow_right (by norm_num) (by have := h.hW; omega)
  have hD0 : (0 : ℤ) < 2 ^ W := by positivity
  have e1 := bits_int_le hSE
  have e2 := bits_int_le hD
  have e3 := bits_divmod_le hSE hD0 hD
  rw [expFloorC]
  refine hsum.bind_le (t₂ := (W + 1) * (prim.C * E ^ 2)) (s₂ := 14 * (E + 1) + prim.C * E) ?_
    (add_mul_le (by omega)) (by omega)
  refine (prim.detB_pow2C (E := E) W (by have := h.hW; omega)).bind_le
    (t₂ := prim.C * E ^ 2) (s₂ := 13 * (E + 1) + prim.C * E) ?_ (le_of_eq (by ring)) (by omega)
  simp only [hD0.ne', dite_eq_right, not_false_eq_true]
  exact (prim.detB_divmod hD0.ne' hE1 hSE hD).bind_le (t₂ := 0) (s₂ := 0) (detB_pure _)
    (by omega) (by omega)

/-! ### `⌈a eᵗ⌉` and `⌊a eᵗ⌋` for a rational `a ≥ 0`, either sign of `t` -/

/-- The operand bounds of `expScaleCeilC` and `expScaleFloorC`: those of the series
(`ExpBound`), and the scaled numerator and denominator below `2^E`. The two products are
bounded through `expSum W c d n + 2^W`, which dominates both `expSum W c d n` and `2^W`. -/
structure ScaleBound (W c d n E an ad : ℕ) : Prop where
  exp : ExpBound W c d n E
  n1 : 1 ≤ n
  ad1 : 1 ≤ ad
  anE : an < 2 ^ E
  adE : ad < 2 ^ E
  num : an * (expSum W c d n + 2 ^ W) < 2 ^ E
  den : ad * (expSum W c d n + 2 ^ W) < 2 ^ E

/-- The scaling tail of `expScaleCeilC`: two §2.1 `mul` on the numerator and the denominator,
then one `divmod` for the integer ceiling `⌈p/q⌉ = −⌊(−p)/q⌋`. -/
theorem detB_scaleCeilTail {E : ℕ} (hE : 1 ≤ E) {an ad X Y : ℤ}
    (han : an.natAbs < 2 ^ E) (had : ad.natAbs < 2 ^ E)
    (hX : X.natAbs < 2 ^ E) (hY : Y.natAbs < 2 ^ E)
    (hp : (an * X).natAbs < 2 ^ E) (hq : (ad * Y).natAbs < 2 ^ E) (hq0 : 0 < ad * Y) :
    DetB ((prim.mul an X).run >>=ᶜ fun p => (prim.mul ad Y).run >>=ᶜ fun q =>
        if hq : q = 0 then Comp.pure 0 else
        (prim.divmod (-p) q hq).run >>=ᶜ fun qr => Comp.pure (-qr.1))
      (-((-(an * X)) / (ad * Y))) (3 * (prim.C * E ^ 2)) (4 * (E + 1) + prim.C * E) := by
  have hpn : ((-(an * X))).natAbs < 2 ^ E := by rw [Int.natAbs_neg]; exact hp
  have e1 : Sized.bits (an * X) ≤ E + 1 := bits_int_le hp
  have e2 : Sized.bits (ad * Y) ≤ E + 1 := bits_int_le hq
  have e3 : Sized.bits (((-(an * X)) / (ad * Y), (-(an * X)) % (ad * Y)) : ℤ × ℤ) ≤ 2 * (E + 1) :=
    bits_divmod_le hpn hq0 hq
  have t1 : prim.C * E ^ 2 + 2 * (prim.C * E ^ 2) ≤ 3 * (prim.C * E ^ 2) := le_of_eq (by ring)
  have t2 : prim.C * E ^ 2 + prim.C * E ^ 2 ≤ 2 * (prim.C * E ^ 2) := le_of_eq (by ring)
  have s1 : max (prim.C * E) (Sized.bits (an * X) + (3 * (E + 1) + prim.C * E))
      ≤ 4 * (E + 1) + prim.C * E := by omega
  have s2 : max (prim.C * E) (Sized.bits (ad * Y) + (2 * (E + 1) + prim.C * E))
      ≤ 3 * (E + 1) + prim.C * E := by omega
  have s3 : max (prim.C * E)
      (Sized.bits (((-(an * X)) / (ad * Y), (-(an * X)) % (ad * Y)) : ℤ × ℤ) + 0)
      ≤ 2 * (E + 1) + prim.C * E := by omega
  refine (prim.detB_mul hE han hX).bind_le (t₂ := 2 * (prim.C * E ^ 2))
    (s₂ := 3 * (E + 1) + prim.C * E) ?_ t1 s1
  refine (prim.detB_mul hE had hY).bind_le (t₂ := prim.C * E ^ 2)
    (s₂ := 2 * (E + 1) + prim.C * E) ?_ t2 s2
  simp only [hq0.ne', dite_eq_right, not_false_eq_true]
  exact (prim.detB_divmod hq0.ne' hE hpn hq).bind_le (t₂ := 0) (s₂ := 0) (detB_pure _)
    (by omega) s3

/-- **`⌈a · expDy P t⌉` for `a = an/ad ≥ 0` and either sign of `t`**: the truncated series at
precision `2^{−W}` (`expSumC`) and `D = 2^W` (`pow2C`), the scaled numerator and denominator by
two §2.1 `mul` — `(an S, ad D)` for `t ≥ 0`, and for `t < 0` the reciprocal pair `(an D, ad S)`,
selected by the flag `neg` — then one `divmod` for `⌈p/q⌉ = −⌊(−p)/q⌋`. -/
noncomputable def expScaleCeilC (W : ℕ) (c d : ℤ) (n : ℕ) (an ad : ℤ) (neg : Bool) : Comp ℤ :=
  prim.expSumC W c d n >>=ᶜ fun S =>
  prim.pow2C W >>=ᶜ fun D =>
  (prim.mul an (if neg then D else S)).run >>=ᶜ fun p =>
  (prim.mul ad (if neg then S else D)).run >>=ᶜ fun q =>
  if hq : q = 0 then Comp.pure 0 else
  (prim.divmod (-p) q hq).run >>=ᶜ fun qr =>
  Comp.pure (-qr.1)

/-- **`⌊a · expDy P t⌋` for `a = an/ad ≥ 0` and either sign of `t`**: the same chain with the
integer floor `⌊p/q⌋` in place of the ceiling. -/
noncomputable def expScaleFloorC (W : ℕ) (c d : ℤ) (n : ℕ) (an ad : ℤ) (neg : Bool) : Comp ℤ :=
  prim.expSumC W c d n >>=ᶜ fun S =>
  prim.pow2C W >>=ᶜ fun D =>
  (prim.mul an (if neg then D else S)).run >>=ᶜ fun p =>
  (prim.mul ad (if neg then S else D)).run >>=ᶜ fun q =>
  if hq : q = 0 then Comp.pure 0 else
  (prim.divmod p q hq).run >>=ᶜ fun qr =>
  Comp.pure qr.1

theorem ok_expScaleCeilC (W : ℕ) (c d : ℤ) (n : ℕ) (an ad : ℤ) (neg : Bool) :
    (prim.expScaleCeilC W c d n an ad neg).Ok := by
  rw [expScaleCeilC]
  refine Comp.ok_bind (prim.ok_expSumC _ _ _ _) fun _ =>
    Comp.ok_bind (prim.ok_pow2C _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun q => ?_
  split
  · exact Comp.ok_pure _
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _

theorem ok_expScaleFloorC (W : ℕ) (c d : ℤ) (n : ℕ) (an ad : ℤ) (neg : Bool) :
    (prim.expScaleFloorC W c d n an ad neg).Ok := by
  rw [expScaleFloorC]
  refine Comp.ok_bind (prim.ok_expSumC _ _ _ _) fun _ =>
    Comp.ok_bind (prim.ok_pow2C _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun q => ?_
  split
  · exact Comp.ok_pure _
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _

/-- The operands the two `mul` of `expScaleCeilC` and `expScaleFloorC` see, under
`ScaleBound`: the series and `2^W` in either order, and the two products. -/
theorem ScaleBound.fits {W c d n E an ad : ℕ} (h : ScaleBound W c d n E an ad) (neg : Bool) :
    (1 : ℕ) ≤ E ∧ ((an : ℕ) : ℤ).natAbs < 2 ^ E ∧ ((ad : ℕ) : ℤ).natAbs < 2 ^ E ∧
      (if neg then ((2 : ℤ) ^ W) else ((expSum W c d n : ℕ) : ℤ)).natAbs < 2 ^ E ∧
      (if neg then ((expSum W c d n : ℕ) : ℤ) else ((2 : ℤ) ^ W)).natAbs < 2 ^ E ∧
      (((an : ℕ) : ℤ) * (if neg then ((2 : ℤ) ^ W) else ((expSum W c d n : ℕ) : ℤ))).natAbs
        < 2 ^ E ∧
      (((ad : ℕ) : ℤ) * (if neg then ((expSum W c d n : ℕ) : ℤ) else ((2 : ℤ) ^ W))).natAbs
        < 2 ^ E ∧
      0 < ((ad : ℕ) : ℤ) * (if neg then ((expSum W c d n : ℕ) : ℤ) else ((2 : ℤ) ^ W)) := by
  have hE1 : 1 ≤ E := by have := h.exp.hW; omega
  obtain ⟨-, -, hS, -⟩ := h.exp.state_lt (le_refl n)
  have hW2 : 2 ^ W < 2 ^ E := Nat.pow_lt_pow_right (by norm_num) (by have := h.exp.hW; omega)
  have hSge : 2 ^ W ≤ expSum W c d n := two_pow_le_expSum h.n1
  have hS0 : 0 < expSum W c d n := lt_of_lt_of_le (Nat.two_pow_pos W) hSge
  have hanS : an * expSum W c d n < 2 ^ E := by
    have h1 : an * expSum W c d n ≤ an * (expSum W c d n + 2 ^ W) :=
      Nat.mul_le_mul_left an (Nat.le_add_right _ _)
    have := h.num; omega
  have hanD : an * 2 ^ W < 2 ^ E := by
    have h1 : an * 2 ^ W ≤ an * (expSum W c d n + 2 ^ W) :=
      Nat.mul_le_mul_left an (Nat.le_add_left _ _)
    have := h.num; omega
  have hadS : ad * expSum W c d n < 2 ^ E := by
    have h1 : ad * expSum W c d n ≤ ad * (expSum W c d n + 2 ^ W) :=
      Nat.mul_le_mul_left ad (Nat.le_add_right _ _)
    have := h.den; omega
  have hadD : ad * 2 ^ W < 2 ^ E := by
    have h1 : ad * 2 ^ W ≤ ad * (expSum W c d n + 2 ^ W) :=
      Nat.mul_le_mul_left ad (Nat.le_add_left _ _)
    have := h.den; omega
  have hD0 : (0 : ℤ) < 2 ^ W := by positivity
  have hSp : (0 : ℤ) < ((expSum W c d n : ℕ) : ℤ) := by exact_mod_cast hS0
  have had0 : (0 : ℤ) < ((ad : ℕ) : ℤ) := by exact_mod_cast h.ad1
  refine ⟨hE1, natAbs_cast_lt rfl h.anE, natAbs_cast_lt rfl h.adE, ?_, ?_, ?_, ?_, ?_⟩
  · cases neg with
    | true => simpa [two_pow_natAbs] using hW2
    | false => simpa using hS
  · cases neg with
    | true => simpa using hS
    | false => simpa [two_pow_natAbs] using hW2
  · cases neg with
    | true => exact natAbs_cast_lt (a := an * 2 ^ W) (by push_cast; simp) hanD
    | false => exact natAbs_cast_lt (a := an * expSum W c d n) (by push_cast; simp) hanS
  · cases neg with
    | true => exact natAbs_cast_lt (a := ad * expSum W c d n) (by push_cast; simp) hadS
    | false => exact natAbs_cast_lt (a := ad * 2 ^ W) (by push_cast; simp) hadD
  · cases neg with
    | true => simpa using mul_pos had0 hSp
    | false => simpa using mul_pos had0 hD0

/-- **`expScaleCeilC`**: value `⌈(an X)/(ad Y)⌉` with `(X, Y) = (S, 2^W)` for `t ≥ 0` and
`(2^W, S)` for `t < 0`, time `(2W + 6n + 3) C E²`, space `12(E + 1) + C E`. -/
theorem detB_expScaleCeilC {W c d n E an ad : ℕ} (h : ScaleBound W c d n E an ad) (neg : Bool) :
    DetB (prim.expScaleCeilC W c d n an ad neg)
      (-((-(((an : ℕ) : ℤ) *
            (if neg then ((2 : ℤ) ^ W) else ((expSum W c d n : ℕ) : ℤ)))) /
          (((ad : ℕ) : ℤ) * (if neg then ((expSum W c d n : ℕ) : ℤ) else ((2 : ℤ) ^ W)))))
      ((2 * W + 6 * n + 3) * (prim.C * E ^ 2)) (12 * (E + 1) + prim.C * E) := by
  obtain ⟨hE1, han, had, hX, hY, hp, hq, hq0⟩ := h.fits neg
  have hsum := prim.detB_expSumC h.exp
  obtain ⟨-, -, hS, -⟩ := h.exp.state_lt (le_refl n)
  have hSE : (((expSum W c d n : ℕ) : ℤ)).natAbs < 2 ^ E := natAbs_cast_lt rfl hS
  have e1 := bits_int_le hSE
  have e2 := bits_int_le (show (((2 : ℤ)) ^ W).natAbs < 2 ^ E by
    rw [two_pow_natAbs]; exact Nat.pow_lt_pow_right (by norm_num) (by have := h.exp.hW; omega))
  have hWE : W + 2 ≤ E := h.exp.hW
  have tA : (W + 6 * n) * (prim.C * E ^ 2) + (W + 3) * (prim.C * E ^ 2)
      ≤ (2 * W + 6 * n + 3) * (prim.C * E ^ 2) := add_mul_le (by omega)
  have tB : W * (prim.C * E ^ 2) + 3 * (prim.C * E ^ 2) ≤ (W + 3) * (prim.C * E ^ 2) :=
    add_mul_le (by omega)
  have sA : max (12 * (E + 1) + prim.C * E)
      (Sized.bits (((expSum W c d n : ℕ) : ℤ)) + (5 * (E + 1) + prim.C * E))
      ≤ 12 * (E + 1) + prim.C * E := by omega
  have sB : max (E + 1 + prim.C * E)
      (Sized.bits (((2 : ℤ)) ^ W) + (4 * (E + 1) + prim.C * E))
      ≤ 5 * (E + 1) + prim.C * E := by omega
  rw [expScaleCeilC]
  refine hsum.bind_le (t₂ := (W + 3) * (prim.C * E ^ 2)) (s₂ := 5 * (E + 1) + prim.C * E) ?_ tA sA
  exact (prim.detB_pow2C (E := E) W (by omega)).bind_le
    (t₂ := 3 * (prim.C * E ^ 2)) (s₂ := 4 * (E + 1) + prim.C * E)
    (prim.detB_scaleCeilTail hE1 han had hX hY hp hq hq0) tB sB

/-- **`expScaleFloorC`**: value `⌊(an X)/(ad Y)⌋` with the same pair `(X, Y)`,
time `(2W + 6n + 3) C E²`, space `12(E + 1) + C E`. -/
theorem detB_expScaleFloorC {W c d n E an ad : ℕ} (h : ScaleBound W c d n E an ad) (neg : Bool) :
    DetB (prim.expScaleFloorC W c d n an ad neg)
      ((((an : ℕ) : ℤ) * (if neg then ((2 : ℤ) ^ W) else ((expSum W c d n : ℕ) : ℤ))) /
        (((ad : ℕ) : ℤ) * (if neg then ((expSum W c d n : ℕ) : ℤ) else ((2 : ℤ) ^ W))))
      ((2 * W + 6 * n + 3) * (prim.C * E ^ 2)) (12 * (E + 1) + prim.C * E) := by
  obtain ⟨hE1, han, had, hX, hY, hp, hq, hq0⟩ := h.fits neg
  have hsum := prim.detB_expSumC h.exp
  obtain ⟨-, -, hS, -⟩ := h.exp.state_lt (le_refl n)
  have hSE : (((expSum W c d n : ℕ) : ℤ)).natAbs < 2 ^ E := natAbs_cast_lt rfl hS
  have e1 := bits_int_le hSE
  have e2 := bits_int_le (show (((2 : ℤ)) ^ W).natAbs < 2 ^ E by
    rw [two_pow_natAbs]; exact Nat.pow_lt_pow_right (by norm_num) (by have := h.exp.hW; omega))
  set X : ℤ := if neg then ((2 : ℤ) ^ W) else ((expSum W c d n : ℕ) : ℤ) with hXdef
  set Y : ℤ := if neg then ((expSum W c d n : ℕ) : ℤ) else ((2 : ℤ) ^ W) with hYdef
  have hWE : W + 2 ≤ E := h.exp.hW
  have e4 : Sized.bits (((an : ℕ) : ℤ) * X) ≤ E + 1 := bits_int_le hp
  have e5 : Sized.bits (((ad : ℕ) : ℤ) * Y) ≤ E + 1 := bits_int_le hq
  have e6 : Sized.bits (((((an : ℕ) : ℤ) * X) / (((ad : ℕ) : ℤ) * Y),
      (((an : ℕ) : ℤ) * X) % (((ad : ℕ) : ℤ) * Y)) : ℤ × ℤ) ≤ 2 * (E + 1) :=
    bits_divmod_le hp hq0 hq
  have tA : (W + 6 * n) * (prim.C * E ^ 2) + (W + 3) * (prim.C * E ^ 2)
      ≤ (2 * W + 6 * n + 3) * (prim.C * E ^ 2) := add_mul_le (by omega)
  have tB : W * (prim.C * E ^ 2) + 3 * (prim.C * E ^ 2) ≤ (W + 3) * (prim.C * E ^ 2) :=
    add_mul_le (by omega)
  have tC : prim.C * E ^ 2 + 2 * (prim.C * E ^ 2) ≤ 3 * (prim.C * E ^ 2) := le_of_eq (by ring)
  have tD : prim.C * E ^ 2 + prim.C * E ^ 2 ≤ 2 * (prim.C * E ^ 2) := le_of_eq (by ring)
  have sA : max (12 * (E + 1) + prim.C * E)
      (Sized.bits (((expSum W c d n : ℕ) : ℤ)) + (5 * (E + 1) + prim.C * E))
      ≤ 12 * (E + 1) + prim.C * E := by omega
  have sB : max (E + 1 + prim.C * E)
      (Sized.bits (((2 : ℤ)) ^ W) + (4 * (E + 1) + prim.C * E))
      ≤ 5 * (E + 1) + prim.C * E := by omega
  have sC : max (prim.C * E) (Sized.bits (((an : ℕ) : ℤ) * X) + (3 * (E + 1) + prim.C * E))
      ≤ 4 * (E + 1) + prim.C * E := by omega
  have sD : max (prim.C * E) (Sized.bits (((ad : ℕ) : ℤ) * Y) + (2 * (E + 1) + prim.C * E))
      ≤ 3 * (E + 1) + prim.C * E := by omega
  have sE : max (prim.C * E)
      (Sized.bits (((((an : ℕ) : ℤ) * X) / (((ad : ℕ) : ℤ) * Y),
        (((an : ℕ) : ℤ) * X) % (((ad : ℕ) : ℤ) * Y)) : ℤ × ℤ) + 0)
      ≤ 2 * (E + 1) + prim.C * E := by omega
  rw [expScaleFloorC]
  refine hsum.bind_le (t₂ := (W + 3) * (prim.C * E ^ 2)) (s₂ := 5 * (E + 1) + prim.C * E) ?_ tA sA
  refine (prim.detB_pow2C (E := E) W (by omega)).bind_le
    (t₂ := 3 * (prim.C * E ^ 2)) (s₂ := 4 * (E + 1) + prim.C * E) ?_ tB sB
  refine (prim.detB_mul hE1 han hX).bind_le (t₂ := 2 * (prim.C * E ^ 2))
    (s₂ := 3 * (E + 1) + prim.C * E) ?_ tC sC
  refine (prim.detB_mul hE1 had hY).bind_le (t₂ := prim.C * E ^ 2)
    (s₂ := 2 * (E + 1) + prim.C * E) ?_ tD sD
  simp only [hq0.ne', dite_eq_right, not_false_eq_true]
  exact (prim.detB_divmod hq0.ne' hE1 hp hq).bind_le (t₂ := 0) (s₂ := 0) (detB_pure _)
    (by omega) sE

end Primitives

end IntegerFactorization
