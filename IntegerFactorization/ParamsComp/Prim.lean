import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Size
import IntegerFactorization.Params.Defs

/-!
# Lemma 2.8(0): the fixed-point primitives (pure integer functions)

The programs of `ParamsComp.lean` evaluate `ln`, `exp`, `∛`, `⁴√` by the integer recurrences
below (the "ideal" values). Each primitive has a real-analysis error theorem:

* `atanhFx a b p T ≈ 2^p · ½ ln((b+a)/(b−a))` (series of `atanh`, ratio `≤ 1/9`);
* `lnFx p g num den ≈ 2^p ln(num/den)` (range reduction by `2^k`, guard bits `g`);
* `mulExpFx P u v a b neg` is an integer in `expWin P (ln(u/v) ± a/b)`.
-/

namespace IntegerFactorization.ParamsComp

open Real

/-! ### `atanh` series in fixed point -/

/-- `t_0 = ⌊2^p a / b⌋`, `t_{i+1} = ⌊t_i a² / b²⌋`: `t_i ≈ 2^p (a/b)^{2i+1}`. -/
def atanhTerm (a b p : ℕ) : ℕ → ℕ
  | 0 => 2 ^ p * a / b
  | i + 1 => atanhTerm a b p i * a ^ 2 / b ^ 2

/-- `Σ_{i<T} ⌊t_i / (2i+1)⌋ ≈ 2^p atanh(a/b)`. -/
def atanhFx (a b p T : ℕ) : ℕ := ∑ i ∈ Finset.range T, atanhTerm a b p i / (2 * i + 1)

/-- **`atanh` error.** For `3a ≤ b` and `p ≤ T`:
`|atanhFx / 2^p − ½ ln((b+a)/(b−a))| ≤ (3T+1)/2^p`. -/
theorem atanhFx_err {a b p T : ℕ} (hb : 0 < b) (ha : 3 * a ≤ b) (hT : p ≤ T) :
    |(atanhFx a b p T : ℝ) / 2 ^ p - log (((b : ℝ) + a) / ((b : ℝ) - a)) / 2| ≤
      (3 * T + 1) / 2 ^ p := by
  sorry

/-- `2^p ln 2 = 2^{p+1} atanh(1/3)`. -/
def ln2Fx (p : ℕ) : ℕ := 2 * atanhFx 1 3 p p

theorem ln2Fx_err (p : ℕ) : |(ln2Fx p : ℝ) / 2 ^ p - log 2| ≤ (6 * p + 2) / 2 ^ p := by
  sorry

/-! ### Natural logarithm -/

/-- Range reduction: `ln(num/den) = k ln 2 + ln((B+A)/(B−A))` with `3|A| < B`. -/
def lnRed (num den : ℕ) : ℤ × ℤ × ℤ :=
  let k : ℤ := (Nat.size num : ℤ) - Nat.size den
  if 0 ≤ k then (k, (num : ℤ) - den * 2 ^ k.toNat, (num : ℤ) + den * 2 ^ k.toNat)
  else (k, (num : ℤ) * 2 ^ (-k).toNat - den, (num : ℤ) * 2 ^ (-k).toNat + den)

/-- `2^p' ln(num/den)` up to the error of `lnFx_err`. -/
def lnFxRaw (p' num den : ℕ) : ℤ :=
  let r := lnRed num den
  r.1 * ln2Fx p' +
    (if 0 ≤ r.2.1 then 2 * (atanhFx r.2.1.toNat r.2.2.toNat p' p' : ℤ)
     else -2 * (atanhFx (-r.2.1).toNat r.2.2.toNat p' p' : ℤ))

/-- `2^p ln(num/den)` rounded to nearest, with `g` guard bits. -/
def lnFx (p g num den : ℕ) : ℤ := (lnFxRaw (p + g) num den + 2 ^ (g - 1)) / 2 ^ g

/-- The guard bits used by the parameter programs. -/
def lnGuard (p num den : ℕ) : ℕ := 4 * (Nat.size num + Nat.size den + p) + 16

/-- `2^p ln(num/den)`. -/
def lnA (p num den : ℕ) : ℤ := lnFx p (lnGuard p num den) num den

/-- **`ln` error.** `|lnA p num den / 2^p − ln(num/den)| ≤ 2^{-p}` for `num, den > 0`. -/
theorem lnA_err (p : ℕ) {num den : ℕ} (hn : 0 < num) (hd : 0 < den) :
    |(lnA p num den : ℝ) / 2 ^ p - log ((num : ℝ) / den)| ≤ (2 : ℝ)⁻¹ ^ p := by
  sorry

/-! ### Exponential, `(u/v) exp(± a/b)` -/

/-- `t_0 = 2^q`, `t_{i+1} = ⌊t_i ra / (rb (i+1))⌋`: `t_i ≈ 2^q r^i / i!`, `r = ra/rb`. -/
def expTerm (ra rb q : ℕ) : ℕ → ℕ
  | 0 => 2 ^ q
  | i + 1 => expTerm ra rb q i * ra / (rb * (i + 1))

/-- `Σ_{i ≤ T} t_i ≈ 2^q exp(r)`. -/
def expTaylor (ra rb q T : ℕ) : ℕ := ∑ i ∈ Finset.range (T + 1), expTerm ra rb q i

/-- Working precisions for `mulExpFx`. -/
def expSz (u v a b : ℕ) : ℕ :=
  Nat.size a + Nat.size b + Nat.size u + Nat.size v + 8

/-- Taylor precision: relative accuracy `2^{-(P+4+sz)}`. -/
def expQ (P u v a b : ℕ) : ℕ := P + 4 + expSz u v a b

/-- Precision of the `ln 2` used for `n = ⌊x / ln 2⌋`. -/
def expPP (P u v a b : ℕ) : ℕ :=
  expQ P u v a b + expSz u v a b + 2 * Nat.size (expQ P u v a b + expSz u v a b) + 16

/-- `n` and the Taylor sum `S`: `exp(a/b) ≈ 2^n S / 2^q`. -/
def expParts (P u v a b : ℕ) : ℕ × ℕ :=
  let q := expQ P u v a b
  let pp := expPP P u v a b
  let l := ln2Fx pp
  let n := a * 2 ^ pp / (b * l)
  let ra := a * 2 ^ pp - n * l * b
  (n, expTaylor ra (b * 2 ^ pp) q q)

/-- `⌈(u/v) exp(a/b)⌉` (`neg = false`) or `⌈(u/v) exp(−a/b)⌉` (`neg = true`), computed from
`expParts`; `0` for `u = 0`. -/
def mulExpFx (P u v a b : ℕ) (neg : Bool) : ℕ :=
  let q := expQ P u v a b
  let ns := expParts P u v a b
  if neg then (u * 2 ^ q + v * ns.2 * 2 ^ ns.1 - 1) / (v * ns.2 * 2 ^ ns.1)
  else (u * 2 ^ ns.1 * ns.2 + v * 2 ^ q - 1) / (v * 2 ^ q)

/-- **`exp` error.** For `u, v, b > 0`, `a ≥ 0`: `mulExpFx` lies in the window of
`(u/v) exp(± a/b)`. -/
theorem mulExpFx_mem (P : ℕ) {u v a b : ℕ} (hu : 0 < u) (hv : 0 < v) (hb : 0 < b) (neg : Bool) :
    (mulExpFx P u v a b neg : ℝ) ∈
      expWin P (log ((u : ℝ) / v) + (if neg then -1 else 1) * ((a : ℝ) / b)) := by
  sorry

theorem mulExpFx_zero (P v a b : ℕ) (neg : Bool) : mulExpFx P 0 v a b neg = 0 := by
  have key : ∀ X : ℕ, (X - 1) / X = 0 := fun X => by
    rcases Nat.eq_zero_or_pos X with rfl | h
    · simp
    · exact Nat.div_eq_of_lt (by omega)
  cases neg <;> simp [mulExpFx, key]

/-- Rational interface: `(c) exp(x)` for rationals `c ≥ 0`, `x`. -/
def mulExpQ (P : ℕ) (c x : ℚ) : ℕ :=
  mulExpFx P c.num.toNat c.den x.num.natAbs x.den (decide (x < 0))

theorem mulExpQ_mem (P : ℕ) {c : ℚ} (hc : 0 < c) (x : ℚ) :
    (mulExpQ P c x : ℝ) ∈ expWin P (log (c : ℝ) + (x : ℝ)) := by
  have hn : 0 < c.num := Rat.num_pos.2 hc
  have h := mulExpFx_mem P (u := c.num.toNat) (v := c.den) (a := x.num.natAbs) (b := x.den)
    (by omega) c.den_pos x.den_pos (decide (x < 0))
  have hc' : ((c.num.toNat : ℕ) : ℝ) / (c.den : ℝ) = (c : ℝ) := by
    have : ((c.num.toNat : ℕ) : ℤ) = c.num := Int.toNat_of_nonneg hn.le
    have h2 : ((c.num.toNat : ℕ) : ℝ) = (c.num : ℝ) := by
      calc ((c.num.toNat : ℕ) : ℝ) = (((c.num.toNat : ℕ) : ℤ) : ℝ) := (Int.cast_natCast _).symm
        _ = _ := by rw [this]
    rw [h2]; exact (Rat.cast_def c).symm
  have hx' : (if decide (x < 0) = true then (-1 : ℝ) else 1) *
      (((x.num.natAbs : ℕ) : ℝ) / (x.den : ℝ)) = (x : ℝ) := by
    rw [Rat.cast_def]
    by_cases hx : x < 0
    · have h1 : ((x.num.natAbs : ℕ) : ℤ) = -x.num := by
        rw [Int.natCast_natAbs, abs_of_neg (Rat.num_neg.2 hx)]
      have h2 : ((x.num.natAbs : ℕ) : ℝ) = -(x.num : ℝ) := by
        calc ((x.num.natAbs : ℕ) : ℝ) = (((x.num.natAbs : ℕ) : ℤ) : ℝ) := (Int.cast_natCast _).symm
          _ = _ := by rw [h1]; push_cast; ring
      simp only [hx, decide_true, if_true, h2]; ring
    · have h1 : ((x.num.natAbs : ℕ) : ℤ) = x.num := by
        rw [Int.natCast_natAbs, abs_of_nonneg (Rat.num_nonneg.2 (not_lt.1 hx))]
      have h2 : ((x.num.natAbs : ℕ) : ℝ) = (x.num : ℝ) := by
        calc ((x.num.natAbs : ℕ) : ℝ) = (((x.num.natAbs : ℕ) : ℤ) : ℝ) := (Int.cast_natCast _).symm
          _ = _ := by rw [h1]
      simp [hx, h2]
  rw [hc', hx'] at h
  exact h

end IntegerFactorization.ParamsComp
