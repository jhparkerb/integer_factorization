import IntegerFactorization.ParamsComp.Prim
import IntegerFactorization.ParamsComp.ExpTaylor

/-!
# Lemma 2.8(0): the fixed-point exponential `mulExpFx`

`mulExpFx P u v a b neg` is an integer in `expWin P (ln(u/v) ± a/b)` (`mulExpFx_mem`), computed
from the Taylor series of `exp` after range reduction by `ln 2` (`expParts`).
-/

namespace IntegerFactorization.ParamsComp

open Real

/-! ### Exponential, `(u/v) exp(± a/b)` -/

/-- Working precisions for `mulExpFx`.

Generalised (2026-11-27, `Nat.size P` added) — deviates from the original definition; can be
undone: without it `mulExpFx_fine` is unprovable for `P ≥ 2^{size a + size b + size u + size v}`,
since the `q` floor errors of the Taylor sum exceed `2^{-P}` relative. -/
def expSz (P u v a b : ℕ) : ℕ :=
  Nat.size P + Nat.size a + Nat.size b + Nat.size u + Nat.size v + 8

/-- Taylor precision: relative accuracy `2^{-(P+4+sz)}`. -/
def expQ (P u v a b : ℕ) : ℕ := P + 4 + expSz P u v a b

/-- Precision of the `ln 2` used for `n = ⌊x / ln 2⌋`. -/
def expPP (P u v a b : ℕ) : ℕ :=
  expQ P u v a b + expSz P u v a b + 2 * Nat.size (expQ P u v a b + expSz P u v a b) + 16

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

/-- **`exp` error, fine form.** For `u, v, b > 0`: `mulExpFx` is the ceiling of a value `V'` within
relative `2^{-P}` of `(u/v) exp(± a/b)`. -/
theorem mulExpFx_fine (P : ℕ) {u v a b : ℕ} (hu : 0 < u) (hv : 0 < v) (hb : 0 < b) (neg : Bool) :
    ∃ V' : ℝ, |V' - (u : ℝ) / v * exp ((if neg then -1 else 1) * ((a : ℝ) / b))| ≤
      (2 : ℝ)⁻¹ ^ P * ((u : ℝ) / v * exp ((if neg then -1 else 1) * ((a : ℝ) / b))) ∧
      V' ≤ (mulExpFx P u v a b neg : ℝ) ∧ (mulExpFx P u v a b neg : ℝ) < V' + 1 := by
  sorry

/-- **`exp` error.** For `u, v, b > 0`: `mulExpFx` lies in the window of `(u/v) exp(± a/b)`. -/
theorem mulExpFx_mem (P : ℕ) {u v a b : ℕ} (hu : 0 < u) (hv : 0 < v) (hb : 0 < b) (neg : Bool) :
    (mulExpFx P u v a b neg : ℝ) ∈
      expWin P (log ((u : ℝ) / v) + (if neg then -1 else 1) * ((a : ℝ) / b)) := by
  obtain ⟨V', h1, h2, h3⟩ := mulExpFx_fine P hu hv hb neg
  have hpos : (0 : ℝ) < (u : ℝ) / v := by positivity
  rw [expWin, Set.mem_Icc, exp_add, exp_log hpos]
  rw [abs_le] at h1
  generalize (u : ℝ) / v * exp ((if neg then -1 else 1) * ((a : ℝ) / b)) = X at h1 ⊢
  generalize (2 : ℝ)⁻¹ ^ P = η at h1 ⊢
  constructor <;> nlinarith [h1.1, h1.2]

theorem mulExpFx_zero (P v a b : ℕ) (neg : Bool) : mulExpFx P 0 v a b neg = 0 := by
  have key : ∀ X : ℕ, (X - 1) / X = 0 := fun X => by
    rcases Nat.eq_zero_or_pos X with rfl | h
    · simp
    · exact Nat.div_eq_of_lt (by omega)
  cases neg <;> simp [mulExpFx, key]

/-- Rational interface: `(c) exp(x)` for rationals `c ≥ 0`, `x`. -/
def mulExpQ (P : ℕ) (c x : ℚ) : ℕ :=
  mulExpFx P c.num.toNat c.den x.num.natAbs x.den (decide (x < 0))

theorem mulExpQ_fine (P : ℕ) {c : ℚ} (hc : 0 < c) (x : ℚ) :
    ∃ V' : ℝ, |V' - (c : ℝ) * exp (x : ℝ)| ≤ (2 : ℝ)⁻¹ ^ P * ((c : ℝ) * exp (x : ℝ)) ∧
      V' ≤ (mulExpQ P c x : ℝ) ∧ (mulExpQ P c x : ℝ) < V' + 1 := by
  have hn : 0 < c.num := Rat.num_pos.2 hc
  have h := mulExpFx_fine P (u := c.num.toNat) (v := c.den) (a := x.num.natAbs) (b := x.den)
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
      simp only [hx, decide_true, ite_true, h2]; ring
    · have h1 : ((x.num.natAbs : ℕ) : ℤ) = x.num := by
        rw [Int.natCast_natAbs, abs_of_nonneg (Rat.num_nonneg.2 (not_lt.1 hx))]
      have h2 : ((x.num.natAbs : ℕ) : ℝ) = (x.num : ℝ) := by
        calc ((x.num.natAbs : ℕ) : ℝ) = (((x.num.natAbs : ℕ) : ℤ) : ℝ) := (Int.cast_natCast _).symm
          _ = _ := by rw [h1]
      simp [hx, h2]
  rw [hc', hx'] at h
  exact h

theorem mulExpQ_mem (P : ℕ) {c : ℚ} (hc : 0 < c) (x : ℚ) :
    (mulExpQ P c x : ℝ) ∈ expWin P (log (c : ℝ) + (x : ℝ)) := by
  obtain ⟨V', h1, h2, h3⟩ := mulExpQ_fine P hc x
  have hpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  rw [expWin, Set.mem_Icc, exp_add, exp_log hpos]
  rw [abs_le] at h1
  generalize (c : ℝ) * exp (x : ℝ) = X at h1 ⊢
  generalize (2 : ℝ)⁻¹ ^ P = η at h1 ⊢
  constructor <;> nlinarith [h1.1, h1.2]

end IntegerFactorization.ParamsComp
