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

/-! ### Error analysis of `mulExpFx` -/

theorem lin_two_pow (s : ℕ) (hs : 8 ≤ s) : 2 * s + 12 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]; omega

theorem eps_nat (k : ℕ) (hk : 10 ≤ k) : 16 * (6 * k + 2) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

/-- `2^{P+2} (2q+4) ≤ 2^q` for `q = P + 4 + sz`. -/
theorem eps2_nat {P s1 sz : ℕ} (hP : P < 2 ^ s1) (hsz : s1 + 8 ≤ sz) :
    2 ^ (P + 2) * (2 * (P + 4 + sz) + 4) ≤ 2 ^ (P + 4 + sz) := by
  have h1 := lin_two_pow sz (by omega)
  have h2 : 2 ^ (s1 + 1) ≤ 2 ^ sz := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 * P ≤ 2 ^ (s1 + 1) := by rw [pow_succ]; omega
  have h4 : 2 * (P + 4 + sz) + 4 ≤ 2 ^ (sz + 2) := by rw [pow_add]; omega
  calc 2 ^ (P + 2) * (2 * (P + 4 + sz) + 4) ≤ 2 ^ (P + 2) * 2 ^ (sz + 2) :=
        Nat.mul_le_mul_left _ h4
    _ = 2 ^ (P + 4 + sz) := by rw [← pow_add]; congr 1; omega

/-- `2^{P+4} · 2a · (6pp+2) ≤ 2^pp` for `pp = w + 2 size w + 16`, `w = P + 4 + 2 sz`. -/
theorem theta_nat {P sa sz a : ℕ} (ha : a < 2 ^ sa) (hsz : sa + 8 ≤ sz) :
    2 ^ (P + 4) * (2 * a) * (6 * ((P + 4 + sz + sz) + 2 * Nat.size (P + 4 + sz + sz) + 16) + 2) ≤
      2 ^ ((P + 4 + sz + sz) + 2 * Nat.size (P + 4 + sz + sz) + 16) := by
  set w := P + 4 + sz + sz with hw
  set sw := Nat.size w with hsw
  have h1 : w < 2 ^ sw := Nat.lt_size_self w
  have h2 : sw < 2 ^ sw := Nat.lt_two_pow_self
  have h3 : 6 * (w + 2 * sw + 16) + 2 ≤ 2 ^ (sw + 7) := by rw [pow_add]; omega
  have h4 : 2 * a ≤ 2 ^ (sa + 1) := by rw [pow_succ]; omega
  calc 2 ^ (P + 4) * (2 * a) * (6 * (w + 2 * sw + 16) + 2)
      ≤ 2 ^ (P + 4) * 2 ^ (sa + 1) * 2 ^ (sw + 7) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) h3
    _ = 2 ^ ((P + 4) + (sa + 1) + (sw + 7)) := by simp only [pow_add]
    _ ≤ 2 ^ (w + 2 * sw + 16) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem exp_main {P a b pp q l n ra : ℕ} (hb : 0 < b) (hpp : 10 ≤ pp)
    (hθ : 2 ^ (P + 4) * (2 * a) * (6 * pp + 2) ≤ 2 ^ pp)
    (hq : 2 ^ (P + 2) * (2 * q + 4) ≤ 2 ^ q)
    (hl : l = ln2Fx pp) (hn : n = a * 2 ^ pp / (b * l)) (hra : ra = a * 2 ^ pp - n * l * b) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ (a : ℝ) / b = r + n * ((l : ℝ) / 2 ^ pp) ∧
      |(n : ℝ) * ((l : ℝ) / 2 ^ pp - log 2)| ≤ (2 : ℝ)⁻¹ ^ (P + 4) ∧
      (expTaylor ra (b * 2 ^ pp) q q : ℝ) ≤ 2 ^ q * exp r ∧
      (1 - (2 : ℝ)⁻¹ ^ (P + 2)) * (2 ^ q * exp r) ≤ (expTaylor ra (b * 2 ^ pp) q q : ℝ) := by
  have h2pp : (0 : ℝ) < 2 ^ pp := by positivity
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have herr := ln2Fx_err pp
  rw [← hl] at herr
  have hε1 : (6 * (pp : ℝ) + 2) / 2 ^ pp ≤ 1 / 16 := by
    have := eps_nat pp hpp
    have h : (16 : ℝ) * (6 * pp + 2) ≤ 2 ^ pp := by exact_mod_cast this
    rw [div_le_iff₀ h2pp]; linarith
  set lam : ℝ := (l : ℝ) / 2 ^ pp with hlam
  have hlog1 := Real.log_two_gt_d9
  have hlog2 := Real.log_two_lt_d9
  have hlam1 : lam ≤ log 2 + 1 / 16 := by have := (abs_le.1 herr).2; linarith
  have hlam2 : log 2 - 1 / 16 ≤ lam := by have := (abs_le.1 herr).1; linarith
  have hlpos : (0 : ℝ) < l := by
    have : (0 : ℝ) < lam := by linarith
    rw [hlam, div_pos_iff_of_pos_right h2pp] at this; exact this
  have hlpos' : 0 < l := by exact_mod_cast hlpos
  have hlL : (l : ℝ) = lam * 2 ^ pp := by rw [hlam]; field_simp
  have hbl : 0 < b * l := Nat.mul_pos hb hlpos'
  have hn1 : n * (b * l) ≤ a * 2 ^ pp := by rw [hn]; exact Nat.div_mul_le_self _ _
  have hn2 : a * 2 ^ pp < b * l * (n + 1) := by
    have := Nat.lt_mul_div_succ (a * 2 ^ pp) hbl
    rw [← hn] at this; exact this
  have hn1r : (n : ℝ) * (b * l) ≤ a * 2 ^ pp := by exact_mod_cast hn1
  have hn2r : (a : ℝ) * 2 ^ pp < b * l * (n + 1) := by exact_mod_cast hn2
  have hrale : n * l * b ≤ a * 2 ^ pp := by
    calc n * l * b = n * (b * l) := by ring
      _ ≤ _ := hn1
  have hra' : (ra : ℝ) = a * 2 ^ pp - n * l * b := by
    rw [hra, Nat.cast_sub hrale]; push_cast; ring
  set r : ℝ := (ra : ℝ) / ((b * 2 ^ pp : ℕ) : ℝ) with hr
  have hrb : (0 : ℝ) < ((b * 2 ^ pp : ℕ) : ℝ) := by push_cast; positivity
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hrlam : r < lam := by
    rw [hr, div_lt_iff₀ hrb, hra']; push_cast
    have e : lam * ((b : ℝ) * 2 ^ pp) = b * l := by rw [hlL]; ring
    rw [e]
    nlinarith [hn2r]
  have hlam1' : lam < 1 := by linarith
  have hr1 : r ≤ 1 := by linarith
  have hrr : (ra : ℝ) = r * ((b * 2 ^ pp : ℕ) : ℝ) := by rw [hr]; field_simp
  have hsum : (a : ℝ) / b = r + n * lam := by
    rw [div_eq_iff hb'.ne']
    have : (a : ℝ) * 2 ^ pp = ra + n * l * b := by rw [hra']; ring
    rw [hlL] at this; push_cast at hrr
    have h3 : (a : ℝ) * 2 ^ pp = (r * b + n * lam * b) * 2 ^ pp := by rw [this, hrr]; ring
    have := mul_right_cancel₀ h2pp.ne' h3
    linarith
  have hn2a : (n : ℝ) ≤ 2 * a := by
    have h1 : (n : ℝ) * (b * (lam * 2 ^ pp)) ≤ a * 2 ^ pp := by rw [← hlL]; exact hn1r
    have h2 : (n : ℝ) * b * lam ≤ a := by
      have : ((n : ℝ) * b * lam) * 2 ^ pp ≤ a * 2 ^ pp := by nlinarith
      exact le_of_mul_le_mul_right this h2pp
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    nlinarith [mul_nonneg hn0 (sub_nonneg.2 hb1)]
  have hφ : |(n : ℝ) * (lam - log 2)| ≤ (2 : ℝ)⁻¹ ^ (P + 4) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    have h1 : |lam - log 2| ≤ (6 * (pp : ℝ) + 2) / 2 ^ pp := herr
    have h2 : (n : ℝ) * |lam - log 2| ≤ 2 * a * ((6 * (pp : ℝ) + 2) / 2 ^ pp) :=
      mul_le_mul hn2a h1 (abs_nonneg _) (by positivity)
    refine h2.trans ?_
    have hθr : (2 : ℝ) ^ (P + 4) * (2 * a) * (6 * pp + 2) ≤ 2 ^ pp := by exact_mod_cast hθ
    rw [← mul_div_assoc, div_le_iff₀ h2pp, inv_pow]
    have hp4 : (0 : ℝ) < 2 ^ (P + 4) := by positivity
    rw [inv_mul_eq_div, le_div_iff₀ hp4]
    nlinarith
  have hra1 : ra ≤ b * 2 ^ pp := by
    have : (ra : ℝ) ≤ ((b * 2 ^ pp : ℕ) : ℝ) := by rw [hrr]; nlinarith
    exact_mod_cast this
  have hT := expTaylor_bd (ra := ra) (rb := b * 2 ^ pp) q (by positivity) hra1
  have hrcast : (ra : ℝ) / ((b * 2 ^ pp : ℕ) : ℝ) = r := hr.symm
  rw [hrcast] at hT
  refine ⟨r, hr0, hr1, ?_, ?_, hT.1, ?_⟩
  · rw [hsum]
  · rw [hsum] at *; exact hφ
  · have he1 : 1 ≤ exp r := Real.one_le_exp hr0
    have hq' : (2 : ℝ) ^ (P + 2) * (2 * q + 4) ≤ 2 ^ q := by exact_mod_cast hq
    have h2P : (0 : ℝ) < 2 ^ (P + 2) := by positivity
    have h5 : (2 * (q : ℝ) + 4) ≤ (2 : ℝ)⁻¹ ^ (P + 2) * 2 ^ q := by
      rw [inv_pow, inv_mul_eq_div, le_div_iff₀ h2P]; linarith
    have h6 : (2 : ℝ)⁻¹ ^ (P + 2) * 2 ^ q ≤ (2 : ℝ)⁻¹ ^ (P + 2) * (2 ^ q * exp r) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_mul_of_one_le_right (by positivity) he1
    have h7 : (1 - (2 : ℝ)⁻¹ ^ (P + 2)) * (2 ^ q * exp r) =
        2 ^ q * exp r - (2 : ℝ)⁻¹ ^ (P + 2) * (2 ^ q * exp r) := by ring
    have := hT.2
    rw [h7]
    linarith

theorem rat_pos {s g ε θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 16) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    (hs1 : s ≤ 1) (hs2 : 1 - ε ≤ s) (hg1 : 1 - θ ≤ g) (hg2 : g ≤ 1 + 2 * θ) :
    |s / g - 1| ≤ ε + 2 * θ := by
  have hg0 : 0 < g := by linarith
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hg0]
    nlinarith [mul_nonneg hε0 hθ0, mul_nonneg hθ0 hθ0]
  · rw [sub_le_iff_le_add, div_le_iff₀ hg0]
    nlinarith [mul_nonneg hε0 hθ0, mul_nonneg hθ0 hθ0]

theorem rat_neg {s g ε θ : ℝ} (hθ0 : 0 ≤ θ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    (hs1 : s ≤ 1) (hs2 : 1 - ε ≤ s) (hg1 : 1 - θ ≤ g) (hg2 : g ≤ 1 + 2 * θ) :
    |g / s - 1| ≤ 2 * ε + 3 * θ := by
  have hs0 : 0 < s := by linarith
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hs0]
    nlinarith [mul_nonneg hε0 hθ0, mul_nonneg hθ0 hθ0]
  · rw [sub_le_iff_le_add, div_le_iff₀ hs0]
    nlinarith [mul_nonneg hε0 hθ0, mul_nonneg hθ0 hθ0, mul_nonneg hε0 hε0]

theorem exp_small {φ θ : ℝ} (hφ : |φ| ≤ θ) (hθ : θ ≤ 1 / 16) :
    1 - θ ≤ exp φ ∧ exp φ ≤ 1 + 2 * θ := by
  have h1 := abs_le.1 hφ
  have a1 := Real.add_one_le_exp φ
  have a2 := Real.add_one_le_exp (-φ)
  have hmul : exp φ * exp (-φ) = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos φ
  have hq := Real.exp_pos (-φ)
  refine ⟨by linarith, ?_⟩
  nlinarith

theorem ceil_nat_bd (Nn D : ℕ) (hD : 0 < D) :
    (Nn : ℝ) / D ≤ ((Nn + D - 1) / D : ℕ) ∧ (((Nn + D - 1) / D : ℕ) : ℝ) < (Nn : ℝ) / D + 1 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 := Nat.lt_mul_div_succ (Nn + D - 1) hD
  have h2 := Nat.div_mul_le_self (Nn + D - 1) D
  set m := (Nn + D - 1) / D with hm
  have h3 : Nn ≤ D * m := by
    have : Nn + D - 1 < D * m + D := by rw [Nat.mul_add, mul_one] at h1; exact h1
    omega
  have h4 : m * D < Nn + D := by omega
  constructor
  · rw [div_le_iff₀ hD']
    have : (Nn : ℝ) ≤ D * m := by exact_mod_cast h3
    linarith
  · rw [div_add_one hD'.ne', lt_div_iff₀ hD']
    have : (m : ℝ) * D < Nn + D := by exact_mod_cast h4
    exact this


/-- **`exp` error, fine form.** For `u, v, b > 0`: `mulExpFx` is the ceiling of a value `V'` within
relative `2^{-P}` of `(u/v) exp(± a/b)`. -/
theorem mulExpFx_fine (P : ℕ) {u v a b : ℕ} (hu : 0 < u) (hv : 0 < v) (hb : 0 < b) (neg : Bool) :
    ∃ V' : ℝ, |V' - (u : ℝ) / v * exp ((if neg then -1 else 1) * ((a : ℝ) / b))| ≤
      (2 : ℝ)⁻¹ ^ P * ((u : ℝ) / v * exp ((if neg then -1 else 1) * ((a : ℝ) / b))) ∧
      V' ≤ (mulExpFx P u v a b neg : ℝ) ∧ (mulExpFx P u v a b neg : ℝ) < V' + 1 := by
  have hsz : expSz P u v a b = Nat.size P + Nat.size a + Nat.size b + Nat.size u + Nat.size v + 8 :=
    rfl
  set sz := expSz P u v a b with hszdef
  set q := expQ P u v a b with hqdef
  set pp := expPP P u v a b with hppdef
  have hq' : q = P + 4 + sz := rfl
  have hpp' : pp = (P + 4 + sz + sz) + 2 * Nat.size (P + 4 + sz + sz) + 16 := rfl
  have hθ : 2 ^ (P + 4) * (2 * a) * (6 * pp + 2) ≤ 2 ^ pp := by
    rw [hpp']
    exact theta_nat (Nat.lt_size_self a) (by omega)
  have hqn : 2 ^ (P + 2) * (2 * q + 4) ≤ 2 ^ q := by
    rw [hq']
    exact eps2_nat (Nat.lt_size_self P) (by omega)
  obtain ⟨r, hr0, hr1, hsum, hφ, hS1, hS2⟩ := exp_main (P := P) (a := a) (b := b) (pp := pp)
    (q := q) (l := ln2Fx pp) (n := a * 2 ^ pp / (b * ln2Fx pp))
    (ra := a * 2 ^ pp - a * 2 ^ pp / (b * ln2Fx pp) * ln2Fx pp * b) hb (by omega) hθ hqn rfl rfl rfl
  set l := ln2Fx pp with hl
  set n := a * 2 ^ pp / (b * l) with hn
  set ra := a * 2 ^ pp - n * l * b with hra
  set S := expTaylor ra (b * 2 ^ pp) q q with hS
  have hparts : expParts P u v a b = (n, S) := rfl
  set lam : ℝ := (l : ℝ) / 2 ^ pp with hlam
  set φ : ℝ := (n : ℝ) * (lam - log 2) with hφdef
  have hε2 : (2 : ℝ)⁻¹ ^ (P + 2) = (2 : ℝ)⁻¹ ^ P / 4 := by rw [pow_add]; norm_num; ring
  have hθ2 : (2 : ℝ)⁻¹ ^ (P + 4) = (2 : ℝ)⁻¹ ^ P / 16 := by rw [pow_add]; norm_num; ring
  have hη0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ P := by positivity
  have hη1 : (2 : ℝ)⁻¹ ^ P ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set η : ℝ := (2 : ℝ)⁻¹ ^ P with hη
  rw [hε2] at hS2
  rw [hθ2] at hφ
  have hg := exp_small hφ (by linarith)
  set g : ℝ := exp φ with hg_def
  have h2q : (0 : ℝ) < 2 ^ q := by positivity
  have hE : 0 < exp r := Real.exp_pos r
  have hSpos : (0 : ℝ) < S := by
    have : (0 : ℝ) < (1 - η / 4) * (2 ^ q * exp r) := by
      apply mul_pos (by linarith) (by positivity)
    linarith
  have hSnat : 0 < S := by exact_mod_cast hSpos
  set s : ℝ := (S : ℝ) / (2 ^ q * exp r) with hs
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; exact hS1
  have hs2 : 1 - η / 4 ≤ s := by rw [hs, le_div_iff₀ (by positivity)]; exact hS2
  have hSs : (S : ℝ) = s * (2 ^ q * exp r) := by rw [hs]; field_simp
  have hexp : exp ((a : ℝ) / b) = exp r * 2 ^ n * g := by
    rw [hsum, Real.exp_add]
    have : (n : ℝ) * lam = n * Real.log 2 + φ := by rw [hφdef]; ring
    rw [this, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    ring
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hgpos : 0 < g := by linarith [hg.1]
  have hθ16 : (2 : ℝ)⁻¹ ^ P / 16 ≤ 1 / 16 := by linarith
  cases neg
  · -- positive exponent
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    have hceil := ceil_nat_bd (u * 2 ^ n * S) (v * 2 ^ q) (by positivity)
    have hm : mulExpFx P u v a b false = (u * 2 ^ n * S + v * 2 ^ q - 1) / (v * 2 ^ q) := by
      unfold mulExpFx; rw [hparts]; rfl
    rw [hm]
    refine ⟨((u * 2 ^ n * S : ℕ) : ℝ) / ((v * 2 ^ q : ℕ) : ℝ), ?_, hceil.1, hceil.2⟩
    set X : ℝ := (u : ℝ) / v * exp ((a : ℝ) / b) with hX
    have hX0 : 0 < X := by rw [hX]; positivity
    have hV : ((u * 2 ^ n * S : ℕ) : ℝ) / ((v * 2 ^ q : ℕ) : ℝ) = X * (s / g) := by
      push_cast; rw [hX, hexp, hSs]; field_simp
    rw [hV]
    have hr := rat_pos (by positivity) (by linarith) (by linarith) (by linarith) hs1 hs2
      hg.1 hg.2
    have e : X * (s / g) - X = X * (s / g - 1) := by ring
    rw [e, abs_mul, abs_of_pos hX0]
    calc X * |s / g - 1| ≤ X * (η / 4 + 2 * (η / 16)) := mul_le_mul_of_nonneg_left hr hX0.le
      _ ≤ η * X := by nlinarith only [mul_pos hη0 hX0]
  · -- negative exponent
    simp only [↓reduceIte, neg_mul, one_mul, Real.exp_neg]
    have hceil := ceil_nat_bd (u * 2 ^ q) (v * S * 2 ^ n) (by positivity)
    have hm : mulExpFx P u v a b true = (u * 2 ^ q + v * S * 2 ^ n - 1) / (v * S * 2 ^ n) := by
      unfold mulExpFx; rw [hparts]; rfl
    rw [hm]
    refine ⟨((u * 2 ^ q : ℕ) : ℝ) / ((v * S * 2 ^ n : ℕ) : ℝ), ?_, hceil.1, hceil.2⟩
    set X : ℝ := (u : ℝ) / v * (exp ((a : ℝ) / b))⁻¹ with hX
    have hX0 : 0 < X := by rw [hX]; positivity
    have hV : ((u * 2 ^ q : ℕ) : ℝ) / ((v * S * 2 ^ n : ℕ) : ℝ) = X * (g / s) := by
      have hs0 : 0 < s := by linarith
      push_cast; rw [hX, hexp, hSs]; field_simp
    rw [hV]
    have hr := rat_neg (by positivity) (by linarith) (by linarith) hs1 hs2 hg.1 hg.2
    have e : X * (g / s) - X = X * (g / s - 1) := by ring
    rw [e, abs_mul, abs_of_pos hX0]
    calc X * |g / s - 1| ≤ X * (2 * (η / 4) + 3 * (η / 16)) :=
          mul_le_mul_of_nonneg_left hr hX0.le
      _ ≤ η * X := by nlinarith only [mul_pos hη0 hX0]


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
