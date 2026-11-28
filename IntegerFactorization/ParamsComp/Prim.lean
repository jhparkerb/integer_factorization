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

theorem natdiv_bd (m n : ℕ) (hn : 0 < n) :
    ((m / n : ℕ) : ℝ) ≤ (m : ℝ) / n ∧ (m : ℝ) / n < ((m / n : ℕ) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, ?_⟩
  have h := Nat.lt_mul_div_succ m hn
  have h' : (m : ℝ) < n * (((m / n : ℕ) : ℝ) + 1) := by exact_mod_cast h
  rw [div_lt_iff₀ (by exact_mod_cast hn)]; linarith

theorem atanhTerm_bd {a b : ℕ} (p : ℕ) (hb : 0 < b) (ha : 3 * a ≤ b) (i : ℕ) :
    0 ≤ 2 ^ p * ((a : ℝ) / b) ^ (2 * i + 1) - atanhTerm a b p i ∧
      2 ^ p * ((a : ℝ) / b) ^ (2 * i + 1) - atanhTerm a b p i < 9 / 8 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hz0 : (0 : ℝ) ≤ (a : ℝ) / b := by positivity
  have hz1 : (a : ℝ) / b ≤ 1 / 3 := by
    rw [div_le_iff₀ hb']
    have : (3 * a : ℝ) ≤ b := by exact_mod_cast ha
    linarith
  have hz2 : ((a : ℝ) / b) ^ 2 ≤ 1 / 9 := by nlinarith
  induction i with
  | zero =>
    have := natdiv_bd (2 ^ p * a) b hb
    have e : ((2 ^ p * a : ℕ) : ℝ) / b = 2 ^ p * ((a : ℝ) / b) ^ (2 * 0 + 1) := by
      push_cast; ring
    rw [e] at this
    simp only [atanhTerm]
    constructor <;> push_cast at this ⊢ <;> linarith [this.1, this.2]
  | succ i ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have := natdiv_bd (atanhTerm a b p i * a ^ 2) (b ^ 2) (by positivity)
    have e : ((atanhTerm a b p i * a ^ 2 : ℕ) : ℝ) / ((b ^ 2 : ℕ) : ℝ) =
        atanhTerm a b p i * ((a : ℝ) / b) ^ 2 := by push_cast; ring
    rw [e] at this
    have ex : (2 : ℝ) ^ p * ((a : ℝ) / b) ^ (2 * (i + 1) + 1) =
        (2 ^ p * ((a : ℝ) / b) ^ (2 * i + 1)) * ((a : ℝ) / b) ^ 2 := by ring
    have hz2' : (0 : ℝ) ≤ ((a : ℝ) / b) ^ 2 := by positivity
    set z2 := ((a : ℝ) / b) ^ 2
    set x := (2 : ℝ) ^ p * ((a : ℝ) / b) ^ (2 * i + 1)
    set t : ℝ := (atanhTerm a b p i : ℝ)
    have hnext : ((atanhTerm a b p (i + 1) : ℕ) : ℝ) =
        (((atanhTerm a b p i * a ^ 2) / b ^ 2 : ℕ) : ℝ) := rfl
    rw [ex, hnext]
    have m1 : z2 * (x - t) ≥ 0 := mul_nonneg hz2' ih1
    have m2 : z2 * (x - t) ≤ 1 / 9 * (x - t) := mul_le_mul_of_nonneg_right hz2 ih1
    push_cast at this
    constructor <;> nlinarith [this.1, this.2]

theorem atanhFx_sum_bd {a b : ℕ} (p T : ℕ) (hb : 0 < b) (ha : 3 * a ≤ b) :
    (atanhFx a b p T : ℝ) ≤ ∑ i ∈ Finset.range T,
      2 ^ p * ((a : ℝ) / b) ^ (2 * i + 1) / (2 * i + 1) ∧
    ∑ i ∈ Finset.range T, 2 ^ p * ((a : ℝ) / b) ^ (2 * i + 1) / (2 * i + 1) - 17 / 8 * T ≤
      (atanhFx a b p T : ℝ) := by
  unfold atanhFx
  push_cast
  have key : ∀ i ∈ Finset.range T,
      0 ≤ 2 ^ p * ((a : ℝ) / b) ^ (2 * i + 1) / (2 * i + 1)
        - ((atanhTerm a b p i / (2 * i + 1) : ℕ) : ℝ) ∧
      2 ^ p * ((a : ℝ) / b) ^ (2 * i + 1) / (2 * i + 1)
        - ((atanhTerm a b p i / (2 * i + 1) : ℕ) : ℝ)
        ≤ 17 / 8 := by
    intro i _
    obtain ⟨h1, h2⟩ := atanhTerm_bd (a := a) p hb ha i
    have hd := natdiv_bd (atanhTerm a b p i) (2 * i + 1) (by omega)
    have hpos : (0 : ℝ) < 2 * i + 1 := by positivity
    have hpos1 : (1 : ℝ) ≤ 2 * i + 1 := by
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    push_cast at hd
    set x := (2 : ℝ) ^ p * ((a : ℝ) / b) ^ (2 * i + 1)
    set t : ℝ := (atanhTerm a b p i : ℝ)
    have e1 : x / (2 * i + 1) - t / (2 * i + 1) = (x - t) / (2 * i + 1) := by ring
    have e2 : (x - t) / (2 * i + 1) ≤ x - t := div_le_self h1 hpos1
    have e3 : 0 ≤ (x - t) / (2 * i + 1) := by positivity
    have e4 : x / (2 * i + 1) - t / (2 * i + 1) = (x - t) / (2 * i + 1) := e1
    have hxt : t / (2 * i + 1) ≤ x / (2 * i + 1) := by
      apply div_le_div_of_nonneg_right _ hpos.le; linarith
    constructor
    · linarith [hd.1]
    · linarith [hd.2]
  have hsum := Finset.sum_sub_distrib (s := Finset.range T)
    (f := fun i => 2 ^ p * ((a : ℝ) / b) ^ (2 * i + 1) / (2 * i + 1))
    (g := fun i => ((atanhTerm a b p i / (2 * i + 1) : ℕ) : ℝ))
  have h0 : 0 ≤ ∑ i ∈ Finset.range T, (2 ^ p * ((a : ℝ) / b) ^ (2 * i + 1) / (2 * i + 1) -
      ((atanhTerm a b p i / (2 * i + 1) : ℕ) : ℝ)) :=
    Finset.sum_nonneg fun i hi => (key i hi).1
  have h1 : ∑ i ∈ Finset.range T, (2 ^ p * ((a : ℝ) / b) ^ (2 * i + 1) / (2 * i + 1) -
      ((atanhTerm a b p i / (2 * i + 1) : ℕ) : ℝ)) ≤ ∑ _i ∈ Finset.range T, (17 / 8 : ℝ) :=
    Finset.sum_le_sum fun i hi => (key i hi).2
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  constructor <;> linarith

theorem atanh_series {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) * z ^ (2 * k + 1))
      ((log (1 + z) - log (1 - z)) / 2) := by
  have h := (Real.hasSum_log_sub_log_of_abs_lt_one (x := z) (by rw [abs_of_nonneg hz0]; exact hz1))
  have h2 := h.div_const 2
  convert h2 using 1
  funext k; ring

theorem atanh_tail {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 3) (T : ℕ) :
    (log (1 + z) - log (1 - z)) / 2 -
      ∑ i ∈ Finset.range T, 1 / (2 * (i : ℝ) + 1) * z ^ (2 * i + 1)
        ≤ z ^ (2 * T + 1) * (9 / 8) := by
  have hs := atanh_series hz0 (by linarith)
  have hsh := (hasSum_nat_add_iff' T).2 hs
  have hgeo : HasSum (fun n : ℕ => z ^ (2 * T + 1) * (z ^ 2) ^ n)
      (z ^ (2 * T + 1) * (1 - z ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _
  have hle := hasSum_le (f := fun n : ℕ => 1 / (2 * ((n + T : ℕ) : ℝ) + 1) * z ^ (2 * (n + T) + 1))
    (g := fun n : ℕ => z ^ (2 * T + 1) * (z ^ 2) ^ n) (fun n => ?_) hsh hgeo
  · have : z ^ (2 * T + 1) * (1 - z ^ 2)⁻¹ ≤ z ^ (2 * T + 1) * (9 / 8) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [inv_le_comm₀ (by nlinarith) (by norm_num)]
      nlinarith
    linarith
  · have h1 : 1 / (2 * ((n + T : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ ((n + T : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have e : z ^ (2 * (n + T) + 1) = z ^ (2 * T + 1) * (z ^ 2) ^ n := by ring
    rw [e]
    calc 1 / (2 * ((n + T : ℕ) : ℝ) + 1) * (z ^ (2 * T + 1) * (z ^ 2) ^ n)
        ≤ 1 * (z ^ (2 * T + 1) * (z ^ 2) ^ n) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := one_mul _

/-- **`atanh` error.** For `3a ≤ b` and `p ≤ T`:
`|atanhFx / 2^p − ½ ln((b+a)/(b−a))| ≤ (3T+1)/2^p`. -/
theorem atanhFx_err {a b p T : ℕ} (hb : 0 < b) (ha : 3 * a ≤ b) (hT : p ≤ T) :
    |(atanhFx a b p T : ℝ) / 2 ^ p - log (((b : ℝ) + a) / ((b : ℝ) - a)) / 2| ≤
      (3 * T + 1) / 2 ^ p := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h3a : (3 * a : ℝ) ≤ b := by exact_mod_cast ha
  have hz0 : (0 : ℝ) ≤ (a : ℝ) / b := by positivity
  have hz1 : (a : ℝ) / b ≤ 1 / 3 := by rw [div_le_iff₀ hb']; linarith
  set z : ℝ := (a : ℝ) / b with hz
  have hlog : log (((b : ℝ) + a) / ((b : ℝ) - a)) / 2 = (log (1 + z) - log (1 - z)) / 2 := by
    have hba : (0 : ℝ) < (b : ℝ) - a := by
      have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      linarith
    have e : ((b : ℝ) + a) / ((b : ℝ) - a) = (1 + z) / (1 - z) := by
      rw [hz]; field_simp
    rw [e, Real.log_div (by linarith) (by linarith)]
  rw [hlog]
  obtain ⟨hs1, hs2⟩ := atanhFx_sum_bd (a := a) p T hb ha
  have htail := atanh_tail hz0 hz1 T
  have hsum : ∑ i ∈ Finset.range T, 1 / (2 * (i : ℝ) + 1) * z ^ (2 * i + 1) ≤
      (log (1 + z) - log (1 - z)) / 2 := by
    apply sum_le_hasSum (Finset.range T) (fun i _ => by positivity) (atanh_series hz0 (by linarith))
  have e : ∀ i : ℕ, (2 : ℝ) ^ p * z ^ (2 * i + 1) / (2 * i + 1) =
      2 ^ p * (1 / (2 * (i : ℝ) + 1) * z ^ (2 * i + 1)) := fun i => by ring
  have hGeq : ∑ i ∈ Finset.range T, (2 : ℝ) ^ p * ((a : ℝ) / b) ^ (2 * i + 1) / (2 * i + 1) =
      2 ^ p * ∑ i ∈ Finset.range T, 1 / (2 * (i : ℝ) + 1) * z ^ (2 * i + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => e i
  rw [hGeq] at hs1 hs2
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  -- tail ≤ 1 / 2^p
  have htl : (2 : ℝ) ^ p * (z ^ (2 * T + 1) * (9 / 8)) ≤ 1 := by
    have hzp : z ^ (2 * T + 1) ≤ (1 / 3) ^ (2 * T + 1) := pow_le_pow_left₀ hz0 hz1 _
    have hn : 9 * 2 ^ p ≤ 8 * 3 ^ (2 * T + 1) := by
      have h1 : 2 ^ p ≤ 3 ^ T :=
        (Nat.pow_le_pow_right (by norm_num) hT).trans (Nat.pow_le_pow_left (by norm_num) T)
      have h2 : 3 ^ T ≤ 3 ^ (2 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 3 ^ (2 * T + 1) = 3 * 3 ^ (2 * T) := by ring
      omega
    have hnr : (9 : ℝ) * 2 ^ p ≤ 8 * 3 ^ (2 * T + 1) := by exact_mod_cast hn
    have h3 : (0 : ℝ) < 3 ^ (2 * T + 1) := by positivity
    calc (2 : ℝ) ^ p * (z ^ (2 * T + 1) * (9 / 8))
        ≤ 2 ^ p * ((1 / 3) ^ (2 * T + 1) * (9 / 8)) := by gcongr
      _ = 9 * 2 ^ p / (8 * 3 ^ (2 * T + 1)) := by rw [one_div, inv_pow]; field_simp
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact hnr
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hM := mul_le_mul_of_nonneg_left htail h2p.le
  set G := ∑ i ∈ Finset.range T, 1 / (2 * (i : ℝ) + 1) * z ^ (2 * i + 1) with hG
  set Sg := (log (1 + z) - log (1 - z)) / 2 with hSg
  set A : ℝ := (atanhFx a b p T : ℝ) with hA
  have e : A / 2 ^ p - Sg = (A - 2 ^ p * Sg) / 2 ^ p := by field_simp
  rw [e, abs_div, abs_of_pos h2p, div_le_div_iff_of_pos_right h2p, abs_le]
  have hMG : 2 ^ p * G ≤ 2 ^ p * Sg := mul_le_mul_of_nonneg_left hsum h2p.le
  constructor <;> nlinarith



/-- `2^p ln 2 = 2^{p+1} atanh(1/3)`. -/
def ln2Fx (p : ℕ) : ℕ := 2 * atanhFx 1 3 p p

theorem ln2Fx_err (p : ℕ) : |(ln2Fx p : ℝ) / 2 ^ p - log 2| ≤ (6 * p + 2) / 2 ^ p := by
  have h := atanhFx_err (a := 1) (b := 3) (p := p) (T := p) (by norm_num) (by norm_num) le_rfl
  have e : (((3 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / (((3 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 2 := by norm_num
  rw [e] at h
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have e2 : (ln2Fx p : ℝ) / 2 ^ p - log 2 =
      2 * ((atanhFx 1 3 p p : ℝ) / 2 ^ p - log 2 / 2) := by
    unfold ln2Fx; push_cast; ring
  rw [e2, abs_mul, abs_two]
  have : (6 * p + 2 : ℝ) / 2 ^ p = 2 * ((3 * p + 1) / 2 ^ p) := by ring
  rw [this]
  linarith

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

theorem red_core {n d : ℝ} (hn : 0 < n) (hd : 0 < d) (h1 : n ≤ 2 * d) (h2 : d ≤ 2 * n) :
    0 < n + d ∧ 3 * |n - d| ≤ n + d ∧ n / d = ((n + d) + (n - d)) / ((n + d) - (n - d)) := by
  refine ⟨by linarith, ?_, ?_⟩
  · rcases abs_cases (n - d) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  · have : (n + d) - (n - d) = 2 * d := by ring
    rw [this, show (n + d) + (n - d) = 2 * n by ring]; field_simp

theorem size_bds {m : ℕ} (hm : 0 < m) : 2 ^ (Nat.size m - 1) ≤ m ∧ m < 2 ^ Nat.size m := by
  refine ⟨Nat.lt_size.1 (by have := Nat.size_pos.2 hm; omega), Nat.lt_size_self m⟩

/-- Range reduction facts. -/
theorem lnRed_spec {num den : ℕ} (hn : 0 < num) (hd : 0 < den) :
    0 < (lnRed num den).2.2 ∧ 3 * |(lnRed num den).2.1| ≤ (lnRed num den).2.2 ∧
    (num : ℝ) / den = (2 : ℝ) ^ (lnRed num den).1 *
      (((lnRed num den).2.2 + (lnRed num den).2.1 : ℤ) /
        (((lnRed num den).2.2 - (lnRed num den).2.1 : ℤ))) ∧
    |(lnRed num den).1| ≤ Nat.size num + Nat.size den := by
  obtain ⟨hn1, hn2⟩ := size_bds hn
  obtain ⟨hd1, hd2⟩ := size_bds hd
  have hsn := Nat.size_pos.2 hn
  have hsd := Nat.size_pos.2 hd
  unfold lnRed
  by_cases hk : 0 ≤ (Nat.size num : ℤ) - Nat.size den
  · simp only [hk, ↓reduceIte]
    set kn := ((Nat.size num : ℤ) - Nat.size den).toNat with hkn
    have hkn' : (kn : ℤ) = (Nat.size num : ℤ) - Nat.size den := Int.toNat_of_nonneg hk
    have hsz : Nat.size num = Nat.size den + kn := by omega
    have e1 : num < 2 * (den * 2 ^ kn) := by
      have : 2 ^ Nat.size den ≤ 2 * den := by
        have : 2 ^ Nat.size den = 2 * 2 ^ (Nat.size den - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega
      calc num < 2 ^ Nat.size num := hn2
        _ = 2 ^ Nat.size den * 2 ^ kn := by rw [hsz, pow_add]
        _ ≤ 2 * den * 2 ^ kn := Nat.mul_le_mul_right _ this
        _ = _ := by ring
    have e2 : den * 2 ^ kn < 2 * num := by
      calc den * 2 ^ kn < 2 ^ Nat.size den * 2 ^ kn :=
          Nat.mul_lt_mul_of_pos_right hd2 (by positivity)
        _ = 2 ^ Nat.size num := by rw [hsz, pow_add]
        _ = 2 * 2 ^ (Nat.size num - 1) := by rw [← pow_succ']; congr 1; omega
        _ ≤ 2 * num := by omega
    have hdd : (0 : ℝ) < (den : ℝ) * 2 ^ kn := by positivity
    obtain ⟨c1, c2, c3⟩ := red_core (n := (num : ℝ)) (d := (den : ℝ) * 2 ^ kn)
      (by exact_mod_cast hn) hdd (by exact_mod_cast e1.le) (by exact_mod_cast e2.le)
    have hkz : ((Nat.size num : ℤ) - Nat.size den) = (kn : ℤ) := hkn'.symm
    simp only [hkz, Int.toNat_natCast]
    refine ⟨by exact_mod_cast c1, by exact_mod_cast c2, ?_, ?_⟩
    · rw [zpow_natCast]; push_cast
      rw [← c3]; field_simp
    · rw [abs_of_nonneg (by positivity)]; omega
  · simp only [hk, ↓reduceIte]
    push Not at hk
    set kn := (-((Nat.size num : ℤ) - Nat.size den)).toNat with hkn
    have hkn' : (kn : ℤ) = Nat.size den - Nat.size num := by
      have := Int.toNat_of_nonneg (show 0 ≤ -((Nat.size num : ℤ) - Nat.size den) by omega)
      omega
    have hsz : Nat.size den = Nat.size num + kn := by omega
    have e1 : num * 2 ^ kn < 2 * den := by
      calc num * 2 ^ kn < 2 ^ Nat.size num * 2 ^ kn :=
          Nat.mul_lt_mul_of_pos_right hn2 (by positivity)
        _ = 2 ^ Nat.size den := by rw [hsz, pow_add]
        _ = 2 * 2 ^ (Nat.size den - 1) := by rw [← pow_succ']; congr 1; omega
        _ ≤ 2 * den := by omega
    have e2 : den < 2 * (num * 2 ^ kn) := by
      have : 2 ^ Nat.size num ≤ 2 * num := by
        have : 2 ^ Nat.size num = 2 * 2 ^ (Nat.size num - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega
      calc den < 2 ^ Nat.size den := hd2
        _ = 2 ^ Nat.size num * 2 ^ kn := by rw [hsz, pow_add]
        _ ≤ 2 * num * 2 ^ kn := Nat.mul_le_mul_right _ this
        _ = _ := by ring
    have hnn : (0 : ℝ) < (num : ℝ) * 2 ^ kn := by positivity
    obtain ⟨c1, c2, c3⟩ := red_core (n := (num : ℝ) * 2 ^ kn) (d := (den : ℝ))
      hnn (by exact_mod_cast hd) (by exact_mod_cast e1.le) (by exact_mod_cast e2.le)
    have hkz : (Nat.size num : ℤ) - Nat.size den = -(kn : ℤ) := by omega
    simp only [hkz]
    refine ⟨by exact_mod_cast c1, by exact_mod_cast c2, ?_, ?_⟩
    · rw [zpow_neg, zpow_natCast]; push_cast
      rw [← c3]; field_simp
    · rw [abs_neg, abs_of_nonneg (by positivity)]; omega

theorem lnFxRaw_err (p' : ℕ) {num den : ℕ} (hn : 0 < num) (hd : 0 < den) :
    |(lnFxRaw p' num den : ℝ) / 2 ^ p' - log ((num : ℝ) / den)| ≤
      ((Nat.size num + Nat.size den + 1) * (6 * p' + 2)) / 2 ^ p' := by
  obtain ⟨hB, hA, hq, hk⟩ := lnRed_spec hn hd
  set r := lnRed num den with hr
  obtain ⟨k, A, B⟩ := r
  simp only at hB hA hq hk
  have h2p : (0 : ℝ) < 2 ^ p' := by positivity
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hAr : 3 * |(A : ℝ)| ≤ B := by exact_mod_cast hA
  have hA1 := le_abs_self (A : ℝ)
  have hA2 := neg_le_abs (A : ℝ)
  have hAB : (0 : ℝ) < (B : ℝ) - A := by linarith
  have hAB' : (0 : ℝ) < (B : ℝ) + A := by linarith
  have hraw : lnFxRaw p' num den = k * ln2Fx p' +
      (if 0 ≤ A then 2 * (atanhFx A.toNat B.toNat p' p' : ℤ)
      else -2 * (atanhFx (-A).toNat B.toNat p' p' : ℤ)) := by
    unfold lnFxRaw; rw [← hr]
  have hlog : log ((num : ℝ) / den) =
      k * log 2 + log (((B : ℝ) + A) / ((B : ℝ) - A)) := by
    rw [show ((num : ℝ) / den) = _ from hq]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_zpow]
  have hk' : (|(k : ℝ)|) ≤ (Nat.size num + Nat.size den : ℕ) := by exact_mod_cast hk
  have h2 := ln2Fx_err p'
  have e6 : (0 : ℝ) ≤ (6 * p' + 2 : ℝ) / 2 ^ p' := by positivity
  have hmain : |(lnFxRaw p' num den : ℝ) / 2 ^ p' - (k * log 2 + log (((B : ℝ) + A) /
      ((B : ℝ) - A)))| ≤ ((Nat.size num + Nat.size den + 1) * (6 * p' + 2)) / 2 ^ p' := by
    have hk2 : |(k : ℝ)| * ((6 * p' + 2) / 2 ^ p') ≤
        (Nat.size num + Nat.size den : ℕ) * ((6 * p' + 2) / 2 ^ p') :=
      mul_le_mul_of_nonneg_right hk' e6
    have e1 : (lnFxRaw p' num den : ℝ) / 2 ^ p' - (k * log 2 + log (((B : ℝ) + A) / ((B : ℝ) - A)))
        = k * ((ln2Fx p' : ℝ) / 2 ^ p' - log 2) +
          (((lnFxRaw p' num den : ℝ) - k * ln2Fx p') / 2 ^ p' -
            log (((B : ℝ) + A) / ((B : ℝ) - A))) := by ring
    rw [e1]
    have hb1 : |(k : ℝ) * ((ln2Fx p' : ℝ) / 2 ^ p' - log 2)| ≤
        (Nat.size num + Nat.size den : ℕ) * ((6 * p' + 2) / 2 ^ p') := by
      rw [abs_mul]
      calc |(k : ℝ)| * |(ln2Fx p' : ℝ) / 2 ^ p' - log 2| ≤ |(k : ℝ)| * ((6 * p' + 2) / 2 ^ p') :=
            mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ ≤ _ := hk2
    have hb2 : |((lnFxRaw p' num den : ℝ) - k * ln2Fx p') / 2 ^ p' -
        log (((B : ℝ) + A) / ((B : ℝ) - A))| ≤ (6 * p' + 2) / 2 ^ p' := by
      have hBn : (B.toNat : ℝ) = B := by exact_mod_cast Int.toNat_of_nonneg hB.le
      have hb0 : 0 < B.toNat := by omega
      have hrw : (lnFxRaw p' num den : ℝ) - k * ln2Fx p' =
          (if 0 ≤ A then 2 * (atanhFx A.toNat B.toNat p' p' : ℝ)
          else -2 * (atanhFx (-A).toNat B.toNat p' p' : ℝ)) := by
        rw [hraw]; push_cast; split_ifs <;> push_cast <;> ring
      rw [hrw]
      by_cases hA0 : 0 ≤ A
      · simp only [hA0, ↓reduceIte]
        have hAn : (A.toNat : ℝ) = A := by exact_mod_cast Int.toNat_of_nonneg hA0
        have h3 : 3 * A.toNat ≤ B.toNat := by
          have : |A| = A := abs_of_nonneg hA0
          omega
        have := atanhFx_err (a := A.toNat) (b := B.toNat) (p := p') (T := p') hb0 h3 le_rfl
        rw [hAn, hBn] at this
        have e : (2 * (atanhFx A.toNat B.toNat p' p' : ℝ)) / 2 ^ p' -
            log (((B : ℝ) + A) / ((B : ℝ) - A)) =
            2 * ((atanhFx A.toNat B.toNat p' p' : ℝ) / 2 ^ p' -
              log (((B : ℝ) + A) / ((B : ℝ) - A)) / 2) := by ring
        rw [e, abs_mul, abs_two]
        have : (6 * p' + 2 : ℝ) / 2 ^ p' = 2 * ((3 * p' + 1) / 2 ^ p') := by ring
        rw [this]; linarith
      · simp only [hA0, ↓reduceIte]
        push Not at hA0
        have hAn : ((-A).toNat : ℝ) = -A := by
          have : ((-A).toNat : ℤ) = -A := Int.toNat_of_nonneg (by omega)
          have h2 : (((-A).toNat : ℕ) : ℝ) = ((-A : ℤ) : ℝ) := by exact_mod_cast this
          rw [h2]; push_cast; ring
        have h3 : 3 * (-A).toNat ≤ B.toNat := by
          have : |A| = -A := abs_of_neg hA0
          omega
        have hat := atanhFx_err (a := (-A).toNat) (b := B.toNat) (p := p') (T := p') hb0 h3 le_rfl
        rw [hAn, hBn] at hat
        have hl : log (((B : ℝ) + -A) / ((B : ℝ) - -A)) =
            - log (((B : ℝ) + A) / ((B : ℝ) - A)) := by
          rw [← Real.log_inv, inv_div]; congr 1; ring_nf
        rw [hl] at hat
        have e : (-2 * (atanhFx (-A).toNat B.toNat p' p' : ℝ)) / 2 ^ p' -
            log (((B : ℝ) + A) / ((B : ℝ) - A)) =
            -2 * ((atanhFx (-A).toNat B.toNat p' p' : ℝ) / 2 ^ p' -
              (- log (((B : ℝ) + A) / ((B : ℝ) - A))) / 2) := by ring
        rw [e, abs_mul]
        have hsc : (6 * p' + 2 : ℝ) / 2 ^ p' = |(-2 : ℝ)| * ((3 * p' + 1) / 2 ^ p') := by
          rw [abs_neg, abs_two]; ring
        rw [hsc]
        exact mul_le_mul_of_nonneg_left hat (abs_nonneg _)
    calc _ ≤ |(k : ℝ) * ((ln2Fx p' : ℝ) / 2 ^ p' - log 2)| +
          |((lnFxRaw p' num den : ℝ) - k * ln2Fx p') / 2 ^ p' -
            log (((B : ℝ) + A) / ((B : ℝ) - A))| := abs_add_le _ _
      _ ≤ (Nat.size num + Nat.size den : ℕ) * ((6 * p' + 2) / 2 ^ p') + (6 * p' + 2) / 2 ^ p' :=
          add_le_add hb1 hb2
      _ = _ := by push_cast; ring
  rw [hlog]; exact hmain

theorem guard_arith (s p : ℕ) :
    2 * (s + 1) * (6 * (p + (4 * (s + p) + 16)) + 2) ≤ 2 ^ (4 * (s + p) + 16) := by
  have h := Nat.lt_two_pow_self (n := s + p + 1)
  have h2 : (s + p + 1) ^ 2 ≤ (2 ^ (s + p + 1)) ^ 2 := Nat.pow_le_pow_left h.le 2
  have h3 : 2 * (s + 1) * (6 * (p + (4 * (s + p) + 16)) + 2) ≤ 256 * (s + p + 1) ^ 2 := by
    nlinarith [Nat.zero_le s, Nat.zero_le p, Nat.zero_le (s * p), Nat.zero_le (s * s),
      Nat.zero_le (p * p)]
  have h4 : 256 * (2 ^ (s + p + 1)) ^ 2 ≤ 2 ^ (4 * (s + p) + 16) := by
    have : 256 * (2 ^ (s + p + 1)) ^ 2 = 2 ^ (2 * (s + p) + 10) := by
      rw [← pow_mul]
      rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_add]; congr 1; ring
    rw [this]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc _ ≤ 256 * (s + p + 1) ^ 2 := h3
    _ ≤ 256 * (2 ^ (s + p + 1)) ^ 2 := Nat.mul_le_mul_left _ h2
    _ ≤ _ := h4

theorem lnA_err (p : ℕ) {num den : ℕ} (hn : 0 < num) (hd : 0 < den) :
    |(lnA p num den : ℝ) / 2 ^ p - log ((num : ℝ) / den)| ≤ (2 : ℝ)⁻¹ ^ p := by
  set s := Nat.size num + Nat.size den with hs
  set g := lnGuard p num den with hg
  have hg' : g = 4 * (s + p) + 16 := by rw [hg, hs]; unfold lnGuard; ring
  have hg1 : 1 ≤ g := by omega
  have hraw := lnFxRaw_err (p + g) hn hd
  have hgar := guard_arith s p
  rw [← hg'] at hgar
  have hgr : (2 * (s + 1) * (6 * (p + g) + 2) : ℝ) ≤ 2 ^ g := by exact_mod_cast hgar
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have h2g : (0 : ℝ) < 2 ^ g := by positivity
  -- rounding
  set R : ℤ := lnFxRaw (p + g) num den with hR
  have hm : lnA p num den = (R + 2 ^ (g - 1)) / 2 ^ g := rfl
  set m : ℤ := lnA p num den with hmdef
  have h2g' : (0 : ℤ) < 2 ^ g := by positivity
  have hmul := Int.emod_add_mul_ediv (R + 2 ^ (g - 1)) (2 ^ g)
  have hmod := Int.emod_nonneg (R + 2 ^ (g - 1)) h2g'.ne'
  have hmod2 := Int.emod_lt_of_pos (R + 2 ^ (g - 1)) h2g'
  rw [← hm] at hmul
  have hpow : (2 : ℝ) ^ g = 2 * 2 ^ (g - 1) := by
    rw [← pow_succ']; congr 1
  have hmr : ((R + 2 ^ (g - 1)) % 2 ^ g : ℤ) + (2 ^ g : ℝ) * m = R + 2 ^ (g - 1) := by
    exact_mod_cast hmul
  have hmo : (0 : ℝ) ≤ (((R + 2 ^ (g - 1)) % 2 ^ g : ℤ) : ℝ) := by exact_mod_cast hmod
  have hmo2 : (((R + 2 ^ (g - 1)) % 2 ^ g : ℤ) : ℝ) < 2 ^ g := by exact_mod_cast hmod2
  have hround : |(m : ℝ) - R / 2 ^ g| ≤ 1 / 2 := by
    have hlo : 2 ^ g * (m : ℝ) - R ≤ 2 ^ g / 2 := by linarith
    have hhi : -(2 ^ g / 2) ≤ 2 ^ g * (m : ℝ) - R := by linarith
    have e : (m : ℝ) - R / 2 ^ g = (2 ^ g * m - R) / 2 ^ g := by
      rw [eq_div_iff h2g.ne', sub_mul, div_mul_cancel₀ _ h2g.ne']; ring
    rw [e, abs_div, abs_of_pos h2g, div_le_iff₀ h2g]
    rw [abs_le]; constructor <;> linarith
  have e1 : (m : ℝ) / 2 ^ p - log ((num : ℝ) / den) =
      ((m : ℝ) - R / 2 ^ g) / 2 ^ p + ((R : ℝ) / 2 ^ (p + g) - log ((num : ℝ) / den)) := by
    rw [pow_add]; ring
  rw [e1]
  have hb1 : |((m : ℝ) - R / 2 ^ g) / 2 ^ p| ≤ 1 / 2 / 2 ^ p := by
    rw [abs_div, abs_of_pos h2p]; exact div_le_div_of_nonneg_right hround h2p.le
  have hb2 : (((s + 1 : ℕ) : ℝ) * (6 * ((p + g : ℕ) : ℝ) + 2)) / 2 ^ (p + g) ≤ 1 / 2 / 2 ^ p := by
    rw [pow_add, div_le_div_iff₀ (by positivity) h2p]
    have h := mul_le_mul_of_nonneg_right hgr h2p.le
    push_cast at h ⊢
    linarith
  have hraw' : |(R : ℝ) / 2 ^ (p + g) - log ((num : ℝ) / den)| ≤ 1 / 2 / 2 ^ p := by
    refine hraw.trans (le_trans (le_of_eq ?_) hb2)
    rw [hs]; push_cast; ring
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 1 / 2 / 2 ^ p + 1 / 2 / 2 ^ p := add_le_add hb1 hraw'
    _ = (2 : ℝ)⁻¹ ^ p := by rw [inv_pow]; field_simp; ring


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
