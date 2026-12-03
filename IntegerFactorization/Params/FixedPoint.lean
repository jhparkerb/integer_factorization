import IntegerFactorization.Params.Defs

/-!
# Fixed-point logarithms and exponentials (proof of Lemma 2.8, PDF pp. 12–13)

The values the algorithm computes for the quantities of Definition 2.7, as functions on integers
and rationals, with their error analysis.

* `atanhSum W a b n = ∑_{i<n} ⌊2^W a^{2i+1} / ((2i+1) b^{2i+1})⌋`, the truncated series
  `atanh z = ∑ z^{2i+1}/(2i+1)` at `z = a/b ≤ 1/3`, each term rounded down at precision `2^{−W}`
  (`atanhSum_err`).
* `lnFix W u v`: for `u ≥ v ≥ 1`, `2^W ln(u/v)` within `2(m+1)(W+1)` below, `m = ⌊log₂(u/v)⌋`:
  `ln(u/v) = m ln 2 + ln s`, `s = u/(2^m v) ∈ [1, 2)`, `ln s = 2 atanh((s−1)/(s+1))`,
  `ln 2 = 2 atanh(1/3)` (the paper's reduction, p. 12; `lnFix_err`).
* `roundDy P W R`: `R/2^W` rounded to the nearest multiple of `2^{−P}` (`roundDy_err`).
* `lnDy P x = ln̂ x ∈ 2^{−P}ℤ` with `|ln̂ x − ln x| ≤ 2^{−P}` (`lnDy_err`), and
  `halfLn2Dy P = κ̂₀` (`halfLn2Dy_err`).
* `expDy P t`: `eᵗ` to relative error `2^{−P}` (`expDy_err`), from the series at `|t|` with
  `⌈2|t|⌉ + W + 2` terms (`expSum_err`), its reciprocal for `t < 0`; the integer roundings
  `⌈a · expDy P t⌉`, `⌊a · expDy P t⌋` lie in the window `expWin P (ln a + t)` of
  Definition 2.7(2) (`ceil_mul_expDy_mem`, `floor_mul_expDy_mem`).
* `rootDy k A = ⌊(⌊A 2^{30k}⌋)^{1/k}⌋ / 2^{30}` (binary search on `k`-th powers): within
  `2^{−30} + δ` of `T ≥ 1` when `|A − Tᵏ| ≤ δ` (`rootDy_err`).
-/

namespace IntegerFactorization

namespace FixedPoint

open Real Finset

/-! ### The `atanh` series -/

/-- The term `⌊2^W a^{2i+1} / ((2i+1) b^{2i+1})⌋`. -/
def atanhTerm (W a b i : ℕ) : ℕ := 2 ^ W * a ^ (2 * i + 1) / ((2 * i + 1) * b ^ (2 * i + 1))

/-- The truncated series `∑_{i<n} ⌊2^W (a/b)^{2i+1}/(2i+1)⌋`. -/
def atanhSum (W a b n : ℕ) : ℕ := ∑ i ∈ range n, atanhTerm W a b i

/-- `atanh z = (ln(1+z) − ln(1−z))/2`, the value the series sums to. -/
noncomputable def atanhR (z : ℝ) : ℝ := (log (1 + z) - log (1 - z)) / 2

theorem hasSum_atanhR {z : ℝ} (h : |z| < 1) :
    HasSum (fun k : ℕ => z ^ (2 * k + 1) / (2 * k + 1)) (atanhR z) := by
  have := (hasSum_log_sub_log_of_abs_lt_one h).div_const 2
  unfold atanhR
  convert this using 2 with k
  field_simp

theorem atanhTerm_le (W a b i : ℕ) (hb : 0 < b) :
    (atanhTerm W a b i : ℝ) ≤ 2 ^ W * ((a / b : ℝ) ^ (2 * i + 1) / (2 * i + 1)) := by
  unfold atanhTerm
  refine (Nat.cast_div_le).trans (le_of_eq ?_)
  push_cast
  rw [div_pow]
  field_simp

theorem atanhTerm_gt (W a b i : ℕ) (hb : 0 < b) :
    2 ^ W * ((a / b : ℝ) ^ (2 * i + 1) / (2 * i + 1)) - 1 < (atanhTerm W a b i : ℝ) := by
  unfold atanhTerm
  set x := 2 ^ W * a ^ (2 * i + 1)
  set y := (2 * i + 1) * b ^ (2 * i + 1)
  have hy : 0 < y := by positivity
  have h1 := Nat.div_add_mod x y
  have h2 := Nat.mod_lt x hy
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have e : 2 ^ W * ((a / b : ℝ) ^ (2 * i + 1) / (2 * i + 1)) = (x : ℝ) / y := by
    simp only [x, y]; push_cast; rw [div_pow]; field_simp
  rw [e, sub_lt_iff_lt_add, div_lt_iff₀ hyR]
  have : (x : ℝ) = (y : ℝ) * (x / y : ℕ) + (x % y : ℕ) := by exact_mod_cast h1.symm
  have h3 : ((x % y : ℕ) : ℝ) < y := by exact_mod_cast h2
  nlinarith

/-- The tail of the `atanh` series after `n` terms, at `0 ≤ z ≤ 1/3`: at most `(9/8) z^{2n+1}`. -/
theorem atanhR_sub_sum_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 3) (n : ℕ) :
    0 ≤ atanhR z - ∑ k ∈ range n, z ^ (2 * k + 1) / (2 * k + 1) ∧
      atanhR z - ∑ k ∈ range n, z ^ (2 * k + 1) / (2 * k + 1) ≤ 9 / 8 * z ^ (2 * n + 1) := by
  have hz : |z| < 1 := by rw [abs_of_nonneg h0]; linarith
  have hs := hasSum_atanhR hz
  have e := hs.summable.sum_add_tsum_nat_add n
  rw [hs.tsum_eq] at e
  have hT : atanhR z - ∑ k ∈ range n, z ^ (2 * k + 1) / (2 * k + 1) =
      ∑' k, z ^ (2 * (k + n) + 1) / (2 * (k + n) + 1) := by
    rw [← e]; push_cast; ring
  rw [hT]
  have hsum : Summable fun k : ℕ => z ^ (2 * (k + n) + 1) / (2 * ((k + n : ℕ) : ℝ) + 1) :=
    (summable_nat_add_iff n).2 hs.summable
  have hg : HasSum (fun k : ℕ => z ^ (2 * n + 1) * (z ^ 2) ^ k) (z ^ (2 * n + 1) * (1 - z ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _
  have hle : ∀ k : ℕ, z ^ (2 * (k + n) + 1) / (2 * ((k + n : ℕ) : ℝ) + 1) ≤
      z ^ (2 * n + 1) * (z ^ 2) ^ k := by
    intro k
    have e2 : z ^ (2 * (k + n) + 1) = z ^ (2 * n + 1) * (z ^ 2) ^ k := by
      rw [← pow_mul]; ring_nf
    rw [e2]
    exact div_le_self (by positivity) (by have : (0 : ℝ) ≤ ((k + n : ℕ) : ℝ) := by positivity
                                          linarith)
  constructor
  · exact tsum_nonneg fun k => by positivity
  · push_cast at hsum hle ⊢
    refine (hasSum_le hle (Summable.hasSum hsum) hg).trans ?_
    have hz2 : z ^ 2 ≤ 1 / 9 := by nlinarith
    have : (1 - z ^ 2)⁻¹ ≤ 9 / 8 := by
      rw [inv_le_comm₀ (by nlinarith) (by norm_num)]; linarith
    calc z ^ (2 * n + 1) * (1 - z ^ 2)⁻¹ ≤ z ^ (2 * n + 1) * (9 / 8) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring

/-- **The `atanh` series in fixed point**: for `0 ≤ a`, `3a ≤ b`, `0 < b`, `W` terms at precision
`2^{−W}` give `2^W atanh(a/b)` within `W + 1` below. -/
theorem atanhSum_err {W a b : ℕ} (hb : 0 < b) (hab : 3 * a ≤ b) :
    (atanhSum W a b W : ℝ) ≤ 2 ^ W * atanhR (a / b) ∧
      2 ^ W * atanhR (a / b) ≤ atanhSum W a b W + (W + 1) := by
  set z : ℝ := a / b with hz
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 / 3 := by
    rw [hz, div_le_iff₀ hbR]; have : (3 * a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  obtain ⟨t0, t1⟩ := atanhR_sub_sum_le hz0 hz1 W
  set S := ∑ k ∈ range W, z ^ (2 * k + 1) / (2 * k + 1)
  have hsum : (atanhSum W a b W : ℝ) = ∑ i ∈ range W, (atanhTerm W a b i : ℝ) := by
    unfold atanhSum; push_cast; rfl
  have hup : (atanhSum W a b W : ℝ) ≤ 2 ^ W * S := by
    rw [hsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => atanhTerm_le W a b i hb
  have hlo : 2 ^ W * S - W ≤ (atanhSum W a b W : ℝ) := by
    rw [hsum, Finset.mul_sum]
    have := Finset.sum_le_sum (s := range W) fun i _ => (atanhTerm_gt W a b i hb).le
    simp only [Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
      at this
    linarith
  have htail : 2 ^ W * (9 / 8 * z ^ (2 * W + 1)) ≤ 1 := by
    have h3 : z ^ (2 * W + 1) ≤ (1 / 3) ^ (2 * W + 1) := pow_le_pow_left₀ hz0 hz1 _
    have h4 : (2 : ℝ) ^ W * (1 / 3) ^ (2 * W + 1) ≤ 1 / 3 := by
      rw [pow_succ, pow_mul, ← mul_assoc, ← mul_pow]
      have : (2 : ℝ) * (1 / 3) ^ 2 ≤ 1 := by norm_num
      have h5 : ((2 : ℝ) * (1 / 3) ^ 2) ^ W ≤ 1 := pow_le_one₀ (by positivity) this
      nlinarith
    have : (2 : ℝ) ^ W * z ^ (2 * W + 1) ≤ 1 / 3 :=
      (mul_le_mul_of_nonneg_left h3 (by positivity)).trans h4
    nlinarith
  constructor
  · have : 2 ^ W * S ≤ 2 ^ W * atanhR z := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · have : 2 ^ W * atanhR z ≤ 2 ^ W * S + 2 ^ W * (9 / 8 * z ^ (2 * W + 1)) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

/-! ### `ln` of a rational `u/v ≥ 1` -/

/-- `m = ⌊log₂(u/v)⌋`: `2^m v ≤ u < 2^{m+1} v` for `u ≥ v ≥ 1` (`log2Floor_spec`). -/
def log2Floor (u v : ℕ) : ℕ := Nat.log 2 (u / v)

theorem log2Floor_spec {u v : ℕ} (hv : 1 ≤ v) (hvu : v ≤ u) :
    2 ^ log2Floor u v * v ≤ u ∧ u < 2 ^ (log2Floor u v + 1) * v := by
  have hq : u / v ≠ 0 := (Nat.div_pos hvu (by omega)).ne'
  have h1 := Nat.pow_log_le_self 2 hq
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (u / v)
  have h3 := Nat.div_mul_le_self u v
  have h4 := Nat.lt_div_mul_add (a := u) (show 0 < v by omega)
  unfold log2Floor
  constructor
  · exact (Nat.mul_le_mul_right v h1).trans h3
  · calc u < u / v * v + v := h4
      _ = (u / v + 1) * v := by ring
      _ ≤ 2 ^ (Nat.log 2 (u / v) + 1) * v := Nat.mul_le_mul_right v h2

/-- `2^W ln(u/v)` in fixed point, `u ≥ v ≥ 1`: with `m = ⌊log₂(u/v)⌋`,
`ln(u/v) = m · 2 atanh(1/3) + 2 atanh((u − 2^m v)/(u + 2^m v))` (`ln 2 = 2 atanh(1/3)`). -/
def lnFix (W u v : ℕ) : ℕ :=
  2 * log2Floor u v * atanhSum W 1 3 W +
    2 * atanhSum W (u - 2 ^ log2Floor u v * v) (u + 2 ^ log2Floor u v * v) W

theorem atanhR_third : atanhR (1 / 3) = log 2 / 2 := by
  unfold atanhR
  rw [← log_div (by norm_num) (by norm_num)]
  norm_num

theorem two_atanhR_split {u v m : ℕ} (hv : 1 ≤ v) (hm : 2 ^ m * v ≤ u) :
    2 * atanhR (((u - 2 ^ m * v : ℕ) : ℝ) / ((u + 2 ^ m * v : ℕ) : ℝ)) =
      log (u / v) - m * log 2 := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hp : (0 : ℝ) < 2 ^ m * v := by positivity
  have huR : (2 : ℝ) ^ m * v ≤ u := by exact_mod_cast hm
  have hb : (0 : ℝ) < u + 2 ^ m * v := by linarith
  unfold atanhR
  rw [Nat.cast_sub hm]
  push_cast
  have e1 : 1 + ((u : ℝ) - 2 ^ m * v) / (u + 2 ^ m * v) = 2 * u / (u + 2 ^ m * v) := by
    field_simp; ring
  have e2 : 1 - ((u : ℝ) - 2 ^ m * v) / (u + 2 ^ m * v) = 2 * (2 ^ m * v) / (u + 2 ^ m * v) := by
    field_simp; ring
  have hu : (0 : ℝ) < u := by linarith
  rw [e1, e2, show ∀ X : ℝ, 2 * (X / 2) = X from fun X => by ring]
  rw [← log_div (by positivity) (by positivity)]
  have e3 : 2 * (u : ℝ) / (u + 2 ^ m * v) / (2 * (2 ^ m * v) / (u + 2 ^ m * v)) =
      u / v / 2 ^ m := by field_simp
  rw [e3, log_div (by positivity) (by positivity), log_pow]

/-- **`ln(u/v)` in fixed point** (proof of Lemma 2.8, PDF p. 12): for `u ≥ v ≥ 1`,
`lnFix W u v ≤ 2^W ln(u/v) ≤ lnFix W u v + 2(m+1)(W+1)`, `m = ⌊log₂(u/v)⌋`. -/
theorem lnFix_err {W u v : ℕ} (hv : 1 ≤ v) (hvu : v ≤ u) :
    (lnFix W u v : ℝ) ≤ 2 ^ W * log (u / v) ∧
      2 ^ W * log (u / v) ≤ lnFix W u v + 2 * (log2Floor u v + 1) * (W + 1) := by
  obtain ⟨hm1, hm2⟩ := log2Floor_spec hv hvu
  unfold lnFix
  generalize log2Floor u v = m at hm1 hm2 ⊢
  have hb : 0 < u + 2 ^ m * v := by positivity
  have hab : 3 * (u - 2 ^ m * v) ≤ u + 2 ^ m * v := by
    have : u < 2 * (2 ^ m * v) := by rw [pow_succ] at hm2; linarith
    omega
  obtain ⟨a1, a2⟩ := atanhSum_err (W := W) (by norm_num : 0 < 3) (by norm_num : 3 * 1 ≤ 3)
  obtain ⟨b1, b2⟩ := atanhSum_err (W := W) hb hab
  have hs := two_atanhR_split hv hm1
  push_cast at a1 a2 b1 b2 hs ⊢
  rw [atanhR_third] at a1 a2
  set A := atanhR (((u - 2 ^ m * v : ℕ) : ℝ) / ((u : ℝ) + 2 ^ m * v))
  have e : 2 ^ W * log (u / v) = 2 * m * (2 ^ W * (log 2 / 2)) + 2 * (2 ^ W * A) := by
    have : log (u / v) = m * log 2 + 2 * A := by rw [hs]; ring
    rw [this]; ring
  have hm0 : (0 : ℝ) ≤ m := by positivity
  rw [e]
  constructor
  · have := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ 2 * m)
    linarith
  · have := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℝ) ≤ 2 * m)
    nlinarith

/-! ### Rounding to the nearest multiple of `2^{−P}` -/

/-- The nearest multiple of `2^{−P}` to `R / 2^W` (`W > P`):
`⌊(R + 2^{W−P−1}) / 2^{W−P}⌋ / 2^P`. -/
def roundDy (P W : ℕ) (R : ℤ) : ℚ := ((R + 2 ^ (W - P - 1)) / 2 ^ (W - P) : ℤ) / 2 ^ P

theorem roundDy_dyadic (P W : ℕ) (R : ℤ) : IsDyadic P (roundDy P W R) := by
  unfold IsDyadic roundDy
  rw [div_mul_cancel₀ _ (by positivity)]
  exact Rat.den_intCast _

theorem roundDy_err {P W : ℕ} (h : P < W) (R : ℤ) :
    |(roundDy P W R : ℝ) - R / 2 ^ W| ≤ 2⁻¹ ^ (P + 1) := by
  set D : ℤ := 2 ^ (W - P) with hD
  set q : ℤ := (R + 2 ^ (W - P - 1)) / D
  have hD0 : 0 < D := by positivity
  have hDh : D = 2 * 2 ^ (W - P - 1) := by
    rw [hD, ← pow_succ']; congr 1; omega
  have h1 := Int.ediv_mul_le (R + 2 ^ (W - P - 1)) hD0.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (R + 2 ^ (W - P - 1)) hD0
  have hq1 : (q * D : ℝ) ≤ R + 2 ^ (W - P - 1) := by exact_mod_cast h1
  have hq2 : (R : ℝ) + 2 ^ (W - P - 1) < (q + 1) * D := by exact_mod_cast h2
  have hDR : (D : ℝ) = 2 * 2 ^ (W - P - 1) := by exact_mod_cast hDh
  have hW : (2 : ℝ) ^ W = 2 ^ P * D := by
    rw [hD]; push_cast; rw [← pow_add]; congr 1; omega
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hDp : (0 : ℝ) < D := by exact_mod_cast hD0
  unfold roundDy
  push_cast
  rw [hW]
  have e : (q : ℝ) / 2 ^ P - R / (2 ^ P * D) = (q * D - R) / (2 ^ P * D) := by
    field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hP hDp), div_le_iff₀ (mul_pos hP hDp), abs_le]
  have e2 : (2 : ℝ)⁻¹ ^ (P + 1) * (2 ^ P * D) = 2 ^ (W - P - 1) := by
    rw [hDR, pow_succ, inv_pow]; field_simp
  rw [e2]
  constructor <;> nlinarith

/-! ### `ln̂`: `ln x` rounded to `2^{−P}ℤ` -/

/-- `4(y+1)(2y+11) ≤ 2^{y+10}`. -/
theorem four_mul_le_two_pow (y : ℕ) : 4 * (y + 1) * (2 * y + 11) ≤ 2 ^ (y + 10) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · norm_num
  · induction y, hy using Nat.le_induction with
    | base => norm_num
    | succ y hy ih =>
      rw [pow_succ]
      nlinarith

/-- The working precision `2P + ⌊log₂ x⌋ + 10` of `ln̂` at precision `P`. -/
def lnPrec (P u v : ℕ) : ℕ := 2 * P + log2Floor u v + 10

/-- `ln̂ x ∈ 2^{−P}ℤ` for a rational `x ≥ 1` (`0` below `1`): `ln x` to error `2^{−P−1}` in fixed
point (`lnFix` at precision `lnPrec`), rounded to the nearest multiple of `2^{−P}`
(Definition 2.7(1), PDF p. 11). -/
def lnDy (P : ℕ) (x : ℚ) : ℚ :=
  if 1 ≤ x then
    roundDy P (lnPrec P x.num.toNat x.den) (lnFix (lnPrec P x.num.toNat x.den) x.num.toNat x.den)
  else 0

theorem lnDy_dyadic (P : ℕ) (x : ℚ) : IsDyadic P (lnDy P x) := by
  unfold lnDy; split
  · exact roundDy_dyadic _ _ _
  · simp [IsDyadic]

/-- `lnFix` at the working precision `lnPrec P`: `|lnFix / 2^W − ln(u/v)| ≤ 2^{−P−1}`. -/
theorem lnFix_prec_err (P : ℕ) {u v : ℕ} (hv : 1 ≤ v) (hvu : v ≤ u) :
    |(lnFix (lnPrec P u v) u v : ℝ) / 2 ^ lnPrec P u v - log (u / v)| ≤ 2⁻¹ ^ (P + 1) := by
  set W := lnPrec P u v with hW
  set m := log2Floor u v with hm
  obtain ⟨l1, l2⟩ := lnFix_err (W := W) hv hvu
  have hWp : (0 : ℝ) < 2 ^ W := by positivity
  have hWe : W = 2 * P + m + 10 := by simp only [hW, hm, lnPrec]
  have key : 2 * ((m : ℝ) + 1) * (W + 1) * 2 ^ (P + 1) ≤ 2 ^ W := by
    have h := four_mul_le_two_pow (P + m)
    have h2 : 4 * (m + 1) * (W + 1) ≤ 4 * (P + m + 1) * (2 * (P + m) + 11) := by
      rw [hWe]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    have h3 : 2 ^ W = 2 ^ (P + 1) * 2 ^ (P + m + 9) := by
      rw [← pow_add]; congr 1; omega
    have h4 : 2 ^ (P + m + 10) = 2 * 2 ^ (P + m + 9) := by rw [pow_succ]; ring
    have h5 := Nat.two_pow_pos (P + 1)
    have : 2 * (m + 1) * (W + 1) * 2 ^ (P + 1) ≤ 2 ^ W := by
      rw [h3]; nlinarith
    exact_mod_cast this
  have hb : 2 ^ W * log (u / v) - lnFix W u v ≤ 2⁻¹ ^ (P + 1) * 2 ^ W := by
    have : 2 * ((m : ℝ) + 1) * (W + 1) ≤ 2⁻¹ ^ (P + 1) * 2 ^ W := by
      rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; exact key
    rw [← hm] at l2
    linarith
  have h1 : (lnFix W u v : ℝ) / 2 ^ W ≤ log (u / v) := by
    rw [div_le_iff₀ hWp]; linarith
  have h2 : log (u / v) - 2⁻¹ ^ (P + 1) ≤ (lnFix W u v : ℝ) / 2 ^ W := by
    rw [le_div_iff₀ hWp, sub_mul]; linarith
  rw [abs_le]; constructor <;> linarith

/-- **`ln̂`** (Definition 2.7(1)): `|ln̂ x − ln x| ≤ 2^{−P}` for `x ≥ 1`. -/
theorem lnDy_err (P : ℕ) {x : ℚ} (hx : 1 ≤ x) : |(lnDy P x : ℝ) - log x| ≤ 2⁻¹ ^ P := by
  have hn : 0 < x.num := Rat.num_pos.2 (by linarith)
  set u := x.num.toNat with hu
  set v := x.den with hvdef
  have huZ : (u : ℤ) = x.num := Int.toNat_of_nonneg hn.le
  have hv : 1 ≤ v := x.den_pos
  have hxR : (x : ℝ) = u / v := by
    rw [Rat.cast_def]; congr 1; exact_mod_cast huZ.symm
  have hvu : v ≤ u := by
    have h1 : (1 : ℝ) ≤ u / v := by rw [← hxR]; exact_mod_cast hx
    have hvR : (0 : ℝ) < v := by exact_mod_cast hv
    rw [le_div_iff₀ hvR, one_mul] at h1
    exact_mod_cast h1
  set W := lnPrec P u v with hW
  have hd := lnFix_prec_err P hv hvu
  rw [← hW] at hd
  have r := roundDy_err (P := P) (W := W) (by simp only [hW, lnPrec]; omega) (lnFix W u v : ℤ)
  have e : lnDy P x = roundDy P W (lnFix W u v : ℤ) := by
    unfold lnDy; rw [if_pos hx]
  rw [e, hxR]
  push_cast at r
  calc |(roundDy P W (lnFix W u v : ℤ) : ℝ) - log (u / v)|
      ≤ |(roundDy P W (lnFix W u v : ℤ) : ℝ) - (lnFix W u v : ℝ) / 2 ^ W| +
          |(lnFix W u v : ℝ) / 2 ^ W - log (u / v)| := abs_sub_le _ _ _
    _ ≤ 2⁻¹ ^ (P + 1) + 2⁻¹ ^ (P + 1) := add_le_add r hd
    _ = 2⁻¹ ^ P := by rw [pow_succ]; ring

/-- `κ̂₀ = ½ ln 2` rounded to `2^{−P}ℤ`: `lnFix(2, 1) / 2^{W+1}` to the nearest multiple. -/
def halfLn2Dy (P : ℕ) : ℚ := roundDy P (lnPrec P 2 1 + 1) (lnFix (lnPrec P 2 1) 2 1 : ℤ)

theorem halfLn2Dy_dyadic (P : ℕ) : IsDyadic P (halfLn2Dy P) := roundDy_dyadic _ _ _

/-- **`κ̂₀`** (Definition 2.7): `|κ̂₀ − ½ ln 2| ≤ 2^{−P}`. -/
theorem halfLn2Dy_err (P : ℕ) : |(halfLn2Dy P : ℝ) - log 2 / 2| ≤ 2⁻¹ ^ P := by
  set W := lnPrec P 2 1
  have hd := lnFix_prec_err P (u := 2) (v := 1) le_rfl (by norm_num)
  have r := roundDy_err (P := P) (W := W + 1) (by simp only [W, lnPrec]; omega)
    (lnFix W 2 1 : ℤ)
  push_cast at hd r
  rw [div_one] at hd
  unfold halfLn2Dy
  have e : (lnFix W 2 1 : ℝ) / 2 ^ (W + 1) - log 2 / 2 =
      ((lnFix W 2 1 : ℝ) / 2 ^ W - log 2) / 2 := by rw [pow_succ]; field_simp
  have hd2 : |(lnFix W 2 1 : ℝ) / 2 ^ (W + 1) - log 2 / 2| ≤ 2⁻¹ ^ (P + 1) / 2 := by
    rw [e, abs_div, abs_two]; gcongr
  calc |(roundDy P (W + 1) (lnFix W 2 1 : ℤ) : ℝ) - log 2 / 2|
      ≤ |(roundDy P (W + 1) (lnFix W 2 1 : ℤ) : ℝ) - (lnFix W 2 1 : ℝ) / 2 ^ (W + 1)| +
          |(lnFix W 2 1 : ℝ) / 2 ^ (W + 1) - log 2 / 2| := abs_sub_le _ _ _
    _ ≤ 2⁻¹ ^ (P + 1) + 2⁻¹ ^ (P + 1) / 2 := add_le_add r hd2
    _ ≤ 2⁻¹ ^ P := by rw [pow_succ]; have : (0 : ℝ) ≤ 2⁻¹ ^ P := by positivity
                      linarith

/-! ### `exp` of a rational -/

theorem hasSum_exp_series (x : ℝ) : HasSum (fun n : ℕ => x ^ n / n.factorial) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    x ^ m / m.factorial ≤ exp x := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg hx (m + 1))
  exact Finset.single_le_sum (f := fun i => x ^ i / (i.factorial : ℝ))
    (fun i _ => by positivity) (Finset.self_mem_range_succ m)

/-- Past `m ≥ 2x − 1` the terms of the exponential series at least halve. -/
theorem pow_div_factorial_add_le {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 2 * x ≤ m + 1) (j : ℕ) :
    x ^ (m + j) / (m + j).factorial ≤ x ^ m / m.factorial * (1 / 2) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hf : ((m + (j + 1)).factorial : ℝ) = (m + j + 1) * (m + j).factorial := by
      rw [← add_assoc, Nat.factorial_succ]; push_cast; ring
    have hpos : (0 : ℝ) < (m + j).factorial := by positivity
    have hq : x / (m + j + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (m : ℝ) + 1 ≤ m + j + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      linarith
    calc x ^ (m + (j + 1)) / (m + (j + 1)).factorial
        = x ^ (m + j) / (m + j).factorial * (x / (m + j + 1)) := by
          rw [hf, ← add_assoc, pow_succ]; field_simp
      _ ≤ x ^ m / m.factorial * (1 / 2) ^ j * (1 / 2) :=
          mul_le_mul ih hq (by positivity) (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- The tail of the exponential series after `n ≥ m + 1` terms, `2x ≤ m + 1`, `x ≥ 0`: at most
`2^{1−(n−m)} eˣ`. -/
theorem exp_sub_sum_le {x : ℝ} (hx : 0 ≤ x) {m n : ℕ} (hm : 2 * x ≤ m + 1) (hmn : m ≤ n) :
    0 ≤ exp x - ∑ i ∈ range n, x ^ i / i.factorial ∧
      exp x - ∑ i ∈ range n, x ^ i / i.factorial ≤ 2 * (1 / 2) ^ (n - m) * exp x := by
  have hs := hasSum_exp_series x
  have e := hs.summable.sum_add_tsum_nat_add n
  rw [hs.tsum_eq] at e
  have hT : exp x - ∑ i ∈ range n, x ^ i / i.factorial =
      ∑' k, x ^ (k + n) / (k + n).factorial := by rw [← e]; ring
  rw [hT]
  have hsum : Summable fun k : ℕ => x ^ (k + n) / ((k + n).factorial : ℝ) :=
    (summable_nat_add_iff n).2 hs.summable
  have hg : HasSum (fun k : ℕ => x ^ m / m.factorial * (1 / 2) ^ (n - m) * (1 / 2) ^ k)
      (x ^ m / m.factorial * (1 / 2) ^ (n - m) * (1 - 1 / 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ∀ k : ℕ, x ^ (k + n) / ((k + n).factorial : ℝ) ≤
      x ^ m / m.factorial * (1 / 2) ^ (n - m) * (1 / 2) ^ k := by
    intro k
    have := pow_div_factorial_add_le hx hm (n - m + k)
    rw [show m + (n - m + k) = k + n by omega, pow_add (1 / 2 : ℝ) (n - m) k, ← mul_assoc]
      at this
    exact this
  constructor
  · exact tsum_nonneg fun k => by positivity
  · refine (hasSum_le hle (Summable.hasSum hsum) hg).trans ?_
    have := pow_div_factorial_le_exp hx m
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ (n - m) := by positivity
    calc x ^ m / m.factorial * (1 / 2) ^ (n - m) * (1 - 1 / 2)⁻¹
        = 2 * (1 / 2) ^ (n - m) * (x ^ m / m.factorial) := by norm_num; ring
      _ ≤ 2 * (1 / 2) ^ (n - m) * exp x := mul_le_mul_of_nonneg_left this (by positivity)

/-- The term `⌊2^W cⁱ / (dⁱ i!)⌋` of the exponential series at `x = c/d`. -/
def expTerm (W c d i : ℕ) : ℕ := 2 ^ W * c ^ i / (d ^ i * i.factorial)

/-- `∑_{i<n} ⌊2^W (c/d)ⁱ / i!⌋`. -/
def expSum (W c d n : ℕ) : ℕ := ∑ i ∈ range n, expTerm W c d i

theorem expSum_err {W c d m n : ℕ} (hd : 0 < d) (hm : 2 * c ≤ (m + 1) * d) (hmn : m ≤ n) :
    (expSum W c d n : ℝ) ≤ 2 ^ W * exp (c / d) ∧
      2 ^ W * exp (c / d) ≤ expSum W c d n + n + 2 ^ W * (2 * (1 / 2) ^ (n - m) * exp (c / d)) := by
  set x : ℝ := c / d
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hx : 0 ≤ x := by positivity
  have hmx : 2 * x ≤ m + 1 := by
    simp only [x]; rw [← mul_div_assoc, div_le_iff₀ hdR]; exact_mod_cast hm
  obtain ⟨t0, t1⟩ := exp_sub_sum_le hx hmx hmn
  have hterm : ∀ i, (expTerm W c d i : ℝ) ≤ 2 ^ W * (x ^ i / i.factorial) ∧
      2 ^ W * (x ^ i / i.factorial) - 1 < expTerm W c d i := by
    intro i
    unfold expTerm
    set a := 2 ^ W * c ^ i
    set b := d ^ i * i.factorial
    have hb : 0 < b := by positivity
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb
    have e : 2 ^ W * (x ^ i / i.factorial) = (a : ℝ) / b := by
      simp only [a, b, x]; push_cast; rw [div_pow]; field_simp
    rw [e]
    refine ⟨Nat.cast_div_le, ?_⟩
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hbR]
    have h1 : (a : ℝ) = b * (a / b : ℕ) + (a % b : ℕ) := by
      exact_mod_cast (Nat.div_add_mod a b).symm
    have h2 : ((a % b : ℕ) : ℝ) < b := by exact_mod_cast Nat.mod_lt a hb
    nlinarith
  have hsum : (expSum W c d n : ℝ) = ∑ i ∈ range n, (expTerm W c d i : ℝ) := by
    unfold expSum; push_cast; rfl
  set S := ∑ i ∈ range n, x ^ i / i.factorial
  have hup : (expSum W c d n : ℝ) ≤ 2 ^ W * S := by
    rw [hsum, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => (hterm i).1
  have hlo : 2 ^ W * S - n ≤ (expSum W c d n : ℝ) := by
    rw [hsum, Finset.mul_sum]
    have := Finset.sum_le_sum (s := range n) fun i _ => (hterm i).2.le
    simp only [Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
      at this
    linarith
  have hW : (0 : ℝ) < 2 ^ W := by positivity
  constructor
  · have := mul_le_mul_of_nonneg_left (show S ≤ exp x by linarith) hW.le; linarith
  · have := mul_le_mul_of_nonneg_left t1 hW.le
    rw [mul_sub] at this; linarith

/-- `4y + 22 ≤ 2^{y+7}`. -/
theorem four_add_le_two_pow (y : ℕ) : 4 * y + 22 ≤ 2 ^ (y + 7) := by
  induction y with
  | zero => norm_num
  | succ y ih => rw [pow_succ]; omega

/-- The parameters of `expDy P t`: `m = ⌈2|t|⌉`, the precision `W = 2P + m + 8` and the number of
terms `n = m + W + 2`. -/
def expM (t : ℚ) : ℕ := ⌈2 * |t|⌉₊

def expW (P : ℕ) (t : ℚ) : ℕ := 2 * P + expM t + 8

/-- `exp t` for a rational `t` to relative error `2^{−P}` (proof of Lemma 2.8, PDF p. 13): the
series at `|t|` (`expSum`, precision `2^{−W}`, `n = m + W + 2` terms), and its reciprocal for
`t < 0`. -/
def expDy (P : ℕ) (t : ℚ) : ℚ :=
  if 0 ≤ t then (expSum (expW P t) |t|.num.toNat |t|.den (expM t + expW P t + 2) : ℚ) / 2 ^ expW P t
  else 2 ^ expW P t / (expSum (expW P t) |t|.num.toNat |t|.den (expM t + expW P t + 2) : ℚ)

/-- **`exp` to relative error `2^{−P}`**: `|expDy P t − eᵗ| ≤ 2^{−P} eᵗ`. -/
theorem expDy_err (P : ℕ) (t : ℚ) : |(expDy P t : ℝ) - exp t| ≤ 2⁻¹ ^ P * exp t := by
  set x := |t|
  set W := expW P t
  set m := expM t
  set n := m + W + 2
  have hx0 : 0 ≤ x := abs_nonneg t
  have hnum : (x.num.toNat : ℤ) = x.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hx0)
  have hxR : (x : ℝ) = (x.num.toNat : ℝ) / x.den := by
    rw [Rat.cast_def]; congr 1; exact_mod_cast hnum.symm
  have hm : 2 * x.num.toNat ≤ (m + 1) * x.den := by
    have h1 : (2 * x : ℚ) ≤ m := Nat.le_ceil _
    have hd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
    have h2 : (2 * x.num.toNat : ℚ) ≤ m * x.den := by
      have e : (x : ℚ) = (x.num.toNat : ℚ) / x.den := by
        rw [show ((x.num.toNat : ℕ) : ℚ) = (x.num : ℚ) by exact_mod_cast hnum]
        exact (Rat.num_div_den x).symm
      rw [e, ← mul_div_assoc, div_le_iff₀ hd] at h1; exact h1
    have : (2 * x.num.toNat : ℚ) ≤ (m + 1) * x.den := by nlinarith
    exact_mod_cast this
  obtain ⟨e1, e2⟩ := expSum_err (W := W) (n := n) x.den_pos hm (by omega)
  rw [← hxR] at e1 e2
  rw [show n - m = W + 2 by omega] at e2
  set A : ℝ := (expSum W x.num.toNat x.den n : ℝ)
  have hWp : (0 : ℝ) < 2 ^ W := by positivity
  have hex : 1 ≤ exp (x : ℝ) := one_le_exp (by exact_mod_cast hx0)
  -- `2^W eˣ − A ≤ (n + 1) eˣ`, and `(n + 1) 2^{P+1} ≤ 2^W`
  have hWe : W = 2 * P + m + 8 := rfl
  have hkey : ((n : ℝ) + 1) * 2 ^ (P + 2) ≤ 2 ^ W := by
    have h := four_add_le_two_pow (P + m)
    have hn1 : n + 1 = 2 * P + 2 * m + 11 := by simp only [n]; omega
    have hW' : 2 ^ W = 2 ^ (P + 2) * 2 ^ (P + m + 6) := by rw [← pow_add, hWe]; congr 1; omega
    have h7 : 2 ^ (P + m + 7) = 2 * 2 ^ (P + m + 6) := by rw [pow_succ]; ring
    have : (n + 1) * 2 ^ (P + 2) ≤ 2 ^ W := by
      rw [hW', mul_comm (2 ^ (P + 2))]
      exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast this
  have hA2 : 2 ^ W * exp x - A ≤ (n + 1) * exp x := by
    have h2W : (2 : ℝ) ^ W * (2 * (1 / 2) ^ (W + 2) * exp x) = 1 / 2 * exp x := by
      rw [pow_add, one_div_pow, one_div_pow]; field_simp
    nlinarith
  have hrel : ((n : ℝ) + 1) ≤ 2⁻¹ ^ (P + 2) * 2 ^ W := by
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; exact hkey
  set ε : ℝ := 2⁻¹ ^ (P + 2)
  have hε0 : 0 ≤ ε := by positivity
  have hεP : 4 * ε = 2⁻¹ ^ P := by simp only [ε]; rw [pow_add]; norm_num; ring
  have hE : 0 < exp (x : ℝ) := exp_pos _
  -- `|A/2^W − eˣ| ≤ ε eˣ`, `A ≥ (1 − ε) 2^W eˣ`
  have hlow : 2 ^ W * exp x - ε * 2 ^ W * exp x ≤ A := by nlinarith
  have hexp : exp (t : ℝ) = if 0 ≤ t then exp x else (exp x)⁻¹ := by
    split
    · next h => simp only [x, abs_of_nonneg h]
    · next h =>
      push Not at h
      simp only [x, abs_of_neg h]; push_cast; rw [exp_neg, inv_inv]
  have hdef : expDy P t = if 0 ≤ t then ((expSum W x.num.toNat x.den n : ℕ) : ℚ) / 2 ^ W
      else 2 ^ W / ((expSum W x.num.toNat x.den n : ℕ) : ℚ) := rfl
  rw [hdef]
  have hε1 : ε ≤ 1 / 4 := by
    simp only [ε]; rw [pow_add]
    have : (2 : ℝ)⁻¹ ^ P ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  split
  · next h =>
    rw [if_pos h] at hexp
    push_cast
    rw [hexp, abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hWp]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hWp]; nlinarith
  · next h =>
    rw [if_neg h] at hexp
    push_cast
    rw [hexp]
    have hApos : 0 < A := by nlinarith
    have e : (2 : ℝ) ^ W / A - (exp x)⁻¹ = (2 ^ W * exp x - A) / (A * exp x) := by
      field_simp
    rw [e, abs_of_nonneg (div_nonneg (by linarith) (by positivity)),
      div_le_iff₀ (by positivity)]
    have h3 : (2 : ℝ) ^ W * exp x ≤ 2 * A := by nlinarith
    have h4 : 2⁻¹ ^ P * (exp x)⁻¹ * (A * exp x) = 4 * ε * A := by
      rw [← hεP]; field_simp
    rw [h4]
    nlinarith

/-! ### Integer roundings in the window of Definition 2.7(2) -/

/-- An approximation `X̂` of `X > 0` to relative error `2^{−P}` rounds, up or down, into the
window `expWin P (ln X) = [(1 − 2^{−P}) X − 1, (1 + 2^{−P}) X + 1]` (Definition 2.7(2)). -/
theorem ceil_mem_expWin {P : ℕ} {X Y : ℝ} (hX : 0 < X) (h : |Y - X| ≤ 2⁻¹ ^ P * X) :
    ((⌈Y⌉₊ : ℕ) : ℝ) ∈ expWin P (log X) := by
  unfold expWin
  rw [exp_log hX]
  have hε : (2 : ℝ)⁻¹ ^ P ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hY : 0 ≤ Y := by nlinarith
  have c1 := Nat.le_ceil Y
  have c2 := Nat.ceil_lt_add_one hY
  constructor <;> nlinarith

theorem floor_mem_expWin {P : ℕ} {X Y : ℝ} (hX : 0 < X) (h : |Y - X| ≤ 2⁻¹ ^ P * X) :
    ((⌊Y⌋₊ : ℕ) : ℝ) ∈ expWin P (log X) := by
  unfold expWin
  rw [exp_log hX]
  have hε : (2 : ℝ)⁻¹ ^ P ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hY : 0 ≤ Y := by nlinarith
  have c1 := Nat.floor_le hY
  have c2 := Nat.lt_floor_add_one Y
  constructor <;> nlinarith

theorem natCeil_ratCast (x : ℚ) : ⌈(x : ℝ)⌉₊ = ⌈x⌉₊ :=
  le_antisymm (Nat.ceil_le.2 (by exact_mod_cast Nat.le_ceil x))
    (Nat.ceil_le.2 (by exact_mod_cast Nat.le_ceil (x : ℝ)))

theorem natFloor_ratCast (x : ℚ) : ⌊(x : ℝ)⌋₊ = ⌊x⌋₊ := by
  rcases le_or_gt 0 x with hx | hx
  · refine le_antisymm ((Nat.le_floor_iff hx).2 ?_) ((Nat.le_floor_iff (by exact_mod_cast hx)).2 ?_)
    · exact_mod_cast Nat.floor_le (show (0 : ℝ) ≤ x by exact_mod_cast hx)
    · exact_mod_cast Nat.floor_le hx
  · rw [Nat.floor_of_nonpos hx.le, Nat.floor_of_nonpos (by exact_mod_cast hx.le)]

/-- `⌈a · expDy P t⌉ ∈ expWin P (ln a + t)` for a rational `a > 0` (Definition 2.7(2): an integer
ceiling of `a eᵗ` from a rational approximation of relative error `2^{−P}`). -/
theorem ceil_mul_expDy_mem (P : ℕ) {a : ℚ} (ha : 0 < a) (t : ℚ) :
    ((⌈a * expDy P t⌉₊ : ℕ) : ℝ) ∈ expWin P (log a + t) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hX : (0 : ℝ) < a * exp t := by positivity
  have e : log a + (t : ℝ) = log (a * exp t) := by rw [log_mul haR.ne' (exp_pos _).ne', log_exp]
  rw [e, ← natCeil_ratCast]
  refine ceil_mem_expWin hX ?_
  push_cast
  rw [← mul_sub, abs_mul, abs_of_pos haR]
  have := expDy_err P t
  nlinarith

theorem floor_mul_expDy_mem (P : ℕ) {a : ℚ} (ha : 0 < a) (t : ℚ) :
    ((⌊a * expDy P t⌋₊ : ℕ) : ℝ) ∈ expWin P (log a + t) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hX : (0 : ℝ) < a * exp t := by positivity
  have e : log a + (t : ℝ) = log (a * exp t) := by rw [log_mul haR.ne' (exp_pos _).ne', log_exp]
  rw [e, ← natFloor_ratCast]
  refine floor_mem_expWin hX ?_
  push_cast
  rw [← mul_sub, abs_mul, abs_of_pos haR]
  have := expDy_err P t
  nlinarith

theorem ceil_expDy_mem (P : ℕ) (t : ℚ) : ((⌈expDy P t⌉₊ : ℕ) : ℝ) ∈ expWin P t := by
  simpa using ceil_mul_expDy_mem P one_pos t

theorem floor_expDy_mem (P : ℕ) (t : ℚ) : ((⌊expDy P t⌋₊ : ℕ) : ℝ) ∈ expWin P t := by
  simpa using floor_mul_expDy_mem P one_pos t

/-- Relative errors compose: `|ab − AB| ≤ (ε + δ + εδ) AB` from `|a − A| ≤ εA`, `|b − B| ≤ δB`. -/
theorem abs_mul_sub_le {a b A B ε δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : |a - A| ≤ ε * A)
    (hb : |b - B| ≤ δ * B) : |a * b - A * B| ≤ (ε + δ + ε * δ) * (A * B) := by
  have e : a * b - A * B = (a - A) * (b - B) + (a - A) * B + A * (b - B) := by ring
  rw [e]
  calc |(a - A) * (b - B) + (a - A) * B + A * (b - B)|
      ≤ |a - A| * |b - B| + |a - A| * B + A * |b - B| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [abs_mul]
        · rw [abs_mul, abs_of_nonneg hB]
        · rw [abs_mul, abs_of_nonneg hA]
    _ ≤ (ε * A) * (δ * B) + (ε * A) * B + A * (δ * B) := by
        have h0 := abs_nonneg (b - B)
        gcongr
        exact (abs_nonneg _).trans ha
    _ = (ε + δ + ε * δ) * (A * B) := by ring

/-! ### Integer `k`-th roots -/

/-- `⌊A^{1/k}⌋ = max{c : cᵏ ≤ A}` (binary search on `k`-th powers in the algorithm). -/
def rootFloor (k A : ℕ) : ℕ := Nat.findGreatest (fun c => c ^ k ≤ A) A

theorem rootFloor_spec {k : ℕ} (hk : 1 ≤ k) (A : ℕ) :
    rootFloor k A ^ k ≤ A ∧ A < (rootFloor k A + 1) ^ k := by
  unfold rootFloor
  constructor
  · exact Nat.findGreatest_spec (P := fun c => c ^ k ≤ A) (Nat.zero_le A)
      (by simp [zero_pow (by omega : k ≠ 0)])
  · by_cases hb : Nat.findGreatest (fun c => c ^ k ≤ A) A + 1 ≤ A
    · exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun c => c ^ k ≤ A)
        (Nat.lt_succ_self _) hb)
    · push Not at hb
      calc A < Nat.findGreatest (fun c => c ^ k ≤ A) A + 1 := hb
        _ ≤ (Nat.findGreatest (fun c => c ^ k ≤ A) A + 1) ^ k :=
          Nat.le_self_pow (by omega) _

/-- `aᵏ − bᵏ ≥ a − b` for `a ≥ b ≥ 0`, `a ≥ 1`, `k ≥ 1`. -/
theorem sub_le_pow_sub_pow {a b : ℝ} {k : ℕ} (hk : 1 ≤ k) (hb : 0 ≤ b) (hab : b ≤ a)
    (ha : 1 ≤ a) : a - b ≤ a ^ k - b ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 : b ^ j ≤ a ^ j := pow_le_pow_left₀ hb hab j
  have h2 : 1 ≤ a ^ j := one_le_pow₀ ha
  have e : a ^ (j + 1) - b ^ (j + 1) = (a - b) * a ^ j + b * (a ^ j - b ^ j) := by ring
  rw [e]
  have : 0 ≤ b * (a ^ j - b ^ j) := mul_nonneg hb (by linarith)
  nlinarith

/-- **`k`-th root to the grid `2^{−30}ℤ`** (binary search on `k`-th powers, proof of Lemma 2.8):
`⌊(⌊A 2^{30k}⌋)^{1/k}⌋ / 2^{30}`. -/
def rootDy (k : ℕ) (A : ℚ) : ℚ := (rootFloor k ⌊A * 2 ^ (30 * k)⌋₊ : ℚ) / 2 ^ 30

theorem rootDy_dyadic (k : ℕ) (A : ℚ) : IsDyadic 30 (rootDy k A) := by
  unfold IsDyadic rootDy
  rw [div_mul_cancel₀ _ (by positivity)]
  exact_mod_cast Rat.den_natCast _

/-- If `A ≥ 0` approximates `Tᵏ` to `δ` and `T ≥ 1`, then `|rootDy k A − T| ≤ 2^{−30} + δ`. -/
theorem rootDy_err {k : ℕ} (hk : 1 ≤ k) {A : ℚ} (hA0 : 0 ≤ A) {T δ : ℝ} (hT : 1 ≤ T)
    (hA : |(A : ℝ) - T ^ k| ≤ δ) : |(rootDy k A : ℝ) - T| ≤ 2⁻¹ ^ 30 + δ := by
  set F := ⌊A * 2 ^ (30 * k)⌋₊
  obtain ⟨c1, c2⟩ := rootFloor_spec hk F
  set c := rootFloor k F
  have hP : (0 : ℝ) < 2 ^ 30 := by positivity
  have hK : (2 : ℝ) ^ (30 * k) = (2 ^ 30) ^ k := by rw [pow_mul]
  have hAF0 : (0 : ℚ) ≤ A * 2 ^ (30 * k) := by positivity
  have f1Q : (F : ℚ) ≤ A * 2 ^ (30 * k) := Nat.floor_le hAF0
  have f2Q : A * 2 ^ (30 * k) < F + 1 := Nat.lt_floor_add_one (A * 2 ^ (30 * k))
  have f1 : (F : ℝ) ≤ A * 2 ^ (30 * k) := by exact_mod_cast f1Q
  have f2 : (A : ℝ) * 2 ^ (30 * k) < F + 1 := by exact_mod_cast f2Q
  have c1R : (c : ℝ) ^ k ≤ F := by exact_mod_cast c1
  have c2R : (F : ℝ) + 1 ≤ (c + 1) ^ k := by exact_mod_cast c2
  set r : ℝ := c / 2 ^ 30
  set h : ℝ := 2⁻¹ ^ 30
  have hr0 : 0 ≤ r := by positivity
  have hrh : r + h = (c + 1) / 2 ^ 30 := by simp only [r, h, inv_pow]; field_simp
  have hPk : (0 : ℝ) < (2 ^ 30) ^ k := by positivity
  have lo : r ^ k ≤ A := by
    simp only [r]; rw [div_pow, div_le_iff₀ hPk, ← hK]; linarith
  have hi : (A : ℝ) < (r + h) ^ k := by
    rw [hrh, div_pow, lt_div_iff₀ hPk, ← hK]; linarith
  obtain ⟨d1, d2⟩ := abs_le.1 hA
  have hval : (rootDy k A : ℝ) = r := by
    simp only [rootDy, r]; push_cast; rfl
  rw [hval, abs_le]
  have hh0 : 0 ≤ h := by positivity
  rcases le_or_gt T r with hTr | hTr
  · have := sub_le_pow_sub_pow hk (by linarith) hTr (hT.trans hTr)
    constructor <;> linarith
  · rcases le_or_gt (r + h) T with hrT | hrT
    · have := sub_le_pow_sub_pow hk (by linarith) hrT hT
      constructor <;> linarith
    · constructor <;> linarith

/-- `|ln a − ln b| ≤ |a − b| / m` for `0 < m ≤ a, b`. -/
theorem abs_log_sub_log_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |log a - log b| ≤ |a - b| / m := by
  have ha0 : 0 < a := hm.trans_le ha
  have hb0 : 0 < b := hm.trans_le hb
  have key : ∀ {x y : ℝ}, 0 < y → m ≤ y → y ≤ x → log x - log y ≤ (x - y) / m := by
    intro x y hy hmy hyx
    rw [← log_div (by linarith) hy.ne']
    have h1 := log_le_sub_one_of_pos (show 0 < x / y from div_pos (by linarith) hy)
    have h2 : x / y - 1 = (x - y) / y := by field_simp
    have h3 : (x - y) / y ≤ (x - y) / m := div_le_div_of_nonneg_left (by linarith) hm hmy
    linarith
  rcases le_total b a with hab | hab
  · rw [abs_of_nonneg (by linarith [log_le_log hb0 hab]), abs_of_nonneg (by linarith)]
    exact key hb0 hb hab
  · rw [abs_sub_comm, abs_of_nonneg (by linarith [log_le_log ha0 hab]), abs_sub_comm,
      abs_of_nonneg (by linarith)]
    exact key ha0 ha hab

end FixedPoint

end IntegerFactorization
