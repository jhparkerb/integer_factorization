module

public import IntegerFactorization.Params.FixedPoint

@[expose] public section

/-!
# The parameter record the algorithm computes (proof of Lemma 2.8, PDF pp. 12–13)

`ln N` and `ln ln N` to additive error `2^{−P₀}`, `P₀ = 2⌈log₂ b⌉ + 80`, `b = ⌈log₂(N+1)⌉`
(`lnNDy`, `lnlnNDy`); `L̂₁`, `L̂₂` their roundings to `2^{−30}ℤ`; `Λ̂_{1/3}`, `Λ̂_{2/3}`, `Υ̂` by
binary search on cubes of `y w²`, `y² w`, `y / w` (`y ≈ ln N`, `w ≈ ln ln N`), and `L̂₁^{1/4}` on
fourth powers of `L̂₁`, all rounded to `2^{−30}ℤ` (`FixedPoint.rootDy`).
-/

namespace IntegerFactorization

open Real FixedPoint

namespace ParamsVal

/-- `P₀ = 2⌈log₂ b⌉ + 80`, `b = ⌈log₂(N + 1)⌉ = size N`. -/
def P0 (N : ℕ) : ℕ := 2 * Nat.clog 2 N.size + 80

/-- `y ≈ ln N` to `2^{−P₀}`. -/
def lnNDy (N : ℕ) : ℚ := lnDy (P0 N) N

/-- `w ≈ ln ln N` to `2^{−P₀+1}`. -/
def lnlnNDy (N : ℕ) : ℚ := lnDy (P0 N) (lnNDy N)

/-- `q` rounded to the nearest multiple of `2^{−P}` through `⌊q 2^W⌋ / 2^W`. -/
def roundQ (P W : ℕ) (q : ℚ) : ℚ := roundDy P W ⌊q * 2 ^ W⌋

theorem roundQ_err {P W : ℕ} (h : P < W) (q : ℚ) :
    |(roundQ P W q : ℝ) - q| ≤ 2⁻¹ ^ (P + 1) + 2⁻¹ ^ W := by
  have r := roundDy_err h ⌊q * 2 ^ W⌋
  have hW : (0 : ℝ) < 2 ^ W := by positivity
  have f1 : ((⌊q * 2 ^ W⌋ : ℤ) : ℝ) ≤ q * 2 ^ W := by exact_mod_cast Int.floor_le _
  have f2Q : q * 2 ^ W < ⌊q * 2 ^ W⌋ + 1 := Int.lt_floor_add_one _
  have f2 : (q : ℝ) * 2 ^ W < ⌊q * 2 ^ W⌋ + 1 := by exact_mod_cast f2Q
  have hf : |((⌊q * 2 ^ W⌋ : ℤ) : ℝ) / 2 ^ W - q| ≤ 2⁻¹ ^ W := by
    rw [abs_le, inv_pow]
    constructor
    · rw [le_sub_iff_add_le, ← sub_eq_neg_add, le_div_iff₀ hW, sub_mul,
        inv_mul_cancel₀ hW.ne']; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hW, add_mul, inv_mul_cancel₀ hW.ne']; linarith
  unfold roundQ
  calc |(roundDy P W ⌊q * 2 ^ W⌋ : ℝ) - q|
      ≤ |(roundDy P W ⌊q * 2 ^ W⌋ : ℝ) - ((⌊q * 2 ^ W⌋ : ℤ) : ℝ) / 2 ^ W| +
        |((⌊q * 2 ^ W⌋ : ℤ) : ℝ) / 2 ^ W - q| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add r hf

theorem roundQ_dyadic (P W : ℕ) (q : ℚ) : IsDyadic P (roundQ P W q) := roundDy_dyadic _ _ _

/-! ### Size facts for `N > N_alg` -/

theorem log_two_gt : (0.6931 : ℝ) < log 2 := lt_trans (by norm_num) log_two_gt_d9

/-- `6931 ≤ ln N ≤ b` for `N > N_alg`, `b = size N`. -/
theorem logN_bounds {N : ℕ} (hN : Nalg < N) :
    6931 ≤ log (N : ℝ) ∧ log (N : ℝ) ≤ N.size := by
  have hN1 : (0 : ℝ) < N := by
    have : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
    exact_mod_cast this
  constructor
  · have h1 : ((2 : ℝ) ^ 10000) ≤ N := by
      have h := (Nat.cast_le (α := ℝ)).2 hN.le
      unfold Nalg at h
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h
    have h2 : log ((2 : ℝ) ^ 10000) ≤ log N := log_le_log (by positivity) h1
    rw [log_pow] at h2
    have := log_two_gt
    push_cast at h2
    linarith
  · have h1 : (N : ℝ) < 2 ^ N.size := by exact_mod_cast Nat.lt_size_self N
    have h2 : log (N : ℝ) < log ((2 : ℝ) ^ N.size) := log_lt_log hN1 h1
    rw [log_pow] at h2
    have := log_two_lt_d9
    have h0 : (0 : ℝ) ≤ N.size := Nat.cast_nonneg _
    nlinarith

/-- `8 ≤ ln ln N ≤ ln N`. -/
theorem loglogN_bounds {N : ℕ} (hN : Nalg < N) :
    8 ≤ log (log (N : ℝ)) ∧ log (log (N : ℝ)) ≤ log N := by
  obtain ⟨h1, -⟩ := logN_bounds hN
  constructor
  · have he : exp 8 ≤ 6931 := by
      have h := exp_one_lt_d9
      have : exp 8 = exp 1 ^ 8 := by rw [← exp_nat_mul]; norm_num
      rw [this]
      calc exp 1 ^ 8 ≤ (2.7182818286 : ℝ) ^ 8 := pow_le_pow_left₀ (exp_pos 1).le h.le 8
        _ ≤ 6931 := by norm_num
    rw [le_log_iff_exp_le (by linarith)]
    linarith
  · have := log_le_sub_one_of_pos (show (0 : ℝ) < log N by linarith)
    linarith

/-- `b² 2^{−P₀} ≤ 2^{−80}`. -/
theorem size_sq_le {N : ℕ} : ((N.size : ℝ) ^ 2) * 2⁻¹ ^ P0 N ≤ 2⁻¹ ^ 80 := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) N.size
  have hR : (N.size : ℝ) ≤ 2 ^ Nat.clog 2 N.size := by exact_mod_cast h
  set c := Nat.clog 2 N.size
  have e : (2 : ℝ)⁻¹ ^ P0 N = (2⁻¹ ^ c) ^ 2 * 2⁻¹ ^ 80 := by
    rw [← pow_mul, ← pow_add]; congr 1; simp only [P0, c]; ring
  have h1 : (2 : ℝ) ^ c * 2⁻¹ ^ c = 1 := by rw [← mul_pow]; norm_num
  rw [e]
  have h2 : (N.size : ℝ) ^ 2 ≤ (2 ^ c) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR 2
  calc (N.size : ℝ) ^ 2 * ((2⁻¹ ^ c) ^ 2 * 2⁻¹ ^ 80)
      ≤ (2 ^ c) ^ 2 * ((2⁻¹ ^ c) ^ 2 * 2⁻¹ ^ 80) := by gcongr
    _ = (2 ^ c * 2⁻¹ ^ c) ^ 2 * 2⁻¹ ^ 80 := by ring
    _ = 2⁻¹ ^ 80 := by rw [h1]; ring

/-! ### `y ≈ ln N`, `w ≈ ln ln N` -/

theorem lnNDy_err {N : ℕ} (hN : Nalg < N) :
    |(lnNDy N : ℝ) - log N| ≤ 2⁻¹ ^ P0 N := by
  have h1 : (1 : ℚ) ≤ N := by
    have : 1 ≤ N := (lt_of_le_of_lt (Nat.one_le_two_pow) hN).le
    exact_mod_cast this
  have := lnDy_err (P0 N) h1
  simpa [lnNDy] using this

theorem P0_ge (N : ℕ) : 80 ≤ P0 N := by unfold P0; omega

theorem eps_le (N : ℕ) : (2 : ℝ)⁻¹ ^ P0 N ≤ 2⁻¹ ^ 80 :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (P0_ge N)

theorem lnNDy_ge {N : ℕ} (hN : Nalg < N) : (6930 : ℝ) ≤ lnNDy N := by
  have h := abs_le.1 (lnNDy_err hN)
  have := (logN_bounds hN).1
  have := eps_le N
  have : (2 : ℝ)⁻¹ ^ 80 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith [h.1]

theorem lnlnNDy_err {N : ℕ} (hN : Nalg < N) :
    |(lnlnNDy N : ℝ) - log (log N)| ≤ 2 * 2⁻¹ ^ P0 N := by
  have hy := lnNDy_ge hN
  have hy1 : (1 : ℚ) ≤ lnNDy N := by
    have : (1 : ℝ) ≤ lnNDy N := by linarith
    exact_mod_cast this
  have h1 := lnDy_err (P0 N) hy1
  have hL := (logN_bounds hN).1
  have h2 := abs_log_sub_le (x := (lnNDy N : ℝ)) (y := log N) (m := 1) one_pos
    (by linarith) (by linarith)
  rw [div_one] at h2
  have h3 := lnNDy_err hN
  unfold lnlnNDy
  calc |(lnDy (P0 N) (lnNDy N) : ℝ) - log (log N)|
      ≤ |(lnDy (P0 N) (lnNDy N) : ℝ) - log (lnNDy N)| + |log (lnNDy N : ℝ) - log (log N)| :=
        abs_sub_le _ _ _
    _ ≤ 2⁻¹ ^ P0 N + 2⁻¹ ^ P0 N := add_le_add h1 (h2.trans h3)
    _ = 2 * 2⁻¹ ^ P0 N := by ring

theorem lnlnNDy_ge {N : ℕ} (hN : Nalg < N) : (7 : ℝ) ≤ lnlnNDy N := by
  have h := abs_le.1 (lnlnNDy_err hN)
  have := (loglogN_bounds hN).1
  have := eps_le N
  have : (2 : ℝ)⁻¹ ^ 80 ≤ 1 / 2 := by
    calc (2 : ℝ)⁻¹ ^ 80 ≤ 2⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
      _ = 1 / 2 := by norm_num
  linarith [h.1]

/-- Products of the approximations: with `|y − L| ≤ ε`, `|w − ℓ| ≤ 2ε`, `1 ≤ ℓ ≤ L`, `ε ≤ 1`. -/
theorem prod_errs {y L w l ε : ℝ} (hy : |y - L| ≤ ε) (hw : |w - l| ≤ 2 * ε) (hε : ε ≤ 1)
    (hl : 1 ≤ l) (hlL : l ≤ L) :
    |y * w ^ 2 - L * l ^ 2| ≤ 20 * ε * L ^ 2 ∧ |y ^ 2 * w - L ^ 2 * l| ≤ 20 * ε * L ^ 2 ∧
      (6 ≤ w → |y / w - L / l| ≤ 20 * ε * L) := by
  obtain ⟨a1, a2⟩ := abs_le.1 hy
  obtain ⟨c1, c2⟩ := abs_le.1 hw
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hy
  set a := y - L with ha
  set c := w - l with hc
  have hy' : y = L + a := by rw [ha]; ring
  have hw' : w = l + c := by rw [hc]; ring
  have hL1 : 1 ≤ L := hl.trans hlL
  refine ⟨?_, ?_, ?_⟩
  · rw [hy', hw', abs_le]
    have e : (L + a) * (l + c) ^ 2 - L * l ^ 2 = a * (l + c) ^ 2 + L * c * (2 * l + c) := by ring
    rw [e]
    have b1 : |a * (l + c) ^ 2| ≤ ε * (3 * L) ^ 2 := by
      rw [abs_mul, abs_pow]
      have : |l + c| ≤ 3 * L := by rw [abs_le]; constructor <;> linarith
      exact mul_le_mul hy (pow_le_pow_left₀ (abs_nonneg _) this 2) (by positivity) hε0
    have b2 : |L * c * (2 * l + c)| ≤ L * (2 * ε) * (4 * L) := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < L)]
      have : |2 * l + c| ≤ 4 * L := by rw [abs_le]; constructor <;> linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left hw (by linarith)) this (abs_nonneg _)
        (by positivity)
    obtain ⟨b11, b12⟩ := abs_le.1 b1
    obtain ⟨b21, b22⟩ := abs_le.1 b2
    constructor <;> nlinarith
  · rw [hy', hw', abs_le]
    have e : (L + a) ^ 2 * (l + c) - L ^ 2 * l = (2 * L * a + a ^ 2) * (l + c) + L ^ 2 * c := by
      ring
    rw [e]
    have b1 : |(2 * L * a + a ^ 2) * (l + c)| ≤ (3 * ε * L) * (3 * L) := by
      rw [abs_mul]
      have h1 : |2 * L * a + a ^ 2| ≤ 3 * ε * L := by
        have : |a| ≤ 1 := hy.trans hε
        have ha2 : a ^ 2 ≤ ε * L := by
          have : a ^ 2 ≤ |a| * 1 := by rw [sq, ← abs_mul_abs_self]; gcongr
          nlinarith
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg a]
      have h2 : |l + c| ≤ 3 * L := by rw [abs_le]; constructor <;> linarith
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have b2 : |L ^ 2 * c| ≤ L ^ 2 * (2 * ε) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hw (by positivity)
    obtain ⟨b11, b12⟩ := abs_le.1 b1
    obtain ⟨b21, b22⟩ := abs_le.1 b2
    constructor <;> nlinarith
  · intro hw6
    have hw0 : 0 < w := by linarith
    have hl0 : 0 < l := by linarith
    have e : y / w - L / l = (a * l - L * c) / (w * l) := by
      rw [ha, hc]; field_simp; ring
    rw [e, abs_div, abs_of_pos (mul_pos hw0 hl0), div_le_iff₀ (mul_pos hw0 hl0)]
    have b : |a * l - L * c| ≤ ε * L + L * (2 * ε) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos hl0]; exact mul_le_mul hy hlL hl0.le hε0
      · rw [abs_mul, abs_of_pos (by linarith)]; exact mul_le_mul_of_nonneg_left hw (by linarith)
    have : 1 ≤ w * l := by nlinarith
    have : 0 ≤ ε * L := by positivity
    nlinarith

/-! ### `L̂₁`, `L̂₂`, `Λ̂_{1/3}`, `Λ̂_{2/3}`, `Υ̂`, `L̂₁^{1/4}` -/

def L1hVal (N : ℕ) : ℚ := roundQ 30 (P0 N) (lnNDy N)
def L2hVal (N : ℕ) : ℚ := roundQ 30 (P0 N) (lnlnNDy N)
def Λ13hVal (N : ℕ) : ℚ := rootDy 3 (lnNDy N * lnlnNDy N ^ 2)
def Λ23hVal (N : ℕ) : ℚ := rootDy 3 (lnNDy N ^ 2 * lnlnNDy N)
def ΥhVal (N : ℕ) : ℚ := rootDy 3 (lnNDy N / lnlnNDy N)
def L1qhVal (N : ℕ) : ℚ := rootDy 4 (L1hVal N)

theorem L1hVal_err {N : ℕ} (hN : Nalg < N) : |(L1hVal N : ℝ) - log N| ≤ 2⁻¹ ^ 25 := by
  have r := roundQ_err (P := 30) (W := P0 N) (by have := P0_ge N; omega) (lnNDy N)
  have h := lnNDy_err hN
  have e := eps_le N
  unfold L1hVal
  calc |(roundQ 30 (P0 N) (lnNDy N) : ℝ) - log N|
      ≤ |(roundQ 30 (P0 N) (lnNDy N) : ℝ) - lnNDy N| + |(lnNDy N : ℝ) - log N| :=
        abs_sub_le _ _ _
    _ ≤ 2⁻¹ ^ 31 + 2⁻¹ ^ 80 + 2⁻¹ ^ 80 := by linarith
    _ ≤ 2⁻¹ ^ 25 := by norm_num

theorem L2hVal_err {N : ℕ} (hN : Nalg < N) : |(L2hVal N : ℝ) - log (log N)| ≤ 2⁻¹ ^ 25 := by
  have r := roundQ_err (P := 30) (W := P0 N) (by have := P0_ge N; omega) (lnlnNDy N)
  have h := lnlnNDy_err hN
  have e := eps_le N
  unfold L2hVal
  calc |(roundQ 30 (P0 N) (lnlnNDy N) : ℝ) - log (log N)|
      ≤ |(roundQ 30 (P0 N) (lnlnNDy N) : ℝ) - lnlnNDy N| + |(lnlnNDy N : ℝ) - log (log N)| :=
        abs_sub_le _ _ _
    _ ≤ 2⁻¹ ^ 31 + 2⁻¹ ^ 80 + 2 * 2⁻¹ ^ 80 := by linarith
    _ ≤ 2⁻¹ ^ 25 := by norm_num

theorem rpow_mul_rpow_cube {L l : ℝ} (hL : 0 ≤ L) (hl : 0 ≤ l) (p q : ℕ) :
    (L ^ ((p : ℝ) / 3) * l ^ ((q : ℝ) / 3)) ^ 3 = L ^ p * l ^ q := by
  rw [mul_pow, ← rpow_natCast (L ^ _), ← rpow_natCast (l ^ _), ← rpow_mul hL, ← rpow_mul hl]
  norm_num

/-- The common estimate: `y w²`, `y² w`, `y/w` approximate `T³` to `20 ε L²` (`ε = 2^{−P₀}`),
which is at most `2^{−60}`. -/
theorem eps_L_sq {N : ℕ} (hN : Nalg < N) : 20 * 2⁻¹ ^ P0 N * log (N : ℝ) ^ 2 ≤ 2⁻¹ ^ 60 := by
  have h := size_sq_le (N := N)
  obtain ⟨h1, h2⟩ := logN_bounds hN
  clear hN
  have : log (N : ℝ) ^ 2 ≤ (N.size : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  have hε : (0 : ℝ) ≤ 2⁻¹ ^ P0 N := by positivity
  calc 20 * 2⁻¹ ^ P0 N * log (N : ℝ) ^ 2 ≤ 20 * ((N.size : ℝ) ^ 2 * 2⁻¹ ^ P0 N) := by nlinarith
    _ ≤ 20 * 2⁻¹ ^ 80 := by linarith
    _ ≤ 2⁻¹ ^ 60 := by norm_num

theorem errs {N : ℕ} (hN : Nalg < N) :
    |(lnNDy N : ℝ) * (lnlnNDy N : ℝ) ^ 2 - log N * log (log N) ^ 2| ≤ 2⁻¹ ^ 60 ∧
    |(lnNDy N : ℝ) ^ 2 * (lnlnNDy N : ℝ) - log N ^ 2 * log (log N)| ≤ 2⁻¹ ^ 60 ∧
    |(lnNDy N : ℝ) / (lnlnNDy N : ℝ) - log N / log (log N)| ≤ 2⁻¹ ^ 60 := by
  have hε1 : (2 : ℝ)⁻¹ ^ P0 N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨l1, l2⟩ := loglogN_bounds hN
  obtain ⟨p1, p2, p3⟩ := prod_errs (lnNDy_err hN) (lnlnNDy_err hN) hε1 (by linarith) l2
  have h := eps_L_sq hN
  have hL := (logN_bounds hN).1
  have hw6 := lnlnNDy_ge hN
  clear hN
  have hεL : 20 * 2⁻¹ ^ P0 N * log (N : ℝ) ≤ 20 * 2⁻¹ ^ P0 N * log (N : ℝ) ^ 2 := by
    have : log (N : ℝ) ≤ log (N : ℝ) ^ 2 := by nlinarith
    have : (0 : ℝ) ≤ 20 * 2⁻¹ ^ P0 N := by positivity
    nlinarith
  refine ⟨p1.trans h, p2.trans h, (p3 (by linarith)).trans (hεL.trans h)⟩

theorem Λ13hVal_err {N : ℕ} (hN : Nalg < N) : |(Λ13hVal N : ℝ) - Lambda13 N| ≤ 2⁻¹ ^ 20 := by
  have hL := (logN_bounds hN).1
  have hl := (loglogN_bounds hN).1
  have hT : (1 : ℝ) ≤ Lambda13 N := by
    unfold Lambda13
    exact one_le_mul_of_one_le_of_one_le (one_le_rpow (by linarith) (by norm_num))
      (one_le_rpow (by linarith) (by norm_num))
  have hT3 : Lambda13 N ^ 3 = log N * log (log N) ^ 2 := by
    have := rpow_mul_rpow_cube (L := log N) (l := log (log N)) (by linarith) (by linarith) 1 2
    unfold Lambda13; push_cast at this; rw [pow_one] at this; exact this
  have hA0 : (0 : ℚ) ≤ lnNDy N * lnlnNDy N ^ 2 := by
    have : (0 : ℝ) ≤ (lnNDy N : ℝ) * (lnlnNDy N : ℝ) ^ 2 := by
      have := lnNDy_ge hN; positivity
    exact_mod_cast this
  have r := rootDy_err (k := 3) (by norm_num) hA0 hT (δ := 2⁻¹ ^ 60) (by
    push_cast; rw [hT3]; exact (errs hN).1)
  unfold Λ13hVal
  exact r.trans (by norm_num)

theorem Λ23hVal_err {N : ℕ} (hN : Nalg < N) : |(Λ23hVal N : ℝ) - Lambda23 N| ≤ 2⁻¹ ^ 20 := by
  have hL := (logN_bounds hN).1
  have hl := (loglogN_bounds hN).1
  have hT : (1 : ℝ) ≤ Lambda23 N := by
    unfold Lambda23
    exact one_le_mul_of_one_le_of_one_le (one_le_rpow (by linarith) (by norm_num))
      (one_le_rpow (by linarith) (by norm_num))
  have hT3 : Lambda23 N ^ 3 = log N ^ 2 * log (log N) := by
    have := rpow_mul_rpow_cube (L := log N) (l := log (log N)) (by linarith) (by linarith) 2 1
    unfold Lambda23; push_cast at this; rw [pow_one] at this; exact this
  have hA0 : (0 : ℚ) ≤ lnNDy N ^ 2 * lnlnNDy N := by
    have : (0 : ℝ) ≤ (lnNDy N : ℝ) ^ 2 * (lnlnNDy N : ℝ) := by
      have := lnlnNDy_ge hN; positivity
    exact_mod_cast this
  have r := rootDy_err (k := 3) (by norm_num) hA0 hT (δ := 2⁻¹ ^ 60) (by
    push_cast; rw [hT3]; exact (errs hN).2.1)
  unfold Λ23hVal
  exact r.trans (by norm_num)

theorem ΥhVal_err {N : ℕ} (hN : Nalg < N) : |(ΥhVal N : ℝ) - Ups N| ≤ 2⁻¹ ^ 20 := by
  obtain ⟨hl, hlL⟩ := loglogN_bounds hN
  have hT : (1 : ℝ) ≤ Ups N := by
    unfold Ups
    exact one_le_rpow ((one_le_div (by linarith)).2 hlL) (by norm_num)
  have hT3 : Ups N ^ 3 = log N / log (log N) := by
    unfold Ups
    rw [← rpow_natCast, ← rpow_mul (div_nonneg (by linarith) (by linarith))]
    norm_num
  have hA0 : (0 : ℚ) ≤ lnNDy N / lnlnNDy N := by
    have : (0 : ℝ) ≤ (lnNDy N : ℝ) / (lnlnNDy N : ℝ) := by
      have := lnlnNDy_ge hN; have := lnNDy_ge hN
      exact div_nonneg (by linarith) (by linarith)
    exact_mod_cast this
  have r := rootDy_err (k := 3) (by norm_num) hA0 hT (δ := 2⁻¹ ^ 60) (by
    push_cast; rw [hT3]; exact (errs hN).2.2)
  unfold ΥhVal
  exact r.trans (by norm_num)

theorem L1qhVal_err {N : ℕ} (hN : Nalg < N) :
    |(L1qhVal N : ℝ) - (L1hVal N : ℝ) ^ ((1 : ℝ) / 4)| ≤ 2⁻¹ ^ 20 := by
  have h := abs_le.1 (L1hVal_err hN)
  have hL := (logN_bounds hN).1
  have h1 : (1 : ℝ) ≤ L1hVal N := by linarith [h.1, show (2 : ℝ)⁻¹ ^ 25 ≤ 1 by norm_num]
  have hT : (1 : ℝ) ≤ (L1hVal N : ℝ) ^ ((1 : ℝ) / 4) := one_le_rpow h1 (by norm_num)
  have hT4 : ((L1hVal N : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = L1hVal N := by
    rw [← rpow_natCast, ← rpow_mul (by linarith)]; norm_num
  have hA0 : (0 : ℚ) ≤ L1hVal N := by
    have : (0 : ℝ) ≤ L1hVal N := by linarith
    exact_mod_cast this
  have r := rootDy_err (k := 4) (by norm_num) hA0 hT (δ := 0) (by rw [hT4]; simp)
  unfold L1qhVal
  exact r.trans (by norm_num)

end ParamsVal

end IntegerFactorization
