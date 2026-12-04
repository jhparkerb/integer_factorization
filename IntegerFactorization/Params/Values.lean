module

public import IntegerFactorization.Params.Computed

@[expose] public section

/-!
# The computed roundings of Definition 2.7 (proof of Lemma 2.8, PDF p. 13)

Integer ceilings and floors of `FixedPoint.expDy`, `√q` from below, and the values `E_q / 8` and
`T_try(q, κ)` as the algorithm computes them, with the windows of Definition 2.7 that they land in.
-/

namespace IntegerFactorization

open Real FixedPoint

/-- `⌈eᵗ⌉` as computed: the ceiling of `expDy P t`. -/
def expCeil (P : ℕ) (t : ℚ) : ℕ := ⌈expDy P t⌉₊

/-- `⌊eᵗ⌋` as computed: the floor of `expDy P t`. -/
def expFloor (P : ℕ) (t : ℚ) : ℕ := ⌊expDy P t⌋₊

/-- `√q` from below to `2^{−K}`: `⌊√(4^K q)⌋ / 2^K` (proof of Lemma 2.8, PDF p. 13). -/
def sqrtDy (K q : ℕ) : ℚ := (Nat.sqrt (q * 4 ^ K) : ℚ) / 2 ^ K

/-- `E_q / 8 = ⌈(1/8) √q exp(2Λ̂_{1/3})⌉` as computed: `√q` by `sqrtDy (P+4)`, the exponential
by `expDy (P+2)`. -/
def eqEighth (P : ℕ) (Λ : ℚ) (q : ℕ) : ℕ := ⌈sqrtDy (P + 4) q / 8 * expDy (P + 2) (2 * Λ)⌉₊

/-- `T_try(q, κ)` as computed from `A = 8(L̂₁+1)³ ⌈E_q²/(31q)⌉`: `⌈(8/7) A expDy 3 (−κΛ̂_{1/3})⌉`,
in the window `[⌈A e^{−κΛ̂}⌉, 2⌈A e^{−κΛ̂}⌉]`. -/
def ttryVal (L1h Λ : ℚ) (E q : ℕ) (κ : ℚ) : ℕ :=
  ⌈8 / 7 * (8 * (L1h + 1) ^ 3 * ⌈(E : ℚ) ^ 2 / (31 * q)⌉₊) * expDy 3 (-(κ * Λ))⌉₊

open Classical in
/-- The rational `κ ∈ {2, 11/4}` of a real `κ` (the two values the algorithm uses). -/
noncomputable def kappaQ (κ : ℝ) : ℚ := if κ = 2 then 2 else 11 / 4

/-! ### Window lemmas for the computed roundings -/

theorem expCeil_mem (P : ℕ) (t : ℚ) {x : ℝ} (h : (t : ℝ) = x) :
    (expCeil P t : ℝ) ∈ expWin P x := h ▸ ceil_expDy_mem P t

theorem expFloor_mem (P : ℕ) (t : ℚ) {x : ℝ} (h : (t : ℝ) = x) :
    (expFloor P t : ℝ) ∈ expWin P x := h ▸ floor_expDy_mem P t

theorem log_max_one (x : ℕ) : log (((max 1 (x : ℚ) : ℚ) : ℝ)) = log x := by
  rw [Rat.cast_max, Rat.cast_one, Rat.cast_natCast]
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · rw [max_eq_right (by exact_mod_cast hx)]

theorem sqrtDy_err (K : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    |(sqrtDy K q : ℝ) - √q| ≤ 2⁻¹ ^ K * √q := by
  set r := Nat.sqrt (q * 4 ^ K)
  have h1 : r * r ≤ q * 4 ^ K := Nat.sqrt_le (q * 4 ^ K)
  have h2 : q * 4 ^ K < (r + 1) * (r + 1) := Nat.lt_succ_sqrt (q * 4 ^ K)
  have hK : (0 : ℝ) < 2 ^ K := by positivity
  have hs : √((q : ℝ) * 4 ^ K) = √q * 2 ^ K := by
    have h4 : (4 : ℝ) ^ K = (2 ^ K) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [sqrt_mul (by positivity), h4, sqrt_sq (by positivity)]
  have r1 : (r : ℝ) ≤ √q * 2 ^ K := by
    rw [← hs]; apply le_sqrt_of_sq_le; rw [sq]; exact_mod_cast h1
  have r2 : √q * 2 ^ K < r + 1 := by
    rw [← hs, sqrt_lt' (by positivity)]; rw [sq]; exact_mod_cast h2
  have hq1 : (1 : ℝ) ≤ √q := by rw [one_le_sqrt]; exact_mod_cast hq
  have e : (sqrtDy K q : ℝ) = r / 2 ^ K := by unfold sqrtDy; push_cast; rfl
  rw [e, abs_le]
  have hinv : (2 : ℝ)⁻¹ ^ K * 2 ^ K = 1 := by rw [← mul_pow]; norm_num
  constructor
  · rw [le_sub_iff_add_le, ← sub_eq_neg_add, le_div_iff₀ hK, sub_mul, mul_assoc, mul_comm (√q),
      ← mul_assoc, hinv, one_mul]
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hK]; nlinarith

theorem eqEighth_mem (P : ℕ) (Λ : ℚ) {q : ℕ} (hq : 1 ≤ q) :
    (eqEighth P Λ q : ℝ) ∈ expWin P (log (√q / 8) + 2 * Λ) := by
  have hsq : 0 < √(q : ℝ) := sqrt_pos.2 (by exact_mod_cast hq)
  have hX : 0 < √(q : ℝ) / 8 * exp (2 * Λ) := by positivity
  have he : log (√(q : ℝ) / 8) + 2 * Λ = log (√q / 8 * exp (2 * Λ)) := by
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp]
  unfold eqEighth
  rw [he, ← natCeil_ratCast]
  refine ceil_mem_expWin hX ?_
  have a1 : |(sqrtDy (P + 4) q : ℝ) / 8 - √q / 8| ≤ 2⁻¹ ^ (P + 4) * (√q / 8) := by
    have := sqrtDy_err (P + 4) hq
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right this (by norm_num)
  have a2 : |(expDy (P + 2) (2 * Λ) : ℝ) - exp (2 * Λ)| ≤ 2⁻¹ ^ (P + 2) * exp (2 * Λ) := by
    have := expDy_err (P + 2) (2 * Λ); push_cast at this; exact this
  have h := abs_mul_sub_le (by positivity) (exp_pos _).le a1 a2
  push_cast
  refine h.trans ?_
  have hε : (2 : ℝ)⁻¹ ^ (P + 4) + 2⁻¹ ^ (P + 2) + 2⁻¹ ^ (P + 4) * 2⁻¹ ^ (P + 2) ≤ 2⁻¹ ^ P := by
    have h0 : (0 : ℝ) < 2⁻¹ ^ P := by positivity
    have hle : (2 : ℝ)⁻¹ ^ (P + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [pow_add, pow_add]
    norm_num
    nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) (n := P)]
  exact mul_le_mul_of_nonneg_right hε hX.le

/-- The computed `T_try` lies in `[⌈x⌉, 2⌈x⌉]`, `x = 8(L̂₁+1)³⌈E²/(31q)⌉ / exp(κΛ)`. -/
theorem ttryVal_win (L1h Λ : ℚ) (E q : ℕ) (κ : ℚ) (hL : 0 ≤ L1h + 1) :
    ⌈8 * ((L1h : ℝ) + 1) ^ 3 * (⌈(E : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ) / exp (κ * Λ)⌉₊ ≤
        ttryVal L1h Λ E q κ ∧
      ttryVal L1h Λ E q κ ≤
        2 * ⌈8 * ((L1h : ℝ) + 1) ^ 3 * (⌈(E : ℝ) ^ 2 / (31 * q)⌉₊ : ℝ) / exp (κ * Λ)⌉₊ := by
  set c : ℕ := ⌈(E : ℚ) ^ 2 / (31 * q)⌉₊
  have hc : ⌈(E : ℝ) ^ 2 / (31 * q)⌉₊ = c := by
    have : (((E : ℚ) ^ 2 / (31 * q) : ℚ) : ℝ) = (E : ℝ) ^ 2 / (31 * q) := by push_cast; ring
    rw [← this, natCeil_ratCast]
  rw [hc]
  set A : ℝ := 8 * ((L1h : ℝ) + 1) ^ 3 * c
  have hA : 0 ≤ A := by
    have : (0 : ℝ) ≤ (L1h : ℝ) + 1 := by exact_mod_cast hL
    positivity
  set x : ℝ := A / exp (κ * Λ)
  have hx0 : 0 ≤ x := by positivity
  have hx : x = A * exp (-(κ * Λ : ℝ)) := by
    show A / exp _ = _; rw [exp_neg, div_eq_mul_inv]
  have he := expDy_err 3 (-(κ * Λ))
  push_cast at he
  set e : ℝ := (expDy 3 (-(κ * Λ)) : ℝ)
  set E0 : ℝ := exp (-(κ * Λ : ℝ))
  have hE0 : 0 < E0 := exp_pos _
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have hY : ((8 / 7 * (8 * (L1h + 1) ^ 3 * (c : ℚ)) * expDy 3 (-(κ * Λ)) : ℚ) : ℝ) =
      8 / 7 * A * e := by simp only [A, e]; push_cast; ring
  have hT : ttryVal L1h Λ E q κ = ⌈8 / 7 * A * e⌉₊ := by
    unfold ttryVal; rw [← hY, natCeil_ratCast]
  rw [hT]
  have lo : x ≤ 8 / 7 * A * e := by rw [hx]; norm_num at e1; nlinarith
  have hi : 8 / 7 * A * e ≤ 9 / 7 * x := by rw [hx]; norm_num at e2; nlinarith
  constructor
  · exact Nat.ceil_mono lo
  · rw [Nat.ceil_le]
    have := Nat.le_ceil x
    push_cast
    nlinarith

end IntegerFactorization
