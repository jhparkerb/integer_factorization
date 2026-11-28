import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Fixed-point Taylor series of `exp` (ParamsComp)

`expTerm ra rb q i` are the integer terms `⌊2^q ρ^i / i!⌋` (up to accumulated floor errors) with
`ρ = ra / rb ≤ 1`; `expTaylor` is their partial sum. `expTaylor_bd` : the sum is within
`2 q + 4` below `2^q exp ρ` (and never above).
-/

namespace IntegerFactorization.ParamsComp

open Real

/-- `t_0 = 2^q`, `t_{i+1} = ⌊t_i ra / (rb (i+1))⌋`: `t_i ≈ 2^q r^i / i!`, `r = ra/rb`. -/
def expTerm (ra rb q : ℕ) : ℕ → ℕ
  | 0 => 2 ^ q
  | i + 1 => expTerm ra rb q i * ra / (rb * (i + 1))

/-- `Σ_{i ≤ T} t_i ≈ 2^q exp(r)`. -/
def expTaylor (ra rb q T : ℕ) : ℕ := ∑ i ∈ Finset.range (T + 1), expTerm ra rb q i

/-- One floor step: `t' = ⌊t ra / (rb (i+1))⌋` is within `1` below `t ρ / (i+1)`. -/
theorem expTerm_step {ra rb : ℕ} (hrb : 0 < rb) (t i : ℕ) :
    ((t * ra / (rb * (i + 1)) : ℕ) : ℝ) ≤ (t : ℝ) * ((ra : ℝ) / rb) / (i + 1) ∧
      (t : ℝ) * ((ra : ℝ) / rb) / (i + 1) < ((t * ra / (rb * (i + 1)) : ℕ) : ℝ) + 1 := by
  have hd : 0 < rb * (i + 1) := by positivity
  have e : (t : ℝ) * ((ra : ℝ) / rb) / (i + 1) =
      ((t * ra : ℕ) : ℝ) / ((rb * (i + 1) : ℕ) : ℝ) := by
    have : (0 : ℝ) < rb := by exact_mod_cast hrb
    push_cast; field_simp
  rw [e]
  refine ⟨Nat.cast_div_le, ?_⟩
  have h := Nat.lt_mul_div_succ (t * ra) hd
  have h' : ((t * ra : ℕ) : ℝ) <
      ((rb * (i + 1) : ℕ) : ℝ) * (((t * ra / (rb * (i + 1)) : ℕ) : ℝ) + 1) := by
    exact_mod_cast h
  rw [div_lt_iff₀ (by exact_mod_cast hd)]; linarith

theorem expTerm_bd {ra rb : ℕ} (q : ℕ) (hrb : 0 < rb) (hr : ra ≤ rb) (i : ℕ) :
    (expTerm ra rb q i : ℝ) ≤ 2 ^ q * ((ra : ℝ) / rb) ^ i / i.factorial ∧
      2 ^ q * ((ra : ℝ) / rb) ^ i / i.factorial - 2 ≤ (expTerm ra rb q i : ℝ) := by
  have hrb' : (0 : ℝ) < rb := by exact_mod_cast hrb
  have hρ0 : 0 ≤ (ra : ℝ) / rb := by positivity
  have hρ1 : (ra : ℝ) / rb ≤ 1 := by
    rw [div_le_one hrb']; exact_mod_cast hr
  induction i with
  | zero => simp [expTerm]
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨s1, s2⟩ := expTerm_step (ra := ra) hrb (expTerm ra rb q i) i
    have hfac : ((i + 1).factorial : ℝ) = (i + 1) * i.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hi : (0 : ℝ) < i + 1 := by positivity
    have hf : (0 : ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
    set T : ℝ := 2 ^ q * ((ra : ℝ) / rb) ^ i / i.factorial with hT
    set ρ : ℝ := (ra : ℝ) / rb with hρ
    have hT' : 2 ^ q * ρ ^ (i + 1) / ((i + 1).factorial : ℕ) = T * ρ / (i + 1) := by
      rw [hfac, hT, pow_succ]; field_simp
    rw [hT']
    have hstep : (expTerm ra rb q i : ℝ) * ρ / (i + 1) ≤ T * ρ / (i + 1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hρ0) hi.le
    show ((expTerm ra rb q i * ra / (rb * (i + 1)) : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((expTerm ra rb q i * ra /
      (rb * (i + 1)) : ℕ) : ℝ)
    refine ⟨s1.trans hstep, ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have : (expTerm ra rb q 0 : ℝ) = T := by simp [expTerm, hT]
      rw [this] at s2
      linarith
    · have hi2 : (2 : ℝ) ≤ i + 1 := by
        have : (1 : ℝ) ≤ i := by exact_mod_cast hipos
        linarith
      have h3 : (T - 2) * ρ / (i + 1) ≤ (expTerm ra rb q i : ℝ) * ρ / (i + 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hρ0) hi.le
      have h4 : 2 * ρ / (i + 1) ≤ 1 := by
        rw [div_le_one hi]; nlinarith
      have e : (T - 2) * ρ / (i + 1) = T * ρ / (i + 1) - 2 * ρ / (i + 1) := by ring
      linarith

theorem two_pow_le_factorial_succ (q : ℕ) : 2 ^ q ≤ (q + 1).factorial := by
  induction q with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.factorial_succ (k + 1)]
    have := Nat.mul_le_mul ih (show 2 ≤ k + 1 + 1 by omega)
    calc _ ≤ _ := this
      _ = _ := by ring

theorem expTaylor_bd {ra rb : ℕ} (q : ℕ) (hrb : 0 < rb) (hr : ra ≤ rb) :
    (expTaylor ra rb q q : ℝ) ≤ 2 ^ q * exp ((ra : ℝ) / rb) ∧
      2 ^ q * exp ((ra : ℝ) / rb) - (2 * q + 4) ≤ (expTaylor ra rb q q : ℝ) := by
  have hrb' : (0 : ℝ) < rb := by exact_mod_cast hrb
  have hρ0 : 0 ≤ (ra : ℝ) / rb := by positivity
  have hρ1 : (ra : ℝ) / rb ≤ 1 := by
    rw [div_le_one hrb']; exact_mod_cast hr
  set ρ : ℝ := (ra : ℝ) / rb with hρ
  have hS : (expTaylor ra rb q q : ℝ) = ∑ i ∈ Finset.range (q + 1), (expTerm ra rb q i : ℝ) := by
    unfold expTaylor; push_cast; rfl
  have hup : ∑ i ∈ Finset.range (q + 1), (expTerm ra rb q i : ℝ) ≤
      ∑ i ∈ Finset.range (q + 1), 2 ^ q * (ρ ^ i / i.factorial) := by
    apply Finset.sum_le_sum; intro i _
    have := (expTerm_bd q hrb hr i).1
    rw [← hρ] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have hlow : ∑ i ∈ Finset.range (q + 1), 2 ^ q * (ρ ^ i / i.factorial) - 2 * (q + 1) ≤
      ∑ i ∈ Finset.range (q + 1), (expTerm ra rb q i : ℝ) := by
    have : ∑ i ∈ Finset.range (q + 1), (2 ^ q * (ρ ^ i / i.factorial) - 2) ≤
        ∑ i ∈ Finset.range (q + 1), (expTerm ra rb q i : ℝ) := by
      apply Finset.sum_le_sum; intro i _
      have := (expTerm_bd q hrb hr i).2
      rw [← hρ] at this
      calc _ = 2 ^ q * ρ ^ i / i.factorial - 2 := by ring
        _ ≤ _ := this
    rw [Finset.sum_sub_distrib] at this
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one] at this
    linarith
  rw [← Finset.mul_sum] at hup hlow
  have hexp1 : ∑ i ∈ Finset.range (q + 1), ρ ^ i / i.factorial ≤ exp ρ :=
    Real.sum_le_exp_of_nonneg hρ0 (q + 1)
  have hbd := Real.exp_bound (x := ρ) (by rw [abs_of_nonneg hρ0]; exact hρ1) (n := q + 1)
    (Nat.succ_pos q)
  have hp : (0 : ℝ) < 2 ^ q := by positivity
  have hfq : (2 : ℝ) ^ q ≤ (q + 1).factorial := by exact_mod_cast two_pow_le_factorial_succ q
  have hrem : |ρ| ^ (q + 1) * (((q + 1).succ : ℕ) / ((q + 1).factorial * (q + 1 : ℕ))) ≤
      2 / (q + 1).factorial := by
    rw [abs_of_nonneg hρ0]
    have hf : (0 : ℝ) < (q + 1).factorial := by exact_mod_cast (q + 1).factorial_pos
    have h1 : ρ ^ (q + 1) ≤ 1 := pow_le_one₀ hρ0 hρ1
    have h2 : (((q + 1).succ : ℕ) : ℝ) / ((q + 1).factorial * ((q + 1 : ℕ) : ℝ)) ≤
        2 / (q + 1).factorial := by
      rw [div_le_div_iff₀ (by positivity) hf]
      push_cast
      have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      nlinarith [mul_nonneg hf.le this]
    calc _ ≤ 1 * (((q + 1).succ : ℕ) / ((q + 1).factorial * (q + 1 : ℕ)) : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact h2
  have hf : (0 : ℝ) < (q + 1).factorial := by exact_mod_cast (q + 1).factorial_pos
  have hrem2 : (2 : ℝ) ^ q * (2 / (q + 1).factorial) ≤ 2 := by
    have : (2 : ℝ) ^ q * (2 / (q + 1).factorial) = 2 * (2 ^ q / (q + 1).factorial) := by ring
    have h1 : (2 : ℝ) ^ q / (q + 1).factorial ≤ 1 := (div_le_one hf).2 hfq
    rw [this]; linarith
  have hb2 := (abs_le.1 hbd).1
  have hb3 : exp ρ - 2 / (q + 1).factorial ≤ ∑ i ∈ Finset.range (q + 1), ρ ^ i / i.factorial := by
    linarith [(abs_le.1 hbd).2, hrem, le_abs_self (rexp ρ - ∑ m ∈ Finset.range (q + 1),
      ρ ^ m / (m.factorial : ℝ))]
  have hm : 2 ^ q * (exp ρ - 2 / (q + 1).factorial) ≤
      2 ^ q * ∑ i ∈ Finset.range (q + 1), ρ ^ i / i.factorial :=
    mul_le_mul_of_nonneg_left hb3 hp.le
  have hm' : 2 ^ q * exp ρ - 2 ^ q * (2 / (q + 1).factorial) ≤
      2 ^ q * ∑ i ∈ Finset.range (q + 1), ρ ^ i / i.factorial := by
    rw [mul_sub] at hm; exact hm
  rw [hS]
  constructor
  · calc _ ≤ _ := hup
      _ ≤ 2 ^ q * exp ρ := mul_le_mul_of_nonneg_left hexp1 hp.le
  · have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith

end IntegerFactorization.ParamsComp
