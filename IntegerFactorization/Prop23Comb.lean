module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar

@[expose] public section

/-!
# Proposition 2.3(2), combinatorial half: `e_{2r}(w) ≥ -M^r e^{3r+1}` for `w ∈ {±1}^M`

For `w : ι → ℤ` with values `±1` on a finset `Q` of size `M ≥ 16` and `8r ≤ M`, the elementary
symmetric sum `e_{2r}(w) = ∑_{U ⊆ Q, |U| = 2r} ∏_{i ∈ U} wᵢ` satisfies
`e_{2r}(w) ≥ -M^r e^{3r+1}` (`esymm_lower_bound`).

Proof (as in Appendix A): `∏(1 + wᵢ Z) = (1+Z)^{M₊}(1-Z)^{M₋} = (1-Z²)^K (1+εZ)^s`, so
`e_{2r} = ∑_{j ≤ r} (-1)^j C(K,j) C(s,2r-2j)`; if `s ≥ 2r + 2r√M` the terms are nonincreasing
and the alternating sum is `≥ 0`; otherwise `s² ≤ 9r²M` and the sum is bounded in absolute
value by `M^r e^{3r+1}`.
-/

namespace IntegerFactorization

open Finset Polynomial Real Nat

/-! ### Alternating sums of nonincreasing sequences -/

theorem alternating_sum_bounds (n : ℕ) : ∀ (a : ℕ → ℝ), (∀ j, 0 ≤ a j) →
    (∀ j, a (j + 1) ≤ a j) →
    0 ≤ ∑ j ∈ range n, (-1) ^ j * a j ∧ ∑ j ∈ range n, (-1) ^ j * a j ≤ a 0 := by
  induction n with
  | zero => intro a ha _; simp [ha 0]
  | succ n ih =>
    intro a ha hanti
    obtain ⟨h1, h2⟩ := ih (fun j => a (j + 1)) (fun j => ha _) (fun j => hanti _)
    rw [sum_range_succ']
    have : ∑ j ∈ range n, (-1 : ℝ) ^ (j + 1) * a (j + 1) =
        -∑ j ∈ range n, (-1) ^ j * a (j + 1) := by
      rw [← sum_neg_distrib]; apply sum_congr rfl; intro j _; ring
    rw [this]
    simp only [pow_zero, one_mul]
    have := hanti 0
    constructor <;> linarith

/-! ### The coefficient sum `T(K, s, r)` -/

/-- `T = ∑_{j ≤ r} (-1)^j C(K,j) C(s, 2r-2j)`. -/
noncomputable def Tsum (K s r : ℕ) : ℝ :=
  ∑ j ∈ range (r + 1), (-1) ^ j * ((K.choose j : ℝ) * (s.choose (2 * r - 2 * j) : ℝ))

/-- Case 1: `s ≥ 2r` and `(s - 2r)² ≥ 4r²M` with `2K ≤ M`: `T ≥ 0`. -/
theorem Tsum_nonneg_case1 (K s r M : ℕ) (hKM : 2 * K ≤ M) (hs : 2 * r ≤ s)
    (hbig : 4 * r ^ 2 * M ≤ (s - 2 * r) ^ 2) : 0 ≤ Tsum K s r := by
  let a : ℕ → ℝ := fun j => if j ≤ r then (K.choose j : ℝ) * (s.choose (2 * r - 2 * j) : ℝ) else 0
  have ha : ∀ j, 0 ≤ a j := by intro j; simp only [a]; split_ifs <;> positivity
  have hanti : ∀ j, a (j + 1) ≤ a j := by
    intro j
    simp only [a]
    by_cases hj : j + 1 ≤ r
    · rw [ite_eq_left hj, ite_eq_left (by omega)]
      -- ratio identity
      set i := 2 * r - 2 * j with hi
      have hi2 : 2 ≤ i := by omega
      have hi' : 2 * r - 2 * (j + 1) = i - 2 := by omega
      rw [hi']
      have e1 : (K.choose (j + 1) : ℝ) * (j + 1) = K.choose j * ((K : ℝ) - j) := by
        have := Nat.choose_succ_right_eq K j
        rcases le_or_gt j K with hjK | hjK
        · have : ((K.choose (j + 1) * (j + 1) : ℕ) : ℝ) = ((K.choose j * (K - j) : ℕ) : ℝ) := by
            rw [this]
          push_cast [Nat.cast_sub hjK] at this; linarith
        · rw [Nat.choose_eq_zero_of_lt hjK, Nat.choose_eq_zero_of_lt (by omega)]; simp
      -- `C(s,i-2) (s-i+2)(s-i+1) = C(s,i) i (i-1)`
      have e2 : (s.choose (i - 2) : ℝ) * ((s - i + 2 : ℕ) * (s - i + 1 : ℕ)) =
          s.choose i * ((i : ℝ) * (i - 1 : ℕ)) := by
        have h1 := Nat.choose_succ_right_eq s (i - 2)
        have h2 := Nat.choose_succ_right_eq s (i - 1)
        have hi1 : i - 2 + 1 = i - 1 := by omega
        have hi1' : i - 1 + 1 = i := by omega
        rw [hi1] at h1; rw [hi1'] at h2
        have hsi : i ≤ s := by omega
        have e3 : s - (i - 2) = s - i + 2 := by omega
        have e4 : s - (i - 1) = s - i + 1 := by omega
        rw [e3] at h1; rw [e4] at h2
        have : s.choose (i - 2) * ((s - i + 2) * (s - i + 1)) = s.choose i * (i * (i - 1)) := by
          calc s.choose (i - 2) * ((s - i + 2) * (s - i + 1))
              = (s.choose (i - 2) * (s - i + 2)) * (s - i + 1) := by ring
            _ = (s.choose (i - 1) * (i - 1)) * (s - i + 1) := by rw [h1]
            _ = (s.choose (i - 1) * (s - i + 1)) * (i - 1) := by ring
            _ = (s.choose i * i) * (i - 1) := by rw [h2]
            _ = s.choose i * (i * (i - 1)) := by ring
        exact_mod_cast this
      -- the inequality `(K - j) i (i-1) ≤ (j+1)(s-i+2)(s-i+1)`
      have hR : 0 < ((s - i + 2 : ℕ) : ℝ) * ((s - i + 1 : ℕ) : ℝ) := by positivity
      have key : ((K : ℝ) - j) * ((i : ℝ) * (i - 1 : ℕ)) ≤
          ((j : ℝ) + 1) * (((s - i + 2 : ℕ) : ℝ) * ((s - i + 1 : ℕ) : ℝ)) := by
        have hKr : ((K : ℝ) - j) ≤ (M : ℝ) / 2 := by
          have : (2 * K : ℝ) ≤ M := by exact_mod_cast hKM
          have : (0 : ℝ) ≤ j := by positivity
          linarith
        have hir : (i : ℝ) * ((i - 1 : ℕ) : ℝ) ≤ 4 * (r : ℝ) ^ 2 := by
          have : i * (i - 1) ≤ 4 * r ^ 2 := by
            have : i ≤ 2 * r := by omega
            calc i * (i - 1) ≤ (2 * r) * (2 * r) := Nat.mul_le_mul this (by omega)
              _ = 4 * r ^ 2 := by ring
          exact_mod_cast this
        have hsr : ((s - 2 * r : ℕ) : ℝ) ^ 2 ≤ ((s - i + 2 : ℕ) : ℝ) * ((s - i + 1 : ℕ) : ℝ) := by
          rw [sq]
          apply mul_le_mul <;> [exact_mod_cast (by omega); exact_mod_cast (by omega);
            positivity; positivity]
        have hbig' : 4 * (r : ℝ) ^ 2 * M ≤ ((s - 2 * r : ℕ) : ℝ) ^ 2 := by exact_mod_cast hbig
        have hKj0 : (0 : ℝ) ≤ (i : ℝ) * ((i - 1 : ℕ) : ℝ) := by positivity
        rcases le_or_gt ((K : ℝ) - j) 0 with hneg | hpos
        · have : ((K : ℝ) - j) * ((i : ℝ) * (i - 1 : ℕ)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hneg hKj0
          have : 0 ≤ ((j : ℝ) + 1) * (((s - i + 2 : ℕ) : ℝ) * ((s - i + 1 : ℕ) : ℝ)) := by
            positivity
          linarith
        · calc ((K : ℝ) - j) * ((i : ℝ) * (i - 1 : ℕ)) ≤ (M / 2) * (4 * r ^ 2) :=
                mul_le_mul hKr hir hKj0 (by positivity)
            _ = (4 * r ^ 2 * M) / 2 := by ring
            _ ≤ ((s - 2 * r : ℕ) : ℝ) ^ 2 := by
                have : (0 : ℝ) ≤ 4 * r ^ 2 * M := by positivity
                linarith
            _ ≤ ((s - i + 2 : ℕ) : ℝ) * ((s - i + 1 : ℕ) : ℝ) := hsr
            _ ≤ ((j : ℝ) + 1) * (((s - i + 2 : ℕ) : ℝ) * ((s - i + 1 : ℕ) : ℝ)) := by
                have : (1 : ℝ) ≤ j + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
                nlinarith
      -- combine: `a_{j+1} R ≤ a_j R`
      have hprod : (K.choose (j + 1) : ℝ) * (s.choose (i - 2) : ℝ) *
          (((j : ℝ) + 1) * (((s - i + 2 : ℕ) : ℝ) * ((s - i + 1 : ℕ) : ℝ))) =
          (K.choose j : ℝ) * (s.choose i : ℝ) * (((K : ℝ) - j) * ((i : ℝ) * (i - 1 : ℕ))) := by
        calc _ = ((K.choose (j + 1) : ℝ) * (j + 1)) *
                ((s.choose (i - 2) : ℝ) * (((s - i + 2 : ℕ) : ℝ) * ((s - i + 1 : ℕ) : ℝ))) := by
                ring
          _ = _ := by rw [e1, e2]; ring
      have hc0 : (0 : ℝ) ≤ (K.choose j : ℝ) * (s.choose i : ℝ) := by positivity
      have hR' : 0 < ((j : ℝ) + 1) * (((s - i + 2 : ℕ) : ℝ) * ((s - i + 1 : ℕ) : ℝ)) := by
        have : (0 : ℝ) < j + 1 := by positivity
        positivity
      have : (K.choose (j + 1) : ℝ) * (s.choose (i - 2) : ℝ) *
          (((j : ℝ) + 1) * (((s - i + 2 : ℕ) : ℝ) * ((s - i + 1 : ℕ) : ℝ))) ≤
          (K.choose j : ℝ) * (s.choose i : ℝ) *
          (((j : ℝ) + 1) * (((s - i + 2 : ℕ) : ℝ) * ((s - i + 1 : ℕ) : ℝ))) := by
        rw [hprod]; exact mul_le_mul_of_nonneg_left key hc0
      exact le_of_mul_le_mul_right this hR'
    · simp only [hj, ite_false]
      split_ifs <;> positivity
  have := (alternating_sum_bounds (r + 1) a ha hanti).1
  unfold Tsum
  convert this using 2 with j hj
  simp only [a, ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hj))]

/-- Case 2: `s² ≤ 9 r² M`, `K ≤ M`: `|T| ≤ M^r e^{3r+1}`. -/
theorem Tsum_abs_case2 (K s r M : ℕ) (hKM : K ≤ M) (hs : s ^ 2 ≤ 9 * r ^ 2 * M) :
    |Tsum K s r| ≤ (M : ℝ) ^ r * exp (3 * r + 1) := by
  unfold Tsum
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ range (r + 1),
      |(-1 : ℝ) ^ j * ((K.choose j : ℝ) * (s.choose (2 * r - 2 * j) : ℝ))| ≤
        (M : ℝ) ^ r * (1 / j ! * exp (3 * r)) := by
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
    set i := 2 * r - 2 * j
    have h1 : (K.choose j : ℝ) ≤ (K : ℝ) ^ j / j ! := Nat.choose_le_pow_div j K
    have h2 : (s.choose i : ℝ) ≤ (s : ℝ) ^ i / i ! := Nat.choose_le_pow_div i s
    -- `s^i ≤ (3r)^i M^{r-j}`
    have h3 : (s : ℝ) ^ i ≤ (3 * r : ℝ) ^ i * (M : ℝ) ^ (r - j) := by
      have hi : i = 2 * (r - j) := by omega
      rw [hi, pow_mul, pow_mul, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have : ((s ^ 2 : ℕ) : ℝ) ≤ ((9 * r ^ 2 * M : ℕ) : ℝ) := by exact_mod_cast hs
      push_cast at this; nlinarith
    have h4 : (K : ℝ) ^ j ≤ (M : ℝ) ^ j :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hKM) j
    have h5 : (3 * r : ℝ) ^ i / i ! ≤ exp (3 * r) :=
        Real.pow_div_factorial_le_exp _ (by positivity) i
    calc (K.choose j : ℝ) * (s.choose i : ℝ) ≤ ((K : ℝ) ^ j / j !) * ((s : ℝ) ^ i / i !) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ ((M : ℝ) ^ j / j !) * ((3 * r : ℝ) ^ i * (M : ℝ) ^ (r - j) / i !) := by
          gcongr
      _ = (M : ℝ) ^ r * (1 / j ! * ((3 * r : ℝ) ^ i / i !)) := by
          rw [show (M : ℝ) ^ r = (M : ℝ) ^ j * (M : ℝ) ^ (r - j) by
            rw [← pow_add, Nat.add_sub_cancel' hjr]]
          ring
      _ ≤ (M : ℝ) ^ r * (1 / j ! * exp (3 * r)) := by gcongr
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, ← sum_mul]
  have hsum : ∑ j ∈ range (r + 1), (1 : ℝ) / j ! ≤ exp 1 := by
    have := sum_le_exp_of_nonneg (x := 1) (by norm_num) (r + 1)
    simpa using this
  rw [show (3 * r + 1 : ℝ) = 1 + 3 * r by ring, exp_add]
  gcongr

/-- `T ≥ -M^r e^{3r+1}` whenever `2K + s = M`, `M ≥ 16`. -/
theorem Tsum_lower (K s r M : ℕ) (hM : 2 * K + s = M) (hM16 : 16 ≤ M) :
    -((M : ℝ) ^ r * exp (3 * r + 1)) ≤ Tsum K s r := by
  by_cases hcase : 2 * r ≤ s ∧ 4 * r ^ 2 * M ≤ (s - 2 * r) ^ 2
  · have := Tsum_nonneg_case1 K s r M (by omega) hcase.1 hcase.2
    have : 0 ≤ (M : ℝ) ^ r * exp (3 * r + 1) := by positivity
    linarith
  · have hs : s ^ 2 ≤ 9 * r ^ 2 * M := by
      by_contra hcon
      push Not at hcon
      apply hcase
      -- from `s² > 9r²M ≥ 144 r²` we get `s > 3r·4 ≥ 2r`, and `(s-2r)² ≥ 4r²M`.
      have hsr : 2 * r ≤ s := by nlinarith
      refine ⟨hsr, ?_⟩
      -- work in ℝ: `s > 3r√M`, `√M ≥ 4`
      have hMr : (16 : ℝ) ≤ M := by exact_mod_cast hM16
      set q := Real.sqrt M
      have hq : q ^ 2 = M := Real.sq_sqrt (by positivity)
      have hq4 : 4 ≤ q := by
        rw [show (4 : ℝ) = Real.sqrt 16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hMr
      have hcon' : (9 * r ^ 2 * M : ℝ) < (s : ℝ) ^ 2 := by exact_mod_cast hcon
      have hs3 : 3 * r * q < s := by
        have : (3 * r * q) ^ 2 < (s : ℝ) ^ 2 := by rw [mul_pow, hq]; nlinarith
        exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity)
            (by norm_num : (2 : ℕ) ≠ 0)).1 this
      have hsub : ((s - 2 * r : ℕ) : ℝ) = s - 2 * r := by push_cast [Nat.cast_sub hsr]; ring
      have : (4 * r ^ 2 * M : ℝ) ≤ ((s - 2 * r : ℕ) : ℝ) ^ 2 := by
        rw [hsub]
        have h2 : 2 * r * q ≤ s - 2 * r := by nlinarith
        have : (2 * r * q) ^ 2 ≤ ((s : ℝ) - 2 * r) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
        rw [mul_pow, mul_pow, hq] at this; linarith
      exact_mod_cast this
    have := Tsum_abs_case2 K s r M (by omega) hs
    have := neg_abs_le (Tsum K s r)
    linarith

/-! ### From `∏(1 + wᵢ Z)` to `T` -/

/-- Coefficients of `∏(1 + wᵢ X)` are the elementary symmetric sums. -/
theorem coeff_prod_one_add {ι : Type*} [DecidableEq ι] (Q : Finset ι) (w : ι → ℤ) (k : ℕ) :
    (∏ i ∈ Q, (C (w i) * X + 1)).coeff k = ∑ U ∈ Q.powersetCard k, ∏ i ∈ U, w i := by
  rw [prod_add, finsetSum_coeff, powersetCard_eq_filter, sum_filter]
  apply sum_congr rfl
  intro U _
  simp only [prod_const_one, mul_one, prod_mul_distrib, prod_const, ← map_prod, coeff_C_mul,
    coeff_X_pow]
  split_ifs with h1 h2 h2 <;> simp_all [eq_comm]

/-- `∏(1 + wᵢ X) = (1+X)^a (1-X)^b` for `w ∈ {±1}`. -/
theorem prod_pm_one {ι : Type*} [DecidableEq ι] (Q : Finset ι) (w : ι → ℤ)
    (hw : ∀ i ∈ Q, w i = 1 ∨ w i = -1) :
    ∏ i ∈ Q, (C (w i) * X + 1) =
      (X + 1) ^ (Q.filter fun i => w i = 1).card * (1 - X) ^
          (Q.filter fun i => ¬ w i = 1).card := by
  rw [← prod_filter_mul_prod_filter_not Q (fun i => w i = 1)]
  congr 1
  · rw [← prod_const]; apply prod_congr rfl; intro i hi
    rw [(mem_filter.1 hi).2]; simp
  · rw [← prod_const]; apply prod_congr rfl; intro i hi
    have := (mem_filter.1 hi)
    rcases hw i this.1 with h | h
    · exact absurd h this.2
    · rw [h]; simp; ring

/-- Coefficient `2r` of `(1 - X²)^K (1 + εX)^s` with `ε = ±1`. -/
theorem coeff_two_r (K s r : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    (((1 - X ^ 2) ^ K * (C ε * X + 1) ^ s : ℤ[X]).coeff (2 * r) : ℝ) = Tsum K s r := by
  have hA : (1 - X ^ 2 : ℤ[X]) ^ K =
      ∑ j ∈ range (K + 1), C ((-1) ^ j * (K.choose j : ℤ)) * X ^ (2 * j) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    apply sum_congr rfl; intro j _
    rw [one_pow, mul_one, neg_pow, ← pow_mul, mul_comm 2 j]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
  have hB : (C ε * X + 1 : ℤ[X]) ^ s =
      ∑ i ∈ range (s + 1), C (ε ^ i * (s.choose i : ℤ)) * X ^ i := by
    rw [add_pow]
    apply sum_congr rfl; intro i _
    rw [one_pow, mul_one, mul_pow]
    simp only [map_mul, map_pow, map_natCast]; ring
  rw [hA, hB, sum_mul_sum, finsetSum_coeff]
  simp_rw [finsetSum_coeff]
  have hterm : ∀ j i, (C ((-1) ^ j * (K.choose j : ℤ)) * X ^ (2 * j) *
      (C (ε ^ i * (s.choose i : ℤ)) * X ^ i)).coeff (2 * r) =
      if 2 * j + i = 2 * r then (-1) ^ j * (K.choose j : ℤ) * (ε ^ i * s.choose i) else 0 := by
    intro j i
    rw [show C ((-1) ^ j * (K.choose j : ℤ)) * X ^ (2 * j) * (C (ε ^ i * (s.choose i : ℤ)) * X ^ i)
        = C ((-1) ^ j * (K.choose j : ℤ) * (ε ^ i * s.choose i)) * X ^ (2 * j + i) by
      rw [pow_add]; simp only [map_mul]; ring]
    rw [coeff_C_mul_X_pow]
    split_ifs <;> simp_all [eq_comm]
  simp_rw [hterm]
  -- inner sum over `i` collapses to `i = 2r - 2j` (when `j ≤ r`)
  have hinner : ∀ j ∈ range (K + 1), (∑ i ∈ range (s + 1),
      (if 2 * j + i = 2 * r then (-1) ^ j * (K.choose j : ℤ) * (ε ^ i * s.choose i) else 0)) =
      if j ≤ r then (-1) ^ j * (K.choose j : ℤ) * (s.choose (2 * r - 2 * j)) else 0 := by
    intro j _
    split_ifs with hjr
    · rw [sum_eq_single (2 * r - 2 * j)]
      · rw [ite_eq_left (by omega)]
        have : ε ^ (2 * r - 2 * j) = 1 := by
          rw [show 2 * r - 2 * j = 2 * (r - j) by omega, pow_mul]
          rcases hε with h | h <;> simp [h]
        rw [this, one_mul]
      · intro i _ hi; rw [ite_eq_right (by omega)]
      · intro hi
        rw [ite_eq_left (by omega)]
        have : s < 2 * r - 2 * j := by simp at hi; omega
        simp [Nat.choose_eq_zero_of_lt this]
    · apply sum_eq_zero; intro i _; rw [ite_eq_right (by omega)]
  rw [sum_congr rfl hinner, ← sum_filter]
  unfold Tsum
  push_cast
  -- both sides are sums of the same terms over `j ≤ min(K, r)` (extra terms vanish)
  have hL : ∑ j ∈ (range (K + 1)).filter (· ≤ r),
      ((-1) ^ j * (K.choose j : ℝ) * (s.choose (2 * r - 2 * j) : ℝ)) =
      ∑ j ∈ range (r + 1), ((-1) ^ j * (K.choose j : ℝ) * (s.choose (2 * r - 2 * j) : ℝ)) := by
    apply sum_subset_zero_on_sdiff
    · intro j hj; simp only [mem_filter, mem_range] at hj ⊢; omega
    · intro j hj
      simp only [mem_sdiff, mem_filter, mem_range, not_and, not_le] at hj
      have : K < j := by
        by_contra h; push Not at h; exact absurd (hj.2 (by omega)) (by omega)
      simp [Nat.choose_eq_zero_of_lt this]
    · intros; rfl
  rw [hL]
  apply sum_congr rfl; intro j _; ring

/-- **`e_{2r}(w) ≥ -M^r e^{3r+1}`** for `w : Q → {±1}`, `|Q| = M ≥ 16`. -/
theorem esymm_lower_bound {ι : Type*} [DecidableEq ι] (Q : Finset ι) (w : ι → ℤ)
    (hw : ∀ i ∈ Q, w i = 1 ∨ w i = -1) (r : ℕ) (hM : 16 ≤ Q.card) :
    -((Q.card : ℝ) ^ r * exp (3 * r + 1)) ≤
      ((∑ U ∈ Q.powersetCard (2 * r), ∏ i ∈ U, w i : ℤ) : ℝ) := by
  rw [← coeff_prod_one_add, prod_pm_one Q w hw]
  set a := (Q.filter fun i => w i = 1).card
  set b := (Q.filter fun i => ¬ w i = 1).card
  have hab : a + b = Q.card := card_filter_add_card_filter_not _
  rcases le_total b a with h | h
  · -- `(X+1)^a (1-X)^b = (1-X²)^b (X+1)^{a-b}`
    have : (X + 1 : ℤ[X]) ^ a * (1 - X) ^ b = (1 - X ^ 2) ^ b * (C 1 * X + 1) ^ (a - b) := by
      rw [show a = b + (a - b) by omega, pow_add, Nat.add_sub_cancel_left]
      simp only [map_one, one_mul]
      rw [show (1 - X ^ 2 : ℤ[X]) = (X + 1) * (1 - X) by ring, mul_pow]; ring
    rw [this, coeff_two_r b (a - b) r 1 (Or.inl rfl)]
    exact Tsum_lower b (a - b) r Q.card (by omega) hM
  · have : (X + 1 : ℤ[X]) ^ a * (1 - X) ^ b = (1 - X ^ 2) ^ a * (C (-1) * X + 1) ^ (b - a) := by
      rw [show b = a + (b - a) by omega, pow_add, Nat.add_sub_cancel_left]
      simp only [map_neg, map_one, neg_mul, one_mul]
      rw [show (1 - X ^ 2 : ℤ[X]) = (X + 1) * (1 - X) by ring, mul_pow]; ring
    rw [this, coeff_two_r a (b - a) r (-1) (Or.inr rfl)]
    exact Tsum_lower a (b - a) r Q.card (by omega) hM

end IntegerFactorization
