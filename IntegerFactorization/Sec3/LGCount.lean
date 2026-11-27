import Mathlib.Data.Nat.Size
import IntegerFactorization.Lattice2

/-!
# Lagrange–Gauss: iteration count (Prop. 2.3(1), PDF pp. 7–9, cost half)

`lgIter w₁ w₂` is the number of passes of the loop of `lagrangeGaussAux`. It is at most
`2 · size(‖w₁‖²) + 1` (every three consecutive passes at least halve `‖w₁‖²`).
-/

namespace IntegerFactorization

/-- Number of loop passes of `lagrangeGaussAux w₁ w₂`. -/
def lgIter (w₁ w₂ : ℤ × ℤ) : ℕ :=
  if _hw : w₁ = 0 then 0
  else
    if _h : nsq w₁ ≤ nsq (sizeReduce w₁ w₂) then 1
    else
      if _hw' : sizeReduce w₁ w₂ = 0 then 1
      else 1 + lgIter (sizeReduce w₁ w₂) w₁
termination_by (nsq w₁).toNat
decreasing_by
  have := nsq_nonneg (sizeReduce w₁ w₂)
  push Not at _h
  omega

/-- The loop continues at `(w₁, w₂)`. -/
def LgCont (w₁ w₂ : ℤ × ℤ) : Prop :=
  nsq (sizeReduce w₁ w₂) < nsq w₁ ∧ sizeReduce w₁ w₂ ≠ 0

theorem lgIter_of_cont {w₁ w₂ : ℤ × ℤ} (hw : w₁ ≠ 0) (h : LgCont w₁ w₂) :
    lgIter w₁ w₂ = 1 + lgIter (sizeReduce w₁ w₂) w₁ := by
  rw [lgIter]
  simp [hw, not_le.2 h.1, h.2]

theorem lgIter_of_not_cont {w₁ w₂ : ℤ × ℤ} (hw : w₁ ≠ 0) (h : ¬ LgCont w₁ w₂) :
    lgIter w₁ w₂ = 1 := by
  rw [lgIter]
  by_cases h1 : nsq w₁ ≤ nsq (sizeReduce w₁ w₂)
  · simp [hw, h1]
  · have : sizeReduce w₁ w₂ = 0 := by
      by_contra h2; exact h ⟨not_le.1 h1, h2⟩
    simp [hw, this]

theorem aux_of_cont {w₁ w₂ : ℤ × ℤ} (hw : w₁ ≠ 0) (h : LgCont w₁ w₂) :
    lagrangeGaussAux w₁ w₂ = lagrangeGaussAux (sizeReduce w₁ w₂) w₁ := by
  rw [lagrangeGaussAux.eq_1]
  simp [hw, not_le.2 h.1, h.2]

theorem aux_of_not_cont {w₁ w₂ : ℤ × ℤ} (hw : w₁ ≠ 0) (h : ¬ LgCont w₁ w₂) :
    lagrangeGaussAux w₁ w₂ = (w₁, sizeReduce w₁ w₂) := by
  rw [lagrangeGaussAux.eq_1]
  by_cases h1 : nsq w₁ ≤ nsq (sizeReduce w₁ w₂)
  · simp [hw, h1]
  · have : sizeReduce w₁ w₂ = 0 := by
      by_contra h2; exact h ⟨not_le.1 h1, h2⟩
    simp [hw, h1, this]

theorem lgIter_pos {w₁ w₂ : ℤ × ℤ} (hw : w₁ ≠ 0) : 1 ≤ lgIter w₁ w₂ := by
  by_cases h : LgCont w₁ w₂
  · rw [lgIter_of_cont hw h]; omega
  · rw [lgIter_of_not_cont hw h]

theorem nsq_pos_of_ne {w : ℤ × ℤ} (hw : w ≠ 0) : 0 < nsq w :=
  lt_of_le_of_ne (nsq_nonneg _) (fun h => hw (nsq_eq_zero.1 h.symm))

theorem quad_ge (a b x : ℤ) (ha : 0 ≤ a) (hx : 2 ≤ |x|) (hb : 2 * |b| ≤ a) :
    2 * a ≤ x ^ 2 * a + 2 * x * b := by
  rcases le_or_gt 0 x with h3 | h3
  · rw [abs_of_nonneg h3] at hx
    have : -a ≤ 2 * b := by have := neg_abs_le b; linarith
    nlinarith [mul_le_mul_of_nonneg_left this h3,
      mul_nonneg (mul_nonneg (by omega : (0 : ℤ) ≤ x - 2) (by omega : (0 : ℤ) ≤ x + 1)) ha]
  · rw [abs_of_neg h3] at hx
    have : 2 * b ≤ a := by have := le_abs_self b; linarith
    nlinarith [mul_le_mul_of_nonneg_left this (by omega : (0 : ℤ) ≤ -x),
      mul_nonneg (mul_nonneg (by omega : (0 : ℤ) ≤ -x - 2) (by omega : (0 : ℤ) ≤ -x + 1)) ha]

/-- The three-pass halving: if `P = kQ + R`, `Q = k'R + T` with both size-reduced and norms
strictly decreasing from `Q` on, then `2‖R‖² < ‖P‖²`. -/
theorem halving (P Q R T : ℤ × ℤ) (k k' : ℤ) (hPQ : nsq Q ≤ nsq P) (hR : nsq R < nsq Q)
    (hT : nsq T < nsq R) (hT0 : 0 < nsq T) (hk : P = k • Q + R) (hk' : Q = k' • R + T)
    (h1 : 2 * |ip Q R| ≤ nsq Q) (h2 : 2 * |ip R T| ≤ nsq R) : 2 * nsq R < nsq P := by
  have eP : nsq P = k ^ 2 * nsq Q + 2 * k * ip Q R + nsq R := by
    rw [hk]
    simp only [nsq, ip, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have eQ : nsq Q = k' ^ 2 * nsq R + 2 * k' * ip R T + nsq T := by
    rw [hk']
    simp only [nsq, ip, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    rw [hk] at hPQ; omega
  have hk0' : k' ≠ 0 := by
    rintro rfl
    simp at hk'
    rw [hk'] at hR; omega
  rcases le_or_gt 2 |k| with hk2 | hk2
  · have := quad_ge (nsq Q) (ip Q R) k (nsq_nonneg Q) hk2 h1
    omega
  · have hk1 : k = 1 ∨ k = -1 := by
      rcases abs_cases k with ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right] <;> omega
    rcases le_or_gt 2 |k'| with hk2' | hk2'
    · have := quad_ge (nsq R) (ip R T) k' (nsq_nonneg R) hk2' h2
      omega
    · have hk1' : k' = 1 ∨ k' = -1 := by
        rcases abs_cases k' with ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right] <;> omega
      have key : P = (k * k' + 1) • R + k • T := by
        rw [hk, hk']; simp only [smul_add, smul_smul]; rw [add_smul, one_smul]; abel
      rcases hk1 with rfl | rfl <;> rcases hk1' with rfl | rfl
      · have e : P = (2 : ℤ) • R + (1 : ℤ) • T := by simpa using key
        have : nsq P = 4 * nsq R + 4 * ip R T + nsq T := by
          rw [e, nsq_comb]; simp [ip, nsq]
        have := neg_abs_le (ip R T)
        omega
      · have e : P = T := by simpa using key
        rw [e] at hPQ; omega
      · have e : P = -T := by simpa using key
        have : nsq P = nsq T := by rw [e]; simp [nsq]
        omega
      · have e : P = (2 : ℤ) • R + (-1 : ℤ) • T := by simpa using key
        have : nsq P = 4 * nsq R - 4 * ip R T + nsq T := by
          rw [e, nsq_comb]; simp [ip, nsq]; ring
        have := le_abs_self (ip R T)
        omega

theorem sizeReduce_eq (w₁ w₂ : ℤ × ℤ) :
    w₂ = roundDiv (ip w₁ w₂) (nsq w₁) • w₁ + sizeReduce w₁ w₂ := by
  simp [sizeReduce]

theorem size_half {m n : ℕ} (h : 2 * m < n) : Nat.size m + 1 ≤ Nat.size n := by
  have h1 : n < 2 ^ Nat.size n := Nat.lt_size_self n
  have hn : 1 ≤ Nat.size n := by
    rcases Nat.eq_zero_or_pos (Nat.size n) with h0 | h0
    · rw [h0] at h1; simp at h1; omega
    · exact h0
  have : m < 2 ^ (Nat.size n - 1) := by
    have : 2 ^ Nat.size n = 2 * 2 ^ (Nat.size n - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have := Nat.size_le.2 this
  omega

/-- Iteration bound: the loop of `lagrangeGaussAux` makes at most `2 · size(‖w₁‖²) + 1` passes
(the invariant `‖w₁‖² ≤ ‖w₂‖²` holds on entry from `lagrangeGauss` and is preserved). -/
theorem lgIter_le (n : ℕ) : ∀ w₁ w₂ : ℤ × ℤ, (nsq w₁).toNat = n → w₁ ≠ 0 → nsq w₁ ≤ nsq w₂ →
    lgIter w₁ w₂ ≤ 2 * Nat.size n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w₁ w₂ hn hw hle
  have hpos := nsq_pos_of_ne hw
  have hn1 : 1 ≤ Nat.size n := by
    have : 0 < n := by omega
    exact Nat.size_pos.2 this
  by_cases c0 : LgCont w₁ w₂
  · rw [lgIter_of_cont hw c0]
    set w₃ := sizeReduce w₁ w₂ with hw3
    have hw3ne : w₃ ≠ 0 := c0.2
    have l3 : nsq w₃ < nsq w₁ := c0.1
    by_cases c1 : LgCont w₃ w₁
    swap
    · rw [lgIter_of_not_cont hw3ne c1]; omega
    rw [lgIter_of_cont hw3ne c1]
    set w₄ := sizeReduce w₃ w₁ with hw4
    have hw4ne : w₄ ≠ 0 := c1.2
    have l4 : nsq w₄ < nsq w₃ := c1.1
    by_cases c2 : LgCont w₄ w₃
    swap
    · rw [lgIter_of_not_cont hw4ne c2]; omega
    have hnext := ih (nsq w₄).toNat (by have := nsq_nonneg w₄; omega) w₄ w₃ rfl hw4ne l4.le
    have hhalf := halving w₁ w₃ w₄ (sizeReduce w₄ w₃)
      (roundDiv (ip w₃ w₁) (nsq w₃)) (roundDiv (ip w₄ w₃) (nsq w₄)) l3.le l4 c2.1
      (nsq_pos_of_ne c2.2)
      (sizeReduce_eq w₃ w₁) (sizeReduce_eq w₄ w₃) (sizeReduce_ip_le w₃ w₁ hw3ne)
      (sizeReduce_ip_le w₄ w₃ hw4ne)
    have hm : 2 * (nsq w₄).toNat < n := by
      have := nsq_nonneg w₄; omega
    have := size_half hm
    omega
  · rw [lgIter_of_not_cont hw c0]; omega

end IntegerFactorization
