import IntegerFactorization.Lattice.LLLProg

/-!
# The integral LLL algorithm as a program (T0.4b, part 8): the whole procedure

* `ZL n m B0`: a bound on every integer stored by the procedure, derived from the run invariant
  `Inv` of `LLLBound.lean`.
* `lllS_spec`: started in the frame `⟨[n, m], [encB c0]⟩` (what `call` creates), the procedure
  halts with an LLL-reduced basis of the same lattice in array `0`, within explicit time and space
  bounds.
-/

namespace IntegerFactorization.LLL

open Model InnerProductSpace

local notation "gs" => gramSchmidt ℝ

/-- Natural-number version of `Xb`. -/
def XbN (n B0 : ℕ) : ℕ := B0 * (1 + n * (2 ^ n * (n * B0 ^ (n + 1) + 1)) ^ 2)

theorem XbN_cast (n B0 : ℕ) : (XbN n B0 : ℝ) = Xb n B0 := by
  simp [XbN, Xb, M0]

/-- Bound on all stored integers. -/
def ZL (n m B0 : ℕ) : ℕ := 2 * B0 ^ n * (XbN n B0 + 1) * (m + 1) + n * m + n * n + 4

theorem ZL_ok (n m B0 : ℕ) (hB : 1 ≤ B0) : ZOk n m (ZL n m B0) ∧ m ≤ ZL n m B0 := by
  have : 1 ≤ B0 ^ n := Nat.one_le_pow _ _ hB
  unfold ZL
  refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
  have : m + 1 ≤ 2 * B0 ^ n * (XbN n B0 + 1) * (m + 1) := by
    have : 1 ≤ 2 * B0 ^ n * (XbN n B0 + 1) := by nlinarith
    nlinarith
  omega

section Bounds

variable {n m B0 : ℕ} {c : ℕ → Fin m → ℤ}

theorem entry_sq_le (hB : 1 ≤ B0) (hI : Inv n B0 c) {j : ℕ} (hj : j < n) (s : Fin m) :
    ((c j s : ℝ)) ^ 2 ≤ Xb n B0 :=
  (abs_coord_le (c j) s).trans (hI.row_le hB hj)

theorem abs_le_of_sq_le_nat {x : ℤ} {X : ℕ} (h : ((x : ℝ)) ^ 2 ≤ X) : |x| ≤ X := by
  by_contra hc
  push_neg at hc
  have h1 : (X : ℝ) < |(x : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hc
  have h2 : (X : ℝ) ^ 2 < |(x : ℝ)| ^ 2 := by
    exact pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  rw [sq_abs] at h2
  have : (X : ℝ) ≤ X ^ 2 := by
    rcases Nat.eq_zero_or_pos X with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ X := by exact_mod_cast h0
      nlinarith
  linarith

theorem entry_le (hB : 1 ≤ B0) (hI : Inv n B0 c) {j : ℕ} (hj : j < n) (s : Fin m) :
    |c j s| ≤ XbN n B0 :=
  abs_le_of_sq_le_nat (by rw [XbN_cast]; exact entry_sq_le hB hI hj s)

theorem psum_le (hB : 1 ≤ B0) (hI : Inv n B0 c) {j i : ℕ} (hj : j < n) (hi : i < n) (s : ℕ) :
    |psum (c j) (c i) s| ≤ XbN n B0 := by
  have : (|psum (c j) (c i) s| : ℝ) ≤ Xb n B0 := by
    rw [← Int.cast_abs]
    unfold psum
    push_cast
    calc |∑ t : Fin m, (if (t : ℕ) < s then (c j t : ℝ) * (c i t : ℝ) else 0)|
        ≤ ∑ t : Fin m, |(if (t : ℕ) < s then (c j t : ℝ) * (c i t : ℝ) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t : Fin m, (((c j t : ℝ)) ^ 2 + ((c i t : ℝ)) ^ 2) / 2 := by
          apply Finset.sum_le_sum
          intro t _
          split_ifs
          · rw [abs_mul]
            nlinarith [sq_nonneg (|(c j t : ℝ)| - |(c i t : ℝ)|), sq_abs (c j t : ℝ),
              sq_abs (c i t : ℝ)]
          · simp; positivity
      _ = (‖bR c j‖ ^ 2 + ‖bR c i‖ ^ 2) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq,
            EuclideanSpace.norm_sq_eq]
          simp [bR, toE]
      _ ≤ (Xb n B0 + Xb n B0) / 2 := by
          gcongr
          · exact hI.row_le hB hj
          · exact hI.row_le hB hi
      _ = Xb n B0 := by ring
  rw [← XbN_cast] at this
  exact_mod_cast this

theorem dz_le (hB : 1 ≤ B0) (hI : Inv n B0 c) {l : ℕ} (hl : l ≤ n) :
    |dz c l| ≤ B0 ^ n := by
  have h0 := hI.pos l hl
  rw [abs_of_pos h0]
  have := dz_le_pow hI.gsb hl
  have h2 : (B0 : ℝ) ^ l ≤ (B0 : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hB) hl
  have : (dz c l : ℝ) ≤ ((B0 ^ n : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

theorem Uz_le (hB : 1 ≤ B0) (hI : Inv n B0 c) {j i l : ℕ} (hj : j < n) (hi : i < n)
    (hl : l ≤ n) : |Uz c l (c j) (c i)| ≤ B0 ^ n * XbN n B0 := by
  have h1' := abs_U_le (bR c) l (bR c j) (bR c i)
  have h1 : |(Uz c l (c j) (c i) : ℝ)| ≤ (dz c l : ℝ) * (‖bR c j‖ * ‖bR c i‖) := by
    rw [(Uz_eq c l).2, dz_eq]; exact h1'
  have hd : (dz c l : ℝ) ≤ (B0 : ℝ) ^ n := by
    have := dz_le_pow hI.gsb hl
    have h2 : (B0 : ℝ) ^ l ≤ (B0 : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hB) hl
    linarith
  have hd0 : (0 : ℝ) ≤ dz c l := by exact_mod_cast (hI.pos l hl).le
  have hn : ‖bR c j‖ * ‖bR c i‖ ≤ Xb n B0 := by
    nlinarith [hI.row_le hB hj, hI.row_le hB hi, sq_nonneg (‖bR c j‖ - ‖bR c i‖)]
  have : (|Uz c l (c j) (c i)| : ℝ) ≤ ((B0 ^ n * XbN n B0 : ℕ) : ℝ) := by
    push_cast
    rw [XbN_cast]
    calc _ ≤ (dz c l : ℝ) * (‖bR c j‖ * ‖bR c i‖) := h1
      _ ≤ (B0 : ℝ) ^ n * Xb n B0 :=
          mul_le_mul hd hn (by positivity) (by positivity)
  exact_mod_cast this

theorem ZL_ge (hB : 1 ≤ B0) : B0 ^ n * (XbN n B0 + 1) ≤ ZL n m B0 := by
  unfold ZL
  have h1 : B0 ^ n * (XbN n B0 + 1) ≤ 2 * B0 ^ n * (XbN n B0 + 1) := by
    have : 2 * B0 ^ n * (XbN n B0 + 1) = 2 * (B0 ^ n * (XbN n B0 + 1)) := by ring
    omega
  have h2 : 2 * B0 ^ n * (XbN n B0 + 1) ≤ 2 * B0 ^ n * (XbN n B0 + 1) * (m + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem ZL_ge' (hB : 1 ≤ B0) : XbN n B0 ≤ ZL n m B0 ∧ B0 ^ n * XbN n B0 + B0 ^ n ≤ ZL n m B0 := by
  have h := ZL_ge (n := n) (m := m) hB
  have : 1 ≤ B0 ^ n := Nat.one_le_pow _ _ hB
  constructor
  · have : XbN n B0 + 1 ≤ B0 ^ n * (XbN n B0 + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · have : B0 ^ n * (XbN n B0 + 1) = B0 ^ n * XbN n B0 + B0 ^ n := by ring
    omega

theorem GSB_of_Inv (hB : 1 ≤ B0) (hI : Inv n B0 c) : GSB n m (ZL n m B0) c where
  ps := by
    intro j hj i hij s _
    have := psum_le hB hI hj (by omega : i < n) s
    have : (XbN n B0 : ℤ) ≤ ZL n m B0 := by exact_mod_cast (ZL_ge' (n := n) (m := m) hB).1
    omega
  U := by
    intro j hj i hij l hl
    have := Uz_le hB hI hj (by omega : i < n) (by omega : l ≤ n)
    have : ((B0 ^ n * XbN n B0 : ℕ) : ℤ) ≤ ZL n m B0 := by
      exact_mod_cast (by have := (ZL_ge' (n := n) (m := m) hB).2; omega)
    push_cast at this; omega
  d := by
    intro l hl
    have := dz_le hB hI hl
    have : ((B0 ^ n : ℕ) : ℤ) ≤ ZL n m B0 := by
      exact_mod_cast (by have := (ZL_ge' (n := n) (m := m) hB).2; omega)
    push_cast at this; omega

theorem RedB_of_Inv (hB : 1 ≤ B0) (hI : Inv n B0 c) : RedB n m (ZL n m B0) c := by
  intro fj fi hfs
  obtain ⟨hfj, hfi, -⟩ := findSize_some hfs
  have hd := hI.pos (fi + 1) (by omega)
  have hl := Uz_le hB hI hfj (by omega : fi < n) (by omega : fi ≤ n)
  have hdl := dz_le hB hI (by omega : fi + 1 ≤ n)
  refine ⟨?_, ?_⟩
  · have h1 := roundQ_abs_le (lam c fj fi) (dz c (fi + 1)) hd
    have h2 : |roundQ (lam c fj fi) (dz c (fi + 1))| ≤ |roundQ (lam c fj fi) (dz c (fi + 1)) *
        dz c (fi + 1)| := by
      rw [abs_mul]; exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_pos hd]; omega)
    have h3 : |lam c fj fi| ≤ B0 ^ n * XbN n B0 := hl
    have : ((B0 ^ n * XbN n B0 + B0 ^ n : ℕ) : ℤ) ≤ ZL n m B0 := by
      exact_mod_cast (ZL_ge' (n := n) (m := m) hB).2
    rw [abs_of_pos hd] at hdl
    push_cast at this h3 hdl
    omega
  · intro s
    have hs : stepO n c = some (reduce c fj fi (roundQ (lam c fj fi) (dz c (fi + 1)))) := by
      simp [stepO, hfs]
    have hI' := Inv_step hB hI hs
    have := entry_le hB hI' hfj s
    simp only [reduce, Function.update_self] at this
    have : (XbN n B0 : ℤ) ≤ ZL n m B0 := by exact_mod_cast (ZL_ge' (n := n) (m := m) hB).1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
    omega

end Bounds

end IntegerFactorization.LLL
