import IntegerFactorization.Sec3.WeightProgSem
import IntegerFactorization.Sec3.RegKit

/-!
# The context of the evaluator program: size bounds

All registers of the evaluator are naturals below `Z = 2 ^ W` with `W = 20 (B + u₀ + 2)³`, where
`B` is the total bit length of the input.
-/

namespace IntegerFactorization.WP

open Finset WS
open scoped Nat

/-- The data of the input: the factorization word `fac`, `y₁ = y`, `u₀ = u` with bit lengths
at most `B`. -/
structure Ctx where
  fac : List ℤ
  y : ℕ
  u : ℕ
  B : ℕ
  hev : Even fac.length
  hP : ∀ j < fac.length / 2, (pl fac j).Prime
  hy : y < 2 ^ B
  hu : u < 2 ^ B
  hfac : ∀ z ∈ fac, |z| < 2 ^ B
  hlen : fac.length ≤ B
  hy1 : 1 ≤ y
  hu1 : 1 ≤ u

namespace Ctx

variable (cx : Ctx)

/-- Number of pairs. -/
def K : ℕ := cx.fac.length / 2
/-- The encoded integer. -/
def n : ℕ := decodeFactored cx.fac
/-- The bit bound. -/
def W : ℕ := 20 * (cx.B + cx.u + 2) ^ 3
/-- The register bound. -/
def Z : ℕ := 2 ^ cx.W
/-- The array bound. -/
def La : ℕ := cx.B + 2

theorem K_le : cx.K ≤ cx.B := by unfold K; have := cx.hlen; omega

theorem n_ne : cx.n ≠ 0 := decode_ne_zero cx.hev cx.hP

theorem B_lt : cx.B < 2 ^ cx.B := cx.B.lt_two_pow_self

theorem two_pow_cast (B : ℕ) : ((2 ^ B : ℕ) : ℤ) = (2 : ℤ) ^ B := by push_cast; rfl

theorem N0_le : 2 * (cx.B + cx.u + 2) ≤ cx.W := by
  unfold W
  have h : 1 ≤ cx.B + cx.u + 2 := by omega
  have : cx.B + cx.u + 2 ≤ (cx.B + cx.u + 2) ^ 3 := by
    calc cx.B + cx.u + 2 = (cx.B + cx.u + 2) ^ 1 := by ring
      _ ≤ _ := Nat.pow_le_pow_right h (by norm_num)
  omega

theorem le_Z {x w : ℕ} (h : x ≤ 2 ^ w) (hw : w ≤ cx.W) : (x : ℤ) ≤ cx.Z := by
  unfold Z
  have : x ≤ 2 ^ cx.W := h.trans (Nat.pow_le_pow_right (by norm_num) hw)
  exact_mod_cast this

theorem lt_Z {x w : ℕ} (h : x < 2 ^ w) (hw : w ≤ cx.W) : (x : ℤ) ≤ cx.Z := by
  unfold Z
  have : x < 2 ^ cx.W := h.trans_le (Nat.pow_le_pow_right (by norm_num) hw)
  exact_mod_cast this.le

theorem Z_ge : 4 ≤ cx.Z := by
  unfold Z
  have : 2 ≤ cx.W := by have := cx.N0_le; omega
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ cx.W := Nat.pow_le_pow_right (by norm_num) this

theorem La_le : cx.La ≤ cx.Z := by
  unfold La Z
  have := cx.N0_le
  have h1 : cx.B + 2 < 2 ^ (cx.B + 2) := (cx.B + 2).lt_two_pow_self
  exact h1.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem y_Z : (cx.y : ℤ) ≤ cx.Z := cx.lt_Z cx.hy (by have := cx.N0_le; omega)
theorem u_Z : (cx.u : ℤ) ≤ cx.Z := cx.lt_Z cx.hu (by have := cx.N0_le; omega)
theorem K_Z : (cx.K : ℤ) ≤ cx.Z :=
  cx.lt_Z (lt_of_le_of_lt cx.K_le cx.B_lt) (by have := cx.N0_le; omega)

theorem pz_ge {j : ℕ} (hj : j < cx.K) : 2 ≤ pz cx.fac j := by
  have h := (cx.hP j hj).two_le
  unfold pl at h
  omega

theorem pz_lt {j : ℕ} (hj : j < cx.K) : pz cx.fac j < 2 ^ cx.B := by
  have h : pz cx.fac j ∈ cx.fac := by
    unfold pz
    rw [List.getD_eq_getElem _ _ (by unfold K at hj; omega)]
    exact List.getElem_mem _
  have := cx.hfac _ h
  have h2 := le_abs_self (pz cx.fac j)
  exact lt_of_le_of_lt h2 this

theorem ez_abs {j : ℕ} (hj : j < cx.K) : |ez cx.fac j| < 2 ^ cx.B := by
  have h : ez cx.fac j ∈ cx.fac := by
    unfold ez
    rw [List.getD_eq_getElem _ _ (by unfold K at hj; omega)]
    exact List.getElem_mem _
  exact cx.hfac _ h

theorem pl_lt {j : ℕ} (hj : j < cx.K) : pl cx.fac j < 2 ^ cx.B := by
  have := cx.pz_lt hj
  have h2 := cx.pz_ge hj
  rw [← two_pow_cast] at this
  unfold pl
  omega

theorem el_lt {j : ℕ} (hj : j < cx.K) : el cx.fac j < 2 ^ cx.B := by
  have := cx.ez_abs hj
  unfold el
  rw [abs_lt, ← two_pow_cast] at this
  omega

theorem pl_cast {j : ℕ} (hj : j < cx.K) : (pl cx.fac j : ℤ) = pz cx.fac j := by
  have := cx.pz_ge hj
  unfold pl; omega

theorem sumel_lt : ∑ j ∈ range cx.K, el cx.fac j < 2 ^ (2 * cx.B) := by
  have h1 : ∑ j ∈ range cx.K, el cx.fac j ≤ cx.K * 2 ^ cx.B := by
    calc ∑ j ∈ range cx.K, el cx.fac j ≤ ∑ _j ∈ range cx.K, 2 ^ cx.B :=
          Finset.sum_le_sum fun j hj => (cx.el_lt (mem_range.1 hj)).le
      _ = cx.K * 2 ^ cx.B := by simp
  have h2 : cx.K * 2 ^ cx.B < 2 ^ cx.B * 2 ^ cx.B := by
    have := lt_of_le_of_lt cx.K_le cx.B_lt
    exact Nat.mul_lt_mul_of_pos_right this (by positivity)
  rw [two_mul, pow_add]; omega

theorem sumel_Z : ((∑ j ∈ range cx.K, el cx.fac j : ℕ) : ℤ) ≤ cx.Z :=
  cx.lt_Z cx.sumel_lt (by have := cx.N0_le; omega)

theorem ex_le (q : ℕ) : cx.n.factorization q ≤ ∑ j ∈ range cx.K, el cx.fac j := by
  by_cases hq : q ∈ cx.n.primeFactors
  · exact (Finset.single_le_sum (f := fun q => cx.n.factorization q) (fun _ _ => Nat.zero_le _)
      hq).trans (sum_ex_le cx.hev cx.hP)
  · have : q ∉ cx.n.factorization.support := by rwa [Nat.support_factorization]
    rw [Finsupp.notMem_support_iff.1 this]; exact Nat.zero_le _

theorem ex_Z (q : ℕ) : (cx.n.factorization q : ℤ) ≤ cx.Z :=
  le_trans (by exact_mod_cast cx.ex_le q) cx.sumel_Z

theorem cS_Z (t : ℕ) :
    (cS cx.y cx.n (Sset (pl cx.fac) cx.n t) : ℤ) ≤ cx.Z :=
  le_trans (by
    have := cS_le (y := cx.y) (S := Sset (pl cx.fac) cx.n t) cx.hev cx.hP
      (Sset_subset (pl cx.fac) cx.n t)
    exact_mod_cast this) cx.sumel_Z

theorem fact_lt (E : ℕ) (hE : E ≤ 4 * cx.u) : E ! < 2 ^ (16 * cx.u * cx.u) := by
  have h1 : E ! ≤ (4 * cx.u) ! := Nat.factorial_le hE
  have h2 : (4 * cx.u) ! ≤ (4 * cx.u) ^ (4 * cx.u) := Nat.factorial_le_pow _
  have h3 : 4 * cx.u < 2 ^ (4 * cx.u) := (4 * cx.u).lt_two_pow_self
  have h4 : (4 * cx.u) ^ (4 * cx.u) < (2 ^ (4 * cx.u)) ^ (4 * cx.u) :=
    Nat.pow_lt_pow_left h3 (by have := cx.hu1; omega)
  calc E ! ≤ _ := h1.trans h2
    _ < _ := h4
    _ = _ := by rw [← pow_mul]; ring_nf

theorem W_ge_fact : 16 * cx.u * cx.u * cx.K + 4 * cx.u ≤ cx.W := by
  unfold W
  have hK := cx.K_le
  set N := cx.B + cx.u + 2
  have hu : cx.u ≤ N := by omega
  have hKN : cx.K ≤ N := by omega
  have h1 : cx.u * cx.u * cx.K ≤ N ^ 3 := by
    calc cx.u * cx.u * cx.K ≤ N * N * N := by gcongr
      _ = N ^ 3 := by ring
  have h2 : cx.u ≤ N ^ 3 := by
    calc cx.u ≤ N := hu
      _ ≤ N ^ 3 := by
        calc N = N ^ 1 := by ring
          _ ≤ N ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

theorem W_ge_u2 : 16 * cx.u * cx.u ≤ cx.W := by
  unfold W
  have hu : cx.u ≤ cx.B + cx.u + 2 := by omega
  set N := cx.B + cx.u + 2
  have h1 : cx.u * cx.u ≤ N ^ 3 := by
    calc cx.u * cx.u ≤ N * N := by gcongr
      _ ≤ N * N * N := Nat.le_mul_of_pos_right _ (by omega)
      _ = N ^ 3 := by ring
  nlinarith

theorem fact_Z (E : ℕ) (hE : E ≤ 4 * cx.u) : ((E ! : ℕ) : ℤ) ≤ cx.Z :=
  cx.lt_Z (cx.fact_lt E hE) cx.W_ge_u2

theorem FS_lt (t : ℕ) (ht : t ≤ cx.K) :
    FS cx.y cx.u cx.n (Sset (pl cx.fac) cx.n t) ≤ 2 ^ (16 * cx.u * cx.u * cx.K) := by
  have h1 := FS_le (y := cx.y) (u := cx.u) (n := cx.n) (S := Sset (pl cx.fac) cx.n t)
  have h2 : (4 * cx.u) ! ≤ 2 ^ (16 * cx.u * cx.u) := (cx.fact_lt _ le_rfl).le
  have h3 : (4 * cx.u) ! ^ (Sset (pl cx.fac) cx.n t).card ≤ (4 * cx.u) ! ^ cx.K :=
    Nat.pow_le_pow_right (Nat.factorial_pos _) ((card_Sset_le _ _ _).trans ht)
  have h4 : (4 * cx.u) ! ^ cx.K ≤ (2 ^ (16 * cx.u * cx.u)) ^ cx.K := Nat.pow_le_pow_left h2 _
  have h5 : (2 ^ (16 * cx.u * cx.u)) ^ cx.K = 2 ^ (16 * cx.u * cx.u * cx.K) := by
    rw [← pow_mul]
  omega

theorem FS_Z (t : ℕ) (ht : t ≤ cx.K) :
    ((FS cx.y cx.u cx.n (Sset (pl cx.fac) cx.n t) : ℕ) : ℤ) ≤ cx.Z :=
  cx.le_Z (cx.FS_lt t ht) (le_trans (by omega) cx.W_ge_fact)

theorem den_Z :
    (((4 * cx.u * FS cx.y cx.u cx.n (Sset (pl cx.fac) cx.n cx.K) : ℕ)) : ℤ) ≤ cx.Z := by
  have h1 := cx.FS_lt cx.K le_rfl
  have h2 : 4 * cx.u < 2 ^ (4 * cx.u) := (4 * cx.u).lt_two_pow_self
  apply cx.le_Z (w := 4 * cx.u + 16 * cx.u * cx.u * cx.K) _ (by have := cx.W_ge_fact; omega)
  rw [pow_add]
  exact Nat.mul_le_mul h2.le h1

end Ctx

end IntegerFactorization.WP
