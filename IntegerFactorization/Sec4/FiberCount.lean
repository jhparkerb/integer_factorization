module

public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.Fin.Tuple.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Counting the points of a congruence class in a box (PDF p. 31, proof of (3)(a))

`{u ∈ [−U, U]^{m+1} : q ∣ ∑ uⱼ ρʲ}`: fixing `u₁, …, u_m` and varying `u₀` (an interval of
`2U + 1` integers) leaves one residue class mod `q`, so the count is
`(2U+1)^m ((2U+1)/q ± 1)`.
-/

namespace IntegerFactorization

open Finset

/-- One residue class mod `q` in an interval of `2U + 1` integers. -/
theorem card_dvd_add_Icc (q : ℕ) (hq : 0 < q) (c : ℤ) (U : ℕ) :
    ((2 * U + 1 : ℝ) / q - 1 ≤ (#{x ∈ Icc (-(U : ℤ)) U | (q : ℤ) ∣ x + c} : ℝ)) ∧
      ((#{x ∈ Icc (-(U : ℤ)) U | (q : ℤ) ∣ x + c} : ℝ) ≤ (2 * U + 1 : ℝ) / q + 1) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hI : Icc (-(U : ℤ)) U = Ico (-(U : ℤ)) (U + 1) := by
    ext x; simp only [mem_Icc, mem_Ico]; omega
  have hfilt : {x ∈ Icc (-(U : ℤ)) U | (q : ℤ) ∣ x + c} =
      {x ∈ Ico (-(U : ℤ)) (U + 1) | x ≡ -c [ZMOD q]} := by
    rw [hI]
    refine Finset.filter_congr fun x _ => ?_
    rw [Int.modEq_iff_dvd, ← dvd_neg]
    constructor <;> intro h <;> convert h using 1 <;> ring
  rw [hfilt]
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have key := Int.Ico_filter_modEq_card (a := -(U : ℤ)) (b := (U : ℤ) + 1) (r := q) hqz (-c)
  set k : ℕ := #{x ∈ Ico (-(U : ℤ)) (U + 1) | x ≡ -c [ZMOD q]} with hk
  have hq'' : (0 : ℚ) < q := by exact_mod_cast hq
  obtain ⟨A, B, hkAB, hAB⟩ : ∃ A B : ℚ, (k : ℤ) = max (⌈A / q⌉ - ⌈B / q⌉) 0 ∧
      A - B = 2 * U + 1 := ⟨_, _, key, by push_cast; ring⟩
  have hba : B / q ≤ A / q := by
    apply div_le_div_of_nonneg_right _ hq''.le
    have : (0 : ℚ) ≤ 2 * U + 1 := by positivity
    linarith
  have hce : ⌈B / q⌉ ≤ ⌈A / q⌉ := Int.ceil_le_ceil hba
  have hk' : (k : ℤ) = ⌈A / q⌉ - ⌈B / q⌉ := by
    rw [hkAB]; exact max_eq_left (by omega)
  have hkq : (k : ℚ) = ⌈A / q⌉ - ⌈B / q⌉ := by exact_mod_cast hk'
  have hAB' : A / q - B / q = (2 * U + 1 : ℚ) / q := by rw [← sub_div, hAB]
  have h1 := Int.le_ceil (A / q)
  have h2 := Int.ceil_lt_add_one (A / q)
  have h3 := Int.le_ceil (B / q)
  have h4 := Int.ceil_lt_add_one (B / q)
  have hl : (2 * U + 1 : ℚ) / q - 1 ≤ k := by linarith
  have hu : (k : ℚ) ≤ (2 * U + 1 : ℚ) / q + 1 := by linarith
  have hl' : ((2 * U + 1 : ℚ) / q - 1 : ℚ) ≤ (k : ℚ) := hl
  constructor
  · have := (Rat.cast_le (K := ℝ)).2 hl'
    push_cast at this
    exact this
  · have := (Rat.cast_le (K := ℝ)).2 hu
    push_cast at this
    exact this

theorem sum_succ_split {m : ℕ} (u : Fin (m + 1) → ℤ) (ρ : ℤ) :
    ∑ j, u j * ρ ^ (j : ℕ) = u 0 + ∑ j : Fin m, Fin.tail u j * ρ ^ ((j : ℕ) + 1) := by
  rw [Fin.sum_univ_succ]
  simp [Fin.tail]

theorem card_fiber_tail (m q : ℕ) (ρ : ℤ) (U : ℕ) (t : Fin m → ℤ)
    (htb : ∀ j, t j ∈ Icc (-(U : ℤ)) U) :
    #{u ∈ (Fintype.piFinset (fun _ : Fin (m + 1) => Icc (-(U : ℤ)) U)).filter
        (fun u => (q : ℤ) ∣ ∑ j, u j * ρ ^ (j : ℕ)) | Fin.tail u = t} =
      #{x ∈ Icc (-(U : ℤ)) U | (q : ℤ) ∣ x + ∑ j : Fin m, t j * ρ ^ ((j : ℕ) + 1)} := by
  refine Finset.card_nbij' (fun u => u 0) (fun x => Fin.cons x t) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [mem_coe, mem_filter, Fintype.mem_piFinset] at hu ⊢
    obtain ⟨⟨hb, hd⟩, ht⟩ := hu
    refine ⟨hb 0, ?_⟩
    rw [sum_succ_split, ht] at hd
    exact hd
  · intro x hx
    simp only [mem_coe, mem_filter, Fintype.mem_piFinset] at hx ⊢
    obtain ⟨hb, hd⟩ := hx
    refine ⟨⟨?_, ?_⟩, by simp⟩
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using hb
      · simpa using htb i
    · have : Fin.tail (Fin.cons x t : Fin (m + 1) → ℤ) = t := by simp
      rw [sum_succ_split, this]
      simpa using hd
  · intro u hu
    simp only [mem_coe, mem_filter] at hu
    rw [← hu.2]
    exact Fin.cons_self_tail u
  · intro x hx
    simp

/-- `{u ∈ [−U, U]^{m+1} : q ∣ ∑ uⱼ ρʲ}`. -/
def congBox (m q : ℕ) (ρ : ℤ) (U : ℕ) : Finset (Fin (m + 1) → ℤ) :=
  (Fintype.piFinset fun _ : Fin (m + 1) => Icc (-(U : ℤ)) U).filter
    fun u => (q : ℤ) ∣ ∑ j : Fin (m + 1), u j * ρ ^ (j : ℕ)

/-- The number of `u ∈ [−U, U]^{m+1}` with `q ∣ ∑ uⱼ ρʲ` is `(2U+1)^m ((2U+1)/q ± 1)`. -/
theorem card_cong_box (m q : ℕ) (hq : 0 < q) (ρ : ℤ) (U : ℕ) :
    (2 * U + 1 : ℝ) ^ m * ((2 * U + 1 : ℝ) / q - 1) ≤ (#(congBox m q ρ U) : ℝ) ∧
      (#(congBox m q ρ U) : ℝ) ≤ (2 * U + 1 : ℝ) ^ m * ((2 * U + 1 : ℝ) / q + 1) := by
  set BoxT : Finset (Fin m → ℤ) := Fintype.piFinset (fun _ : Fin m => Icc (-(U : ℤ)) U)
  set S := congBox m q ρ U
  have hBT : (BoxT.card : ℝ) = (2 * U + 1 : ℝ) ^ m := by
    simp only [BoxT, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc]
    have : ((U : ℤ) + 1 - -(U : ℤ)).toNat = 2 * U + 1 := by omega
    rw [this]; push_cast; ring
  have hmaps : ∀ u ∈ S, Fin.tail u ∈ BoxT := by
    intro u hu
    simp only [S, congBox, BoxT, mem_filter, Fintype.mem_piFinset] at hu ⊢
    exact fun j => hu.1 j.succ
  have hcard : #S = ∑ t ∈ BoxT, #{u ∈ S | Fin.tail u = t} :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hfib : ∀ t ∈ BoxT, #{u ∈ S | Fin.tail u = t} =
      #{x ∈ Icc (-(U : ℤ)) U | (q : ℤ) ∣ x + ∑ j : Fin m, t j * ρ ^ ((j : ℕ) + 1)} := by
    intro t ht
    exact card_fiber_tail m q ρ U t (fun j => Fintype.mem_piFinset.1 ht j)
  have hS : (#S : ℝ) = ∑ t ∈ BoxT, (#{x ∈ Icc (-(U : ℤ)) U |
      (q : ℤ) ∣ x + ∑ j : Fin m, t j * ρ ^ ((j : ℕ) + 1)} : ℝ) := by
    rw [hcard]; push_cast
    exact Finset.sum_congr rfl fun t ht => by rw [hfib t ht]
  show _ ≤ (#S : ℝ) ∧ (#S : ℝ) ≤ _
  rw [hS]
  constructor
  · calc (2 * U + 1 : ℝ) ^ m * ((2 * U + 1 : ℝ) / q - 1)
        = ∑ _t ∈ BoxT, ((2 * U + 1 : ℝ) / q - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, hBT]
      _ ≤ _ := Finset.sum_le_sum fun t _ => (card_dvd_add_Icc q hq _ U).1
  · calc _ ≤ ∑ _t ∈ BoxT, ((2 * U + 1 : ℝ) / q + 1) :=
          Finset.sum_le_sum fun t _ => (card_dvd_add_Icc q hq _ U).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hBT]

end IntegerFactorization
