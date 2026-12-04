module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Presheaf
public import IntegerFactorization.ClassicalInputs

@[expose] public section

/-!
# Lemma 3.3 — truncated Brun sieve on short intervals (PDF p. 17) — item L3.3

Proof outline (PDF p. 17). Write `P` (resp. `Q`) for the primes of `m′` that are `≤ z` (resp.
`> z`), `k := 2ℓ₀`, and `e_s := ∏_{p ∈ s} p` for `s ⊆ P`.
* `Q`-removal: at most `#Q (len/z + 1)` integers of `J₀` have a prime factor in `Q`.
* Truncated inclusion–exclusion (`Brun.brun_pointwise`, `Brun.sieve_approx`):
  `|1_{(n, P) = 1} − ∑_{s ⊆ P_n, #s < k} (−1)^{#s}| ≤ #{s ⊆ P_n : #s = k}`.
* At most `z^k` sets `s ⊆ P` with `#s ≤ k` (`Brun.card_small_subsets`).
* Tail `∑_{s ⊆ P, #s ≥ k} 1/e_s ≤ e^{−ℓ₀}` (`Brun.tail_exp`). Instead of the paper's
  `m! ≥ (m/e)^m` we use Rankin's trick with `t = 4` and the elementary bound
  `∑_{p ≤ z} 1/p ≤ 2 ln ln z + 1` (`Brun.sum_inv_primes_le`, Chebyshev's `(2m)#/m# ≤ 4^m` on
  dyadic blocks) — the same input as the paper's `∑_{p ≤ z} 1/p ≤ 2 ln ln z + 1`.
-/

namespace IntegerFactorization

open Real

/-- The integers in `J₀ = [α, β]` (`closed = true`) or `J₀ = (α, β]` (`closed = false`). -/
noncomputable def intsIn (closed : Bool) (α β : ℝ) : Finset ℤ :=
  if closed then Finset.Icc ⌈α⌉ ⌊β⌋ else Finset.Ioc ⌊α⌋ ⌊β⌋

/-- `ω(m)`, the number of distinct prime factors. -/
abbrev omega (m : ℕ) : ℕ := m.primeFactors.card

theorem mem_intsIn (closed : Bool) (α β : ℝ) (z : ℤ) :
    z ∈ intsIn closed α β ↔
      (if closed then α ≤ (z : ℝ) else α < (z : ℝ)) ∧ (z : ℝ) ≤ β := by
  cases closed
  · simp [intsIn, Finset.mem_Ioc, Int.floor_lt, Int.le_floor]
  · simp [intsIn, Finset.mem_Icc, Int.ceil_le, Int.le_floor]

namespace Brun

open Finset

/-- `e_s = ∏_{p ∈ s} p`. -/
def sqP (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

theorem sqP_pos (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : 0 < sqP s :=
  Finset.prod_pos fun p hp => (hs p hp).pos

/-- `ln ln z > 1` for `z ≥ 16` (as `ln 16 > e`). -/
theorem loglog_gt_one (z : ℝ) (hz : 16 ≤ z) : 1 < log (log z) := by
  have h16 : log 16 = 4 * log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hl : log 16 ≤ log z := Real.log_le_log (by norm_num) hz
  have h2 := Real.log_two_gt_d9
  have he := Real.exp_one_lt_d9
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith

/-- "`n` has no prime factor in `A`". -/
def CopA (A : Finset ℕ) (n : ℤ) : Prop := ∀ p ∈ A, ¬ (p : ℤ) ∣ n

instance (A : Finset ℕ) (n : ℤ) : Decidable (CopA A n) := by unfold CopA; infer_instance

/-! ### Counting integers in `J₀` -/

/-- `J₀ ∩ ℤ` has `len(J₀) ± 1` elements. -/
theorem card_intsIn (closed : Bool) (α β : ℝ) (h : α ≤ β) :
    |((intsIn closed α β).card : ℝ) - (β - α)| ≤ 1 := by
  have hfa := Int.floor_le α
  have hfa' := Int.lt_floor_add_one α
  have hfb := Int.floor_le β
  have hfb' := Int.lt_floor_add_one β
  have hca := Int.le_ceil α
  have hca' := Int.ceil_lt_add_one α
  have hmono : ⌊α⌋ ≤ ⌊β⌋ := Int.floor_mono h
  have hcf := Int.ceil_le_floor_add_one α
  cases closed
  · simp only [intsIn, Bool.false_eq_true, ite_false, Int.card_Ioc]
    rw [show (((⌊β⌋ - ⌊α⌋).toNat : ℕ) : ℝ) = ((⌊β⌋ - ⌊α⌋ : ℤ) : ℝ) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
    push_cast
    rw [abs_le]; constructor <;> linarith
  · simp only [intsIn, ite_true, Int.card_Icc]
    rw [show (((⌊β⌋ + 1 - ⌈α⌉).toNat : ℕ) : ℝ) = ((⌊β⌋ + 1 - ⌈α⌉ : ℤ) : ℝ) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]
    push_cast
    rw [abs_le]; constructor <;> linarith

/-- The multiples of `d` in `J₀` are `d · ((d⁻¹ J₀) ∩ ℤ)`. -/
theorem intsIn_filter_dvd (closed : Bool) (α β : ℝ) (d : ℕ) (hd : 0 < d) :
    (intsIn closed α β).filter (fun n => (d : ℤ) ∣ n) =
      (intsIn closed (α / d) (β / d)).map
        ⟨fun m => (d : ℤ) * m, mul_right_injective₀ (by exact_mod_cast hd.ne')⟩ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have key : ∀ m : ℤ, ((if closed then α / d ≤ (m : ℝ) else α / d < (m : ℝ)) ∧ (m : ℝ) ≤ β / d) ↔
      ((if closed then α ≤ (((d : ℤ) * m : ℤ) : ℝ) else α < (((d : ℤ) * m : ℤ) : ℝ)) ∧
        (((d : ℤ) * m : ℤ) : ℝ) ≤ β) := by
    intro m
    push_cast
    cases closed <;> simp only [ite_true, ite_false, Bool.false_eq_true]
    · rw [div_lt_iff₀ hd', le_div_iff₀ hd', mul_comm (m : ℝ)]
    · rw [div_le_iff₀ hd', le_div_iff₀ hd', mul_comm (m : ℝ)]
  ext n
  simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk, mem_intsIn]
  constructor
  · rintro ⟨hn, m, rfl⟩; exact ⟨m, (key m).2 hn, rfl⟩
  · rintro ⟨m, hm, rfl⟩; exact ⟨(key m).1 hm, dvd_mul_right _ _⟩

/-- `|#{n ∈ J₀ : d ∣ n} − len(J₀)/d| ≤ 1` (PDF p. 17). -/
theorem card_mult (closed : Bool) (α β : ℝ) (d : ℕ) (hd : 0 < d) (h : α ≤ β) :
    |(((intsIn closed α β).filter (fun n => (d : ℤ) ∣ n)).card : ℝ) - (β - α) / d| ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [intsIn_filter_dvd closed α β d hd, Finset.card_map, sub_div]
  exact card_intsIn closed (α / d) (β / d) (div_le_div_of_nonneg_right h hd'.le)

/-! ### Truncated inclusion–exclusion -/

/-- Brun's pointwise inequality (PDF p. 17), via
`∑_{j<k} (−1)^j C(b, j) = (−1)^{k−1} C(b−1, k−1)`. -/
theorem brun_pointwise (B : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) :
    |(if B = ∅ then (1 : ℝ) else 0) - ∑ s ∈
        B.powerset.filter (fun s => s.card < k), (-1 : ℝ) ^ s.card|
      ≤ ((B.powersetCard k).card : ℝ) := by
  classical
  have hsum : ∑ s ∈ B.powerset.filter (fun s => s.card < k), (-1 : ℝ) ^ s.card =
      ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * (B.card.choose j : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range k)
      (fun s hs => Finset.mem_range.2 (Finset.mem_filter.1 hs).2)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : (B.powerset.filter (fun s => s.card < k)).filter (fun s => s.card = j) =
        B.powersetCard j := by
      rw [Finset.powersetCard_eq_filter, Finset.filter_filter]
      refine Finset.filter_congr fun s _ => ?_
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ Finset.mem_range.1 hj, h⟩
    rw [this, Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_powersetCard.1 hs).2]),
      Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
  rw [hsum, Finset.card_powersetCard]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rcases Nat.eq_zero_or_pos B.card with hb | hb
  · have hB : B = ∅ := Finset.card_eq_zero.1 hb
    simp [hB, Finset.sum_range_succ']
  · obtain ⟨b', hb'⟩ : ∃ b', B.card = b' + 1 := ⟨B.card - 1, by omega⟩
    have hBne : B ≠ ∅ := by rintro rfl; simp at hb
    have hZ := Int.alternating_sum_range_choose_eq_choose (n := b') (m := k')
    have hR : ∑ j ∈ Finset.range (k' + 1), (-1 : ℝ) ^ j * ((b' + 1).choose j : ℝ) =
        (-1 : ℝ) ^ k' * (b'.choose k' : ℝ) := by exact_mod_cast hZ
    rw [hb', hR, ite_eq_right hBne, zero_sub, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, Nat.abs_cast, Nat.choose_succ_succ]
    exact_mod_cast Nat.le_add_right _ _

/-- For a set `s` of primes, `e_s ∣ n` iff every `p ∈ s` divides `n`. -/
theorem sqP_dvd_iff (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (n : ℤ) :
    ((sqP s : ℕ) : ℤ) ∣ n ↔ ∀ p ∈ s, (p : ℤ) ∣ n := by
  simp only [Int.natCast_dvd]
  constructor
  · intro h p hp; exact (Finset.dvd_prod_of_mem _ hp).trans h
  · intro h; exact Finset.prod_primes_dvd _ (fun p hp => (hs p hp).prime) h

/-- The truncated sieve applied to a weight `f` with `‖f‖ ≤ 1`. -/
theorem sieve_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : Finset ℤ) (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) (k : ℕ) (hk : 1 ≤ k)
    (f : ℤ → E) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖∑ n ∈ N.filter (CopA A), f n -
        ∑ s ∈ A.powerset.filter (fun s => s.card < k),
          ((-1 : ℝ) ^ s.card) • ∑ n ∈ N.filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n), f n‖ ≤
      ∑ s ∈ A.powersetCard k, ((N.filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n)).card : ℝ) := by
  classical
  have hsub : ∀ (s : Finset ℕ) (n : ℤ), s ⊆ A →
      (((sqP s : ℕ) : ℤ) ∣ n ↔ s ⊆ A.filter (fun p : ℕ => (p : ℤ) ∣ n)) := by
    intro s n hs
    rw [sqP_dvd_iff s (fun p hp => hA p (hs hp))]
    constructor
    · intro h p hp; exact Finset.mem_filter.2 ⟨hs hp, h p hp⟩
    · intro h p hp; exact (Finset.mem_filter.1 (h hp)).2
  -- swap the main term
  have hL : ∑ s ∈ A.powerset.filter (fun s => s.card < k),
        ((-1 : ℝ) ^ s.card) • ∑ n ∈ N.filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n), f n =
      ∑ n ∈ N, (∑ s ∈ (A.filter (fun p : ℕ => (p : ℤ) ∣ n)).powerset.filter (fun s => s.card < k),
        (-1 : ℝ) ^ s.card) • f n := by
    have hset : ∀ n, (A.filter (fun p : ℕ => (p : ℤ) ∣ n)).powerset.filter (fun s => s.card < k) =
        (A.powerset.filter (fun s => s.card < k)).filter
          (fun s => ((sqP s : ℕ) : ℤ) ∣ n) := by
      intro n; ext s
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hs, hk⟩
        have hsA : s ⊆ A := hs.trans (Finset.filter_subset _ _)
        exact ⟨⟨hsA, hk⟩, (hsub s n hsA).2 hs⟩
      · rintro ⟨⟨hsA, hk⟩, hd⟩; exact ⟨(hsub s n hsA).1 hd, hk⟩
    simp only [hset]
    generalize A.powerset.filter (fun s => s.card < k) = S
    simp only [Finset.sum_smul, Finset.sum_filter, Finset.smul_sum, smul_ite, smul_zero]
    rw [Finset.sum_comm]
    simp only [ite_smul, zero_smul]
  -- swap the error term
  have hR : ∑ s ∈ A.powersetCard k, ((N.filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n)).card : ℝ) =
      ∑ n ∈ N, (((A.filter (fun p : ℕ => (p : ℤ) ∣ n)).powersetCard k).card : ℝ) := by
    have hset : ∀ n, (A.filter (fun p : ℕ => (p : ℤ) ∣ n)).powersetCard k =
        (A.powersetCard k).filter (fun s => ((sqP s : ℕ) : ℤ) ∣ n) := by
      intro n; ext s
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hs, hk⟩
        have hsA : s ⊆ A := hs.trans (Finset.filter_subset _ _)
        exact ⟨⟨hsA, hk⟩, (hsub s n hsA).2 hs⟩
      · rintro ⟨⟨hsA, hk⟩, hd⟩; exact ⟨(hsub s n hsA).1 hd, hk⟩
    simp only [hset]
    generalize A.powersetCard k = S
    simp only [Finset.natCast_card_filter]
    exact Finset.sum_comm
  have hC : ∑ n ∈ N.filter (CopA A), f n =
      ∑ n ∈ N, (if A.filter (fun p : ℕ => (p : ℤ) ∣ n) = ∅ then (1 : ℝ) else 0) • f n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hiff : CopA A n ↔ A.filter (fun p : ℕ => (p : ℤ) ∣ n) = ∅ := by
      constructor
      · intro h; exact Finset.filter_eq_empty_iff.2 (fun p hp => h p hp)
      · intro h p hp; exact Finset.filter_eq_empty_iff.1 h hp
    by_cases h : A.filter (fun p : ℕ => (p : ℤ) ∣ n) = ∅
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h, one_smul]
    · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h, zero_smul]
  rw [hC, hL, hR, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  calc _ ≤ (((A.filter (fun p : ℕ => (p : ℤ) ∣ n)).powersetCard k).card : ℝ) * 1 :=
        mul_le_mul (brun_pointwise _ k hk) (hf n) (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := mul_one _

/-- At most `z^K` sets `s ⊆ A` with `#s ≤ K` when all primes of `A` are `≤ z` (their products
are distinct integers in `[1, z^K]`). -/
theorem card_small_subsets (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) (z : ℝ) (hz : 1 ≤ z)
    (hAz : ∀ p ∈ A, (p : ℝ) ≤ z) (K : ℕ) :
    ((A.powerset.filter (fun s => s.card ≤ K)).card : ℝ) ≤ z ^ K := by
  classical
  set S := A.powerset.filter (fun s => s.card ≤ K) with hS
  have hprime : ∀ s ∈ S, ∀ p ∈ s, p.Prime := fun s hs p hp =>
    hA p (Finset.mem_powerset.1 (Finset.mem_filter.1 hs).1 hp)
  have hinj : Set.InjOn sqP (S : Set (Finset ℕ)) := by
    intro s hs t ht h
    rw [← Nat.primeFactors_prod (hprime s hs), ← Nat.primeFactors_prod (hprime t ht)]
    exact congrArg Nat.primeFactors h
  have hmaps : Set.MapsTo sqP (S : Set (Finset ℕ)) (Finset.Icc 1 ⌊z ^ K⌋₊ : Set ℕ) := by
    intro s hs
    have hs' := Finset.mem_filter.1 (Finset.mem_coe.1 hs)
    have hsA := Finset.mem_powerset.1 hs'.1
    refine Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨sqP_pos s (hprime s hs), Nat.le_floor ?_⟩)
    unfold sqP; push_cast
    calc ∏ p ∈ s, (p : ℝ) ≤ ∏ _p ∈ s, z :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun p hp => hAz p (hsA hp))
      _ = z ^ s.card := Finset.prod_const _
      _ ≤ z ^ K := pow_le_pow_right₀ hz hs'.2
  have := Finset.card_le_card_of_injOn sqP hmaps hinj
  calc (S.card : ℝ) ≤ (Finset.Icc 1 ⌊z ^ K⌋₊).card := by exact_mod_cast this
    _ = ⌊z ^ K⌋₊ := by simp
    _ ≤ z ^ K := Nat.floor_le (by positivity)

/-! ### The tail `∑_{#s ≥ k} 1/e_s` -/

/-- Rankin's trick: `∑_{s ⊆ A, #s ≥ k} 1/e_s ≤ t^{−k} ∏_{p ∈ A} (1 + t/p)` for `t ≥ 1`. -/
theorem tail_le_rankin (A : Finset ℕ) (k : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    ∑ s ∈ A.powerset.filter (fun s => k ≤ s.card), (1 : ℝ) / sqP s ≤
      (∏ p ∈ A, (1 + t / p)) / t ^ k := by
  classical
  have ht0 : 0 < t := by linarith
  rw [Finset.prod_one_add, Finset.sum_div]
  calc ∑ s ∈ A.powerset.filter (fun s => k ≤ s.card), (1 : ℝ) / sqP s
      ≤ ∑ s ∈ A.powerset.filter (fun s => k ≤ s.card), (∏ p ∈ s, t / (p : ℝ)) / t ^ k := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hks := (Finset.mem_filter.1 hs).2
        rw [Finset.prod_div_distrib, Finset.prod_const]
        unfold sqP; push_cast
        have h1 : 1 ≤ t ^ s.card / t ^ k :=
          (one_le_div (pow_pos ht0 _)).2 (pow_le_pow_right₀ ht hks)
        rw [div_div, mul_comm (∏ p ∈ s, (p : ℝ)), ← div_div]
        exact div_le_div_of_nonneg_right h1 (by positivity)
    _ ≤ ∑ s ∈ A.powerset, (∏ p ∈ s, t / (p : ℝ)) / t ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)

/-- Chebyshev on a dyadic block: `∑_{m < p ≤ 2m} 1/p ≤ 2/N` for `m = 2^N`, `N ≥ 1`
(from `∏_{m < p ≤ 2m} p ∣ C(2m, m) ≤ 4^m`). -/
theorem block_sum_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ (Finset.Ico (2 ^ N + 1) (2 ^ N + 2 ^ N + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 2 / N := by
  set m := 2 ^ N with hm
  set B := (Finset.Ico (m + 1) (m + m + 1)).filter Nat.Prime with hB
  have hm1 : 1 ≤ m := Nat.one_le_two_pow
  have hprod : ∏ p ∈ B, p ≤ 4 ^ m := by
    have h2 := primorial_add_le (le_refl m)
    rw [primorial_add m m] at h2
    have h3 : ∏ p ∈ B, p ≤ (m + m).choose m := Nat.le_of_mul_le_mul_left h2 (primorial_pos m)
    calc _ ≤ (m + m).choose m := h3
      _ = m.centralBinom := by rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
      _ ≤ 4 ^ m := Nat.centralBinom_le_four_pow m
  have hBpos : ∀ p ∈ B, (m : ℝ) < p := fun p hp => by
    have := (Finset.mem_Ico.1 (Finset.mem_filter.1 hp).1).1
    exact_mod_cast (show m < p by omega)
  have hlog : ∑ p ∈ B, log (p : ℝ) ≤ m * log 4 := by
    have hpos : ∀ p ∈ B, (p : ℝ) ≠ 0 := fun p hp => by
      have := hBpos p hp; have : (0 : ℝ) ≤ m := by positivity
      linarith
    rw [← Real.log_prod hpos, ← Real.log_pow]
    apply Real.log_le_log (Finset.prod_pos fun p hp => by
      have := hBpos p hp; have : (0 : ℝ) ≤ m := by positivity
      linarith)
    have := Nat.cast_le (α := ℝ) |>.2 hprod
    push_cast at this
    exact this
  have hl2 : 0 < log 2 := Real.log_pos one_lt_two
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hD : 0 < (m : ℝ) * (N * log 2) := by positivity
  have hterm : ∀ p ∈ B, (1 : ℝ) / p ≤ log p / ((m : ℝ) * (N * log 2)) := by
    intro p hp
    have hpm := hBpos p hp
    have hp0 : (0 : ℝ) < p := hm0.trans hpm
    have hlogp : (N : ℝ) * log 2 ≤ log p := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by positivity)
      have : ((2 : ℝ)) ^ N = (m : ℝ) := by rw [hm]; push_cast; ring
      rw [this]; exact hpm.le
    rw [div_le_div_iff₀ hp0 hD, one_mul]
    calc (m : ℝ) * (N * log 2) ≤ p * log p :=
          mul_le_mul hpm.le hlogp (by positivity) hp0.le
      _ = log p * p := mul_comm _ _
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  calc ∑ p ∈ B, (1 : ℝ) / p ≤ ∑ p ∈ B, log p / ((m : ℝ) * (N * log 2)) := Finset.sum_le_sum hterm
    _ = (∑ p ∈ B, log (p : ℝ)) / ((m : ℝ) * (N * log 2)) := by rw [Finset.sum_div]
    _ ≤ (m * log 4) / ((m : ℝ) * (N * log 2)) := div_le_div_of_nonneg_right hlog hD.le
    _ = 2 / N := by rw [h4]; field_simp

/-- `∑_{p ≤ 2^N} 1/p ≤ −2.3 + 2 H_{N−1}` for `N ≥ 4` (the primes `≤ 16` give `≤ 1.344`). -/
theorem sum_inv_primes_pow_two (N : ℕ) (hN : 4 ≤ N) :
    ∑ p ∈ (Finset.range (2 ^ N + 1)).filter Nat.Prime, (1 : ℝ) / p ≤
      -2.3 + 2 * (harmonic (N - 1) : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have : (Finset.range (2 ^ 4 + 1)).filter Nat.Prime = {2, 3, 5, 7, 11, 13} := by decide
    rw [this]
    norm_num [harmonic, Finset.sum_range_succ]
  | succ N hN ih =>
    have hsplit : (Finset.range (2 ^ (N + 1) + 1)).filter Nat.Prime =
        (Finset.range (2 ^ N + 1)).filter Nat.Prime ∪
          (Finset.Ico (2 ^ N + 1) (2 ^ N + 2 ^ N + 1)).filter Nat.Prime := by
      rw [← Finset.filter_union]
      congr 1
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, pow_succ]
      omega
    have hdisj : Disjoint ((Finset.range (2 ^ N + 1)).filter Nat.Prime)
        ((Finset.Ico (2 ^ N + 1) (2 ^ N + 2 ^ N + 1)).filter Nat.Prime) := by
      apply Finset.disjoint_filter_filter
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_range, Finset.mem_Ico] at hx hx'
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hb := block_sum_le N (by omega)
    have hH : (harmonic (N + 1 - 1) : ℝ) = harmonic (N - 1) + 1 / N := by
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      simp only [Nat.add_sub_cancel, harmonic_succ]
      push_cast
      ring
    rw [hH]
    refine (add_le_add ih hb).trans (le_of_eq ?_)
    ring

/-- `∑_{p ≤ z} 1/p ≤ 2 ln ln z + 1` for `z ≥ 16` (cf. PDF p. 17). -/
theorem sum_inv_primes_le (z : ℝ) (hz : 16 ≤ z) :
    ∑ p ∈ (Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 2 * log (log z) + 1 := by
  set n := ⌊z⌋₊ with hn
  have hz0 : (0 : ℝ) ≤ z := by linarith
  have hn16 : 16 ≤ n := Nat.le_floor (by exact_mod_cast hz)
  set J := Nat.log 2 n with hJ
  have hJ4 : 4 ≤ J := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hnJ : n < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hJn : 2 ^ J ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hsub : (Finset.range (n + 1)).filter Nat.Prime ⊆
      (Finset.range (2 ^ (J + 1) + 1)).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.range_subset_range.2 (by omega))
  have h1 := sum_inv_primes_pow_two (J + 1) (by omega)
  rw [Nat.add_sub_cancel] at h1
  have h2 : ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / p ≤
      ∑ p ∈ (Finset.range (2 ^ (J + 1) + 1)).filter Nat.Prime, (1 : ℝ) / p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h3 : (harmonic J : ℝ) ≤ 1 + log J := harmonic_le_one_add_log J
  have hl2 : 0 < log 2 := Real.log_pos one_lt_two
  have hJlog : (J : ℝ) * log 2 ≤ log z := by
    have h2J : ((2 : ℝ)) ^ J ≤ z := by
      have : ((2 ^ J : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hJn
      push_cast at this
      exact this.trans (Nat.floor_le hz0)
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2J
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hlz : 0 < log z := Real.log_pos (by linarith)
  have hlogJ : log J ≤ log (log z) - log (log 2) := by
    rw [← Real.log_div hlz.ne' hl2.ne']
    apply Real.log_le_log hJpos
    rw [le_div_iff₀ hl2]; exact hJlog
  have hll2 : -0.45 ≤ log (log 2) := by
    have h := Real.one_sub_inv_le_log_of_pos hl2
    have h2' := Real.log_two_gt_d9
    have : (log 2)⁻¹ ≤ 1.45 := by
      rw [inv_le_comm₀ hl2 (by norm_num)]
      linarith
    linarith
  linarith

/-- The tail bound used twice in Lemma 3.3 (PDF p. 17, "summing over all `m ≥ 2ℓ₀`"). -/
theorem tail_exp (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) (z : ℝ) (hz : 16 ≤ z)
    (hAz : ∀ p ∈ A, (p : ℝ) ≤ z) (ℓ₀ : ℕ) (hℓ : 8 * log (log z) ≤ ℓ₀) :
    ∑ s ∈ A.powerset.filter (fun s => 2 * ℓ₀ ≤ s.card), (1 : ℝ) / sqP s ≤ exp (-(ℓ₀ : ℝ)) := by
  classical
  have hR := tail_le_rankin A (2 * ℓ₀) 4 (by norm_num)
  have hS : ∑ p ∈ A, (1 : ℝ) / p ≤ 2 * log (log z) + 1 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (sum_inv_primes_le z hz)
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor (hAz p hp)), hA p hp⟩
  have hprod : ∏ p ∈ A, (1 + 4 / (p : ℝ)) ≤ exp (4 * ∑ p ∈ A, (1 : ℝ) / p) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p _ => ?_)
    have := Real.add_one_le_exp (4 / (p : ℝ))
    rw [mul_one_div]; linarith
  have hll := loglog_gt_one z hz
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2 := Real.log_two_gt_d9
  have hpow : (4 : ℝ) ^ (2 * ℓ₀) = exp (((2 * ℓ₀ : ℕ) : ℝ) * log 4) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hℓ' : (ℓ₀ : ℝ) * 2.77 ≤ (ℓ₀ : ℝ) * (4 * log 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  calc _ ≤ (∏ p ∈ A, (1 + 4 / (p : ℝ))) / 4 ^ (2 * ℓ₀) := hR
    _ ≤ exp (4 * ∑ p ∈ A, (1 : ℝ) / p) / 4 ^ (2 * ℓ₀) :=
        div_le_div_of_nonneg_right hprod (by positivity)
    _ = exp (4 * ∑ p ∈ A, (1 : ℝ) / p - ((2 * ℓ₀ : ℕ) : ℝ) * log 4) := by
        rw [hpow, Real.exp_sub]
    _ ≤ exp (-(ℓ₀ : ℝ)) := by
        apply Real.exp_le_exp.2
        push_cast
        rw [h4]
        nlinarith

/-- Euler product as a full Möbius sum: `∏_{p ∈ A} (1 − 1/p) = ∑_{s ⊆ A} (−1)^{#s}/e_s`. -/
theorem euler_prod_eq (A : Finset ℕ) :
    ∏ p ∈ A, (1 - (1 : ℝ) / p) = ∑ s ∈ A.powerset, (-1 : ℝ) ^ s.card / sqP s := by
  have : ∀ p ∈ A, (1 - (1 : ℝ) / p) = 1 + (-1) / (p : ℝ) := by intros; ring
  rw [Finset.prod_congr rfl this, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const]
  unfold sqP; push_cast; rfl

/-! ### Removing the large primes `Q` and the totient -/

/-- `φ(m)/m = ∏_{p ∣ m} (1 − 1/p)`. -/
theorem totient_div_eq (m : ℕ) (hm : 1 ≤ m) :
    (Nat.totient m : ℝ) / m = ∏ p ∈ m.primeFactors, (1 - (1 : ℝ) / p) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors m)
  push_cast at h
  rw [h, mul_div_cancel_left₀ _ hm0]
  simp [one_div]

/-- Weierstrass: `1 − ∏ (1 − x_q) ≤ ∑ x_q` for `x_q ∈ [0, 1]` (and the product is in `[0, 1]`). -/
theorem one_sub_prod_le (Q : Finset ℕ) (x : ℕ → ℝ) (h0 : ∀ q ∈ Q, 0 ≤ x q)
    (h1 : ∀ q ∈ Q, x q ≤ 1) :
    1 - ∏ q ∈ Q, (1 - x q) ≤ ∑ q ∈ Q, x q ∧ 0 ≤ ∏ q ∈ Q, (1 - x q) ∧ ∏ q ∈ Q, (1 - x q) ≤ 1 := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | insert a Q ha ih =>
    obtain ⟨i1, i2, i3⟩ := ih (fun q hq => h0 q (Finset.mem_insert_of_mem hq))
      (fun q hq => h1 q (Finset.mem_insert_of_mem hq))
    have ha0 := h0 a (Finset.mem_insert_self a Q)
    have ha1 := h1 a (Finset.mem_insert_self a Q)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨?_, mul_nonneg (by linarith) i2, ?_⟩
    · nlinarith
    · nlinarith

/-- `|∏_P (1 − 1/p) − ∏_{P ∪ Q} (1 − 1/p)| ≤ #Q/z` when all `q ∈ Q` exceed `z > 0`. -/
theorem euler_prod_sub_le (P Q : Finset ℕ) (hPQ : Disjoint P Q) (z : ℝ) (hz : 0 < z)
    (hP : ∀ p ∈ P, 1 ≤ p) (hQ : ∀ q ∈ Q, z < q) :
    |∏ p ∈ P, (1 - (1 : ℝ) / p) - ∏ p ∈ P ∪ Q, (1 - (1 : ℝ) / p)| ≤ Q.card / z := by
  classical
  rw [Finset.prod_union hPQ]
  have hP0 : 0 ≤ ∏ p ∈ P, (1 - (1 : ℝ) / p) := Finset.prod_nonneg fun p hp => by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hP p hp
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  have hP1 : ∏ p ∈ P, (1 - (1 : ℝ) / p) ≤ 1 := Finset.prod_le_one₀ (fun p hp => by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hP p hp
    rw [sub_nonneg, div_le_one (by linarith)]; exact this) (fun p _ => by
    have : (0 : ℝ) ≤ 1 / p := by positivity
    linarith)
  have hQ' := one_sub_prod_le Q (fun q => (1 : ℝ) / q) (fun q _ => by positivity) (fun q hq => by
    have : z < q := hQ q hq
    rw [div_le_one (by linarith)]
    have : (1 : ℝ) ≤ q := by
      have : (0 : ℝ) < q := hz.trans this
      exact_mod_cast (show 1 ≤ q by exact_mod_cast this)
    exact this)
  obtain ⟨hQa, hQb, hQc⟩ := hQ'
  have hsum : ∑ q ∈ Q, (1 : ℝ) / q ≤ Q.card / z := by
    calc ∑ q ∈ Q, (1 : ℝ) / q ≤ ∑ _q ∈ Q, (1 : ℝ) / z :=
          Finset.sum_le_sum fun q hq => one_div_le_one_div_of_le hz (hQ q hq).le
      _ = Q.card / z := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [show ∏ p ∈ P, (1 - (1 : ℝ) / p) - (∏ p ∈ P, (1 - (1 : ℝ) / p)) * ∏ q ∈ Q, (1 - (1 : ℝ) / q) =
      (∏ p ∈ P, (1 - (1 : ℝ) / p)) * (1 - ∏ q ∈ Q, (1 - (1 : ℝ) / q)) by ring,
    abs_of_nonneg (mul_nonneg hP0 (by linarith))]
  calc _ ≤ 1 * (1 - ∏ q ∈ Q, (1 - (1 : ℝ) / q)) := mul_le_mul_of_nonneg_right hP1 (by linarith)
    _ ≤ Q.card / z := by linarith

/-- At most `#Q (len/z + 1)` integers of `J₀` have a prime factor in `Q` (PDF p. 17). -/
theorem card_not_copA_le (closed : Bool) (α β : ℝ) (h : α ≤ β) (Q : Finset ℕ) (z : ℝ)
    (hz : 0 < z) (hQ : ∀ q ∈ Q, z < q) :
    (((intsIn closed α β).filter (fun n => ¬ CopA Q n)).card : ℝ) ≤
      Q.card * ((β - α) / z + 1) := by
  classical
  have hL : 0 ≤ β - α := sub_nonneg.2 h
  have hsub : (intsIn closed α β).filter (fun n => ¬ CopA Q n) ⊆
      Q.biUnion (fun q => (intsIn closed α β).filter (fun n => (q : ℤ) ∣ n)) := by
    intro n hn
    obtain ⟨hnN, hn⟩ := Finset.mem_filter.1 hn
    simp only [CopA, not_forall, not_not] at hn
    obtain ⟨q, hq, hqn⟩ := hn
    exact Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_filter.2 ⟨hnN, hqn⟩⟩
  calc (((intsIn closed α β).filter (fun n => ¬ CopA Q n)).card : ℝ)
      ≤ (Q.biUnion (fun q => (intsIn closed α β).filter (fun n => (q : ℤ) ∣ n))).card := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ q ∈ Q, (((intsIn closed α β).filter (fun n => (q : ℤ) ∣ n)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, ((β - α) / z + 1) := Finset.sum_le_sum fun q hq => by
        have hq0 : 0 < q := by
          have : (0 : ℝ) < q := hz.trans (hQ q hq)
          exact_mod_cast this
        have h1 := card_mult closed α β q hq0 h
        rw [abs_le] at h1
        have h2 : (β - α) / q ≤ (β - α) / z := div_le_div_of_nonneg_left hL hz (hQ q hq).le
        linarith
    _ = Q.card * ((β - α) / z + 1) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Removing the condition "coprime to `Q`" changes a weighted sum by at most the number of
integers having a prime factor in `Q`. -/
theorem removal {E : Type*} [NormedAddCommGroup E] (N : Finset ℤ) (P Q : Finset ℕ)
    (f : ℤ → E) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖∑ n ∈ N.filter (CopA (P ∪ Q)), f n - ∑ n ∈ N.filter (CopA P), f n‖ ≤
      ((N.filter (fun n => ¬ CopA Q n)).card : ℝ) := by
  classical
  have hcop : ∀ n, CopA (P ∪ Q) n ↔ CopA P n ∧ CopA Q n := by
    intro n
    simp only [CopA, Finset.mem_union]
    constructor
    · intro h; exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
    · rintro ⟨h1, h2⟩ p (hp | hp)
      exacts [h1 p hp, h2 p hp]
  have hsplit := Finset.sum_filter_add_sum_filter_not (N.filter (CopA P)) (CopA Q) f
  have heq : (N.filter (CopA P)).filter (CopA Q) = N.filter (CopA (P ∪ Q)) := by
    rw [Finset.filter_filter]; exact Finset.filter_congr fun n _ => (hcop n).symm
  rw [heq] at hsplit
  rw [← hsplit, sub_add_cancel_left, norm_neg]
  calc _ ≤ ∑ n ∈ (N.filter (CopA P)).filter (fun n => ¬ CopA Q n), ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ (N.filter (CopA P)).filter (fun n => ¬ CopA Q n), (1 : ℝ) :=
        Finset.sum_le_sum fun n _ => hf n
    _ = (((N.filter (CopA P)).filter (fun n => ¬ CopA Q n)).card : ℝ) := by simp
    _ ≤ ((N.filter (fun n => ¬ CopA Q n)).card : ℝ) := by
        refine Nat.cast_le.2 (Finset.card_le_card fun n hn => ?_)
        simp only [Finset.mem_filter] at hn ⊢
        exact ⟨hn.1.1, hn.2⟩

/-- `gcd(n, m′) = 1` iff no prime of `m′` divides `n`. -/
theorem gcd_eq_one_iff (m : ℕ) (hm : m ≠ 0) (n : ℤ) :
    Int.gcd n m = 1 ↔ CopA m.primeFactors n := by
  have hg : Int.gcd n m = Nat.gcd n.natAbs m := by simp [Int.gcd]
  rw [hg]
  constructor
  · intro h p hp hpn
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h1 : p ∣ n.natAbs := Int.natCast_dvd.1 hpn
    have h2 : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have := Nat.dvd_gcd h1 h2
    rw [h] at this
    exact hpp.one_lt.ne' (Nat.dvd_one.1 this)
  · intro h
    refine Nat.coprime_of_dvd fun k hk h1 h2 => ?_
    exact h k (Nat.mem_primeFactors.2 ⟨hk, h2, hm⟩) (Int.natCast_dvd.2 h1)

/-! ### The character sums -/

/-- Pólya–Vinogradov on `(d⁻¹ J₀) ∩ ℤ`: `‖∑_{n ∈ J₀, d ∣ n} χ(n)‖ ≤ √r ln r`. -/
theorem char_sum_mult_le (hPV : PolyaVinogradov) (closed : Bool) (α β : ℝ) (d : ℕ) (hd : 0 < d)
    (r : ℕ) (χ : DirichletCharacter ℂ r) (hr : 1 < r) (hχ : χ.IsPrimitive) :
    ‖∑ n ∈ (intsIn closed α β).filter (fun n => (d : ℤ) ∣ n), χ (n : ZMod r)‖ ≤
      sqrt r * log r := by
  have hr0 : 0 ≤ sqrt r * log r :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by exact_mod_cast hr.le))
  have hIoc : ∃ a b : ℤ, intsIn closed (α / d) (β / d) = Finset.Ioc a b := by
    cases closed
    · exact ⟨⌊α / d⌋, ⌊β / d⌋, by simp [intsIn]⟩
    · refine ⟨⌈α / d⌉ - 1, ⌊β / d⌋, ?_⟩
      simp only [intsIn, ite_true]
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  obtain ⟨a, b, hab⟩ := hIoc
  have hPVab : ‖∑ m ∈ Finset.Ioc a b, χ (m : ZMod r)‖ ≤ sqrt r * log r := by
    rcases le_or_gt b a with h | h
    · rw [Finset.Ioc_eq_empty (not_lt.2 h)]; simpa using hr0
    · have := hPV r χ hr hχ a (b - a).toNat (by omega)
      have hb : a + ((b - a).toNat : ℤ) = b := by omega
      rw [hb] at this; exact this.le
  rw [intsIn_filter_dvd closed α β d hd, Finset.sum_map, hab]
  simp only [Function.Embedding.coeFn_mk, Int.cast_mul, Int.cast_natCast, map_mul]
  rw [← Finset.mul_sum, norm_mul]
  calc _ ≤ 1 * (sqrt r * log r) :=
        mul_le_mul (DirichletCharacter.norm_le_one χ _) hPVab (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- `χ(n) ≠ 0` forces `n` to be coprime to every prime of `r`. -/
theorem copA_of_char_ne_zero (r : ℕ) (χ : DirichletCharacter ℂ r) (R : Finset ℕ)
    (hR : ∀ p ∈ R, p.Prime ∧ p ∣ r) (n : ℤ) (h : χ (n : ZMod r) ≠ 0) : CopA R n := by
  intro p hp hpn
  apply h
  apply MulChar.map_nonunit
  intro hu
  obtain ⟨hpp, hpr⟩ := hR p hp
  have := Fact.mk hpp
  have hu' := hu.map (ZMod.castHom hpr (ZMod p))
  rw [map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd n p).2 hpn] at hu'
  exact not_isUnit_zero hu'

/-! ### Assembly helpers -/

theorem one_le_two_mul_of_loglog (z : ℝ) (hz : 16 ≤ z) (ℓ₀ : ℕ) (hℓ : 8 * log (log z) ≤ ℓ₀) :
    1 ≤ 2 * ℓ₀ := by
  have := loglog_gt_one z hz
  have h : (1 : ℝ) ≤ ℓ₀ := by linarith
  have : 1 ≤ ℓ₀ := by exact_mod_cast h
  omega

/-- Split the primes of `m` into `P` (`≤ z`) and `Q` (`> z`). -/
theorem split_primes (m : ℕ) (z : ℝ) : ∃ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) ∧
    (∀ p ∈ P, (p : ℝ) ≤ z) ∧ (∀ q ∈ Q, z < q) ∧ P ∪ Q = m.primeFactors ∧ Disjoint P Q ∧
    (Q.card : ℝ) ≤ omega m := by
  classical
  refine ⟨m.primeFactors.filter (fun p => (p : ℝ) ≤ z),
    m.primeFactors.filter (fun p => ¬ (p : ℝ) ≤ z),
    fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1,
    fun p hp => (Finset.mem_filter.1 hp).2, fun p hp => not_le.1 (Finset.mem_filter.1 hp).2,
    Finset.filter_union_filter_not_eq _ _, Finset.disjoint_filter_filter_not _ _ _, ?_⟩
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

/-- The truncation error: `∑_{s ⊆ A, #s = k} #{n ∈ J₀ : e_s ∣ n} ≤ len · T_A + z^k`. -/
theorem sieve_err_le (closed : Bool) (α β : ℝ) (h : α ≤ β) (A : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime) (z : ℝ) (hz : 1 ≤ z) (hAz : ∀ p ∈ A, (p : ℝ) ≤ z) (k : ℕ) :
    ∑ s ∈ A.powersetCard k,
        (((intsIn closed α β).filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n)).card : ℝ) ≤
      (β - α) * ∑ s ∈ A.powerset.filter (fun s => k ≤ s.card), (1 : ℝ) / sqP s + z ^ k := by
  classical
  have hsub : A.powersetCard k ⊆ A.powerset.filter (fun s => k ≤ s.card) := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hs.1, hs.2.ge⟩
  have hsub' : A.powersetCard k ⊆ A.powerset.filter (fun s => s.card ≤ k) := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hs.1, hs.2.le⟩
  have hprime : ∀ s ∈ A.powersetCard k, ∀ p ∈ s, p.Prime := fun s hs p hp =>
    hA p ((Finset.mem_powersetCard.1 hs).1 hp)
  have hL : 0 ≤ β - α := sub_nonneg.2 h
  calc ∑ s ∈ A.powersetCard k,
        (((intsIn closed α β).filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n)).card : ℝ)
      ≤ ∑ s ∈ A.powersetCard k, ((β - α) * (1 / sqP s) + 1) := by
        apply Finset.sum_le_sum
        intro s hs
        have := card_mult closed α β (sqP s) (sqP_pos s (hprime s hs)) h
        rw [abs_le] at this
        rw [mul_one_div]; linarith [this.2]
    _ = (β - α) * ∑ s ∈ A.powersetCard k, (1 : ℝ) / sqP s + (A.powersetCard k).card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    _ ≤ (β - α) * ∑ s ∈ A.powerset.filter (fun s => k ≤ s.card), (1 : ℝ) / sqP s + z ^ k := by
        gcongr ?_ + ?_
        · exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) hL
        · exact (Nat.cast_le.2 (Finset.card_le_card hsub')).trans
            (card_small_subsets A hA z hz hAz k)

/-- Main term of (1):
`|∑_{#s<k} (−1)^{#s} #{n ∈ J₀ : e_s ∣ n} − len ∑_{#s<k} (−1)^{#s}/e_s| ≤ z^k`. -/
theorem main_count_approx (closed : Bool) (α β : ℝ) (h : α ≤ β) (A : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime) (z : ℝ) (hz : 1 ≤ z) (hAz : ∀ p ∈ A, (p : ℝ) ≤ z) (k : ℕ) :
    |∑ s ∈ A.powerset.filter (fun s => s.card < k),
        (-1 : ℝ) ^ s.card * (((intsIn closed α β).filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n)).card : ℝ)
      - (β - α) * ∑ s ∈ A.powerset.filter (fun s => s.card < k), (-1 : ℝ) ^ s.card / sqP s| ≤
      z ^ k := by
  classical
  have hsub' : A.powerset.filter (fun s => s.card < k) ⊆ A.powerset.filter (fun s => s.card ≤ k) :=
    fun s hs => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2.le⟩
  have hprime : ∀ s ∈ A.powerset.filter (fun s => s.card < k), ∀ p ∈ s, p.Prime :=
    fun s hs p hp => hA p ((Finset.mem_powerset.1 (Finset.mem_filter.1 hs).1) hp)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ s ∈ A.powerset.filter (fun s => s.card < k), (1 : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
        have := card_mult closed α β (sqP s) (sqP_pos s (hprime s hs)) h
        rw [show (-1 : ℝ) ^ s.card *
              (((intsIn closed α β).filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n)).card : ℝ) -
              (β - α) * ((-1 : ℝ) ^ s.card / sqP s) = (-1 : ℝ) ^ s.card *
              ((((intsIn closed α β).filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n)).card : ℝ) -
                (β - α) / sqP s) by ring, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact this
    _ ≤ z ^ k := by
        rw [Finset.sum_const, nsmul_one]
        exact (Nat.cast_le.2 (Finset.card_le_card hsub')).trans (card_small_subsets A hA z hz hAz k)

/-- Completing the truncated Möbius sum: `|∑_{#s<k} (−1)^{#s}/e_s − ∏_A (1 − 1/p)| ≤ T_A`. -/
theorem trunc_euler (A : Finset ℕ) (k : ℕ) :
    |∑ s ∈ A.powerset.filter (fun s => s.card < k), (-1 : ℝ) ^ s.card / sqP s -
        ∏ p ∈ A, (1 - (1 : ℝ) / p)| ≤
      ∑ s ∈ A.powerset.filter (fun s => k ≤ s.card), (1 : ℝ) / sqP s := by
  classical
  rw [euler_prod_eq, ← Finset.sum_filter_add_sum_filter_not A.powerset (fun s => s.card < k)]
  rw [sub_add_cancel_left, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr (by ext s; simp) fun s _ => ?_
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]

end Brun

open Brun

/-- **L3.3(1)** coprime count. -/
theorem lemma_3_3_1 (z : ℝ) (ℓ₀ m' : ℕ) (closed : Bool) (α β : ℝ)
    (hz : 16 ≤ z) (hℓ : 8 * log (log z) ≤ ℓ₀) (hm : 1 ≤ m') (_hα : 0 ≤ α) (hαβ : α ≤ β) :
    |(((intsIn closed α β).filter (fun n => Int.gcd n m' = 1)).card : ℝ) -
        (Nat.totient m' : ℝ) / m' * (β - α)| ≤
      (2 * omega m' / z + 2 * exp (-(ℓ₀ : ℝ))) * (β - α) + 2 * z ^ (2 * ℓ₀) + omega m' := by
  classical
  have hz1 : (1 : ℝ) ≤ z := by linarith
  have hz0 : (0 : ℝ) < z := by linarith
  have hL : 0 ≤ β - α := sub_nonneg.2 hαβ
  have hk : 1 ≤ 2 * ℓ₀ := one_le_two_mul_of_loglog z hz ℓ₀ hℓ
  obtain ⟨P, Q, hPp, hPz, hQz, hPQ, hdisj, hQω⟩ := split_primes m' z
  have hfilt : (intsIn closed α β).filter (fun n => Int.gcd n m' = 1) =
      (intsIn closed α β).filter (CopA (P ∪ Q)) := by
    rw [hPQ]; exact Finset.filter_congr (fun n _ => gcd_eq_one_iff m' (by omega) n)
  rw [hfilt]
  set N := intsIn closed α β with hN
  set T := ∑ s ∈ P.powerset.filter (fun s => 2 * ℓ₀ ≤ s.card), (1 : ℝ) / sqP s with hTdef
  have hT : T ≤ exp (-(ℓ₀ : ℝ)) := tail_exp P hPp z hz hPz ℓ₀ hℓ
  -- removal of the primes `> z`
  have h1 : |((N.filter (CopA (P ∪ Q))).card : ℝ) - (N.filter (CopA P)).card| ≤
      Q.card * ((β - α) / z + 1) := by
    have := removal (E := ℝ) N P Q (fun _ => 1) (by simp)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Real.norm_eq_abs] at this
    exact this.trans (card_not_copA_le closed α β hαβ Q z hz0 hQz)
  -- truncated sieve
  have h2 : |((N.filter (CopA P)).card : ℝ) -
      ∑ s ∈ P.powerset.filter (fun s => s.card < 2 * ℓ₀),
        (-1 : ℝ) ^ s.card * ((N.filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n)).card : ℝ)| ≤
      (β - α) * T + z ^ (2 * ℓ₀) := by
    have := sieve_approx (E := ℝ) N P hPp _ hk (fun _ => 1) (by simp)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Real.norm_eq_abs, smul_eq_mul] at this
    exact this.trans (sieve_err_le closed α β hαβ P hPp z hz1 hPz _)
  have h3 := main_count_approx closed α β hαβ P hPp z hz1 hPz (2 * ℓ₀)
  rw [← hN] at h3
  have h4 := trunc_euler P (2 * ℓ₀)
  rw [← hTdef] at h4
  have h5 := euler_prod_sub_le P Q hdisj z hz0 (fun p hp => (hPp p hp).one_lt.le) hQz
  rw [hPQ, ← totient_div_eq m' hm] at h5
  set S := ∑ s ∈ P.powerset.filter (fun s => s.card < 2 * ℓ₀), (-1 : ℝ) ^ s.card / sqP s
  have h4' : |(β - α) * S - (β - α) * ∏ p ∈ P, (1 - (1 : ℝ) / p)| ≤ (β - α) * T := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hL]; exact mul_le_mul_of_nonneg_left h4 hL
  have h5' : |(β - α) * ∏ p ∈ P, (1 - (1 : ℝ) / p) - (β - α) * ((Nat.totient m' : ℝ) / m')| ≤
      (β - α) * (Q.card / z) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hL]; exact mul_le_mul_of_nonneg_left h5 hL
  have e1 : (β - α) * T ≤ (β - α) * exp (-(ℓ₀ : ℝ)) := mul_le_mul_of_nonneg_left hT hL
  have e2 : (Q.card : ℝ) * ((β - α) / z) ≤ (omega m') * ((β - α) / z) :=
    mul_le_mul_of_nonneg_right hQω (div_nonneg hL hz0.le)
  have e3 : (β - α) * ((Q.card : ℝ) / z) ≤ (β - α) * ((omega m' : ℝ) / z) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hQω hz0.le) hL
  set M := ∑ s ∈ P.powerset.filter (fun s => s.card < 2 * ℓ₀),
        (-1 : ℝ) ^ s.card * ((N.filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n)).card : ℝ)
  have e4 : (Q.card : ℝ) * ((β - α) / z + 1) ≤ (omega m') * ((β - α) / z) + omega m' := by
    rw [mul_add, mul_one]; linarith
  have e5 : (β - α) * ((omega m' : ℝ) / z) = (omega m') * ((β - α) / z) := by ring
  have e6 : (2 * omega m' / z + 2 * exp (-(ℓ₀ : ℝ))) * (β - α) =
      2 * ((omega m') * ((β - α) / z)) + 2 * ((β - α) * exp (-(ℓ₀ : ℝ))) := by ring
  have e7 : (Nat.totient m' : ℝ) / m' * (β - α) = (β - α) * ((Nat.totient m' : ℝ) / m') := by ring
  rw [e6, e7]
  rw [abs_le] at h1 h2 h3 h4' h5' ⊢
  constructor <;> linarith

/-- **L3.3(2)** character twist (uses Pólya–Vinogradov). -/
theorem lemma_3_3_2 (hPV : PolyaVinogradov) (z : ℝ) (ℓ₀ m' : ℕ) (closed : Bool) (α β : ℝ)
    (hz : 16 ≤ z) (hℓ : 8 * log (log z) ≤ ℓ₀) (hm : 1 ≤ m') (_hα : 0 ≤ α) (hαβ : α ≤ β)
    (r : ℕ) (χ : DirichletCharacter ℂ r) (hr : 1 < r) (hχ : χ.IsPrimitive) (_hrm : r ∣ m') :
    ‖∑ n ∈ (intsIn closed α β).filter (fun n => Int.gcd n m' = 1), χ (n : ZMod r)‖ ≤
      (omega m' / z + exp (-(ℓ₀ : ℝ))) * (β - α) + z ^ (2 * ℓ₀) * sqrt r * log r +
        z ^ (2 * ℓ₀) + omega m' := by
  classical
  have hz1 : (1 : ℝ) ≤ z := by linarith
  have hz0 : (0 : ℝ) < z := by linarith
  have hL : 0 ≤ β - α := sub_nonneg.2 hαβ
  have hk : 1 ≤ 2 * ℓ₀ := one_le_two_mul_of_loglog z hz ℓ₀ hℓ
  obtain ⟨P, Q, hPp, hPz, hQz, hPQ, hdisj, hQω⟩ := split_primes m' z
  set P' := P.filter (fun p => ¬ p ∣ r) with hP'
  have hPp' : ∀ p ∈ P', p.Prime := fun p hp => hPp p (Finset.mem_filter.1 hp).1
  have hPz' : ∀ p ∈ P', (p : ℝ) ≤ z := fun p hp => hPz p (Finset.mem_filter.1 hp).1
  have hf : ∀ n : ℤ, ‖χ (n : ZMod r)‖ ≤ 1 := fun n => DirichletCharacter.norm_le_one χ _
  set N := intsIn closed α β with hN
  set f : ℤ → ℂ := fun n => χ (n : ZMod r) with hfdef
  -- drop the primes of `r` from the sieving set
  have hsum : ∑ n ∈ N.filter (fun n => Int.gcd n m' = 1), f n =
      ∑ n ∈ N.filter (CopA (P' ∪ Q)), f n := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h0 : f n = 0
    · simp [h0]
    have hR := copA_of_char_ne_zero r χ (P.filter (fun p => p ∣ r))
      (fun p hp => ⟨hPp p (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2⟩) n h0
    have : Int.gcd n m' = 1 ↔ CopA (P' ∪ Q) n := by
      rw [gcd_eq_one_iff m' (by omega), ← hPQ]
      constructor
      · intro h p hp
        exact h p (Finset.union_subset_union (Finset.filter_subset _ P) le_rfl hp)
      · intro h p hp
        rcases Finset.mem_union.1 hp with hp | hp
        · by_cases hpr : p ∣ r
          · exact hR p (Finset.mem_filter.2 ⟨hp, hpr⟩)
          · exact h p (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, hpr⟩))
        · exact h p (Finset.mem_union_right _ hp)
    simp only [this]
  rw [hsum]
  set T := ∑ s ∈ P'.powerset.filter (fun s => 2 * ℓ₀ ≤ s.card), (1 : ℝ) / sqP s with hTdef
  have hT : T ≤ exp (-(ℓ₀ : ℝ)) := tail_exp P' hPp' z hz hPz' ℓ₀ hℓ
  have h1 : ‖∑ n ∈ N.filter (CopA (P' ∪ Q)), f n - ∑ n ∈ N.filter (CopA P'), f n‖ ≤
      Q.card * ((β - α) / z + 1) :=
    (removal N P' Q f hf).trans (card_not_copA_le closed α β hαβ Q z hz0 hQz)
  set M := ∑ s ∈ P'.powerset.filter (fun s => s.card < 2 * ℓ₀),
    ((-1 : ℝ) ^ s.card) • ∑ n ∈ N.filter (fun n => ((sqP s : ℕ) : ℤ) ∣ n), f n with hM
  have h2 : ‖∑ n ∈ N.filter (CopA P'), f n - M‖ ≤ (β - α) * T + z ^ (2 * ℓ₀) :=
    (sieve_approx N P' hPp' _ hk f hf).trans (sieve_err_le closed α β hαβ P' hPp' z hz1 hPz' _)
  have h3 : ‖M‖ ≤ z ^ (2 * ℓ₀) * (sqrt r * log r) := by
    have hsub' : P'.powerset.filter (fun s => s.card < 2 * ℓ₀) ⊆
        P'.powerset.filter (fun s => s.card ≤ 2 * ℓ₀) :=
      fun s hs => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2.le⟩
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ s ∈ P'.powerset.filter (fun s => s.card < 2 * ℓ₀), sqrt r * log r := by
          refine Finset.sum_le_sum fun s hs => ?_
          rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          exact char_sum_mult_le hPV closed α β (sqP s) (sqP_pos s fun p hp =>
            hPp' p ((Finset.mem_powerset.1 (Finset.mem_filter.1 hs).1) hp)) r χ hr hχ
      _ ≤ z ^ (2 * ℓ₀) * (sqrt r * log r) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hpos : 0 ≤ sqrt r * log r :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by exact_mod_cast hr.le))
          exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (Finset.card_le_card hsub')).trans
            (card_small_subsets P' hPp' z hz1 hPz' _)) hpos
  have e1 : (β - α) * T ≤ (β - α) * exp (-(ℓ₀ : ℝ)) := mul_le_mul_of_nonneg_left hT hL
  have e4 : (Q.card : ℝ) * ((β - α) / z + 1) ≤ (omega m') * ((β - α) / z) + omega m' := by
    have : (Q.card : ℝ) * ((β - α) / z) ≤ (omega m') * ((β - α) / z) :=
      mul_le_mul_of_nonneg_right hQω (div_nonneg hL hz0.le)
    rw [mul_add, mul_one]; linarith
  have htri : ‖∑ n ∈ N.filter (CopA (P' ∪ Q)), f n‖ ≤
      ‖∑ n ∈ N.filter (CopA (P' ∪ Q)), f n - ∑ n ∈ N.filter (CopA P'), f n‖ +
        ‖∑ n ∈ N.filter (CopA P'), f n - M‖ + ‖M‖ := by
    have := norm_add₃_le (a := ∑ n ∈ N.filter (CopA (P' ∪ Q)), f n - ∑ n ∈ N.filter (CopA P'), f n)
      (b := ∑ n ∈ N.filter (CopA P'), f n - M) (c := M)
    simpa using this
  have e6 : (omega m' / z + exp (-(ℓ₀ : ℝ))) * (β - α) =
      (omega m') * ((β - α) / z) + (β - α) * exp (-(ℓ₀ : ℝ)) := by ring
  rw [e6]
  nlinarith [htri, h1, h2, h3, e1, e4]

end IntegerFactorization
