module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Presheaf

@[expose] public section

/-!
# Counting coprime pairs in a box (for `card_Gbox_gt_quarter`)

Pure number theory (no `Params`): for `G ≥ 15`, the number of pairs `(a, b) ∈ [G, 2G]²` with
`gcd(a, b) = 1` and `3 ∤ ab` is `≥ 0.27 (G+1)² − O(G log G)`. Proof: truncated Möbius inversion
`1_{gcd = 1} ≥ ∑_{e ≤ 30} μ(e) 1_{e ∣ a, e ∣ b} − ∑_{30 < e ≤ 2G} 1_{e ∣ a, e ∣ b}`; the main term
is `(4/9)(G+1)² ∑_{e ≤ 30, 3 ∤ e} μ(e)/e² ≥ 0.3036 (G+1)²` (a `decide +kernel` computation) and the
tail is `≤ (4/9)(G+1)²·(2/31) + O(G log G)`. (The exact density is `3/π² ≈ 0.304`; the truncation
loses only the constant, leaving a margin over `1/4`.) Then `cp_le_box` removes the pairs with
`gcd(ab, N) > 1`, and `box_final` is the numeric conclusion.
-/

namespace IntegerFactorization.BoxCount

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem moeb_sum (M a b : ℕ) (ha : 0 < a) (haM : a ≤ M) :
    (∑ e ∈ Icc 1 M, if e ∣ a ∧ e ∣ b then (μ e : ℤ) else 0) = if Nat.Coprime a b then 1 else 0 := by
  have h1 : (∑ e ∈ Icc 1 M, if e ∣ a ∧ e ∣ b then (μ e : ℤ) else 0)
      = ∑ e ∈ (Nat.gcd a b).divisors, (μ e : ℤ) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext e
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, ← Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, (Nat.gcd_pos_of_pos_left _ ha).ne'⟩
    · rintro ⟨h3, -⟩
      have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ha) h3
      exact ⟨⟨Nat.pos_of_dvd_of_pos h3 (Nat.gcd_pos_of_pos_left _ ha),
        this.trans ((Nat.gcd_le_left _ ha).trans haM)⟩, h3⟩
  rw [h1]
  have := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd a b)) (moebius_mul_coe_zeta)
  simp only [coe_mul_zeta_apply] at this
  rw [this]
  rw [ArithmeticFunction.one_apply]

/-- number of multiples of `d` in `[G, 2G]`. -/
theorem mult_card (G d : ℕ) (hG : 1 ≤ G) :
    #{x ∈ Icc G (2 * G) | d ∣ x} = 2 * G / d - (G - 1) / d := by
  have h1 : #{x ∈ Ioc 0 (2 * G) | d ∣ x} = 2 * G / d := Nat.Ioc_filter_dvd_card_eq_div _ _
  have h2 : #{x ∈ Ioc 0 (G - 1) | d ∣ x} = (G - 1) / d := Nat.Ioc_filter_dvd_card_eq_div _ _
  have h3 : (Ioc 0 (2 * G)).filter (d ∣ ·) =
      (Ioc 0 (G - 1)).filter (d ∣ ·) ∪ (Icc G (2 * G)).filter (d ∣ ·) := by
    ext x; simp only [mem_filter, mem_union, mem_Ioc, mem_Icc]; omega
  have h4 : Disjoint ((Ioc 0 (G - 1)).filter (d ∣ ·)) ((Icc G (2 * G)).filter (d ∣ ·)) := by
    rw [Finset.disjoint_left]; intro x; simp only [mem_filter, mem_Ioc, mem_Icc]; omega
  rw [h3, card_union_of_disjoint h4, h2] at h1
  omega

theorem mult_bound (G d : ℕ) (hG : 1 ≤ G) (hd : 0 < d) :
    |(#{x ∈ Icc G (2 * G) | d ∣ x} : ℝ) - ((G : ℝ) + 1) / d| ≤ 1 := by
  rw [mult_card G d hG]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hle : (G - 1) / d ≤ 2 * G / d := Nat.div_le_div_right (by omega)
  rw [Nat.cast_sub hle]
  have e1 : ((2 * G / d : ℕ) : ℝ) ≤ (2 * G : ℝ) / d := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 * G) (n := d); simpa using this
  have e2 : (2 * G : ℝ) / d - 1 < ((2 * G / d : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one ((2 * G : ℝ) / d)
    rw [show (2 * G : ℝ) = ((2 * G : ℕ) : ℝ) by push_cast; ring, Nat.floor_div_eq_div] at this
    push_cast at this ⊢; linarith
  have e3 : (((G - 1) / d : ℕ) : ℝ) ≤ ((G - 1 : ℕ) : ℝ) / d := Nat.cast_div_le
  have e4 : ((G - 1 : ℕ) : ℝ) / d - 1 < (((G - 1) / d : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (((G - 1 : ℕ) : ℝ) / d)
    rwa [Nat.floor_div_eq_div, ← sub_lt_iff_lt_add] at this
  have hG1 : ((G - 1 : ℕ) : ℝ) = (G : ℝ) - 1 := by rw [Nat.cast_sub hG]; simp
  rw [hG1] at e3 e4
  have : ((G : ℝ) + 1) / d = (2 * G : ℝ) / d - ((G : ℝ) - 1) / d := by
    field_simp; ring
  rw [this, abs_le]
  constructor <;> linarith

/-- multiples of `e` in `[G,2G]` not divisible by `3`. -/
def Acnt (G e : ℕ) : ℕ := #{x ∈ Icc G (2 * G) | ¬ 3 ∣ x ∧ e ∣ x}

theorem Acnt_zero (G e : ℕ) (he : 3 ∣ e) : Acnt G e = 0 := by
  unfold Acnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro x - ⟨h1, h2⟩; exact h1 (he.trans h2)

theorem Acnt_eq (G e : ℕ) (he : ¬ 3 ∣ e) :
    Acnt G e + #{x ∈ Icc G (2 * G) | 3 * e ∣ x} = #{x ∈ Icc G (2 * G) | e ∣ x} := by
  unfold Acnt
  have hc : Nat.Coprime 3 e := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 he
  have : (Icc G (2 * G)).filter (e ∣ ·) = (Icc G (2 * G)).filter (fun x => ¬ 3 ∣ x ∧ e ∣ x) ∪
      (Icc G (2 * G)).filter (fun x => 3 * e ∣ x) := by
    ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hx, hex⟩
      by_cases h3 : 3 ∣ x
      · right; exact ⟨hx, hc.mul_dvd_of_dvd_of_dvd h3 hex⟩
      · left; exact ⟨hx, h3, hex⟩
    · rintro (⟨hx, -, h⟩ | ⟨hx, h⟩)
      · exact ⟨hx, h⟩
      · exact ⟨hx, (Dvd.intro_left 3 rfl).trans h⟩
  have hd : Disjoint ((Icc G (2 * G)).filter (fun x => ¬ 3 ∣ x ∧ e ∣ x))
      ((Icc G (2 * G)).filter (fun x => 3 * e ∣ x)) := by
    rw [Finset.disjoint_left]
    rintro x hx hx'
    simp only [mem_filter] at hx hx'
    exact hx.2.1 ((Dvd.intro _ rfl).trans hx'.2)
  rw [this, card_union_of_disjoint hd]

theorem Acnt_bound (G e : ℕ) (hG : 1 ≤ G) (he : 0 < e) (h3 : ¬ 3 ∣ e) :
    |(Acnt G e : ℝ) - 2 / 3 * (((G : ℝ) + 1) / e)| ≤ 2 := by
  have h := Acnt_eq G e h3
  have b1 := mult_bound G e hG he
  have b2 := mult_bound G (3 * e) hG (by omega)
  have h' : (Acnt G e : ℝ) = #{x ∈ Icc G (2 * G) | e ∣ x} - #{x ∈ Icc G (2 * G) | 3 * e ∣ x} := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast h
  rw [abs_le] at b1 b2
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have : ((G : ℝ) + 1) / ((3 * e : ℕ) : ℝ) = (1 / 3) * (((G : ℝ) + 1) / e) := by
    push_cast; field_simp
  rw [this] at b2
  exact abs_le.2 ⟨by rw [h']; linarith [b1.1, b1.2, b2.1, b2.2],
    by rw [h']; linarith [b1.1, b1.2, b2.1, b2.2]⟩

theorem Acnt_le (G e : ℕ) (hG : 1 ≤ G) (he : 0 < e) :
    (Acnt G e : ℝ) ≤ 2 / 3 * (((G : ℝ) + 1) / e) + 2 := by
  by_cases h3 : 3 ∣ e
  · rw [Acnt_zero G e h3]
    have : (0 : ℝ) ≤ ((G : ℝ) + 1) / e := by positivity
    simp only [Nat.cast_zero]; linarith
  · have := Acnt_bound G e hG he h3
    rw [abs_le] at this; linarith [this.2]

theorem S30 : (3184 / 4650 : ℚ) ≤
    ∑ e ∈ Icc 1 30, (if 3 ∣ e then 0 else (μ e : ℚ) / ((e : ℚ) ^ 2)) := by
  decide +kernel

/-- The set of integers in `[G, 2G]` prime to `3`. -/
def Tset (G : ℕ) : Finset ℕ := (Icc G (2 * G)).filter (fun x => ¬ 3 ∣ x)

/-- Coprime pairs of `Tset`. -/
def cpset (G : ℕ) : Finset (ℕ × ℕ) :=
  (Tset G ×ˢ Tset G).filter (fun g => Nat.Coprime g.1 g.2)

theorem pair_count (G e : ℕ) :
    #{g ∈ Tset G ×ˢ Tset G | e ∣ g.1 ∧ e ∣ g.2} = Acnt G e * Acnt G e := by
  rw [Finset.filter_product (fun x => e ∣ x) (fun x => e ∣ x), card_product]
  unfold Acnt Tset
  rw [Finset.filter_filter]

theorem pair_lower (G a b : ℕ) (hG : 15 ≤ G) (ha : a ∈ Tset G) (_hb : b ∈ Tset G) :
    (∑ e ∈ Icc 1 30, (μ e : ℝ) * (if e ∣ a ∧ e ∣ b then 1 else 0)) -
      ∑ e ∈ Ioc 30 (2 * G), (if e ∣ a ∧ e ∣ b then (1 : ℝ) else 0) ≤
      if Nat.Coprime a b then 1 else 0 := by
  unfold Tset at ha
  simp only [mem_filter, mem_Icc] at ha
  have h := moeb_sum (2 * G) a b (by omega) (by omega)
  have h' : (∑ e ∈ Icc 1 (2 * G), if e ∣ a ∧ e ∣ b then (μ e : ℝ) else 0) =
      if Nat.Coprime a b then 1 else 0 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h
    simp only [Int.cast_sum, apply_ite Int.cast, Int.cast_zero, Int.cast_one] at this
    exact this
  rw [← h']
  have hsplit : Icc 1 (2 * G) = Icc 1 30 ∪ Ioc 30 (2 * G) := by
    ext x; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hdis : Disjoint (Icc 1 30) (Ioc 30 (2 * G)) := by
    rw [Finset.disjoint_left]; intro x; simp only [mem_Icc, mem_Ioc]; omega
  rw [hsplit, sum_union hdis]
  have e1 : (∑ e ∈ Icc 1 30, (μ e : ℝ) * (if e ∣ a ∧ e ∣ b then 1 else 0)) =
      ∑ e ∈ Icc 1 30, if e ∣ a ∧ e ∣ b then (μ e : ℝ) else 0 := by
    refine sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [e1]
  have e2 : -(∑ e ∈ Ioc 30 (2 * G), (if e ∣ a ∧ e ∣ b then (1 : ℝ) else 0)) ≤
      ∑ e ∈ Ioc 30 (2 * G), if e ∣ a ∧ e ∣ b then (μ e : ℝ) else 0 := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun e _ => ?_
    split_ifs
    · have := abs_moebius_le_one (n := e)
      have h2 : |((μ e : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast this
      linarith [(abs_le.1 h2).1]
    · simp
  linarith

theorem cp_sum_lower (G : ℕ) (hG : 15 ≤ G) :
    (∑ e ∈ Icc 1 30, (μ e : ℝ) * ((Acnt G e : ℝ) * Acnt G e)) -
      ∑ e ∈ Ioc 30 (2 * G), ((Acnt G e : ℝ) * Acnt G e) ≤ ((cpset G).card : ℝ) := by
  have hcard : ((cpset G).card : ℝ) = ∑ g ∈
      Tset G ×ˢ Tset G, if Nat.Coprime g.1 g.2 then (1 : ℝ) else 0 := by
    unfold cpset; rw [Finset.sum_boole]
  have key : ∀ e : ℕ, (∑ g ∈ Tset G ×ˢ Tset G, if e ∣ g.1 ∧ e ∣ g.2 then (1 : ℝ) else 0) =
      (Acnt G e : ℝ) * Acnt G e := by
    intro e
    rw [Finset.sum_boole]
    exact_mod_cast pair_count G e
  rw [hcard]
  calc _ = ∑ g ∈ Tset G ×ˢ Tset G,
      ((∑ e ∈ Icc 1 30, (μ e : ℝ) * (if e ∣ g.1 ∧ e ∣ g.2 then 1 else 0)) -
      ∑ e ∈ Ioc 30 (2 * G), (if e ∣ g.1 ∧ e ∣ g.2 then (1 : ℝ) else 0)) := by
        rw [sum_sub_distrib, sum_comm, sum_comm (s := Tset G ×ˢ Tset G) (t := Ioc 30 (2 * G))]
        congr 1
        · refine sum_congr rfl fun e _ => ?_
          rw [← key e, mul_sum]
        · refine sum_congr rfl fun e _ => ?_
          rw [key e]
    _ ≤ _ := sum_le_sum fun g hg => by
        rw [mem_product] at hg
        exact pair_lower G g.1 g.2 hG hg.1 hg.2

theorem main_term (G e : ℕ) (hG : 15 ≤ G) (he : 0 < e) :
    (if 3 ∣ e then 0 else (μ e : ℝ) / ((e : ℝ) ^ 2)) * (4 / 9 * ((G : ℝ) + 1) ^ 2) - 5 *
        ((G : ℝ) + 1) ≤
      (μ e : ℝ) * ((Acnt G e : ℝ) * Acnt G e) := by
  have hG1 : (15 : ℝ) ≤ G := by exact_mod_cast hG
  by_cases h3 : 3 ∣ e
  · rw [Acnt_zero G e h3]; simp only [h3, ite_true]; push_cast; nlinarith
  · simp only [h3, ite_false]
    have hb := Acnt_bound G e (by omega) he h3
    have hu := Acnt_le G e (by omega) he
    rw [abs_le] at hb
    have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have he' : (0 : ℝ) < e := by linarith
    set a : ℝ := 2 / 3 * (((G : ℝ) + 1) / e) with ha
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a ≤ (G : ℝ) + 1 := by
      rw [ha]
      have : ((G : ℝ) + 1) / e ≤ (G : ℝ) + 1 := div_le_self (by linarith) he1
      linarith
    have hA0 : (0 : ℝ) ≤ Acnt G e := Nat.cast_nonneg _
    have hmain : (μ e : ℝ) / ((e : ℝ) ^ 2) * (4 / 9 * ((G : ℝ) + 1) ^ 2) = (μ e : ℝ) * (a * a) := by
      rw [ha]; field_simp; ring
    rw [hmain]
    have hm : |(μ e : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := e)
    have hd : |(Acnt G e : ℝ) * Acnt G e - a * a| ≤ 5 * ((G : ℝ) + 1) := by
      rw [abs_le]
      constructor <;> nlinarith [hb.1, hb.2]
    have : |(μ e : ℝ) * ((Acnt G e : ℝ) * Acnt G e - a * a)| ≤ 5 * ((G : ℝ) + 1) := by
      rw [abs_mul]
      calc _ ≤ 1 * |(Acnt G e : ℝ) * Acnt G e - a * a| :=
            mul_le_mul_of_nonneg_right hm (abs_nonneg _)
        _ ≤ _ := by linarith
    have := (abs_le.1 this).1
    nlinarith

theorem main_sum (G : ℕ) (hG : 15 ≤ G) :
    4 / 9 * ((G : ℝ) + 1) ^ 2 * (3184 / 4650) - 150 * ((G : ℝ) + 1) ≤
      ∑ e ∈ Icc 1 30, (μ e : ℝ) * ((Acnt G e : ℝ) * Acnt G e) := by
  have h1 := sum_le_sum (s := Icc 1 30) fun e he => main_term G e hG (mem_Icc.1 he).1
  rw [sum_sub_distrib, ← sum_mul, sum_const, Nat.card_Icc] at h1
  have hS : ((3184 / 4650 : ℚ) : ℝ) ≤
      ((∑ e ∈ Icc 1 30, (if 3 ∣ e then 0 else (μ e : ℚ) / ((e : ℚ) ^ 2)) : ℚ) : ℝ) :=
    Rat.cast_le.2 S30
  simp only [Rat.cast_sum, apply_ite Rat.cast, Rat.cast_zero, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_pow, Rat.cast_natCast] at hS
  norm_num at hS
  have hG1 : (0 : ℝ) ≤ 4 / 9 * ((G : ℝ) + 1) ^ 2 := by positivity
  simp only [nsmul_eq_mul, Nat.add_one_sub_one] at h1
  have : 4 / 9 * ((G : ℝ) + 1) ^ 2 * (3184 / 4650) ≤
      (∑ e ∈ Icc 1 30, (if 3 ∣ e then 0 else (μ e : ℝ) / ((e : ℝ) ^ 2))) *
          (4 / 9 * ((G : ℝ) + 1) ^ 2) := by
    rw [mul_comm (∑ e ∈ Icc 1 30, _)]
    exact mul_le_mul_of_nonneg_left (by norm_num at hS ⊢; exact hS) hG1
  push_cast at h1
  linarith

theorem harm_Ioc (n : ℕ) : (∑ e ∈ Ioc 30 n, (1 : ℝ) / e) ≤ 1 + Real.log n := by
  refine le_trans ?_ (harmonic_le_one_add_log n)
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp only [one_div]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro x hx; simp only [mem_Ioc, mem_Icc] at hx ⊢; omega

theorem tail_sum (G : ℕ) (hG : 15 ≤ G) :
    ∑ e ∈ Ioc 30 (2 * G), ((Acnt G e : ℝ) * Acnt G e) ≤
      4 / 9 * ((G : ℝ) + 1) ^ 2 * (2 / 31) + 8 / 3 * ((G : ℝ) + 1) * (1 + Real.log (2 * G : ℕ)) +
        8 * G := by
  have hG1 : (15 : ℝ) ≤ G := by exact_mod_cast hG
  have h1 : ∀ e ∈ Ioc 30 (2 * G), ((Acnt G e : ℝ) * Acnt G e) ≤
      4 / 9 * ((G : ℝ) + 1) ^ 2 * (1 / (e : ℝ) ^ 2) + 8 / 3 * ((G : ℝ) + 1) * (1 / e) + 4 := by
    intro e he
    have he0 : 0 < e := by simp only [mem_Ioc] at he; omega
    have hu := Acnt_le G e (by omega) he0
    have hA0 : (0 : ℝ) ≤ Acnt G e := Nat.cast_nonneg _
    have he' : (0 : ℝ) < e := by exact_mod_cast he0
    have : 4 / 9 * ((G : ℝ) + 1) ^ 2 * (1 / (e : ℝ) ^ 2) + 8 / 3 * ((G : ℝ) + 1) * (1 / e) + 4 =
        (2 / 3 * (((G : ℝ) + 1) / e) + 2) * (2 / 3 * (((G : ℝ) + 1) / e) + 2) := by
      field_simp; ring
    rw [this]
    exact mul_le_mul hu hu hA0 (by positivity)
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  have s2 : (∑ e ∈ Ioc 30 (2 * G), (1 : ℝ) / (e : ℝ) ^ 2) ≤ 2 / 31 := by
    have := sum_Ioo_inv_sq_le (α := ℝ) 30 (2 * G + 1)
    have heq : Ioc 30 (2 * G) = Ioo 30 (2 * G + 1) := by
      ext x; simp only [mem_Ioc, mem_Ioo]; omega
    rw [heq]
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => by rw [one_div])) (this.trans ?_)
    norm_num
  have s1 := harm_Ioc (2 * G)
  have s0 : (∑ e ∈ Ioc 30 (2 * G), (4 : ℝ)) ≤ 8 * G := by
    rw [sum_const, Nat.card_Ioc]
    simp only [nsmul_eq_mul]
    have : ((2 * G - 30 : ℕ) : ℝ) ≤ 2 * G := by
      have : 2 * G - 30 ≤ 2 * G := Nat.sub_le _ _
      exact_mod_cast this
    linarith
  have hp1 : (0 : ℝ) ≤ 4 / 9 * ((G : ℝ) + 1) ^ 2 := by positivity
  have hp2 : (0 : ℝ) ≤ 8 / 3 * ((G : ℝ) + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left s2 hp1, mul_le_mul_of_nonneg_left s1 hp2]

theorem cp_lower (G : ℕ) (hG : 15 ≤ G) :
    27 / 100 * ((G : ℝ) + 1) ^ 2 ≤
      ((cpset G).card : ℝ) + 300 * ((G : ℝ) + 1) * (2 + Real.log (2 * G : ℕ)) := by
  have h1 := cp_sum_lower G hG
  have h2 := main_sum G hG
  have h3 := tail_sum G hG
  have hG1 : (15 : ℝ) ≤ G := by exact_mod_cast hG
  have hL : 0 ≤ Real.log (2 * G : ℕ) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ ((2 * G : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * G)
    exact this)
  have hq : 0 ≤ ((G : ℝ) + 1) * Real.log (2 * G : ℕ) := by positivity
  nlinarith

open Classical in
/-- pure version of `Params.Gbox`. -/
noncomputable def boxset (G N : ℕ) : Finset (ℕ × ℕ) :=
  (Icc G (2 * G) ×ˢ Icc G (2 * G)).filter fun g =>
    Nat.Coprime g.1 g.2 ∧ Nat.Coprime (g.1 * g.2) (3 * N)

theorem cp_le_box (G N B : ℕ) (hG : 15 ≤ G) (hN : N ≠ 0) (hB0' : 0 < B)
    (hB : ∀ p, p.Prime → p ∣ N → B < p) :
    ((cpset G).card : ℝ) ≤ (boxset G N).card +
      (N.primeFactors.card : ℝ) * (2 * ((G : ℝ) + 1) * (((G : ℝ) + 1) / B + 1)) := by
  classical
  set I := Icc G (2 * G) with hI
  set bad : Finset (ℕ × ℕ) := (I ×ˢ I).filter (fun g => ¬ Nat.Coprime (g.1 * g.2) N) with hbad
  have hsub : cpset G ⊆ boxset G N ∪ bad := by
    intro g hg
    simp only [cpset, Tset, mem_filter, mem_product, mem_Icc] at hg
    simp only [boxset, hbad, mem_union, mem_filter, mem_product, mem_Icc]
    by_cases hc : Nat.Coprime (g.1 * g.2) N
    · left
      refine ⟨⟨hg.1.1.1, hg.1.2.1⟩, hg.2, ?_⟩
      have h3 : Nat.Coprime (g.1 * g.2) 3 := by
        refine Nat.Coprime.mul_left ?_ ?_
        · exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hg.1.1.2))
        · exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hg.1.2.2))
      exact Nat.Coprime.mul_right h3 hc
    · right
      exact ⟨⟨mem_Icc.2 hg.1.1.1, mem_Icc.2 hg.1.2.1⟩, hc⟩
  have h1 : (cpset G).card ≤ (boxset G N).card + bad.card :=
    (card_le_card hsub).trans (card_union_le _ _)
  have hbad_sub : bad ⊆ N.primeFactors.biUnion (fun p =>
      (I.filter (p ∣ ·)) ×ˢ I ∪ I ×ˢ (I.filter (p ∣ ·))) := by
    intro g hg
    simp only [hbad, mem_filter, mem_product] at hg
    obtain ⟨⟨h1, h2⟩, hc⟩ := hg
    obtain ⟨p, hp, hpd, hpN⟩ := (Nat.Prime.not_coprime_iff_dvd).1 hc
    simp only [mem_biUnion, Nat.mem_primeFactors, mem_union, mem_product, mem_filter]
    refine ⟨p, ⟨hp, hpN, hN⟩, ?_⟩
    rcases (Nat.Prime.dvd_mul hp).1 hpd with h | h
    · left; exact ⟨⟨h1, h⟩, h2⟩
    · right; exact ⟨h1, h2, h⟩
  have hcI : (I.card : ℝ) = (G : ℝ) + 1 := by
    rw [hI, Nat.card_Icc]; rw [show 2 * G + 1 - G = G + 1 by omega]; push_cast; ring
  have hper : ∀ p ∈ N.primeFactors,
      (((I.filter (p ∣ ·)) ×ˢ I ∪ I ×ˢ (I.filter (p ∣ ·))).card : ℝ) ≤
        2 * ((G : ℝ) + 1) * (((G : ℝ) + 1) / B + 1) := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    have hBp : B < p := hB p hp.1 hp.2.1
    have hp0 : 0 < p := hp.1.pos
    have hb := mult_bound G p (by omega) hp0
    rw [abs_le] at hb
    have hBr : ((B : ℝ)) < p := by exact_mod_cast hBp
    have hB0 : (0 : ℝ) < B := by exact_mod_cast hB0'
    have : ((G : ℝ) + 1) / p ≤ ((G : ℝ) + 1) / B :=
      div_le_div_of_nonneg_left (by positivity) hB0 hBr.le
    have hS : ((I.filter (p ∣ ·)).card : ℝ) ≤ ((G : ℝ) + 1) / B + 1 := by
      rw [hI]; linarith [hb.2]
    have hc := card_union_le ((I.filter (p ∣ ·)) ×ˢ I) (I ×ˢ (I.filter (p ∣ ·)))
    rw [card_product, card_product] at hc
    have hc' : (((I.filter (p ∣ ·)) ×ˢ I ∪ I ×ˢ (I.filter (p ∣ ·))).card : ℝ) ≤
        (I.filter (p ∣ ·)).card * I.card + I.card * (I.filter (p ∣ ·)).card := by
      exact_mod_cast hc
    rw [hcI] at hc'
    nlinarith
  have h2 : (bad.card : ℝ) ≤ ∑ p ∈ N.primeFactors, 2 * ((G : ℝ) + 1) * (((G : ℝ) + 1) / B + 1) := by
    refine le_trans ?_ (sum_le_sum hper)
    have := (card_le_card hbad_sub).trans card_biUnion_le
    exact_mod_cast this.trans_eq (by simp)
  rw [sum_const, nsmul_eq_mul] at h2
  have h1' : ((cpset G).card : ℝ) ≤ (boxset G N).card + bad.card := by exact_mod_cast h1
  linarith

theorem box_final (G N B : ℕ) (hG : 15 ≤ G) (hN : N ≠ 0) (hB0 : 0 < B)
    (hB : ∀ p, p.Prime → p ∣ N → B < p)
    (hωB : 400 * (N.primeFactors.card : ℝ) ≤ B)
        (hωG : 400 * (N.primeFactors.card : ℝ) ≤ (G : ℝ) + 1)
    (hlog : 30001 * (2 + Real.log (2 * G : ℕ)) < (G : ℝ) + 1) :
    ((G : ℝ) + 1) ^ 2 < 4 * (boxset G N).card := by
  have h1 := cp_lower G hG
  have h2 := cp_le_box G N B hG hN hB0 hB
  set w : ℝ := ((N.primeFactors.card : ℕ) : ℝ) with hw
  have hw0 : 0 ≤ w := Nat.cast_nonneg _
  have hG1 : (15 : ℝ) ≤ G := by exact_mod_cast hG
  have hB0' : (0 : ℝ) < B := by exact_mod_cast hB0
  have hL : 0 ≤ Real.log (2 * G : ℕ) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ ((2 * G : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * G)
    exact this)
  have e1 : w * ((G : ℝ) + 1) ≤ ((G : ℝ) + 1) ^ 2 / 400 := by nlinarith
  have e2 : w * (((G : ℝ) + 1) / B) ≤ ((G : ℝ) + 1) / 400 := by
    rw [← mul_div_assoc, div_le_iff₀ hB0']
    nlinarith
  have e3 : w * (2 * ((G : ℝ) + 1) * (((G : ℝ) + 1) / B + 1)) ≤
      2 * ((G : ℝ) + 1) * (((G : ℝ) + 1) / 400 + ((G : ℝ) + 1) / 400) := by
    have : w * (2 * ((G : ℝ) + 1) * (((G : ℝ) + 1) / B + 1)) =
        2 * ((G : ℝ) + 1) * (w * (((G : ℝ) + 1) / B) + w) := by ring
    rw [this]
    have : w ≤ ((G : ℝ) + 1) / 400 := by linarith
    gcongr
  have hpos : 0 < ((G : ℝ) + 1) := by linarith
  have e4 : 300 * ((G : ℝ) + 1) * (2 + Real.log (2 * G : ℕ)) * 4 ≤ ((G : ℝ) + 1) ^ 2 / 25 := by
    have : 300 * (2 + Real.log (2 * G : ℕ)) ≤ ((G : ℝ) + 1) / 100 := by linarith
    nlinarith
  nlinarith

/-- `ω(N) ≤ 2 ln N`. -/
theorem card_primeFactors_le_log (N : ℕ) (hN : N ≠ 0) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log N := by
  have h1 : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : 2 ^ N.primeFactors.card ≤ N := h1.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hN)
    (Nat.prod_primeFactors_dvd N))
  have h3 : (N.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h2)
  have := Real.log_two_gt_d9
  have h0 : (0 : ℝ) ≤ N.primeFactors.card := Nat.cast_nonneg _
  nlinarith

end IntegerFactorization.BoxCount
