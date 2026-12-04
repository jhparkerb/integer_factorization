module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.UniformOn
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar

@[expose] public section

/-!
# Lemma 5.3: transcript-symmetric Dixon congruence-of-squares fruitfulness

Lemma 5.3 of the paper (PDF p. 44, `paper.txt:3638-3660`) is `lemma_5_3`. For odd `N` with
`k = ω(N)` distinct prime factors:

* `card_sqrt_one`: `x² = 1` has exactly `2^k` solutions in `ZMod N`;
* `split_iff`: for units `Y, Z` with `Z² = Y²`, `1 < gcd(Z - Y, N) < N ↔ Z ≠ ±Y`;
* `lemma_5_3`: `z₁, …, z_{M_cap}` i.i.d. uniform on `G_N = (ℤ/Nℤ)ˣ`, any procedure `B_blind`
  that sees only `w_m = z_m²` and an independent `ω′`; given `(w, ω′)` on which it outputs
  `(T, Y)`, the conditional probability that `1 < gcd(Z − Y, N) < N` is exactly `1 − 2^{1−k}`;
* `card_splits_blind`: the same, summed over the `w` on which `B_blind` outputs `(T, Y)`, in
  counts; Step 3 of the proof of Theorem 1.1 uses it (`Phase.Blind.step_dixon`,
  Sec6/PhaseCore.lean) after the conditioning of `paper.txt:3893-3898`
  (`Phase.cond_units_prefix`, Sec6/DrawCond.lean).
-/

namespace IntegerFactorization

open Finset

/-! ### Square roots of unity modulo a prime power -/

theorem sq_eq_one_primePow {p e : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (x : ZMod (p ^ e)) :
    x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  constructor
  · intro hx
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    obtain ⟨a, rfl⟩ : ∃ a : ℤ, (a : ZMod (p ^ e)) = x := ⟨x.val, by simp⟩
    have hdvd : ((p ^ e : ℕ) : ℤ) ∣ (a - 1) * (a + 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      linear_combination hx
    push_cast at hdvd
    by_cases h1 : (p : ℤ) ∣ a - 1
    · -- then `p ∤ a + 1`, otherwise `p ∣ 2`
      have h2 : ¬ (p : ℤ) ∣ a + 1 := by
        intro h2
        have : (p : ℤ) ∣ 2 := by
          have := dvd_sub h2 h1
          simpa using this
        have : p ∣ 2 := by exact_mod_cast this
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
        exact hodd this
      have hcop : IsCoprime ((p : ℤ) ^ e) (a + 1) :=
        IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpi).2 h2)
      left
      have : ((p : ℤ) ^ e) ∣ a - 1 := hcop.dvd_of_dvd_mul_right hdvd
      have : ((a - 1 : ℤ) : ZMod (p ^ e)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast this
      push_cast at this
      linear_combination this
    · have hcop : IsCoprime ((p : ℤ) ^ e) (a - 1) :=
        IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpi).2 h1)
      right
      have : ((p : ℤ) ^ e) ∣ a + 1 := hcop.dvd_of_dvd_mul_left hdvd
      have : ((a + 1 : ℤ) : ZMod (p ^ e)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast this
      push_cast at this
      linear_combination this
  · rintro (rfl | rfl) <;> ring

theorem neg_one_ne_one_of_odd {N : ℕ} (hN : Odd N) (h1 : 1 < N) : (-1 : ZMod N) ≠ 1 := by
  have : Fact (2 < N) := ⟨by obtain ⟨k, rfl⟩ := hN; omega⟩
  exact ZMod.neg_one_ne_one

theorem sqrtOneCount_primePow {p e : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (he : 0 < e) :
    Nat.card {x : ZMod (p ^ e) // x ^ 2 = 1} = 2 := by
  have hodd' : Odd (p ^ e) := (hp.eq_two_or_odd'.resolve_left hodd).pow
  have h1 : 1 < p ^ e := Nat.one_lt_pow he.ne' hp.one_lt
  have hne := neg_one_ne_one_of_odd hodd' h1
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (univ.filter fun x : ZMod (p ^ e) => x ^ 2 = 1) = {1, -1} := by
    ext x; simp [sq_eq_one_primePow hp hodd]
  rw [this, card_pair hne.symm]

theorem sqrtOneCount_mul {m n : ℕ} (h : m.Coprime n) :
    Nat.card {x : ZMod (m * n) // x ^ 2 = 1} =
      Nat.card {x : ZMod m // x ^ 2 = 1} * Nat.card {x : ZMod n // x ^ 2 = 1} := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine ((ZMod.chineseRemainder h).toEquiv.subtypeEquiv (p := fun x => x ^ 2 = 1)
    (q := fun y : ZMod m × ZMod n => y.1 ^ 2 = 1 ∧ y.2 ^ 2 = 1) ?_).trans
    (Equiv.subtypeProdEquivProd (p := fun a : ZMod m => a ^ 2 = 1)
      (q := fun b : ZMod n => b ^ 2 = 1))
  have key : ∀ y : ZMod m × ZMod n, y ^ 2 = 1 ↔ y.1 ^ 2 = 1 ∧ y.2 ^ 2 = 1 := fun y => by
    rw [Prod.ext_iff]; simp
  intro x
  simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  rw [← key, ← map_pow, EmbeddingLike.map_eq_one_iff]

/-- `x² = 1` has exactly `2^ω(N)` solutions in `ZMod N` for odd `N`. -/
theorem card_sqrt_one (N : ℕ) (hN : Odd N) :
    Nat.card {x : ZMod N // x ^ 2 = 1} = 2 ^ N.primeFactors.card := by
  induction N using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    have hodd : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hN) ((Nat.even_pow' he.ne').2 even_two)
    rw [sqrtOneCount_primePow hp hodd he, Nat.primeFactors_prime_pow he.ne' hp]
    simp
  | zero => exact absurd hN (by decide)
  | one =>
    simp only [Nat.primeFactors_one, card_empty, pow_zero]
    exact Nat.card_eq_one_iff_exists.2 ⟨⟨1, by simp⟩, fun x => Subsingleton.elim _ _⟩
  | coprime a b _ _ hab iha ihb =>
    have ha : Odd a := Nat.Odd.of_mul_left hN
    have hb : Odd b := Nat.Odd.of_mul_right hN
    rw [sqrtOneCount_mul hab, iha ha, ihb hb, hab.primeFactors_mul,
      card_union_of_disjoint hab.disjoint_primeFactors, pow_add]

/-! ### When does `gcd(Z - Y, N)` split `N`? -/

/-- The splitting predicate `1 < gcd(Z - Y, N) < N`, with residues represented by `val`. -/
def Splits (N : ℕ) (Z Y : ZMod N) : Prop := 1 < Nat.gcd (Z - Y).val N ∧ Nat.gcd (Z - Y).val N < N

instance (N : ℕ) (Z Y : ZMod N) : Decidable (Splits N Z Y) := by unfold Splits; infer_instance

theorem gcd_val_eq_N_iff {N : ℕ} [NeZero N] (x : ZMod N) : Nat.gcd x.val N = N ↔ x = 0 := by
  rw [Nat.gcd_eq_right_iff_dvd]
  constructor
  · intro h
    exact (ZMod.val_eq_zero x).1 (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt x))
  · rintro rfl; simp

/-- For odd `N > 1` and units `Y, Z` with `Z² = Y²`: `gcd(Z - Y, N)` is a proper divisor
iff `Z ≠ ±Y`. -/
theorem split_iff {N : ℕ} (hN : Odd N) (h1 : 1 < N) (Y Z : (ZMod N)ˣ)
    (hsq : (Z : ZMod N) ^ 2 = (Y : ZMod N) ^ 2) :
    Splits N Z Y ↔ (Z ≠ Y ∧ Z ≠ -Y) := by
  have : NeZero N := ⟨by omega⟩
  have h2 : IsUnit (2 : ZMod N) := by
    have : Nat.Coprime 2 N := (Nat.coprime_two_left).2 hN
    exact_mod_cast (ZMod.unitOfCoprime 2 this).isUnit
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · rintro rfl
      simp at hlo hhi
    · rintro rfl
      -- `Z - Y = -2Y` is a unit, so the gcd is `1`.
      have hu : IsUnit ((((-Y : (ZMod N)ˣ)) : ZMod N) - Y) := by
        have : (((-Y : (ZMod N)ˣ)) : ZMod N) - Y = -(2 * (Y : ZMod N)) := by
          push_cast; ring
        rw [this]; exact (h2.mul Y.isUnit).neg
      have := ZMod.val_coe_unit_coprime hu.unit
      simp only [IsUnit.unit_spec] at this
      rw [Nat.Coprime] at this
      omega
  · rintro ⟨hY, hnY⟩
    have hzero : ((Z : ZMod N) - Y) * ((Z : ZMod N) + Y) = 0 := by
      linear_combination hsq
    have hne1 : (Z : ZMod N) - Y ≠ 0 := by
      intro h; apply hY; ext; exact sub_eq_zero.1 h
    have hne2 : (Z : ZMod N) + Y ≠ 0 := by
      intro h; apply hnY; ext; push_cast; exact eq_neg_of_add_eq_zero_left h
    set g := Nat.gcd ((Z : ZMod N) - Y).val N
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
    have hgle : g ≤ N := Nat.gcd_le_right _ (by omega)
    have hgN : g ≠ N := fun h => hne1 ((gcd_val_eq_N_iff _).1 h)
    refine ⟨?_, lt_of_le_of_ne hgle hgN⟩
    by_contra hg
    have hg1 : g = 1 := by omega
    -- `Z - Y` is a unit, hence `Z + Y = 0`.
    have hu : IsUnit ((Z : ZMod N) - Y) := by
      have hval : (((Z : ZMod N) - Y).val : ZMod N) = (Z : ZMod N) - Y := ZMod.natCast_zmod_val _
      have h' := (ZMod.unitOfCoprime _ hg1).isUnit
      rw [ZMod.coe_unitOfCoprime, hval] at h'
      exact h'
    exact hne2 ((hu.mul_right_eq_zero).1 hzero)

/-! ### Square roots of unity among units -/

/-- The finset `μ₂(ZMod N)` of units squaring to `1`. -/
def muTwo (N : ℕ) [NeZero N] : Finset (ZMod N)ˣ := univ.filter fun η => η ^ 2 = 1

theorem card_muTwo {N : ℕ} [NeZero N] (hN : Odd N) : (muTwo N).card = 2 ^ N.primeFactors.card := by
  rw [← card_sqrt_one N hN, muTwo, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine
    { toFun := fun η => ⟨η.1, by rw [← Units.val_pow_eq_pow_val, η.2, Units.val_one]⟩
      invFun := fun x => ⟨(IsUnit.of_mul_eq_one (a := x.1) x.1 (by rw [← sq, x.2])).unit, by
        ext; simp [x.2]⟩
      left_inv := fun η => by ext; simp
      right_inv := fun x => by ext; simp }

/-! ### Lemma 5.3 -/

/-- `(ZMod N)ˣ` carries the σ-algebra induced by `Units.val` from the discrete one of `ZMod N`;
its singletons are measurable. -/
instance measurableSingletonClass_zmodUnits (N : ℕ) : MeasurableSingletonClass (ZMod N)ˣ :=
  ⟨fun u => ⟨{(u : ZMod N)}, measurableSet_singleton _, by ext v; simp [Units.ext_iff]⟩⟩

section Fruitfulness

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Conditional probabilities under i.i.d. uniform draws are ratios of counts:
`Pr[S | F] = |F ∩ S| / |F|`. -/
theorem pi_uniformOn_cond {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (F S : Finset (ι → β)) :
    (Measure.pi fun _ : ι => uniformOn (Set.univ : Set β))[(S : Set (ι → β)) | (F : Set (ι → β))] =
      ((F ∩ S).card : ℝ≥0∞) / F.card := by
  have hpi : (Measure.pi fun _ : ι => uniformOn (Set.univ : Set β)) =
      uniformOn (Set.univ : Set (ι → β)) := by
    rw [← uniformOn_pi, Set.pi_univ]
  rw [hpi, uniformOn, cond_cond_eq_cond_inter MeasurableSet.univ F.measurableSet, Set.univ_inter,
    ← uniformOn, uniformOn_apply_finset]

variable {N : ℕ} {M : ℕ}

/-- Multiply coordinate `m₀` by `η`. -/
def twist (m₀ : Fin M) (η : (ZMod N)ˣ) (z : Fin M → (ZMod N)ˣ) : Fin M → (ZMod N)ˣ :=
  Function.update z m₀ (η * z m₀)

theorem twist_sq {m₀ : Fin M} {η : (ZMod N)ˣ} (hη : η ^ 2 = 1) (z : Fin M → (ZMod N)ˣ) :
    (fun m => twist m₀ η z m ^ 2) = fun m => z m ^ 2 := by
  funext m
  by_cases h : m = m₀
  · subst h; simp [twist, mul_pow, hη]
  · simp [twist, h]

theorem twist_twist (m₀ : Fin M) (η : (ZMod N)ˣ) (z : Fin M → (ZMod N)ˣ) :
    twist m₀ η⁻¹ (twist m₀ η z) = z := by
  funext m
  by_cases h : m = m₀
  · subst h; simp [twist]
  · simp [twist, h]

theorem prod_twist {T : Finset (Fin M)} {m₀ : Fin M} (hm₀ : m₀ ∈ T) (η : (ZMod N)ˣ)
    (z : Fin M → (ZMod N)ˣ) : ∏ m ∈ T, twist m₀ η z m = η * ∏ m ∈ T, z m := by
  rw [twist, prod_update_of_mem hm₀, sdiff_singleton_eq_erase, ← mul_prod_erase T z hm₀,
    mul_assoc]

/-- The counting core of Lemma 5.3 (its proof, `paper.txt:3651-3660`): on a set `A` of unit
vectors closed under multiplying coordinate `m₀ ∈ T` by any `η ∈ μ₂(ℤ/Nℤ)`, and on which
`(∏_{m∈T} z_m)² = Y²`, the vectors with `1 < gcd(∏_{m∈T} z_m − Y, N) < N` are a fraction
`(2^k − 2)/2^k` of `A`. -/
theorem card_splits_of_twist [NeZero N] (hN : Odd N) (h1 : 1 < N) {T : Finset (Fin M)}
    {m₀ : Fin M} (hm₀ : m₀ ∈ T) (Y : (ZMod N)ˣ) (A : Finset (Fin M → (ZMod N)ˣ))
    (hAtwist : ∀ η ∈ muTwo N, ∀ z, z ∈ A ↔ twist m₀ η z ∈ A)
    (hZsq : ∀ z ∈ A, (∏ m ∈ T, z m) ^ 2 = Y ^ 2) :
    2 ^ N.primeFactors.card * (A.filter fun z => Splits N ↑(∏ m ∈ T, z m) ↑Y).card =
      (2 ^ N.primeFactors.card - 2) * A.card := by
  -- `ε(z) = Z Y⁻¹`
  set ε : (Fin M → (ZMod N)ˣ) → (ZMod N)ˣ := fun z => (∏ m ∈ T, z m) * Y⁻¹ with hε
  have hεmem : ∀ z ∈ A, ε z ∈ muTwo N := by
    intro z hz
    simp only [muTwo, mem_filter, mem_univ, true_and, hε, mul_pow, hZsq z hz, inv_pow,
      mul_inv_cancel]
  have hεtwist : ∀ η z, ε (twist m₀ η z) = η * ε z := by
    intro η z; simp only [hε, prod_twist hm₀, mul_assoc]
  -- all fibres of `ε` over `μ₂` have the same size `c`
  set c := (A.filter fun z => ε z = 1).card with hc
  have hfib : ∀ η ∈ muTwo N, (A.filter fun z => ε z = η).card = c := by
    intro η hη
    have hηi : η⁻¹ ∈ muTwo N := by
      simp only [muTwo, mem_filter, mem_univ, true_and, inv_pow, (mem_filter.1 hη).2, inv_one]
    symm
    apply card_nbij' (twist m₀ η) (twist m₀ η⁻¹)
    · intro z hz
      simp only [coe_filter, Set.mem_ofPred_eq] at hz ⊢
      exact ⟨(hAtwist η hη z).1 hz.1, by rw [hεtwist, hz.2, mul_one]⟩
    · intro z hz
      simp only [coe_filter, Set.mem_ofPred_eq] at hz ⊢
      exact ⟨(hAtwist η⁻¹ hηi z).1 hz.1, by rw [hεtwist, hz.2, inv_mul_cancel]⟩
    · intro z _; exact twist_twist m₀ η z
    · intro z _; simpa using twist_twist m₀ η⁻¹ z
  have hAcard : A.card = (muTwo N).card * c := by
    rw [card_eq_sum_card_fiberwise (f := ε) (t := muTwo N) (fun z hz => hεmem z hz)]
    exact sum_const_nat hfib
  -- splitting ↔ `ε ∉ {1, -1}`
  have hne : (1 : (ZMod N)ˣ) ≠ -1 := by
    intro h
    apply neg_one_ne_one_of_odd hN h1
    have := congrArg (fun u : (ZMod N)ˣ => (u : ZMod N)) h
    simpa using this.symm
  have hsplit : ∀ z ∈ A, Splits N ↑(∏ m ∈ T, z m) ↑Y ↔ ε z ∈ ((muTwo N).erase 1).erase (-1) := by
    intro z hz
    have hsq : ((∏ m ∈ T, z m : (ZMod N)ˣ) : ZMod N) ^ 2 = (Y : ZMod N) ^ 2 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, hZsq z hz]
    rw [split_iff hN h1 Y _ hsq]
    simp only [mem_erase, hε, ne_eq]
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul, neg_one_mul]
    tauto
  have hSplitCard : (A.filter fun z => Splits N ↑(∏ m ∈ T, z m) ↑Y).card =
      (((muTwo N).erase 1).erase (-1)).card * c := by
    rw [card_eq_sum_card_fiberwise (f := ε) (t := ((muTwo N).erase 1).erase (-1))]
    · rw [← sum_const_nat (s := ((muTwo N).erase 1).erase (-1)) (m := c)
        (f := fun η => (A.filter fun z => ε z = η).card)]
      · apply sum_congr rfl
        intro η hη
        rw [filter_filter]
        congr 1
        apply filter_congr
        intro z hz
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨by simpa [Units.coe_prod] using (hsplit z hz).2 hη, rfl⟩
      · intro η hη
        exact hfib η (mem_of_mem_erase (mem_of_mem_erase hη))
    · intro z hz
      simp only [coe_filter, Set.mem_ofPred_eq] at hz
      exact (hsplit z hz.1).1 (by simpa [Units.coe_prod] using hz.2)
  have h1mem : (1 : (ZMod N)ˣ) ∈ muTwo N := by simp [muTwo]
  have hm1mem : (-1 : (ZMod N)ˣ) ∈ (muTwo N).erase 1 := by
    simp [muTwo, hne.symm]
  have hcard2 : (((muTwo N).erase 1).erase (-1)).card = (muTwo N).card - 2 := by
    rw [card_erase_of_mem hm1mem, card_erase_of_mem h1mem]; omega
  rw [hSplitCard, hAcard, hcard2, card_muTwo hN]
  ring

/-- The unit vectors `z` with `z_m² = w_m` for every `m`: the event "the squares are `w`". -/
def sqFiber [NeZero N] (w : Fin M → (ZMod N)ˣ) : Finset (Fin M → (ZMod N)ˣ) :=
  univ.filter fun z => ∀ m, z m ^ 2 = w m

/-- The proof of Lemma 5.3 in counts: given the squares `w` and a nonempty `T` with
`Y² = ∏_{m∈T} w_m`, the vectors `z` with squares `w` and `1 < gcd(∏_{m∈T} z_m − Y, N) < N` are a
fraction `(2^k − 2)/2^k` of those with squares `w`. -/
theorem card_splits_sqFiber [NeZero N] (hN : Odd N) (h1 : 1 < N) (w : Fin M → (ZMod N)ˣ)
    {T : Finset (Fin M)} (hT : T.Nonempty) {Y : (ZMod N)ˣ} (hY : Y ^ 2 = ∏ m ∈ T, w m) :
    2 ^ N.primeFactors.card * ((sqFiber w).filter fun z => Splits N ↑(∏ m ∈ T, z m) ↑Y).card =
      (2 ^ N.primeFactors.card - 2) * (sqFiber w).card := by
  obtain ⟨m₀, hm₀⟩ := hT
  refine card_splits_of_twist hN h1 hm₀ Y _ (fun η hη z => ?_) (fun z hz => ?_)
  · have hη' : η ^ 2 = 1 := (mem_filter.1 hη).2
    simp only [sqFiber, mem_filter, mem_univ, true_and]
    rw [← funext_iff, ← funext_iff, twist_sq hη']
  · rw [← prod_pow, hY]
    exact prod_congr rfl fun m _ => (mem_filter.1 hz).2 m

/-- An odd `N` with at least two distinct prime factors is `≥ 15`. -/
theorem fifteen_le_of_odd {N : ℕ} (hN : Odd N) (hk : 2 ≤ N.primeFactors.card) : 15 ≤ N := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < N.primeFactors.card)
  have hN0 : N ≠ 0 := by rintro rfl; simp at hp
  have hpP := Nat.prime_of_mem_primeFactors hp
  have hqP := Nat.prime_of_mem_primeFactors hq
  have hpN := Nat.dvd_of_mem_primeFactors hp
  have hqN := Nat.dvd_of_mem_primeFactors hq
  have hp2 : p ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.2 hN) (even_iff_two_dvd.2 hpN)
  have hq2 : q ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.2 hN) (even_iff_two_dvd.2 hqN)
  have hpq' : p * q ∣ N :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hpP hqP).2 hpq) hpN hqN
  have hp3 : 3 ≤ p := by have := hpP.two_le; omega
  have hq3 : 3 ≤ q := by have := hqP.two_le; omega
  have hpodd : p % 2 = 1 := (hpP.eq_two_or_odd).resolve_left hp2
  have hqodd : q % 2 = 1 := (hqP.eq_two_or_odd).resolve_left hq2
  have h15 : 15 ≤ p * q := by
    rcases Nat.lt_or_gt_of_ne hpq with h | h
    · have : 5 ≤ q := by omega
      nlinarith
    · have : 5 ≤ p := by omega
      nlinarith
  exact h15.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hpq')

/-- **Lemma 5.3** (transcript-symmetric Dixon congruence-of-squares fruitfulness; PDF p. 44,
`paper.txt:3638-3650`). Let `N ≥ 15` be odd with `k := ω(N) ≥ 2` distinct prime divisors, put
`G_N := (ℤ/Nℤ)ˣ`, and let `M_cap ∈ ℕ`. Draw `z₁, …, z_{M_cap}` independently from `Unif(G_N)`
(`Measure.pi` of `uniformOn univ`), and set `w_m := z_m² mod N`. Let `B_blind` be any procedure
taking `(N, w₁, …, w_{M_cap})` and a random string `ω′ ∈ Ω`, returning `FAIL` (`none`) or a pair
`(T, Y)` with `∅ ≠ T ⊆ {1, …, M_cap}` and `Y ∈ G_N`, `Y² ≡ ∏_{m∈T} w_m (mod N)` (`hB`). Put
`Z := ∏_{m∈T} z_m mod N`. Then for every `(w₁, …, w_{M_cap}, ω′)` on which `B_blind` outputs
`(T, Y)`,
`Pr_{z₁,…,z_{M_cap}}[1 < gcd(Z − Y, N) < N | w₁, …, w_{M_cap}, ω′] = 1 − 2^{1−k} ≥ 1/2`.

Conditioning on `(w, ω′)`: `ω′` is independent of the `z_m`, so given `ω′` the law of the `z_m`
is still their i.i.d. uniform law, and `B_blind`'s output is a function of `w` with `ω′` held
fixed; the conditional probability is that law conditioned on the event `z_m² = w_m` for all `m`,
for each fixed `ω′`. The `w` conditioned on are values the squares take (`hw`): the
conditional probability is defined for an event of positive probability only. `gcd(Z − Y, N)` is
taken on the representative `(Z − Y).val ∈ [0, N)`. -/
theorem lemma_5_3 {N : ℕ} (hN : 15 ≤ N) (hodd : Odd N) (hk : 2 ≤ N.primeFactors.card)
    (Mcap : ℕ) {Ω : Type*}
    (Bblind : (Fin Mcap → (ZMod N)ˣ) → Ω → Option (Finset (Fin Mcap) × (ZMod N)ˣ))
    (hB : ∀ w ω' T Y, Bblind w ω' = some (T, Y) → T.Nonempty ∧ Y ^ 2 = ∏ m ∈ T, w m)
    (w : Fin Mcap → (ZMod N)ˣ) (ω' : Ω) (T : Finset (Fin Mcap)) (Y : (ZMod N)ˣ)
    (hw : ∃ z : Fin Mcap → (ZMod N)ˣ, ∀ m, z m ^ 2 = w m)
    (hout : Bblind w ω' = some (T, Y)) :
    ((Measure.pi fun _ : Fin Mcap => uniformOn (Set.univ : Set (ZMod N)ˣ))[
        {z | 1 < Nat.gcd ((∏ m ∈ T, (z m : ZMod N)) - (Y : ZMod N)).val N ∧
              Nat.gcd ((∏ m ∈ T, (z m : ZMod N)) - (Y : ZMod N)).val N < N} |
          {z | ∀ m, z m ^ 2 = w m}]).toReal =
        1 - (2 : ℝ) ^ (1 - (N.primeFactors.card : ℤ)) ∧
      (1 : ℝ) / 2 ≤ 1 - (2 : ℝ) ^ (1 - (N.primeFactors.card : ℤ)) := by
  have h1 : 1 < N := by omega
  have : NeZero N := ⟨by omega⟩
  obtain ⟨hT, hY⟩ := hB w ω' T Y hout
  have hcount := card_splits_sqFiber hodd h1 w hT hY
  set k := N.primeFactors.card with hkdef
  set F := sqFiber w with hF
  set S := univ.filter fun z : Fin Mcap → (ZMod N)ˣ => Splits N ↑(∏ m ∈ T, z m) ↑Y with hS
  have hFS : F ∩ S = F.filter fun z => Splits N ↑(∏ m ∈ T, z m) ↑Y := by
    ext z; simp [hS]
  have hsetS : {z : Fin Mcap → (ZMod N)ˣ | 1 < Nat.gcd ((∏ m ∈ T, (z m : ZMod N)) -
      (Y : ZMod N)).val N ∧ Nat.gcd ((∏ m ∈ T, (z m : ZMod N)) - (Y : ZMod N)).val N < N} =
      (S : Set (Fin Mcap → (ZMod N)ˣ)) := by
    ext z; simp [hS, Splits, Units.coe_prod]
  have hsetF : {z : Fin Mcap → (ZMod N)ˣ | ∀ m, z m ^ 2 = w m} =
      (F : Set (Fin Mcap → (ZMod N)ˣ)) := by
    ext z; simp [hF, sqFiber]
  have hFpos : 0 < F.card := by
    obtain ⟨z, hz⟩ := hw
    exact card_pos.2 ⟨z, by simp [hF, sqFiber, hz]⟩
  have h2k : (2 : ℝ) ^ (1 - (k : ℤ)) = 2 / 2 ^ k := by
    rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast]
  have hk4 : (4 : ℝ) ≤ 2 ^ k := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  refine ⟨?_, ?_⟩
  · rw [hsetS, hsetF, pi_uniformOn_cond, hFS, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, h2k]
    have h2le : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcR : (2 : ℝ) ^ k * ((F.filter fun z => Splits N ↑(∏ m ∈ T, z m) ↑Y).card : ℝ) =
        ((2 : ℝ) ^ k - 2) * F.card := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hcount
      push_cast [Nat.cast_sub h2le] at this
      exact this
    have hFR : (0 : ℝ) < F.card := by exact_mod_cast hFpos
    have h2kpos : (0 : ℝ) < 2 ^ k := by positivity
    field_simp
    linarith
  · have : (2 : ℝ) / 2 ^ k ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [h2k]; linarith

/-- Lemma 5.3 summed over the squares (the law of total probability over `w`), in counts: for a
fixed `ω′`, among the unit vectors `z` on which `B_blind` (seeing `w_m = z_m²` and `ω′`) outputs
`(T, Y)`, those with `1 < gcd(∏_{m∈T} z_m − Y, N) < N` are a fraction `(2^k − 2)/2^k`. Each
`w`-fibre's fraction is `lemma_5_3`'s conditional probability. -/
theorem card_splits_blind (hodd : Odd N) (hk : 2 ≤ N.primeFactors.card) {Ω : Type*}
    (Bblind : (Fin M → (ZMod N)ˣ) → Ω → Option (Finset (Fin M) × (ZMod N)ˣ))
    (hB : ∀ w ω' T Y, Bblind w ω' = some (T, Y) → T.Nonempty ∧ Y ^ 2 = ∏ m ∈ T, w m)
    (ω' : Ω) (T : Finset (Fin M)) (Y : (ZMod N)ˣ) [NeZero N] :
    let A := univ.filter fun z : Fin M → (ZMod N)ˣ => Bblind (fun m => z m ^ 2) ω' = some (T, Y)
    2 ^ N.primeFactors.card * (A.filter fun z => Splits N (∏ m ∈ T, (z m : ZMod N)) Y).card =
      (2 ^ N.primeFactors.card - 2) * A.card := by
  intro A
  set k := N.primeFactors.card with hkdef
  have h15 := fifteen_le_of_odd hodd hk
  set sq : (Fin M → (ZMod N)ˣ) → (Fin M → (ZMod N)ˣ) := fun z m => z m ^ 2 with hsq
  -- each `w`-fibre of `A` is `sqFiber w`, where `lemma_5_3` gives the split fraction
  have hfibA : ∀ w ∈ A.image sq, (A.filter fun z => sq z = w) = sqFiber w := by
    intro w hw
    obtain ⟨z₀, hz₀, rfl⟩ := mem_image.1 hw
    ext z
    simp only [A, sqFiber, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩ m; exact congrFun h m
    · intro h
      have he : sq z = sq z₀ := funext h
      refine ⟨?_, he⟩
      have : (fun m => z m ^ 2) = fun m => z₀ m ^ 2 := he
      rw [this]; exact (mem_filter.1 hz₀).2
  have hfib : ∀ w ∈ A.image sq, 2 ^ k * ((A.filter fun z => sq z = w).filter
      fun z => Splits N (∏ m ∈ T, (z m : ZMod N)) Y).card =
      (2 ^ k - 2) * (A.filter fun z => sq z = w).card := by
    intro w hw
    obtain ⟨z₀, hz₀, rfl⟩ := mem_image.1 hw
    have hout : Bblind (sq z₀) ω' = some (T, Y) := (mem_filter.1 hz₀).2
    have L := (lemma_5_3 h15 hodd hk M Bblind hB (sq z₀) ω' T Y ⟨z₀, fun _ => rfl⟩ hout).1
    rw [hfibA _ hw]
    set F := sqFiber (sq z₀)
    have hFS : F ∩ univ.filter (fun z => Splits N (∏ m ∈ T, (z m : ZMod N)) Y) =
        F.filter fun z => Splits N (∏ m ∈ T, (z m : ZMod N)) Y := by ext z; simp
    have hsetS : {z : Fin M → (ZMod N)ˣ | 1 < Nat.gcd ((∏ m ∈ T, (z m : ZMod N)) -
        (Y : ZMod N)).val N ∧ Nat.gcd ((∏ m ∈ T, (z m : ZMod N)) - (Y : ZMod N)).val N < N} =
        ((univ.filter fun z : Fin M → (ZMod N)ˣ => Splits N (∏ m ∈ T, (z m : ZMod N)) Y) :
          Set (Fin M → (ZMod N)ˣ)) := by
      ext z
      rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
      simp only [mem_univ, true_and, Splits]
    have hsetF : {z : Fin M → (ZMod N)ˣ | ∀ m, z m ^ 2 = sq z₀ m} =
        (F : Set (Fin M → (ZMod N)ˣ)) := by
      ext z; simp [F, sqFiber, sq]
    rw [hsetS, hsetF, pi_uniformOn_cond, hFS, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, ← hkdef] at L
    have hFpos : (0 : ℝ) < F.card := by
      exact_mod_cast card_pos.2 ⟨z₀, by simp [F, sqFiber, sq]⟩
    have h2kpos : (0 : ℝ) < 2 ^ k := by positivity
    have h2le : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hR : (2 : ℝ) ^ k * ((F.filter fun z => Splits N (∏ m ∈ T, (z m : ZMod N)) Y).card : ℝ) =
        ((2 : ℝ) ^ k - 2) * F.card := by
      field_simp at L
      linarith
    have : ((2 ^ k * (F.filter fun z => Splits N (∏ m ∈ T, (z m : ZMod N)) Y).card : ℕ) : ℝ) =
        (((2 ^ k - 2) * F.card : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub h2le]; exact hR
    exact_mod_cast this
  have hA := card_eq_sum_card_fiberwise (f := sq) (s := A) (t := A.image sq)
    (fun z hz => mem_image_of_mem sq hz)
  have hAS := card_eq_sum_card_fiberwise (f := sq)
    (s := A.filter fun z => Splits N (∏ m ∈ T, (z m : ZMod N)) Y) (t := A.image sq)
    (fun z hz => mem_image_of_mem sq (mem_filter.1 hz).1)
  rw [hA, hAS, mul_sum, mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [← hfib w hw]
  congr 2
  ext z
  simp only [mem_filter]
  tauto

end Fruitfulness

end IntegerFactorization
