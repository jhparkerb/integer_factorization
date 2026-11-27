import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Basic.Real.Basic
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Bound
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Lemma 5.3: transcript-symmetric Dixon congruence-of-squares fruitfulness

We formalize Lemma 5.3 of the paper. For odd `N` with `k = ω(N)` distinct prime factors:

* `card_sqrt_one`: `x² = 1` has exactly `2^k` solutions in `ZMod N`;
* `split_iff`: for units `Y, Z` with `Z² = Y²`, `1 < gcd(Z - Y, N) < N ↔ Z ≠ ±Y`;
* `dixon_fruitfulness`: for *any* procedure that only sees the squares `w_m = z_m²` of
  uniformly random units `z_m` and outputs `(T, Y)` with `Y² = ∏_{m∈T} w_m`, the fraction
  of `z` (within every fiber of the procedure's output) for which
  `Z = ∏_{m∈T} z_m` splits `N` is exactly `1 - 2^{1-k}`.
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

/-! ### The fruitfulness lemma -/

section Fruitfulness

variable {N : ℕ} [NeZero N] {M : ℕ}

/-- Multiply coordinate `m₀` by `η`. -/
def twist (m₀ : Fin M) (η : (ZMod N)ˣ) (z : Fin M → (ZMod N)ˣ) : Fin M → (ZMod N)ˣ :=
  Function.update z m₀ (η * z m₀)

omit [NeZero N] in
theorem twist_sq {m₀ : Fin M} {η : (ZMod N)ˣ} (hη : η ^ 2 = 1) (z : Fin M → (ZMod N)ˣ) :
    (fun m => twist m₀ η z m ^ 2) = fun m => z m ^ 2 := by
  funext m
  by_cases h : m = m₀
  · subst h; simp [twist, mul_pow, hη]
  · simp [twist, h]

omit [NeZero N] in
theorem twist_twist (m₀ : Fin M) (η : (ZMod N)ˣ) (z : Fin M → (ZMod N)ˣ) :
    twist m₀ η⁻¹ (twist m₀ η z) = z := by
  funext m
  by_cases h : m = m₀
  · subst h; simp [twist]
  · simp [twist, h]

omit [NeZero N] in
theorem prod_twist {T : Finset (Fin M)} {m₀ : Fin M} (hm₀ : m₀ ∈ T) (η : (ZMod N)ˣ)
    (z : Fin M → (ZMod N)ˣ) : ∏ m ∈ T, twist m₀ η z m = η * ∏ m ∈ T, z m := by
  rw [twist, prod_update_of_mem hm₀, sdiff_singleton_eq_erase, ← mul_prod_erase T z hm₀,
    mul_assoc]

/-- **Lemma 5.3 (transcript-symmetric Dixon fruitfulness).**
Let `N` be odd with `k = ω(N)` distinct prime factors. Let `B` be any procedure (the random
string `ω'` is a fixed parameter) which sees only the squares `w_m = z_m²` of the secret units
`z_1, …, z_M`, and which on output `(T, Y)` guarantees `Y² = ∏_{m∈T} w_m`, `T ≠ ∅`.
Then within the set `A` of secret vectors `z` on which `B` outputs `(T, Y)`, the number of `z`
for which `Z = ∏_{m∈T} z_m` gives a proper factor `gcd(Z - Y, N)` is exactly
`(2^k - 2)/2^k · |A|`, i.e. the conditional splitting probability is `1 - 2^{1-k}`. -/
theorem dixon_fruitfulness (hN : Odd N) (h1 : 1 < N) {Ω : Type*} (ω' : Ω)
    (B : Ω → (Fin M → (ZMod N)ˣ) → Option (Finset (Fin M) × (ZMod N)ˣ))
    (T : Finset (Fin M)) (Y : (ZMod N)ˣ) (hT : T.Nonempty)
    (hB : ∀ w, B ω' w = some (T, Y) → Y ^ 2 = ∏ m ∈ T, w m) :
    let A := univ.filter fun z : Fin M → (ZMod N)ˣ => B ω' (fun m => z m ^ 2) = some (T, Y)
    2 ^ N.primeFactors.card * (A.filter fun z => Splits N ↑(∏ m ∈ T, z m) ↑Y).card =
      (2 ^ N.primeFactors.card - 2) * A.card := by
  intro A
  obtain ⟨m₀, hm₀⟩ := hT
  -- `ε(z) = Z Y⁻¹`
  set ε : (Fin M → (ZMod N)ˣ) → (ZMod N)ˣ := fun z => (∏ m ∈ T, z m) * Y⁻¹ with hε
  have hZsq : ∀ z ∈ A, (∏ m ∈ T, z m) ^ 2 = Y ^ 2 := by
    intro z hz
    rw [hB _ (mem_filter.1 hz).2, prod_pow]
  have hεmem : ∀ z ∈ A, ε z ∈ muTwo N := by
    intro z hz
    simp only [muTwo, mem_filter, mem_univ, true_and, hε, mul_pow, hZsq z hz, inv_pow,
      mul_inv_cancel]
  have hεtwist : ∀ η z, ε (twist m₀ η z) = η * ε z := by
    intro η z; simp only [hε, prod_twist hm₀, mul_assoc]
  have hAtwist : ∀ η ∈ muTwo N, ∀ z, z ∈ A ↔ twist m₀ η z ∈ A := by
    intro η hη z
    have hη' : η ^ 2 = 1 := (mem_filter.1 hη).2
    simp only [A, mem_filter, mem_univ, true_and, twist_sq hη']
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
    simp only [mem_erase, hεmem z hz, and_true, hε, ne_eq]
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

/-- Probabilistic form of Lemma 5.3: conditioned on the output `(T, Y)` of the blind procedure,
`Pr[1 < gcd(Z - Y, N) < N] = 1 - 2^{1-k} ≥ 1/2` when `k = ω(N) ≥ 2`. -/
theorem dixon_fruitfulness_prob (hN : Odd N) (h1 : 1 < N) {Ω : Type*} (ω' : Ω)
    (B : Ω → (Fin M → (ZMod N)ˣ) → Option (Finset (Fin M) × (ZMod N)ˣ))
    (T : Finset (Fin M)) (Y : (ZMod N)ˣ) (hT : T.Nonempty)
    (hB : ∀ w, B ω' w = some (T, Y) → Y ^ 2 = ∏ m ∈ T, w m)
    (hA : (univ.filter fun z : Fin M → (ZMod N)ˣ =>
      B ω' (fun m => z m ^ 2) = some (T, Y)).Nonempty) :
    let A := univ.filter fun z : Fin M → (ZMod N)ˣ => B ω' (fun m => z m ^ 2) = some (T, Y)
    ((A.filter fun z => Splits N ↑(∏ m ∈ T, z m) ↑Y).card : ℝ) / A.card =
      1 - 2 ^ (1 : ℤ) / 2 ^ (N.primeFactors.card : ℤ) := by
  intro A
  have key := dixon_fruitfulness hN h1 ω' B T Y hT hB
  have hk : 1 ≤ N.primeFactors.card := by
    rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, Nat.primeFactors_eq_empty]; omega
  have h2le : 2 ≤ 2 ^ N.primeFactors.card := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hk
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have key' : (2 : ℝ) ^ N.primeFactors.card *
      ((A.filter fun z => Splits N ↑(∏ m ∈ T, z m) ↑Y).card : ℝ) =
      ((2 : ℝ) ^ N.primeFactors.card - 2) * A.card := by
    have := congrArg (fun n : ℕ => (n : ℝ)) key
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h2le, Nat.cast_ofNat] at this
    exact this
  rw [div_eq_iff hApos.ne', zpow_natCast, zpow_one]
  have h2pos : (0 : ℝ) < 2 ^ N.primeFactors.card := by positivity
  field_simp
  linarith

end Fruitfulness

end IntegerFactorization
