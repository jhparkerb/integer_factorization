module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar

@[expose] public section

/-!
# §2.1: monic irreducible polynomials of degree `d` over `𝔽₃`

The paper samples `h₀ ∈ 𝔽₃[X]` monic of degree `d` uniformly and tests irreducibility via
`X^{3^d} ≡ X (mod h₀)` and `gcd(X^{3^{d/ℓ}} - X, h₀) = 1` — this criterion is Mathlib's
`Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime`. It also claims at least
`3^d/(2d)` monic irreducibles of degree `d` exist, so each proposal succeeds with probability
`≥ 1/(2d)`. We prove this for every `d ≥ 2` (`exists_many_irreducible`), via the elements of
`𝔽_{3^d}` whose minimal polynomial has full degree `d`.
-/

namespace IntegerFactorization

open Polynomial Finset

theorem two_mul_geom_three (m : ℕ) : 2 * ∑ e ∈ range m, 3 ^ e + 1 = 3 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, pow_succ]; omega

/-- Elements `α` of a finite field with `α^{3^e} = α` number at most `3^e` (`e ≥ 1`). -/
theorem card_pow_eq_self_le {K : Type*} [Field K] [Fintype K] [DecidableEq K] (e : ℕ) (he : 1 ≤ e) :
    (univ.filter fun α : K => α ^ 3 ^ e = α).card ≤ 3 ^ e := by
  have h1 : 1 < 3 ^ e := Nat.one_lt_pow (by omega) (by norm_num)
  set f : K[X] := X ^ 3 ^ e - X
  have hf : f ≠ 0 := X_pow_sub_X_ne_zero h1
  have hdeg : f.natDegree = 3 ^ e := by
    simp only [f]
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [h1]
  calc (univ.filter fun α : K => α ^ 3 ^ e = α).card ≤ f.roots.toFinset.card := by
        apply card_le_card
        intro α hα
        simp only [mem_filter, mem_univ, true_and] at hα
        simp [f, mem_roots hf, hα]
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := card_roots' f
    _ = 3 ^ e := hdeg

/-- **Many irreducibles.** For `d ≥ 2` there is a set `S` of monic irreducible polynomials of
degree `d` over `𝔽₃` with `3^d ≤ 2d·|S|`. -/
theorem exists_many_irreducible (d : ℕ) (hd : 2 ≤ d) :
    ∃ S : Finset (ZMod 3)[X], (∀ f ∈ S, f.Monic ∧ Irreducible f ∧ f.natDegree = d) ∧
      3 ^ d ≤ 2 * d * S.card := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let K := GaloisField 3 d
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 3 ^ d := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card 3 d (by omega)
  have hcard3 : Nat.card (ZMod 3) = 3 := by simp
  have hint : ∀ α : K, IsIntegral (ZMod 3) α := fun α => Algebra.IsIntegral.isIntegral α
  -- degree of the minimal polynomial divides `d`, and `α^{3^{deg}} = α`
  have hdvd : ∀ α : K, (minpoly (ZMod 3) α).natDegree ∣ d := by
    intro α
    apply (minpoly.irreducible (hint α)).natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
    rw [hcard3]
    apply minpoly.dvd
    simp [← hcardK, FiniteField.pow_card]
  have hpow : ∀ α : K, α ^ 3 ^ (minpoly (ZMod 3) α).natDegree = α := by
    intro α
    have h := ((minpoly.irreducible (hint α)).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X
      (n := (minpoly (ZMod 3) α).natDegree)).1 dvd_rfl
    rw [hcard3] at h
    obtain ⟨g, hg⟩ := h
    have := congrArg (aeval α) hg
    simp only [map_sub, map_pow, aeval_X, map_mul, minpoly.aeval, zero_mul] at this
    exact sub_eq_zero.1 this
  -- good elements: minimal polynomial of full degree `d`
  set G := univ.filter fun α : K => (minpoly (ZMod 3) α).natDegree = d
  have hbad : (univ.filter fun α : K => ¬ (minpoly (ZMod 3) α).natDegree = d) ⊆
      d.properDivisors.biUnion fun e => univ.filter fun α : K => α ^ 3 ^ e = α := by
    intro α hα
    simp only [mem_filter, mem_univ, true_and] at hα
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, Nat.mem_properDivisors]
    refine ⟨_, ⟨hdvd α, lt_of_le_of_ne (Nat.le_of_dvd (by omega) (hdvd α)) hα⟩, hpow α⟩
  have hbadcard : (univ.filter fun α : K => ¬ (minpoly (ZMod 3) α).natDegree = d).card ≤
      ∑ e ∈ d.properDivisors, 3 ^ e := by
    refine (card_le_card hbad).trans (card_biUnion_le.trans (sum_le_sum fun e he => ?_))
    have he1 : 1 ≤ e := Nat.pos_of_mem_properDivisors he
    exact card_pow_eq_self_le e he1
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset K))
    (fun α => (minpoly (ZMod 3) α).natDegree = d)
  rw [card_univ, hcardK] at hsplit
  -- proper divisors are at most `d / 2`
  have hgeom : 2 * ∑ e ∈ d.properDivisors, 3 ^ e < 3 ^ d := by
    have hsub : d.properDivisors ⊆ range (d / 2 + 1) := by
      intro e he
      rw [Nat.mem_properDivisors] at he
      obtain ⟨⟨c, hc⟩, hlt⟩ := he
      have : 2 ≤ c := by
        rcases c with _ | _ | c
        · omega
        · omega
        · omega
      simp only [mem_range]
      have : 2 * e ≤ d := by rw [hc]; nlinarith
      omega
    have := sum_le_sum_of_subset (f := fun e => 3 ^ e) hsub
    have h2 := two_mul_geom_three (d / 2 + 1)
    have h3 : 3 ^ (d / 2 + 1) ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- fibres of `minpoly` have at most `d` elements
  set S := G.image fun α => minpoly (ZMod 3) α
  have hfib : ∀ f ∈ S, (G.filter fun α => minpoly (ZMod 3) α = f).card ≤ d := by
    intro f hf
    obtain ⟨α₀, hα₀, rfl⟩ := mem_image.1 hf
    have hα₀d : (minpoly (ZMod 3) α₀).natDegree = d := (mem_filter.1 hα₀).2
    set g := (minpoly (ZMod 3) α₀).map (algebraMap (ZMod 3) K)
    have hg : g ≠ 0 := map_ne_zero (minpoly.ne_zero (hint α₀))
    calc (G.filter fun α => minpoly (ZMod 3) α = minpoly (ZMod 3) α₀).card
        ≤ g.roots.toFinset.card := by
          apply card_le_card
          intro α hα
          simp only [mem_filter] at hα
          simp only [Multiset.mem_toFinset, mem_roots hg, IsRoot.def, g, eval_map_algebraMap]
          rw [← hα.2]; exact minpoly.aeval _ _
      _ ≤ g.roots.card := Multiset.toFinset_card_le _
      _ ≤ g.natDegree := card_roots' g
      _ = d := by rw [natDegree_map, hα₀d]
  have hGS : G.card ≤ d * S.card := by
    exact card_le_mul_card_image G _ hfib
  refine ⟨S, ?_, ?_⟩
  · intro f hf
    obtain ⟨α, hα, rfl⟩ := mem_image.1 hf
    exact ⟨minpoly.monic (hint α), minpoly.irreducible (hint α), (mem_filter.1 hα).2⟩
  · have hGeq : G.card = (univ.filter fun α : K => (minpoly (ZMod 3) α).natDegree = d).card := rfl
    have : 3 ^ d ≤ 2 * G.card := by omega
    nlinarith

end IntegerFactorization
