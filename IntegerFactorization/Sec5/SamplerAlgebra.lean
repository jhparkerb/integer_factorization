import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import IntegerFactorization.Sec5.DiscBound

/-!
# The algebra behind Lemma 5.1(3)'s sampler of `I_ch(ι)` (PDF p. 42)

The proof of Lemma 5.1(3) (PDF p. 42) samples `(ℓ, s) ∈ I_ch(ι)` as follows:

> "To sample uniformly from `I_ch(ι)`, draw `ℓ ∼ Unif((½x_ch, x_ch] ∩ ℤ)` and
> `k ∼ Unif({1, …, d})`. Certify `ℓ` prime deterministically by AKS (Section 2.1) […], and
> verify `ℓ ∤ 2N` and `gcd(f̃_ι, f̃′_ι) = 1` in `F_ℓ[X]` (equivalently `ℓ ∤ Δ̃_ι`). Compute
> `g(X) := gcd(X^ℓ − X, f̃_ι(X)) ∈ F_ℓ[X]` (`r_ℓ := deg g ≤ d`) and factor
> `g(X) = ∏_{m=1}^{r_ℓ} (X − s_m)` (`0 ≤ s₁ < ⋯ < s_{r_ℓ} < ℓ`) by Cantor–Zassenhaus (taking
> `gcd((X + u)^{(ℓ−1)/2} − 1, g₁(X))` for `u ∼ Unif(F_ℓ)`, which splits any factor of degree
> `≥ 2` with probability `≥ (ℓ−3)/(2ℓ) > 1/3`, verified zero-error by multiplication). Output
> `(ℓ, s_k)` if `k ≤ r_ℓ`, using deterministic workspace `≤ L_N(1/3, 4)`."

This file proves the three algebraic facts that paragraph uses:

* `gcd_X_pow_card_sub_X`, `natDegree_gcd_X_pow_card_sub_X_le`: over a finite field with `q`
  elements, `gcd(X^q − X, f) = ∏_{s : f(s) = 0} (X − s)`, of degree `r ≤ deg f`
  ("`g(X) := gcd(X^ℓ − X, f̃_ι(X))` (`r_ℓ := deg g ≤ d`)", "`g(X) = ∏ (X − s_m)`");
* `cz_split_count`, `cz_split_prob`, `cz_third_lt`: for `g₁` a product of `≥ 2` distinct linear
  factors, `gcd((X + u)^{(ℓ−1)/2} − 1, g₁)` is a proper nontrivial factor for at least
  `(ℓ − 3)/2` of the `u ∈ F_ℓ` ("splits any factor of degree `≥ 2` with probability
  `≥ (ℓ−3)/(2ℓ) > 1/3`");
* `coprime_mod_iff_not_dvd_discr`, `ftil_coprime_mod_iff`: for monic `f̃ ∈ ℤ[X]` of positive
  degree, `gcd(f̃ mod ℓ, f̃′ mod ℓ) = 1` in `F_ℓ[X]` iff `ℓ ∤ disc(f̃)` ("`gcd(f̃_ι, f̃′_ι) = 1`
  in `F_ℓ[X]` (equivalently `ℓ ∤ Δ̃_ι`)"), with `Δ̃ = discTilde θ = disc(minpoly_ℤ θ)`.

`gcd` is Mathlib's normalized gcd on `K[X]` (the monic generator of the ideal).
-/

namespace IntegerFactorization

namespace SamplerAlgebra

open Polynomial Finset

section Gcd

variable {K : Type*} [Field K] [DecidableEq K]

/-- For a product of distinct linear factors `∏_{s ∈ S} (X − s)` and any `f`,
`gcd(∏_{s ∈ S} (X − s), f) = ∏_{s ∈ S, f(s) = 0} (X − s)`. -/
theorem gcd_prod_X_sub_C (S : Finset K) (f : K[X]) :
    gcd (∏ s ∈ S, (X - C s)) f = ∏ s ∈ S.filter (fun s => f.eval s = 0), (X - C s) := by
  set P := ∏ s ∈ S.filter (fun s => f.eval s = 0), (X - C s) with hP
  set Q := ∏ s ∈ S.filter (fun s => ¬ f.eval s = 0), (X - C s) with hQ
  have hPQ : ∏ s ∈ S, (X - C s) = P * Q := (prod_filter_mul_prod_filter_not S _ _).symm
  have hPf : P ∣ f := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · exact (pairwise_coprime_X_sub_C (s := id) Function.injective_id).set_pairwise _
    · intro s hs
      exact dvd_iff_isRoot.2 (mem_filter.1 hs).2
  have hQf : IsCoprime Q f := by
    refine IsCoprime.prod_left fun s hs => ?_
    refine (Irreducible.coprime_iff_not_dvd (irreducible_X_sub_C s)).2 ?_
    rw [dvd_iff_isRoot]
    exact (mem_filter.1 hs).2
  have hmon : P.Monic := monic_prod_of_monic _ _ fun s _ => monic_X_sub_C s
  have hd1 : gcd (P * Q) f ∣ P := by
    have h1 : gcd (P * Q) f ∣ P * Q := gcd_dvd_left _ _
    have h2 : IsCoprime (gcd (P * Q) f) Q :=
      hQf.symm.of_isCoprime_of_dvd_left (gcd_dvd_right _ _)
    exact h2.dvd_of_dvd_mul_right h1
  have hd2 : P ∣ gcd (P * Q) f := dvd_gcd (dvd_mul_right P Q) hPf
  rw [hPQ]
  exact (gcd_eq_normalize hd1 hd2).trans hmon.normalize_eq_self

omit [DecidableEq K] in
/-- The degree of `∏_{s ∈ T} (X − s)` is `|T|`. -/
theorem natDegree_prod_X_sub_C (T : Finset K) : (∏ s ∈ T, (X - C s)).natDegree = T.card := by
  rw [natDegree_prod_of_monic _ _ fun s _ => monic_X_sub_C s]
  simp

end Gcd

section FiniteField

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
/-- `X^q − X = ∏_{a ∈ K} (X − a)` over a field with `q` elements. -/
theorem X_pow_card_sub_X_eq_prod :
    (X ^ Fintype.card K - X : K[X]) = ∏ a : K, (X - C a) := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hmon : (X ^ Fintype.card K - X : K[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)
  have hroots := FiniteField.roots_X_pow_card_sub_X K
  have hcard : Multiset.card (X ^ Fintype.card K - X : K[X]).roots =
      (X ^ Fintype.card K - X : K[X]).natDegree := by
    rw [hroots, natDegree_X_pow_sub_X hq]; simp
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard, hroots]
  rfl

/-- **`g = gcd(X^ℓ − X, f̃)`** (PDF p. 42, "`g(X) := gcd(X^ℓ − X, f̃_ι(X)) ∈ F_ℓ[X]` […]
`g(X) = ∏_{m=1}^{r_ℓ} (X − s_m)`"): over a field with `q` elements,
`gcd(X^q − X, f) = ∏_{s : f(s) = 0} (X − s)`, the product over the distinct roots of `f` in `K`. -/
theorem gcd_X_pow_card_sub_X (f : K[X]) :
    gcd (X ^ Fintype.card K - X : K[X]) f =
      ∏ s ∈ (univ : Finset K).filter (fun s => f.eval s = 0), (X - C s) := by
  rw [X_pow_card_sub_X_eq_prod, gcd_prod_X_sub_C]

/-- **`r_ℓ := deg g ≤ d`** (PDF p. 42): for `f ≠ 0`, `deg gcd(X^q − X, f)` is the number of
distinct roots of `f` in `K`, at most `deg f`. -/
theorem natDegree_gcd_X_pow_card_sub_X_le {f : K[X]} (hf : f ≠ 0) :
    (gcd (X ^ Fintype.card K - X : K[X]) f).natDegree = f.roots.toFinset.card ∧
      (gcd (X ^ Fintype.card K - X : K[X]) f).natDegree ≤ f.natDegree := by
  have hT : (univ : Finset K).filter (fun s => f.eval s = 0) = f.roots.toFinset := by
    ext s; simp [mem_roots hf]
  rw [gcd_X_pow_card_sub_X, natDegree_prod_X_sub_C, hT]
  exact ⟨rfl, (Multiset.toFinset_card_le _).trans (card_roots' f)⟩

end FiniteField

section CantorZassenhaus

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The character sum `∑_u χ((u + a)(u + b)) = −1` for `a ≠ b`, `χ` the quadratic character
of a finite field of odd characteristic (via the Jacobi sum `J(χ, χ⁻¹) = −χ(−1)`). -/
theorem sum_quadraticChar_mul_shift (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ u : F, quadraticChar F ((u + a) * (u + b)) = -1 := by
  set χ := quadraticChar F with hχ
  have hc : a - b ≠ 0 := sub_ne_zero.2 hab
  have hinj : Function.Injective fun x : F => (a - b) * x - a := by
    intro x y h
    exact mul_left_cancel₀ hc (sub_left_inj.1 h)
  have hbij : Function.Bijective fun x : F => (a - b) * x - a :=
    Finite.injective_iff_bijective.1 hinj
  have hm1 : χ (-1) ^ 2 = 1 := quadraticChar_sq_one (neg_ne_zero.2 one_ne_zero)
  have hpt : ∀ x : F, χ (((a - b) * x - a + a) * ((a - b) * x - a + b)) =
      χ (-1) * (χ x * χ (1 - x)) := by
    intro x
    have he : ((a - b) * x - a + a) * ((a - b) * x - a + b) =
        (a - b) ^ 2 * (-1) * (x * (1 - x)) := by
      ring
    rw [he, map_mul, map_mul, map_mul, quadraticChar_sq_one' hc, one_mul]
  rw [← Fintype.sum_bijective _ hbij (fun x => χ (((a - b) * x - a + a) * ((a - b) * x - a + b)))
    _ (fun _ => rfl)]
  simp_rw [hpt]
  rw [← Finset.mul_sum]
  have hJ : ∑ x : F, χ x * χ (1 - x) = jacobiSum χ χ := rfl
  rw [hJ]
  have hinv : χ⁻¹ = χ := (quadraticChar_isQuadratic F).inv
  have := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
  rw [← hχ, hinv] at this
  rw [this]
  linear_combination (-1 : ℤ) * hm1

/-- Half the shifts make `(u + a)(u + b)` a non-square: `2 #{u : χ((u + a)(u + b)) = −1} = q − 1`
for `a ≠ b`. -/
theorem two_mul_card_nonsq_shift (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    (2 * ((univ : Finset F).filter
      fun u => quadraticChar F ((u + a) * (u + b)) = -1).card : ℤ) = Fintype.card F - 1 := by
  set p : F → F := fun u => (u + a) * (u + b) with hp
  have hind : ∀ u : F, (2 * (if quadraticChar F (p u) = -1 then 1 else 0) : ℤ) =
      quadraticChar F (p u) ^ 2 - quadraticChar F (p u) := by
    intro u
    by_cases h0 : p u = 0
    · simp [h0]
    · rcases quadraticChar_dichotomy h0 with h | h <;> simp [h]
  have hsq : ∀ u : F, quadraticChar F (p u) ^ 2 = if p u = 0 then 0 else 1 := by
    intro u
    by_cases h0 : p u = 0
    · simp [h0]
    · simpa [h0] using quadraticChar_sq_one h0
  have hzero : (univ : Finset F).filter (fun u => p u = 0) = {-a, -b} := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hp, mul_eq_zero]
    constructor
    · rintro (h | h)
      · left; linear_combination h
      · right; linear_combination h
    · rintro (h | h)
      · left; rw [h]; ring
      · right; rw [h]; ring
  have hab' : -a ≠ -b := fun h => hab (neg_inj.1 h)
  have hcard0 : ((univ : Finset F).filter (fun u => p u = 0)).card = 2 := by
    rw [hzero, card_pair hab']
  have hsum2 : ∑ u : F, quadraticChar F (p u) ^ 2 = Fintype.card F - 2 := by
    simp_rw [hsq]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset F))
      (fun u => p u = 0)
    rw [hcard0, card_univ] at this
    have h2 : ((univ : Finset F).filter (fun u => ¬ p u = 0)).card = Fintype.card F - 2 := by
      omega
    have hq2 : 2 ≤ Fintype.card F := by
      have := Finset.card_le_univ ((univ : Finset F).filter (fun u => p u = 0)); omega
    rw [h2]; push_cast [hq2]; ring
  have hsum1 : ∑ u : F, quadraticChar F (p u) = -1 := sum_quadraticChar_mul_shift hF hab
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  push_cast
  rw [Finset.sum_congr rfl fun u _ => hind u, Finset.sum_sub_distrib, hsum2, hsum1]
  ring

/-- Euler's criterion in the form used by Cantor–Zassenhaus: for `z ≠ 0`,
`z^{(q−1)/2} = 1` iff `χ(z) = 1`. -/
theorem pow_half_eq_one_iff (hF : ringChar F ≠ 2) {z : F} (hz : z ≠ 0) :
    z ^ (Fintype.card F / 2) = 1 ↔ quadraticChar F z = 1 := by
  rw [quadraticChar_eq_pow_of_char_ne_two hF hz]
  split_ifs with h <;> simp [h]

/-- The Cantor–Zassenhaus splitting polynomial `(X + u)^m − 1`. -/
noncomputable def czPoly (m : ℕ) (u : F) : F[X] := (X + C u) ^ m - 1

/-- **Cantor–Zassenhaus split count** over a finite field `F` of odd order `q`: for
`g₁ = ∏_{s ∈ S} (X − s)` with `|S| ≥ 2`, `gcd((X + u)^{(q−1)/2} − 1, g₁)` is a proper nontrivial
factor of `g₁` for at least `(q − 1)/2` values of `u`: those with `χ((u + a)(u + b)) = −1` for
two fixed roots `a ≠ b`, where `(X − a)` and `(X − b)` go to different sides. -/
theorem cz_split_count_field (hF : ringChar F ≠ 2) (S : Finset F) (hS : 2 ≤ S.card) :
    Fintype.card F - 1 ≤ 2 * ((univ : Finset F).filter fun u =>
      0 < (gcd (czPoly (Fintype.card F / 2) u) (∏ s ∈ S, (X - C s))).natDegree ∧
      (gcd (czPoly (Fintype.card F / 2) u) (∏ s ∈ S, (X - C s))).natDegree <
        (∏ s ∈ S, (X - C s)).natDegree).card := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  set m := Fintype.card F / 2
  have hsub : ((univ : Finset F).filter
      fun u => quadraticChar F ((u + a) * (u + b)) = -1) ⊆ ((univ : Finset F).filter fun u =>
      0 < (gcd (czPoly m u) (∏ s ∈ S, (X - C s))).natDegree ∧
      (gcd (czPoly m u) (∏ s ∈ S, (X - C s))).natDegree < (∏ s ∈ S, (X - C s)).natDegree) := by
    intro u hu
    have hu' := (mem_filter.1 hu).2
    rw [map_mul] at hu'
    have hua : u + a ≠ 0 := fun h => by simp [h] at hu'
    have hub : u + b ≠ 0 := fun h => by simp [h] at hu'
    have hev : ∀ s : F, (czPoly m u).eval s = 0 ↔ (s + u) ^ m = 1 := by
      intro s; simp [czPoly, sub_eq_zero]
    rw [mem_filter, gcd_comm, gcd_prod_X_sub_C, natDegree_prod_X_sub_C, natDegree_prod_X_sub_C]
    refine ⟨mem_univ _, ?_⟩
    set T := S.filter fun s => (czPoly m u).eval s = 0
    rcases quadraticChar_dichotomy hua with h1 | h1
    · -- `a ∈ T`, `b ∉ T`
      have h2 : quadraticChar F (u + b) = -1 := by rw [h1, one_mul] at hu'; exact hu'
      have haT : a ∈ T := mem_filter.2 ⟨ha, (hev a).2 (by
        rw [add_comm]; exact (pow_half_eq_one_iff hF hua).2 h1)⟩
      have hbT : b ∉ T := fun h => by
        have := (hev b).1 (mem_filter.1 h).2
        rw [add_comm, pow_half_eq_one_iff hF hub, h2] at this
        exact absurd this (by decide)
      exact ⟨card_pos.2 ⟨a, haT⟩, card_lt_card ⟨filter_subset _ _, fun h => hbT (h hb)⟩⟩
    · have h2 : quadraticChar F (u + b) = 1 := by
        rw [h1] at hu'; linarith
      have hbT : b ∈ T := mem_filter.2 ⟨hb, (hev b).2 (by
        rw [add_comm]; exact (pow_half_eq_one_iff hF hub).2 h2)⟩
      have haT : a ∉ T := fun h => by
        have := (hev a).1 (mem_filter.1 h).2
        rw [add_comm, pow_half_eq_one_iff hF hua, h1] at this
        exact absurd this (by decide)
      exact ⟨card_pos.2 ⟨b, hbT⟩, card_lt_card ⟨filter_subset _ _, fun h => haT (h ha)⟩⟩
  have hc := two_mul_card_nonsq_shift hF hab
  have hle := card_le_card hsub
  omega

/-- **Cantor–Zassenhaus split count** (PDF p. 42, "taking `gcd((X + u)^{(ℓ−1)/2} − 1, g₁(X))`
for `u ∼ Unif(F_ℓ)`, which splits any factor of degree `≥ 2` with probability
`≥ (ℓ−3)/(2ℓ)`"), counting form: for an odd prime `ℓ` and `g₁ = ∏_{s ∈ S} (X − s) ∈ F_ℓ[X]` a
product of `≥ 2` distinct linear factors, at least `(ℓ − 3)/2` of the `u ∈ F_ℓ` make
`gcd((X + u)^{(ℓ−1)/2} − 1, g₁)` a proper nontrivial factor of `g₁`. -/
theorem cz_split_count {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (S : Finset (ZMod ℓ))
    (hS : 2 ≤ S.card) :
    ℓ - 3 ≤ 2 * ((univ : Finset (ZMod ℓ)).filter fun u =>
      0 < (gcd (czPoly ((ℓ - 1) / 2) u) (∏ s ∈ S, (X - C s))).natDegree ∧
      (gcd (czPoly ((ℓ - 1) / 2) u) (∏ s ∈ S, (X - C s))).natDegree <
        (∏ s ∈ S, (X - C s)).natDegree).card := by
  have hch : ringChar (ZMod ℓ) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hℓ
  have h := cz_split_count_field hch S hS
  have hodd : (ℓ - 1) / 2 = ℓ / 2 := by
    rcases (Fact.out : ℓ.Prime).eq_two_or_odd with h2 | h2
    · exact absurd h2 hℓ
    · omega
  rw [ZMod.card] at h
  rw [hodd]
  omega

/-- **Cantor–Zassenhaus split probability** (PDF p. 42): for `u ∼ Unif(F_ℓ)` the split succeeds
with probability `≥ (ℓ−3)/(2ℓ)`. -/
theorem cz_split_prob {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (S : Finset (ZMod ℓ))
    (hS : 2 ≤ S.card) :
    ((ℓ : ℝ) - 3) / (2 * ℓ) ≤ (((univ : Finset (ZMod ℓ)).filter fun u =>
      0 < (gcd (czPoly ((ℓ - 1) / 2) u) (∏ s ∈ S, (X - C s))).natDegree ∧
      (gcd (czPoly ((ℓ - 1) / 2) u) (∏ s ∈ S, (X - C s))).natDegree <
        (∏ s ∈ S, (X - C s)).natDegree).card : ℝ) / (Fintype.card (ZMod ℓ)) := by
  have h := cz_split_count hℓ S hS
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).pos
  rw [ZMod.card, div_le_div_iff₀ (by positivity) hl]
  have h' : ((ℓ : ℝ) - 3) ≤ 2 * ((univ : Finset (ZMod ℓ)).filter fun u =>
      0 < (gcd (czPoly ((ℓ - 1) / 2) u) (∏ s ∈ S, (X - C s))).natDegree ∧
      (gcd (czPoly ((ℓ - 1) / 2) u) (∏ s ∈ S, (X - C s))).natDegree <
        (∏ s ∈ S, (X - C s)).natDegree).card := by
    have := (Nat.cast_le (α := ℝ)).2 h
    push_cast at this
    have h3 : (ℓ : ℝ) - 3 ≤ ((ℓ - 3 : ℕ) : ℝ) := by
      rcases le_or_gt 3 ℓ with h3 | h3
      · rw [Nat.cast_sub h3]; simp
      · rw [Nat.sub_eq_zero_of_le h3.le]; push_cast
        have : (ℓ : ℝ) < 3 := by exact_mod_cast h3
        linarith
    linarith
  nlinarith

/-- **`(ℓ−3)/(2ℓ) > 1/3`** (PDF p. 42), for `ℓ > 9` (here `ℓ > x_ch/2`). -/
theorem cz_third_lt {ℓ : ℕ} (hℓ : 9 < ℓ) : (1 : ℝ) / 3 < ((ℓ : ℝ) - 3) / (2 * ℓ) := by
  have hl : (9 : ℝ) < ℓ := by exact_mod_cast hℓ
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

end CantorZassenhaus

section Discriminant

/-- Over a field, `gcd(f, g) = 1` (normalized gcd) iff `f` and `g` are coprime. -/
theorem gcd_eq_one_iff_isCoprime {K : Type*} [Field K] [DecidableEq K] {f g : K[X]} :
    gcd f g = 1 ↔ IsCoprime f g := by
  rw [← _root_.gcd_isUnit_iff, ← normalize_eq_one, _root_.normalize_gcd]

/-- **Separability vs discriminant** (PDF p. 42, "verify […] `gcd(f̃_ι, f̃′_ι) = 1` in `F_ℓ[X]`
(equivalently `ℓ ∤ Δ̃_ι`)"): for monic `f ∈ ℤ[X]` of positive degree and a prime `ℓ`,
`gcd(f mod ℓ, (f mod ℓ)′) = 1` in `F_ℓ[X]` iff `ℓ ∤ disc(f)`. Via
`Res(f, f′) = ±disc(f)` (`resultant_deriv`), reduction mod `ℓ` of the resultant, and
`Res(f̄, f̄′) = 0` iff `f̄, f̄′` are not coprime. -/
theorem coprime_mod_iff_not_dvd_discr {f : ℤ[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (ℓ : ℕ) [Fact ℓ.Prime] :
    gcd (f.map (Int.castRingHom (ZMod ℓ))) (derivative (f.map (Int.castRingHom (ZMod ℓ)))) = 1 ↔
      ¬ (ℓ : ℤ) ∣ f.discr := by
  set φ := Int.castRingHom (ZMod ℓ)
  set fb := f.map φ with hfb
  set d := f.natDegree with hd
  have hfbm : fb.Monic := hf.map φ
  have hfbd : fb.natDegree = d := hf.natDegree_map φ
  have hfb0 : fb ≠ 0 := hfbm.ne_zero
  -- `Res(f, f′; d, d − 1) = ±disc(f)` over `ℤ`, reduced mod `ℓ`
  have hres := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.1 hdeg)
  rw [hf.leadingCoeff, mul_one] at hres
  have hmap : resultant fb (derivative fb) d (d - 1) =
      φ ((-1) ^ (d * (d - 1) / 2) * f.discr) := by
    rw [← hres, ← resultant_map_map, derivative_map]
  -- pad the degree of `f̄′` from its own degree to `d − 1` (leading coefficient `1`)
  have hdeg' : (derivative fb).natDegree ≤ d - 1 := by
    have := natDegree_derivative_le fb
    omega
  have hpad : resultant fb (derivative fb) d (d - 1) = resultant fb (derivative fb) := by
    have h := resultant_add_right_deg fb (derivative fb) d ((derivative fb).natDegree)
      (d - 1 - (derivative fb).natDegree) le_rfl
    rw [show (derivative fb).natDegree + (d - 1 - (derivative fb).natDegree) = d - 1 by omega,
      show fb.coeff d = 1 by rw [← hfbd]; exact hfbm.coeff_natDegree, one_pow, one_mul] at h
    rw [h, hfbd]
  have hsign : IsUnit (φ ((-1) ^ (d * (d - 1) / 2))) := (isUnit_neg_one.pow _).map φ
  rw [gcd_eq_one_iff_isCoprime, ← not_iff_not, not_not, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hz : resultant fb (derivative fb) = 0 ↔ ¬ IsCoprime fb (derivative fb) := by
    rw [resultant_eq_zero_iff]; simp [hfb0]
  rw [← hz, ← hpad, hmap, map_mul, hsign.mul_right_eq_zero]
  rfl

/-- **`gcd(f̃_ι, f̃′_ι) = 1` in `F_ℓ[X]` iff `ℓ ∤ Δ̃_ι`** (PDF p. 42) for the repository's
`f̃ = FormField.ftil` and `Δ̃ = discTilde θ = disc(minpoly_ℤ θ)` (equal to `disc(f̃)` under
`F.Hyp`). -/
theorem ftil_coprime_mod_iff (F : FormField) (hF : F.Hyp) (ℓ : ℕ) [Fact ℓ.Prime] :
    gcd (F.ftil.map (Int.castRingHom (ZMod ℓ)))
        (derivative (F.ftil.map (Int.castRingHom (ZMod ℓ)))) = 1 ↔
      ¬ (ℓ : ℤ) ∣ discTilde F.θ := by
  have hdeg : F.ftil.natDegree = F.d := natDegree_eq_of_degree_eq_some F.ftil_degree
  rw [discTilde, hF.2.2.2.2.2]
  exact coprime_mod_iff_not_dvd_discr F.ftil_monic (by have := hF.2.2.2.1; omega) ℓ

/-- **`r_ℓ := deg g ≤ d`** (PDF p. 42) for the repository's `f̃ = FormField.ftil`: over `F_ℓ`,
`g = gcd(X^ℓ − X, f̃ mod ℓ) = ∏_{s : f̃(s) ≡ 0} (X − s)` and `deg g ≤ d`. -/
theorem ftil_gcd_X_pow_sub_X (F : FormField) (ℓ : ℕ) [Fact ℓ.Prime] :
    gcd (X ^ ℓ - X : (ZMod ℓ)[X]) (F.ftil.map (Int.castRingHom (ZMod ℓ))) =
      ∏ s ∈ (univ : Finset (ZMod ℓ)).filter
        (fun s => (F.ftil.map (Int.castRingHom (ZMod ℓ))).eval s = 0), (X - C s) ∧
    (gcd (X ^ ℓ - X : (ZMod ℓ)[X]) (F.ftil.map (Int.castRingHom (ZMod ℓ)))).natDegree ≤ F.d := by
  have hdeg : F.ftil.natDegree = F.d := natDegree_eq_of_degree_eq_some F.ftil_degree
  have hm := F.ftil_monic.map (Int.castRingHom (ZMod ℓ))
  have hcard := ZMod.card ℓ
  refine ⟨?_, ?_⟩
  · have h := gcd_X_pow_card_sub_X (F.ftil.map (Int.castRingHom (ZMod ℓ)))
    rwa [hcard] at h
  · have := (natDegree_gcd_X_pow_card_sub_X_le hm.ne_zero).2
    rw [hcard, F.ftil_monic.natDegree_map, hdeg] at this
    exact this

end Discriminant

end SamplerAlgebra

end IntegerFactorization
