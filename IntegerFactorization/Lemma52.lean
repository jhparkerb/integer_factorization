import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Bound
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Lemma 5.2: deterministic 3-adic Newton–Hensel square roots (algebraic core)

We work in an arbitrary commutative ring `R` with an ideal `I` (in the paper
`R = ℤ[X]/(f̃)` and `I = (3)`).

* `newton_step`: the coupled iteration
  `γ' = γ(2 - 2βγ)`, `β' = β + (Γ - β²)γ'` maps the invariants
  `β² ≡ Γ (mod I^m)`, `2βγ ≡ 1 (mod I^n)` with `m ≤ 2n` to
  `β'² ≡ Γ (mod I^{2m})`, `2β'γ' ≡ 1 (mod I^m)`.
* `newton_iterate`: after `K` steps from `β₀² ≡ Γ`, `2β₀γ₀ ≡ 1 (mod I)`:
  `β_K² ≡ Γ (mod I^{2^K})`.
* `unit_mod_pow`: an element that is a unit modulo `I` is a unit modulo `I^n`.
* `sqrt_unique_mod_pow`: if `I` is maximal, `2βh ∉ I` and `β² ≡ βh² (mod I^n)`, then
  `β ≡ ±βh (mod I^n)`.
* `eq_of_sub_mem_pow_of_bounds`: the final exact-recovery step over `ℤ`: if two integers with
  `|b|, |b̂| < 3^n/2` are congruent modulo `3^n`, they are equal.
-/

namespace IntegerFactorization

open Ideal

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- One coupled Newton step. -/
theorem newton_step (Γ β γ : R) (m n : ℕ) (hmn : m ≤ 2 * n)
    (h1 : β ^ 2 - Γ ∈ I ^ m) (h2 : 1 - 2 * β * γ ∈ I ^ n) :
    let γ' := γ * (2 - 2 * β * γ)
    let β' := β + (Γ - β ^ 2) * γ'
    β' ^ 2 - Γ ∈ I ^ (2 * m) ∧ 1 - 2 * β' * γ' ∈ I ^ m := by
  intro γ' β'
  -- `1 - 2βγ' = (1 - 2βγ)² ∈ I^{2n} ⊆ I^m`
  have e1 : 1 - 2 * β * γ' = (1 - 2 * β * γ) ^ 2 := by simp only [γ']; ring
  have h3 : 1 - 2 * β * γ' ∈ I ^ m := by
    rw [e1]
    exact Ideal.pow_le_pow_right hmn (by rw [two_mul, pow_add, sq]; exact Ideal.mul_mem_mul h2 h2)
  have hΓ : Γ - β ^ 2 ∈ I ^ m := by
    have := (Ideal.neg_mem_iff _).2 h1; rwa [neg_sub] at this
  constructor
  · have e2 : β' ^ 2 - Γ = (β ^ 2 - Γ) * (1 - 2 * β * γ') + (Γ - β ^ 2) ^ 2 * γ' ^ 2 := by
      simp only [β']; ring
    rw [e2, two_mul, pow_add]
    refine Ideal.add_mem _ (Ideal.mul_mem_mul h1 h3) ?_
    rw [sq, mul_assoc]
    exact Ideal.mul_mem_mul hΓ (Ideal.mul_mem_right _ _ hΓ)
  · have e3 : 1 - 2 * β' * γ' = (1 - 2 * β * γ') - 2 * ((Γ - β ^ 2) * γ' ^ 2) := by
      simp only [β']; ring
    rw [e3]
    exact Ideal.sub_mem _ h3 (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hΓ))

/-- The Newton sequence `(β_k, γ_k)`. -/
def newtonSeq (Γ β₀ γ₀ : R) : ℕ → R × R
  | 0 => (β₀, γ₀)
  | k + 1 =>
    let p := newtonSeq Γ β₀ γ₀ k
    let γ' := p.2 * (2 - 2 * p.1 * p.2)
    (p.1 + (Γ - p.1 ^ 2) * γ', γ')

/-- **Quadratic convergence.** If `β₀² ≡ Γ` and `2β₀γ₀ ≡ 1 (mod I)`, then for all `k`,
`β_k² ≡ Γ (mod I^{2^k})` and `2β_kγ_k ≡ 1 (mod I^{2^{k-1}})`. -/
theorem newton_iterate (Γ β₀ γ₀ : R) (h1 : β₀ ^ 2 - Γ ∈ I) (h2 : 1 - 2 * β₀ * γ₀ ∈ I) (k : ℕ) :
    (newtonSeq Γ β₀ γ₀ k).1 ^ 2 - Γ ∈ I ^ (2 ^ k) ∧
      1 - 2 * (newtonSeq Γ β₀ γ₀ k).1 * (newtonSeq Γ β₀ γ₀ k).2 ∈ I ^ (2 ^ (k - 1)) := by
  induction k with
  | zero => simpa using ⟨h1, h2⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hmn : 2 ^ k ≤ 2 * 2 ^ (k - 1) := by
      rcases k with _ | k
      · simp
      · simp [pow_succ]; omega
    have := newton_step I Γ _ _ _ _ hmn ih1 ih2
    simp only [newtonSeq]
    refine ⟨?_, ?_⟩
    · rw [pow_succ, mul_comm]; exact this.1
    · simpa using this.2

/-- An element which is a unit modulo `I` is a unit modulo every power `I^n`. -/
theorem unit_mod_pow (u v : R) (huv : u * v - 1 ∈ I) (n : ℕ) :
    ∃ w : R, u * w - 1 ∈ I ^ n := by
  -- `uv = 1 + i`, and `(1 + i) ∑_{j<n} (-i)^j = 1 - (-i)^n`
  set i := u * v - 1
  refine ⟨v * ∑ j ∈ Finset.range n, (-i) ^ j, ?_⟩
  have key : u * (v * ∑ j ∈ Finset.range n, (-i) ^ j) - 1 = -((-i) ^ n) := by
    have hgeom := Commute.mul_neg_geom_sum₂ (Commute.one_left (-i)) n
    have : u * v = 1 + i := by simp only [i]; ring
    rw [← mul_assoc, this]
    have e : (1 + i) * ∑ j ∈ Finset.range n, (-i) ^ j = 1 - (-i) ^ n := by
      have := geom_sum_mul_neg (-i) n
      rw [mul_comm]; convert this using 2; ring
    rw [e]; ring
  rw [key]
  exact (Ideal.neg_mem_iff _).2
      (by rw [neg_pow]; exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow huv n))

/-- **Uniqueness of square roots modulo `I^n`.** -/
theorem sqrt_unique_mod_pow (hI : I.IsMaximal) (β βh : R) (h2 : 2 * βh ∉ I) (n : ℕ)
    (hsq : β ^ 2 - βh ^ 2 ∈ I ^ n) (hn : 1 ≤ n) :
    β - βh ∈ I ^ n ∨ β + βh ∈ I ^ n := by
  have hfac : (β - βh) * (β + βh) ∈ I ^ n := by
    have : (β - βh) * (β + βh) = β ^ 2 - βh ^ 2 := by ring
    rw [this]; exact hsq
  have hsqI : (β - βh) * (β + βh) ∈ I := Ideal.pow_le_self (by omega) hfac
  -- unit mod `I` for elements outside the maximal ideal
  have unitI : ∀ x : R, x ∉ I → ∃ y, x * y - 1 ∈ I := by
    intro x hx
    obtain ⟨y, i, hi, hxy⟩ := hI.exists_inv hx
    exact ⟨y, by rw [show x * y - 1 = -i by linear_combination hxy]; exact I.neg_mem_iff.2 hi⟩
  rcases hI.isPrime.mem_or_mem hsqI with hm | hp
  · -- `β ≡ βh`, so `β + βh ≡ 2βh` is a unit mod `I`
    left
    have hnot : β + βh ∉ I := by
      intro h; apply h2
      have : 2 * βh = (β + βh) - (β - βh) := by ring
      rw [this]; exact I.sub_mem h hm
    obtain ⟨y, hy⟩ := unitI _ hnot
    obtain ⟨w, hw⟩ := unit_mod_pow I _ y hy n
    have : β - βh = (β - βh) * (β + βh) * w - (β - βh) * ((β + βh) * w - 1) := by ring
    rw [this]
    refine Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hfac) (Ideal.mul_mem_left _ _ ?_)
    exact hw
  · right
    have hnot : β - βh ∉ I := by
      intro h; apply h2
      have : 2 * βh = (β + βh) - (β - βh) := by ring
      rw [this]; exact I.sub_mem hp h
    obtain ⟨y, hy⟩ := unitI _ hnot
    obtain ⟨w, hw⟩ := unit_mod_pow I _ y hy n
    have : β + βh = (β - βh) * (β + βh) * w - (β + βh) * ((β - βh) * w - 1) := by ring
    rw [this]
    refine Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hfac) (Ideal.mul_mem_left _ _ ?_)
    exact hw

/-- Exact recovery from a balanced residue: integers congruent mod `q` with absolute values
`< q/2` are equal. -/
theorem eq_of_sub_dvd_of_bounds (q b b' : ℤ) (h : q ∣ b - b') (hb : 2 * |b| < q)
    (hb' : 2 * |b'| < q) : b = b' := by
  obtain ⟨c, hc⟩ := h
  have hq : 0 < q := by have := abs_nonneg b; linarith
  have : |q * c| < q := by
    rw [← hc]
    calc |b - b'| ≤ |b| + |b'| := abs_sub _ _
      _ < q := by linarith
  rw [abs_mul, abs_of_pos hq] at this
  have : |c| < 1 := by
    by_contra h'; push Not at h'; nlinarith
  have : c = 0 := Int.abs_lt_one_iff.1 this
  rw [this, mul_zero] at hc; linarith

/-! ### Exact recovery in `ℤ[X]/(f̃)` -/

open Polynomial

/-- If `g ≡ q·h` in `ℤ[X]/(f)` (`f` monic) and `deg g < deg f`, every coefficient of `g` is
divisible by `q`. -/
theorem coeff_dvd_of_mk_eq (f : ℤ[X]) (hf : f.Monic) (g h : ℤ[X]) (hg : g.degree < f.degree)
    (q : ℤ) (heq : AdjoinRoot.mk f g = (q : AdjoinRoot f) * AdjoinRoot.mk f h) (j : ℕ) :
    q ∣ g.coeff j := by
  have h1 : AdjoinRoot.mk f g = AdjoinRoot.mk f (C q * h) := by
    rw [heq, map_mul, AdjoinRoot.mk_C]; rfl
  rw [AdjoinRoot.mk_eq_mk] at h1
  have h2 : g %ₘ f = (C q * h) %ₘ f := modByMonic_eq_of_dvd_sub hf h1
  rw [(modByMonic_eq_self_iff hf).2 hg, ← smul_eq_C_mul, smul_modByMonic] at h2
  rw [h2, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

/-- **Lemma 5.2, exact recovery.** Let `f` be monic over `ℤ`, `I = (3) ⊆ ℤ[X]/(f)` maximal (as
when `f mod 3` is irreducible). If `β, β̂ ∈ ℤ[X]` have degree `< deg f` and coefficients of
absolute value `< 3^n/2`, satisfy `β² ≡ β̂² (mod 3^n)` in `ℤ[X]/(f)` and `2β̂ ∉ (3)`, then
`β = β̂` or `β = -β̂`. -/
theorem exact_sqrt_recovery (f : ℤ[X]) (hf : f.Monic)
    (hI : (Ideal.span {(3 : AdjoinRoot f)}).IsMaximal) (β βh : ℤ[X])
    (hβ : β.degree < f.degree) (hβh : βh.degree < f.degree) (n : ℕ) (hn : 1 ≤ n)
    (hbβ : ∀ j, 2 * |β.coeff j| < 3 ^ n) (hbβh : ∀ j, 2 * |βh.coeff j| < 3 ^ n)
    (hsq : AdjoinRoot.mk f β ^ 2 - AdjoinRoot.mk f βh ^ 2 ∈ (Ideal.span {(3 : AdjoinRoot f)}) ^ n)
    (h2 : 2 * AdjoinRoot.mk f βh ∉ Ideal.span {(3 : AdjoinRoot f)}) :
    β = βh ∨ β = -βh := by
  have := sqrt_unique_mod_pow _ hI _ _ h2 n hsq hn
  rw [Ideal.span_singleton_pow] at this
  have hdeg : ∀ (g : ℤ[X]), g ∈ ({β - βh, β + βh} : Set ℤ[X]) → g.degree < f.degree := by
    intro g hg
    rcases hg with rfl | rfl
    · exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt hβ hβh)
    · exact lt_of_le_of_lt (degree_add_le _ _) (max_lt hβ hβh)
  rcases this with h | h
  · left
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
    obtain ⟨c', rfl⟩ := AdjoinRoot.mk_surjective c
    ext j
    have hd := coeff_dvd_of_mk_eq f hf (β - βh) c' (hdeg _ (Or.inl rfl)) (3 ^ n)
      (by rw [map_sub, ← hc]; push_cast; ring) j
    rw [coeff_sub] at hd
    exact eq_of_sub_dvd_of_bounds _ _ _ hd (hbβ j) (hbβh j)
  · right
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
    obtain ⟨c', rfl⟩ := AdjoinRoot.mk_surjective c
    ext j
    have hd := coeff_dvd_of_mk_eq f hf (β + βh) c' (hdeg _ (Or.inr rfl)) (3 ^ n)
      (by rw [map_add, ← hc]; push_cast; ring) j
    rw [coeff_add] at hd
    have hb' : 2 * |(-βh).coeff j| < 3 ^ n := by rw [coeff_neg, abs_neg]; exact hbβh j
    have := eq_of_sub_dvd_of_bounds _ (β.coeff j) ((-βh).coeff j)
      (by rw [coeff_neg, sub_neg_eq_add]; exact hd) (hbβ j) hb'
    exact this

/-- When `f mod 3` is irreducible, `(3)` is a maximal ideal of `ℤ[X]/(f)`
(`ℤ[θ]/3ℤ[θ] ≅ 𝔽₃[X]/(h₀) ≅ 𝔽_{3^d}`). -/
theorem span_three_isMaximal (f : ℤ[X])
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod 3)))) :
    (Ideal.span {(3 : AdjoinRoot f)}).IsMaximal := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  set I : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have hspan : Ideal.span {(3 : AdjoinRoot f)} = I.map (AdjoinRoot.of f) := by
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
  rw [hspan]
  let e1 : ℤ ⧸ I ≃+* ZMod 3 := Int.quotientSpanNatEquivZMod 3
  have hirr' : Irreducible (f.map (Ideal.Quotient.mk I)) := by
    have : f.map (Ideal.Quotient.mk I) =
        (f.map (Int.castRingHom (ZMod 3))).map (e1.symm : ZMod 3 →+* ℤ ⧸ I) := by
      rw [Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
    rw [this]
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv e1.symm).toMulEquiv).2 hirr
  have : Fact (Irreducible (f.map (Ideal.Quotient.mk I))) := ⟨hirr'⟩
  let _ : Field (ℤ ⧸ I) := (MulEquiv.isField (Field.toIsField (ZMod 3)) e1.toMulEquiv).toField
  have hmax : (Ideal.span {f.map (Ideal.Quotient.mk I)}).IsMaximal :=
    AdjoinRoot.span_maximal_of_irreducible
  have hfield := (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 hmax
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).2
    ((AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot I f).toMulEquiv.isField hfield)

/-- **Lemma 5.2 (uniqueness and exactness), assembled.** With `f̃` monic and `f̃ mod 3`
irreducible: the Newton iterate `β̂` (balanced, `|b̂ⱼ| < 3^{2^K}/2`, `2β̂ ∉ (3)`) and any true
square root `β` of the same `Γ̃` with `|bⱼ| < 3^{2^K}/2` satisfy `β = ±β̂` in `ℤ[X]`. -/
theorem lemma52_exact (f : ℤ[X]) (hf : f.Monic)
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod 3))))
    (Γ : AdjoinRoot f) (β βh : ℤ[X]) (hβ : β.degree < f.degree) (hβh : βh.degree < f.degree)
    (K : ℕ) (hbβ : ∀ j, 2 * |β.coeff j| < 3 ^ 2 ^ K) (hbβh : ∀ j, 2 * |βh.coeff j| < 3 ^ 2 ^ K)
    (htrue : AdjoinRoot.mk f β ^ 2 = Γ)
    (hβhsq : AdjoinRoot.mk f βh ^ 2 - Γ ∈ (Ideal.span {(3 : AdjoinRoot f)}) ^ 2 ^ K)
    (h2 : 2 * AdjoinRoot.mk f βh ∉ Ideal.span {(3 : AdjoinRoot f)}) :
    β = βh ∨ β = -βh := by
  apply exact_sqrt_recovery f hf (span_three_isMaximal f hirr) β βh hβ hβh (2 ^ K)
    (Nat.one_le_two_pow) hbβ hbβh _ h2
  rw [htrue, ← neg_sub]
  exact (Ideal.neg_mem_iff _).2 hβhsq

end IntegerFactorization
