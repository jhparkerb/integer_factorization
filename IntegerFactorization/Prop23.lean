import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import IntegerFactorization.Lattice2
import IntegerFactorization.Prop23Comb
import IntegerFactorization.Dixon

/-!
# Proposition 2.3(2): smooth modular-ratio splitting (assembly)

* `count_square_products`: character orthogonality on `G/G²` and `esymm_lower_bound` give
  `#{U ⊆ Q : |U| = 2r, ∏_{i∈U} π(i) ∈ G²} ≥ C(M,2r)/[G : G²] - M^r e^{3r+1}`.
-/

namespace IntegerFactorization

open Finset Real

section Characters

variable {G : Type*} [CommGroup G] [Finite G]

/-- The subgroup of squares. -/
def sqSub (G : Type*) [CommGroup G] : Subgroup G := (powMonoidHom 2 : G →* G).range

omit [Finite G] in
theorem mem_sqSub {g : G} : g ∈ sqSub G ↔ ∃ h, h ^ 2 = g := by
  simp [sqSub]

omit [Finite G] in
/-- Every element of `G/G²` squares to one. -/
theorem quot_sq_eq_one (v : G ⧸ sqSub G) : v ^ 2 = 1 := by
  induction v using QuotientGroup.induction_on with
  | H g =>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact mem_sqSub.2 ⟨g, rfl⟩

theorem addChar_map_sum {α ι : Type*} [AddCommGroup α] [DecidableEq ι] (ψ : AddChar α ℂ)
    (U : Finset ι) (x : ι → α) : ψ (∑ i ∈ U, x i) = ∏ i ∈ U, ψ (x i) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

open Classical in
/-- **Counting square products.** -/
theorem count_square_products {ι : Type*} [DecidableEq ι] (Q : Finset ι) (pr : ι → G) (r : ℕ)
    (hM : 16 ≤ Q.card) :
    ((Q.card.choose (2 * r) : ℝ) / (sqSub G).index - (Q.card : ℝ) ^ r * exp (3 * r + 1)) ≤
      ((Q.powersetCard (2 * r)).filter fun U => (∏ i ∈ U, pr i) ∈ sqSub G).card := by
  classical
  let V := G ⧸ sqSub G
  let α := Additive V
  let _ : Fintype α := Fintype.ofFinite α
  let x : ι → α := fun i => Additive.ofMul (QuotientGroup.mk (pr i) : V)
  have hx2 : ∀ a : α, a + a = 0 := by
    intro a
    change Additive.ofMul (Additive.toMul a * Additive.toMul a) = Additive.ofMul 1
    rw [← sq, quot_sq_eq_one]
  have hψ : ∀ (ψ : AddChar α ℂ) (a : α), ψ a = 1 ∨ ψ a = -1 := by
    intro ψ a
    have : ψ a * ψ a = 1 := by rw [← AddChar.map_add_eq_mul, hx2, AddChar.map_zero_eq_one]
    have : (ψ a - 1) * (ψ a + 1) = 0 := by linear_combination this
    rcases mul_eq_zero.1 this with h | h
    · left; linear_combination h
    · right; linear_combination h
  -- the `±1` weight vector of a character
  let w : AddChar α ℂ → ι → ℤ := fun ψ i => if ψ (x i) = 1 then 1 else -1
  have hw : ∀ ψ i, ((w ψ i : ℤ) : ℂ) = ψ (x i) := by
    intro ψ i
    simp only [w]
    rcases hψ ψ (x i) with h | h <;> simp [h] <;> norm_num
  have hw1 : ∀ ψ, ∀ i ∈ Q, w ψ i = 1 ∨ w ψ i = -1 := by
    intro ψ i _; simp only [w]; split_ifs <;> simp
  -- indicator via orthogonality
  have hsumx : ∀ U : Finset ι, (∑ i ∈ U, x i = 0 ↔ (∏ i ∈ U, pr i) ∈ sqSub G) := by
    intro U
    change Additive.ofMul (∏ i ∈ U, (QuotientGroup.mk (pr i) : V)) = Additive.ofMul 1 ↔ _
    rw [Additive.ofMul.injective.eq_iff, ← QuotientGroup.mk_prod, QuotientGroup.eq_one_iff]
  set A := ((Q.powersetCard (2 * r)).filter fun U => (∏ i ∈ U, pr i) ∈ sqSub G).card
  have hcount : ((Fintype.card α * A : ℕ) : ℂ) =
      ∑ ψ : AddChar α ℂ, ((∑ U ∈ Q.powersetCard (2 * r), ∏ i ∈ U, w ψ i : ℤ) : ℂ) := by
    simp only [A, card_filter, Nat.cast_mul, Nat.cast_sum, mul_sum]
    push_cast
    simp_rw [hw]
    rw [sum_comm]
    apply sum_congr rfl
    intro U _
    have := AddChar.sum_apply_eq_ite (∑ i ∈ U, x i)
    simp only [addChar_map_sum] at this
    rw [this]
    by_cases h : ∑ i ∈ U, x i = 0
    · rw [if_pos h, if_pos ((hsumx U).1 h)]; simp
    · rw [if_neg h, if_neg (fun h' => h ((hsumx U).2 h'))]; simp
  have hcountZ : ((Fintype.card α * A : ℕ) : ℤ) =
      ∑ ψ : AddChar α ℂ, (∑ U ∈ Q.powersetCard (2 * r), ∏ i ∈ U, w ψ i : ℤ) := by
    exact_mod_cast hcount
  -- lower bound each character sum
  set B := (Q.card : ℝ) ^ r * exp (3 * r + 1)
  have hB : 0 ≤ B := by positivity
  have hlow : ∀ ψ : AddChar α ℂ, -B ≤ ((∑ U ∈ Q.powersetCard (2 * r), ∏ i ∈ U, w ψ i : ℤ) : ℝ) :=
    fun ψ => esymm_lower_bound Q (w ψ) (hw1 ψ) r hM
  have htriv : (∑ U ∈ Q.powersetCard (2 * r), ∏ i ∈ U, w 0 i : ℤ) = Q.card.choose (2 * r) := by
    have : ∀ i, w 0 i = 1 := by intro i; simp [w]
    simp [this, card_powersetCard]
  have hsplit : ((Fintype.card α * A : ℕ) : ℝ) ≥
      Q.card.choose (2 * r) - (Fintype.card α - 1 : ℝ) * B := by
    have h : ((Fintype.card α * A : ℕ) : ℝ) = (((Fintype.card α * A : ℕ) : ℤ) : ℝ) := by
      push_cast; ring
    rw [h, hcountZ, Int.cast_sum, ← add_sum_erase _ _ (mem_univ (0 : AddChar α ℂ)), htriv]
    have : ∑ ψ ∈ univ.erase (0 : AddChar α ℂ),
        ((∑ U ∈ Q.powersetCard (2 * r), ∏ i ∈ U, w ψ i : ℤ) : ℝ) ≥
        ∑ ψ ∈ univ.erase (0 : AddChar α ℂ), -B := sum_le_sum fun ψ _ => hlow ψ
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, AddChar.card_eq] at this
    have hc1 : 1 ≤ Fintype.card α := Fintype.card_pos
    simp only [nsmul_eq_mul, Nat.cast_sub hc1, Nat.cast_one] at this
    push_cast at this ⊢
    linarith
  have hcardα : (Fintype.card α : ℝ) = (sqSub G).index := by
    rw [Subgroup.index, ← Nat.card_eq_fintype_card]; rfl
  have hpos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [← hcardα, div_sub' hpos.ne', div_le_iff₀ hpos]
  push_cast at hsplit
  nlinarith

end Characters

/-! ### The Lagrange–Gauss output on `L_z` -/

/-- Normalised shortest vector of `L_z` computed by Lagrange–Gauss from the basis
`(N, 0), (z, 1)`, with sign flipped if the first coordinate is negative. -/
def lgOut (N z : ℤ) : ℤ × ℤ :=
  let v := (lagrangeGauss (N, 0) (z, 1)).1
  if v.1 < 0 then -v else v

theorem inSpan_Lz (N z : ℤ) (_hN : N ≠ 0) (w : ℤ × ℤ) :
    InSpan (N, 0) (z, 1) w ↔ InLz N z w := by
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, by simp; ring⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, w.2, ?_⟩
    ext <;> simp <;> linarith

theorem lgOut_eq (N z u v : ℤ) (hN : 0 < N) (hz : InLz N z (u, v)) (hcop : IsCoprime u v)
    (hu : 0 < u) (hsize : 2 * (u ^ 2 + v ^ 2) ≤ N) : lgOut N z = (u, v) := by
  have hind : det2 (N, 0) (z, 1) ≠ 0 := by simp [det2]; exact hN.ne'
  obtain ⟨hred, hspan, hdet⟩ := lagrangeGauss_spec (N, 0) (z, 1) hind
  set v₁ := (lagrangeGauss (N, 0) (z, 1)).1
  set v₂ := (lagrangeGauss (N, 0) (z, 1)).2
  have hv₁L : InLz N z v₁ := by
    rw [← inSpan_Lz N z hN.ne', ← hspan]; exact ⟨1, 0, by simp⟩
  have hv₁0 : v₁ ≠ 0 := by
    intro h0
    have : det2 v₁ v₂ = 0 := by rw [h0]; simp [det2]
    rw [this] at hdet; simp [det2] at hdet; exact hN.ne' (by nlinarith)
  -- `v₁` is no longer than `(u, v)`
  have hshort : nsq v₁ ≤ nsq (u, v) := by
    have : InSpan v₁ v₂ (u, v) := by rw [hspan, inSpan_Lz N z hN.ne']; exact hz
    obtain ⟨a, b, hab⟩ := this
    rw [hab]
    apply hred.norm_ge_v1
    rintro h; simp only [Prod.mk.injEq] at h
    rw [h.1, h.2] at hab; simp at hab; exact hu.ne' hab.1
  unfold lgOut
  simp only
  split_ifs with hneg
  · apply shortest_vector_eq_ratio N z u v hN hz hcop hu hsize
    · obtain ⟨k, hk⟩ := hv₁L; exact ⟨-k, by simp; linarith⟩
    · simp; linarith
    · simpa using hv₁0
    · simpa [nsq] using hshort
  · apply shortest_vector_eq_ratio N z u v hN hz hcop hu hsize v₁ hv₁L (by linarith) hv₁0 hshort

/-! ### Index of the squares in `(ZMod N)ˣ` -/

theorem index_sqSub_units {N : ℕ} [NeZero N] (hN : Odd N) :
    (sqSub (ZMod N)ˣ).index = 2 ^ N.primeFactors.card := by
  classical
  have h1 := Subgroup.card_mul_index (sqSub (ZMod N)ˣ)
  have h2 := Subgroup.index_ker (powMonoidHom 2 : (ZMod N)ˣ →* (ZMod N)ˣ)
  have h3 := Subgroup.card_mul_index (powMonoidHom 2 : (ZMod N)ˣ →* (ZMod N)ˣ).ker
  have hker : Nat.card (powMonoidHom 2 : (ZMod N)ˣ →* (ZMod N)ˣ).ker = (muTwo N).card := by
    rw [muTwo, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun g => by simp [MonoidHom.mem_ker])
  rw [← card_muTwo hN, ← hker]
  have hpos : 0 < Nat.card (sqSub (ZMod N)ˣ) := Nat.card_pos
  have : Nat.card (sqSub (ZMod N)ˣ) * (sqSub (ZMod N)ˣ).index =
      Nat.card (sqSub (ZMod N)ˣ) * Nat.card (powMonoidHom 2 : (ZMod N)ˣ →* (ZMod N)ˣ).ker := by
    rw [h1, ← h3, h2, mul_comm]; rfl
  exact Nat.eq_of_mul_eq_mul_left hpos this

/-! ### Proposition 2.3(2) -/

section Prop232

variable {N : ℕ} [NeZero N]

/-- The unit `p mod N` (or `1` if `p` is not coprime to `N`). -/
def unitOf (N : ℕ) (p : ℕ) : (ZMod N)ˣ :=
  if h : p.Coprime N then ZMod.unitOfCoprime p h else 1

omit [NeZero N] in
theorem coe_unitOf {p : ℕ} (h : p.Coprime N) : ((unitOf N p : (ZMod N)ˣ) : ZMod N) = p := by
  rw [unitOf, dif_pos h, ZMod.coe_unitOfCoprime]

omit [NeZero N] in
theorem coe_prod_unitOf (A : Finset ℕ) (h : ∀ p ∈ A, p.Coprime N) :
    ((∏ p ∈ A, unitOf N p : (ZMod N)ˣ) : ZMod N) = ((∏ p ∈ A, p : ℕ) : ZMod N) := by
  push_cast [Units.coe_prod]
  exact prod_congr rfl fun p hp => coe_unitOf (h p hp)

/-- The ratio `z_{A,B} = (∏_A p)(∏_B q)⁻¹ mod N`. -/
def zRatio (N : ℕ) (A B : Finset ℕ) : (ZMod N)ˣ :=
  (∏ p ∈ A, unitOf N p) * (∏ p ∈ B, unitOf N p)⁻¹

omit [NeZero N] in
theorem zRatio_mul (A B : Finset ℕ) (hB : ∀ p ∈ B, p.Coprime N) :
    ((zRatio N A B : (ZMod N)ˣ) : ZMod N) * ((∏ p ∈ B, p : ℕ) : ZMod N) =
      ((∏ p ∈ A, unitOf N p : (ZMod N)ˣ) : ZMod N) := by
  rw [← coe_prod_unitOf B hB, zRatio, ← Units.val_mul, inv_mul_cancel_right]

theorem coprime_prod_of_disjoint {A B : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime)
    (hAB : Disjoint A B) : Nat.Coprime (∏ p ∈ A, p) (∏ p ∈ B, p) := by
  apply Nat.Coprime.prod_left; intro p hp
  apply Nat.Coprime.prod_right; intro q hq
  exact (Nat.coprime_primes (hA p hp) (hB q hq)).2 (fun h => disjoint_left.1 hAB hp (h ▸ hq))

/-- The splitting event for `z`: the normalised Lagrange–Gauss vector of `L_z` is
`(∏_A p, ∏_B q)` for disjoint `r`-subsets `A, B ⊆ Q`. -/
def SplitEvent (N : ℕ) (Q : Finset ℕ) (r : ℕ) (z : ZMod N) : Prop :=
  ∃ A B : Finset ℕ, A ⊆ Q ∧ B ⊆ Q ∧ Disjoint A B ∧ A.card = r ∧ B.card = r ∧
    lgOut N (z.val : ℤ) = (((∏ p ∈ A, p : ℕ) : ℤ), ((∏ p ∈ B, p : ℕ) : ℤ))

open Classical in
/-- **Proposition 2.3(2).** Let `N` be odd, `Q` a set of `M ≥ 16` primes coprime to `N` such
that every product of `r` of them is `≤ √N/2`, and `s ∈ Q_N` a square. For `t` uniform in
`G_N = (ℤ/N)ˣ` and `z = s t²`, the normalised shortest vector of `L_z` is `(∏_A p, ∏_B q)` for
disjoint `r`-subsets `A, B ⊆ Q` with probability at least
`C(2r,r)/|Q_N| · (C(M,2r)/2^{ω(N)} - M^r e^{3r+1})`. -/
theorem prop23_2 (hN : Odd N)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ p.Coprime N) (r : ℕ) (hM : 16 ≤ Q.card)
    (hsize : ∀ A ⊆ Q, A.card = r → 4 * (∏ p ∈ A, p) ^ 2 ≤ N)
    (s : (ZMod N)ˣ) (hs : s ∈ sqSub (ZMod N)ˣ) :
    ((Nat.choose (2 * r) r : ℝ) / Nat.card (sqSub (ZMod N)ˣ)) *
        ((Q.card.choose (2 * r) : ℝ) / 2 ^ N.primeFactors.card -
          (Q.card : ℝ) ^ r * exp (3 * r + 1)) ≤
      ((univ.filter fun t : (ZMod N)ˣ => SplitEvent N Q r ((s * t ^ 2 : (ZMod N)ˣ) : ZMod N)).card :
          ℝ) /
        Fintype.card (ZMod N)ˣ := by
  set S := sqSub (ZMod N)ˣ
  set k := N.primeFactors.card
  have hidx : S.index = 2 ^ k := index_sqSub_units hN
  have hGcard : Fintype.card (ZMod N)ˣ = Nat.card S * 2 ^ k := by
    rw [← hidx, Subgroup.card_mul_index, Nat.card_eq_fintype_card]
  -- good `2r`-subsets
  set Good := (Q.powersetCard (2 * r)).filter fun U => (∏ p ∈ U, unitOf N p) ∈ S
  have hGood : ((Q.card.choose (2 * r) : ℝ) / 2 ^ k - (Q.card : ℝ) ^ r * exp (3 * r + 1)) ≤
      Good.card := by
    have := count_square_products Q (unitOf N) r hM
    rw [hidx] at this; push_cast at this; exact this
  -- the ordered pairs `(U, A)`, `A ⊆ U`, `|A| = r`
  set Pairs := Good.sigma fun U => U.powersetCard r
  let zOf : (Σ _ : Finset ℕ, Finset ℕ) → (ZMod N)ˣ := fun x => zRatio N x.2 (x.1 \ x.2)
  have hPairs : ∀ x ∈ Pairs, x.2 ⊆ x.1 ∧ x.1 ⊆ Q ∧ x.1.card = 2 * r ∧ x.2.card = r ∧
      (∏ p ∈ x.1, unitOf N p) ∈ S := by
    rintro ⟨U, A⟩ hx
    simp only [Pairs, Good, mem_sigma, mem_filter, mem_powersetCard] at hx
    exact ⟨hx.2.1, hx.1.1.1, hx.1.1.2, hx.2.2, hx.1.2⟩
  have hcopQ : ∀ p ∈ Q, p.Coprime N := fun p hp => (hQ p hp).2
  have hprQ : ∀ p ∈ Q, p.Prime := fun p hp => (hQ p hp).1
  -- basic facts for a pair
  have hfacts : ∀ x ∈ Pairs,
      let u := ∏ p ∈ x.2, p; let v := ∏ p ∈ x.1 \ x.2, p
      Nat.Coprime u v ∧ 0 < u ∧ 0 < v ∧ 4 * u ^ 2 ≤ N ∧ 4 * v ^ 2 ≤ N ∧
        ((zOf x : (ZMod N)ˣ) : ZMod N) * v = u ∧ x.2 ⊆ Q ∧ x.1 \ x.2 ⊆ Q ∧
        (x.1 \ x.2).card = r := by
    intro x hx
    obtain ⟨hAU, hUQ, hUc, hAc, _⟩ := hPairs x hx
    have hAQ : x.2 ⊆ Q := hAU.trans hUQ
    have hBQ : x.1 \ x.2 ⊆ Q := sdiff_subset.trans hUQ
    have hBc : (x.1 \ x.2).card = r := by rw [card_sdiff_of_subset hAU, hUc, hAc]; omega
    refine ⟨coprime_prod_of_disjoint (fun p hp => hprQ p (hAQ hp)) (fun p hp => hprQ p (hBQ hp))
      disjoint_sdiff, prod_pos fun p hp => (hprQ p (hAQ hp)).pos,
      prod_pos fun p hp => (hprQ p (hBQ hp)).pos, hsize _ hAQ hAc, hsize _ hBQ hBc, ?_, hAQ, hBQ,
          hBc⟩
    simp only [zOf]
    rw [zRatio_mul _ _ (fun p hp => hcopQ p (hBQ hp)),
        coe_prod_unitOf _ (fun p hp => hcopQ p (hAQ hp))]
  -- `z_x ∈ S`
  have hzS : ∀ x ∈ Pairs, zOf x ∈ S := by
    intro x hx
    obtain ⟨hAU, _, _, _, hUS⟩ := hPairs x hx
    have : zOf x = (∏ p ∈ x.1, unitOf N p) * ((∏ p ∈ x.1 \ x.2, unitOf N p)⁻¹) ^ 2 := by
      simp only [zOf, zRatio]
      rw [← prod_sdiff hAU, sq, ← mul_assoc, mul_comm (∏ p ∈ x.1 \ x.2, unitOf N p),
        mul_assoc (∏ p ∈ x.2, unitOf N p), mul_inv_cancel, mul_one]
    rw [this]
    exact S.mul_mem hUS (mem_sqSub.2 ⟨_, rfl⟩)
  -- the event holds at `z_x`
  have hzE : ∀ x ∈ Pairs, SplitEvent N Q r ((zOf x : (ZMod N)ˣ) : ZMod N) := by
    intro x hx
    obtain ⟨hcop, hu, hv, hu4, hv4, hmul, hAQ, hBQ, hBc⟩ := hfacts x hx
    refine ⟨x.2, x.1 \ x.2, hAQ, hBQ, disjoint_sdiff, (hPairs x hx).2.2.2.1, hBc, ?_⟩
    apply lgOut_eq
    · exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    · -- `N ∣ u - z v`
      show (N : ℤ) ∣ _ - _ * _
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [← Nat.cast_prod, ← Nat.cast_prod, ← hmul, ZMod.natCast_zmod_val]; ring
    · exact Nat.isCoprime_iff_coprime.2 hcop
    · exact_mod_cast hu
    · have : 2 * ((∏ p ∈ x.2, p) ^ 2 + (∏ p ∈ x.1 \ x.2, p) ^ 2) ≤ N := by omega
      exact_mod_cast this
  -- injectivity of `x ↦ z_x` on `Pairs`
  have hinj : Set.InjOn zOf Pairs := by
    intro x hx y hy hxy
    obtain ⟨hcx, hux, hvx, hux4, hvx4, hmx, hAQx, hBQx, _⟩ := hfacts x hx
    obtain ⟨hcy, huy, hvy, huy4, hvy4, hmy, hAQy, hBQy, _⟩ := hfacts y hy
    set ux := ∏ p ∈ x.2, p; set vx := ∏ p ∈ x.1 \ x.2, p
    set uy := ∏ p ∈ y.2, p; set vy := ∏ p ∈ y.1 \ y.2, p
    have hcong : (N : ℤ) ∣ (ux : ℤ) * vy - uy * vx := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [← hmx, ← hmy, hxy]; ring
    have hb1 : (ux : ℤ) * vy < N := by
      have : 16 * (ux * vy) ^ 2 ≤ N ^ 2 := by nlinarith
      have : 4 * (ux * vy) ≤ N := by nlinarith
      have : 0 < ux * vy := Nat.mul_pos hux hvy
      exact_mod_cast (by omega : ux * vy < N)
    have hb2 : (uy : ℤ) * vx < N := by
      have : 16 * (uy * vx) ^ 2 ≤ N ^ 2 := by nlinarith
      have : 4 * (uy * vx) ≤ N := by nlinarith
      have : 0 < uy * vx := Nat.mul_pos huy hvx
      exact_mod_cast (by omega : uy * vx < N)
    obtain ⟨hu, hv⟩ := ratio_injective N ux vx uy vy (Nat.isCoprime_iff_coprime.2 hcx)
      (Nat.isCoprime_iff_coprime.2 hcy) (by exact_mod_cast hux) (by exact_mod_cast hvx)
      (by exact_mod_cast huy) (by exact_mod_cast hvy) hb1 hb2 hcong
    have hu' : ux = uy := by exact_mod_cast hu
    have hv' : vx = vy := by exact_mod_cast hv
    have hA : x.2 = y.2 := by
      rw [← Nat.primeFactors_prod (fun p hp => hprQ p (hAQx hp)),
        ← Nat.primeFactors_prod (fun p hp => hprQ p (hAQy hp))]
      exact congrArg Nat.primeFactors hu'
    have hB : x.1 \ x.2 = y.1 \ y.2 := by
      rw [← Nat.primeFactors_prod (fun p hp => hprQ p (hBQx hp)),
        ← Nat.primeFactors_prod (fun p hp => hprQ p (hBQy hp))]
      exact congrArg Nat.primeFactors hv'
    have hU : x.1 = y.1 :=
      calc x.1 = (x.1 \ x.2) ∪ x.2 := (sdiff_union_of_subset (hPairs x hx).1).symm
        _ = (y.1 \ y.2) ∪ y.2 := by rw [hB, hA]
        _ = y.1 := sdiff_union_of_subset (hPairs y hy).1
    obtain ⟨U, A⟩ := x; obtain ⟨U', A'⟩ := y
    simp only at hU hA; subst hU; subst hA; rfl
  set Zset := Pairs.image zOf
  have hZcard : Zset.card = Good.card * Nat.choose (2 * r) r := by
    rw [card_image_of_injOn hinj, card_sigma]
    rw [sum_congr rfl (g := fun _ => Nat.choose (2 * r) r)]
    · rw [sum_const, smul_eq_mul]
    · intro U hU
      simp only [Good, mem_filter, mem_powersetCard] at hU
      rw [card_powersetCard, hU.1.2]
  -- fibres of `t ↦ s t²`
  have hfib : ∀ z ∈ Zset, (univ.filter fun t : (ZMod N)ˣ => s * t ^ 2 = z).card = 2 ^ k := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    have hzs : s⁻¹ * zOf x ∈ S := S.mul_mem (S.inv_mem hs) (hzS x hx)
    obtain ⟨t₀, ht₀⟩ := mem_sqSub.1 hzs
    rw [← card_muTwo hN]
    apply card_nbij' (fun t => t * t₀⁻¹) (fun ε => ε * t₀)
    · intro t ht
      simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and] at ht ⊢
      simp only [muTwo, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
      have : t ^ 2 = t₀ ^ 2 := by rw [ht₀, ← ht]; group
      rw [mul_pow, this, inv_pow, mul_inv_cancel]
    · intro ε hε
      simp only [muTwo, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hε
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
      rw [mul_pow, hε, one_mul, ht₀]; group
    · intro t _; simp
    · intro ε _; simp
  have hsub : Zset.biUnion (fun z => univ.filter fun t : (ZMod N)ˣ => s * t ^ 2 = z) ⊆
      univ.filter fun t : (ZMod N)ˣ => SplitEvent N Q r ((s * t ^ 2 : (ZMod N)ˣ) : ZMod N) := by
    intro t ht
    obtain ⟨z, hz, ht⟩ := mem_biUnion.1 ht
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    rw [ht]
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    exact hzE x hx
  have hcount : Zset.card * 2 ^ k ≤
      (univ.filter fun t : (ZMod N)ˣ =>
          SplitEvent N Q r ((s * t ^ 2 : (ZMod N)ˣ) : ZMod N)).card := by
    refine le_trans ?_ (card_le_card hsub)
    rw [card_biUnion]
    · rw [sum_congr rfl hfib, sum_const, smul_eq_mul]
    · intro z₁ _ z₂ _ hne
      simp only [Function.onFun]
      rw [disjoint_filter]; intro t _ h1 h2; exact hne (h1.symm.trans h2)
  -- conclude
  have hSpos : (0 : ℝ) < Nat.card S := by exact_mod_cast Nat.card_pos
  have hkpos : (0 : ℝ) < 2 ^ k := by positivity
  rw [hGcard, le_div_iff₀ (by push_cast; positivity)]
  have hc : ((Good.card * Nat.choose (2 * r) r * 2 ^ k : ℕ) : ℝ) ≤
      ((univ.filter fun t : (ZMod N)ˣ =>
        SplitEvent N Q r ((s * t ^ 2 : (ZMod N)ˣ) : ZMod N)).card : ℝ) := by
    rw [← hZcard]; exact_mod_cast hcount
  push_cast at hc ⊢
  have hchoose : (0 : ℝ) ≤ Nat.choose (2 * r) r := by positivity
  calc (Nat.choose (2 * r) r : ℝ) / Nat.card S *
        ((Q.card.choose (2 * r) : ℝ) / 2 ^ k - (Q.card : ℝ) ^ r * exp (3 * r + 1)) *
        (Nat.card S * 2 ^ k)
      = (Nat.choose (2 * r) r : ℝ) *
        ((Q.card.choose (2 * r) : ℝ) / 2 ^ k - (Q.card : ℝ) ^ r * exp (3 * r + 1)) * 2 ^ k := by
        field_simp
    _ ≤ (Nat.choose (2 * r) r : ℝ) * Good.card * 2 ^ k := by gcongr
    _ ≤ _ := by linarith

end Prop232

end IntegerFactorization
