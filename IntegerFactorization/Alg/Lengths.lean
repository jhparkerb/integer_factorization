import IntegerFactorization.Prop23

/-!
# Proposition 2.5 — monogenic length valuations and square-obstruction dimension
(`paper.txt:566–592`, proof `4325–4400`) — items P2.5(1), P2.5(2)

Setting: `K` is a number field, `θ ∈ 𝓞_K` generates `K`, and `A = ℤ[θ] ⊆ 𝓞_K`. The
conductor inclusion `f̃′(θ)𝓞_K ⊆ A` is `deriv_mul_ringOfIntegers_mem_adjoin` (`Prop25.lean`).
-/

namespace IntegerFactorization

open NumberField Polynomial

variable {K : Type} [Field K] [NumberField K]

/-- The monogenic order `A = ℤ[θ] ⊆ 𝓞_K`. -/
abbrev monoOrder (θ : 𝓞 K) : Subalgebra ℤ (𝓞 K) := Algebra.adjoin ℤ {θ}

/-- Jordan–Hölder length `l_{𝔭,R}(x) = length_{R_𝔭}(R_𝔭 / x R_𝔭)` at a prime `𝔭` of a ring `R`. -/
noncomputable def lenAt {R : Type} [CommRing R] (𝔭 : Ideal R) (h𝔭 : 𝔭.IsPrime) (x : R) : ℕ∞ :=
  haveI := h𝔭
  Module.length (Localization.AtPrime 𝔭)
    (Localization.AtPrime 𝔭 ⧸ Ideal.span {algebraMap R (Localization.AtPrime 𝔭) x})

/-- The extension of `l_{𝔭,A}` to `K`, `l(a/b) = l(a) − l(b)` (`0` on `0`). That it is a
well-defined homomorphism `K^× → ℤ` is P2.5(1). -/
noncomputable def lenK (θ : 𝓞 K) (𝔭 : Ideal (monoOrder θ)) (h𝔭 : 𝔭.IsPrime) (x : K) : ℤ := by
  classical
  exact if h : ∃ ab : monoOrder θ × monoOrder θ, ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧
      x = ((ab.1 : 𝓞 K) : K) / ((ab.2 : 𝓞 K) : K) then
    ((lenAt 𝔭 h𝔭 h.choose.1).toNat : ℤ) - (lenAt 𝔭 h𝔭 h.choose.2).toNat
  else 0

/-- `Δ̃ = disc(f̃)`, `f̃ = minpoly_ℤ θ`. -/
noncomputable def discTilde (θ : 𝓞 K) : ℤ := (minpoly ℤ θ).discr

/-- **P2.5(1)** lengths are finite and additive on `A ∖ 0`, extend to homomorphisms `K^× → ℤ`,
and for `p ∤ Δ̃` agree with the lengths (= valuations) of `𝓞_K` under the bijection
`𝔓 ↦ 𝔓 ∩ A`. -/
theorem prop_2_5_1 (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (∀ (𝔭 : Ideal (monoOrder θ)) (h𝔭 : 𝔭.IsMaximal) (x y : monoOrder θ), x ≠ 0 → y ≠ 0 →
      lenAt 𝔭 h𝔭.isPrime x ≠ ⊤ ∧
      lenAt 𝔭 h𝔭.isPrime (x * y) = lenAt 𝔭 h𝔭.isPrime x + lenAt 𝔭 h𝔭.isPrime y) ∧
    (∀ (𝔭 : Ideal (monoOrder θ)) (h𝔭 : 𝔭.IsMaximal),
      (∀ x y : K, x ≠ 0 → y ≠ 0 →
        lenK θ 𝔭 h𝔭.isPrime (x * y) = lenK θ 𝔭 h𝔭.isPrime x + lenK θ 𝔭 h𝔭.isPrime y) ∧
      ∀ a : monoOrder θ, a ≠ 0 →
        (lenK θ 𝔭 h𝔭.isPrime ((a : 𝓞 K) : K) : ℤ) = (lenAt 𝔭 h𝔭.isPrime a).toNat) ∧
    ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ discTilde θ →
      let ι := (monoOrder θ).val
      Set.BijOn (fun 𝔓 : Ideal (𝓞 K) => 𝔓.comap ι)
        {𝔓 | 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ (p : 𝓞 K) ∈ 𝔓}
        {𝔭 | 𝔭.IsMaximal ∧ (p : monoOrder θ) ∈ 𝔭} ∧
      ∀ (𝔓 : Ideal (𝓞 K)) (h𝔓 : 𝔓.IsPrime), 𝔓 ≠ ⊥ → (p : 𝓞 K) ∈ 𝔓 →
        ∀ x : monoOrder θ, x ≠ 0 →
          lenAt (𝔓.comap ι) (h𝔓.comap ι) x = lenAt 𝔓 h𝔓 (x : 𝓞 K) := by
  sorry

/-- **P2.5(1)**, multiplicativity of `lenK` on `K^×` (split out so that `VA` is a subgroup). -/
theorem lenK_mul (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (𝔭 : Ideal (monoOrder θ))
    (h𝔭 : 𝔭.IsMaximal) (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    lenK θ 𝔭 h𝔭.isPrime (x * y) = lenK θ 𝔭 h𝔭.isPrime x + lenK θ 𝔭 h𝔭.isPrime y := by
  sorry

/-- **P2.5(1)**, `lenK(1) = 0`. -/
theorem lenK_one (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (𝔭 : Ideal (monoOrder θ))
    (h𝔭 : 𝔭.IsMaximal) : lenK θ 𝔭 h𝔭.isPrime 1 = 0 := by
  sorry

theorem lenK_inv (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (𝔭 : Ideal (monoOrder θ))
    (h𝔭 : 𝔭.IsMaximal) (x : K) (hx : x ≠ 0) :
    lenK θ 𝔭 h𝔭.isPrime x⁻¹ = -lenK θ 𝔭 h𝔭.isPrime x := by
  have h := lenK_mul θ hθ 𝔭 h𝔭 x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, lenK_one θ hθ 𝔭 h𝔭] at h
  omega

/-- `V_A^{(c)} = {x ∈ K^× : l_{𝔭,A}(x) even for every maximal 𝔭 of A with char(A/𝔭) ∤ c}`.
`c = 1` gives `V_A` (Prop 2.5(2)); `c = c_{ι,d}` gives the enlarged group `V′_A` of
Lemma 5.1(2). -/
def VA (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) (c : ℕ) : Subgroup Kˣ where
  carrier := {x | ∀ (𝔭 : Ideal (monoOrder θ)) (h𝔭 : 𝔭.IsMaximal),
    (∀ p : ℕ, p.Prime → (p : monoOrder θ) ∈ 𝔭 → ¬ p ∣ c) → Even (lenK θ 𝔭 h𝔭.isPrime x)}
  mul_mem' := by
    intro x y hx hy 𝔭 h𝔭 hc
    rw [Units.val_mul, lenK_mul θ hθ 𝔭 h𝔭 _ _ x.ne_zero y.ne_zero]
    exact (hx 𝔭 h𝔭 hc).add (hy 𝔭 h𝔭 hc)
  one_mem' := by
    intro 𝔭 h𝔭 _
    rw [Units.val_one, lenK_one θ hθ 𝔭 h𝔭]
    exact ⟨0, rfl⟩
  inv_mem' := by
    intro x hx 𝔭 h𝔭 hc
    rw [Units.val_inv_eq_inv_val, lenK_inv θ hθ 𝔭 h𝔭 _ x.ne_zero]
    exact (hx 𝔭 h𝔭 hc).neg

/-- `V/(K^×)²` for a subgroup `V ≤ K^×` containing the squares. -/
abbrev modSquares (V : Subgroup Kˣ) : Type := V ⧸ (sqSub Kˣ).subgroupOf V

/-- **P2.5(2)** `(K^×)² ⊆ V_A` and `dim_{𝔽₂} V_A/(K^×)² ≤ 2d log₂(|Δ̃| + 4) + d`, stated as
`#(V_A/(K^×)²) ≤ 2^{2d log₂(|Δ̃|+4) + d}`. -/
theorem prop_2_5_2 (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    sqSub Kˣ ≤ VA θ hθ 1 ∧ Finite (modSquares (VA θ hθ 1)) ∧
    (Nat.card (modSquares (VA θ hθ 1)) : ℝ) ≤
      2 ^ (2 * Module.finrank ℚ K * Real.logb 2 (|(discTilde θ : ℝ)| + 4) +
        Module.finrank ℚ K) := by
  sorry

end IntegerFactorization
