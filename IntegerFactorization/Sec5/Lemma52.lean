import IntegerFactorization.Sec5.Certification
import IntegerFactorization.CostModel

/-!
# Lemma 5.2 (3-adic Newton–Hensel square root), over the cost-and-coins monad `Comp`
-/

namespace IntegerFactorization

open Real Polynomial NumberField
open scoped ENNReal

/-- `Γ̃ = f̃′(θ)² ∏_ν (c_d a_ν − b_ν θ)`. -/
noncomputable def FormField.Γtil (F : FormField) {m : ℕ} (ab : Fin m → ℤ × ℤ) : F.K :=
  ((aeval F.θ (derivative F.ftil) : 𝓞 F.K) : F.K) ^ 2 * ∏ ν, F.γK (ab ν).1 (ab ν).2

/-- **Lemma 5.2** (deterministic 3-adic Newton–Hensel algebraic square root), PDF p. 43, stated
over `Comp`. Given the §2.1 primitives `prim`, there is an algorithm `sq` and a constant `K`
(both depending on `prim`, since the algorithm is built from the primitives) such that, for a form
field `F` satisfying the hypotheses, parameters `N, M` and primitive pairs `ab`, the run is
deterministic: the output does not depend on the coins. There is one value `v`, and on every coin
sequence `sq` returns `v` with time `≤ K d³ B_bit² + K` and space `≤ K d² B_bit + K`. The value
is `none` exactly when `Γ̃` is not a square in `K`; when it is a square, `v = some β` with
`deg β < d`, `|β_j| ≤ 2^{B_bit}` and `β(θ)² = Γ̃`. (This replaces the program-level encoding
`[0]` / `1 :: coefficients` of the old `lemma_5_2_prog`.) The proof is the paper's and is not
done yet. The algorithm takes `N, M, m` and the pair list as ordinary arguments rather than a
frame, since `Comp` functions take arguments. -/
theorem lemma_5_2_alg (prim : Primitives) :
    ∃ (sq : FormField → ℕ → ℕ → (m : ℕ) → (Fin m → ℤ × ℤ) → Comp (Option ℤ[X])) (K : ℝ),
    ∀ (F : FormField) (hF : F.Hyp) (N M : ℕ),
    1 ≤ M → (∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ)) →
    Irreducible (F.ftil.map (Int.castRingHom (ZMod 3))) →
    ∀ (m : ℕ) (ab : Fin m → ℤ × ℤ), (∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧
      (ab ν).2 ≤ N ∧ Int.gcd (ab ν).1 (ab ν).2 = 1) →
    let Bbit : ℕ := ⌈4 * (F.d : ℝ) ^ 3 * logb 2 (2 * F.d * M) +
      m * (logb 2 (2 * N) + F.d * logb 2 (2 * M))⌉₊
    ∃ v : Option ℤ[X], ∀ ω,
      (sq F N M m ab).out ω = some v ∧
      ((sq F N M m ab).time ω : ℝ≥0∞) ≤ ENNReal.ofReal (K * F.d ^ 3 * Bbit ^ 2 + K) ∧
      ((sq F N M m ab).space ω : ℝ≥0∞) ≤ ENNReal.ofReal (K * F.d ^ 2 * Bbit + K) ∧
      (v = none ↔ ¬ ∃ y : F.K, y ^ 2 = F.Γtil ab) ∧
      ((∃ y : F.K, y ^ 2 = F.Γtil ab) →
        ∃ β : ℤ[X], v = some β ∧ β.degree < F.d ∧ (∀ j, |β.coeff j| ≤ 2 ^ Bbit) ∧
          ((aeval F.θ β : 𝓞 F.K) : F.K) ^ 2 = F.Γtil ab) := by
  sorry

end IntegerFactorization
