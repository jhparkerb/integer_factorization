import IntegerFactorization.Sec5.Certification

/-!
# Lemma 5.2 (3-adic Newton–Hensel square root), a deterministic algorithm with its cost
-/

namespace IntegerFactorization

open Real Polynomial NumberField
open scoped ENNReal

/-- `Γ̃ = f̃′(θ)² ∏_ν (c_d a_ν − b_ν θ)`. -/
noncomputable def FormField.Γtil (F : FormField) {m : ℕ} (ab : Fin m → ℤ × ℤ) : F.K :=
  ((aeval F.θ (derivative F.ftil) : 𝓞 F.K) : F.K) ^ 2 * ∏ ν, F.γK (ab ν).1 (ab ν).2

/-- **Lemma 5.2** (deterministic 3-adic Newton–Hensel algebraic square root), PDF p. 43: "There is
a deterministic algorithm running in `O(d³ B_bit²)` bit operations and `O(d² B_bit)` space that
decides whether `Γ̃ ∈ (K_ι^×)²` and, if so, outputs `β̂(X)`". The algorithm is deterministic, so
it is stated as a plain function `sq` of its inputs (no coins), with its time `tm` and space `sp`
as functions of the inputs; `K` is the constant of the `O(·)`. For a form field `F` satisfying the
hypotheses, parameters `N, M` and primitive pairs `ab ∈ [1, N]²`: the time is
`≤ K d³ B_bit² + K`, the space `≤ K d² B_bit + K`; the output is `none` exactly when `Γ̃` is not
a square in `K`, and when it is a square, `some β` with `deg β < d`, `|β_j| ≤ 2^{B_bit}` and
`β(θ)² = Γ̃`. As a computation it is charged and returned once (`lemma52Comp`, Sec6/Finisher.lean).
The proof is the paper's and is not done yet. -/
theorem lemma_5_2_alg :
    ∃ (sq : FormField → ℕ → ℕ → (m : ℕ) → (Fin m → ℤ × ℤ) → Option ℤ[X])
      (tm sp : FormField → ℕ → ℕ → (m : ℕ) → (Fin m → ℤ × ℤ) → ℕ) (K : ℝ),
    ∀ (F : FormField) (hF : F.Hyp) (N M : ℕ),
    1 ≤ M → (∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ)) →
    Irreducible (F.ftil.map (Int.castRingHom (ZMod 3))) →
    ∀ (m : ℕ) (ab : Fin m → ℤ × ℤ), (∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧
      (ab ν).2 ≤ N ∧ Int.gcd (ab ν).1 (ab ν).2 = 1) →
    let Bbit : ℕ := ⌈4 * (F.d : ℝ) ^ 3 * logb 2 (2 * F.d * M) +
      m * (logb 2 (2 * N) + F.d * logb 2 (2 * M))⌉₊
    let v := sq F N M m ab
    ((tm F N M m ab : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (K * F.d ^ 3 * Bbit ^ 2 + K) ∧
      ((sp F N M m ab : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (K * F.d ^ 2 * Bbit + K) ∧
      (v = none ↔ ¬ ∃ y : F.K, y ^ 2 = F.Γtil ab) ∧
      ((∃ y : F.K, y ^ 2 = F.Γtil ab) →
        ∃ β : ℤ[X], v = some β ∧ β.degree < F.d ∧ (∀ j, |β.coeff j| ≤ 2 ^ Bbit) ∧
          ((aeval F.θ β : 𝓞 F.K) : F.K) ^ 2 = F.Γtil ab) := by
  sorry

end IntegerFactorization
