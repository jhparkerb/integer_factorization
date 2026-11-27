import IntegerFactorization.Sec3.Weight
import IntegerFactorization.ClassicalInputs

/-!
# Lemma 3.5(3), local limit bounds (PDF p. 20) — the law `Q` and the window probability

Paper: "Draw `p₁, …, p_m` independently from `P(y₁)` under `Q(p) := (Z_P(y₁) p)⁻¹`, so that
`ν(X₀; y₁, u₀) = Z_P(y₁)^m / (4u₀)! · Q[X₀/y₁ ≤ P ≤ 2X₀/y₁]`, `m := 4u₀ − 1`." Here the
probability is the explicit finite sum `Qwin`, and `prime_LLT` is the local limit bound
`Q[|S − x*| ≤ κ₀] ≍ m^{-1/2}`.
-/

namespace IntegerFactorization

open Real

/-- `Z_P(y) = ∑_{p ∈ P(y)} 1/p` (the same number as `ZP y`, defined later). -/
noncomputable def Zsum (y : ℕ) : ℝ := ∑ p ∈ dyadicPrimes y, (1 : ℝ) / p

/-- `Q^{⊗m}[ |p₁⋯p_m| : |∑ ln pᵢ − x*| ≤ κ₀ ]` for the law `Q(p) = (Z_P(y) p)⁻¹` on `P(y)`. -/
noncomputable def Qwin (y m : ℕ) (xs : ℝ) : ℝ :=
  ∑ q ∈ Fintype.piFinset (fun _ : Fin m => dyadicPrimes y),
    (∏ i, 1 / (Zsum y * q i)) * (if |∑ i, log (q i) - xs| ≤ κ0 then 1 else 0)

/-- **L3.5(3), local limit bound** (PDF p. 20, "Proof of (3): local limit bounds"): for `m` large,
`m ≤ ρ ln y`, and `|x* − m (ln y − κ₀)| ≤ 2`,
`1/(5 √(m+1)) ≤ Q[|S − x*| ≤ κ₀] ≤ 6/√(m+1)`.
(The paper obtains `> 1/(4√m)` and `< 3/√u₀ = 6/√(m+1)` by the tent-function Fourier argument;
inputs: PNT with error term, Abel summation.) -/
theorem prime_LLT (hPNT : PNTWithError) :
    ∃ M₀ : ℕ, ∃ ρ Y₀ : ℝ, 0 < ρ ∧ ∀ y m : ℕ, Y₀ ≤ y → M₀ ≤ m → (m : ℝ) ≤ ρ * log y →
      ∀ xs : ℝ, |xs - m * (log y - κ0)| ≤ 2 →
        1 / (5 * sqrt (m + 1)) ≤ Qwin y m xs ∧ Qwin y m xs ≤ 6 / sqrt (m + 1) := by
  sorry

end IntegerFactorization
