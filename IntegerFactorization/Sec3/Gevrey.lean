import IntegerFactorization.Asymp.LNotation

/-!
# Lemma 3.1 — Gevrey-2 logarithmic cutoffs and Mellin decay (`paper.txt:989–1130`) — item L3.1
-/

namespace IntegerFactorization

open Real MeasureTheory Set

/-- Properties shared by `ψ₋` and `ψ₊` in Lemma 3.1 (smoothness, range, total variation, and the
Mellin bounds of part (2)). `ψ̂(it) = ∫₀^∞ ψ(u) u^{it−1} du` is `mellin ψ (I t)`. -/
def GevreyCutoffCommon (δ₁ η₁ : ℝ) (ψ : ℝ → ℝ) : Prop :=
  let σ := η₁ * δ₁ / 2
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ (Ioi 0) ∧ (∀ u, 0 < u → ψ u ∈ Icc 0 1) ∧
    ∫ u in Ioi (0 : ℝ), |deriv ψ u| = 2 ∧
    (∀ t : ℝ, ‖mellin (fun u => (ψ u : ℂ)) (Complex.I * t)‖ ≤ 2 * δ₁) ∧
    (∀ u, 0 < u → (ψ u : ℂ) =
      (1 / (2 * π)) * ∫ t : ℝ, mellin (fun u => (ψ u : ℂ)) (Complex.I * t) *
        (u : ℂ) ^ (-(Complex.I * t))) ∧
    ∫ t : ℝ, ‖mellin (fun u => (ψ u : ℂ)) (Complex.I * t)‖ ≤ 120 + 4 * log (1 / η₁) ∧
    ∀ T : ℝ, 2000 / σ ≤ T →
      ∫ t in {t : ℝ | T < |t|}, ‖mellin (fun u => (ψ u : ℂ)) (Complex.I * t)‖ ≤
        10 ^ 6 * δ₁ / σ * (1 + sqrt (σ * T)) * exp (-sqrt (σ * T) / 10)

/-- **L3.1** Gevrey-2 cutoffs `ψ₋ ≤ 1_{[1,1+δ₁]} ≤ ψ₊`. -/
theorem lemma_3_1 (δ₁ η₁ : ℝ) (hδ : δ₁ ∈ Ioc 0 (1 / 2)) (hη : η₁ ∈ Ioc 0 (1 / 8)) :
    ∃ ψm ψp : ℝ → ℝ,
      GevreyCutoffCommon δ₁ η₁ ψm ∧ GevreyCutoffCommon δ₁ η₁ ψp ∧
      (∀ u, 0 < u → ψm u ≤ (Icc 1 (1 + δ₁)).indicator 1 u ∧
        (Icc 1 (1 + δ₁)).indicator 1 u ≤ ψp u) ∧
      (∀ u, 0 < u → ψm u ≠ 0 → u ∈ Icc 1 (1 + δ₁)) ∧
      (∀ u, 0 < u → ψp u ≠ 0 → u ∈ Icc (exp (-(η₁ * δ₁))) ((1 + δ₁) * exp (η₁ * δ₁))) ∧
      Icc (exp (-(η₁ * δ₁))) ((1 + δ₁) * exp (η₁ * δ₁)) ⊆ Icc (1 / 2) 2 ∧
      (∀ u, 0 < u → 0 ≤ ψp u - ψm u ∧
        ψp u - ψm u ≤ (Icc (exp (-(η₁ * δ₁))) (exp (η₁ * δ₁))).indicator 1 u +
          (Icc ((1 + δ₁) * exp (-(η₁ * δ₁))) ((1 + δ₁) * exp (η₁ * δ₁))).indicator 1 u) := by
  sorry

end IntegerFactorization
