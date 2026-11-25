import Mathlib

/-!
# Proposition 2.4 — equidistribution of discrete homogeneous linear forms
(`paper.txt:525–565`, proof `4228–4324`) — item P2.4
-/

namespace IntegerFactorization

open Finset MeasureTheory Set

/-- **P2.4** For `S_n(w) = ∑ wᵢ aⁱ(−b)^{n−i}`, `w ∼ Unif([−W₀,W₀]^{n+1} ∩ ℤ^{n+1})`, the density
`q̃_n` of the continuous analogue is continuous, even, nonincreasing on `[0,∞)`, supported on
`[−R_n, R_n]`, bounded by `q̃_n(0) ≤ (2W₀Cⁿ)⁻¹`, and the layer-cake comparison holds with
`Δq̃_n(R) = q̃_n(R) − q̃_n(R+1)`. -/
theorem prop_2_4 (n : ℕ) (a b : ℤ) (W₀ : ℕ) (hn : 1 ≤ n) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : Int.gcd a b = 1) (hW : 4 * n * max |a| |b| ≤ W₀) :
    let C : ℤ := max |a| |b|
    let coef : Fin (n + 1) → ℤ := fun i => a ^ (i : ℕ) * (-b) ^ (n - i)
    let Rn : ℕ := W₀ * ∑ i ∈ range (n + 1), (|a| ^ i * |b| ^ (n - i)).toNat
    let box : Finset (Fin (n + 1) → ℤ) := Fintype.piFinset fun _ => Icc (-(W₀ : ℤ)) W₀
    let Ef : (ℤ → ℝ) → ℝ := fun f =>
      (∑ w ∈ box, f (∑ i, w i * coef i)) / ((2 * W₀ + 1 : ℝ) ^ (n + 1))
    ∃ q : ℝ → ℝ,
      -- `q` is the density of `∑ Uᵢ coefᵢ`, `Uᵢ ∼ Unif[−W₀, W₀]` i.i.d.
      (∀ s : Set ℝ, MeasurableSet s →
        (volume {u : Fin (n + 1) → ℝ | (∀ i, u i ∈ Set.Icc (-(W₀ : ℝ)) W₀) ∧
          ∑ i, u i * coef i ∈ s}).toReal / (2 * W₀ : ℝ) ^ (n + 1) = ∫ x in s, q x) ∧
      Continuous q ∧ (∀ x : ℝ, q (-x) = q x) ∧ AntitoneOn q (Set.Ici 0) ∧
      (∀ x : ℝ, Rn < |x| → q x = 0) ∧ (∀ x : ℝ, q x ≤ q 0) ∧ q 0 ≤ 1 / (2 * W₀ * (C : ℝ) ^ n) ∧
      (∀ f : ℤ → ℝ, (∀ z, f z ∈ Set.Icc 0 1) →
        |Ef f - ∑ R ∈ range (Rn + 1), (q R - q (R + 1)) * ∑ z ∈ Icc (-(R : ℤ)) R, f z| ≤
          9 * n * (n + 1) * C / W₀) ∧
      |∑ R ∈ range (Rn + 1), (2 * R + 1) * (q R - q (R + 1)) - 1| ≤ 9 * n * (n + 1) * C / W₀ ∧
      ∀ R₀ : ℕ, 1 ≤ R₀ →
        ∑ R ∈ range R₀, (2 * R + 1) * (q R - q (R + 1)) ≤ R₀ / (W₀ * (C : ℝ) ^ n) := by
  sorry

end IntegerFactorization
