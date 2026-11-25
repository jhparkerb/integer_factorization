import IntegerFactorization.Prop22LLL

/-!
# Proposition 2.2(1′) and 2.2(2) — fundamental parallelepiped and box counts on cosets
(`paper.txt:480–501`, proof `4016–4106`) — items P2.2(1′), P2.2(2)
-/

namespace IntegerFactorization

open Finset

variable {n : ℕ}

/-- **P2.2(1′)** For a `(3/4)`-LLL-reduced basis `(b_j)` of `Λ_n` (hypotheses of `prop22_LLL`),
`Vol(P_n) = |det B| = N` and `sup_{z ∈ P_n} ‖z‖_∞ ≤ n 2^{(n+1)/2} G`. -/
theorem prop22_parallelepiped (N G g₀ g₁ m : ℤ) (hn : 2 ≤ n) (hG : 1 ≤ G)
    (hg₀ : 1 ≤ g₀ ∧ g₀ ≤ 2 * G) (hg₁ : 1 ≤ g₁ ∧ g₁ ≤ 2 * G) (hcop : IsCoprime g₀ g₁)
    (hm : N ∣ g₁ * m - g₀) (hbig : N < 2 * g₁ ^ (n - 1)) (hN : 0 < N)
    (B : Fin n → Fin n → ℤ)
    (hmem : ∀ i, InLambda N m (B i))
    (hspan : ∀ h : Fin n → ℤ, InLambda N m h → ∃ c : Fin n → ℤ, ∀ s, h s = ∑ i, c i * B i s)
    (hli : LinearIndependent ℝ (fun i => (WithLp.toLp 2 (fun s => (B i s : ℝ)) :
      EuclideanSpace ℝ (Fin n))))
    (hLLL : LLLReduced (fun i => (WithLp.toLp 2 (fun s => (B i s : ℝ)) :
      EuclideanSpace ℝ (Fin n)))) :
    |(Matrix.of B).det| = N ∧
    ∀ θ : Fin n → ℝ, (∀ j, -(1 / 2) ≤ θ j ∧ θ j < 1 / 2) → ∀ s,
      |∑ j, θ j * (B j s : ℝ)| ≤ n * 2 ^ (((n : ℝ) + 1) / 2) * G := by
  sorry

/-- **P2.2(2)** box counts on arbitrary cosets: for a box `B₀ = ∏ [A_i, B_i]` with
`W_min ≥ 16 d₀ η`, `η = d₀ 2^{(d₀+1)/2} G`, and every residue `r_N`,
`(M₀/N)(1 − 6d₀η/W_min) ≤ |L_{d₀,N}(r_N) ∩ B₀| ≤ (M₀/N)(1 + 16d₀η/(3W_min))`. -/
theorem prop22_box (N G g₀ g₁ m : ℤ) (d₀ : ℕ) (hN : 3 ≤ N) (hd : 2 ≤ d₀) (hG : 2 ≤ G)
    (hg₀ : 1 ≤ g₀ ∧ g₀ ≤ 2 * G) (hg₁ : 1 ≤ g₁ ∧ g₁ ≤ 2 * G) (hcop : IsCoprime g₀ g₁)
    (hcopN : IsCoprime g₁ N) (hm : N ∣ g₁ * m - g₀) (hbig : N < 2 * g₁ ^ (d₀ - 1))
    (A Bd : Fin d₀ → ℤ) (hAB : ∀ i, A i < Bd i) (rN : ℤ) :
    let η : ℝ := d₀ * 2 ^ (((d₀ : ℝ) + 1) / 2) * G
    let Wmin : ℤ := univ.inf' (univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) fun i => Bd i - A i
    let M₀ : ℤ := ∏ i, (Bd i - A i + 1)
    let cnt : ℕ := ((Fintype.piFinset fun i => Icc (A i) (Bd i)).filter
      fun c => N ∣ ∑ i : Fin d₀, c i * m ^ (i : ℕ) - rN).card
    16 * d₀ * η ≤ Wmin →
    (M₀ : ℝ) / N * (1 - 6 * d₀ * η / Wmin) ≤ cnt ∧
      (cnt : ℝ) ≤ (M₀ : ℝ) / N * (1 + 16 * d₀ * η / (3 * Wmin)) := by
  sorry

end IntegerFactorization
