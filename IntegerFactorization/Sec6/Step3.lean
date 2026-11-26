import IntegerFactorization.Sec6.PhaseCore
import IntegerFactorization.Params

/-!
# §6 Step 3, concrete steps (item T6.3, Pass 1 skeleton, D9)

Steps of the paper's Step 3 that are stated directly in terms of the paper's objects, in the
form consumed by the abstract core `Phase.OuterPhase.phase_success` (`Sec6/PhaseCore.lean`).

* `step_6_3_smoothRate` — the Proposition 2.3(2) rate `L_N(1/3, −3.05)` (`paper.txt:3906–3925`),
  in the shape of `Phase.Blind.TrialRate`. Proved from `prop23_2` and the numerical step
  `step_6_3_p23_numeric`.
-/

namespace IntegerFactorization

open Real Finset

/-- **T6.3 step (P2.3(2) numerics)** (`paper.txt:3906–3925`). For a set `Q` of `m` root primes
with `(3/4)|P₀(g₀,g₁)| ≤ m ≤ |P₀(g₀,g₁)|`: `m ≥ 16` (PNT, C1), and the lower bound of
Proposition 2.3(2) with `r = r₀`, `s = 1` is `≥ L_N(1/3, −3.05)`:
`C(2r₀,r₀)/|Q_N| · (C(m,2r₀)/2^{ω(N)} − m^{r₀} e^{3r₀+1})
  ≥ (1/8)(4 r₀ ln Q₀)^{−2r₀} − N^{−1/2+o(1)}`. -/
theorem step_6_3_p23_numeric (hC : ClassicalInputs) : EvParams fun P =>
    Odd P.N → ¬ P.N.Prime → ¬ IsPrimePow P.N → (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ g ∈ P.Gbox, ∀ m : ℕ, 3 * (P.rootPrimes g.1 g.2).card ≤ 4 * m →
      m ≤ (P.rootPrimes g.1 g.2).card →
      16 ≤ m ∧
      L13 P.N (-3.05) ≤ ((Nat.choose (2 * P.r0) P.r0 : ℝ) / Nat.card (sqSub (ZMod P.N)ˣ)) *
        ((m.choose (2 * P.r0) : ℝ) / 2 ^ P.N.primeFactors.card -
          (m : ℝ) ^ P.r0 * exp (3 * P.r0 + 1)) := by
  sorry

/-- **T6.3 step (smooth rate)** (`paper.txt:3906–3925`). For a good base pair and any
`Q ⊆ P₀(g₀,g₁)` with `|Q| ≥ (3/4)|P₀(g₀,g₁)|` (e.g. `Q_good` of L4.6(2)), a uniform
`t ∈ G_N` gives `SplitEvent N Q r₀ (t²)` with probability `≥ L_N(1/3, −3.05)`. -/
theorem step_6_3_smoothRate (hC : ClassicalInputs) : EvParams fun P =>
    Odd P.N → ¬ P.N.Prime → ¬ IsPrimePow P.N → (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ g ∈ P.Gbox, ∀ Q ⊆ P.rootPrimes g.1 g.2, 3 * (P.rootPrimes g.1 g.2).card ≤ 4 * Q.card →
      L13 P.N (-3.05) * Nat.card (ZMod P.N)ˣ ≤
        Nat.card {t : (ZMod P.N)ˣ // SplitEvent P.N Q P.r0 ((t ^ 2 : (ZMod P.N)ˣ) : ZMod P.N)} := by
  obtain ⟨N₀, hN₀⟩ := step_6_3_p23_numeric hC
  refine ⟨max N₀ 4, fun P hP hN hodd hnp hpp hB g hg Q hQ hQc => ?_⟩
  have h4 : 4 ≤ P.N := le_trans (le_max_right _ _) hN
  haveI : NeZero P.N := ⟨by omega⟩
  obtain ⟨h16, hnum⟩ := hN₀ P hP (le_trans (le_max_left _ _) hN) hodd hnp hpp hB g hg Q.card hQc
    (card_le_card hQ)
  -- hypotheses of Proposition 2.3(2)
  have hQp : ∀ p ∈ Q, p.Prime ∧ p.Coprime P.N := by
    intro p hp
    have := hQ hp
    simp only [Params.rootPrimes, mem_filter] at this
    refine ⟨this.2.1, (Nat.Prime.coprime_iff_not_dvd this.2.1).2 fun h => this.2.2 ?_⟩
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left h 3) _) _
  have hQle : ∀ p ∈ Q, p ≤ P.Q0 := by
    intro p hp
    have := hQ hp
    simp only [Params.rootPrimes, mem_filter, mem_Ioc] at this
    exact this.1.2
  have hsize : ∀ A ⊆ Q, A.card = P.r0 → 4 * (∏ p ∈ A, p) ^ 2 ≤ P.N := by
    intro A hA hAc
    have : ∏ p ∈ A, p ≤ P.Q0 ^ P.r0 := by
      rw [← hAc]
      exact prod_le_pow_card A _ _ fun p hp => hQle p (hA hp)
    calc 4 * (∏ p ∈ A, p) ^ 2 ≤ 4 * (P.Q0 ^ P.r0) ^ 2 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left this 2)
      _ = 4 * P.Q0 ^ (2 * P.r0) := by rw [← pow_mul, mul_comm P.r0 2]
      _ ≤ P.N := P.Q0_spec h4
  have h23 := prop23_2 hodd Q hQp P.r0 h16 hsize 1 (one_mem _)
  have hcpos : (0 : ℝ) < Fintype.card (ZMod P.N)ˣ := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hcpos] at h23
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc L13 P.N (-3.05) * (Fintype.card (ZMod P.N)ˣ : ℝ)
      ≤ _ * (Fintype.card (ZMod P.N)ˣ : ℝ) := mul_le_mul_of_nonneg_right hnum hcpos.le
    _ ≤ _ := h23
    _ ≤ _ := by simp only [one_mul]; exact le_of_eq (by congr)

end IntegerFactorization
