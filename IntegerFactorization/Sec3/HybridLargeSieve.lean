import IntegerFactorization.ClassicalInputs

/-!
# Lemma 3.2 — explicit hybrid large sieve (`paper.txt:1131–1236`) — item L3.2
-/

namespace IntegerFactorization

open Real

/-- `A(χ, it) = ∑_{n ≤ X} a_n χ(n) n^{−it}`. -/
noncomputable def hybridSum {r : ℕ} (X : ℕ) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ r) (t : ℝ) :
    ℂ :=
  ∑ n ∈ Finset.Icc 1 X, a n * χ (n : ZMod r) * (n : ℂ) ^ (-(Complex.I * t))

/-- **L3.2** `∑_{r ≤ Q} ∑*_χ sup_{|t| ≤ T} |A(χ,it)|² ≤ 120 ln(eX)(X + Q²(T+1)) ∑|a_n|²`. -/
theorem lemma_3_2 (hLS : LargeSieve) (Q X : ℕ) (T : ℝ) (a : ℕ → ℂ)
    (hQ : 1 ≤ Q) (hX : 2 ≤ X) (hT : 3 ≤ T) :
    ∑ r ∈ Finset.Icc 1 Q, ∑ χ ∈ primChars r,
        sSup ((fun t => ‖hybridSum X a χ t‖ ^ 2) '' Set.Icc (-T) T) ≤
      120 * log (exp 1 * X) * (X + (Q : ℝ) ^ 2 * (T + 1)) *
        ∑ n ∈ Finset.Icc 1 X, ‖a n‖ ^ 2 := by
  sorry

end IntegerFactorization
