module

public import IntegerFactorization.Sec6.Descent

@[expose] public section

/-!
# Lemma 4.6(1), the node bound (PDF pp. 38–39)

Lemma 4.6(1): every execution of `DescentTree(q₀)` visits at most `(log₂ N)^{⌈J/2⌉+1} ≤
exp((ln ln N)²)` nodes. This file states the bound `Params.descentNodes` and its numeric half
`descentNodes_le_exp`, which Sec6/DescentCostBound.lean uses; Lemma 4.6(1) for the capped tree
is `DescCtx.lemma_4_6_1` (Sec6/Lemma461.lean).
-/

namespace IntegerFactorization

open Real

/-- The node bound of Lemma 4.6(1): `(log₂ N)^{⌈J/2⌉+1}`. -/
noncomputable def Params.descentNodes (P : Params) : ℝ := logb 2 P.N ^ ((P.J + 1) / 2 + 1)

/-- The numeric half of the node bound: `(log₂ N)^{⌈J/2⌉+1} ≤ exp((ln ln N)²)` for large `N`
(`⌈J/2⌉ + 1 ≤ 0.65 ln ln N`, PDF p. 39). -/
theorem descentNodes_le_exp : EvParams fun P => P.descentNodes ≤ exp (P.llN ^ 2) := by
  refine ((lemma_2_8_3.mono fun _ _ h => h.1).and Params.evLargeN).mono fun P _ h => ?_
  obtain ⟨⟨-, hJ, -⟩, hL⟩ := h
  have hx : (105 : ℝ) ≤ P.llN := hL.loglog
  have hN : (0 : ℝ) < P.N := hL.N_pos
  have hlogN : 0 < log (P.N : ℝ) := by linarith [hL.logN]
  have hl2 := half_lt_log2
  have hl2' : log 2 ≤ 1 := by linarith only [log_two_lt_d9]
  set k := (P.J + 1) / 2 + 1 with hk
  have hkR : (k : ℝ) ≤ 0.6 * P.llN + 1.5 := by
    have : ((P.J + 1) / 2 : ℕ) ≤ ((P.J : ℝ) + 1) / 2 := by
      have := Nat.cast_div_le (α := ℝ) (m := P.J + 1) (n := 2)
      push_cast at this; linarith
    have hJ' : (P.J : ℝ) ≤ 1.2 * P.llN := hJ
    rw [hk]; push_cast; linarith
  have hb : logb 2 (P.N : ℝ) ≤ 2 * log P.N := by
    rw [logb, div_le_iff₀ (by linarith)]; nlinarith
  have hb0 : 0 < logb 2 (P.N : ℝ) := by
    rw [logb]; positivity
  unfold Params.descentNodes
  calc logb 2 (P.N : ℝ) ^ k ≤ (2 * log P.N) ^ k := pow_le_pow_left₀ hb0.le hb k
    _ = exp (k * (log 2 + P.llN)) := by
        rw [← exp_log (show (0 : ℝ) < 2 * log P.N by linarith), ← exp_nat_mul,
          log_mul (by norm_num) hlogN.ne']
        rfl
    _ ≤ exp (P.llN ^ 2) := by
        apply exp_le_exp.2
        have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have : (k : ℝ) * (log 2 + P.llN) ≤ (0.6 * P.llN + 1.5) * (1 + P.llN) :=
          mul_le_mul hkR (by linarith) (by linarith) (by linarith)
        nlinarith


end IntegerFactorization
