import IntegerFactorization.Sec6.DescentLawT8

/-!
# Tier `pT7` of the trial body: `FactorPos(C)`, `tuned` twice (program-semantics work, Sec. 6)
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

section T7

variable {pp : ParamProgs}

open Classical in
/-- `a ≥ 1` for a primitive point of the box (`a = 0` forces `E = 0` and then `b = 0`). -/
theorem latBox_a_pos {P : Params} {q rq : ℕ} {w : ℤ × ℤ} (hw : w ∈ P.latBox q rq)
    (hg1 : Int.gcd w.1 w.2 = 1) : 1 ≤ w.1 := by
  unfold Params.latBox at hw
  rw [Finset.mem_filter, Params.Bq, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hw
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hw
  by_contra hlt
  have h0 : (0 : ℤ) ≤ ⌈(3 : ℚ) * P.Efun q / 4⌉ := Int.ceil_nonneg (by positivity)
  have hw1 : w.1 = 0 := by omega
  have hE : (P.Efun q : ℚ) ≤ 0 := by
    have := Int.ceil_le.1 (h1.trans hw1.le)
    push_cast at this
    linarith
  have hE0 : P.Efun q = 0 := by
    have : (P.Efun q : ℚ) = 0 := le_antisymm hE (by positivity)
    exact_mod_cast this
  rw [hE0] at h3 h4
  simp at h3 h4
  have hw2 : w.2 = 0 := by omega
  rw [hw1, hw2] at hg1
  simp at hg1

/-- **Tier 7** (`pT7`): the factorizations of `C_ι`, `C_ι′`, `X := M a^d`, the two `tuned`
calls, and the test `2^100 ≤ y₁, y₂`. -/
theorem stage_T7 {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) {k0 : ℤ} {f : Frame}
    (hf : TB n (Caps.prog pp n.C.P.N) k0 w f)
    (hCi : f.getSc FP.RN.Ci = n.X.fs n.ι w / n.q) (hCi2 : f.getSc FP.RN.Ci2 = n.X.fs n.ι.other w)
    (hr1 : 1 ≤ n.X.fs n.ι w / n.q ∧ n.X.fs n.ι w / n.q ≤ n.C.P.sqrtHalf)
    (hr2 : 1 ≤ n.X.fs n.ι.other w ∧ n.X.fs n.ι.other w ≤ n.C.P.sqrtHalf) :
    Stage (PR pp) (FP.pT7 (LIx pp)) f (TJ n (Caps.prog pp n.C.P.N) k0) tview
      (DescCtx.nt5 n.X (Caps.prog pp n.C.P.N) n.ι (n.C.P.bucket n.q) n.q n.rq n.H w) := by
  sorry

end T7

end IntegerFactorization
