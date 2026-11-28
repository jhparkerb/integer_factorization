import IntegerFactorization.Sec6.DescentLawT3H

/-!
# Tier `pT8` of the trial body: `wt` twice and the coin (program-semantics work, Sec. 6)
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

section T8

variable {pp : ParamProgs}

/-- `res := 1` (accept) preserves `LoopInv`, given the `Acc` facts. -/
theorem LoopInv.setRes1 {n : NC} {cp : Caps} {f : Frame} (h : n.LoopInv cp f)
    (hres : f.getSc FP.RN.res = 0)
    (hacc : n.Acc (f.getSc FP.RN.a, f.getSc FP.RN.b) f) :
    n.LoopInv cp (f.setSc FP.RN.res 1) := by
  sorry

/-- A factorization word of `m ≥ 1` has the shape required by the `wt` leaf. -/
theorem facWord_wtShape (m : ℕ) (hm : 1 ≤ m) :
    Even (FP.facWord m).length ∧
      (∀ i, 2 * i < (FP.facWord m).length → ((FP.facWord m).getD (2 * i) 0).toNat.Prime) ∧
      decodeFactored (FP.facWord m) = m := by
  sorry

/-- `10 ≤ u` for a non-sentinel tuned pair. -/
theorem tuned_ten_le (P : Params) (X : ℚ) (k : ℕ) (h : 2 ^ 100 ≤ (P.tuned X k).2) :
    10 ≤ (P.tuned X k).1 := by
  sorry

/-- **Tier 8** (`pT8`): `wt` twice, the coin `bern`; `res := 1` on a success, `2` on a timeout. -/
theorem stage_T8 {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) {k0 : ℤ} {f : Frame}
    (hf : TB n (Caps.prog pp n.C.P.N) k0 w f)
    (hC : 1 ≤ n.X.fs n.ι w / n.q) (hC2 : 1 ≤ n.X.fs n.ι.other w)
    (hfC : f.getAr FP.RN.facC = FP.facWord (n.X.fs n.ι w / n.q).toNat)
    (hfC2 : f.getAr FP.RN.facC2 = FP.facWord (n.X.fs n.ι.other w).toNat)
    (hy1 : f.getSc FP.RN.y1 = ((n.X.tunedNode (n.C.P.bucket n.q) n.q w).1.2 : ℤ))
    (hu1 : f.getSc FP.RN.u1 = ((n.X.tunedNode (n.C.P.bucket n.q) n.q w).1.1 : ℤ))
    (hy2 : f.getSc FP.RN.y2 = ((n.X.tunedNode (n.C.P.bucket n.q) n.q w).2.2 : ℤ))
    (hu2 : f.getSc FP.RN.u2 = ((n.X.tunedNode (n.C.P.bucket n.q) n.q w).2.1 : ℤ))
    (hb1 : 2 ^ 100 ≤ (n.X.tunedNode (n.C.P.bucket n.q) n.q w).1.2)
    (hb2 : 2 ^ 100 ≤ (n.X.tunedNode (n.C.P.bucket n.q) n.q w).2.2) :
    Stage (PR pp) (FP.pT8 (LIx pp)) f (TJ n (Caps.prog pp n.C.P.N) k0) tview
      (DescCtx.nt6 n.X (Caps.prog pp n.C.P.N) n.ι (n.C.P.bucket n.q) n.q n.rq n.H w) := by
  sorry

end T8

end IntegerFactorization
