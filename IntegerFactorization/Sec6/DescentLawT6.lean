import IntegerFactorization.Sec6.DescentLawT7

/-!
# Tiers `pT6`, `pT5` of the trial body: `f_ι(a)`, `C_ι`, `C_ι′` (program-semantics work, Sec. 6)
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

section T6

variable {pp : ParamProgs}

/-- **Tier 6** (`pT6`): `C_ι = f_ι / q`, `C_ι′ = f_ι′(a)`, the range checks. -/
theorem stage_T6 {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) {k0 : ℤ} {f : Frame}
    (hf : TB n (Caps.prog pp n.C.P.N) k0 w f) (hfi : f.getSc FP.RN.fi = n.X.fs n.ι w) :
    Stage (PR pp) (FP.pT6 (LIx pp)) f (TJ n (Caps.prog pp n.C.P.N) k0) tview
      (DescCtx.nt4 n.X (Caps.prog pp n.C.P.N) n.ι (n.C.P.bucket n.q) n.q n.rq n.H w) := by
  sorry

/-- **Tier 5** (`pT5`): `f_ι(a)` and `q ∣ f_ι(a)`. -/
theorem stage_T5 {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) {k0 : ℤ} {f : Frame}
    (hf : TB n (Caps.prog pp n.C.P.N) k0 w f) :
    Stage (PR pp) (FP.pT5 (LIx pp)) f (TJ n (Caps.prog pp n.C.P.N) k0) tview
      (DescCtx.nt3 n.X (Caps.prog pp n.C.P.N) n.ι (n.C.P.bucket n.q) n.q n.rq n.H w) := by
  sorry

end T6

end IntegerFactorization
