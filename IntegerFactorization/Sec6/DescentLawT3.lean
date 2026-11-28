import IntegerFactorization.Sec6.DescentLawT6

/-!
# Tiers `pT3`, `pT4` of the trial body: the `A_alg` checks (program-semantics work, Sec. 6)
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

section T3

variable {pp : ParamProgs}

/-- **Tier 4** (`pT4`): the `Δ′_t` factorizations and `aalg` mode 1 (given the range checks of
mode 0 and `facs = []`). -/
theorem stage_T4 {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) {k0 : ℤ} {f : Frame}
    (hf : TB n (Caps.prog pp n.C.P.N) k0 w f) (hfacs : f.getAr FP.RN.facs = [])
    (hR : ∀ t : Fin (DescCtx.ancData n.q n.rq n.H).r,
      1 ≤ (DescCtx.ancData n.q n.rq n.H).Δ t w ∧
        (DescCtx.ancData n.q n.rq n.H).Δ t w ≤ n.C.P.sqrtHalf) :
    Stage (PR pp) (FP.pT4 (LIx pp)) f (TJ n (Caps.prog pp n.C.P.N) k0) tview
      (DescCtx.nt2 n.X (Caps.prog pp n.C.P.N) n.ι (n.C.P.bucket n.q) n.q n.rq n.H w) := by
  sorry

/-- **Tiers 3 to 8** (`pT3`): the `A_alg` checks (`pT3`, `pT4`: leaf `aalg`, modes 0 and 1, the
`Δ′_t` factorizations by `hF`), `f_ι(a)` (`pT5`, `det_formEval`), `C_ι, C_ι′` (`pT6`), the
`tuned` parameters (`pT7`: `FactorPos` by `hF`, leaf `tuned` with `1 ≤ M a^d` by `M_pos` and
`a ≥ 1`), and `wt` and the coin (`pT8`: leaf `wt`, `bernP_lawSpec`, `bernOut ↔ coin`). -/
theorem stage_T3 (pp : ParamProgs) {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (n : NC) (hP : n.C.P = P) (hQ : QOK P n.q n.rq) (hchk : n.X.nodeChecks n.ι n.q n.rq n.H)
    (k0 : ℤ) (w : ℤ × ℤ) (hw : w ∈ P.latBox n.q n.rq) (hg1 : Int.gcd w.1 w.2 = 1)
    (f : Frame) (hf : TB n (Caps.prog pp P.N) k0 w f) :
    Stage (PR pp) (FP.pT3 (LIx pp)) f (TJ n (Caps.prog pp P.N) k0) tview
      (DescCtx.nt2 n.X (Caps.prog pp P.N) n.ι (P.bucket n.q) n.q n.rq n.H w) := by
  subst hP
  sorry

end T3

end IntegerFactorization
