import IntegerFactorization.Sec6.DescentLawRootBase
import IntegerFactorization.Sec6.DescentLawNode

/-!
# The accepting branch of `DescentTree` (program-semantics work, Sec. 6)

`rootAcceptS` (Sec6/FactorProgramProcs.lean) realizes `DescCtx.rootAcceptG` with the recursive
calls (`AlgNode(1, p₁, a₀ b₀⁻¹ mod p₁; [(a₀, n_alg, n′_alg)])`, sign `+1`, fuel `J`) by the
induction hypothesis. Layout:

```
rootAcceptS = factorPos(n′_alg) -> facC2;  ycp := Y₂;  cdS := c_{1,d};         -- rootPre
              kids := childPrimes(B, ycp, cdS; facC)                            -- (n_alg factored)
              H := [a, b, n_alg, n′_alg]; rels := []; tag := 0; s2 := 0; sig2 := 1; fuel2 := J
              for t < |kids|: if tag = 0 then (p := kids[t]; childCallS H)      -- rootLoop
              output by (tag, g, rels)                                          -- rootEnd
```
The root analogue of `Sec6/DescentLawAccept.lean` (`accept_stage`): the loop is over `kids`
(primes only: the side is the constant `s2 = 0`, the sign `sig2 = 1`), the history register is
`H` (not `H2`), the registers `side`, `sig` are not set.
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

/-- The law after the root trial loop, as a function of the loop's outcome. -/
noncomputable def finKR (r : RC) (cp : Caps) : DOut ((ℤ × ℤ) × ℤ) → Dist (List ℤ)
  | .fail => Dist.pure [0]
  | .split g => Dist.pure [1, (g : ℤ)]
  | .ok x => ((r.X.rootAcceptG (r.X.algNodeCap cp r.C.P.J) x).map encodeDOut)

section Accept

variable (pp : ParamProgs)

/-- **The accepting branch** (`rootAcceptS`) of `DescentTree`: after the accepted root trial `x`,
`FactorPos(n′_alg)` (by `hF`, `n′_alg ≤ ⌊½√N⌋ < N`), `childPrimesS` (leaf-free procedure,
`childPrimesCall_law'`), the history `H`, the children loop (`childCallS H`: `gcd`, `modInv`, the
recursive call by `IH`), and the output. The proof is the port of `accept_stage`
(Sec6/DescentLawAccept.lean: `det_hist`, `det_ycd`, `det_kids`, `stage_childCall`, `stage_iter`,
`stage_loop`, `stage_end`, `LL_final`), with `stepL (kidLaw X cp J .two 1 x.1 H') (.one, p)` as the
law of one child. -/
theorem stage_rootAccept {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (r : RC) (hP : r.C.P = P) (hQ : QOK P r.q₀ r.rq)
    (IH : ∀ ι' q' rq' H'' σ', QOK P q' rq' → ∀ Y : List ℤ,
      Stage (PR pp) ((PR pp).getD FP.Idx.algNode .skip)
        ((algFrame r.C r.q₀ r.c₁ r.c₂ ι' q' rq' H'' σ' r.C.P.J).setAr 0 Y) (fun _ => True)
        (fun f => f.getAr 0)
        ((r.X.algNodeCap (Caps.prog pp P.N) r.C.P.J ι' q' rq' H'' σ').map encodeAlgOut))
    (x : (ℤ × ℤ) × ℤ) (f : Frame) (hf : r.Acc x f) :
    Stage (PR pp) FP.rootAcceptS f (fun _ => True) (fun f => f.getAr 0)
      (finKR r (Caps.prog pp P.N) (.ok x)) := by
  sorry

end Accept

end IntegerFactorization
