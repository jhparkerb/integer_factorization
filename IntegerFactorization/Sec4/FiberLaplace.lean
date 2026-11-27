import IntegerFactorization.Sec4.EvalDef
import IntegerFactorization.Sec4.FiberKernel

/-!
# L4.2(3)(a),(b): fiber tail and mod-`N` decoupling (PDF pp. 30–31)
-/

namespace IntegerFactorization

open Real Polynomial

/-- **L4.2(3)(a)**, first part, for every initial segment of the evaluation points
(PDF p. 31; the hypotheses of `EvalData.Hyp` are monotone in `R`). -/
theorem fiber_tail_mid : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ V : EvalData C, V.Hyp → ∀ r : ℕ, r ≤ V.R → ∀ w : Fin V.R → ℤ,
      (V.slice r w ∩ C.Bcore).Nonempty →
        C.Z0 (V.slice r w \ C.Bmid) ≤ L13 P.N (-5) * C.Z0 (V.slice r w) := by
  sorry

/-- **L4.2(3)(b)**, for every initial segment of the evaluation points
(PDF p. 31). -/
theorem fiber_decouple : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ V : EvalData C, V.Hyp → ∀ r : ℕ, r ≤ V.R → ∀ w : Fin V.R → ℤ,
      (V.slice r w ∩ C.Bmid).Nonempty →
        |C.Z0 (V.slice r w ∩ C.LNBt) - C.Z0 (V.slice r w) / P.N| ≤
          L13 P.N (-5) * C.Z0 (V.slice r w) / P.N := by
  sorry

end IntegerFactorization
