module

public import IntegerFactorization.Statement

@[expose] public section

/-!
# Under `StatedStepCosts.exact`, every stated-cost site is its v0 charge

`StatedStepCosts.exact C` charges every step whose cost the paper states exactly its stated bound.
With it, each site that reads a field of `StatedStepCosts` (`docs/costs.md` §B; each carries
`@[stated_cost field]`, which `statedCostSites` in `scripts/Audit.lean` collects) is, by `rfl`,
the literal charge it had before the class existed, and `Theorem_1_1` instantiates to the theorem
about that algorithm. So the class
only lets these costs range below their stated bounds; it changes nothing else.
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open StatedStepCosts (exact)

variable (prim : Primitives)


open Classical in
/-- The parameters of Definition 2.7 and `ParamsValid(N)` (`params`). -/
example (N : ℕ) :
    prim.paramsC (sc := exact prim.C) N =
      Comp.charge (prim.C * lg N ^ prim.C : ℕ) (prim.C * lg N ^ prim.C : ℕ)
        (Params.ofN N, decide (Params.ofN N).Valid) := rfl

/-- `B(N₂)` (`smoothnessBound`). -/
example (N₂ : ℕ) :
    prim.paramBC (sc := exact prim.C) N₂ =
      Comp.charge (prim.C * lg N₂ ^ prim.C : ℕ) (prim.C * lg N₂ ^ prim.C : ℕ)
        (Params.ofN N₂).B := rfl

/-- `E_q` with `T_try` (`eqTtry`). -/
example (X : DescCtx) (q : ℕ) (κ : ℝ) :
    X.eqTtryC prim (sc := exact prim.C) q κ =
      Comp.charge (prim.C * lg X.C.N ^ prim.C : ℕ) (prim.C * lg X.C.N ^ prim.C : ℕ)
        (X.C.P.Efun q, X.C.P.Ttry q κ) := rfl

/-- `(y*, u₀)` (`tuned`). -/
example (X : DescCtx) (num den : ℤ) (k : ℕ) :
    X.tunedC prim (sc := exact prim.C) num den k =
      Comp.charge (prim.C * lg X.C.N ^ prim.C : ℕ) (prim.C * lg X.C.N ^ prim.C : ℕ)
        (X.C.P.tuned ((num : ℚ) / den) k) := rfl

/-- `Theorem_1_1` at `StatedStepCosts.exact`: the theorem about the algorithm that charges every
stated-cost step exactly its bound. -/
example (hC : ClassicalInputs) :
    (∀ N ≥ 2, coinMeasure {ω | (Factor prim (exact prim.C) N).tapeTime ω < ⊤} = 1) ∧
    (∀ N ≥ 2, ∀ ω r, (Factor prim (exact prim.C) N).out ω = some r →
      r = sortedFactorization N) ∧
    (∀ N ≥ 2, (Factor prim (exact prim.C) N).Meas) ∧
    LeL13Paper (fun N => (Factor prim (exact prim.C) N).expTapeTime) 105 ∧
    LeL13Paper (fun N =>
      ((Factor prim (exact prim.C) N).worstTapeSpace (Sized.bits N) : ENNReal)) 40 :=
  Theorem_1_1 prim hC (exact prim.C)

end IntegerFactorization
