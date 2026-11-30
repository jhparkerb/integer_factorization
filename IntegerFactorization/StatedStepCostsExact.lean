import IntegerFactorization.Statement

/-!
# Under `StatedStepCosts.exact`, every stated-cost site is its v0 charge

`StatedStepCosts.exact C` charges every step whose cost the paper states exactly its stated bound.
With it, each site that reads a field of `StatedStepCosts` (`docs/costs.md` §B; the list is
`statedCostSites` in `scripts/Audit.lean`) is, by `rfl`, the literal charge it had before the
class existed, and `Theorem_1_1` instantiates to the theorem about that algorithm. So the class
only lets these costs range below their stated bounds; it changes nothing else.
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open StatedStepCosts (exact)

variable (prim : Primitives)

/-- One Lagrange–Gauss step (`lgStep`). -/
example (B₀ : ℕ) (w₁ w₂ : ℤ × ℤ) :
    prim.lgStepC (sc := exact prim.C) B₀ w₁ w₂ =
      Comp.charge (prim.C * lg B₀ ^ 2 : ℕ) (prim.C * lg B₀ : ℕ) (sizeReduce w₁ w₂) := rfl

/-- The binary search for one radius (`radiusSearch`). -/
example (P : Params) (z : ℤ) :
    P.radiusDraw prim (sc := exact prim.C) z =
      (Comp.bitsDraw (4 * P.prec) >>=ᶜ fun u =>
        Comp.charge (prim.C * lg P.N ^ prim.C : ℕ) (prim.C * P.prec : ℕ)
          (bsearch (P.sTil z) u P.Wcut (P.W + 1))) := rfl

/-- `A_adj` (`aadj`). -/
example {n : ℕ} (N d : ℕ) (b : Fin n → Fin n → ℤ) :
    prim.aadjC (sc := exact prim.C) N d b =
      Comp.charge (prim.C * lg N ^ prim.C : ℕ) (prim.C * d ^ 3 * lg N : ℕ) (LatDraw.aadj N b) :=
  rfl

/-- The non-skewness test with its reduced basis (`nonSkew`). -/
example (X : DescCtx) (q rq : ℕ) :
    X.nonSkewC prim (sc := exact prim.C) q rq =
      (haveI := Classical.dec (X.C.P.NonSkewed q rq)
      Comp.charge (prim.C * lg X.C.N ^ 3 : ℕ) (prim.C * lg X.C.N : ℕ)
        (decide (X.C.P.NonSkewed q rq), lagrangeGauss ((q : ℤ), 0) ((rq : ℤ), 1))) := rfl

/-- The deterministic part of one box proposal (`boxPoint`). -/
example (X : DescCtx) (E : ℤ) (bd : DescCtx.BoxData) (u₁ u₂ : ℕ) :
    X.boxPtC prim (sc := exact prim.C) E bd u₁ u₂ =
      (let x₁ : ℤ := (u₁ : ℤ) - bd.2.1
      let x₂ : ℤ := (u₂ : ℤ) - bd.2.2
      let a : ℤ := x₁ * bd.1.1.1 + x₂ * bd.1.2.1
      let b : ℤ := x₁ * bd.1.1.2 + x₂ * bd.1.2.2
      Comp.charge (prim.C * lg X.C.N ^ 2 : ℕ) (prim.C * lg X.C.N : ℕ)
        (if 3 * E ≤ 4 * a ∧ a ≤ E ∧ E ≤ 8 * b ∧ 4 * b ≤ E then some (some (a, b))
          else some none)) := rfl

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

/-- `e_{H₀}(p)` (`eH0`). -/
example (X : DescCtx) (p : ℕ) :
    X.eH0C prim (sc := exact prim.C) p =
      Comp.charge (prim.C * lg X.C.N ^ prim.C : ℕ) (prim.C * lg X.C.N ^ prim.C : ℕ)
        (X.C.P.eH0 p) := rfl

/-- `(y*, u₀)` (`tuned`). -/
example (X : DescCtx) (num den : ℤ) (k : ℕ) :
    X.tunedC prim (sc := exact prim.C) num den k =
      Comp.charge (prim.C * lg X.C.N ^ prim.C : ℕ) (prim.C * lg X.C.N ^ prim.C : ℕ)
        (X.C.P.tuned ((num : ℚ) / den) k) := rfl

/-- `w̃_{y,u}(n)` (`wTilde`). -/
example (X : DescCtx) (y u : ℕ) (fl : List (ℕ × ℕ)) :
    X.wtC prim (sc := exact prim.C) y u fl =
      Comp.charge (prim.C * lg X.C.N ^ prim.C : ℕ) (prim.C * lg X.C.N ^ prim.C : ℕ)
        ((wt y u (DescCtx.facVal fl)).num.toNat, (wt y u (DescCtx.facVal fl)).den) := rfl

/-- The primes `p ≤ B` and `F₁(B)`, `F₂(B)` (`factorBase`). -/
example (C : PolyCtx) (c₁ c₂ : C.Vec) :
    PhaseC.enumC prim (sc := exact prim.C) C c₁ c₂ =
      Comp.charge (prim.C * C.d * C.P.B ^ 2 * lg C.N ^ 2 : ℕ) (prim.C * C.d * C.P.B * lg C.N : ℕ)
        (Phase.primesB (P := C.P), PhaseC.fbV C c₁, PhaseC.fbV C c₂) := rfl

/-- Gaussian elimination (`gauss`). -/
example {R D : ℕ} (V : Fin R → Fin D → ZMod 2) :
    PhaseC.gaussC prim (sc := exact prim.C) V =
      Comp.charge (prim.C * R ^ 3 : ℕ) (prim.C * R ^ 2 : ℕ) (Gauss.gaussKernel V) := rfl

/-- `Γ̃(X)` in `ℤ[X]/(f̃_ι)`, the first step of the algorithm of Lemma 5.2 (`gammaTilde`). -/
example (F : FormField) (N M m : ℕ) (ab : Fin m → ℤ × ℤ) :
    prim.sqrtC (sc := exact prim.C) F N M m ab =
      (Comp.charge (prim.C * F.d ^ 3 * FormField.Bbit F.d M N m ^ 2 : ℕ)
        (prim.C * F.d ^ 2 * FormField.Bbit F.d M N m : ℕ) (F.Γlist ab) >>=ᶜ fun Γl =>
      prim.bbitC F.d M N m >>=ᶜ fun B =>
      prim.initC F.flist Γl F.d >>=ᶜ fun o =>
      match o with
      | none => Comp.pure none
      | some s0 =>
        prim.kC B >>=ᶜ fun PK => prim.chainC PK.2 F.flist Γl >>=ᶜ fun tbl =>
        prim.newtonC tbl PK.2 s0 >>=ᶜ fun s => prim.finalC (2 ^ PK.2) B F.flist Γl s.1) := rfl

/-- `Theorem_1_1` at `StatedStepCosts.exact`: the theorem about the algorithm that charges every
stated-cost step exactly its bound. -/
example (hC : ClassicalInputs) :
    (∀ N ≥ 2, (Factor prim (exact prim.C) N).Halts) ∧
    (∀ N ≥ 2, (Factor prim (exact prim.C) N).Meas) ∧
    (∀ N ≥ 2, ∀ ω r, (Factor prim (exact prim.C) N).out ω = some r →
      r = sortedFactorization N) ∧
    (∃ C₁ : ℝ, ∀ N ≥ 2, ∀ ω, ((Factor prim (exact prim.C) N).tapeTime ω : ENNReal) ≤
      ENNReal.ofReal (C₁ * N * Real.logb 2 N ^ 3)) ∧
    LeL13Paper (fun N => (Factor prim (exact prim.C) N).expTapeTime) 105 ∧
    LeL13Paper (fun N =>
      ((Factor prim (exact prim.C) N).worstTapeSpace (Sized.bits N) : ENNReal)) 40 :=
  Theorem_1_1 prim hC (exact prim.C)

end IntegerFactorization
