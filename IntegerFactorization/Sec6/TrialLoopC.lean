module

public import IntegerFactorization.Sec6.RootTrialC

@[expose] public section

/-!
# The capped trial loops against the exact loops (Lemma 4.6(2), PDF p. 40)

The proof of Lemma 4.6(2) (PDF p. 40) bounds the probability that a node accepts a given pair:
"conditioned on no timeout, each `a ∈ A_alg` is chosen with probability `X_a/Z̃_alg`" and, on a
locally good node, "`Pr[a] ≤ 2X_a/μ_node`". For the capped `AlgNode` (Definition 4.5(2), PDF
pp. 38–39; "Repeat up to `T_try(q)` independent trials") these are read off the exact loop:
the capped loop accepts a given pair with at most the exact loop's probability.

* `lgBD q r`: the sampler's data that `algNodeC` / `descentTreeC` compute from `(q, r_q)`: the
  reduced basis `(v₁, v₂)` returned with the non-skewness test (`nonSkewC`, Proposition 2.3(1)
  applied to `(q, 0), (r_q, 1)`, PDF p. 25) and `K_i = ⌊2E_q/‖v_i‖₂⌋` (`boxSetupC`).
* `trialOutC v`, `accC v w`: the capped trial loop at a node `v` and the probability that it
  accepts `a = w`; `accC_le`: `accC v w ≤ acc v w`.
* `rootOutC q₀`, `accRootC q₀ w`: the same at the root, with `n_rat = (a₀g₁ − b₀g₀)/q₀`;
  `accRootC_le`: `accRootC q₀ w ≤ accRoot q₀ w`.
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace DescCtx

variable (X : DescCtx) (prim : Primitives) (fac : ℕ → Comp (List (ℕ × ℕ)))

/-- The sampler's data computed from `(q, r_q)`: the Lagrange–Gauss reduced basis of
`(q, 0), (r_q, 1)` and `K_i = ⌊2E_q/‖v_i‖₂⌋`. -/
noncomputable def lgBD (q rq : ℕ) : BoxData :=
  (lagrangeGauss ((q : ℤ), 0) ((rq : ℤ), 1),
    (kVal (X.C.P.Efun q) (lagrangeGauss ((q : ℤ), 0) ((rq : ℤ), 1)).1,
      kVal (X.C.P.Efun q) (lagrangeGauss ((q : ℤ), 0) ((rq : ℤ), 1)).2))

/-- `boxSetupC` on the basis returned by `nonSkewC` computes `lgBD`. -/
theorem out_boxSetupC_lg (q rq : ℕ) (ω : ℕ → Bool) :
    (boxSetupC prim (lagrangeGauss ((q : ℤ), 0) ((rq : ℤ), 1)) (X.C.P.Efun q)).out ω =
      some (X.lgBD q rq) :=
  out_boxSetupC prim _ _ ω

/-- The capped trial loop of `AlgNode` at `v` (Definition 4.5(2)): `T_try(q)` capped trials in
bucket `j(q)`. -/
noncomputable def trialOutC [StatedStepCosts prim.C] (v : TNode) : Comp (DOut NodeAccTuple) :=
  Comp.trialLoopC (X.nodeTrialC prim fac X.C.P.sqrtHalf v.ι (X.C.P.bucket v.q) v.q
    (X.C.P.Efun v.q) (X.lgBD v.q v.rq) v.H) (X.C.P.Ttry v.q 2)

/-- `Pr[the capped AlgNode(v) accepts a]`. -/
noncomputable def accC [StatedStepCosts prim.C] (v : TNode) (w : ℤ × ℤ) : ℝ≥0∞ :=
  (X.trialOutC prim fac v).outProb (DOut.IsOk (fun a : NodeAccTuple => a.1.1) w)

/-- The capped trial loop of the root step (Definition 4.5(1)): `T_try(q₀)` capped trials. -/
noncomputable def rootOutC [StatedStepCosts prim.C] (q₀ : ℕ) : Comp (DOut RootAccTuple) :=
  Comp.trialLoopC (X.rootTrialC prim fac X.C.P.sqrtHalf q₀ (X.C.P.Efun q₀)
    (X.lgBD q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀))) (X.C.P.Ttry q₀ 2.75)

/-- `Pr[the capped root step accepts a₀]` (with `n_rat = (a₀g₁ − b₀g₀)/q₀`). -/
noncomputable def accRootC [StatedStepCosts prim.C] (q₀ : ℕ) (w : ℤ × ℤ) : ℝ≥0∞ :=
  (X.rootOutC prim fac q₀).outProb (DOut.IsOk (fun a : RootAccTuple => (a.1.1, a.1.2))
    (w, Params.zab X.C.g₀ X.C.g₁ q₀ w))

variable {X prim fac}

/-- **The capped `AlgNode` accepts `a` at most as often as the exact one.** -/
theorem accC_le [StatedStepCosts prim.C] (hP : X.C.P.Spec) (hL : LargeN X.C.P.N)
    (hfac : FacSpec fac X.C.N) (hfacOk : ∀ m, (fac m).Ok)
    (hT : 1 ≤ X.C.P.Tel)
    (hN : 1 < X.C.P.N) (hsN : (X.C.P.sqrtHalf : ℤ) < X.C.N) (v : TNode) (hq : v.q.Prime)
    (hqN : v.q ≤ X.C.N) (hH : ∀ e ∈ v.H, 0 < e.2.1 ∧ 0 < e.2.2)
    (hne : (X.C.P.latBox v.q v.rq).Nonempty)
    (w : ℤ × ℤ) : X.accC prim fac v w ≤ ENNReal.ofReal (X.acc v w) :=
  TrialLE.trialLoopC_ok_le
    (X.nodeTrialC_trialLE (prim := prim) hP hL hfac hfacOk hT hN hsN v.ι (X.C.P.bucket v.q) hq hqN
      v.H hH
      (lemma_3_6_2.2.1 v.q v.rq hq.pos).1 hne)
    (X.valid_nodeTrial _ _ _ _ _) w _

/-- **The capped root step accepts `a₀` at most as often as the exact one.** -/
theorem accRootC_le [StatedStepCosts prim.C] (hP : X.C.P.Spec) (hL : LargeN X.C.P.N)
    (hfac : FacSpec fac X.C.N) (hfacOk : ∀ m, (fac m).Ok)
    (hT : 1 ≤ X.C.P.Tel)
    (hsN : (X.C.P.sqrtHalf : ℤ) < X.C.N) {q₀ : ℕ} (hq : q₀.Prime) (hg : ¬ q₀ ∣ X.C.g₁)
    (hne : (X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)).Nonempty) (w : ℤ × ℤ) :
    X.accRootC prim fac q₀ w ≤ ENNReal.ofReal (X.accRoot q₀ w) := by
  classical
  refine (TrialLE.trialLoopC_ok_le
    (X.rootTrialC_trialLE (prim := prim) hP hL hfac hfacOk hT hsN hq hg
      (lemma_3_6_2.2.1 q₀ _ hq.pos).1 hne)
    (X.valid_rootTrial q₀) (w, Params.zab X.C.g₀ X.C.g₁ q₀ w) _).trans
    (ENNReal.ofReal_le_ofReal ?_)
  unfold accRoot rootOut Dist.prob
  exact Dist.expect_mono (valid_trialLoop _ (X.valid_rootTrial q₀)).1 fun o _ => by
    by_cases h : o = .ok (w, Params.zab X.C.g₀ X.C.g₁ q₀ w)
    · rw [if_pos h, if_pos ⟨_, h⟩]
    · rw [if_neg h]; split_ifs <;> norm_num

end DescCtx

end IntegerFactorization
