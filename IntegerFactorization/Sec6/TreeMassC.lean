import IntegerFactorization.Sec6.RootTimeoutC

/-!
# The failure mass of the capped relaxed tree (Lemma 4.6(2), PDF pp. 40–41)

The proof of Lemma 4.6(2) (PDF pp. 40–41) telescopes the failure probability of `DescentTree`
along the relaxed tree (`Sec6/Lemma46Tree.lean`: `nodeBad`, `nodeStep`, `badSum`, `rootBad`,
`rootStep`, `rootSum`). For the capped `DescentTree` (Definition 4.5 with the caps of p. 45) the
same quantities are taken with the capped trial loops: the acceptance probabilities `accC`,
`accRootC` (`Sec6/TrialLoopC.lean`) and the capped loops' `FAIL` probabilities.

* `nodeBadC`, `nodeStepC`, `badSumC`, `rootBadC`, `rootStepC`, `rootSumC`: as in
  `Sec6/Lemma46Tree.lean`, with the capped loops.
* `nodeStepC_le`, `rootStepC_le`: one level of the capped tree weighs at most as much as one
  level of the exact tree, for a nonnegative weight (`accC_le`, `accRootC_le`: the capped loops
  accept each pair at most as often).
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal

namespace DescCtx

variable (X : DescCtx) (prim : Primitives) (fac : ℕ → Comp (List (ℕ × ℕ)))

open Classical in
/-- Probability that node `v` of the capped tree goes bad. -/
noncomputable def nodeBadC (v : TNode) : ℝ :=
  if X.LocGood v then
    ((if Nat.gcd v.q X.C.N = X.C.N ∨ ¬ X.nodeChecks v.ι v.q v.rq v.H then 1 else 0) +
      ((X.trialOutC prim fac v).outProb (· = .fail)).toReal) +
      ∑ w ∈ X.C.P.latBox v.q v.rq, (X.accC prim fac v w).toReal * (if X.Nice v w then 0 else 1)
  else 1

open Classical in
/-- One level of the capped relaxed tree below `v`, weighted by `ψ` on the children. -/
noncomputable def nodeStepC (ψ : TNode → ℝ) (v : TNode) : ℝ :=
  if X.LocGood v then
    ∑ w ∈ X.C.P.latBox v.q v.rq,
      (X.accC prim fac v w).toReal * (if X.Nice v w then ((X.kids v w).map ψ).sum else 0)
  else 0

/-- Weighted failure mass at depth `r` below `v` in the capped tree. -/
noncomputable def badSumC : ℕ → TNode → ℝ
  | 0, v => X.nodeBadC prim fac v
  | r + 1, v => X.nodeStepC prim fac (badSumC r) v

open Classical in
/-- Probability that the root of the capped tree goes bad. -/
noncomputable def rootBadC (q₀ : ℕ) : ℝ :=
  if X.LocGoodRoot q₀ then
    ((if X.C.P.NonSkewed q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀) then 0 else 1) +
      ((X.rootOutC prim fac q₀).outProb (· = .fail)).toReal) +
      ∑ w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀),
        (X.accRootC prim fac q₀ w).toReal * (if X.NiceRoot q₀ w then 0 else 1)
  else 1

open Classical in
/-- One level of the capped relaxed tree below the root, weighted by `ψ` on the children. -/
noncomputable def rootStepC (q₀ : ℕ) (ψ : TNode → ℝ) : ℝ :=
  if X.LocGoodRoot q₀ then
    ∑ w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀),
      (X.accRootC prim fac q₀ w).toReal *
        (if X.NiceRoot q₀ w then ((X.rootKids w).map ψ).sum else 0)
  else 0

/-- Weighted failure mass at depth `r` below the root of the capped tree. -/
noncomputable def rootSumC (q₀ : ℕ) : ℕ → ℝ
  | 0 => X.rootBadC prim fac q₀
  | r + 1 => X.rootStepC prim fac q₀ (X.badSumC prim fac r)

variable {X prim fac}

/-- `(ofReal x).toReal = x` bound: `c ≤ ofReal x`, `0 ≤ x` give `c.toReal ≤ x`. -/
theorem toReal_le_of_le_ofReal {c : ℝ≥0∞} {x : ℝ} (hx : 0 ≤ x) (h : c ≤ ENNReal.ofReal x) :
    c.toReal ≤ x :=
  (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
    ENNReal.ofReal_ne_top |>.2 h).trans (ENNReal.toReal_ofReal hx).le

/-- **One level of the capped tree below a node weighs at most one level of the exact tree**
(`ψ ≥ 0`; at a locally good node `q` is prime, the ancestor values are positive and
`Λ_{q,r_q} ∩ B_q ≠ ∅`). -/
theorem nodeStepC_le (hfac : FacSpec fac X.C.N) (hfacOk : ∀ m, (fac m).Ok) (hT : 1 ≤ X.C.P.Tel)
    (hN : 1 < X.C.P.N) (hsN : (X.C.P.sqrtHalf : ℤ) < X.C.N) {ψ : TNode → ℝ}
    (hψ : ∀ k, 0 ≤ ψ k) (v : TNode)
    (hv : X.LocGood v → v.q.Prime ∧ (∀ e ∈ v.H, 0 < e.2.1 ∧ 0 < e.2.2) ∧
      (X.C.P.latBox v.q v.rq).Nonempty) :
    X.nodeStepC prim fac ψ v ≤ X.nodeStep ψ v := by
  classical
  unfold nodeStepC nodeStep
  split_ifs with hLG
  · obtain ⟨hq, hH, hne⟩ := hv hLG
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ ?_
    · exact toReal_le_of_le_ofReal (X.acc_nonneg v w)
        (accC_le hfac hfacOk hT hN hsN v hq hH hne w)
    · split_ifs
      · exact List.sum_nonneg fun x hx => by
          obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx; exact hψ k
      · exact le_rfl
  · exact le_rfl

/-- **One level of the capped tree below the root weighs at most one level of the exact tree**
(`ψ ≥ 0`; `q₀` prime, `q₀ ∤ g₁`, and `Λ_{q₀,r^{rat}} ∩ B_{q₀} ≠ ∅` on a locally good root). -/
theorem rootStepC_le (hfac : FacSpec fac X.C.N) (hfacOk : ∀ m, (fac m).Ok) (hT : 1 ≤ X.C.P.Tel)
    (hsN : (X.C.P.sqrtHalf : ℤ) < X.C.N) {ψ : TNode → ℝ} (hψ : ∀ k, 0 ≤ ψ k) (q₀ : ℕ)
    (hq : q₀.Prime) (hg : ¬ q₀ ∣ X.C.g₁)
    (hne : X.LocGoodRoot q₀ → (X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)).Nonempty) :
    X.rootStepC prim fac q₀ ψ ≤ X.rootStep q₀ ψ := by
  classical
  unfold rootStepC rootStep
  split_ifs with hLG
  · refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ ?_
    · exact toReal_le_of_le_ofReal
        (Dist.prob_nonneg (valid_trialLoop _ (X.valid_rootTrial q₀)).1 _)
        (accRootC_le hfac hfacOk hT hsN hq hg (hne hLG) w)
    · split_ifs
      · exact List.sum_nonneg fun x hx => by
          obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx; exact hψ k
      · exact le_rfl
  · exact le_rfl

end DescCtx

end IntegerFactorization
