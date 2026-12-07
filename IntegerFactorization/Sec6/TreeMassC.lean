module

public import IntegerFactorization.Sec6.RootTimeoutC

@[expose] public section

/-!
# The failure mass of the capped relaxed tree (Lemma 4.6(2), PDF pp. 40–41)

The proof of Lemma 4.6(2) (PDF pp. 40–41) telescopes the failure probability of `DescentTree` along
the relaxed tree (`Sec6/Lemma46Tree.lean`: `nodeBad`, `nodeStep`, `rootBad`, `rootStep`). For the
capped `DescentTree` (Definition 4.5 with the caps of p. 45) the same quantities are taken with the
capped trial loops: the acceptance probabilities `accC`, `accRootC` (`Sec6/TrialLoopC.lean`) and the
capped loops' `FAIL` probabilities.

* `nodeBadC`, `nodeStepC`, `rootBadC`, `rootStepC`: as in `Sec6/Lemma46Tree.lean`, with the
  capped loops; `badSumC`, `rootSumC`: their iterates down the tree.
* `nodeStepC_le`, `rootStepC_le`: one level of the capped tree weighs at most as much as one
  level of the relaxed tree (`nodeStep`, `rootStep`, Sec6/Lemma46Tree.lean), for a nonnegative
  weight (`accC_le`, `accRootC_le`: the capped loops accept each pair at most as often).
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal

namespace DescCtx

variable (X : DescCtx) (prim : Primitives) (fac : ℕ → Comp (List (ℕ × ℕ)))

open Classical in
/-- Probability that node `v` of the capped tree goes bad. -/
noncomputable def nodeBadC [StatedStepCosts prim.C] (v : TNode) : ℝ :=
  if X.LocGood v then
    ((if Nat.gcd v.q X.C.N = X.C.N ∨ ¬ X.nodeChecks v.ι v.q v.rq v.H then 1 else 0) +
      ((X.trialOutC prim fac v).outProb (· = .fail)).toReal) +
      ∑ w ∈ X.C.P.latBox v.q v.rq, (X.accC prim fac v w).toReal * (if X.Nice v w then 0 else 1)
  else 1

open Classical in
/-- One level of the capped relaxed tree below `v`, weighted by `ψ` on the children. -/
noncomputable def nodeStepC [StatedStepCosts prim.C] (ψ : TNode → ℝ) (v : TNode) : ℝ :=
  if X.LocGood v then
    ∑ w ∈ X.C.P.latBox v.q v.rq,
      (X.accC prim fac v w).toReal * (if X.Nice v w then ((X.kids v w).map ψ).sum else 0)
  else 0

/-- Weighted failure mass at depth `r` below `v` in the capped tree. -/
noncomputable def badSumC [StatedStepCosts prim.C] : ℕ → TNode → ℝ
  | 0, v => X.nodeBadC prim fac v
  | r + 1, v => X.nodeStepC prim fac (badSumC r) v

open Classical in
/-- Probability that the root of the capped tree goes bad. -/
noncomputable def rootBadC [StatedStepCosts prim.C] (q₀ : ℕ) : ℝ :=
  if X.LocGoodRoot q₀ then
    ((if X.C.P.NonSkewed q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀) then 0 else 1) +
      ((X.rootOutC prim fac q₀).outProb (· = .fail)).toReal) +
      ∑ w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀),
        (X.accRootC prim fac q₀ w).toReal * (if X.NiceRoot q₀ w then 0 else 1)
  else 1

open Classical in
/-- One level of the capped relaxed tree below the root, weighted by `ψ` on the children. -/
noncomputable def rootStepC [StatedStepCosts prim.C] (q₀ : ℕ) (ψ : TNode → ℝ) : ℝ :=
  if X.LocGoodRoot q₀ then
    ∑ w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀),
      (X.accRootC prim fac q₀ w).toReal *
        (if X.NiceRoot q₀ w then ((X.rootKids w).map ψ).sum else 0)
  else 0

/-- Weighted failure mass at depth `r` below the root of the capped tree. -/
noncomputable def rootSumC [StatedStepCosts prim.C] (q₀ : ℕ) : ℕ → ℝ
  | 0 => X.rootBadC prim fac q₀
  | r + 1 => X.rootStepC prim fac q₀ (X.badSumC prim fac r)

variable {X prim fac}

/-- `(ofReal x).toReal = x` bound: `c ≤ ofReal x`, `0 ≤ x` give `c.toReal ≤ x`. -/
theorem toReal_le_of_le_ofReal {c : ℝ≥0∞} {x : ℝ} (hx : 0 ≤ x) (h : c ≤ ENNReal.ofReal x) :
    c.toReal ≤ x :=
  (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
    ENNReal.ofReal_ne_top |>.2 h).trans (ENNReal.toReal_ofReal hx).le

/-- **One level of the capped tree below a node weighs at most one level of the relaxed tree**
(`ψ ≥ 0`; at a locally good node `q` is prime and the ancestor values are positive). -/
theorem nodeStepC_le [StatedStepCosts prim.C] (hP : X.C.P.Spec) (hL : LargeN X.C.P.N)
    (hfac : FacSpec fac X.C.N) (hfacOk : ∀ m, (fac m).Ok)
    (hT : 1 ≤ X.C.P.Tel)
    (hN : 1 < X.C.P.N) (hsN : (X.C.P.sqrtHalf : ℤ) < X.C.N) {ψ : TNode → ℝ}
    (hψ : ∀ k, 0 ≤ ψ k) (v : TNode)
    (hv : X.LocGood v → v.q.Prime ∧ v.q ≤ X.C.N ∧ (∀ e ∈ v.H, 0 < e.2.1 ∧ 0 < e.2.2)) :
    X.nodeStepC prim fac ψ v ≤ X.nodeStep ψ v := by
  classical
  unfold nodeStepC nodeStep
  split_ifs with hLG
  · obtain ⟨hq, hqN, hH⟩ := hv hLG
    refine Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_right ?_ ?_
    · exact toReal_le_of_le_ofReal (X.acc_nonneg v w)
        (accC_le hP hL hfac hfacOk hT hN hsN v hq hqN hH ⟨w, hw⟩ w)
    · split_ifs
      · exact List.sum_nonneg fun x hx => by
          obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx; exact hψ k
      · exact le_rfl
  · exact le_rfl

/-- **One level of the capped tree below the root weighs at most one level of the relaxed tree**
(`ψ ≥ 0`; `q₀` prime, `q₀ ∤ g₁`). -/
theorem rootStepC_le [StatedStepCosts prim.C] (hP : X.C.P.Spec) (hL : LargeN X.C.P.N)
    (hfac : FacSpec fac X.C.N) (hfacOk : ∀ m, (fac m).Ok)
    (hT : 1 ≤ X.C.P.Tel)
    (hsN : (X.C.P.sqrtHalf : ℤ) < X.C.N) {ψ : TNode → ℝ} (hψ : ∀ k, 0 ≤ ψ k) (q₀ : ℕ)
    (hq : q₀.Prime) (hg : ¬ q₀ ∣ X.C.g₁) :
    X.rootStepC prim fac q₀ ψ ≤ X.rootStep q₀ ψ := by
  classical
  unfold rootStepC rootStep
  split_ifs with hLG
  · refine Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_right ?_ ?_
    · exact toReal_le_of_le_ofReal
        (Dist.prob_nonneg (valid_trialLoop _ (X.valid_rootTrial q₀)).1 _)
        (accRootC_le hP hL hfac hfacOk hT hsN hq hg ⟨w, hw⟩ w)
    · split_ifs
      · exact List.sum_nonneg fun x hx => by
          obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx; exact hψ k
      · exact le_rfl
  · exact le_rfl

/-! ### Nonnegativity -/

variable (X prim fac) in
theorem nodeBadC_nonneg [StatedStepCosts prim.C] (v : TNode) : 0 ≤ X.nodeBadC prim fac v := by
  classical
  unfold nodeBadC
  by_cases h : X.LocGood v
  · rw [if_pos h]
    refine add_nonneg (add_nonneg ?_ ENNReal.toReal_nonneg) ?_
    · by_cases h' : Nat.gcd v.q X.C.N = X.C.N ∨ ¬ X.nodeChecks v.ι v.q v.rq v.H
      · rw [if_pos h']; norm_num
      · rw [if_neg h']
    · refine Finset.sum_nonneg fun w _ => mul_nonneg ENNReal.toReal_nonneg ?_
      by_cases h' : X.Nice v w
      · rw [if_pos h']
      · rw [if_neg h']; norm_num
  · rw [if_neg h]; norm_num

variable (X prim fac) in
theorem nodeStepC_nonneg [StatedStepCosts prim.C] {ψ : TNode → ℝ} (hψ : ∀ k, 0 ≤ ψ k) (v : TNode) :
    0 ≤ X.nodeStepC prim fac ψ v := by
  classical
  unfold nodeStepC
  by_cases h : X.LocGood v
  · rw [if_pos h]
    refine Finset.sum_nonneg fun w _ => mul_nonneg ENNReal.toReal_nonneg ?_
    by_cases h' : X.Nice v w
    · rw [if_pos h']; exact DescCtx.list_sum_map_nonneg hψ _
    · rw [if_neg h']
  · rw [if_neg h]

variable (X prim fac) in
theorem badSumC_nonneg [StatedStepCosts prim.C] : ∀ r v, 0 ≤ X.badSumC prim fac r v
  | 0, v => X.nodeBadC_nonneg prim fac v
  | r + 1, v => X.nodeStepC_nonneg prim fac (badSumC_nonneg r) v

variable (X prim fac) in
theorem rootBadC_nonneg [StatedStepCosts prim.C] (q₀ : ℕ) : 0 ≤ X.rootBadC prim fac q₀ := by
  classical
  unfold rootBadC
  by_cases h : X.LocGoodRoot q₀
  · rw [if_pos h]
    refine add_nonneg (add_nonneg ?_ ENNReal.toReal_nonneg) ?_
    · by_cases h' : X.C.P.NonSkewed q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)
      · rw [if_pos h']
      · rw [if_neg h']; norm_num
    · refine Finset.sum_nonneg fun w _ => mul_nonneg ENNReal.toReal_nonneg ?_
      by_cases h' : X.NiceRoot q₀ w
      · rw [if_pos h']
      · rw [if_neg h']; norm_num
  · rw [if_neg h]; norm_num

variable (X prim fac) in
theorem rootStepC_nonneg [StatedStepCosts prim.C] (q₀ : ℕ) {ψ : TNode → ℝ} (hψ : ∀ k, 0 ≤ ψ k) :
    0 ≤ X.rootStepC prim fac q₀ ψ := by
  classical
  unfold rootStepC
  by_cases h : X.LocGoodRoot q₀
  · rw [if_pos h]
    refine Finset.sum_nonneg fun w _ => mul_nonneg ENNReal.toReal_nonneg ?_
    by_cases h' : X.NiceRoot q₀ w
    · rw [if_pos h']; exact DescCtx.list_sum_map_nonneg hψ _
    · rw [if_neg h']
  · rw [if_neg h]

variable (X prim fac) in
theorem rootSumC_nonneg [StatedStepCosts prim.C] (q₀ : ℕ) : ∀ r, 0 ≤ X.rootSumC prim fac q₀ r
  | 0 => X.rootBadC_nonneg prim fac q₀
  | r + 1 => X.rootStepC_nonneg prim fac q₀ (X.badSumC_nonneg prim fac r)

/-! ### Pointwise bounds for the bad node and the bad root (PDF p. 40) -/

open Classical in
/-- **Pointwise bound for the bad node of the capped tree** (as `nodeBad_pt`, PDF p. 40):
`1_{B̃²_core} nodeBadC ≤ 1_{Z̃_clean < μ/2} + T + (2/μ)|A_alg \ A_clean| +
(2/μ) ∑_{a ∈ A_clean} 1_{E_sk(a)} X_a`, with `T` a bound on the capped loop's `FAIL` ("Exhausting
`T_try(q)` trials or hitting any internal proposal/coin cap has probability at most
`e^{−4(ln N)²}`", p. 40) and the capped loop accepting each `a` at most as often as the exact
trial loop. -/
theorem nodeBadC_pt [StatedStepCosts prim.C] (v : TNode) {T : ℝ} (hT0 : 0 ≤ T)
    (hμ : 0 < X.C.μnode (X.nd v))
    (hentry : ¬ (Nat.gcd v.q X.C.N = X.C.N ∨ ¬ X.nodeChecks v.ι v.q v.rq v.H))
    (hT : X.LocGood v → ((X.trialOutC prim fac v).outProb (· = .fail)).toReal ≤ T)
    (hle : X.LocGood v → ∀ w ∈ X.C.P.latBox v.q v.rq, (X.accC prim fac v w).toReal ≤ X.acc v w)
    (hzero : ∀ w ∉ X.C.P.Aalg X.C.g₀ X.C.g₁ (X.nd v).anc, X.acc v w = 0)
    (hgen : X.LocGood v → ∀ w ∈ X.C.P.latBox v.q v.rq, X.acc v w ≤ 2 / X.C.μnode (X.nd v))
    (hacc : X.LocGood v → ∀ w ∈ X.aclean v,
      X.acc v w ≤ 2 * X.C.Xa (X.nd v) w (X.vec v.ι) (X.vec v.ι.other) / X.C.μnode (X.nd v)) :
    X.C.core X.c₁ X.c₂ * X.nodeBadC prim fac v ≤
      ((if X.C.Zclean (X.nd v) (X.aclean v) (X.vec v.ι) (X.vec v.ι.other) <
          X.C.μnode (X.nd v) / 2 then 1 else 0) + T) +
        (2 / X.C.μnode (X.nd v) *
            ((X.C.P.Aalg X.C.g₀ X.C.g₁ (X.nd v).anc \ X.aclean v).card : ℝ) +
          2 / X.C.μnode (X.nd v) * ∑ w ∈ X.aclean v,
            if X.C.Esk (X.nd v) w (X.vec v.ι) (X.vec v.ι.other)
            then X.C.Xa (X.nd v) w (X.vec v.ι) (X.vec v.ι.other) else 0) := by
  have hef0 : 0 ≤ (X.trialOut v).prob (fun o => o = .fail) :=
    Dist.prob_nonneg (valid_trialLoop _ (X.valid_nodeTrial _ _ _ _ _)).1 _
  have h := X.nodeBad_pt v hef0 hμ hentry (fun _ => le_rfl) hzero hgen hacc
  have hR0 : 0 ≤ 2 / X.C.μnode (X.nd v) *
      ((X.C.P.Aalg X.C.g₀ X.C.g₁ (X.nd v).anc \ X.aclean v).card : ℝ) +
        2 / X.C.μnode (X.nd v) * ∑ w ∈ X.aclean v,
          (if X.C.Esk (X.nd v) w (X.vec v.ι) (X.vec v.ι.other)
          then X.C.Xa (X.nd v) w (X.vec v.ι) (X.vec v.ι.other) else 0) := by
    refine add_nonneg (mul_nonneg (by positivity) (by positivity))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => ?_))
    split_ifs
    · exact X.C.Xa_nonneg _ _ _ _
    · exact le_rfl
  by_cases hLG : X.LocGood v
  · have hle' : X.nodeBadC prim fac v ≤ X.nodeBad v - (X.trialOut v).prob (fun o => o = .fail) +
        ((X.trialOutC prim fac v).outProb (· = .fail)).toReal := by
      unfold nodeBadC nodeBad
      rw [if_pos hLG, if_pos hLG]
      have : ∑ w ∈ X.C.P.latBox v.q v.rq,
          (X.accC prim fac v w).toReal * (if X.Nice v w then 0 else 1) ≤
          ∑ w ∈ X.C.P.latBox v.q v.rq, X.acc v w * (if X.Nice v w then 0 else 1) :=
        Finset.sum_le_sum fun w hw =>
          mul_le_mul_of_nonneg_right (hle hLG w hw) (by split_ifs <;> norm_num)
      linarith
    have hTc := hT hLG
    have hI : (0 : ℝ) ≤ if X.C.Zclean (X.nd v) (X.aclean v) (X.vec v.ι) (X.vec v.ι.other) <
        X.C.μnode (X.nd v) / 2 then 1 else 0 := by split_ifs <;> norm_num
    have hcore : X.C.core X.c₁ X.c₂ = 0 ∨ X.C.core X.c₁ X.c₂ = 1 := by
      unfold PolyCtx.core; split_ifs <;> simp
    rcases hcore with hc | hc <;> rw [hc] at h ⊢
    · rw [zero_mul]; linarith
    · rw [one_mul] at h ⊢; linarith
  · have hI : X.C.Zclean (X.nd v) (X.aclean v) (X.vec v.ι) (X.vec v.ι.other) <
        X.C.μnode (X.nd v) / 2 := not_le.1 hLG
    have h1 : X.nodeBadC prim fac v = 1 := by unfold nodeBadC; rw [if_neg hLG]
    rw [h1, if_pos hI]
    have hc1 : X.C.core X.c₁ X.c₂ ≤ 1 := by unfold PolyCtx.core; split_ifs <;> norm_num
    linarith

end DescCtx

open Classical in
/-- **Pointwise bound for the bad root of the capped tree** (as `rootBad_pt`, PDF p. 40). -/
theorem DescCtx.rootBadC_pt {C : PolyCtx} {prim : Primitives} [StatedStepCosts prim.C]
    {fac : ℕ → Comp (List (ℕ × ℕ))}
    {q₀ : ℕ} {c c' : C.Vec} (hc' : c' ∈ C.Bt) {T : ℝ}
    (hμ : 0 < C.μroot q₀) (hT0 : 0 ≤ T) (hns : C.P.NonSkewed q₀ (Params.rrat C.g₀ C.g₁ q₀))
    (hT : (DescCtx.mk C c c').LocGoodRoot q₀ →
      (((DescCtx.mk C c c').rootOutC prim fac q₀).outProb (· = .fail)).toReal ≤ T)
    (hle : (DescCtx.mk C c c').LocGoodRoot q₀ →
      ∀ w ∈ C.P.latBox q₀ (Params.rrat C.g₀ C.g₁ q₀),
        ((DescCtx.mk C c c').accRootC prim fac q₀ w).toReal ≤ (DescCtx.mk C c c').accRoot q₀ w)
    (hacc : (DescCtx.mk C c c').LocGoodRoot q₀ → ∀ w ∈ C.P.Rq0 C.g₀ C.g₁ q₀,
      (DescCtx.mk C c c').accRoot q₀ w ≤ 2 * C.X0a w c / C.μroot q₀)
    (hzero : ∀ w ∉ C.P.Rq0 C.g₀ C.g₁ q₀, (DescCtx.mk C c c').accRoot q₀ w = 0) :
    C.core c c' * (DescCtx.mk C c c').rootBadC prim fac q₀ ≤
      ((if C.Zroot q₀ c < C.μroot q₀ / 2 then 1 else 0) + T) +
        ∑ w ∈ C.P.Rq0 C.g₀ C.g₁ q₀, (2 / C.μroot q₀ * (if C.Esk0 w c then C.X0a w c else 0) +
          2 / C.μroot q₀ * (C.X0a w c * C.crossInd w c c')) := by
  set X := DescCtx.mk C c c' with hX
  have hef0 : 0 ≤ (X.rootOut q₀).prob (fun o => o = .fail) :=
    Dist.prob_nonneg (valid_trialLoop _ (X.valid_rootTrial q₀)).1 _
  have h := DescCtx.rootBad_pt hc' hμ hef0 hns (fun _ => le_rfl) hacc hzero
  have hX0 : ∀ w, 0 ≤ C.X0a w c := fun w => Rat.cast_nonneg.2 (wt_nonneg _ _ _)
  have hR0 : 0 ≤ ∑ w ∈ C.P.Rq0 C.g₀ C.g₁ q₀,
      (2 / C.μroot q₀ * (if C.Esk0 w c then C.X0a w c else 0) +
        2 / C.μroot q₀ * (C.X0a w c * C.crossInd w c c')) :=
    Finset.sum_nonneg fun w _ =>
      add_nonneg (mul_nonneg (by positivity) (by split_ifs; exacts [hX0 w, le_rfl]))
        (mul_nonneg (by positivity) (mul_nonneg (hX0 w) (C.crossInd_nonneg w c c')))
  by_cases hLG : X.LocGoodRoot q₀
  · have hle' : X.rootBadC prim fac q₀ ≤
        X.rootBad q₀ - (X.rootOut q₀).prob (fun o => o = .fail) +
          ((X.rootOutC prim fac q₀).outProb (· = .fail)).toReal := by
      unfold DescCtx.rootBadC DescCtx.rootBad
      rw [if_pos hLG, if_pos hLG]
      have : ∑ w ∈ C.P.latBox q₀ (Params.rrat C.g₀ C.g₁ q₀),
          (X.accRootC prim fac q₀ w).toReal * (if X.NiceRoot q₀ w then 0 else 1) ≤
          ∑ w ∈ C.P.latBox q₀ (Params.rrat C.g₀ C.g₁ q₀),
            X.accRoot q₀ w * (if X.NiceRoot q₀ w then 0 else 1) :=
        Finset.sum_le_sum fun w hw =>
          mul_le_mul_of_nonneg_right (hle hLG w hw) (by split_ifs <;> norm_num)
      linarith
    have hTc := hT hLG
    have hI : (0 : ℝ) ≤ if C.Zroot q₀ c < C.μroot q₀ / 2 then 1 else 0 := by
      split_ifs <;> norm_num
    have hcore : C.core c c' = 0 ∨ C.core c c' = 1 := by
      unfold PolyCtx.core; split_ifs <;> simp
    rcases hcore with hc | hc <;> rw [hc] at h ⊢
    · rw [zero_mul]; linarith
    · rw [one_mul] at h ⊢; linarith
  · have hI : C.Zroot q₀ c < C.μroot q₀ / 2 := not_le.1 hLG
    have h1 : X.rootBadC prim fac q₀ = 1 := by unfold DescCtx.rootBadC; rw [if_neg hLG]
    rw [h1, if_pos hI]
    have hc1 : C.core c c' ≤ 1 := by unfold PolyCtx.core; split_ifs <;> norm_num
    linarith

end IntegerFactorization
