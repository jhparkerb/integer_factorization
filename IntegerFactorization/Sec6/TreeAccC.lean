module

public import IntegerFactorization.Sec6.AEOutC
public import IntegerFactorization.Sec6.TreeLocalC
public import IntegerFactorization.Sec6.Step3
public import IntegerFactorization.Sec6.TunedValue

@[expose] public section

/-!
# What an accepted trial of the capped `DescentTree` carries, almost surely (Definition 4.5)

Definition 4.5 (PDF pp. 38–39): a trial of `AlgNode(ι, q, r_q; H)` "accept[s] `a` with
probability `p_acc = w̃_{y_{1,a},u_{1,a}}(C_ι) · w̃_{y_{2,a},u_{2,a}}(C_{ι′})`", and a root trial
"with probability `w̃_{y_a,u_a}(n_alg)`" after checking `w̃_{y_r,u_r}(n_rat) > 0`. An accepted
coin therefore has `p_acc > 0` (`Primitives.allOut_drawB`), which with Lemma 3.5(1)
(`smooth_of_wt`) gives the smoothness of `C_ι`, `C_{ι′}`, `n_alg`. Here, for the capped trials
`nodeTrialC`, `rootTrialC` (`Sec6/DescentTreeComp.lean`):

* `aeOut_nodeTrialC_ae`: an accepted payload `a` satisfies `NodeAcc` (the acceptance data
  of `Sec6/TreeBal.lean`: `a ∈ Λ_{q,r_q} ∩ B_q`, `gcd(a, b) = 1`, `q ∣ f_ι(a)`, the ranges, the
  tuned `y ≥ 2¹⁰⁰`, both weights `> 0`), `NodeG` (`gcd(a g₁ − b g₀, N) = 1`, the gate) and
  `NodeAccInv` (the recorded values), almost surely;
* `aeOut_rootTrialC_ae`: an accepted root payload satisfies
  `n_rat = (a₀g₁ − b₀g₀)/q₀ > 0`, `B`-smooth and `NodeG`, `RootAcc2` (the root data)
  and `RootAccInv`, almost surely.
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp
open Phase

namespace Comp

variable {α β : Type}

theorem aeOut_detOk [Sized α] {c : Comp α} {v : α} (hc : c.Ok) (hv : ∀ ω, c.out ω = some v)
    {f : α → Comp β} {P : β → Prop} (h : (f v).AEOut P) : (c >>=ᶜ f).AEOut P :=
  aeOut_det_bind hc.1 hv h

theorem aeOut_anyOk [Sized α] {c : Comp α} (hc : c.Ok) {f : α → Comp β}
    {P : β → Prop} (h : ∀ x, (f x).AEOut P) : (c >>=ᶜ f).AEOut P :=
  aeOut_bind_any hc.1 h

end Comp

/-- A positive numerator of a reduced fraction's `toNat` means a positive fraction. -/
theorem rat_pos_of_num_toNat {x : ℚ} (h : 0 < x.num.toNat) : 0 < x := by
  have : 0 < x.num := by omega
  exact Rat.num_pos.1 this

/-- The accepted coin's numerator `num(w̃₁) num(w̃₂)` is positive only if both weights are. -/
theorem pos_pair_of_toNat {x y : ℚ}
    (h : 0 < (((x.num.toNat : ℕ) : ℤ) * ((y.num.toNat : ℕ) : ℤ)).toNat) :
    0 < x ∧ 0 < y := by
  have h' : 0 < ((x.num.toNat : ℕ) : ℤ) * ((y.num.toNat : ℕ) : ℤ) := by omega
  have hx : 0 < x.num.toNat := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0] at h'
    simp at h'
  have hy : 0 < y.num.toNat := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0] at h'
    simp at h'
  exact ⟨rat_pos_of_num_toNat hx, rat_pos_of_num_toNat hy⟩

namespace DescCtx

variable (X : DescCtx) (prim : Primitives) {fac : ℕ → Comp (List (ℕ × ℕ))}

/-- The almost-sure part of a node trial's acceptance: the gate `gcd(a g₁ − b g₀, N) = 1`, the
tuned smoothness bounds `y ≥ 2¹⁰⁰` and both weights `> 0` (the accepted coin). -/
def NodeAE (ι : Side) (j q : ℕ) (a : NodeAccTuple) : Prop :=
  X.NodeG a.1.1 ∧ 2 ^ 100 ≤ (X.tunedNode j q a.1.1).1.2 ∧ 2 ^ 100 ≤ (X.tunedNode j q a.1.1).2.2 ∧
    0 < wt (X.tunedNode j q a.1.1).1.2 (X.tunedNode j q a.1.1).1.1 (X.fs ι a.1.1 / q) ∧
    0 < wt (X.tunedNode j q a.1.1).2.2 (X.tunedNode j q a.1.1).2.1 (X.fs ι.other a.1.1)

theorem ok_ancAllC [StatedStepCosts prim.C] (hfacOk : ∀ m, (fac m).Ok) (s : ℤ) (q : ℕ) (E : ℤ)
    (H : List HEntry)
    (w : ℤ × ℤ) : (Comp.allC (X.ancCheckC prim fac s q E H w) H).Ok :=
  Comp.ok_allC (fun _ => X.ok_ancCheckC prim hfacOk _ _ _ _ _ _) _

open Classical in
/-- **An accepted node trial carries `NodeAE`, almost surely.** -/
theorem aeOut_nodeTrialC_ae [StatedStepCosts prim.C] (hfac : FacSpec fac X.C.N)
    (hfacOk : ∀ m, (fac m).Ok)
    (hP : X.C.P.Spec) (hL : LargeN X.C.P.N) (hN : 0 < X.C.P.N) (s : ℤ) (hs : s < X.C.N)
    (ι : Side) (j q : ℕ) (hq0 : 0 < q) (hqN : q ≤ X.C.N) (E : ℤ) (bd : BoxData)
    (H : List HEntry) :
    (X.nodeTrialC prim fac s ι j q E bd H).AEOut
      fun o => ∀ a, o = .accept a → X.NodeAE ι j q a := by
  have hk : (if j + 2 ≤ X.C.P.J then j + 2 else X.C.P.J) = min (j + 2) X.C.P.J := by
    split_ifs <;> omega
  unfold nodeTrialC
  refine Comp.aeOut_anyOk (X.ok_boxDrawC prim _ _) fun o => ?_
  rcases o with _ | w
  · exact Comp.aeOut_pure (by intro a ha; cases ha)
  refine Comp.aeOut_detOk (prim.ok_gcdC _ _) (prim.out_gcdC _ _) ?_
  refine Comp.aeOut_ite (fun _ => ?_) (fun _ => Comp.aeOut_pure (by intro a ha; cases ha))
  refine Comp.aeOut_detOk (DetCost.ok_run _) (DetCost.out_run _) ?_
  refine Comp.aeOut_detOk (DetCost.ok_run _) (DetCost.out_run _) ?_
  refine Comp.aeOut_detOk (prim.ok_subC _ _) (prim.out_subC _ _) ?_
  refine Comp.aeOut_detOk (prim.ok_gcdC _ _) (prim.out_gcdC _ _) ?_
  unfold Comp.gateC
  refine Comp.aeOut_ite (fun _ => Comp.aeOut_pure (by intro a ha; cases ha)) fun hg1 => ?_
  refine Comp.aeOut_ite (fun _ => Comp.aeOut_pure (by intro a ha; cases ha)) fun hg2 => ?_
  have hG : X.NodeG w := by
    unfold NodeG
    exact int_gcd_eq_one_of hN hg1 hg2
  refine Comp.aeOut_anyOk (X.ok_ancAllC prim hfacOk _ _ _ _ _) fun _ => ?_
  refine Comp.aeOut_ite (fun _ => ?_) (fun _ => Comp.aeOut_pure (by intro a ha; cases ha))
  refine Comp.aeOut_detOk (X.ok_fC prim _ _) (X.out_fC prim ι w) ?_
  refine Comp.aeOut_detOk (prim.ok_divC _ _) (prim.out_divC _ _) ?_
  refine Comp.aeOut_ite (fun _ => ?_) (fun _ => Comp.aeOut_pure (by intro a ha; cases ha))
  refine Comp.aeOut_detOk (X.ok_fC prim _ _) (X.out_fC prim ι.other w) ?_
  refine Comp.aeOut_detOk (Comp.ok_pure _) (out_rangeC _ _) ?_
  refine Comp.aeOut_ite (fun hr1 => ?_) (fun _ => Comp.aeOut_pure (by intro a ha; cases ha))
  refine Comp.aeOut_detOk (Comp.ok_pure _) (out_rangeC _ _) ?_
  refine Comp.aeOut_ite (fun hr2 => ?_) (fun _ => Comp.aeOut_pure (by intro a ha; cases ha))
  have r1 := of_decide_eq_true hr1
  have r2 := of_decide_eq_true hr2
  refine Comp.aeOut_detOk (prim.ok_powC _ _) (prim.out_powC _ _) ?_
  refine Comp.aeOut_detOk (DetCost.ok_run _) (DetCost.out_run _) ?_
  refine Comp.aeOut_detOk (X.ok_tunedC prim _ _ _)
    (X.out_tunedC prim hP hL _ _ _ (by exact_mod_cast hq0) (by exact_mod_cast hqN)) ?_
  refine Comp.aeOut_detOk (X.ok_tunedC prim _ _ _)
    (X.out_tunedC prim hP hL _ _ _ one_pos (by exact_mod_cast hN)) ?_
  refine Comp.aeOut_ite (fun hy => ?_) (fun _ => Comp.aeOut_pure (by intro a ha; cases ha))
  refine Comp.aeOut_detOk (ok_factorPosC (fac := fac) hfacOk _)
    (out_factorPosC hfac r1.1 (lt_of_le_of_lt r1.2 hs)) ?_
  refine Comp.aeOut_detOk (ok_factorPosC (fac := fac) hfacOk _)
    (out_factorPosC hfac r2.1 (lt_of_le_of_lt r2.2 hs)) ?_
  refine Comp.aeOut_detOk (prim.ok_wtC _ _ _) (prim.out_wtC_facList (by exact_mod_cast hy.1)
    (X.C.P.ten_le_tuned_fst _ _) r1.1) ?_
  refine Comp.aeOut_detOk (prim.ok_wtC _ _ _) (prim.out_wtC_facList (by exact_mod_cast hy.2)
    (X.C.P.ten_le_tuned_fst _ _) r2.1) ?_
  refine Comp.aeOut_detOk (DetCost.ok_run _) (DetCost.out_run _) ?_
  refine Comp.aeOut_detOk (DetCost.ok_run _) (DetCost.out_run _) ?_
  refine Comp.aeOut_bind (prim.ok_drawB _ _ _).1
    (Comp.aeOut_of_allOut (prim.allOut_drawB _ _ _)) fun c hc => ?_
  rcases c with _ | _ | _
  · exact Comp.aeOut_pure (by intro a ha; cases ha)
  · exact Comp.aeOut_pure (by intro a ha; cases ha)
  · refine Comp.aeOut_pure ?_
    intro a ha
    cases ha
    have hp := hc rfl
    have e1 : (((((X.C.P.M : ℤ) * w.1 ^ X.C.d : ℤ)) : ℚ) / (((q : ℕ) : ℤ) : ℚ)) =
        (X.C.P.M : ℚ) * (w.1 : ℚ) ^ X.C.d / q := by push_cast; ring
    have e2 : (((((X.C.P.M : ℤ) * w.1 ^ X.C.d : ℤ)) : ℚ) / ((1 : ℤ) : ℚ)) =
        (X.C.P.M : ℚ) * (w.1 : ℚ) ^ X.C.d := by push_cast; ring
    rw [hk, e1, e2] at hy hp
    obtain ⟨hw1, hw2⟩ := pos_pair_of_toNat hp
    unfold NodeAE tunedNode
    exact ⟨hG, by exact_mod_cast hy.1, by exact_mod_cast hy.2, hw1, hw2⟩

/-- The almost-sure part of a root trial's acceptance (Definition 4.5(1), PDF p. 38): the gate
`gcd(a₀g₁ − b₀g₀, N) = 1`; for `n_rat` the tuned `y_r ≥ 2¹⁰⁰` and `w̃_{y_r,u_r}(n_rat) > 0`; for
`n_alg = f₁(a₀)` the tuned `y_a ≥ 2¹⁰⁰` and `w̃_{y_a,u_a}(n_alg) > 0` (the accepted coin). -/
def RootAE (a : RootAccTuple) : Prop :=
  X.NodeG a.1.1 ∧ 1 ≤ a.1.2 ∧ 2 ^ 100 ≤ (X.C.P.tuned (a.1.2 : ℚ) X.C.P.J).2 ∧
    0 < wt (X.C.P.tuned (a.1.2 : ℚ) X.C.P.J).2 (X.C.P.tuned (a.1.2 : ℚ) X.C.P.J).1 a.1.2 ∧
    2 ^ 100 ≤ (X.C.tuned0 a.1.1).2 ∧
    0 < wt (X.C.tuned0 a.1.1).2 (X.C.tuned0 a.1.1).1 (X.fs .one a.1.1)

/-- **An accepted root trial carries `RootAE`, almost surely.** -/
theorem aeOut_rootTrialC_ae [StatedStepCosts prim.C] (hfac : FacSpec fac X.C.N)
    (hfacOk : ∀ m, (fac m).Ok)
    (hP : X.C.P.Spec) (hL : LargeN X.C.P.N) (hN : 0 < X.C.P.N) (s : ℤ) (hs : s < X.C.N)
    (q₀ : ℕ) (E : ℤ) (bd : BoxData) :
    (X.rootTrialC prim fac s q₀ E bd).AEOut fun o => ∀ a, o = .accept a → X.RootAE a := by
  unfold rootTrialC
  refine Comp.aeOut_anyOk (X.ok_boxDrawC prim _ _) fun o => ?_
  rcases o with _ | w
  · exact Comp.aeOut_pure (by intro a ha; cases ha)
  refine Comp.aeOut_detOk (prim.ok_gcdC _ _) (prim.out_gcdC _ _) ?_
  refine Comp.aeOut_ite (fun _ => ?_) (fun _ => Comp.aeOut_pure (by intro a ha; cases ha))
  refine Comp.aeOut_detOk (DetCost.ok_run _) (DetCost.out_run _) ?_
  refine Comp.aeOut_detOk (DetCost.ok_run _) (DetCost.out_run _) ?_
  refine Comp.aeOut_detOk (prim.ok_subC _ _) (prim.out_subC _ _) ?_
  refine Comp.aeOut_detOk (prim.ok_gcdC _ _) (prim.out_gcdC _ _) ?_
  unfold Comp.gateC
  refine Comp.aeOut_ite (fun _ => Comp.aeOut_pure (by intro a ha; cases ha)) fun hg1 => ?_
  refine Comp.aeOut_ite (fun _ => Comp.aeOut_pure (by intro a ha; cases ha)) fun hg2 => ?_
  have hG : X.NodeG w := by
    unfold NodeG
    exact int_gcd_eq_one_of hN hg1 hg2
  refine Comp.aeOut_detOk (prim.ok_divC _ _) (prim.out_divC _ _) ?_
  refine Comp.aeOut_ite (fun _ => ?_) (fun _ => Comp.aeOut_pure (by intro a ha; cases ha))
  refine Comp.aeOut_detOk (X.ok_fC prim _ _) (X.out_fC prim .one w) ?_
  refine Comp.aeOut_detOk (X.ok_fC prim _ _) (X.out_fC prim .two w) ?_
  refine Comp.aeOut_detOk (Comp.ok_pure _) (out_rangeC _ _) ?_
  refine Comp.aeOut_ite (fun hr1 => ?_) (fun _ => Comp.aeOut_pure (by intro a ha; cases ha))
  refine Comp.aeOut_detOk (Comp.ok_pure _) (out_rangeC _ _) ?_
  refine Comp.aeOut_ite (fun hr2 => ?_) (fun _ => Comp.aeOut_pure (by intro a ha; cases ha))
  refine Comp.aeOut_detOk (Comp.ok_pure _) (out_rangeC _ _) ?_
  refine Comp.aeOut_ite (fun _ => ?_) (fun _ => Comp.aeOut_pure (by intro a ha; cases ha))
  have r1 := of_decide_eq_true hr1
  have r2 := of_decide_eq_true hr2
  refine Comp.aeOut_detOk (ok_factorPosC (fac := fac) hfacOk _)
    (out_factorPosC hfac r1.1 (lt_of_le_of_lt r1.2 hs)) ?_
  refine Comp.aeOut_detOk (ok_factorPosC (fac := fac) hfacOk _)
    (out_factorPosC hfac r2.1 (lt_of_le_of_lt r2.2 hs)) ?_
  refine Comp.aeOut_detOk (X.ok_tunedC prim _ _ _)
    (X.out_tunedC prim hP hL _ _ _ one_pos (by exact_mod_cast hN)) ?_
  refine Comp.aeOut_detOk (prim.ok_powC _ _) (prim.out_powC _ _) ?_
  refine Comp.aeOut_detOk (DetCost.ok_run _) (DetCost.out_run _) ?_
  refine Comp.aeOut_detOk (X.ok_tunedC prim _ _ _)
    (X.out_tunedC prim hP hL _ _ _ one_pos (by exact_mod_cast hN)) ?_
  refine Comp.aeOut_ite (fun hy => ?_) (fun _ => Comp.aeOut_pure (by intro a ha; cases ha))
  refine Comp.aeOut_detOk (prim.ok_wtC _ _ _) (prim.out_wtC_facList (by exact_mod_cast hy.1)
    (X.C.P.ten_le_tuned_fst _ _) r1.1) ?_
  refine Comp.aeOut_ite (fun hwr => ?_) (fun _ => Comp.aeOut_pure (by intro a ha; cases ha))
  refine Comp.aeOut_detOk (Comp.ok_pure _) (fun _ => rfl) ?_
  refine Comp.aeOut_ite (fun _ => ?_) (fun _ => Comp.aeOut_pure (by intro a ha; cases ha))
  refine Comp.aeOut_detOk (prim.ok_wtC _ _ _) (prim.out_wtC_facList (by exact_mod_cast hy.2)
    (X.C.P.ten_le_tuned_fst _ _) r2.1) ?_
  refine Comp.aeOut_bind (prim.ok_drawB _ _ _).1 (Comp.aeOut_of_allOut (prim.allOut_drawB _ _ _))
    fun c hc => ?_
  rcases c with _ | _ | _
  · exact Comp.aeOut_pure (by intro a ha; cases ha)
  · exact Comp.aeOut_pure (by intro a ha; cases ha)
  · refine Comp.aeOut_pure ?_
    intro a ha
    cases ha
    have hp := hc rfl
    simp only at hy hwr hp
    have e1 : ∀ z : ℤ, ((z : ℚ) / ((1 : ℤ) : ℚ)) = (z : ℚ) := fun z => by simp
    have e2 : (((((X.C.P.M : ℤ) * w.1 ^ X.C.d : ℤ)) : ℚ) / ((1 : ℤ) : ℚ)) =
        (X.C.P.M : ℚ) * (w.1 : ℚ) ^ X.C.d := by push_cast; ring
    rw [e2] at hy hp
    rw [e1] at hy hwr
    have hwr' : 0 < (wt (X.C.P.tuned ((((w.1 * X.C.g₁ - w.2 * X.C.g₀) / (q₀ : ℤ) : ℤ)) : ℚ)
        X.C.P.J).2 (X.C.P.tuned ((((w.1 * X.C.g₁ - w.2 * X.C.g₀) / (q₀ : ℤ) : ℤ)) : ℚ)
        X.C.P.J).1 ((w.1 * X.C.g₁ - w.2 * X.C.g₀) / (q₀ : ℤ))).num.toNat := by exact_mod_cast hwr
    unfold RootAE PolyCtx.tuned0
    exact ⟨hG, (of_decide_eq_true hr1).1, by exact_mod_cast hy.1, rat_pos_of_num_toNat hwr',
      by exact_mod_cast hy.2, rat_pos_of_num_toNat hp⟩

end DescCtx

end IntegerFactorization
