module

public import IntegerFactorization.Sec6.SpaceFinLeaf
public import IntegerFactorization.Sec6.EqTtryComp
public import IntegerFactorization.Sec6.TunedComp

@[expose] public section

/-!
# Bounded space with finitely many outputs: the capped `DescentTree` (Definition 4.5)

Definition 4.5 (PDF pp. 38–39) caps every loop of `DescentTree`: "Repeat up to `T` independent
trials", the draw `a ∼ Unif(Λ_{q,r_q} ∩ B_q)` "capped at `⌈10⁴(L̂₁+1)³⌉` proposals; output
`FAIL` if exceeded", and the tree has at most `J` levels. So, when the recursive `Factor` calls
have bounded space and finitely many outputs, so does `DescentTree(q₀)` (`finB_descentTreeC`).
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Comp.finB_pure _)

namespace DescCtx

variable (X : DescCtx) (prim : Primitives) {fac : ℕ → Comp (List (ℕ × ℕ))}

open Primitives

theorem finB_fC (ι : Side) (w : ℤ × ℤ) : (X.fC prim ι w).FinB := prim.finB_hornerC _ _ _ _ _ _

theorem finB_expSumC (W : ℕ) (c d : ℤ) (n : ℕ) : (prim.expSumC W c d n).FinB := by
  unfold Primitives.expSumC
  refine Comp.finB_bind (prim.finB_pow2C _) fun _ => Comp.finB_bind_pure
    (Comp.finB_iterate (fun _ s => ?_) _ _) _
  unfold Primitives.expPass
  split
  · exact Comp.finB_pure _
  · refine Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_bind (DetCost.finB_run _)
      fun _ => Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_bind (DetCost.finB_run _)
      fun _ => Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_bind (DetCost.finB_run _)
      fun _ => Comp.finB_pure _

theorem finB_factorPosC (hfac : ∀ m, (fac m).FinB) (m : ℤ) : (factorPosC fac m).FinB := by
  unfold factorPosC; split
  · exact Comp.finB_pure _
  · exact hfac _

end DescCtx

/-! ### The tuned pair `(u₀, y*)` (`Tuned.tunedC`) -/

namespace Primitives

variable (prim : Primitives)

theorem finB_l2Pass (u : Unit) (s : ℤ × ℤ × ℤ) : (prim.l2Pass u s).FinB := by
  unfold l2Pass; finB_tac

theorem finB_log2FloorC (u v : ℤ) (hv : v ≠ 0) (L : ℕ) : (prim.log2FloorC u v hv L).FinB := by
  unfold log2FloorC
  exact Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_bind
    (Comp.finB_iterate (fun u s => prim.finB_l2Pass u s) _ _) fun _ => Comp.finB_pure _

theorem finB_atanhPass (a2 b2 : ℤ) (u : Unit) (s : ℤ × ℤ × ℤ × ℤ) :
    (prim.atanhPass a2 b2 u s).FinB := by
  unfold atanhPass; finB_tac

theorem finB_atanhSumC (W : ℕ) (a b : ℤ) (n : ℕ) : (prim.atanhSumC W a b n).FinB := by
  unfold atanhSumC
  exact Comp.finB_bind (prim.finB_pow2C _) fun _ => Comp.finB_bind (DetCost.finB_run _)
    fun _ => Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_bind (DetCost.finB_run _)
    fun _ => Comp.finB_bind_pure (Comp.finB_iterate (fun u s => prim.finB_atanhPass _ _ u s) _ _) _

theorem finB_lnFixC (W : ℕ) (u v m p : ℤ) : (prim.lnFixC W u v m p).FinB := by
  unfold lnFixC
  refine Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_bind (DetCost.finB_run _)
    fun _ => Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_bind
    (prim.finB_atanhSumC _ _ _ _) fun _ => Comp.finB_bind (prim.finB_atanhSumC _ _ _ _)
    fun _ => Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_bind (DetCost.finB_run _)
    fun _ => Comp.finB_bind (DetCost.finB_run _) fun _ => DetCost.finB_run _

theorem finB_roundDyC (P W : ℕ) (R : ℤ) : (prim.roundDyC P W R).FinB := by
  unfold roundDyC
  refine Comp.finB_bind (prim.finB_pow2C _) fun _ => Comp.finB_bind (DetCost.finB_run _)
    fun _ => Comp.finB_bind (prim.finB_pow2C _) fun _ => ?_
  split
  · exact Comp.finB_pure _
  · exact Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_pure _

theorem finB_lnDyC (P : ℕ) (u v : ℤ) (hv : v ≠ 0) (L : ℕ) : (prim.lnDyC P u v hv L).FinB := by
  unfold lnDyC
  exact Comp.finB_bind (prim.finB_log2FloorC _ _ _ _) fun _ => Comp.finB_bind
    (prim.finB_lnFixC _ _ _ _ _) fun _ => prim.finB_roundDyC _ _ _

theorem finB_expScaleFloorC (W : ℕ) (c d : ℤ) (n : ℕ) (an ad : ℤ) (neg : Bool) :
    (prim.expScaleFloorC W c d n an ad neg).FinB := by
  unfold expScaleFloorC
  refine Comp.finB_bind (DescCtx.finB_expSumC prim _ _ _ _) fun _ =>
    Comp.finB_bind (prim.finB_pow2C _) fun _ => Comp.finB_bind (DetCost.finB_run _)
    fun _ => Comp.finB_bind (DetCost.finB_run _) fun _ => ?_
  split
  · exact Comp.finB_pure _
  · exact Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_pure _

theorem finB_floorDivIntC (a b : ℤ) (hb : b ≠ 0) : (prim.floorDivIntC a b hb).FinB := by
  unfold floorDivIntC
  exact Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_pure _

theorem finB_ceilDivIntC (a b : ℤ) (hb : b ≠ 0) : (prim.ceilDivIntC a b hb).FinB := by
  unfold ceilDivIntC
  refine Comp.finB_bind (DetCost.finB_run _) fun _ => ?_
  split
  · exact Comp.finB_pure _
  · exact Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_pure _

end Primitives

namespace Tuned

variable (prim : Primitives) (P : Params)

theorem finB_lnhC (x : ℚ) (L : ℕ) : (Tuned.lnhC prim P x L).FinB := by
  unfold lnhC; exact prim.finB_lnDyC _ _ _ _ _

theorem finB_kappa0C : (Tuned.kappa0C prim P).FinB := by
  unfold kappa0C
  exact Comp.finB_bind (prim.finB_pow2C _) fun _ => Comp.finB_bind (DetCost.finB_run _)
    fun _ => Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_pure _

theorem finB_u0C (X : ℚ) (yk Lx Ly : ℕ) : (Tuned.u0C prim P X yk Lx Ly).FinB := by
  unfold u0C
  refine Comp.finB_bind (finB_lnhC prim P _ _) fun _ => Comp.finB_bind (finB_lnhC prim P _ _)
    fun _ => Comp.finB_bind (prim.finB_pow2C _) fun _ => Comp.finB_bind
    (prim.finB_subC _ _) fun _ => ?_
  split
  · exact prim.finB_ceilDivIntC _ _ _
  · exact Comp.finB_pure _

theorem finB_lstarC (X : ℚ) (yk Lx Ly : ℕ) : (Tuned.lstarC prim P X yk Lx Ly).FinB := by
  unfold lstarC
  refine Comp.finB_bind (finB_lnhC prim P _ _) fun _ => Comp.finB_bind (finB_lnhC prim P _ _)
    fun _ => Comp.finB_bind (finB_kappa0C prim P) fun _ => Comp.finB_bind
    (finB_u0C prim P _ _ _ _) fun _ => Comp.finB_bind (prim.finB_pow2C _) fun _ => Comp.finB_bind
    (prim.finB_subC _ _) fun _ => Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_bind
    (prim.finB_subC _ _) fun _ => Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_bind
    (DetCost.finB_run _) fun _ => ?_
  split
  · exact prim.finB_floorDivIntC _ _ _
  · exact Comp.finB_pure _

theorem finB_ygridC (yk ℓ : ℕ) : (Tuned.ygridC prim P yk ℓ).FinB := by
  unfold ygridC; exact prim.finB_expScaleFloorC _ _ _ _ _ _ _

/-- The tuned pair `(u₀, y*)` has bounded space and finitely many outputs. -/
theorem finB_tunedC (X : ℚ) (k Lx Ly : ℕ) : (Tuned.tunedC prim P X k Lx Ly).FinB := by
  unfold tunedC
  split
  · refine Comp.finB_bind (finB_u0C prim P _ _ _ _) fun _ => Comp.finB_bind
      (finB_lstarC prim P _ _ _ _) fun _ => ?_
    split
    · exact Comp.finB_bind (finB_ygridC prim P _ _) fun _ => Comp.finB_pure _
    · exact Comp.finB_pure _
  · exact Comp.finB_pure _

end Tuned

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Tuned.finB_tunedC _ _ _ _ _ _)

namespace DescCtx

variable (X : DescCtx) (prim : Primitives) {fac : ℕ → Comp (List (ℕ × ℕ))}

open Primitives

theorem finB_nonSkewC (q rq : ℕ) : (X.nonSkewC prim q rq).FinB := by
  unfold nonSkewC
  refine Comp.finB_bind (prim.finB_lgC _ _) fun _ => Comp.finB_bind ?_ fun _ => Comp.finB_pure _
  unfold nonSkewTestC
  split
  · exact Comp.finB_pure _
  · exact Comp.finB_bind (prim.finB_nsqC _) fun _ => by finB_tac

theorem finB_fsqrtC (Y : ℤ) : (prim.fsqrtC Y).FinB := by unfold fsqrtC; finB_tac

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact DescCtx.finB_fsqrtC _ _)

theorem finB_sqrtHalfC : (X.sqrtHalfC prim).FinB := by unfold sqrtHalfC; finB_tac

theorem finB_boxSetupC (v : (ℤ × ℤ) × (ℤ × ℤ)) (E : ℤ) : (boxSetupC prim v E).FinB := by
  unfold boxSetupC kC; finB_tac

theorem finB_boxDrawC {_sc : StatedStepCosts prim.C} (E : ℤ)
    (bd : BoxData) : (X.boxDrawC prim E bd).FinB := by
  unfold boxDrawC
  refine Comp.finB_bind (by unfold boxBoundC; finB_tac) fun k₁ =>
    Comp.finB_bind (by unfold boxBoundC; finB_tac) fun k₂ => ?_
  refine Comp.finB_capLoop ?_ _
  unfold boxPropC boxPtC
  finB_tac

theorem finB_bucketC (q k j : ℕ) : (X.bucketC q k j).FinB := by unfold bucketC bucketPass; finB_tac

theorem finB_factC (e : ℕ) : (prim.factC e).FinB := by
  unfold Primitives.factC Primitives.factPass; finB_tac

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact DescCtx.finB_factC _ _)

theorem finB_wtC (y u : ℕ) (fl : List (ℕ × ℕ)) : (prim.wtC y u fl).FinB := by
  unfold Primitives.wtC Primitives.wtPass; finB_tac

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact DescCtx.finB_wtC _ _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact DescCtx.finB_fC _ _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact DescCtx.finB_nonSkewC _ _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact DescCtx.finB_boxSetupC _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact DescCtx.finB_boxDrawC _ _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact DescCtx.finB_bucketC _ _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact DescCtx.finB_sqrtHalfC _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Comp.finB_pure _)

theorem finB_rootTrialC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).FinB) (s : ℤ) (q₀ : ℕ)
    (E : ℤ) (bd : BoxData) :
    (X.rootTrialC prim fac s q₀ E bd).FinB := by
  have hfin := finB_factorPosC hfac
  unfold rootTrialC rangeC sqfreeDyC tunedC
  finB_tac

theorem finB_crossC (e₁ e₂ : HEntry) : (crossC prim e₁ e₂).FinB := by unfold crossC; finB_tac

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact DescCtx.finB_crossC _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Comp.finB_pure _)

theorem finB_eH0C (p : ℕ) : (X.eH0C prim p).FinB := by
  unfold eH0C
  split
  · exact Comp.finB_pure _
  · refine Comp.finB_bind_pure (Comp.finB_iterate (fun _ s => ?_) _ _) _
    unfold eH0Pass
    split
    · exact Comp.finB_pure _
    · exact Comp.finB_bind (DetCost.finB_run _) fun _ => by split <;> exact Comp.finB_pure _

theorem finB_facChecksC {_sc : StatedStepCosts prim.C} (H : List HEntry) (e : HEntry)
    (fd : List (ℕ × ℕ)) :
    (X.facChecksC prim H e fd).FinB := by
  unfold facChecksC
  refine Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_bind (prim.finB_prodC (fun _ =>
    Comp.finB_bind (prim.finB_vcapC _ _ _ _) fun _ => prim.finB_powC _ _) _ _) fun _ => ?_
  split
  swap; · exact Comp.finB_pure _
  refine Comp.finB_bind (prim.finB_prodC (fun _ => Comp.finB_bind (Comp.finB_anyPairC (fun _ _ =>
    Comp.finB_bind (finB_crossC prim _ _) fun _ => prim.finB_dvdC _ _) _) fun t => ?_) _ _)
      fun _ => ?_
  · split
    · exact Comp.finB_pure _
    · exact Comp.finB_pure _
  split
  swap; · exact Comp.finB_pure _
  refine Comp.finB_bind (prim.finB_prodC (fun _ => Comp.finB_bind (DetCost.finB_run _) fun _ => ?_)
    _ _) fun _ => Comp.finB_pure _
  split
  · exact Comp.finB_bind (X.finB_eH0C prim _) fun _ => prim.finB_powC _ _
  · exact Comp.finB_pure _

macro_rules
  | `(tactic| finB_step) => `(tactic| with_reducible exact DescCtx.finB_facChecksC _ _ _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Comp.finB_pure _)

theorem finB_ancCheckC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).FinB) (s : ℤ) (q : ℕ) (E : ℤ)
    (H : List HEntry)
    (w : ℤ × ℤ) (e : HEntry) : (X.ancCheckC prim fac s q E H w e).FinB := by
  have hfin := finB_factorPosC hfac
  unfold ancCheckC rangeC Comp.absC
  finB_tac

theorem finB_nodeTrialC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).FinB) (s : ℤ) (ι : Side)
    (j q : ℕ) (E : ℤ)
    (bd : BoxData) (H : List HEntry) : (X.nodeTrialC prim fac s ι j q E bd H).FinB := by
  have hfin := finB_factorPosC hfac
  have hfin2 := X.finB_ancCheckC prim hfac s q E H
  unfold nodeTrialC rangeC tunedC
  finB_tac

theorem finB_kidsC {β : Type} [Sized β] (y : ℕ) (cd : ℤ) (w : ℤ × ℤ) (fs : List (ℕ × ℕ))
    {call : ℕ → ℕ → Comp (DOut (List β))} (h : ∀ p r, (call p r).FinB) :
    (X.kidsC prim y cd w fs call).FinB := by
  unfold kidsC childOkC childGateC
  finB_tac

theorem finB_expScaleCeilC (W : ℕ) (c d : ℤ) (n : ℕ) (an ad : ℤ) (neg : Bool) :
    (prim.expScaleCeilC W c d n an ad neg).FinB := by
  unfold Primitives.expScaleCeilC
  refine Comp.finB_bind (finB_expSumC prim _ _ _ _) fun _ => Comp.finB_bind (prim.finB_pow2C _)
    fun _ => Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_bind (DetCost.finB_run _)
    fun _ => ?_
  split
  · exact Comp.finB_pure _
  · exact Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_pure _

theorem finB_rootFloorC (k : ℕ) (A : ℤ) (L : ℕ) : (prim.rootFloorC k A L).FinB := by
  unfold Primitives.rootFloorC
  refine Comp.finB_bind (prim.finB_pow2C _) fun _ => Comp.finB_bind_pure
    (Comp.finB_iterate (fun _ s => ?_) _ _) _
  unfold Primitives.rfPass
  exact Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_bind (DetCost.finB_run _)
    fun _ => Comp.finB_bind (prim.finB_powC _ _) fun _ => Comp.finB_pure _

theorem finB_ceilDivNatC (a b : ℕ) (hb : 0 < b) : (prim.ceilDivNatC a b hb).FinB := by
  unfold Primitives.ceilDivNatC
  refine Comp.finB_bind (DetCost.finB_run _) fun _ => ?_
  split
  · exact Comp.finB_pure _
  · exact Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_pure _

theorem finB_eqEighthC (q : ℕ) : (EqTtry.eqEighthC prim X.C.P q).FinB := by
  unfold EqTtry.eqEighthC
  exact Comp.finB_bind (prim.finB_pow2C _) fun _ => Comp.finB_bind (DetCost.finB_run _)
    fun _ => Comp.finB_bind (DetCost.finB_run _) fun _ =>
    Comp.finB_bind (finB_rootFloorC prim _ _ _)
    fun _ => finB_expScaleCeilC prim _ _ _ _ _ _ _

theorem finB_eFunC (q : ℕ) : (EqTtry.eFunC prim X.C.P q).FinB := by
  unfold EqTtry.eFunC
  exact Comp.finB_bind (X.finB_eqEighthC prim q) fun _ => Comp.finB_bind (DetCost.finB_run _)
    fun _ => Comp.finB_pure _

theorem finB_ttryC (q : ℕ) (κ : ℚ) (E : ℕ) : (EqTtry.ttryC prim X.C.P q κ E).FinB := by
  unfold EqTtry.ttryC
  split
  · exact Comp.finB_pure _
  refine Comp.finB_bind (DetCost.finB_run _) fun _ =>
    Comp.finB_bind (DetCost.finB_run _) fun _ => ?_
  split
  swap; · exact Comp.finB_pure _
  exact Comp.finB_bind (finB_ceilDivNatC prim _ _ _) fun _ => Comp.finB_bind (DetCost.finB_run _)
    fun _ => Comp.finB_bind (prim.finB_powC _ _) fun _ => Comp.finB_bind (prim.finB_powC _ _)
    fun _ => Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_bind (DetCost.finB_run _)
    fun _ => Comp.finB_bind (DetCost.finB_run _)
    fun _ => Comp.finB_bind (finB_expScaleCeilC prim _ _ _ _ _ _ _) fun _ => Comp.finB_pure _

/-- The `E_q` and `T_try(q, κ)` step (Lemma 2.8) has bounded space and finitely many outputs. -/
theorem finB_eqTtryC (q : ℕ) (κ : ℚ) : (X.eqTtryC prim q κ).FinB := by
  unfold eqTtryC EqTtry.eqTtryC
  exact Comp.finB_bind (X.finB_eFunC prim q) fun E =>
    Comp.finB_bind (X.finB_ttryC prim q κ E) fun _ => Comp.finB_pure _

theorem finB_algNodeC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).FinB) (s : ℤ) :
    ∀ fuel ι q rq H σ, (X.algNodeC prim fac s fuel ι q rq H σ).FinB
  | 0, _, _, _, _, _ => Comp.finB_pure _
  | fuel + 1, ι, q, rq, H, σ => by
    have ih := finB_algNodeC hfac s fuel
    have := X.finB_nodeTrialC prim hfac s
    unfold algNodeC eqTtryC Comp.absC
    refine Comp.finB_bind (prim.finB_gcdC _ _) fun _ => Comp.finB_gateC _ _ _ _ ?_
    refine Comp.finB_bind (X.finB_nonSkewC prim _ _) fun ns => ?_
    split
    swap; · exact Comp.finB_pure _
    refine Comp.finB_bind (Comp.finB_anyC (fun _ => prim.finB_dvdC _ _) _) fun b₁ => ?_
    split
    · exact Comp.finB_pure _
    refine Comp.finB_bind (Comp.finB_anyPairC (fun _ _ =>
      Comp.finB_bind (finB_crossC prim _ _) fun _ =>
      Comp.finB_bind (Comp.finB_pure _) fun _ => prim.finB_dvdC _ _) _) fun b₂ => ?_
    split
    · exact Comp.finB_pure _
    refine Comp.finB_bind (X.finB_bucketC _ _ _) fun j => Comp.finB_bind (X.finB_eqTtryC prim _ _)
      fun ET => Comp.finB_bind (finB_boxSetupC prim _ _) fun bd =>
      Comp.finB_bindDC (Comp.finB_trialLoopC (X.finB_nodeTrialC prim hfac s ι j q _ bd H) _)
        fun acc => ?_
    split
    swap; · exact Comp.finB_pure _
    exact Comp.finB_bindDC (X.finB_kidsC prim _ _ _ _ fun p r => ih _ _ _ _ _) fun _ =>
      Comp.finB_bindDC (X.finB_kidsC prim _ _ _ _ fun p r => ih _ _ _ _ _) fun _ =>
        Comp.finB_pure _

/-- **The capped `DescentTree(q₀)` has bounded space and finitely many outputs** (Definition
4.5, PDF pp. 38–39: every loop capped), when the recursive `Factor` calls have. -/
theorem finB_descentTreeC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).FinB) (q₀ : ℕ) :
    (X.descentTreeC prim fac q₀).FinB := by
  unfold descentTreeC eqTtryC
  refine Comp.finB_bind (X.finB_sqrtHalfC prim) fun s =>
    Comp.finB_bind (prim.finB_resC _ _ _) fun rr =>
    Comp.finB_bind (X.finB_nonSkewC prim _ _) fun ns => ?_
  split
  swap; · exact Comp.finB_pure _
  refine Comp.finB_bind (X.finB_eqTtryC prim _ _) fun ET => Comp.finB_bind (finB_boxSetupC prim _ _)
    fun bd =>
    Comp.finB_bindDC (Comp.finB_trialLoopC (X.finB_rootTrialC prim hfac s q₀ _ bd) _)
      fun acc => ?_
  exact Comp.finB_bind (finB_factorPosC hfac _) fun _ => Comp.finB_bindDC (X.finB_kidsC prim _ _
    _ _ fun p r => X.finB_algNodeC prim hfac s _ _ _ _ _ _) fun _ => Comp.finB_pure _

end DescCtx




end IntegerFactorization
