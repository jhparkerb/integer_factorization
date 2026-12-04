module

public import IntegerFactorization.Sec6.SpaceFinDesc

@[expose] public section

/-!
# Bounded space with finitely many outputs: one outer phase of `SingleSplit` (Definition 6.1)

Every step of an outer phase (Definition 6.1, PDF pp. 45–46) is a §2.1 primitive, a step charged
its stated cost, a capped draw ("capping every elementary uniform-integer draw at `⌈10(L̂₁+1)²⌉`
attempts", the caps of Lemma 4.3, Definition 4.5 and Lemma 5.1(3), PDF p. 45), or a loop with a
bounded number of passes, so when the recursive `Factor` calls have bounded space and finitely
many outputs, so does the phase (`PhaseC.finB_phaseC`).
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp

/-! ### The sampler of `I_ch(ι)` (Lemma 5.1(3), PDF pp. 41–42) -/

namespace Primitives

variable (prim : Primitives) (p : ℕ) [Fact p.Prime]

/-- `finB_tac` with the `𝔽_ℓ[X]` routines unfolded. -/
macro "finB_fl_tac" : tactic => `(tactic| repeat' (first
  | finB_step
  | simp only [DetPrim.run, Primitives.modPC, Primitives.addModC, Primitives.mulModC,
      Primitives.negModC, Primitives.flMapC, Primitives.flZipC, Primitives.flNormC,
      Primitives.flAddRawC, Primitives.flNegRawC, Primitives.flSmulRawC, Primitives.flSubRawC,
      Primitives.flMulRawPass, Primitives.flMulRawC, Primitives.flRedC, Primitives.flAddC,
      Primitives.flSubC, Primitives.flMulC, Primitives.flInvC, Primitives.flDivPass,
      Primitives.flDivAuxC, Primitives.flDivModC, Primitives.flRemC, Primitives.flGcdPass,
      Primitives.flGcdAuxC, Primitives.flGcdC, Primitives.flPowPass, Primitives.flPowAuxC,
      Primitives.flPowModC, Primitives.flEqC, Primitives.flDerivC, Primitives.flScaleC,
      Primitives.flScalePass, Primitives.flProdLinPass, Primitives.flProdLinC,
      Comp.pushPass]))

theorem finB_czRootsC (T m Tcz : ℕ) (g : List ℤ) : (prim.czRootsC p T m Tcz g).FinB := by
  unfold czRootsC czPass czFinishC czSplitC
  finB_fl_tac

macro_rules
  | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_czRootsC _ _ _ _ _ _)

theorem DetCost.finB_runSpec {α : Type} [Sized α] {v : α} {t s : ℕ} (k : DetCost v t s) :
    k.runSpec.FinB := Comp.finB_charge _ _ _

theorem finB_chPrime (P : Params) (Tcz : ℕ) (ft : List ℤ) (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) :
    (prim.chPrime P Tcz ft ℓ k).FinB := by
  unfold chPrime
  finB_fl_tac

theorem finB_chProp (P : Params) (Tcz : ℕ) (ft : List ℤ) (h hp : ℕ) :
    (prim.chProp P Tcz ft h hp).FinB := by
  unfold chProp
  refine Comp.finB_bind (prim.finB_drawU _ _) fun ov => Comp.finB_bind (prim.finB_drawU _ _)
    fun ok => ?_
  rcases ov with _ | v <;> rcases ok with _ | k
  · exact Comp.finB_pure _
  · exact Comp.finB_pure _
  · exact Comp.finB_pure _
  · show (prim.chBody P Tcz ft h hp v k).FinB
    unfold chBody
    split_ifs
    · refine Comp.finB_bind (DetCost.finB_run _) fun lz => ?_
      split
      · refine Comp.finB_bind (DetCost.finB_runSpec _) fun b => ?_
        split
        · next hb => exact @Primitives.finB_chPrime prim P Tcz ft _ ⟨of_decide_eq_true (b.2 ▸ hb)⟩ k
        · exact Comp.finB_pure _
      · exact Comp.finB_pure _
    · exact Comp.finB_pure _

theorem finB_chBoundsC (P : Params) : (prim.chBoundsC P).FinB := by
  unfold chBoundsC; finB_tac

theorem finB_chDraw (P : Params) (f : Polynomial ℤ) : (prim.chDraw P f).FinB :=
  Comp.finB_bind (prim.finB_chBoundsC P) fun _ => Comp.finB_capLoop (prim.finB_chProp P _ _ _ _) _

/-! ### Lemma 5.2's algorithm (proof of Lemma 5.2, PDF pp. 43–44)

`prim.sqrtC` is built from §2.1 primitives, one stated charge, and overwrite loops with a fixed
number of passes, so it has bounded space and finitely many outputs; `sqrtChargeC` is it
(`sqrtChargeC_eq`). -/

theorem finB_mod3C (P a : ℤ) : (prim.mod3C P a).FinB := by
  unfold mod3C; split
  · exact Comp.finB_pure _
  · finB_tac

macro_rules
  | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_mod3C _ _ _)

theorem finB_zRedC (P : ℤ) (l : List ℤ) : (prim.zRedC P l).FinB := by
  unfold zRedC; finB_fl_tac

theorem finB_zLinC (P t : ℤ) (a b : List ℤ) : (prim.zLinC P t a b).FinB := by
  unfold zLinC subMulMod3C; finB_fl_tac

theorem finB_zMulC (P : ℤ) (a b : List ℤ) : (prim.zMulC P a b).FinB := by
  unfold zMulC zMulPass mulMod3C addMod3C; finB_fl_tac

theorem finB_zRemC (P : ℤ) (fl a : List ℤ) : (prim.zRemC P fl a).FinB := by
  unfold zRemC zRemPass subMulMod3C; finB_fl_tac

theorem finB_zMulZC (a b : List ℤ) : (prim.zMulZC a b).FinB := by
  unfold zMulZC zMulZPass; finB_fl_tac

theorem finB_zRemZC (fl a : List ℤ) : (prim.zRemZC fl a).FinB := by
  unfold zRemZC zRemZPass subMulC; finB_fl_tac

theorem finB_balListC (P : ℤ) (l : List ℤ) : (prim.balListC P l).FinB := by
  unfold balListC balStepC; finB_fl_tac

theorem finB_powSqC (x : ℤ) (e : ℕ) : (prim.powSqC x e).FinB := by
  unfold powSqC powSqPass; finB_tac

macro_rules
  | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_zRedC _ _ _)
macro_rules
  | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_zLinC _ _ _ _ _)
macro_rules
  | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_zMulC _ _ _ _)
macro_rules
  | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_zRemC _ _ _ _)
macro_rules
  | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_zMulZC _ _ _)
macro_rules
  | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_zRemZC _ _ _)
macro_rules
  | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_balListC _ _ _)
macro_rules
  | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_powSqC _ _ _)
macro_rules
  | `(tactic| finB_step) => `(tactic| with_reducible exact Comp.finB_pure _)

theorem finB_bbitC (d M N m : ℕ) : (prim.bbitC d M N m).FinB := by unfold bbitC; finB_tac

theorem finB_flRedC (l : List ℤ) : (prim.flRedC p l).FinB := by finB_fl_tac

theorem finB_flPowModC (b : List ℤ) (n : ℕ) (g : List ℤ) : (prim.flPowModC p b n g).FinB := by
  finB_fl_tac

theorem finB_flMulC (a b : List ℤ) : (prim.flMulC p a b).FinB := by finB_fl_tac

theorem finB_initC (fl Γl : List ℤ) (d : ℕ) : (prim.initC fl Γl d).FinB := by
  unfold initC
  refine Comp.finB_bind (prim.finB_flRedC 3 _) fun _ => Comp.finB_bind (prim.finB_flRedC 3 _)
    fun _ => Comp.finB_bind (prim.finB_powC _ _) fun _ => Comp.finB_bind (prim.finB_subC _ _)
    fun _ => Comp.finB_bind (DetCost.finB_run _) fun _ =>
    Comp.finB_bind (prim.finB_flPowModC 3 _ _ _) fun t => ?_
  split
  · exact Comp.finB_bind (DetCost.finB_run _) fun _ => Comp.finB_bind (DetCost.finB_run _)
      fun _ => Comp.finB_bind (prim.finB_flPowModC 3 _ _ _) fun _ =>
      Comp.finB_bind (prim.finB_flMulC 3 _ _) fun _ => Comp.finB_bind (prim.finB_subC _ _)
      fun _ => Comp.finB_bind (prim.finB_flPowModC 3 _ _ _) fun _ => Comp.finB_pure _
  · exact Comp.finB_pure _

theorem finB_kC (B : ℕ) : (prim.kC B).FinB := by unfold kC kPass; finB_tac

theorem finB_chainC (pw : List ℤ) (K : ℕ) (fl Γl : List ℤ) : (prim.chainC pw K fl Γl).FinB := by
  unfold chainC chainPass; finB_tac

theorem finB_newtonC (pw : List ℤ) (tbl : List (List ℤ × List ℤ)) (K : ℕ)
    (s0 : List ℤ × List ℤ) : (prim.newtonC pw tbl K s0).FinB := by
  unfold newtonC newtonPassC; finB_tac

theorem finB_finalC (P : ℤ) (B : ℕ) (fl Γl βK : List ℤ) : (prim.finalC P B fl Γl βK).FinB := by
  unfold finalC; finB_tac

theorem finB_gamC (cd : ℤ) (fl : List ℤ) (ab : List (ℤ × ℤ)) : (prim.gamC cd fl ab).FinB := by
  unfold gamC gamPassC linMulC redStepC derivC subMulC; finB_fl_tac

/-- **Lemma 5.2's algorithm has bounded space and finitely many outputs** (on every input). -/
theorem finB_sqrtC [StatedStepCosts prim.C] (F : FormField) (N M m : ℕ) (ab : Fin m → ℤ × ℤ) :
    (prim.sqrtC F N M m ab).FinB := by
  unfold sqrtC
  refine Comp.finB_bind (prim.finB_gamC _ _ _) fun Γl =>
    Comp.finB_bind (prim.finB_bbitC _ _ _ _) fun B =>
    Comp.finB_bind (prim.finB_initC _ _ _) fun o => ?_
  rcases o with _ | s0
  · exact Comp.finB_pure _
  · exact Comp.finB_bind (prim.finB_kC _) fun _ => Comp.finB_bind (prim.finB_chainC _ _ _ _)
      fun _ => Comp.finB_bind (prim.finB_newtonC _ _ _ _) fun _ => prim.finB_finalC _ _ _ _ _

end Primitives

namespace PhaseC

open Phase Polynomial

variable (prim : Primitives) (P : Params)

open Primitives

/-! ### Steps 1–2 (PDF p. 45) -/

theorem finB_drawH0 : (drawH0 prim P).FinB := by
  unfold drawH0
  split
  · next h =>
    exact Comp.finB_of_samplerSpec (prim.irredF3 P.d (Th0 P) h ((Params.d_odd (P := P)))).2.1
      (Comp.finite_bits_option (Comp.finite_bits_polyF3 _))
  · exact Comp.finB_pure _

theorem finB_fdC (C : PolyCtx) (c : C.Vec) (x : ℤ) : (fdC prim C c x).FinB := by
  unfold fdC fdPass; finB_tac

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_fdC _ _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PolyCtx.finB_mNC _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PolyCtx.finB_lapSampler _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Params.finB_gboxDraw _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_drawH0 _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Comp.finB_pure _)

theorem finB_gateSideC (C : PolyCtx) (c : C.Vec) : (gateSideC prim C c).FinB := by
  unfold gateSideC coeffC coeffPass ftilC ftilPass gateValC; finB_tac

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_gateSideC _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Comp.finB_pure _)

theorem finB_step1C [StatedStepCosts prim.C] : (step1C prim P).FinB := by unfold step1C; finB_tac

theorem finB_charsC (f : Polynomial ℤ) : (charsC prim P f).FinB :=
  Comp.finB_iidDraw (prim.finB_chDraw P f) _

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_charsC _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Comp.finB_pure _)

theorem finB_primesUpToC (B : ℕ) : (primesUpToC prim B).FinB := by
  unfold primesUpToC primesUpToPass primeByTrialC primeByTrialPass; finB_tac

theorem finB_fbC (C : PolyCtx) (c : C.Vec) (ps : List ℕ) : (fbC prim C c ps).FinB := by
  unfold fbC fbPrimePass ftilModC ftilModPass fbRootPass ftilEvalModC hornModPass; finB_tac

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_primesUpToC _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_fbC _ _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Comp.finB_pure _)

theorem finB_step2C [StatedStepCosts prim.C] (s : S1 P) : (step2C prim P s).FinB := by
  unfold step2C enumC capsC; finB_tac
  all_goals exact PhaseC.finB_fbC _ _ _ _

/-- **Steps 1–2 of the outer phase** have bounded space and finitely many outputs. -/
theorem finB_setupC [StatedStepCosts prim.C] : (setupC prim P).FinB :=
  Comp.finB_bindDC (finB_step1C prim P) (finB_step2C prim P)

/-! ### Step 3 (PDF pp. 45–46) -/

theorem finB_sumC (l : List ℤ) : (sumC prim l).FinB := by unfold sumC sumPass; finB_tac

theorem finB_listC {γ β : Type} [Sized β] {f : γ → Comp β} (h : ∀ x, (f x).FinB) (l : List γ) :
    (listC f l).FinB :=
  Comp.finB_iterate (fun x _ => Comp.finB_bind (h x) fun _ => Comp.finB_pure _) l []

theorem finB_vpC (p : ℕ) (n : ℤ) : (vpC prim p n).FinB := by unfold vpC; finB_tac

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_sumC _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible apply PhaseC.finB_listC)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_vpC _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Comp.finB_pure _)

theorem finB_legC (t : ℤ) (ℓ : ℕ) : (legC prim t ℓ).FinB := by unfold legC; finB_tac

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_legC _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Comp.finB_pure _)

variable {P} (σ : Setup P)

theorem finB_parityC (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ)) (r : PRel) :
    (parityC prim σ ps fb₁ fb₂ r).FinB := by
  unfold parityC sum2C uEntryC fbEntryC chEntryC lvalC chiC
  finB_tac

theorem finB_drawZC : (drawZC prim (P := P)).FinB := by unfold drawZC drawZTail; finB_tac

theorem finB_sqModC (z : ℕ) : (sqModC prim (P := P) z).FinB := by unfold sqModC; finB_tac

theorem finB_relCheckC (v : ℤ × ℤ) (fa fb : List (ℕ × ℕ)) : (relCheckC prim σ v fa fb).FinB := by
  unfold relCheckC
  refine Comp.finB_bind (prim.finB_prodC (fun _ => Comp.finB_pure _) _ _) fun _ =>
    Comp.finB_bind (prim.finB_prodC (fun _ => Comp.finB_pure _) _ _) fun _ => ?_
  finB_tac

variable {fac : ℕ → Comp (List (ℕ × ℕ))}

theorem finB_treesC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).FinB)
    (qs : List ℕ) : (treesC prim σ fac qs).FinB :=
  Comp.finB_seqC (fun _ => Comp.finB_bindDC (σ.X.finB_descentTreeC prim hfac _) fun _ =>
    Comp.finB_pure _) qs

macro_rules
  | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_parityC _ _ _ _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_drawZC _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_sqModC _ _)
macro_rules
  | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_relCheckC _ _ _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Primitives.finB_lgOutC _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Comp.finB_pure _)

theorem finB_trialC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).FinB) (s : ℤ) (ps : List ℕ)
    (fb₁ fb₂ : List (ℕ × ℕ)) :
    (trialC prim σ fac s ps fb₁ fb₂).FinB := by
  have hfin := hfac
  have hfin2 := finB_treesC prim σ hfac
  unfold trialC
  finB_tac

/-- **Step 3 of the outer phase** has bounded space and finitely many outputs. -/
theorem finB_step3C [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).FinB)
    (D : SetupData P) : (step3C prim fac D).FinB := by
  unfold step3C
  refine Comp.finB_bind (D.1.X.finB_sqrtHalfC prim) fun s => ?_
  refine Comp.finB_bind (Comp.finB_iterate (fun m st => ?_) _ _) fun st => ?_
  · rcases st with _ | g | ⟨zs, acc⟩
    · exact Comp.finB_pure _
    · exact Comp.finB_pure _
    · by_cases h : D.2.1.1 ≤ acc.length
      · simp only [collectPass, h, ↓reduceIte]; exact Comp.finB_pure _
      · simp only [collectPass, h, ↓reduceIte]
        refine Comp.finB_bind (finB_trialC prim D.1 hfac _ _ _ _) fun t => ?_
        rcases t with _ | g | z | ⟨z, a⟩ <;> exact Comp.finB_pure _
  · rcases st with _ | g | ⟨zs, acc⟩
    · exact Comp.finB_pure _
    · exact Comp.finB_pure _
    · dsimp only
      split
      · exact Comp.finB_pure _
      · exact Comp.finB_pure _

/-! ### Steps 4–5 (PDF p. 46) -/

theorem finB_sqrtSideC {_sc : StatedStepCosts prim.C} (ι : Side)
    (ab : List (ℤ × ℤ)) : (sqrtSideC prim σ ι ab).FinB := by
  unfold sqrtSideC
  split
  · exact Comp.finB_pure _
  · rw [sqrtChargeC_eq]; exact prim.finB_sqrtC _ _ _ _ _

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_sqrtSideC _ _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Comp.finB_pure _)

theorem finB_xvecC {R : ℕ} (xs : Fin 3 → Fin R → ZMod 2) (lam : Fin 3 → ZMod 2) :
    (xvecC prim xs lam).FinB :=
  (detB_xvecC prim xs lam).finB

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_xvecC _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Comp.finB_pure _)

theorem finB_mulModC (N : ℕ) (a b : ℤ) : (mulModC prim N a b).FinB := by
  unfold mulModC; finB_tac

theorem finB_invModC (N : ℕ) (a : ℤ) : (invModC prim N a).FinB := by unfold invModC; finB_tac

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_mulModC _ _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_invModC _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Comp.finB_pure _)

theorem finB_zpowC (N : ℕ) (x e : ℤ) : (zpowC prim N x e).FinB := by
  unfold zpowC modpowC; finB_tac

theorem finB_halfSumC (l : List ℤ) : (halfSumC prim l).FinB := by unfold halfSumC; finB_tac

theorem finB_prodModC (N : ℕ) (l : List ℤ) : (prodModC prim N l).FinB := by
  unfold prodModC prodModPass; finB_tac

theorem finB_hornModC (N : ℕ) (β : Polynomial ℤ) (t : ℤ) : (hornModC prim N β t).FinB := by
  unfold hornModC hornModPass; finB_tac

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_zpowC _ _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_halfSumC _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_prodModC _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_hornModC _ _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Comp.finB_pure _)

theorem finB_yC (pl : List ℕ) (rs : List PRel) (β₁ β₂ : Polynomial ℤ) :
    (yC prim σ pl rs β₁ β₂).FinB := by
  have hfin : ∀ ι x, (fdC prim σ.C (σ.X.vec ι) x).FinB := fun ι x => finB_fdC prim _ _ x
  unfold yC sideYC primeYC gamInvC
  finB_tac

macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact PhaseC.finB_yC _ _ _ _ _ _)
macro_rules | `(tactic| finB_step) => `(tactic| with_reducible exact Comp.finB_pure _)

theorem finB_yzComp (pl zs ms : List ℕ) (L : List (ZMod P.N × PRel))
    (xs : Fin 3 → Fin L.length → ZMod 2) (lam : Fin 3 → ZMod 2) (β₁ β₂ : Polynomial ℤ) :
    (yzComp prim σ pl zs ms L xs lam β₁ β₂).FinB := by
  unfold yzComp; finB_tac

/-- **Steps 4–5 of the outer phase** have bounded space and finitely many outputs. -/
theorem finB_step45C [StatedStepCosts prim.C] (D : SetupData P) (zs : List ℕ)
    (acc : List (ℕ × Acc)) :
    (step45C prim D zs acc).FinB := by
  unfold step45C
  refine Comp.finB_bind (prim.finB_subC _ _) fun dr => ?_
  refine Comp.finB_bind (detB_gaussC prim _).finB fun ok => ?_
  rcases ok with _ | xs
  · exact Comp.finB_pure _
  refine Comp.finB_bind (Comp.finB_iterate (fun lam st => ?_) _ _) fun found => ?_
  · rcases st with _ | f
    · simp only [lamPass]
      finB_tac
    · exact Comp.finB_pure _
  rcases found with _ | ⟨lam, β₁, β₂⟩
  · exact Comp.finB_pure _
  · exact finB_yzComp prim D.1 _ _ _ _ _ _ _ _

/-! ### The outer phase -/

variable (P) in
/-- **One outer phase of `SingleSplit` has bounded space and finitely many outputs** (Definition
6.1, PDF pp. 45–46: every draw capped), when the recursive `Factor` calls have. -/
theorem finB_phaseC [StatedStepCosts prim.C]
    (hfac : ∀ m, (fac m).FinB) : (phaseC prim P fac).FinB :=
  Comp.finB_bind (Comp.finB_bindDC (finB_setupC prim P) fun D =>
    Comp.finB_bindDC (finB_step3C prim hfac D) fun _ => finB_step45C prim D _ _) fun _ =>
      Comp.finB_pure _

end PhaseC

end IntegerFactorization
