import IntegerFactorization.Sec6.DescentLawRootDet

/-!
# The program law of `DescentTree`: the loop, the final dispatch, the assembly (Sec. 6)

`descentS = rootPreS ++ [rootCheckS, rootBodyS]` (Sec6/DescentLawRoot.lean). The root trial loop is
the bounded iterate of the one-trial law (`while_ind`), as `stage_trialLoop`
(Sec6/DescentLawNode.lean); `stage_rootFinal` dispatches on the loop's outcome; `rootStage_all` is
the whole call.
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

section Core

variable (pp : ParamProgs)

/-- **The root trial loop** realizes the bounded iterate of the one-trial law (`while_ind` on the
variant `T - k`). -/
theorem stage_rootLoop {P : Params} (hE : NodeEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (r : RC) (hP : r.C.P = P) (hQ : QOK P r.q₀ r.rq) (hns : P.NonSkewed r.q₀ r.rq)
    (f : Frame) (hf : r.LoopInv (Caps.prog pp P.N) f) (hres : f.getSc FP.RN.res = 0)
    (hk : f.getSc FP.RN.k = 0) :
    Stage (PR pp) (rootLoopS (LIx pp)) f (r.LoopInv (Caps.prog pp P.N)) rlsView
      (Dist.iter (lsStepG (r.X.rootTrialCap (Caps.prog pp P.N) r.q₀))
        (lsContG ((Caps.prog pp P.N).Tn r.q₀ 2.75)) ((Caps.prog pp P.N).Tn r.q₀ 2.75)
        (rlsView f)) := by
  classical
  set cp := Caps.prog pp P.N with hcp
  set tr := r.X.rootTrialCap cp r.q₀ with htr
  set Tn := cp.Tn r.q₀ 2.75 with hTn
  let J : Frame → Prop := fun f' => r.LoopInv cp f' ∧ f'.getSc FP.RN.k ≤ f'.getSc FP.RN.T
  have hTreg : ∀ f', r.LoopInv cp f' → f'.getSc FP.RN.T = (Tn : ℤ) := fun f' h => h.2.1
  have hguard : ∀ f', J f' → (evalE f' (FP.andE (.eq (.var FP.RN.res) (.const 0))
      (.lt (.var FP.RN.k) (.var FP.RN.T))) ≠ 0 ↔ lsContG Tn (rlsView f')) := by
    rintro f' ⟨hl, -⟩
    have hT' := hTreg f' hl
    have hk0 : 0 ≤ f'.getSc FP.RN.k := hl.2.2.2.1
    rw [evalE_loopGuard]
    simp only [lsContG, rlsView_snd_none, hT']
    show _ ↔ _ ∧ (f'.getSc FP.RN.k).toNat < Tn
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hvalid : ∀ s, lsContG Tn s → (lsStepG tr s).Valid := by
    rintro ⟨k', o⟩ ⟨ho, hlt⟩
    simp only at ho hlt
    subst ho
    have hkf : f.getSc FP.RN.k < f.getSc FP.RN.T := by
      rw [hTreg f hf, hk]; exact_mod_cast (by omega : 0 < Tn)
    obtain ⟨d, -, -, hv, -⟩ := stage_rootTrial pp hE hF hpp r hP hQ hns f hf hres hkf
    have hlv : rlsView f = (0, none) := by simp [rlsView, hres, hk]
    rw [hlv] at hv
    simp only [lsStepG] at hv ⊢
    exact Dist.valid_map _ (Dist.valid_of_valid_map hv)
  have hμ0 : ∀ f', J f' → (f'.getSc FP.RN.T).toNat - (f'.getSc FP.RN.k).toNat = 0 →
      evalE f' (FP.andE (.eq (.var FP.RN.res) (.const 0))
        (.lt (.var FP.RN.k) (.var FP.RN.T))) = 0 := by
    intro f' hJ' h0
    by_contra hne
    have := ((evalE_loopGuard f').1 hne).2
    have hk0 : 0 ≤ f'.getSc FP.RN.k := hJ'.1.2.2.2.1
    omega
  have hbody : ∀ f', J f' → evalE f' (FP.andE (.eq (.var FP.RN.res) (.const 0))
        (.lt (.var FP.RN.k) (.var FP.RN.T))) ≠ 0 →
      Stage (PR pp) (.seq (FP.rootTrialS (LIx pp))
          (.assign FP.RN.k (.add (.var FP.RN.k) (.const 1)))) f'
        (fun f'' => J f'' ∧ (f''.getSc FP.RN.T).toNat - (f''.getSc FP.RN.k).toNat <
          (f'.getSc FP.RN.T).toNat - (f'.getSc FP.RN.k).toNat) rlsView
        (lsStepG tr (rlsView f')) := by
    intro f' hJ' hne
    obtain ⟨hres', hlt⟩ := (evalE_loopGuard f').1 hne
    have hl := hJ'.1
    have hT' := hTreg f' hl
    have hk0 : 0 ≤ f'.getSc FP.RN.k := hl.2.2.2.1
    refine (stage_rootTrial pp hE hF hpp r hP hQ hns f' hl hres' hlt).mono ?_
    rintro f'' ⟨hl'', hk''⟩
    have hT'' := hTreg f'' hl''
    refine ⟨⟨hl'', ?_⟩, ?_⟩
    · rw [hT'', hk'']; rw [hT'] at hlt; omega
    · rw [hT'', hk'', hT']; rw [hT'] at hlt; omega
  have hmain := Stage.while_ind (procs := PR pp) (c := FP.andE (.eq (.var FP.RN.res) (.const 0))
      (.lt (.var FP.RN.k) (.var FP.RN.T)))
    (body := .seq (FP.rootTrialS (LIx pp)) (.assign FP.RN.k (.add (.var FP.RN.k) (.const 1))))
    (J := J) (view := rlsView) (fun f' => (f'.getSc FP.RN.T).toNat - (f'.getSc FP.RN.k).toNat)
    (lsStepG tr) (lsContG Tn) hvalid hguard hμ0 hbody Tn f
    ⟨hf, by rw [hTreg f hf, hk]; omega⟩ (by rw [hTreg f hf, hk]; simp)
  exact hmain.mono fun f' h => h.1

theorem valid_finKR {P : Params} (hE : NodeEnv pp P) (r : RC) (hP : r.C.P = P) :
    ∀ o, (finKR r (Caps.prog pp P.N) o).Valid := by
  subst hP
  intro o
  cases o with
  | fail => exact Dist.valid_pure _
  | split g => exact Dist.valid_pure _
  | ok x =>
    exact Dist.valid_map _ (r.X.valid_rootAcceptG
      (r.X.valid_algNodeCap _ hE.capsRange.1 hE.capsRange.2 _) _)

/-- **After the loop** (`rootFinalS`): `rootAcceptS` on acceptance, `[1, g]` on a split, `[0]`. -/
theorem stage_rootFinal {P : Params} (hE : NodeEnv pp P) (hRE : RootEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (r : RC) (hP : r.C.P = P) (hQ : QOK P r.q₀ r.rq)
    (IH : ∀ ι' q' rq' H'' σ', QOK P q' rq' → ∀ Y : List ℤ,
      Stage (PR pp) ((PR pp).getD FP.Idx.algNode .skip)
        ((algFrame r.C r.q₀ r.c₁ r.c₂ ι' q' rq' H'' σ' r.C.P.J).setAr 0 Y) (fun _ => True)
        (fun f => f.getAr 0)
        ((r.X.algNodeCap (Caps.prog pp P.N) r.C.P.J ι' q' rq' H'' σ').map encodeAlgOut))
    (f : Frame) (hf : r.LoopInv (Caps.prog pp P.N) f) :
    Stage (PR pp) rootFinalS f (fun _ => True) (fun f => f.getAr 0)
      (finKR r (Caps.prog pp P.N) (lsOutG (rlsView f))) := by
  obtain ⟨hl, hT, hEr, hk0, hg0, hres, hacc, hspl⟩ := hf
  unfold rootFinalS
  refine Stage.ite ?_
  rcases hres with h0 | h1 | h2 | h3
  · have hc1 : ¬ evalE f (.eq (.var FP.RN.res) (.const 1)) ≠ 0 := by simp [evalE, h0]
    have hc3 : ¬ evalE f (.eq (.var FP.RN.res) (.const 3)) ≠ 0 := by simp [evalE, h0]
    rw [ite_eq_right hc1]
    refine Stage.ite ?_
    rw [ite_eq_right hc3]
    have hlo : lsOutG (rlsView f) = .fail := by simp [lsOutG, rlsView, h0]
    rw [hlo]
    have := stage_setOut pp f [.const 0] (by simp)
    simpa [evalE, finKR] using this
  · have hc1 : evalE f (.eq (.var FP.RN.res) (.const 1)) ≠ 0 := by simp [evalE, h1]
    rw [ite_eq_left hc1]
    have hlo : lsOutG (rlsView f) =
        .ok ((f.getSc FP.RN.a, f.getSc FP.RN.b), f.getSc FP.RN.nrat) := by
      simp [lsOutG, rlsView, h1]
    rw [hlo]
    exact stage_rootAccept pp hE hRE hF r hP IH _ f (hacc h1)
  · have hc1 : ¬ evalE f (.eq (.var FP.RN.res) (.const 1)) ≠ 0 := by simp [evalE, h2]
    have hc3 : ¬ evalE f (.eq (.var FP.RN.res) (.const 3)) ≠ 0 := by simp [evalE, h2]
    rw [ite_eq_right hc1]
    refine Stage.ite ?_
    rw [ite_eq_right hc3]
    have hlo : lsOutG (rlsView f) = .fail := by simp [lsOutG, rlsView, h2]
    rw [hlo]
    have := stage_setOut pp f [.const 0] (by simp)
    simpa [evalE, finKR] using this
  · have hc1 : ¬ evalE f (.eq (.var FP.RN.res) (.const 1)) ≠ 0 := by simp [evalE, h3]
    have hc3 : evalE f (.eq (.var FP.RN.res) (.const 3)) ≠ 0 := by simp [evalE, h3]
    rw [ite_eq_right hc1]
    refine Stage.ite ?_
    rw [ite_eq_left hc3]
    have hlo : lsOutG (rlsView f) = .split (f.getSc FP.RN.g).toNat := by
      simp [lsOutG, rlsView, h3]
    rw [hlo]
    have := stage_setOut pp f [.const 1, .var FP.RN.g] (by simp)
    simpa [evalE, finKR, Int.toNat_of_nonneg hg0] using this

/-- **Everything after the skew check** (`rootAfterS`): setup, loop, final. -/
theorem stage_rootAfter {P : Params} (hE : NodeEnv pp P) (hRE : RootEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (r : RC) (hP : r.C.P = P) (hQ : QOK P r.q₀ r.rq) (hns : P.NonSkewed r.q₀ r.rq)
    (IH : ∀ ι' q' rq' H'' σ', QOK P q' rq' → ∀ Y : List ℤ,
      Stage (PR pp) ((PR pp).getD FP.Idx.algNode .skip)
        ((algFrame r.C r.q₀ r.c₁ r.c₂ ι' q' rq' H'' σ' r.C.P.J).setAr 0 Y) (fun _ => True)
        (fun f => f.getAr 0)
        ((r.X.algNodeCap (Caps.prog pp P.N) r.C.P.J ι' q' rq' H'' σ').map encodeAlgOut))
    (f : Frame) (hf : r.Load f) (hg : 0 ≤ f.getSc FP.RN.g) :
    Stage (PR pp) (rootAfterS (LIx pp)) f (fun _ => True) (fun f => f.getAr 0)
      ((trialLoop ((Caps.prog pp P.N).Tn r.q₀ 2.75)
        (r.X.rootTrialCap (Caps.prog pp P.N) r.q₀)).bind (finKR r (Caps.prog pp P.N))) := by
  obtain ⟨f', hdet, hl', hres, hk⟩ := root_setup pp hE hRE r hP hQ f hf hg
  have hloop := stage_rootLoop pp hE hF hpp r hP hQ hns f' hl' hres hk
  have hseq := Stage.seq (K := fun s => finKR r (Caps.prog pp P.N) (lsOutG s))
    (fun s => valid_finKR pp hE r hP _) hloop
    (fun f'' hf'' => stage_rootFinal pp hE hRE hF hpp r hP hQ IH f'' hf'')
  have hfull := Stage.seqs_det [rootLoopS (LIx pp), rootFinalS] (by simp)
    (rootSetupS (LIx pp)) hdet hseq
  unfold rootAfterS
  refine hfull.congr ?_ ?_
  · subst hP
    refine Dist.valid_bind ?_ fun a _ => valid_finKR pp hE r rfl a
    exact valid_trialLoop _ (r.X.valid_rootTrialCap _ hE.capsRange.1 hE.capsRange.2 _)
  · intro φ
    have hlv : rlsView f' = (0, none) := by simp [rlsView, hres, hk]
    have := trialLoop_eq_iterG (r.X.rootTrialCap (Caps.prog pp P.N) r.q₀)
      ((Caps.prog pp P.N).Tn r.q₀ 2.75) ((Caps.prog pp P.N).Tn r.q₀ 2.75) 0 (by simp)
    rw [hlv]
    rw [Dist.expect_bind, Dist.expect_bind]
    have h2 := this (fun o => (finKR r (Caps.prog pp P.N) o).expect φ)
    rw [Dist.expect_map] at h2
    exact h2

/-- **The program law of `DescentTree`** (strong form), for a root prime `q₀ ∈ P₀(g₀, g₁)`. -/
theorem rootStage_all {P : Params} (hE : NodeEnv pp P) (hRE : RootEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m) (hpp : P = pp.toParams P.N)
    (r : RC) (hP : r.C.P = P) (hq : r.q₀ ∈ P.rootPrimes r.C.g₀ r.C.g₁)
    (hQ : QOK P r.q₀ r.rq) :
    Stage (PR pp) ((PR pp).getD FP.Idx.descent .skip) r.frame (fun _ => True)
      (fun f => f.getAr 0) (r.law (Caps.prog pp P.N)) := by
  have IH : ∀ ι' q' rq' H'' σ', QOK P q' rq' → ∀ Y : List ℤ,
      Stage (PR pp) ((PR pp).getD FP.Idx.algNode .skip)
        ((algFrame r.C r.q₀ r.c₁ r.c₂ ι' q' rq' H'' σ' r.C.P.J).setAr 0 Y) (fun _ => True)
        (fun f => f.getAr 0)
        ((r.X.algNodeCap (Caps.prog pp P.N) r.C.P.J ι' q' rq' H'' σ').map encodeAlgOut) :=
    by
      subst hP
      exact fun ι' q' rq' H'' σ' hQ' Y =>
        nodeStage_all pp hE hF hpp r.C.P.J
          ⟨r.C, r.c₁, r.c₂, r.q₀, ι', q', rq', H'', σ', r.C.P.J⟩ rfl rfl hQ' Y
  obtain ⟨f₁, hdet, hl, hg⟩ := root_prologue pp hE r hP hq
  rw [procs_descent, descentS_eq]
  refine Stage.seqs_det [rootCheckS (LIx pp), rootBodyS (LIx pp)] (by simp) _ hdet ?_
  show Stage (PR pp) (.seq (rootCheckS (LIx pp)) (rootBodyS (LIx pp))) f₁ _ _ _
  obtain ⟨f₂, hd2, hl2, hg2, htmp⟩ := root_nonskew pp hE r hP hQ f₁ hl
  refine Stage.seq_det hd2 ?_
  unfold rootBodyS
  refine Stage.ite ?_
  by_cases hns : P.NonSkewed r.q₀ r.rq
  · have hne : ¬ (evalE f₂ (FP.notE (FP.ix FP.RN.tmp (FP.C 0))) ≠ 0) := by
      simp [FP.notE, evalE, FP.ix, FP.C, htmp, hns]
    rw [ite_eq_right hne, RC.law_main r _ (by subst hP; exact hns)]
    exact stage_rootAfter pp hE hRE hF hpp r hP hQ hns IH f₂ hl2 (by rw [hg2]; exact hg)
  · have hne : evalE f₂ (FP.notE (FP.ix FP.RN.tmp (FP.C 0))) ≠ 0 := by
      simp [FP.notE, evalE, FP.ix, FP.C, htmp, hns]
    rw [ite_eq_left hne, RC.law_skew r _ (by subst hP; exact hns)]
    have := stage_setOut pp f₂ [.const 0] (by simp)
    simpa [evalE] using this

end Core

end IntegerFactorization
