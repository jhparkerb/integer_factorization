module

public import IntegerFactorization.Sec6.SpaceFinPhase

@[expose] public section

/-!
# The worst-case workspace of `Factor(N)` is finite (PDF p. 47)

Step 2 of the proof of Theorem 1.1 (PDF p. 47): "`C_sp := max(1, max_{2≤M≤N₀} S_M(M))` (finite
and effective by Step 1)". Every draw of an outer phase is capped (PDF p. 45: "capping every
elementary uniform-integer draw at `⌈10(L̂₁+1)²⌉` attempts", and the caps of Lemma 4.3,
Definition 4.5 and Lemma 5.1(3)), so on every coin sequence each step runs in a bounded space
with an output among finitely many values; the race's space is the supremum of its phases' and
the background thread's (`RaceAdmissible`).

The judgment is `Comp.FinB` (Sec6/SpaceFinBase.lean: on every coin sequence, returns a value in
space
`≤ B` with an output in a finite set); one outer phase is `FinB` when the recursive `Factor`
calls are (`PhaseC.finB_phaseC`, Sec6/SpaceFinPhase.lean). Here: the race, `SingleSplit`, the
search for `d*` and the worklist, and `Factor(N)` by strong induction on `N` (the outer phases
inside `Factor(N)` call `Factor(m)` only for `m < N`, `facBelow`).
-/

open scoped _root_.IntegerFactorization.Comp

namespace IntegerFactorization

namespace Primitives

variable (prim : Primitives)

theorem finB_trialDivC (n : ℕ) (ts : List ℕ) : (prim.trialDivC n ts).FinB := by
  unfold trialDivC
  refine Comp.finB_iterate (fun t s => ?_) _ _
  rcases s with _ | d
  · show (prim.dvdC t n >>=ᶜ fun b => Comp.pure (if b then some t else none)).FinB
    exact Comp.finB_bind (prim.finB_dvdC _ _) fun _ => Comp.finB_pure _
  · exact Comp.finB_pure _

theorem finB_minDivC (n : ℕ) : (prim.minDivC n).FinB :=
  Comp.finB_bind (prim.finB_trialDivC _ _) fun _ => Comp.finB_pure _

theorem finB_bgC (n : ℕ) : (prim.bgC n).FinB :=
  Comp.finB_bind (prim.finB_trialDivC _ _) fun _ => Comp.finB_pure _

theorem finB_strip2C (N : ℕ) : (prim.strip2C N).FinB := by
  unfold strip2C
  refine Comp.finB_bind (Comp.finB_iterate (fun u s => ?_) _ _) fun _ => Comp.finB_pure _
  obtain ⟨m, v, _ | _⟩ := s
  · show (prim.divC m 2 >>=ᶜ fun qr =>
      Comp.pure (if qr.2 = 0 then (qr.1.toNat, v + 1, false) else (m, v, true))).FinB
    exact Comp.finB_bind (prim.finB_divC _ _) fun _ => Comp.finB_pure _
  · exact Comp.finB_pure _

theorem finB_ppExtC (N1 : ℕ) : (prim.ppExtC N1).FinB := by
  unfold ppExtC ppPass; finB_tac

theorem finB_finishC (N : ℕ) (ps : List ℕ) : (prim.finishC N ps).FinB := by
  unfold finishC finishLC aksPass mulPowPass; finB_tac

theorem finB_baseC (N : ℕ) : (prim.baseC N).FinB := by
  unfold baseC
  refine Comp.finB_bind (Comp.finB_iterate (fun u s => ?_) _ _) fun _ => prim.finB_finishC _ _
  unfold basePass
  split
  · exact Comp.finB_pure _
  · exact Comp.finB_bind (prim.finB_trialDivC _ _) fun _ => Comp.finB_pure _

variable {fac : ℕ → Comp (List (ℕ × ℕ))}

/-- **`SingleSplit(N)` has bounded space and finitely many outputs** when the recursive `Factor`
calls have: the fallback is trial division; the race's space is at most the sum of the largest
phase space and the background thread's (`finB_race`). -/
theorem finB_singleSplitC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).FinB)
    {N : ℕ} (hN : Nalg < N) : (prim.singleSplitC fac N).FinB := by
  unfold singleSplitC paramsC
  refine Comp.finB_bind (prim.detB_paramsCoreC (N := N) (E := lg N)
    ⟨hN, one_le_lg N, LapCost.lt_two_pow_lg N⟩).finB fun pv => ?_
  split
  · exact finB_race (PhaseC.finB_phaseC prim _ hfac) (prim.finB_bgC N)
  · exact prim.finB_minDivC N

theorem finB_findDivC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).FinB)
    (N2 : ℕ) : (prim.findDivC fac N2).FinB := by
  unfold findDivC
  split_ifs with hNa
  · exact prim.finB_minDivC N2
  · refine Comp.finB_bind
      ((prim.detB_paramBCore (N := N2) (E := lg N2)
        ⟨by omega, one_le_lg N2, LapCost.lt_two_pow_lg N2⟩).finB) fun B =>
      Comp.finB_bind (prim.finB_trialDivC _ _) fun o => ?_
    rcases o with _ | d
    · refine prim.finB_singleSplitC (fun m => ?_) (N := N2) (by omega)
      split
      · exact hfac m
      · exact Comp.finB_pure _
    · exact Comp.finB_pure _

/-- **The worklist** (one popped item and its pushed copies) has bounded space and finitely many
outputs, by strong induction on the item (`k₂` pairs of copies, each strictly smaller). -/
theorem finB_procC [StatedStepCosts prim.C]
    (hfac : ∀ m, (fac m).FinB) : ∀ N1, (prim.procC fac N1).FinB := by
  intro N1
  induction N1 using Nat.strong_induction_on with
  | _ N1 ih =>
  rw [procC]
  split_ifs with h3
  · refine Comp.finB_bind (prim.finB_ppExtC _) fun x => ?_
    split_ifs with hx
    · refine Comp.finB_bind (DetCost.finB_run _) fun isP => ?_
      split_ifs
      · exact Comp.finB_pure _
      · refine Comp.finB_bind (prim.finB_findDivC hfac _) fun d =>
          Comp.finB_bind (prim.finB_dvdC _ _) fun ok => ?_
        split_ifs with hd
        · exact Comp.finB_iterate (fun _ _ => Comp.finB_bind (ih d (by omega)) fun _ =>
            Comp.finB_bind (ih _ (lt_of_lt_of_le (Nat.div_lt_self (by omega) hd.1) hx.2))
              fun _ => Comp.finB_pure _) _ _
        · exact Comp.finB_pure _
    · exact Comp.finB_pure _
  · exact Comp.finB_pure _

/-- **`Factor(N)` has bounded space and finitely many outputs**, for every `N`, by strong
induction on `N`: the outer phases inside `Factor(N)` call `Factor(m)` for `m < N` only
(`facBelow`). -/
theorem finB_factorC [StatedStepCosts prim.C] : ∀ N, (prim.factorC N).FinB := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  have hfac : ∀ m, (prim.facBelow N m).FinB := by
    intro m
    unfold facBelow
    split_ifs with h
    · exact ih m h
    · exact Comp.finB_pure _
  rw [factorC_eq]
  split_ifs
  · exact prim.finB_baseC N
  · exact Comp.finB_bind (prim.finB_strip2C N) fun s =>
      Comp.finB_bind (prim.finB_procC hfac _) fun O => prim.finB_finishC _ _

/-- **The worst-case workspace of `Factor(N)` is finite**, for every `N`. -/
theorem worstSpace_factorC_lt_top [StatedStepCosts prim.C]
    (N : ℕ) : (prim.factorC N).worstSpace < ⊤ :=
  (prim.finB_factorC N).worstSpace_lt_top

/-- **The worst-case workspace of `SingleSplit(N₂)` inside `Factor` is finite**, for every
`N₂ > Nalg` (the recursive `Factor` is `Factor(m)` for `m < N₂`, `findDivC`). -/
theorem worstSpace_singleSplitC_lt_top [StatedStepCosts prim.C] {N₂ : ℕ} (hN : Nalg < N₂) :
    (prim.singleSplitC (prim.facBelow N₂) N₂).worstSpace < ⊤ := by
  refine (prim.finB_singleSplitC (fun m => ?_) hN).worstSpace_lt_top
  unfold facBelow
  split_ifs
  · exact prim.finB_factorC m
  · exact Comp.finB_pure _

end Primitives

end IntegerFactorization
