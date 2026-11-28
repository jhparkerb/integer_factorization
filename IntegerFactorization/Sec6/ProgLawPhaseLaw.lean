import IntegerFactorization.Sec6.Machine
import IntegerFactorization.Sec6.Phase
import IntegerFactorization.Sec6.DescentLawProg
import IntegerFactorization.Sec6.DescentLawUtil
import IntegerFactorization.Sec6.LeafSpecs

/-!
# Skeleton of the outer-phase program law (`phaseP_lawSpec_of`)

Decomposition of `phaseP_lawSpec_of` (Sec6/ProgLawPhase.lean) into the sub-lemmas of the plan
(`phaseS`, Sec6/FactorProgramProcs.lean lines 512–560; paper.pdf §4.5, §6, Theorem 6.3, and
`Phase.outerPhase`, Sec6/Phase.lean):

1. `phaseSetup_law`  — `phaseSetupS` vs `Phase.setupLaw` (Steps 1–2).
2. `phaseStep_law`   — one `phaseStepS` vs the step kernel `stepLaw` (Step 3(a) + one trial).
3. `phaseTrial_law`  — `phaseTrialS` vs `Phase.trialLaw` (Step 3(b–c)).
4. `phaseLoop_law`   — the capped trial loop vs `scanLaw` (iterate of the step kernel).
5. `phaseFinish_law` — `phaseFinishS` (Steps 4–5): zero error, and on a good setup a valid
   `(T, Y)` pair.
6. `phase_assemble`  — glue (setup, loop, finish) into the `LawSpec` on `phaseS`.
7. `phase_close_002` — the numeric budget: all capped-draw losses are `≤ 0.02`.
8. the top theorem `phaseP_lawSpec_of` (Sec6/ProgLawPhase.lean).

**Resolved (owner-approved change, finisher parameter; made randomized 2026-11-28).** Formerly
`Phase.finish` used `Phase.kernel3` (`h.choose`) and `Phase.sqrtPoly` (`h.choose`), while the
program runs the leaves `kernel3_spec` / `lemma_5_2_alg`, whose outputs are only *some admissible*
values (see the docstring of `FP.FactorLib.kernel3`), so `outerPhase.success` depended on a choice
the program never sees. `Phase.finish`/`Phase.outerPhase` are now parametrized by a finisher `fin`
(`Phase.Finisher`) with admissibility `Phase.Admissible`, and `step_6_3_abstract_036` holds for
*every* admissible `fin`. The finisher is **randomized, as in the paper** (Steps 4–5: Gaussian
elimination; Lemma 5.2's randomized square root): `Finisher.kernel`/`.sqrt` return
`Dist (Option …)`, `Admissible` is support-wise (every `some` in the support is correct; whenever a
correct value exists the support has no `none`), and `Blind.finish`/`scan`/`run`/`outcome` are
`Dist`-valued (the finish `Dist` is bound once, after `R` accepts). The `0.36` bound only uses
good setups (`step_6_3_finish` via `Blind.FinishSpec`, support-wise in `(T, Y)`) and bounds bad
setups below by `0`, so it is choice-independent: for a good setup the proper mass is the same for
any valid `(T, Y)` (`Blind.step_dixon`, which holds for every `(T, Y)` and is integrated against
the finisher's coins). `phaseP_lawSpec_of` reads `∃ fin, Admissible fin ∧ …`: the witness is the
point-mass finisher induced by the program's own (deterministic) leaves
(`canonicalFinisher_admissible` gives a canonical admissible witness), so the last clause compares
the program with `outerPhase … fin` for that same `fin`. The sub-lemmas below are unchanged (they
are about `Setup`/`Mcap`, not `fin`).
-/

namespace IntegerFactorization

open Model Real IntegerFactorization.Phase
open scoped ENNReal

namespace PhaseLaw

/-! ### Data words and the loss budgets -/

/-- The three output arrays `(0, 1, 2)` of `phaseSetupS`, for a setup outcome: `[0]` restart,
`[1, g]` early proper split, `[2]` done with the setup word; the parameter word is always
returned, the setup word only on `ok`. -/
noncomputable def encSetup {P : Params} : SetupOut (Setup P) → List ℤ × List ℤ × List ℤ
  | .restart => ([0], [], FP.paramWord P)
  | .early g => ([1, (g : ℤ)], [], FP.paramWord P)
  | .ok σ => ([2], FP.setupWord σ, FP.paramWord P)

/-- The output word of `phaseTrialS`: `[0]` reject, `[1, g]` split, `2 :: relation word`. -/
def encTrial : TrialOut PRel → List ℤ
  | .reject => [0]
  | .split g => [1, (g : ℤ)]
  | .accept r => 2 :: FP.relWord r

/-- Total-variation loss of the capped draws of Steps 1–2: four capped samplers (`gbox`, `irrF3`,
two `palg`, each timing out with probability `≤ e^{-5 (ln N)²}`) and the `2 L_ch` capped character
draws (`≤ L_N(1/3, −1)` each, `lemma_5_1_3_sampler`). -/
noncomputable def setupLoss (P : Params) : ℝ :=
  4 * exp (-5 * log P.N ^ 2) + 2 * (Lch P : ℝ) * L13 P.N (-1)

/-- Loss of one trial: `2 r₀` descents, each within `descentCapLoss N` (`descentP_lawSpec`). -/
noncomputable def trialLoss (P : Params) : ℝ := 2 * (P.r0 : ℝ) * descentCapLoss P.N

/-- Loss of one step of the trial loop: the capped `unif` draw (`capDelta N`) and one trial. -/
noncomputable def stepLoss (P : Params) : ℝ := capDelta P.N + trialLoss P

/-! ### The trial loop as an abstract state machine -/

/-- The loop state read from a frame of `phaseS`: `st`, `m`, `acc`, the output array, and the
accumulators `wacc`, `zacc`, `rels`. -/
structure LoopSt where
  st : ℤ
  m : ℤ
  acc : ℤ
  out : List ℤ
  wacc : List ℤ
  zacc : List ℤ
  rels : List ℤ

/-- Read the loop state off a frame. -/
def readLoop (fr : Frame) : LoopSt :=
  ⟨fr.getSc FP.RO.st, fr.getSc FP.RO.m, fr.getSc FP.RO.acc, fr.getAr 0, fr.getAr FP.RO.wacc,
    fr.getAr FP.RO.zacc, fr.getAr FP.RO.rels⟩

/-- **The step kernel** (`Blind.scan`, one element): `z ∼ Unif{1, …, N − 1}`; if `gcd(z, N) > 1`
output it and stop; else the trial on `w = z²`: a split stops with its value, a reject continues,
an accept stores `w`, `z` and the relation word. `m` is incremented in every case. -/
noncomputable def stepLaw {P : Params} (σ : Setup P) (s : LoopSt) : Dist LoopSt :=
  Dist.bind (Dist.uniform (Finset.Icc 1 (P.N - 1))) fun z =>
    if 1 < Nat.gcd z P.N then
      Dist.pure { s with out := [(Nat.gcd z P.N : ℤ)], st := 1, m := s.m + 1 }
    else
      Dist.bind (trialLaw σ ((z : ZMod P.N) ^ 2)) fun t =>
        match t with
        | .split g => Dist.pure { s with out := [(g : ℤ)], st := 1, m := s.m + 1 }
        | .reject => Dist.pure { s with m := s.m + 1 }
        | .accept r =>
          Dist.pure { s with
            wacc := s.wacc ++ [(((z : ZMod P.N) ^ 2).val : ℤ)], zacc := s.zacc ++ [(z : ℤ)],
            rels := s.rels ++ ((FP.relWord r).length : ℤ) :: FP.relWord r,
            acc := s.acc + 1, m := s.m + 1 }

/-- The loop `while (st = 0 ∧ m < Mc ∧ acc < R) step`, unrolled `n` times. -/
noncomputable def scanLaw {P : Params} (σ : Setup P) (Mc R : ℤ) : ℕ → LoopSt → Dist LoopSt
  | 0, s => Dist.pure s
  | n + 1, s =>
    if s.st = 0 ∧ s.m < Mc ∧ s.acc < R then Dist.bind (stepLaw σ s) (scanLaw σ Mc R n)
    else Dist.pure s

/-- The registers of `phaseS` that the trial loop reads and does not write, as they stand when the
loop is entered (and at every iteration): `N`, `K = N − 1`, the draw cap, the setup and parameter
words, `Mc = M_cap`, `R = R_tot`, and the empty array `nil`. -/
def LoopWF {P : Params} (σ : Setup P) (fr : Frame) : Prop :=
  fr.getSc FP.RO.N = (P.N : ℤ) ∧ fr.getSc FP.RO.K = (P.N : ℤ) - 1 ∧
  fr.getSc FP.RO.cap = (FP.paramWord P).getD FP.PW.drawCap 0 ∧
  fr.getAr FP.RO.sw = FP.setupWord σ ∧ fr.getAr FP.RO.prm = FP.paramWord P ∧
  fr.getAr FP.RO.nil = [] ∧
  fr.getSc FP.RO.Mc = (Mcap σ : ℤ) ∧ fr.getSc FP.RO.R = (Rtot σ : ℤ)

/-- A good-enough setup: the hypotheses under which the descents of a trial are within
`descentCapLoss` of the abstract descent (`descentP_lawSpec`). -/
def SetupOK {P : Params} (σ : Setup P) : Prop :=
  σ.C.Hyp ∧ σ.c₁ ∈ σ.C.LNBt ∧ σ.c₂ ∈ σ.C.LNBt

/-! ### 1. Steps 1–2 -/

/-- **Sub-lemma 1 (Steps 1–2, D6.1; paper.pdf §6 Def. 6.1 Steps 1–2).** Running `phaseSetupS` on
`[N]` realizes a law on `(array 0, array 1, array 2)` within `setupLoss` of the image of
`Phase.setupLaw P palg` under `encSetup`, for a sampler law `palg` (the output law of the program's
`palg` leaf conditioned on no timeout; `Lemma 4.2(2)` gives `C.SamplerLaw (palg C)` on every `C`
with `C.Hyp`). Leaf specs used: `params`, `gbox`, `irrF3`, `palg`, `gates`, `ich`. -/
theorem phaseSetup_law (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      ∃ (palg : (C : PolyCtx) → Dist C.Vec) (hpalg : ∀ C, (palg C).Valid)
        (d : Dist (List ℤ × List ℤ × List ℤ)) (T S : ℝ≥0∞), S < ⊤ ∧
        (∀ C : PolyCtx, C.P = pp.toParams N → C.Hyp → C.SamplerLaw (palg C)) ∧
        LawSpec (factorProgram pp).phaseP.procs
          ((factorProgram pp).phaseP.procs.getD FP.Idx.phaseSetup .skip)
          ⟨[(N : ℤ)], []⟩ (fun o => (o.fr.getAr 0, o.fr.getAr 1, o.fr.getAr 2)) d T S ∧
        Prob.Close d ((setupLaw (pp.toParams N) palg).map encSetup)
          (setupLoss (pp.toParams N)) := by
  sorry

/-! ### 3. One trial -/

/-- **Sub-lemma 3 (Step 3(b–c); paper.pdf §6 Def. 6.1 Step 3, §4.5 descent, Thm 6.3).**
`phaseTrialS` on a unit `w` and a setup word `σ` with the descent hypotheses realizes a law within
`trialLoss` of `Phase.trialLaw σ w` (under `encTrial`): Lagrange–Gauss (`lg`), two gcd gates, the
range check, `Factor` on `x₁, y₁` (zero error, `hF`), `relCheck`, and the `2 r₀` descents, each
within `descentCapLoss N` of `DescCtx.descentTree` (`descentP_lawSpec`, `Prob.close_bind_supp`
accumulated over `DOut.seqList`). -/
theorem phaseTrial_law (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      (∀ m, 2 ≤ m → m < N → FactorLawAt pp m) →
      ∀ σ : Setup (pp.toParams N), SetupOK σ → ∀ w : ZMod (pp.toParams N).N,
        Nat.gcd w.val (pp.toParams N).N = 1 →
        ∃ (d : Dist (List ℤ)) (T S : ℝ≥0∞), S < ⊤ ∧
          LawSpec (factorProgram pp).phaseP.procs
            ((factorProgram pp).phaseP.procs.getD FP.Idx.phaseTrial .skip)
            ⟨[((pp.toParams N).N : ℤ), (w.val : ℤ)],
              [[], FP.setupWord σ, FP.paramWord (pp.toParams N)]⟩
            (fun o => o.fr.getAr 0) d T S ∧
          Prob.Close d ((trialLaw σ w).map encTrial) (trialLoss (pp.toParams N)) := by
  sorry

/-! ### 2. One step, 4. the loop -/

/-- **Sub-lemma 2 (Step 3(a) and one trial).** One `phaseStepS` from a frame with `LoopWF σ` and
a running loop (`st = 0 ∧ m < Mc ∧ acc < R`) realizes, on the loop state, a law within `stepLoss`
of `stepLaw σ`: the capped `unif` draw (`Dist.timeout`, `capDelta`), the gcd gate, `w = z² mod N`,
and one `phaseTrialS` (sub-lemma 3). -/
theorem phaseStep_law (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      (∀ m, 2 ≤ m → m < N → FactorLawAt pp m) →
      ∀ σ : Setup (pp.toParams N), SetupOK σ → ∀ fr : Frame, LoopWF σ fr →
        fr.getSc FP.RO.st = 0 → fr.getSc FP.RO.m < fr.getSc FP.RO.Mc →
        fr.getSc FP.RO.acc < fr.getSc FP.RO.R →
        ∃ (d : Dist LoopSt) (T S : ℝ≥0∞), S < ⊤ ∧
          LawSpec (factorProgram pp).phaseP.procs FP.phaseStepS fr (fun o => readLoop o.fr) d T S ∧
          Prob.Close d (stepLaw σ (readLoop fr)) (stepLoss (pp.toParams N)) := by
  sorry

/-- **Sub-lemma 4 (the capped trial loop, `Blind.scan` up to `M_cap` trials).** The loop of
`phaseS` from a frame with `LoopWF σ` and a running state realizes a law within `M_cap · stepLoss`
of `scanLaw σ Mc R Mc` (at most `M_cap` iterations, `m` increases by one per iteration):
`lawSpec_while` over `(m, acc, wacc, zacc, rels)` with `Prob.close_bind_supp`. -/
theorem phaseLoop_law (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      (∀ m, 2 ≤ m → m < N → FactorLawAt pp m) →
      ∀ σ : Setup (pp.toParams N), SetupOK σ → ∀ fr : Frame, LoopWF σ fr →
        fr.getSc FP.RO.st = 0 →
        ∃ (d : Dist LoopSt) (T S : ℝ≥0∞), S < ⊤ ∧
          LawSpec (factorProgram pp).phaseP.procs
            (.while (FP.andE (.eq (FP.V FP.RO.st) (FP.C 0))
              (FP.andE (.lt (FP.V FP.RO.m) (FP.V FP.RO.Mc))
                (.lt (FP.V FP.RO.acc) (FP.V FP.RO.R)))) FP.phaseStepS) fr
            (fun o => readLoop o.fr) d T S ∧
          Prob.Close d (scanLaw σ (Mcap σ) (Rtot σ) (Mcap σ) (readLoop fr))
            ((Mcap σ : ℝ) * stepLoss (pp.toParams N)) := by
  sorry

/-! ### 5. Steps 4–5 -/

/-- **Sub-lemma 5 (Steps 4–5, `Phase.finish` and `Blind.outcome`; paper.pdf §6 Def. 6.1 Step 4,
Thm 6.3).** `phaseFinishS` on `R_tot` accepted relations (any setup `σ`, any accepted list `L`
of `(w, z, rel)` with unit `w`) halts (finite space) and has zero error: its output is `[]` or `[g]`
with `g` proper. On a good setup it is `[g]` exactly when the proper gcd of a valid `(T, Y)`
(`Y² = ∏_T w`, `T` nonempty) is proper — in the form: there are such `T, Y` with output
`[g]`, `g = gcd(∏_T z − Y, N)` proper, or `[]` with that gcd not proper. -/
theorem phaseFinish_law (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → Odd N →
      ∀ σ : Setup (pp.toParams N) , ∀ fr : Frame, LoopWF σ fr →
        ∃ (d : Dist (List ℤ)) (T S : ℝ≥0∞), S < ⊤ ∧
          LawSpec (factorProgram pp).phaseP.procs
            ((factorProgram pp).phaseP.procs.getD FP.Idx.phaseFinish .skip)
            ⟨[(N : ℤ), fr.getSc FP.RO.R],
              [[], FP.setupWord σ, FP.paramWord (pp.toParams N), fr.getAr FP.RO.wacc,
                fr.getAr FP.RO.zacc, fr.getAr FP.RO.rels]⟩
            (fun o => o.fr.getAr 0) d T S ∧
          d.All (fun o => o = [] ∨ ∃ g : ℕ, o = [(g : ℤ)] ∧ Proper N g) := by
  sorry

/-! ### 7. The numeric budget -/

/-- **Sub-lemma 7 (`0.02`, numeric; paper.pdf Thm 6.3, "the capped draws lose `o(1)`").** For
large `N`, the total loss of the capped draws is at most `0.02` for every setup:
`setupLoss + M_cap (capDelta + 2 r₀ · descentCapLoss) ≤ 0.02`. Checked by hand:
`M_cap ≤ R_tot · Mcf`,
`R_tot ≤ 6 + (B + 1) + 2 (B + 1)² + 2 L_ch`, `B ≈ e^{18 Λ̂}`, `Mcf ≈ 16 e^{3.1 Λ̂}`,
`r₀ = ⌈3 Υ̂ / 2⌉`,
so `M_cap · r₀ ≤ N^{O(1)}` while `descentCapLoss N = e^{-(ln N)²}`; and
`Lch · L13(N, −1) = O((ln N)² e^{-Λ}) → 0`. -/
theorem phase_close_002 (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ σ : Setup (pp.toParams N),
      setupLoss (pp.toParams N) + (Mcap σ : ℝ) * stepLoss (pp.toParams N) ≤ 0.02 := by
  sorry

end PhaseLaw

end IntegerFactorization
