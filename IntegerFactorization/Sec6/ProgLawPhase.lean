import IntegerFactorization.Sec6.Machine
import IntegerFactorization.Sec6.Phase
import IntegerFactorization.Sec6.DescentLawProg
import IntegerFactorization.Sec6.DescentLawUtil

/-!
# The outer-phase program laws, with the induction hypothesis on `Factor`

`phaseP_lawSpec_of` and `phaseP_total` are the program laws of `phaseS` (one outer phase of
`SingleSplit`) with the extra hypothesis `∀ m, 2 ≤ m → m < N → FactorLawAt pp m`: the descent
called by the phase calls `Factor` only on integers below `N`, and `factorP_lawSpec` is proved by
strong induction on `N` (Sec6/ProgLawFactor.lean), so these two cannot take `factorP_lawSpec` as a
given. The original statements `phaseP_lawSpec` (Sec6/ProgLaw.lean) are derived from these two and
`factorP_lawSpec`.
-/

namespace IntegerFactorization

open Model IntegerFactorization.Phase
open scoped ENNReal

open Model in
/-- **Outer-phase program law, tied to `Phase.outerPhase`, given `Factor` below `N`.** Exactly
`phaseP_lawSpec` (Sec6/ProgLaw.lean) with the hypothesis that the law of `Factor` is known on every
`2 ≤ m < N` (used by the descent through `FactorPos`; this is the `hF` of `descentP_lawSpec`).

Sub-lemmas to be proved (all of the `LawSpec` calculus on `phaseS`, Sec6/FactorProgramProcs.lean
lines 516–560, with the leaf calls of Sec6/LeafSpecs.lean and `descentP_lawSpec`):
setup (`phaseSetupS` vs `Phase.setupLaw`),
the trial loop `phaseStepS` (`Blind.scan`, capped `unif`),
`phaseTrialS`, `phaseFinishS`, and the `0.02` closeness through `Prob.Close`. -/
theorem phaseP_lawSpec_of (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → Odd N → ¬ N.Prime → ¬ IsPrimePow N →
      (∀ p, p.Prime → p ∣ N → (pp.toParams N).B < p) →
      (∀ m, 2 ≤ m → m < N → FactorLawAt pp m) →
      ∀ [NeZero (pp.toParams N).N],
      ∃ (palg : (C : PolyCtx) → Dist C.Vec) (hpalg : ∀ C, (palg C).Valid)
        (fin : Finisher (pp.toParams N)) (d : Dist (List ℤ)) (T S : ℝ≥0∞),
        (∀ C : PolyCtx, C.P = pp.toParams N → C.Hyp → C.SamplerLaw (palg C)) ∧
        Admissible fin ∧
        LawSpec (factorProgram pp).phaseP.procs
          ((factorProgram pp).phaseP.procs.getD (factorProgram pp).phaseP.main .skip)
          ⟨[(N : ℤ)], []⟩ (fun o => o.fr.getAr 0) d T S ∧
        (d.All fun o => o = [] ∨ ∃ g : ℕ, o = [(g : ℤ)] ∧ Proper N g) ∧
        (outerPhase (pp.toParams N) palg hpalg fin).success - 0.02 ≤
          d.prob fun o => ∃ g : ℕ, o = [(g : ℤ)] ∧ Proper N g := by
  sorry

open Model in
/-- **Totality of one outer phase.** For every odd composite `N > N_alg` with `ParamsValid(N)`
(the only inputs on which `SingleSplit` runs a phase), the phase `phaseS` halts on every coin
sequence (all draws are capped, the descent has fuel `⌈J/2⌉`, `Factor` is total below `N`) and so
has *some* law `d` with finite worst-case space. Nothing is claimed about the output: this is what
`SingleSplit` needs on the inputs (prime powers, small prime factors, `N < N₁`) outside the
hypotheses of `phaseP_lawSpec_of`, where its trial-division fallback keeps the output exact. -/
theorem phaseP_total (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∀ N : ℕ, Nalg < N → Odd N → ¬ N.Prime → (pp.toParams N).Valid →
      (∀ m, 2 ≤ m → m < N → FactorLawAt pp m) →
      ∃ (d : Dist (List ℤ)) (T S : ℝ≥0∞), S < ⊤ ∧
        LawSpec (factorProgram pp).phaseP.procs
          ((factorProgram pp).phaseP.procs.getD (factorProgram pp).phaseP.main .skip)
          ⟨[(N : ℤ)], []⟩ (fun o => o.fr.getAr 0) d T S := by
  sorry

end IntegerFactorization
