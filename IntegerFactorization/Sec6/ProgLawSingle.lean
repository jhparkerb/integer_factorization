import IntegerFactorization.Sec6.ProgLawPhase
import IntegerFactorization.Sec6.ProgLawProcs

/-!
# The `SingleSplit` program law, with the induction hypothesis on `Factor`

`singleSplitP_lawSpec_of` is `singleSplitP_lawSpec` (Sec6/ProgLaw.lean) with the hypothesis that
the law of `Factor` is known below `N` (it is needed only to run the phase, `phaseP_total`).
-/

namespace IntegerFactorization

open Model IntegerFactorization.Phase
open scoped ENNReal

/-- The `SingleSplit` law at one input `N` (the conclusion of `singleSplitP_lawSpec` for `N`). -/
def SingleSplitAt (pp : ParamProgs) (N : ℕ) : Prop :=
  ∃ (d : Dist (List ℤ)) (T S : ℝ≥0∞), S < ⊤ ∧
    LawSpec (factorProgram pp).singleSplitP.procs
      ((factorProgram pp).singleSplitP.procs.getD (factorProgram pp).singleSplitP.main .skip)
      ⟨[(N : ℤ)], []⟩ (fun o => o.fr.getAr 0) d T S ∧
    d.All fun o => ∃ g : ℕ, o = [(g : ℤ)] ∧ Proper N g

/-- **`SingleSplit` from the totality of one phase.** The program `singleSplitS`
(Sec6/FactorProgramProcs.lean): `params` leaf (`params_spec`), then, if `ParamsValid(N)`, a loop of
at most `⌈3 L̂₁⌉` phase calls (each realizing a law by the hypothesis `hph`; the loop stops at the
first verified proper divisor), then trial division `3, 5, …, N − 2` if none was found
(`lawEx_trialDivP`; an odd composite `N` has a divisor in `[3, √N] ⊆ [3, N − 2]`), then
`push dd`. The output is a verified proper divisor on every run, whatever the phase returns, and
the space is finite since every phase halts. Sub-lemmas: the phase loop as a `lawEx_while_fin`
over the abstract state `(k, dd)` (the phase output enters only through the verified `dd`), the
trial-division tail, the assembly of the `seq`s. -/
theorem singleSplitP_of_phaseTotal (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K)
    (N : ℕ) (hN : Nalg < N) (hodd : Odd N) (hnp : ¬ N.Prime)
    (hph : (pp.toParams N).Valid →
      ∃ (d : Dist (List ℤ)) (T S : ℝ≥0∞), S < ⊤ ∧
        LawSpec (factorProgram pp).phaseP.procs
          ((factorProgram pp).phaseP.procs.getD (factorProgram pp).phaseP.main .skip)
          ⟨[(N : ℤ)], []⟩ (fun o => o.fr.getAr 0) d T S) :
    SingleSplitAt pp N := by
  sorry

open Model in
/-- **`SingleSplit` program law, given `Factor` below `N`.** -/
theorem singleSplitP_lawSpec_of (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∀ N : ℕ, Nalg < N → Odd N → ¬ N.Prime →
      (∀ m, 2 ≤ m → m < N → FactorLawAt pp m) → SingleSplitAt pp N := by
  intro N hN hodd hnp hF
  exact singleSplitP_of_phaseTotal pp K hpp N hN hodd hnp
    (fun hv => phaseP_total pp K hpp N hN hodd hnp hv hF)

end IntegerFactorization
