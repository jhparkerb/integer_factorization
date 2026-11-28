import IntegerFactorization.Sec6.ProgLawPhase
import IntegerFactorization.Sec6.ProgLawProcs
import IntegerFactorization.Sec6.ProgLawSingleLoop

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
  have hmain : LawP (factorProgram pp).prog.procs
      (FP.singleSplitS (FP.entries pp (FP.stdLib pp))) (⟨[(N : ℤ)], []⟩ : Frame)
      (fun b => ∃ g : ℕ, b.getAr 0 = [(g : ℤ)] ∧ Proper N g) := by
    unfold FP.singleSplitS
    refine ss_pre pp K hpp N hN _ fun f hf => ?_
    refine lawP_seq (P1 := fun b => b.getSc 0 = (N : ℤ) ∧ b.getAr 0 = [] ∧
      (b.getSc 4 = 0 ∨ ∃ g : ℕ, b.getSc 4 = (g : ℤ) ∧ Proper N g)) ?_
      fun b hb => ss_end pp N hodd hnp hN b hb
    refine lawP_ite ?_
    by_cases hv : evalE f (FP.V FP.RS.valid) ≠ 0
    · rw [ite_eq_left hv]
      have hval : (pp.toParams N).Valid := hf.2.2.2.2.mp hv
      refine (ss_loop pp N hN (hph hval) f ⟨hf.1, rfl, hf.2.1, Or.inl hf.2.2.1⟩).mono ?_
      rintro b ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h3, h4⟩
    · rw [ite_eq_right hv]
      exact lawP_of_pure (lawEx_skip _ f) ⟨hf.1, hf.2.1, Or.inl hf.2.2.1⟩
  obtain ⟨d, hd, hA⟩ := hmain
  obtain ⟨T, S, hS⟩ := hd.map (fun f => f.getAr 0)
  refine ⟨d.map (fun f => f.getAr 0), T, S, ENNReal.natCast_lt_top S, ?_, ?_⟩
  · show LawSpec _ ((factorProgram pp).prog.procs.getD FP.Idx.singleSplit .skip) _ _ _ _ _
    rw [procs_singleSplit]
    exact hS
  · exact Dist.all_map_of_supp fun a ha => by
      obtain ⟨g, hg1, hg2⟩ := Dist.all_iff_supp.1 hA a ha
      exact ⟨g, hg1, hg2⟩

open Model in
/-- **`SingleSplit` program law, given `Factor` below `N`.** -/
theorem singleSplitP_lawSpec_of (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∀ N : ℕ, Nalg < N → Odd N → ¬ N.Prime →
      (∀ m, 2 ≤ m → m < N → FactorLawAt pp m) → SingleSplitAt pp N := by
  intro N hN hodd hnp hF
  exact singleSplitP_of_phaseTotal pp K hpp N hN hodd hnp
    (fun hv => phaseP_total pp K hpp N hN hodd hnp hv hF)

end IntegerFactorization
