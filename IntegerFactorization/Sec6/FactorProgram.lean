import IntegerFactorization.Sec6.FactorProgramProcs
import IntegerFactorization.Sec3.Algorithms

/-!
# The factoring program, part 3: assembly (items D4.5, D6.1)

The procedure table of `factorProgram` (Sec6/Machine.lean): the 18 procedures of
Sec6/FactorProgramProcs.lean and Sec6/FactorProgramBase.lean at indices `0 … 17`, followed by the
leaf libraries linked by `FP.linkLibs` (each relocated by `Stmt.shiftCalls`), in the order of
`FP.FactorLib.progs`.

`stdLib pp` supplies the leaves. Those whose specifying lemma has a convention-(A) input of fixed
length are chosen from the lemma (`Classical.choose`): `lg` (`prop_2_3_1_cost`), `nonSkew` and
`boxProp` (`lemma_3_6_2_alg`); `E_q` is `pp.Ef`. The others are **open parameters** (`sorry`):

* no specifying lemma yet: `params`, `ttry`, `perfPow`, `gbox`, `irrF3`, `gates`, `dims`,
  `formEval`, `tuned`, `aalg`, `parityRow`, `kernel3`, `sideList`, `yval`;
* specifying lemma stated with a scalar (`Prog.run`) input of variable length, which no `call`
  can supply: `palg` (`lemma_4_2_2_sampler`; the array form `lemma_4_2_2_sampler_fr` is in
  Sec6/ProgLaw.lean, which imports this file), `ich` (`lemma_5_1_3_sampler`, likewise
  `lemma_5_1_3_sampler_fr`), `wt` (`lemma_3_5_1_eval`), `sqrt` (`lemma_5_2_alg`). These become
  `Classical.choose` of array-input restatements once those are placed below this file.
-/

namespace IntegerFactorization

open Model

namespace FP

/-- The procedure table for parameter programs `pp` and leaves `lib`. -/
def table (pp : ParamProgs) (lib : FactorLib) : List Stmt :=
  let r := linkLibs nMain (lib.progs pp)
  mainProcs (LibIx.ofList r.2) ++ r.1

/-- The entry indices of the leaves in `table pp lib`. -/
def entries (pp : ParamProgs) (lib : FactorLib) : LibIx :=
  LibIx.ofList (linkLibs nMain (lib.progs pp)).2

/-- Procedure `i < 18` of the table is the `i`-th procedure of `mainProcs`. -/
theorem table_getD_main (pp : ParamProgs) (lib : FactorLib) {i : ℕ} (hi : i < nMain) :
    (table pp lib).getD i .skip = (mainProcs (entries pp lib)).getD i .skip := by
  unfold table entries
  rw [List.getD_append _ _ _ _ (by rw [mainProcs_length]; exact hi)]

/-- The leaves: chosen from their lemmas where the lemma has a fixed-length scalar input, open
(`sorry`) otherwise; see the module docstring. -/
noncomputable def stdLib (_pp : ParamProgs) : FactorLib where
  params := sorry
  ttry := sorry
  perfPow := sorry
  gbox := sorry
  irrF3 := sorry
  palg := sorry
  gates := sorry
  ich := sorry
  dims := sorry
  lg := Classical.choose prop_2_3_1_cost
  nonSkew := Classical.choose lemma_3_6_2_alg
  boxProp := Classical.choose (Classical.choose_spec lemma_3_6_2_alg)
  formEval := sorry
  tuned := sorry
  wt := sorry
  aalg := sorry
  parityRow := sorry
  kernel3 := sorry
  sideList := sorry
  sqrt := sorry
  yval := sorry

end FP

end IntegerFactorization
