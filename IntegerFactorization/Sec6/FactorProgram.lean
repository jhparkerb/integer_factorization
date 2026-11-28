import IntegerFactorization.Sec6.FactorProgramProcs
import IntegerFactorization.Sec3.Algorithms
import IntegerFactorization.Sec4.Sampler
import IntegerFactorization.Sec5.Algorithms
import IntegerFactorization.Sec6.LeafSpecs

/-!
# The factoring program, part 3: assembly (items D4.5, D6.1)

The procedure table of `factorProgram` (Sec6/Machine.lean): the 18 procedures of
Sec6/FactorProgramProcs.lean and Sec6/FactorProgramBase.lean at indices `0 … 17`, followed by the
leaf libraries linked by `FP.linkLibs` (each relocated by `Stmt.shiftCalls`), in the order of
`FP.FactorLib.progs`.

`stdLib pp` supplies the leaves, each chosen (`Classical.choose`) from its specifying statement:
`lg` (`prop_2_3_1_cost`), `nonSkew` and `boxProp` (`lemma_3_6_2_alg`); `E_q` is `pp.Ef`; the rest
as follows:

All leaves are now chosen (`Classical.choose`) from their specifying statement:

* the fourteen with no §2–§5 lemma are specified in Sec6/LeafSpecs.lean (`params_spec`,
  `ttry_spec`, `perfPow_spec`, `gbox_spec`, `irrF3_spec`, `gates_spec`, `dims_spec`,
  `formEval_spec`, `tuned_spec`, `aalg_spec`, `parityRow_spec`, `kernel3_spec`, `sideList_spec`,
  `yval_spec`);
* the four samplers/evaluators specified by §2–§5 lemmas, now in frame (`runFr`) form: `palg`
  (`lemma_4_2_2_sampler`, via the `pp`-only wrapper `LeafSpecs.palg_spec`), `ich`
  (`lemma_5_1_3_sampler`), `wt` (`lemma_3_5_1_eval`), `sqrt` (`lemma_5_2_prog`).

The round-1 circular import (the `_fr` restatements lived in Sec6/ProgLaw.lean, which imports
Sec6/Machine.lean, which imports this file) is gone: the frame forms are now the *main* statements
in Sec3/Algorithms.lean, Sec4/Sampler.lean and Sec5/Algorithms.lean, all imported above, below this
file. `lemma_4_2_2_sampler` alone bundles the goodness proof `hpp` before producing the program, so
it is chosen through `LeafSpecs.palg_spec`, which exposes the program as a function of `pp` alone.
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

/-- The leaves, each chosen (`Classical.choose`) from its specifying statement (Sec6/LeafSpecs.lean
or the §2–§5 lemma named in its `FactorLib` docstring); see the module docstring. -/
noncomputable def stdLib (pp : ParamProgs) : FactorLib where
  params := Classical.choose (params_spec pp)
  ttry := Classical.choose (ttry_spec pp)
  perfPow := Classical.choose perfPow_spec
  gbox := Classical.choose (gbox_spec pp)
  irrF3 := Classical.choose (irrF3_spec pp)
  palg := Classical.choose (palg_spec pp)
  gates := Classical.choose (gates_spec pp)
  ich := Classical.choose lemma_5_1_3_sampler
  dims := Classical.choose (dims_spec pp)
  lg := Classical.choose prop_2_3_1_cost
  nonSkew := Classical.choose lemma_3_6_2_alg
  boxProp := Classical.choose (Classical.choose_spec lemma_3_6_2_alg)
  formEval := Classical.choose (formEval_spec pp)
  tuned := Classical.choose (tuned_spec pp)
  wt := Classical.choose lemma_3_5_1_eval
  aalg := Classical.choose (aalg_spec pp)
  parityRow := Classical.choose (parityRow_spec pp)
  kernel3 := Classical.choose kernel3_spec
  sideList := Classical.choose (sideList_spec pp)
  sqrt := Classical.choose lemma_5_2_prog
  yval := Classical.choose (yval_spec pp)

end FP

end IntegerFactorization
