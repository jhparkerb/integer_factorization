# Integer factorization in time L_N[1/3, O(1)]: a Lean 4 formalization

This repository is an independent Lean 4 / Mathlib formalization of the paper
*Unconditional Integer Factorization in Time L_N[1/3, O(1)]*:

<https://github.com/google-research/google-research/blob/master/cogentic_research_papers/integer_factorization/paper.pdf>

The paper was produced by Cogentic, an agentic framework for mathematical discovery
([arXiv:2609.40324](https://arxiv.org/abs/2609.40324)). This formalization is not affiliated with
the paper's authors, and it is not the companion formalization announced in the paper's own README.

Authors of the formalization: Jason Parker and Claude (Anthropic).

The formalization follows the paper's structure.

## Status

Theorem 1.1 is proved in the paper's own cost model as the theorem `Theorem_1_1`
(`IntegerFactorization/Statement.lean`), whose statement is written out in its signature. It is
about the named algorithm `Factor` of Definition 6.1 (`IntegerFactorization/Sec6/FactorC.lean`), a
computation in the cost-and-coins monad `Comp` (`IntegerFactorization/CostModel.lean`). For every
`N ≥ 2`, as the paper's Theorem 1.1 states: (1) `Factor(N)` halts with probability 1 over the
coin sequences, and every value it returns is the sorted prime factorization of `N`; (2) it is
measurable, which makes its expected time an expectation; that expected time is
`≤ L_N[1/3, 105]` in the paper's `limsup` form, and its worst-case workspace is
`≤ L_N[1/3, 40]`. Time and space count the input and output tapes, as Def. 2.1 does. The
effectivity of the constants is not formalized. Two stronger facts of the proof are their own
theorems in the same file: `factor_halts` (`Factor(N)` halts on every coin sequence) and
`factor_halts_within` (on every coin sequence its time is `≤ C₁ N (log₂ N)³` for one constant
`C₁`, Step 1 of the proof, PDF pp. 46–47).

The theorem has three hypotheses, all stated plainly in Lean: `ClassicalInputs`
(`IntegerFactorization/ClassicalInputs.lean`, the classical results the paper cites; each field was
checked against its source, except six taken on faith because no legal copy of the source was
reached: C4 `landauPage`, C5 `largeSieve`, C7 `chebotarev`, C9 `quadZeta`, C12 `absDiscrPowLe` and C16
`absDiscrLeOfSq`, marked TAKEN ON FAITH), `Primitives`
(`IntegerFactorization/CostModel.lean`, the §2.1 primitives with the costs the paper states for
them) and `StatedStepCosts` (below). `Primitives` is inhabited: `nonempty_primitives`
(`IntegerFactorization/PrimitivesInhabited.lean`). Its witness `primitivesWitness` takes the eight
deterministic primitives from `detPrimitives` (`IntegerFactorization/Model/PrimitivesWitness.lean`)
and the three samplers `uniform`, `bernoulli` and `irredF3` from
`IntegerFactorization/Model/SamplerWitness.lean` and `IntegerFactorization/Model/IrredF3Witness.lean`,
built from fair coins with `bitsDraw`, `capLoop`, `bind`, `pure` and one charge for the
irreducibility test of `irredF3`. The same file applies `Theorem_1_1` to `primitivesWitness` and
`StatedStepCosts.exact`, so the hypotheses `Primitives` and `StatedStepCosts` are satisfiable and
`ClassicalInputs` is the one hypothesis left. `StatedStepCosts`
(`IntegerFactorization/StatedStepCosts.lean`) holds the costs of the steps whose cost the paper
states without deriving it from primitives: the two quantities of Lemma 2.8 that are left
(the parameters of Definition 2.7 with `ParamsValid(N)`;
`(y*(X*, Y_k), u₀(X*, Y_k))`; `docs/costs.md` §B), each a time and a space within the paper's
stated bound; the theorem holds for every such choice. A step whose cost the paper states but which
`Factor` performs by §2.1 primitives is charged those primitives, and its stated bound is a theorem:
`E_q` with its window `T_try` (`DescCtx.cst_eqTtryC`, derived from the §2.1 arithmetic by
`EqTtry.detB_eqTtryC`, Lemma 2.8), and the enumeration of the primes `p ≤ B` and of the factor
bases of Step 2 (`PhaseC.enumC`), in time
`≤ 136 C d B² (lg N)²` and space `≤ 100 (C + 1) d B lg N` (`PhaseC.detB_enumC`). It is inhabited for
every constant: `StatedStepCosts.exact` charges each step exactly its bound. There is no `sorry` in
the repository, and `Theorem_1_1` depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.

Documentation:
- `docs/costs.md`: every charged step of the algorithm against the cost the paper states.
- `docs/DEVIATIONS.md`: the differences from the paper.
- `docs/factor-vs-paper.md`: the algorithm `Factor` against Definitions 6.1 and 4.5, clause by
  clause: the Lean that executes each clause and a verdict citing `docs/DEVIATIONS.md` or
  `docs/costs.md`. `scripts/FactorMap.lean` (run by `scripts/status.sh`) checks that every
  anchor names a declaration in the cited file and every tag cites an existing entry.
- `docs/known-defects.md`: the v0 defects the glue audit listed as known, class by class: what the
  run computed free, and how each was fixed (all classes are fixed).
- `docs/classical-inputs.md`: each field of `ClassicalInputs` against its source (quote,
  comparison, derivation, verdict). The small-case checks of C2, C3 and C5 are
  `scripts/classical_small_cases.py`, run by hand.
- `docs/paper-results.md`: every numbered result of the paper that the proof uses, with the Lean
  declaration stating it in the paper's form and whether the proof of `Theorem_1_1` goes through
  it; its end lists the open rows (none) and the bug fixes.

## Building

Toolchain: `lean-toolchain` (Lean v4.36.0; elan installs it). Mathlib is a git dependency at tag
`v4.36.0` (`lakefile.toml`, `lake-manifest.json`).

```
lake exe cache get                 # Mathlib's prebuilt .olean files
lake build
lake env lean scripts/Audit.lean   # the axiom and sorry check
```

`scripts/Audit.lean` lists every declaration of the project that depends on `sorry` or on an
axiom other than the three above, prints the axioms of `Theorem_1_1`, and fails (nonzero exit) if
there is any such declaration, if `Theorem_1_1` is not a `theorem`, if a file under
`IntegerFactorization/` is not imported by `IntegerFactorization.lean`, or if a declaration the
proof uses is named by a paper number, is a version (`X'`, `X2`) of another name, or has the `Comp`
suffix `C` without involving `Comp` (exceptions: `namingExceptions`), or if two theorems the proof
uses have the same statement, or if one takes a classical input (`ClassicalInputs` or a field
of it) that its proof does not use, or if a definition other than the four named
`(ln N)^{O(1)}` charges uses `Primitives.polyLogC` (`#audit_polylog`), or if `Theorem_1_1` does
not take the hypothesis `StatedStepCosts`, the class has an instance, or a field of it is read by
anything but its one stated-cost site, the definition that carries `@[stated_cost field]`
(`#audit_stated_costs`). `scripts/GlueAudit.lean` walks
the code of `Factor` and fails on any computation outside a charge that its allowlist does not
justify by a `docs/costs.md` row, a paper page or a theorem (an entry for one op at one site is an
attribute `@[glue_allow]` or `@[glue_ledger]` on the site, `IntegerFactorization/AuditAttr.lean`;
the others and the reason texts are in the script); it lists every allowed finding, and
lists and counts apart the known defects, v0 defects whose fix is deferred (none at present). `scripts/DocRefs.lean`
fails if a backticked name in `README.md`, `docs/` or a Lean comment names nothing, including
the names inside a backticked formula, or if a name is said to be in a `.lean` file that does
not declare it (allowlist: `scripts/docrefs-allow.txt`). `scripts/FactorMap.lean` fails if an anchor of
`docs/factor-vs-paper.md` names no declaration or the wrong file, or a tag is open or cites a
missing `docs/DEVIATIONS.md` entry. `scripts/WitnessCoinCheck.lean` fails if a definition of the
sampler witnesses uses a `Comp` combinator other than `Comp.coin`, `Comp.bitsDraw`, `Comp.capLoop`,
`Comp.bind`, `Comp.pure` and `Comp.charge`, or reads the coin sequence directly.
`scripts/status.sh` runs `lake build`, then the two audits and the three checks concurrently
(their outputs are printed in a fixed order; every checker runs to completion), then prints the report
of `scripts/Unused.lean`: the declarations of the project that neither the proofs of `Theorem_1_1`
and of the two stronger facts after it, the witnesses of its hypotheses, the scripts nor its
keep-list (supporting evidence that `docs/costs.md` cites) need. The report does not fail the run.

`lakefile.toml` enables Lake's local artifact cache (the two lakefile options enableArtifactCache and
restoreAllArtifacts, the second so the `.olean` files are also under `.lake/build`). The cache lives in
`~/.cache/lake` (or `$LAKE_CACHE_DIR`), is shared by every worktree on the machine, and is emptied
only by `lake cache clean`: a fresh worktree of an already built revision replays its modules
instead of recompiling them. `scripts/build-times.sh LOG` runs `lake build` with its whole output
in `LOG`, then prints the 15 slowest modules and the critical path (the import chain with the
largest sum of module times).

`IntegerFactorization.lean` has `merge=union` in `.gitattributes`: two branches that each append an
import merge without a conflict.

Optional local shortcut: if you already have a built Mathlib checkout at the pinned revision, with
its dependencies in its own `.lake/packages` (as `lake build` there leaves them),
`scripts/use-local-mathlib.sh [MATHLIB_DIR]` (default `~/src/mathlib4`) writes
`.lake/package-overrides.json`, Lake's per-workspace override file, so that Lake uses those
checkouts in place instead of cloning Mathlib; nothing in the Mathlib checkout is modified. Run it
before the first `lake` command, and do not run `lake exe cache get` with it (that would write
into the Mathlib checkout). Delete `.lake/package-overrides.json` to return to the git
dependencies.

## Licence

The Lean code and documentation in this repository are licensed under the Apache License 2.0.
The paper's PDF is not included; `paper.txt` is a text extraction of it. The paper is licensed
by its owners under CC-BY-4.0.
