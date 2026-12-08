# Integer factorization in time L_N[1/3]: a Lean 4 formalization

A machine-checked proof, in Lean 4 and Mathlib, of Cogentic's integer
factorization result.

The paper is *Unconditional Integer Factorization in Time L_N[1/3, O(1)]*
([PDF](https://raw.githubusercontent.com/google-research/google-research/master/cogentic_research_papers/integer_factorization/paper.pdf)),
produced by Cogentic, an agentic framework for mathematical discovery
([arXiv:2609.40324](https://arxiv.org/abs/2609.40324)). This formalization is
not affiliated with the paper's authors, nor is it the companion formalization
the paper announced.

## What is proved

The paper's main result, Theorem 1.1, is captured as the Lean theorem
`Theorem_1_1` in `IntegerFactorization/Statement.lean`. In short: there is an
algorithm `Factor` that, for every `N ≥ 2`, returns the correct prime
factorization and halts with probability 1, in expected time `L_N[1/3, 105]` and worst-case
workspace `L_N[1/3, 40]`.

The proof follows the paper's structure and stands on two explicit hypotheses:
the classical number-theory results the paper cites (`ClassicalInputs`) and the
model's basic operations with their stated costs (`Primitives`).

The primitives are realized by a concrete witness (`realizedPrimitives`), so
`Primitives` is discharged: `Theorem_1_1_realized`
(`IntegerFactorization/PrimitivesInhabited.lean`) is Theorem 1.1 for that
witness, leaving `ClassicalInputs` as its only hypothesis — and the cited
classical results were all checked against their sources. The primitives'
*costs* stay the paper's declared §2.1 oracle costs, not derived from a bit/RAM
machine model; this is the paper's own stance.

There is no `sorry` anywhere in the repository, and `Theorem_1_1` depends only
on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Building

The toolchain is pinned by `lean-toolchain` (Lean 4.36.0, installed by elan);
Mathlib comes in as a git dependency at the matching tag.

```
lake exe cache get    # fetch Mathlib's prebuilt .olean files
lake build            # compile the project
./scripts/status.sh   # audits and checks (re-runs the build; a no-op if up to date)
```

## Documentation

The `docs/` directory ties the Lean back to the paper:

- `paper-results.md` — each numbered result the proof uses, and where it lives.
- `costs.md` — every charged step against the cost the paper states for it.
- `factor-vs-paper.md` — the `Factor` algorithm matched to the paper, clause by
  clause.
- `classical-inputs.md` — each cited classical result against its source.
- `DEVIATIONS.md` / `known-defects.md` — where and why this differs from the
  paper, and the defects found and fixed along the way.

## Licence

The Lean code and documentation are under the Apache License 2.0. The paper's
PDF is not included; `paper.txt` is a text extraction of it, and the paper is
licensed by its owners under CC-BY-4.0.
