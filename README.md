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

Theorem 1.1 is proved in the paper's own cost model: `theorem_1_1_of_classical : Theorem_1_1`
(`IntegerFactorization/Main.lean`). `Theorem_1_1` (`IntegerFactorization/Statement.lean`) is about
the named algorithm `Factor` of Definition 6.1 (`IntegerFactorization/Sec6/FactorC.lean`), a
computation in the cost-and-coins monad `Comp` (`IntegerFactorization/CostModel.lean`). For every
`N ≥ 2`, `Factor(N)` halts on every coin sequence and returns the sorted prime factorization of
`N`; its expected time is `≤ L_N[1/3, 105]` and its worst-case workspace is `≤ L_N[1/3, 40]`.

The theorem has two hypotheses, both stated plainly in Lean: `ClassicalInputs`
(`IntegerFactorization/ClassicalInputs.lean`, the classical results the paper cites) and
`Primitives` (`IntegerFactorization/CostModel.lean`, the §2.1 primitives with the costs the paper
states for them). There is no `sorry` in the repository, and `theorem_1_1_of_classical` depends
only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

Documentation:
- `docs/plans/costs.md`: every charged step of the algorithm against the cost the paper states.
- `docs/DEVIATIONS-draft.md`: the differences from the paper.
- `REVIEW.md`: a critical review of the paper.
- `FORMALIZATION.md`, `PLAN.md` and `HANDOFF.md` were written before the current cost model. They
  describe an earlier design (a program language compiled to a Turing machine) that has been
  removed, and they are out of date.

## Building

`lake build`. Toolchain: see `lean-toolchain`. `scripts/status.sh` builds the project and lists
every declaration that depends on `sorry` or on an axiom other than the three above.

## Licence

The Lean code and documentation in this repository are licensed under the Apache License 2.0.
The paper's PDF is not included; `paper.txt` is a text extraction of it. The paper is licensed
by its owners under CC-BY-4.0.
