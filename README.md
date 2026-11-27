# Integer factorization in time L_N[1/3, O(1)]: a Lean 4 formalization

This repository is an independent Lean 4 / Mathlib formalization of the paper
*Unconditional Integer Factorization in Time L_N[1/3, O(1)]*:

<https://github.com/google-research/google-research/blob/master/cogentic_research_papers/integer_factorization/paper.pdf>

The paper was produced by Cogentic, an agentic framework for mathematical discovery
([arXiv:2609.40324](https://arxiv.org/abs/2609.40324)). This formalization is not affiliated with
the paper's authors, and it is not the companion formalization announced in the paper's own README.

Authors of the formalization: Jason Parker and Claude (Anthropic).

The formalization follows the paper's structure. `FORMALIZATION.md` gives the status of every item
of the paper; `PLAN.md` is the working plan; `REVIEW.md` is a critical review of the paper.

## Building

`lake build`. Toolchain: see `lean-toolchain`.

## Licence

The Lean code and documentation in this repository are licensed under the Apache License 2.0.
The paper is not included; it is licensed by its owners under CC-BY-4.0.
