# Handoff (2026-11-25)

## Where things are
* **Branch `breadth-first`** (checked out). `main` and tag `leaf-first-end` point at `f758b4e`, the
  last commit before the switch to the breadth-first work order.
* `lake build` is clean. `scripts/status.sh`: **54** declarations depend on `sorryAx`
  (49 direct holes); no non-standard axioms. The count *rises* under breadth-first by design;
  track progress in `PLAN.md` §11.2 (coverage table), not the sorry count.
* Read first: `PLAN.md` (decisions §1, issues log §9, progress §10, next steps §11),
  `REVIEW.md` (critical review of the paper), `FORMALIZATION.md` (public summary).

## Decisions made this session (all logged in `PLAN.md`)
* **D9: breadth-first, risk-weighted** work order replaces leaf-first. Expand hard items into
  sorried skeleton steps `<item>_step_<k>` (§0.2 step 1a), sanity-check each step for
  falsity/vacuity, carry the paper's constants exactly.
* **D5 revised (C8):** AKS is the paper's Turing-machine statement `AKSMachineSpec`; programs
  use the primitive `Stmt.primeTest` (charged `(bits+1)^11` time, `(bits+1)^7` space);
  `Model.compile` takes C8. The old `aks : Prog` parameters are gone.
* **C9 added:** `QuadraticZetaFactorization` (used implicitly in L5.1(3)).
* **D9a: halting of `SingleSplit`, option B** (revisable): at most `⌈3 ln N⌉` outer phases, then
  trial division. `step_6_1` states only correctness and halting. Switch to option A (faithful
  1:1 interleaving) if anything needs the paper's worst-case time bound.
* Owner principle: **match the paper as closely as possible**; log every deviation in §9.

## Work done
* **T6.3 expanded to depth 1:** `Sec6/PhaseCore.lean` (abstract outer phase: setup law + blind
  collector `Phase.Blind`; `phase_success` and `blind_success` proved modulo the steps
  `step_count` (Chebyshev), `step_dixon` (L5.3 variant), `step_direct`), and `Sec6/Step3.lean`
  (`step_6_3_smoothRate` proved from `prop23_2` modulo `step_6_3_p23_numeric`).
* **Review of the paper (`REVIEW.md`):** exponent ledger closes; the hard chain (L3.5(4a),
  L3.6(4), L4.2(3), L4.3, L4.4, L4.6, L5.1(3)) has been read critically with **no error found**.
  Not yet read: proofs of P2.4, L3.1–L3.3, L3.5(3), L4.2(2), L5.2(bound).
* **Literature check of the classical inputs (§4):** C1–C7 faithful (from memory; Stark Lemma 8
  and Lagarias–Odlyzko Thm 1.3 still to verify page by page). C8 fixed, C9 added.
* **Statement audit of all holes (§5):** `lemma_4_6_2` had crossed indices in the derivative
  condition; fixed (paper p. 39).
* **Non-vacuity (§6):** `polyCtx_exists` (`Sec4/NonVacuity.lean`) proved, no `sorry`. Only the
  `ClassicalInputs` bundle can make the main theorem vacuous.
* **Cost ledger in the frame-local model (§7):** constants 104/38 survive (Gaussian elimination
  `L(90)`, phase frame `L(36)`). Design rules for `factorProgram`: factor-base root search and
  L5.2 in sub-procedures, sparse `u_{m,p}`.

## Next steps
1. Finish the T6.3 skeleton: write **D4.5 (`DescentTree`) and D6.1 (Steps 1–4) abstractly** as a
   concrete instance of `Phase.OuterPhase`, then derive its interface hypotheses (setup bound from
   L4.3, L4.2(2), L4.6(2), L5.1(3); `TrialRate` from `smoothRate` + the descent union bound;
   `FinishSpec` from parity bookkeeping, L5.1(1), L5.2; `16R ≤ Mp`). L4.6(2) must then be
   restated against the abstract `DescentTree` (currently about the sorried program).
2. Continue Pass 1 (`PLAN.md` §11.1): L4.6(2), L4.4, L4.3, L3.6(4), L3.5(4a), L5.1(3), T6.2/T6.4.
3. Open, lower priority: the input-encoding issue of `Prog.runFuel` (§9; blocks the L4.2(2)
   sampler); `FormField.Hyp` non-vacuity (needs T0.7); page-level check of Stark/LO.

## Gotchas
* `paper.txt` is a lossy text extraction (superscripts land on other lines). Before flagging an
  error, check the PDF: `pdftoppm -f P -l P -r 120 -png paper.pdf /tmp/pg` and view the image.
  One false alarm (`K_sh`) came from this.
* Don't run `write` and `git add` in the same parallel tool batch: the commit can miss the file
  (happened once with `REVIEW.md`).
* Build single files with `lake build IntegerFactorization.<Module>` (`lake env lean` fails
  on modules whose dependencies are not yet built).
* New files must be imported from `IntegerFactorization.lean`.
