# Lean formalization: "Unconditional Integer Factorization in Time L_N[1/3, O(1)]"

Source: `paper.pdf` (google-research/cogentic_research_papers/integer_factorization); text in
`paper.txt`.

Toolchain: Lean 4.36.0 (`lean-toolchain`) + local Mathlib (`~/src/mathlib4`, already built),
declared as a path dependency in `lakefile.toml`. Version control: git (branch `main`).

```
lake build            # build the library (root: IntegerFactorization.lean)
scripts/status.sh     # build + audit: lists declarations depending on `sorry` or non-standard axioms
```

The detailed work plan (item IDs, dependencies, sub-steps, the sorry inventory, the
deviations log and the progress log) is `PLAN.md`. Keep the table below in sync with it.
Work proceeds **breadth-first, risk-weighted** (`PLAN.md` D9): the hard items are expanded into
Lean proof skeletons, one level per pass, before the leaves are finished.

## Status (2026-11-25)

* **Target (owner decision):** `theorem_1_1_of_classical : ClassicalInputs → Theorem_1_1` with
  no `sorry`. `ClassicalInputs` bundles the cited classical theorems of Prop 2.6, the
  continuation of Dedekind zeta functions, and the AKS specification as explicit hypotheses,
  never axioms. Proving those inputs is a later stretch goal.
* **Milestone M1 (every statement written) is complete.** Every item of the paper is stated in
  Lean. `theorem_1_1_of_classical` (`Main.lean`) is **proved** from three statements:
  * the program-level theorem `factoring_program_exists`, itself proved from §6 Steps 1, 2, 4;
  * the compilation theorem `Model.compile` (programs → `LVMachine`, a TM2 machine);
  * the simulation `Model.tm2_to_ktm` (`LVMachine` → the statement model `KTM`);
  * the asymptotic lemma `LeL13_transfer` (✅ proved, T0.1).

  The first three rest on sorried statements.
* **Audit (2026-11-26):** 114 declarations depend on `sorryAx`, of which 72 are direct holes
  (inventory in `PLAN.md` §0.4). No non-standard axioms are used. Recently closed: all
  `*_numeric` steps, the T6.3 core (`Sec6/PhaseCore.lean` sorry-free), `step_6_3_descents`,
  `step_6_3_p23_numeric`, L4.6(2) `tree_local`, `tree_root_cancel`, `step_tv`, `cancel_acc`, `cancel_count`, `cancel_clean`, and
  several steps of L3.5(4a), L3.6(4), L4.3, L4.4(1), L4.4(2) (see `HANDOFF.md`).
* **Frozen:** `Statement.lean` (the machine model and `Theorem_1_1`) was reviewed and is frozen
  (`PLAN.md` D7).
* **Cost model:** algorithms are programs in `Model/Prog.lean`. This is a frame-local RAM: every
  statement is charged its bit cost plus the current frame size; calls get fresh frames; space
  is the sum of the frames on the stack. `Model/Compile.lean` compiles programs to `LVMachine` (TM2);
  `Model/TM2Machine.lean` `tm2_to_ktm` transfers these to the statement model `KTM`.
  See `PLAN.md` §12.
* **Outside code:** it lives only in `External/`, with provenance recorded in
  `External/PROVENANCE.md` (none yet).

## File map

| File | Contents |
|---|---|
| `Statement.lean` | machine model `KTM` (k-tape probabilistic TM), `Theorem_1_1` (frozen) |
| `Model/TM2Machine.lean` | `LVMachine` (TM2 with coin injection); `tm2_to_ktm` (sorried) |
| `Main.lean` | `theorem_1_1_of_classical` |
| `ClassicalInputs.lean` | Prop 2.6 inputs C1–C7, zeta continuation, AKS (C8, as a Turing machine), quadratic zeta factorization (C9), `ClassicalInputs` |
| `Asymptotics.lean`, `Asymp/LNotation.lean` | `L_N` scales, runtime closure, `LeL13` toolkit, `LeL13_transfer` |
| `Params/Defs.lean`, `Params.lean`, `Params/*.lean`, `ParamsComp.lean` | Def 2.7; Lemma 2.8 and its proof (`Basic`, `Ladder`, `Part2`, `Exists`, `Tuned`, `Cases`); parameter programs |
| `Asymp/Growth.lean` | growth of `ln N`, `ln ln N`, `Υ`, `Λ` (scale identities) |
| `Model/Prog.lean`, `Model/Compile.lean` | cost model; compilation to `LVMachine` |
| `Model/Hoare.lean` | program logic for the cost model (`Spec` and its rules) |
| `Lattice/*.lean` | integral Gram–Schmidt, the LLL algorithm and its verified program (T0.4b) |
| `Prop22.lean`, `Prop22LLL.lean`, `Prop22Box.lean` | Prop 2.2 |
| `Lattice2.lean`, `Prop23Comb.lean`, `Prop23.lean` | Prop 2.3 |
| `Prop24.lean` | Prop 2.4 |
| `Prop25.lean`, `Alg/Lengths.lean` | Prop 2.5 |
| `Sec3/*.lean` | Lemmas 3.1–3.6, Def 3.4, §3 algorithms |
| `Sec4/*.lean` | Def 4.1, Lemmas 4.2–4.4, sampler (`Sec4/Lemma43.lean`: L4.3 skeleton; `Sec4/Lemma441.lean`, `Sec4/Lemma442.lean`: L4.4 skeletons) |
| `Sec5/*.lean`, `Lemma52.lean`, `Dixon.lean` | Lemmas 5.1–5.3 |
| `Sec6/Dist.lean` | finitely supported distributions (weighted lists) for the abstract algorithms |
| `Sec6/PhaseCore.lean` | generic outer phase: setup law + blind collector, Chebyshev/Dixon core |
| `Sec6/Descent.lean` | Def 4.5 `DescentTree`/`AlgNode`, abstract (probabilistic program) |
| `Sec6/Lemma46.lean` | Lemma 4.6(2) for the abstract descent tree |
| `Sec6/Phase.lean` | Def 6.1 Steps 1–4, abstract, as an instance of the generic phase |
| `Sec6/Step3.lean` | T6.3 for the abstract phase (`step_6_3_abstract`) and its steps |
| `Sec6/Machine.lean` | factoring program (program level), Lemma 4.6(1), §6 Steps 1 and 3 |
| `Sec6/Budget.lean` | §6 Steps 2 and 4 (workspace and time budgets), `factoring_program_exists` |
| `Elementary.lean`, `PinnedMod3.lean`, `IrredCount.lean`, `Driver.lean` | supporting results |

## Roadmap: status of every item in the paper

Legend:
* ✅ fully proved;
* 🟡 partially proved (what is missing is listed);
* 📝 stated in Lean, proof `sorry`;
* 🔶 classical input (a hypothesis in `ClassicalInputs`).

| Paper item | Status | Lean declarations | Missing |
|---|---|---|---|
| **Thm 1.1** | 📝 | `Statement.lean` `theorem_1_1`; `Main.lean` `theorem_1_1_of_classical` (proved from the items below) | everything below |
| Def 2.1 machine model | ✅ | `Statement.lean` `KTM`; `Model/TM2Machine.lean` `tm2_to_ktm` 📝 | TM2 → KTM simulation proof |
| §2.1 cost model and compilation | 📝 | `Model/Prog.lean` (definitions ✅); `Model/Hoare.lean` program logic ✅; `Model/Compile.lean` `compile` | compilation proof; remaining generic lemmas (coins, restarts); input encoding (PLAN §9) |
| §2.1 primitives: monic irreducibles over 𝔽₃ | ✅ (math) | Mathlib Rabin test; `IrredCount.lean` `exists_many_irreducible` | the sampler as a program |
| §2.1 primitive: LLL | ✅ | `Lattice/LLLTerm.lean` `lll_correct`; `Lattice/LLLMain.lean` `lllS_spec`, `lllCall_spec`; `Lattice/LLLCost.lean` `Tlll_le` (time `≤ 2^34 S^12`), `Fb_le` | — |
| §2.1 primitives: arithmetic, Gaussian elimination | — | — | programs + cost proofs (PLAN T0.4) |
| §2.1 primitives: AKS | 🔶 | `ClassicalInputs.lean` `AKSMachineSpec` (C8, the paper's TM statement); primitive `Stmt.primeTest` in `Model/Prog.lean` | left unproved (owner decision) |
| quadratic zeta factorization (implicit in L5.1(3)) | 🔶 | `ClassicalInputs.lean` `QuadraticZetaFactorization` (C9) | left unproved |
| **Prop 2.2(1)** index, dual lattice, LLL bound | ✅ | `Prop22.lean`, `Prop22LLL.lean` `prop22_LLL` | — |
| Prop 2.2(1′),(2) parallelepiped, box counts | 🟡 | `Prop22Box.lean` `prop22_parallelepiped` ✅, `prop22_box` 📝 | box counts |
| **Prop 2.3(1)** Lagrange–Gauss | ✅ (math), 📝 (cost) | `Lattice2.lean` `lagrangeGauss_spec`; `Sec3/Algorithms.lean` `prop_2_3_1_cost` | cost proof |
| **Prop 2.3(2)** smooth modular-ratio splitting | ✅ | `Prop23.lean` `prop23_2` | — |
| Prop 2.4 equidistribution | 📝 | `Prop24.lean` `prop_2_4` | proof |
| Prop 2.5(1) length valuations | 🟡 | `Alg/Lengths.lean` `lenK_mul`, `lenK_one` ✅, `prop_2_5_1` 📝 | comparison with `𝓞_K` for `p ∤ Δ̃` |
| Prop 2.5(2) `#V_A/(K^×)²` bound; `f̃′(θ)𝒪_K ⊆ ℤ[θ]` | 🟡 | `Alg/Lengths.lean` `prop_2_5_2` 📝; `Prop25.lean` ✅ | dimension bound |
| Prop 2.6 classical inputs | 🔶 | `ClassicalInputs.lean` `PNTWithError`, `BrunTitchmarsh`, `PolyaVinogradov`, `LandauPage`, `LargeSieve`, `DedekindZetaContinuation`, `StarkLemma`, `EffectiveChebotarev` | stretch goal M7 |
| Def 2.7 parameters | ✅ (definitions) | `Params/Defs.lean` `Params`, `Params.Spec`, `EvParams` | — |
| Lemma 2.8 | 🟡 | `Params.lean` `lemma_2_8_1` … `lemma_2_8_4`, `lemma_2_8_valid`, `Params.exists_spec` ✅; `ParamsComp.lean` `lemma_2_8_0` 📝 | computability (0) |
| Lemma 3.1 Gevrey cutoffs | 📝 | `Sec3/Gevrey.lean` `lemma_3_1` | proof |
| Lemma 3.2 hybrid large sieve | 📝 | `Sec3/HybridLargeSieve.lean` `lemma_3_2` | proof (uses C5) |
| Lemma 3.3 truncated Brun sieve | 📝 | `Sec3/Brun.lean` `lemma_3_3_1`, `lemma_3_3_2` | proofs (uses C3) |
| Def 3.4 hybrid smooth weight | ✅ (definition) | `Sec3/Weight.lean` `weight`, `wt` | — |
| **Lemma 3.5** Siegel-free AP asymptotic | 🟡 | `Sec3/Weight.lean` `lemma_3_5_1` ✅; `Sec3/APAsymptotic.lean` `lemma_3_5_2` … `lemma_3_5_4b`; `Sec3/Lemma354a.lean` `lemma_3_5_4a` (depth 1: proved modulo 7 skeleton steps); `Sec3/Algorithms.lean` `lemma_3_5_1_eval` | proofs |
| Lemma 3.6 lattice-box geometry | 📝 | `Sec3/LatticeBox.lean` `lemma_3_6_1` … `lemma_3_6_3`; `Sec3/Lemma364.lean` `lemma_3_6_4` (depth 1: proved modulo 11 skeleton steps); `Sec3/Algorithms.lean` `lemma_3_6_2_alg` | proofs |
| Def 4.1 Laplace ensemble | ✅ (definitions) | `Sec4/Laplace.lean` `PolyCtx` | — |
| Lemma 4.2 sampler / decoupling | 🟡 | `Sec4/Lemma421.lean` `lemma_4_2_1` ✅; `Sec4/Laplace.lean` `lemma_4_2_2_tails`, `lemma_4_2_3` 📝, `lemma_4_2_4` ✅; `Sec4/Sampler.lean` `lemma_4_2_2_sampler` 📝 | (2),(3), sampler |
| Lemma 4.3 Level-0 smoothing | 🟡 | `Sec4/Lemma43.lean` `lemma_4_3` (proved modulo 9 skeleton steps: block decomposition, Markov, union bound, Chebyshev done; defs in `Sec4/Level0.lean`) | the steps |
| Lemma 4.4 second-moment concentration | 🟡 | `Sec4/Lemma441.lean` `lemma_4_4_1` (proved modulo 8 skeleton steps: pair classification, variance and Chebyshev done); `Sec4/Lemma442.lean` `lemma_4_4_2` (proved modulo 8 skeleton steps) | the steps |
| Def 4.5 / Lemma 4.6 descent tree | 🟡 | abstract `DescentTree` ✅ (definition, `Sec6/Descent.lean` `DescCtx.descentTree`, laws are probability distributions); `Sec6/Lemma46.lean` `lemma_4_6_2` (against the abstract tree; proved modulo 5 skeleton steps, path telescoping open); `Sec6/Machine.lean` `lemma_4_6_1` 📝 (cost, program level) | the program and its refinement; proofs |
| **Lemma 5.1** Stark–Chebotarev certification | 📝 | `Sec5/Certification.lean` `lemma_5_1_1` … `lemma_5_1_3_char`; `Sec5/Lemma513.lean` `lemma_5_1_3_cert` (depth 1: proved modulo 4 skeleton steps); `Sec5/Algorithms.lean` `lemma_5_1_3_sampler` | proofs (uses C4, C6, C7) |
| **Lemma 5.2** 3-adic Newton–Hensel square root | 🟡 | `Lemma52.lean` ✅ (Newton iteration, uniqueness, exact recovery); `Sec5/Certification.lean` `lemma_5_2_bound` 📝; `Sec5/Algorithms.lean` `lemma_5_2_alg` 📝 | coefficient bound; algorithm and cost |
| **Lemma 5.3** Dixon fruitfulness | ✅ | `Dixon.lean` `dixon_fruitfulness`, `dixon_fruitfulness_prob` | — |
| §1.2 congruence of squares; `3 ∤ f(a,b)` | ✅ | `Elementary.lean` `congruence_of_squares`; `PinnedMod3.lean` `three_not_dvd_homog` | — |
| Def 6.1 the machine | 🟡 | abstract outer phase ✅ (definition, `Sec6/Phase.lean` `Phase.outerPhase`: Steps 1–4); `Sec6/Machine.lean` `factorProgram` (body `sorry`); abstract zero-error driver `Driver.lean` `factorWith_correct` ✅ | the program and its refinement |
| §6 Steps 1–4 | 📝 | `Sec6/Machine.lean` `step_6_1`, `step_6_3`; `Sec6/Budget.lean` `step_6_2`, `step_6_4` (proved from 4 + 4 per-procedure cost steps and `lemma_4_6_1`, via the two-scale closure `Asymptotics.lean` `strong_induction_closure3` ✅; all exponents close), `factoring_program_exists` (proved from them); T6.3 (depth 2): `Sec6/Step3.lean` `Phase.step_6_3_abstract` (success `> 1/3` of the abstract phase) proved modulo the steps `step_6_3_setup`, `step_6_3_descents`, `step_6_3_rate_numeric`, `step_6_3_finish`, `step_6_3_p23_numeric` and the core steps of `Sec6/PhaseCore.lean` (`step_count`, `step_dixon`, `step_direct`) | proofs; refinement abstract phase → `phaseP` |

## What the proved parts give

* **Top-level wiring.** `theorem_1_1_of_classical` and `factoring_program_exists` are proved from
  the stated lemmas, so the statements fit together up to the frozen `Theorem_1_1`.
* **Correctness (zero error).** The output is the exact factorization whatever the splitter does
  (`factorWith_correct`). A congruence of squares `Z ≢ ±Y` always yields a proper factor
  (`congruence_of_squares`). The blind Dixon step splits with probability exactly
  `1 − 2^{1−ω(N)}` (`dixon_fruitfulness_prob`).
* **Level-0 root splitting (Prop 2.3).** The full probabilistic statement is proved.
* **Lattice tools (Props 2.2(1), 2.3(1)).** These are complete, including a verified
  Lagrange–Gauss algorithm.
* **Algebraic square roots (Lemma 5.2).** The Newton–Hensel invariants, uniqueness modulo
  `3^{2^K}`, and exact recovery of `±β` are proved.
* **Recursion arithmetic (§6 Step 4).** `L(1/3, 21.15)` overhead plus recursive calls on
  `≤ √N/2` closes at `F_{104}`.

## Main remaining obstacles, in order of size

1. **The analysis of §§3–4** (Lemmas 3.1–3.6, 4.2–4.6): about 30 pages of new estimates.
2. **The factoring program and its cost proofs.** These are the arithmetic/LLL/linear-algebra
   primitives, `DescentTree`, `SingleSplit` and `Factor`, together with the compilation theorem.
3. **Lemma 5.1(3)**, the certification argument built on the classical inputs.
4. *(Stretch)* the classical inputs themselves, especially effective Chebotarev, Stark's lemma
   and Landau–Page.
