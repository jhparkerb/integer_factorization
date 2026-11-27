# Formalization Plan: "Unconditional Integer Factorization in Time L_N[1/3, O(1)]"

This is the **working plan** for finishing the Lean formalization of `paper.pdf`. Tiers are
listed bottom-up, and every item names the items it depends on. The **work order** is
**breadth-first, risk-weighted** (D9, §11), not leaf-first.
`FORMALIZATION.md` is the public summary. This file is the to-do list. When an item's status
changes, update both files (see the update protocol in §0).

Paper line references (`paper.txt:NNNN`) point into `paper.txt`.

## Current status (2026-11-26)

* **Goal (owner decision):** `theorem_1_1_of_classical : ClassicalInputs → Theorem_1_1` with no
  `sorry` (milestone M6). Discharging the classical inputs (M7) is a later stretch goal.
* **Milestone M1 (every statement written) is complete.** `theorem_1_1_of_classical`
  (`Main.lean`) and `factoring_program_exists` (`Sec6/Budget.lean`) are *proved* from the
  sorried statements. The wiring from the leaves to the frozen `Theorem_1_1` typechecks.
* **Audit:** 114 declarations depend on `sorryAx` (was 136 before the 2026-11-26 proving session); 72 direct holes, listed in §0.4. The
  rise from 47/45 is the T6.3, L4.6(2), L4.4, L4.3, L3.6(4), L3.5(4a), L5.1(3) and T6.2/T6.4
  skeletons (D9), and the depth-2 expansion of `lemma_4_6_2_step_tree`.
  `theorem_1_1` is the frozen top-level `sorry`. Two are proved but depend on holes:
  `theorem_1_1_of_classical`, `factoring_program_exists`. No non-standard axioms are used.
* **Next:** breadth-first expansion (D9): skeleton Pass 1 over the hard items; see §11.

### Build, audit, version control
* Toolchain: Lean `v4.36.0` (`lean-toolchain`). Mathlib is the local checkout
  `~/src/mathlib4`, used as a path dependency in `lakefile.toml`. Its package checkouts are
  reused via `packagesDir`, so nothing is fetched or rebuilt.
* Build: `lake build`. Every Lean file must be imported by the library root
  `IntegerFactorization.lean`.
* Status: `scripts/status.sh` builds and then runs `scripts/Audit.lean`. The audit lists every
  project declaration that depends on `sorryAx` or on a non-standard axiom, and is the
  authoritative sorry count. For one declaration, use `#print axioms`.
* Git (branch `main`): commit after every completed item or coherent step, with a message naming
  the item IDs (for example `L4.2(4): prove Laplace sub-averaging`). Never commit a broken
  `lake build`. Commit `PLAN.md` and `FORMALIZATION.md` changes together with the Lean change
  they describe.

---

## 0. How to use this file

### 0.1 Status legend
| Mark | Meaning |
|---|---|
| `[x]` | done: no `sorry` (the audit does not list it) |
| `[~]` | partially done (the note says what is missing) |
| `[s]` | statement written in Lean (compiles, proof is `sorry`) |
| `[e1]`, `[e2]`, … | expanded to depth 1, 2, …: the proof is written in Lean down to sorried *skeleton steps* (D9); the steps are listed under the item |
| `[ ]` | not started |
| `[H]` | done modulo the explicit `ClassicalInputs` hypothesis only (D2) |
| `[!]` | blocked, or the paper's argument looks wrong (log it in §9) |

### 0.2 Update protocol
1. Before starting an item, check its `deps`. Work against the sorried statements of
   dependencies; do not wait for their proofs.
1a. **Expanding an item (D9).** Write the paper's proof in Lean as a chain of sorried skeleton
   steps, each covering at most about one paragraph or displayed chain of the paper:
   * name steps `<item>_step_<k>` (for example `lemma_4_3_step_2`), in the item's file or a
     `<File>/Skel.lean` sibling; the docstring cites `paper.txt:NNNN` and quotes the claim;
   * carry the paper's constants exactly; if they do not close, log it in §9 (D6) instead of
     adjusting silently;
   * the item's own proof must be sorry-free modulo its steps and its deps' statements;
   * sanity-check each step statement before moving on: try to prove trivial or degenerate cases,
     look for vacuity (unsatisfiable hypotheses) and for falsity (empty sets, sign conventions,
     `ℕ` subtraction, division by zero); a sorried false step makes everything above it vacuous;
   * list the steps under the item in §8, mark the item `[eK]`, and record the step count in §11's
     coverage table. Skeleton steps go in the §0.4 inventory under their item.
2. Do not change a statement's meaning silently. If a statement has to change (wrong constant,
   missing hypothesis), fix it, check every user (grep the declaration name), mark the item `[!]`
   until they are re-checked, and log it in §9.
3. When an item is finished:
   * flip its box;
   * keep the `lean:` line accurate;
   * remove it from the inventory in §0.4;
   * add a dated line to §10;
   * update the roadmap row in `FORMALIZATION.md`;
   * run `scripts/status.sh` and record the count in §10;
   * commit.
4. Statements may be strengthened or split into helper lemmas freely. Helpers go in the same file
   or a new file, and new files must be imported by `IntegerFactorization.lean`.

### 0.3 Item template
```
- [ ] **ID** Title
  lean: `File.lean` :: `decl_name`
  deps: ID, ID · paper: paper.txt:NNNN · size: S/M/L/XL
  notes / sub-steps
```
Sizes are rough Lean effort: S < 200 lines, M 200–800, L 800–3000, XL > 3000 or a research-level
Mathlib contribution.

### 0.4 Sorry inventory (direct holes, by file; regenerated 2026-11-26, 72 holes)

| File | Declarations with `sorry` |
|---|---|
| `Alg/Lengths.lean` | `prop_2_5_1`, `prop_2_5_2` |
| `Model/Compile.lean` | `compile` |
| `Model/TM2Machine.lean` | `tm2_to_ktm` |
| `ParamsComp.lean` | `lemma_2_8_0` |
| `Prop22Box.lean` | `prop22_box` |
| `Prop24.lean` | `prop_2_4` |
| `Sec3/APAsymptotic.lean` | `lemma_3_5_2`, `lemma_3_5_3_bounds`, `lemma_3_5_3_continuity`, `lemma_3_5_3_comparability`, `lemma_3_5_4b` |
| `Sec3/Algorithms.lean` | `prop_2_3_1_cost`, `lemma_3_5_1_eval`, `lemma_3_6_2_alg` |
| `Sec3/Brun.lean` | `lemma_3_3_1`, `lemma_3_3_2` |
| `Sec3/Gevrey.lean` | `lemma_3_1` |
| `Sec3/HybridLargeSieve.lean` | `lemma_3_2` |
| `Sec3/LatticeBox.lean` | `lemma_3_6_1`, `lemma_3_6_2`, `lemma_3_6_3` |
| `Sec3/Lemma354a.lean` | `lemma_3_5_4a_step_prin`, `lemma_3_5_4a_step_heavy_each`, `lemma_3_5_4a_step_rest` |
| `Sec3/Lemma364.lean` | `lemma_3_6_4_step_i`, `lemma_3_6_4_step_iii`, `lemma_3_6_4_step_ii`, `lemma_3_6_4_step_wedge`, `lemma_3_6_4_step_flat_large`, `lemma_3_6_4_step_fpp_upper` |
| `Sec4/Laplace.lean` | `lemma_4_2_2_tails`, `lemma_4_2_3` |
| `Sec4/Lemma43.lean` | `lemma_4_3_step_mu`, `lemma_4_3_step_var`, `lemma_4_3_step_prune`, `lemma_4_3_step_bins` |
| `Sec4/Lemma441.lean` | `lemma_4_4_1_step_first_upper`, `lemma_4_4_1_step_first_lower`, `lemma_4_4_1_step_adm`, `lemma_4_4_1_step_close`, `lemma_4_4_1_step_esk` |
| `Sec4/Lemma442.lean` | `lemma_4_4_2_step_first`, `lemma_4_4_2_step_far`, `lemma_4_4_2_step_adj`, `lemma_4_4_2_step_esk` |
| `Sec4/Sampler.lean` | `lemma_4_2_2_sampler` |
| `Sec5/Algorithms.lean` | `lemma_5_1_3_sampler`, `lemma_5_2_alg` |
| `Sec5/Certification.lean` | `lemma_5_1_1`, `lemma_5_1_2`, `lemma_5_1_2_size`, `lemma_5_1_3_char`, `lemma_5_2_bound` |
| `Sec5/Lemma513.lean` | `lemma_5_1_3_step_Ich_upper`, `lemma_5_1_3_step_inert`, `lemma_5_1_3_step_stark` |
| `Sec6/Budget.lean` | `step_6_4_base`, `step_6_4_factor`, `step_6_4_singleSplit`, `step_6_4_phase`, `step_6_2_base`, `step_6_2_factor`, `step_6_2_singleSplit`, `step_6_2_phase` |
| `Sec6/Machine.lean` | `lemma_4_6_1`, `step_6_1`, `step_6_3` |
| `Sec6/Step3.lean` | `step_6_3_setup`, `step_6_3_finish` |
| `Sec6/TreeNode.lean` | `lemma_4_6_2_node_bad_timeout` |
| `Sec6/TreeRoot.lean` | `lemma_4_6_2_root_bad_timeout` |
| `Statement.lean` | `theorem_1_1` |

Files without holes: `Main` (proved from holes), `Sec4/Level0`, `Sec4/Concentration`, `Sec6/Dist`, `Sec6/PhaseCore`, `Sec6/Binomial`, `Asymp/Numeric`, `Sec6/Descent`, `Sec6/Phase`, `Sec6/TreeCancel`, `Sec6/Lemma46` (proved from holes), `Sec6/Lemma46Tree`, `Sec6/ShiftCore`, `Sec6/ShiftSteps`, `Sec4/BoxCount`, `Asymptotics`, `Asymp/LNotation`, `Asymp/Growth`, `Params`, `Params/*`, `ClassicalInputs`, `Dixon`, `Driver`,
`Elementary`, `IrredCount`, `Lattice2`, `Lattice/*`, `Lemma52`, `Model/Prog`, `Model/Hoare`, `PinnedMod3`, `Prop22`,
`Prop22LLL`, `Prop23`, `Prop23Comb`, `Prop25`.

---

## 1. Strategic decisions (all approved by the owner)

**D1. State everything first.** Done (M1). From now on, work against the existing statements
in the order of D9. Statements are changed only by the protocol in §0.2.

**D2. Classical inputs are hypotheses, never `axiom`s.** `ClassicalInputs.lean` defines one
`Prop` per cited theorem and `structure ClassicalInputs : Prop` bundling them (C1–C8). A lemma
needing a classical input takes the specific field as a hypothesis (for example
`(hLS : LargeSieve)`), or the whole `(hC : ClassicalInputs)` when it needs several.
`Theorem_1_1` does **not** encode effectivity, so ineffective versions of classical inputs are
acceptable if easier. Record any such substitution in §9.

**D3. Cost model: frame-local RAM (option 1b, §12).**
* **Level A (`Model/Prog.lean`):** a deep-embedded first-order language (integer scalars and
  arrays, `coin`, `if`, `while`, procedure calls with fresh frames). Every statement is charged
  its bit cost plus the size of the current frame. Space is the sum of the frames on the call
  stack. Semantics are fuel-indexed (`exec`, `Prog.run`). Expected time and worst-case space are
  defined against `coinMeasure` as in `Statement.lean`. All algorithmic statements are about
  `Prog`s.
* **Level B (`Model/Compile.lean`):** one compilation theorem `Model.compile` from `Prog` to
  `LVMachine` (TM2), then `Model.tm2_to_ktm` to the statement model `KTM`, transferring halting
  probability, zero error, expected time and worst-case space with constant overhead plus input
  length. It is a long, independent track (T0.8). If the
  simulation needs a polylog factor, weaken the statement; `LeL13_transfer` absorbs it.

**D4. Asymptotics are "eventually" statements.** Results about parameters use `EvParams`
(§1.1). Thresholds `N₀` are existential.

**D5. Primality: AKS, unproved (revised 2026-11-25 to match the paper).** AKS is the
`ClassicalInputs` field **C8** `aks : ∃ M : KTM, AKSMachineSpec M`: a deterministic
multitape machine decides primality in `O((log n)^11)` transitions and `O((log n)^7)` space, as
the paper states (§2.1). Programs use the primitive statement `primeTest` of `Model/Prog.lean`,
charged exactly the paper's cost (`(bitlen+1)^11` time, `(bitlen+1)^7` extra space);
`Model.compile` takes C8 as a hypothesis to implement it. Fallback, if C8 ever has to be discharged:
Miller–Rabin as a filter plus Pratt certificates (changes the §6 Step 4 induction).

**D6. Assume the paper is correct.** Formalize the arguments as written. Do **not** set out to
refute any part without the owner's permission.
* Small repairs are fine and logged in §9: an extra hypothesis, a different constant that still
  fits the budget, a missing case.
* If you come to believe a statement is false, stop work on that item, record the evidence in
  §9, mark it `[!]`, and report to the owner.

The hardest items are L3.5(4a), L3.6(4), L4.3, L4.4, L4.6(2) and L5.1(3).

**D7. Frozen top-level statement.** `Statement.lean` (`KTM`, `coinMeasure`, `Lambda13`,
`LeL13`, `encodeFactorization`, `Theorem_1_1`) was reviewed and frozen on 2026-11-25. Do not edit
it without the owner's approval.

**Statement model changed (2026-11-27, owner-approved).** The machine model of `Theorem_1_1` is
now `KTM`, a probabilistic `k`-tape Turing machine, replacing `LVMachine` (Mathlib `TM2` with one
coin injected per transition). `LVMachine` moved unchanged to `Model/TM2Machine.lean` and stays
the target of `Model.compile`; the sorried `Model.tm2_to_ktm` transfers TM2 runs to `KTM`
(pointwise in `ω`; time `≤ C (T + |N| + 1)`, space `≤ C (S + 1)`). C8 (`AKSMachineSpec`) is
restated on `KTM`.

Review notes:
* `KTM`: finite state type with `start`/`halt`, finite alphabet with blank `default`, `k` tapes
  `ℤ → Γ` with heads in `ℤ` moving L/R/stay, and a one-way read-only coin tape holding `ω`
  (Def 2.1, PDF p. 7). Deterministic given `(N, ω)`.
* Input: `Nat.bits N` via `inEnc` in cells `0, 1, …` of tape `kin`. Output (`Outputs`): cells
  `0, …, |w|-1` of tape `kout` decode (`outDec : Γ → Option OutSym`) to `w`, cell `|w|` to `none`.
* `time = ⨅` over halting steps, so it is `⊤` if the machine never halts. `space` is the number
  of distinct cells visited on the `k` tapes up to halting; it includes the input tape and
  excludes the coin tape, as in Def 2.1.
* Zero error is required on every halting run. Halting has probability 1 under
  `Measure.infinitePi`.
* `LeL13` is the paper's `limsup` notion.
* No effectivity is encoded.

**D9a. Halting of `SingleSplit` (owner decision 2026-11-25: option B, revisable).** The paper
interleaves the randomized outer phases 1:1 with trial division on a Turing machine. Our language
has no threads, so `SingleSplit` runs at most `⌈3 ln N⌉` outer phases and then falls back to
trial division. Every stated result and constant is unchanged (extra expected cost
`≤ (2/3)^{3 ln N} N log³N = o(1)`); `step_6_1` no longer states the unused `O(N log³N)` worst-case
time. **Switch to option A** (faithful lockstep, via a step-function/coroutine encoding of the
randomized computation) if any later step turns out to need the paper's worst-case time bound or
the exact interleaving (for example, a reviewer requirement or the compilation theorem).

**D8. Code from outside projects.** It is allowed, but it lives only under `External/<Project>/`
(namespace `IntegerFactorization.External`, no imports of project files). It is recorded in
`External/PROVENANCE.md` *before* it is committed. A `lean_lib` target is added to
`lakefile.toml` when the first files arrive. It is subject to the same audit.

**D9. Breadth-first, risk-weighted work order (owner decision, 2026-11-25).** This replaces
leaf-first.
* *Why.* The risk is concentrated in the new §§3–5 estimates, not in the leaves. Sorried
  statements are only validated by being *used*: L4.2(4) turned out false as stated, and the
  input-encoding gap surfaced only once LLL was done. Errors in constants show up only when they
  are carried through the proofs.
* *How.* Work in passes. In each pass, expand the selected items one level (§0.2 step 1a). Pick
  the next items by risk, not by cheapness: hard items, items whose argument looked thin in the
  last pass, and consumers of statements nobody has used yet. Leaf proofs (T0.4, T0.5, T0.8, …)
  continue only when a pass needs them, or as background work.
* *Progress metric.* The sorry count is expected to **rise**. Track the coverage table in §11
  (expansion depth per item, open steps, steps flagged as doubtful), not the audit count.
* This is still formalizing the paper as written (D6). A step that looks false is handled by D6:
  stop, log in §9, mark `[!]`, report.

### 1.1 Conventions used by the statements

| Convention | Where | Meaning |
|---|---|---|
| `Params`, `Params.Spec` | `Params/Defs.lean` | A parameter record. The data fields are the computed approximations and rounded integers of Def. 2.7, and `Spec` states their tolerances. Every other parameter is defined from the fields by the paper's formulas. |
| `EvParams Φ` | `Params/Defs.lean` | `∃ N₀, ∀ P, P.Spec → N₀ ≤ P.N → Φ P`: the formal "let `N ≥ N₀`". |
| `ParamProgs`, `pp.toParams N`, `pp.Good K` | `ParamsComp.lean` | The programs computing the parameter data on demand, and the record they define. `Good` = `Spec` plus polylog cost. Algorithmic statements are about `P = pp.toParams N`. |
| `PolyCtx` | `Sec4/Laplace.lean` | §4 context: `P`, `(g₀, g₁)`, `h̄`; coefficient vectors `C.Vec`, forms `C.f`, the lattice `L̃_N`, boxes, `G_Lap`, `Z₀`, `E₀`, `P₀`. |
| `EvalData`, `NodeData`, `AncestorData` | `Sec4/*`, `Sec3/LatticeBox.lean` | Evaluation points (L4.2(3)), descent nodes (L4.4), ancestors (L3.6(4)). |
| `FormField` | `Sec5/Certification.lean` | A number field `K = ℚ(θ)` attached to a binary form. §5 is stated generically for it, and §6 instantiates it. |
| `Prog`, `Prog.run/time/space/expTime/worstSpace/prob/Computes/entry` | `Model/Prog.lean` | The cost model (D3). |
| `FactorProgram`, `factorProgram pp` | `Sec6/Machine.lean` | The factoring program (body `sorry`) with entry points `factor`, `outerPhase`, `descent`. |
| `Dist`, `Dist.expect/prob/Valid` | `Sec6/Dist.lean` | Finitely supported distributions (weighted lists); the monad of the abstract algorithms. |
| `DescCtx`, `descentTree`, `algNode` | `Sec6/Descent.lean` | Abstract Def 4.5 (exact draws, true factorizations, fuel `J`). |
| `Phase.Setup`, `setupLaw`, `trialLaw`, `finish`, `outerPhase` | `Sec6/Phase.lean` | Abstract Def 6.1 Steps 1–4 as a `Phase.OuterPhase`; `palg` = law of the L4.2(2) sampler. |

---

## 2. Dependency overview

Paper level:
```
Tier 0 infrastructure (T0.x) ──────────────────────────────────────┐
Tier 1 classical inputs  C1 … C8                                   │
Tier 2 appendix props    P2.2  P2.3  P2.4  P2.5                    │
Tier 3 parameters        D2.7 ── L2.8(S,0–4,V)                     │
                                                                   ▼
L3.1 ─┐   C5→L3.2 ─┐  C3→L3.3 ─┐
      └────────────┴───────────┴─► L3.5(1..4) ──► L3.6(1..4)
P2.2 ─► L4.2(1..4)                       │              │
L3.5,L3.6 ─► L4.3 ;  P2.4,L3.5,L3.6,L4.2 ─► L4.4 ─► D4.5 ─► L4.6
P2.5 ─► L5.1(1,2) ; C4,C6,C7 ─► L5.1(3) ;  P2.5(2) ─► L5.2 ;  L5.3 ✅
P2.3(2), L4.2, L4.3, L4.6, L5.1–5.3 ─► D6.1 ─► T6.1–T6.4
```

Lean wiring at the top (proved):
```
lemma_2_8_0, C8 (hC.aks) ─► factorProgram aks pp
step_6_1, step_6_2, step_6_4 ─► factoring_program_exists        (Sec6/Budget.lean)
factoring_program_exists, Model.compile, Model.tm2_to_ktm, LeL13_transfer ─► theorem_1_1_of_classical  (Main.lean)
```
`lemma_4_6_1` is consumed by `step_6_2_rec`, `step_6_4_rec` (`Sec6/Budget.lean`); `step_6_3` by
the step `step_6_4_singleSplit` (Wald).

Who consumes each paper item:

| Item | Used by |
|---|---|
| P2.2(1),(2) | L4.2 |
| P2.3(1), P2.3(1c) | L3.6(2), D6.1 Step 3b |
| P2.3(2) | T6.3 |
| P2.4 | L4.4 |
| P2.5(1),(2) | L5.1, L5.2 (integrality), L4.4 |
| C1 PNT / C2 Brun–Titchmarsh | L3.5(2),(3),(4b), L3.6, L4.3, T6.3 |
| C3 Pólya–Vinogradov | L3.3(2) |
| C4 Landau–Page | L5.1(3) |
| C5 large sieve | L3.2 |
| C6 Stark + C7 Chebotarev (+ zeta continuation) | L5.1(3) |
| C8 AKS | D6.1, L5.1(3) sampler, T6.1 |
| L2.8 | almost everything from §3 on |
| L3.1, L3.2, L3.3 | L3.5 |
| L3.5 | L3.6, L4.3, L4.4 |
| L3.6 | L4.3, L4.4, D4.5, L4.6 |
| L4.2 | L4.4, L4.6, D6.1, T6.3 |
| L4.3 | L4.4(2), L4.6, T6.3 |
| L4.4 | L4.6 |
| L4.6 | T6.3, T6.4 |
| L5.1, L5.2, L5.3 | T6.3 |

---

## 3. Milestones

| ID | Milestone | Done when |
|---|---|---|
| M1 | Skeleton — **done 2026-11-25** | every paper item is at least `[s]`, and `theorem_1_1_of_classical` is proved from sorried statements |
| M2 | Elementary core | T0.1, T0.2, T0.5–T0.7, Tier 2 and Tier 3 are `[x]` |
| M3 | Analytic core | Tier 4 (§3) is `[x]`/`[H]` |
| M4 | Descent and certification | Tiers 5 and 6 (§§4–5) are `[x]`/`[H]` |
| M5 | Program-level theorem | `factorProgram` written, all subroutine statements and T6.1–T6.4 proved, so `factoring_program_exists` is `[H]` |
| M6 | Machine (**current goal**) | `Model.compile`, `Model.tm2_to_ktm` and `LeL13_transfer` proved, so `theorem_1_1_of_classical` is `[H]` |
| M7 | Unconditional (stretch) | all classical inputs C1–C8 discharged, so `theorem_1_1` is proved |

Parallel tracks:
* **A**, analytic: T0.5, T0.6, Tier 4.
* **B**, algebraic: T0.7, P2.5, L5.1(1,2), L5.2.
* **C**, algorithmic/model: T0.2–T0.4b, T0.8, the algorithmic statements, D6.1.
* **D**, classical inputs: Tier 1.

---

## 4. Tier 0 — Infrastructure

- [x] **T0.1** `L_N` asymptotics library
  lean: `Asymptotics.lean` :: `Lam`, `Fc`, `Lam_mono`, `Lam_half_sqrt_le`, `strong_induction_closure`, `runtime_closure_104` ✅; `Asymp/LNotation.lean` :: `Lambda23`, `Ups`, `L13`, `L23`, `polylog_le_L13`, `size_le_two_log_add_one`, `L13_mul`, `L23_mul`, `LeL13.mono/mul/max/add`, `Lam_eq_Lambda13`, `Fc_eq_L13`, `LeL13_transfer` ✅
  deps: — · size: M
  Add further lemmas on demand (e.g. `exp((ln ln N)^2) = L(1/3,o(1))` when T6.4 needs it).
- [ ] **T0.2** Probability toolkit — `Prob/Basic.lean` (stated on demand)
  deps: — · size: M
  * Markov, Chebyshev, union bound for finite weighted sums and for `coinMeasure`.
  * Total-variation distance and the coupling lemma.
  * Exactness of rejection sampling; the `2^{-T}` failure bound for capped loops.
  * Restart loops: `E[#phases] ≤ 1/p` (Wald).
  * Conditioning on a transcript (used in L5.3 ✅ and T6.3).
- [~] **T0.3** Cost model and its semantics
  lean: `Model/Prog.lean` :: `Expr`, `Stmt`, `Frame`, `evalE`, `costE`, `exec`, `Prog`, `Result`, `Prog.runFuel/Halts/run/time/space/expTime/worstSpace/prob/Computes/entry` ✅ (definitions);
  `Model/Hoare.lean` ✅ :: `exec_mono` (fuel monotonicity), frame algebra (`getSc_setSc`, …, `size_le_of_bits`),
  `Spec` (coin-free total correctness with time/space bounds) and its rules `spec_skip/assign/set/push/clear/seq/ite/while/for/call`,
  `Spec.mono/of_eq/pure_pre`, expression costs (`costE_le`, `abs_evalE_le`, `wordW`, `costE_le_of_leafB`)
  deps: — · size: L
  Generic lemmas, stated when first needed:
  * fuel monotonicity of `exec`;
  * determinism, and coin-independence for programs without `coin`;
  * `seq` (time adds, space maxes), `while` bounds, `call` bounds;
  * a library-linking lemma (appending procedure tables, index shifting);
  * capped rejection;
  * restart loop (expected time `≤ cost/p`);
  * step-for-step interleaving (time ≤ 2·min, for `SingleSplit`);
  * bridge to `runtime_closure_104`.
- [ ] **T0.4** Arithmetic primitives as `Prog`s with cost bounds (paper §2.1, `paper.txt:409`)
  deps: T0.3 · size: L
  * add, mul, divmod, extended gcd: `O(n²)` time, `O(n)` space (schoolbook suffices, §12);
  * modular exponentiation;
  * perfect-power extraction;
  * exact uniform `Unif{0..K−1}` and `Bernoulli(P/Q)` sampling;
  * trial division;
  * monic irreducible sampling over 𝔽₃, using Rabin's test (Mathlib
    `irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime` ✅) and `exists_many_irreducible` ✅;
  * 𝔽₂ Gaussian elimination, cost `O(R³)` ops (`L(90.5)` with frame charges, within budget);
  * Cantor–Zassenhaus root finding mod ℓ;
  * AKS is **not** implemented: use C8.
- [x] **T0.4b** LLL algorithm — `Lattice/*.lean`
  deps: T0.3, `Prop22LLL.lean` ✅ · size: L
  lean:
  * math: `Lattice/GSProj.lean` (projections, `dd`, `U`, fraction-free recurrence `U_succ`),
    `Lattice/GSInt.lean` (`dd_eq_det`, Cramer integrality `dd_smul_proj_int`, computable `Uz`/`dz`, `Uz_eq`),
    `Lattice/LLLAlg.lean` (`stepO`, `iter`, `reduced_of_none`), `Lattice/LLLStep.lean` (one-step effects, `pot_swap`,
    `latt_reduce/swap`), `Lattice/LLLTerm.lean` (`key_reduce`, `halts_of_pot`, `lll_halts`, **`lll_correct`**),
    `Lattice/LLLBound.lean` (run invariant `Inv`: `‖b*ₗ‖² ≤ B0`, `‖bⱼ‖² ≤ Xb`);
  * program: `Lattice/LLLProg.lean` (`P.lllS` and the specs of all its loops), `Lattice/LLLMain.lean`
    (**`lllS_spec`**, **`lllCall_spec`**: LLL-reduced output, same lattice, rows `‖bⱼ‖² ≤ Xb`),
    `Lattice/LLLCost.lean` (**`Tlll_le`**: time `≤ 2^34 S^12`; **`Fb_le`**: space `≤ 256 S^4`,
    `S = n + m + size B0 + 2`).
  The algorithm recomputes the integral Gram–Schmidt table in each step and always treats the first
  violation (rows ascending, columns descending; then the first Lovász violation). See §9 for the cost
  exponent.
- [ ] **T0.5** Elementary multiplicative NT — `NT/Elementary.lean`
  deps: — · size: M
  * `ω(n) ≤ log₂ n` and `φ(m)/m` bounds;
  * the explicit Mertens bound `∑_{p≤z} 1/p ≤ 2 ln ln z + 1` (`z ≥ 16`), from Mathlib
    `Chebyshev.lean`;
  * `∑_{e|q, ω(e)=m} 1/e ≤ (∑ 1/p)^m / m!`;
  * `∑_{n≤X} τ_d(n) ≤ X(1+ln X)^{d−1}` (P2.5(2));
  * Bonferroni truncation, generalizing `alternating_sum_bounds` ✅ (`Prop23Comb.lean`);
  * Möbius coprime-pair density in boxes (L3.6(2), L4.3).
- [ ] **T0.6** Dirichlet-character infrastructure — `NT/Characters.lean`
  deps: — · size: M
  * `primChars r` (defined in `ClassicalInputs.lean`) enumerates the primitive characters;
  * induction from primitive characters;
  * orthogonality `1_{n≡a (m′)} = φ(m′)⁻¹ ∑_χ χ̄(a)χ(n)`;
  * `|χ| ≤ 1`, and `χ(n) = 0` iff `gcd(n, m) > 1`.
- [ ] **T0.7** Monogenic-order setup — `Alg/Monogenic.lean`
  deps: — · size: M
  * Instantiate `FormField` from a `PolyCtx` vector (for example `K = AdjoinRoot f̃` with its
    `NumberField` instance); `FormField.Hyp` from L4.2(1).
  * The ring homomorphism `φ : ℤ[θ] → ℤ/N`, `θ ↦ c_d m_N`.
  * `disc f̃ = c_d^{(d−1)(d−2)} disc f`.
  * `ℤ[θ]/3 ≅ 𝔽_{3^d}` (partly in `Lemma52.lean` ✅).
  * Gauss's lemma (irreducibility over ℚ from irreducibility mod 3) ✅ `Alg/GaussMod.lean`.
- [s] **T0.8** Compilation `Prog → LVMachine`
  lean: `Model/Compile.lean` :: `encodeOut` ✅, `compile` `[s]`
  deps: T0.3 · size: XL · independent long track
  * Frames laid out as a stack of tape regions; any access scans at most the current frame.
  * Bit-serial arithmetic on `TM2` stacks.
  * Coin injection via `setCoin`. The program reads coins on demand, so prove the statement in
    distributional form (the coin read at each `coin` statement is still i.i.d. fair).
  * Output via `encodeOut`.
  * Then `Model.tm2_to_ktm` (`Model/TM2Machine.lean`, `[s]`) transfers the `LVMachine` to the
    statement model `KTM`: one tape per stack, coin head advanced once per simulated transition.

---

## 5. Tier 1 — Classical inputs (Prop 2.6, `paper.txt:593`)

Before proving any of these, check whether a **weaker** statement suffices for its users.

- [x] **C0** `ClassicalInputs` structure
  lean: `ClassicalInputs.lean` :: `ClassicalInputs` (fields `pnt`, `brunTitchmarsh`, `polyaVinogradov`, `landauPage`, `largeSieve`, `zetaCont`, `stark`, `chebotarev`, `aks`); helpers `Li`, `primChars`, `dzeta`, `starkBox`, `exceptionalTerm`, `primeIdealCount`
- [s] **C1** P2.6(1a) PNT with error term `|π(x) − Li x| ≤ C x exp(−c√ln x)`
  lean: `PNTWithError`
  deps: — · size: XL
  Mathlib has only `WeakPNT` (no rate). L3.5(3) likely needs only `π(x) = Li(x) + O(x/ln³x)`.
  Check PrimeNumberTheoremAnd (D8).
- [s] **C2** P2.6(1b) Brun–Titchmarsh `π(u+h) − π(u) < 2h / ln h`
  lean: `BrunTitchmarsh`
  deps: — · size: L
  Mathlib has `SelbergSieve.lean`. A worse constant likely suffices.
- [s] **C3** P2.6(2) Pólya–Vinogradov `|∑ χ*| < √r ln r`
  lean: `PolyaVinogradov`
  deps: T0.6 · size: M–L
  Route: Gauss-sum expansion; Mathlib has Gauss sums.
- [s] **C4** P2.6(3) Landau–Page
  lean: `LandauPage` (with `HasRealZeroNearOne`)
  deps: T0.6 · size: XL · used only in L5.1(3)
- [s] **C5** P2.6(4) multiplicative large sieve, constant `L − 1 + Q²`
  lean: `LargeSieve`
  deps: T0.6 · size: L · used by L3.2 (a worse constant may fit L3.2's `120`)
- [s] **C6** P2.6(5)(i) Stark's lemma, plus the continuation of `ζ_K`
  lean: `StarkLemma`, `DedekindZetaContinuation` (with `IsDedekindZetaCont`, `dzeta`, `starkBox`)
  deps: — · size: XL · used only in L5.1(3)
- [s] **C7** P2.6(5)(ii) effective Chebotarev, cases `E = K` and `[E:K] = 2`
  lean: `EffectiveChebotarev` (with `exceptionalTerm`, `primeIdealCount`)
  deps: C6 · size: XL · used only in L5.1(3)
- [s] **C8** AKS specification (owner decision D5: unproved for now)
  lean: `AKSSpec`, field `ClassicalInputs.aks`
  deps: T0.3 · size: XL if ever discharged

---

## 6. Tier 2 — Appendix propositions

- [x] **P2.2(1)** index, dual lattice and LLL bound
  lean: `Prop22.lean` :: `polyForm_surjective`, `dual_char`, `dual_sup_norm_ge`; `Prop22LLL.lean` :: `prop22_LLL`
- [x] **P2.2(1′)** fundamental parallelepiped: `|det B| = N`, `sup ‖z‖∞ ≤ n 2^{(n+1)/2} G`
  lean: `Prop22Box.lean` :: `prop22_parallelepiped` (with `polyFormLin`, `lambda_det` via Mathlib `Submodule.natAbs_det_basis_change`)
  deps: P2.2(1) · paper: 4016 · size: S
- [s] **P2.2(2)** box counts on cosets `M₀/N (1 ∓ c d₀η/W_min)`
  lean: `Prop22Box.lean` :: `prop22_box`
  deps: P2.2(1′) · paper: 4016–4106 · size: M
  * translates of `P_n` tile `ℝⁿ`, so coset points correspond one-to-one with cells;
  * inner/outer box sandwich by `η`;
  * volume counting.
- [x] **P2.3(1)** Lagrange–Gauss reduced basis is shortest, det bounds, verified algorithm
  lean: `Lattice2.lean` :: `LGReduced.*`, `lagrangeGauss`, `lagrangeGauss_spec`
- [s] **P2.3(1c)** Lagrange–Gauss as a `Prog`: `O((ln B₀)³)` time, `O(ln B₀)` space
  lean: `Sec3/Algorithms.lean` :: `prop_2_3_1_cost`
  deps: T0.3, T0.4 · size: M
- [x] **P2.3(2)** smooth modular-ratio splitting
  lean: `Prop23.lean` :: `prop23_2` (with `Prop23Comb.lean`)
- [s] **P2.4** equidistribution of `S_n(w) = ∑ wᵢ aⁱ(−b)^{n−i}`
  lean: `Prop24.lean` :: `prop_2_4`
  deps: T0.2 · paper: 4228–4324 · size: L
  - [ ] P2.4a WLOG `|b| = C ≥ |a|` (reversal symmetry).
  - [ ] P2.4b densities `q̃_k`: continuous, even, unimodal, support `[−R_k, R_k]`,
    `‖q̃_k‖∞ ≤ 1/(2W₀Cᵏ)`. Key: convolution of even unimodal densities is even unimodal.
  - [ ] P2.4c discrete-vs-continuous `|q_k(z) − q̃_k(z)| ≤ ε_k/(W₀Cᵏ)` by induction.
  - [ ] P2.4d layer-cake identity and the two displayed bounds.
  - [ ] P2.4e summation-by-parts tail bound.
- [x] **P2.5(1)** length valuations
  lean: `Alg/Lengths.lean` :: `lenK_mul`, `lenK_one`, `lenK_inv` ✅ (via Mathlib `Ring.ord`; helpers `Lengths.lenAt_mul`, `Lengths.lenAt_ne_top`, `Lengths.lenK_eq`, `Lengths.exists_rep`); `prop_2_5_1` ✅ (conductor localization `A_𝔭 = 𝓞_{K,𝔓}`: `Lengths.deriv_not_mem`, `isLocalization_atPrime`, `lenAt_comap_eq`); defs `monoOrder`, `lenAt`, `lenK`, `discTilde`
  deps: T0.7 · paper: 4325 · size: M
  - [x] finiteness and additivity of `lenAt` (Mathlib `Ring.ord_mul`, `Ring.ord_ne_top`);
  - [x] `lenK` is well defined and multiplicative-to-additive;
  - [x] for `p ∤ Δ̃`: maximal ideals of `A` over `p` biject with primes of `𝒪_K`, and the lengths
    agree.
- [x] **P2.5(2)** `#(V_A/(K^×)²) ≤ 2^{2d log₂(|Δ̃|+4) + d}`, and `f̃′(θ)𝒪_K ⊆ A`
  lean: `Alg/Lengths.lean` :: `prop_2_5_2` ✅ (number-field inputs in `Alg/ClassBound.lean`: `ord_eq_ordO`, `clMap`, `units_cover`, `classNumber_le` (`h_K ≤ √|Δ_K|^{d+1}`), `abs_discr_le` (`|Δ_K| ≤ |Δ̃|`)), defs `VA`, `modSquares`; `Prop25.lean` :: `deriv_mul_ringOfIntegers_mem_adjoin` ✅
  deps: P2.5(1), T0.5 · paper: 4325–4400 · size: L
  - [x] `f̃′(θ)𝒪_K ⊆ A`
  - [ ] `V_A → 𝔽₂^{S_Δ̃}` with kernel `V_A ∩ V_{𝒪_K}`, and `|S_Δ̃| ≤ d ω(Δ̃)`;
  - [ ] exact sequence `𝒪_K^×/(𝒪_K^×)² → V_{𝒪_K}/(K^×)² → Cl(𝒪_K)[2] → 1`;
  - [ ] `dim 𝒪_K^×/(𝒪_K^×)² ≤ d` (Mathlib `NumberField.Units`);
  - [ ] `log₂ h_K ≤ ½ log₂|Δ̃| + (d−1) log₂(1+½ ln|Δ̃|)` (Mathlib
    `exists_ideal_in_class_of_norm_le`, ideal count `≤ τ_d(n)`);
  - [ ] final arithmetic.

---

## 7. Tier 3 — Parameters (Def 2.7, Lemma 2.8, `paper.txt:673–975`)

- [x] **D2.7** parameter definitions
  lean: `Params/Defs.lean` :: `κ0`, `Nalg`, `IsDyadic`, `expWin`, `Params` (data), derived defs (`Plog`, `d`, `r0`, `Q0`, `M`, `W`, `Λ0`, `ℓQ`, `ℓB`, `J`, `Y`, `InBucket`, `ycap`, `ucap`, `Lgrid`, `u0raw`, `ℓstar`, `tuned`, `Bq`, `eH0`, `xch`, `Valid`), `Params.Spec`, `EvParams`, `Params.TunedGood`, `θls`, `TMel`, `Mpair`, `MG`
  deps: T0.1 · size: M
- [x] **L2.8(S)** Definition 2.7 is satisfiable for every `N > N_alg`
  lean: `Params.lean` :: `Params.exists_spec`; `Params/Exists.lean` :: `dyRound`, `Params.stage1/2/3`, `Params.stage3_spec`
- [s] **L2.8(0)** computability in `(ln N)^{O(1)}`
  lean: `ParamsComp.lean` :: `ParamProgs`, `ParamProgs.eval`, `ParamProgs.toParams`, `ParamProgs.Good` (defs); `lemma_2_8_0` `[s]`
  deps: D2.7, T0.3, T0.4 · paper: 862–900 · size: L
  Sub-steps:
  * `ln 2` series;
  * `ln(u/v)` via `z = (s−1)/(s+1)`;
  * range-reduced `exp`;
  * binary search for `Q₀`, `e_{H₀}(p)`.
- [x] **L2.8(1)** `d` odd `≥ 9`, `r₀ ≥ 10`, `Q₀^{r₀} ≤ √N/2`, `Q₀^{2r₀} ≥ N/8`; `d ~ Υ/2`, `ln Q₀ ~ Λ₂/₃/3`
  lean: `Params.lean` :: `lemma_2_8_1`, `lemma_2_8_1_asymp`; `Params/Basic.lean` :: `core_2_8_1`, `logQ0_bounds`, `logQ0_near`
- [x] **L2.8(2)** `G^{d−J−4} > N`, `W ≥ L(2/3,7.99)`, `W_cut ≥ L(2/3,6.99)`, LLL slack
  lean: `lemma_2_8_2`; `Params/Part2.lean`
- [x] **L2.8(3)** ladder and descent chains
  lean: `lemma_2_8_3_ladder`, `lemma_2_8_3_chain`; `Params/Ladder.lean` (`LargeN`, `J_*`, `Y_*`, buckets, `chain`)
- [x] **L2.8(4)** tuned grid
  lean: `lemma_2_8_4`; `Params/Tuned.lean` :: `tunedGood_of_ratio` (generic: `Υ/7 ≤ ln X*/ln Y_k ≤ cΥ` ⇒ `TunedGood X* k (c+0.001)`); `Params/Cases.lean` :: `alg_case`, `root_case`, `rat_case`, `grid_size`
- [x] **L2.8(V)** `ParamsValid(N)`; `K_ch + 1 ≤ L(1/3,3/5)`
  lean: `lemma_2_8_valid`; `Params/Part2.lean`

Proof conventions for Tier 3: every "for `N ≥ N₀`" is discharged through `LargeN N`
(`Params/Ladder.lean`: `Υ ≥ 10⁶`, `ln N ≥ 10⁴`, `Λ_{1/3} ≥ 10⁴`, `ln ln N ≥ 105`,
`Υ ≥ 200 ln ln N`, `Λ_{1/3} ≥ 10⁵(ln ln N + 1)²`, `4(8Υ)^{4Υ} ≤ N`), proved eventually true by
`eventually_LargeN`; all estimates are explicit crude bounds, no `o(1)` bookkeeping. Growth
identities (`ln N = Υ Λ_{2/3}`, `Λ_{2/3} = Υ Λ_{1/3}`, `Υ ln ln N = Λ_{1/3}`) are in
`Asymp/Growth.lean`.

---

## 8. Tiers 4–7 — Paper body

### Tier 4 — §3 analytic machinery

- [s] **L3.1** Gevrey-2 cutoffs `ψ±` and Mellin decay
  lean: `Sec3/Gevrey.lean` :: `lemma_3_1` (with `GevreyCutoffCommon`)
  deps: — · paper: 989–1130 · size: L
  - [ ] L3.1a `h(s)=e^{−1/s}`: smooth, `|h^{(k)}(s)| ≤ 10ᵏ(k!)²` (Cauchy estimate).
  - [ ] L3.1b bump `ϕ`: `∫ϕ = 1`, `‖ϕ^{(k)}‖ ≤ e⁴ 20ᵏ (k!)²`.
  - [ ] L3.1c `G± = 1_{I±} * ρ_σ`, `ψ±(u) = G±(ln u)`: part (1).
  - [ ] L3.1d Mellin = Fourier; inversion; `|ψ̂| ≤ 2δ₁`.
  - [ ] L3.1e decay of `ϕ̂`, the `L¹` bound `≤ 120 + 4 ln(1/η₁)`, the tail bound.
- [s] **L3.2** explicit hybrid large sieve
  lean: `Sec3/HybridLargeSieve.lean` :: `lemma_3_2` (with `hybridSum`)
  deps: C5, T0.6 · paper: 1131–1236 · size: M
  Sub-steps:
  * Gallagher/Sobolev pointwise bound;
  * integrate over `[−U,U]`;
  * apply C5 to `a_n n^{−it}` and `(−i ln n)a_n n^{−it}`;
  * constants.
- [s] **L3.3** truncated Brun sieve on short intervals
  lean: `Sec3/Brun.lean` :: `lemma_3_3_1`, `lemma_3_3_2` (with `intsIn`, `omega`)
  deps: T0.5, C3 · paper: 1237–1333 · size: M
  - [ ] (1) coprime count: remove primes `> z`; Bonferroni at `ω(e) ≤ 2ℓ₀−1`; tail; complete to
    `φ(q_z)/q_z`.
  - [ ] (2) character twist via C3.
- [x] **D3.4** hybrid smooth weight
  lean: `Sec3/Weight.lean` :: `dyadicInts`, `dyadicPrimes`, `weightReps`, `weight`, `wt`, `IsSmooth`
  deps: — · paper: 1334–1352 · size: S
- [~] **L3.5(1)** support and values of `w̃` ✅; polytime evaluator `[s]`
  lean: `Sec3/Weight.lean` :: `lemma_3_5_1` ✅ (helpers `Weight.lst_perm`, `Weight.weight_le`, `Weight.wt_values`); `Sec3/Algorithms.lean` :: `lemma_3_5_1_eval` (with `decodeFactored`)
  deps: D3.4, T0.3 · paper: 1461–1478 · size: M
- [s] **L3.5(2)** `|X_heavy| ≤ (ln N)^83`, `|F_bad| ≤ L(1/3,1.46)`
  lean: `Sec3/APAsymptotic.lean` :: `lemma_3_5_2` (defs `Params.Admissible`, `x1`, `QAP`, `ZP`, `Pchi`, `Xheavy`, `Fbad`)
  deps: L3.2, C1, L2.8 · paper: 1479–1515 · size: M
- [s] **L3.5(3)** density `ν`: bounds, continuity, comparability
  lean: `lemma_3_5_3_bounds`, `lemma_3_5_3_continuity`, `lemma_3_5_3_comparability` (defs `primeTuples`, `nu`, `nubar`)
  deps: C1, L2.8(4), T0.2 · paper: 1516–1660 · size: L
  - [ ] law `Q(p) ∝ 1/p` on `P(y₁)`: mean, variance, characteristic function (needs C1 with a
    rate);
  - [ ] local limit theorem for `∑ ln pᵢ` (Fourier inversion);
  - [ ] continuity and comparability.
- [e1] **L3.5(4a)** Siegel-free short-interval AP asymptotic — **hard**
  lean: `Sec3/Lemma354a.lean` :: `lemma_3_5_4a`, `lemma_3_5_4a_step_orth` ✅, `AP4a.Sig_mono` ✅ (defs `AP4Hyp`, `avgW` in `APAsymptotic`; in `Lemma354a`: `AP4aHyp`, namespace `AP4a`: `g`, `m'`, `z'`, `H`, `X0`, `δ1`, `η1`, `F`, `D`, `redReps`, `w'`, `Sig`, `Mψ`, `Sχ`, `charSum`, `Xall`, `X1`, `X2`, `CutoffPair`)
  deps: L3.1, L3.3, L3.5(1–3), T0.6, C1, C3, C5 · paper: 1661–1846 · size: XL
  Depth 1 (2026-11-26): sandwich `Σ₋ ≤ Σ ≤ Σ₊`, orthogonality (`step_orth`, proved), split
  `X₁ ∪ X₂`, and the `¼ + ¼ + ¼` assembly proved from 7 steps.
  - [s] `step_params` — `m_AP ≥ 1`, `X₀ > 0`, `δ₁ ∈ (0,1/2]`, `η₁ ∈ (0,1/8]`
  - [s] `step_reduce` — `(2R+1)(4u₀)!·avgW = Σ_{1_{[1,1+δ₁]}}` (reduction to `m′`, `g_AP ∣ m₁`)
  - [x] `step_orth` — `Σ_ψ = φ(m′)^{−1}(M_ψ + ∑_{χ≠χ₀} χ(z₀′)^{−1}S_ψ(χ))` (proved)
  - [s] `step_prin` — `|M±/D − ν(z₀)| ≤ ¼e^{−27(ln ln N)²}ν` (L3.3(1), L3.5(3), L3.1(1))
  - [s] `step_heavy_each` — `|S±(χ)|/D ≤ e^{−34(ln ln N)²}ν` for `χ ∈ X₁` (L3.3(2), partial summation)
  - [s] `step_heavy_count` — `|X₁| ≤ (ln N)^83` (L3.5(2))
  - [s] `step_rest` — `|∑_{X₂}|/D ≤ ¼e^{−27(ln ln N)²}ν` (Mellin, `θ_ls`, `L²` count, L3.5(2),(3))
  - [s] `step_numeric` — `(ln N)^83e^{−34(ln ln N)²} ≤ ¼e^{−27(ln ln N)²}`
- [s] **L3.5(4b)** unconditional upper bound for every `m_AP`
  lean: `lemma_3_5_4b`
  deps: L3.3(1), C2, L3.5(3) · paper: 1909–1936 · size: M
- [s] **L3.6(1)** `|S_bad| ≤ L(1/3,1.48)`, `|Q_exc| ≤ L(1/3,1.49)`
  lean: `Sec3/LatticeBox.lean` :: `lemma_3_6_1` (defs `Params.Sbad`, `Params.Qexc`, `BaseHyp`)
  deps: L3.5(2), L2.8(4) · paper: 2036–2040 · size: S
- [s] **L3.6(2)** non-skewed special-q box counts; skewness test and exact sampler
  lean: `lemma_3_6_2` (defs `InLam`, `NonSkewed`, `latBox`, `latBoxPrim`); `Sec3/Algorithms.lean` :: `lemma_3_6_2_alg`
  deps: P2.3(1), P2.3(1c), T0.5, T0.2 · paper: 2041–2068 · size: M
- [s] **L3.6(3)** bad-child rarity in APs
  lean: `lemma_3_6_3` (def `Params.Pbad`)
  deps: L3.5(4b), L3.6(1,2) · paper: 2069–2122 · size: M
- [e1] **L3.6(4)** composite bad-conductor avoidance — **hard**
  lean: `Sec3/Lemma364.lean` :: `lemma_3_6_4`, `lemma_3_6_4_A0clean`, `lemma_3_6_4_flat_small`, `lemma_3_6_4_sbad_pairs` (defs in `Sec3/LatticeBox.lean`: `AncestorData`, `Aalg`, `A0clean`, `mAP`, `APAdmissible`, `CleanSet`, `AncestorHyp`; in `Lemma364`: `CondN`, `CondI`, `CondII`, `CondIII`, `fpp`, `fflat`, `badCount`, `AcleanSet`)
  deps: L3.6(1–3), L3.5(2) · paper: 2123–2277 · size: L
  Depth 1 (2026-11-26): `lemma_3_6_4_A0clean` (five deletions), `lemma_3_6_4_flat_small`
  (`f♭ ≤ H₀` impossible), `lemma_3_6_4_sbad_pairs` (claim (a)) and `lemma_3_6_4` (Markov by
  double counting, partner count) proved from 11 steps.
  - [s] `step_A0` — `|A₀| ≥ L_N(1/3,3.99)` (L3.6(2))
  - [s] `step_N` — coprimality to `N` deletes `≤ log₂ N` points ((3.2))
  - [s] `step_i` — (i) deletes `≤ e^{−44(ln ln N)²}|A₀|`
  - [s] `step_iii` — (iii′) deletes `≤ e^{−78(ln ln N)²}|A₀|` (powerful numbers)
  - [s] `step_ii` — (ii) on (iii′)-points deletes `≤ e^{−38(ln ln N)²}|A₀|` (moment + Markov)
  - [s] `step_clean` — `|A_alg \ A⁰_clean| ≤ L_N(1/3,1.50)` (L3.6(1))
  - [s] `step_wedge` — small wedge `≤ ½L_N(1/3,−0.14)|A⁰_clean|`
  - [s] `step_flat_large` — pairs with `f♭ > H₀` `≤ L_N(1/3,1.50)` (CRT, (3.2))
  - [s] `step_fpp_lower` — `f'' ≥ L_N(1/3,10.6)`
  - [s] `step_fpp_upper` — `f'' ≤ f♭K₀^rE_gcd^r L_N(1/3,4.01)` (classes (a)–(c))
  - [s] `step_numeric`
  - [ ] sublattice bound and pruning to `A⁰_clean`;
  - [ ] AP-admissible partners and final pruning.

### Tier 5 — §4 polynomial ensemble and descent

- [x] **D4.1** pinned lattice, boxes, Laplace law
  lean: `Sec4/Laplace.lean` :: `PolyCtx` (`h0`, `Hyp`, `Vec`, `cbar`, `coeff`, `f`, `fX`, `mN`, `rN`, `InLN`, `l1`, `linf`, `Bt`, `Bcore`, `Bmid`, `LNBt`, `αLap`, `GLap`, `Z0`, `E0`, `P0`)
  deps: D2.7 · paper: 2288–2320 · size: S
- [x] **L4.2(1)** algebraic and Archimedean properties
  lean: `Sec4/Lemma421.lean` :: `lemma_4_2_1` (helpers `fX_map_three`, `not_three_dvd_f`, `N_dvd_f`, `low_part_le`); `Alg/GaussMod.lean` :: `irreducible_rat_of_irreducible_mod`
  deps: D4.1, `PinnedMod3.lean` ✅, T0.7, L2.8(2) · paper: 2378–2392 · size: S–M
- [s] **L4.2(2)** global tails; capped layer-cake LLL sampler with TV bound
  lean: `lemma_4_2_2_tails`; `Sec4/Sampler.lean` :: `lemma_4_2_2_sampler` (with `PolyCtx.input`, `PolyCtx.encVec`)
  deps: P2.2(1,2), T0.4b, T0.2, T0.3, L2.8(0,2) · paper: 2393–2467 · size: L
  - [ ] dyadic layer weights and the inversion sampler for each `Rᵢ`;
  - [ ] uniform sampling on `L̃_N ∩ B_R` (LLL basis plus fundamental-domain rejection);
  - [ ] TV bound;
  - [ ] tails.
- [s] **L4.2(3)** fiber tail, mod-N decoupling, expectation transfer
  lean: `lemma_4_2_3` (with `EvalData`)
  deps: P2.2(2), L4.2(2) · paper: 2468–2564 · size: L
- [x] **L4.2(4)** multiplicative Laplace sub-averaging
  lean: `lemma_4_2_4` (helpers `PolyCtx.GLap_shift_le/ge`, `PolyCtx.shift_sum_bounds`)
  deps: D4.1 · paper: 2565–2590 · size: S
- [e1] **L4.3** level-0 rational smoothing — **hard**
  lean: `Sec4/Lemma43.lean` :: `lemma_4_3`, `lemma_4_3_local` (defs in `Sec4/Level0.lean`: `Gbox`, `rootPrimes`, `rrat`, `zab`, `Rq0`, `slopeBin`, `binCount`, `RationallyGood`, `goodRootPrimes`; in `Lemma43`: `zrat`, `nG`, `blockIdx`, `block`, `blockStart`, `subBlock`, `G0`, `halfPrimes`, `admPrimes`, `Fail`, `Eskew`, `zbar`, `tbar`, `Bstar`, `Yab`, `Wrat`, `μrat`, `Prune`, `adjSum`, `LocalSetting`)
  deps: L3.5(1,3,4a,4b), L3.6(1,2), T0.5, T0.2 · paper: 2591–2854 · size: XL
  Depth 1 (2026-11-26): `lemma_4_3_local` (per admissible `q₀` and sub-block `I`, failure count
  `≤ |I|/300`) proved from 7 steps by the union bound (skew; Chebyshev on `W_rat`; Markov on
  pruned pairs; Markov on the slope-bin sum) and `step_det`; `lemma_4_3` proved from it by
  summing over the `M_G²` sub-blocks (`card_G0_filter`) and over admissible primes, then Markov
  over `(g₀, g₁)` with `step_box`, `step_primes`. Generic `markov_count`.
  - [x] `step_box` — `(G+1)² < 4|G_box|` (truncated Möbius, `Sec4/BoxCount.lean`; density 3/π², margin 0.2757 vs 0.25)
  - [s] `step_primes` — `40|T| + 300|S∖T| < 60|P₀(g)|` (PNT, L3.6(1))
  - [x] `step_skew` — `Pr_I[q₀ ∣ g₀g₁ or r^{rat} skewed] ≤ 10^{−5}` (`skew_card`: ≤ 9q/S² skewed residues)
  - [s] `step_mu` — `μ_rat ≥ L_N(1/3,3.82)` (L3.5(4a),(3))
  - [s] `step_var` — `E_I[W²] ≤ (1+10^{−5})μ²` (L3.5(4a),(4b),(3), L3.6(2) proof)
  - [s] `step_prune` — `E_I[#pruned] ≤ 10^{−8}μ`
  - [s] `step_det` — `|R_{q₀}| ≥ W − #pruned − log₂N` off `E_skew` (deterministic; L3.5(1), (3.2))
  - [s] `step_bins` — `E_I[1_{G_box, ¬E_skew} ∑_{|α−β|≤1}N_αN_β] ≤ L_N(1/3,−0.185)μ²` (L3.5(4b))
  - [s] `step_numeric`
- [e1] **L4.4(1)** local second-moment concentration at algebraic nodes — **hard**
  lean: `Sec4/Lemma441.lean` :: `lemma_4_4_1` (defs in `Sec4/Concentration.lean`: `NodeData`, `NodeData.anc`, `NodeHyp`, `sliceS`, `sliceO`, `tuned1`, `tuned2`, `ν1`, `ν2`, `Xa`, `μnode`, `Yforb`, `Esk`, `E2`; in `Lemma441`: `US`, `UO`, `Zclean`, `NodeSetting`, `νν`, `Params.classA`, `Params.classB`)
  Depth 1 (2026-11-26): `lemma_4_4_1` proved from 8 steps. The assembly does the pair
  classification of `A_clean²` (diagonal, `E_q`, class (ii) counted by L3.6(4)(a), class (iii)
  counted by L3.6(4)(b), AP-admissible), the variance bound and Chebyshev (`E2_cheb`), and the
  `E_sk` summation. Moment steps are stated under both laws (`lap`); the `P₀ → P_Lap` transfer
  (`paper.txt:3125–3128`) is inside each step (split at depth 2). New `E2` calculus:
  `E2_nonneg`, `E2_one`, `E2_cheb`, `E2_mul`, `E2_of_Z0_eq_zero`; the older lemmas moved from
  `Sec6/Lemma46.lean` to `Sec4/Concentration.lean`.
  - [s] `step_Xa` — `X_a ≤ 1` (L3.5(1))
  - [s] `step_mu` — `μ_node ≥ L_N(1/3,2.04)`; `ν₁ν₂` comparable within `(ln N)^{10}` on `Λ_{q,r_q} ∩ B_q`
  - [s] `step_first_upper` — `E[X_a] ≤ (1+e^{−26(ln ln N)²})ν₁ν₂` (shift, P2.4, L3.5(4a),(3), L4.2(3a),(4))
  - [s] `step_first_lower` — `E[Z̃_clean] ≥ (1 − 12e^{−27(ln ln N)²})μ_node`
  - [s] `step_adm` — `∃ E_q`, `|E_q| ≤ 1`, AP-admissible pairs off `E_q`: `E[X₁X₂] ≤ (1+25e^{−27(ln ln N)²})E[X₁]E[X₂]`
  - [s] `step_close` — class (iii): `E[X₁X₂] ≤ L_N(1/3,0.08)ν₁ν₂(a₁)E[X₂]` (L3.5(4b))
  - [s] `step_esk` — `E[X_a 1_{E_sk}] ≤ L_N(1/3,−0.80)ν₁ν₂` (L3.6(3))
  - [s] `step_numeric` — Chebyshev constants: `900e^{−27(ln ln N)²} + 18((3+L(1.50))L(−2.04) + L(−0.06)(ln N)^{10}) ≤ e^{−25(ln ln N)²}`
  deps: P2.4, L3.5(3,4a,4b), L3.6(2–4), L4.2(1,3,4), L2.8(3) · paper: 2946–3079 · size: XL
  - [ ] shift parametrization by `P_anc`;
  - [ ] moment bounds via P2.4;
  - [ ] non-admissible pairs, Chebyshev, `E_sk`;
  - [ ] transfer `P₀ → P_Lap`.
- [e1] **L4.4(2)** level-0 algebraic roots
  lean: `Sec4/Lemma442.lean` :: `lemma_4_4_2` (defs `tuned0`, `X0a`, `ν0`, `μroot`, `Esk0` in `Sec4/Concentration.lean`; `U0`, `Zroot`, `RootSetting`, `AdjBins`, `Params.adjPartners` in `Lemma442`)
  Depth 1 (2026-11-26): proved from 8 steps; the assembly classifies pairs (diagonal, adjacent
  slope bins counted from `RationallyGood` via `sum_adjPartners_le`, non-adjacent bins), bounds
  the variance, applies Chebyshev (`E0_cheb`), sums `E_sk^{(0)}`. `E0` calculus added.
  - [s] `step_X0a` — `X_a^{(0)} ≤ 1` (L3.5(1))
  - [s] `step_mu` — `μ_root ≥ L_N(1/3,2.80)`; `ν₂` comparable within `(ln N)^5` on `R_{q₀}`
  - [s] `step_bins` — slope bins of `R_{q₀}` are `< M_bins` (geometry of `B_{q₀}`)
  - [s] `step_first` — `(1 ∓ e^{−26(ln ln N)²})ν₂(a)` bounds on `E[X_a^{(0)}]` (L3.5(4a))
  - [s] `step_far` — non-adjacent bins: `E[X₁X₂] ≤ (1+8e^{−27(ln ln N)²})E[X₁]E[X₂]` (L3.5(4a))
  - [s] `step_adj` — adjacent bins: `E[X₁X₂] ≤ (ln N)^4 ν₂(a₁)E[X₂]` (L3.5(4b), `u′ = 2`)
  - [s] `step_esk` — `E[X_a^{(0)}1_{E_sk}] ≤ L_N(1/3,−0.90)ν₂(a)` (L3.6(3), `u′ = 1`)
  - [s] `step_numeric` — `288e^{−27(ln ln N)²} + 18L(−2.80) + 36(ln N)^{14}L(−0.18) ≤ e^{−25(ln ln N)²}`
  deps: as L4.4(1), plus L4.3 · paper: 3080–3128 · size: M
- [~] **D4.5** `DescentTree` / `AlgNode`
  lean: abstract ✅ `Sec6/Descent.lean` :: `DescCtx.descentTree`, `algNode`, `rootTrial`, `nodeTrial`, `trialLoop` (+ `valid_descentTree`); program: `Sec6/Machine.lean` :: `factorProgram` (body `sorry`), entry `FactorProgram.descent`
  deps: D2.7, L3.5(1), L3.6(2), T0.3, T0.4 · paper: 3129–3214 · size: M
  Missing: the program and its refinement of the abstract tree.
- [s] **L4.6(1)** tree size and cofactor bound (cost form, §9)
  lean: `lemma_4_6_1`
  deps: D4.5, L2.8(3), L4.2(1) · paper: 3233–3246 · size: M
- [e1] **L4.6(2)** global descent readiness — **hard**
  lean: `Sec6/Lemma46.lean` :: `lemma_4_6_2` (defs `PolyCtx.SamplerLaw`, `PolyCtx.Qgood`, `PolyCtx.DescentReady`; about the abstract `descentTree`)
  Depth 1 (2026-11-26): `lemma_4_6_2` proved from 5 steps via the pointwise union bound
  `bad_le_badBound` (¬core, `gcd` events over `p ∣ N`, Markov at `|Q₀|/16`) and the `E2` calculus
  (`E2_mono/add/const_mul/sum/left/right`, `E2_badBound`); helper `Params.rootPrimes_gt_B` ✅.
  - [s] `lemma_4_6_2_step_tv` — `E_{μ⊗μ}Φ ≤ E_{P_Lap^{⊗2}}Φ + 4L_N(2/3,−1/2)` for `Φ ∈ [0,1]` (generic)
  - [x] `lemma_4_6_2_step_lead` — `P_Lap(p ∣ c_d) ≤ 3L_N(1/3,−5)` for `p > B`, `p ∤ g₀g₁` (shift + L4.2(2),(4))
  - [x] `lemma_4_6_2_step_deriv` — `P_Lap(p ∤ c_d, p ∣ g₁^{d−1}f̃′(c_d m_N)) ≤ 3L_N(1/3,−5)`, `p ∣ N`
    (both, and `root_bad_cross`, from `shift_core`/`shift_prob` in `Sec6/ShiftCore.lean`: L4.2(4) + tails of L4.2(2); algebra in `Sec6/ShiftSteps.lean`)
  - [e1] `lemma_4_6_2_step_tree` — `E_{P_Lap^{⊗2}}[treeFail q₀] ≤ ∑_{r ≤ r_max} (3log₂N)^r 2e^{−25(ln ln N)²}`
    (path telescoping; consumes L4.4(1),(2), L3.6(4), L4.2(2),(4)). Depth 1 (2026-11-26,
    `Sec6/Lemma46Tree.lean`): relaxed tree (`TNode`, `kids`, `rootKids`), `nodeBad`/`rootBad`,
    `nodeStep`/`rootStep`, `badSum`/`rootSum`, history slices `PolyCtx.slice`, `GoodNode`;
    proved by induction on the depth from 5 steps:
    - [x] `tree_local` — `Pr[FAIL] ≤ ∑_{r ≤ r_max} rootSum r` (program lemma: union bound, depth)
    - [e1] `tree_root_bad` — `E[1_core · rootBad] ≤ 2e^{−25(ln ln N)²}`; `Sec6/TreeRoot.lean`, proved from L4.4(2),
      `root_cancel_acc` and 2 steps: `root_bad_timeout` (`Pr[timeout] ≤ e^{−4(ln N)²}`; needs L3.6(2)),
      `root_bad_cross` ✅ (`P0(p ∣ f_c(a₀)) ≤ 3L_N(1/3,−5)` for `p ∈ (B, Y₂]`, `p ∤ b₀`); pointwise bound `rootBad_pt`.
    - [e1] `tree_node_bad` — `E[1_core · nodeBad] ≤ 2e^{−25(ln ln N)²}`; `Sec6/TreeNode.lean`, proved from L4.4(1),
      `cancel_clean`, `cancel_acc` and 1 step `node_bad_timeout` (needs L3.6(2)); pointwise bound `nodeBad_pt`, `entry_ok`.
    - [x] `tree_root_cancel` — one telescoping level at the root costs `3 log₂ N`; `Sec6/TreeRoot.lean`,
      proved from L4.4(2) and 3 proved steps (`root_cancel_acc`, `root_cancel_count`, `root_cancel_kid`,
      the last needing `X0a > 0`); new `f_range` (`f_c̃(a) ∈ [1, ⌊½√N⌋]` on `B̃`), `rootKids_congr`. `step_tree` moved there.
    - [x] `tree_node_cancel` — same at a node; `Sec6/TreeCancel.lean`, proved from L4.4(1) and 5 steps
      (`cancel_acc`: `Pr[accept a] ≤ 2X_a/μ`; `cancel_count`: `≤ log₂N` children; `cancel_kid`: child
      slices = parent slices cut by `f(a) = y`, children `GoodNode` when `X_a > 0` (§9); `cancel_clean`: `A_clean` clean
      (L3.6(4)); `cancel_numeric`). Proved: `E2_tower` (conditioning on `(f(a), f'(a))`),
      `E2_swap`, `E2_list_sum`, `slice_eq` (history slices = L4.4(1) slices), `kids_congr`, `nice_congr`.
  - [s] `lemma_4_6_2_step_numeric` — total failure `≤ 1/10`
  deps: L4.6(1), L4.2(2–4), L4.3, L4.4 · paper: 3247–3371 · size: L
  - [ ] leading-coefficient and derivative coprimality;
  - [ ] local goodness and backward path telescoping.

### Tier 6 — §5 certification and square roots

- [s] **L5.1(1)** norm and local lengths of `γ(a,b)` away from `c_d`
  lean: `Sec5/Certification.lean` :: `lemma_5_1_1` (defs `FormField`, `cd`, `ftil`, `fab`, `Hyp`, `θA`, `γ`, `γK`)
  deps: P2.5(1), T0.7 · paper: 3430–3441 · size: M
- [s] **L5.1(2)** `#H′ ≤ 2^{2d log₂(|Δ̃|+4) + d + d log₂ c_d}`, `≤ 2^{(ln N)²}`; discriminant of `K(√x)`
  lean: `lemma_5_1_2`, `lemma_5_1_2_size` (def `FormField.VA'`)
  deps: P2.5(2), L5.1(1), L2.8 · paper: 3442–3463 · size: M
- [e1] **L5.1(3)** Adleman characters, certification probability `≥ 99/100`, sampler — **hard**
  lean: `lemma_5_1_3_char` (defs `charIdeal`, `charVal`, `Ich`, `jointKernel`); `Sec5/Lemma513.lean` :: `lemma_5_1_3_cert` (defs `CertHyp`, namespace `Cert`: `kerSet`, `NearZero`, `Estar`, `Eexc`, `Lch`); `Sec5/Algorithms.lean` :: `lemma_5_1_3_sampler`
  deps: L5.1(2), C4, C6, C7, C8, C9, T0.4 (Cantor–Zassenhaus) · paper: 3464–3530 · size: XL
  Depth 1 (2026-11-26, `lemma_5_1_3_cert` only): `|E*| ≤ 1` from Landau–Page (`card_Eexc_le`),
  per-class bound `3|kerSet q| ≤ 2|I_ch|` (`kerSet_card`), union bound in counting form
  (`card_bad_le`, `count_final`), `E_ι ⊆ E_ι^exc` off failure (`jointKernel_subset`), assembly;
  consumes `lemma_5_1_2` (finiteness) and `lemma_5_1_2_size`.
  - [s] `step_Ich_upper` — `|I_ch| ≤ (½ + e^{−19}) Li(x_ch)` (Stark, C7(a) on `K/K`, `d` odd)
  - [s] `step_inert` — `q ∉ E_exc ⇒ #{χ̄(q) ≠ 1} ≥ (¼ − e^{−19}) Li(x_ch)` (inert ⇔ `χ̄ = −1`, C7(b))
  - [s] `step_stark` — injective `E* → ` real primitive characters of conductor `≤ exp((ln N)²)` with a zero `≥ 1 − 20/ln x_ch` (C6, C9, L5.1(2))
  - [s] `step_LP_numeric` — `20/ln x_ch ≤ c/ln Z_Q`, `Z_Q ≥ 3`
  - [x] `step_numeric` — `2·2^{(ln N)²}(2/3)^{L_ch} ≤ 1/100` (proved)
- [~] **L5.2** 3-adic Newton–Hensel square root
  lean: `Lemma52.lean` ✅ (`newton_step`, `newton_iterate`, `sqrt_unique_mod_pow`, `span_three_isMaximal`, `lemma52_exact`); `Sec5/Certification.lean` :: `lemma_5_2_bound` `[s]`; `Sec5/Algorithms.lean` :: `lemma_5_2_alg` `[s]` (def `FormField.Γtil`)
  deps: P2.5(2), T0.7, T0.3 · paper: 3531–3637 · size: M
  - [x] Newton invariants, uniqueness mod `3^{2^K}`, exact recovery of `±β`
  - [s] integrality and coefficient bound (`lemma_5_2_bound`): Cauchy root bound, `|Δ̃| ≥ 1`
  - [s] the algorithm (`lemma_5_2_alg`)
- [x] **L5.3** Dixon fruitfulness
  lean: `Dixon.lean` :: `dixon_fruitfulness`, `dixon_fruitfulness_prob`

### Tier 7 — §6 algorithm and main theorem

- [~] **D6.1** `Factor` / `SingleSplit` / outer phase
  lean: abstract outer phase ✅ `Sec6/Phase.lean` :: `Phase.setupLaw` (Steps 1–2), `trialLaw` (Step 3(b–c)), `finish` (Step 4), `outerPhase` (an instance of `Phase.OuterPhase`); program: `Sec6/Machine.lean` :: `FactorProgram`, `factorProgram pp` (body `sorry`), `factorP`, `phaseP`, `descentP`
  deps: D4.5, L2.8(0), L4.2(2), L5.1(3), L5.2, T0.4, T0.4b, P2.3(1c), C8 · paper: 3676–3828 · size: L
  Subroutines come from the algorithmic lemmas (via `Classical.choose`). Relate to `Driver.lean`
  `factorWith` ✅.
- [s] **T6.1** Step 1: zero error and deterministic termination within `K N (log₂N)³ + K`
  lean: `step_6_1`
  deps: D6.1, `factorWith_correct` ✅, T0.3, C8 · paper: 3829–3839 · size: M
- [e1] **T6.2** Step 2: worst-case workspace `≤ L_N[1/3,38]` (program level)
  lean: `Sec6/Budget.lean` :: `step_6_2` (proved from `step_6_2_rec` + `LeL13_of_rec`);
  `step_6_2_rec` (`S(N) ≤ e^{37.6Λ} + S₁ + S₂`) proved from the steps and `lemma_4_6_1`
  deps: D6.1, L4.6(1), L5.1(3), L5.2, T0.1 · paper: 3840–3877 · size: M
  - [s] `step_6_2_base` — `S(N) < ∞` for all `N ≥ 2`
  - [s] `step_6_2_factor` — worklist: `L(1) + C₀ + max_{N₀<N₂≤N} S_SingleSplit(N₂)`
  - [s] `step_6_2_singleSplit` — `L(1) + S_phase(N)`
  - [s] `step_6_2_phase` — `L(37.4) + max_{M≤√N/2} S(M) + max S_DescentTree`
- [e2] **T6.3** Step 3: outer-phase success probability `> 1/3`
  lean: `step_6_3` (program level, `[s]`); abstract: `Sec6/Step3.lean` :: `Phase.step_6_3_abstract` (proved modulo steps), core `Sec6/PhaseCore.lean`
  deps: P2.3(2) ✅, L4.2(2), L4.3, L4.6(2), L5.1(1,3), L5.2, L5.3 ✅, T0.2, C1 · paper: 3878–3959 · size: L
  Depth 1 (generic phase, `PhaseCore`): setup law + blind collector `Phase.Blind` (weighted trial
  coins `ρ`; `Blind.ofDist` turns a trial law into a collector, `ofDist_trialRate` ✅).
  - [x] `Phase.OuterPhase.phase_success` (assembly, `(3/4)(98/100)(99/100)(1/2) > 1/3`)
  - [x] `Phase.Blind.blind_success` (core: `≥ (99/100)(1/2)`), from the three steps below
  - [s] `step_count` — Chebyshev on i.i.d. hits, `Pr[#hits < R] ≤ 16/(225R) < 1/100`
  - [s] `step_dixon` — L5.3 variant for draws in `{1..N−1}` (twist of `z_{m₀}`, `m₀ ∈ T`)
  - [s] `step_direct` — trial splits verified; non-unit `w_m` gives `1 < gcd(z_m,N) < N`
  Depth 2 (concrete phase `Phase.outerPhase`, D6.1 abstract):
  - [x] `step_6_3_abstract` — instantiates `phase_success` with `Setup.Good`, `p = 2e^{−3.1Λ̂}`;
    proves `R_tot ≥ 8`, `16R_tot ≤ M_cap p`, `TrialRate p` (from `smoothRate` + `descents` +
    `rate_numeric`)
  - [x] `step_6_3_splitsProper`
  - [x] `step_6_3_smoothRate` — P2.3(2) rate `L(1/3,−3.05)` in `TrialRate` shape, from `prop23_2`
  - [s] `step_6_3_p23_numeric` — `|Q| ≥ 16` and the P2.3(2) bound `≥ L(1/3,−3.05)` (needs C1)
  - [s] `step_6_3_setup` — Steps 1–2 give a proper early split or a good setup w.p. `≥ (3/4)(98/100)`
    (L4.3, L4.6(2), L5.1(3), L4.2(1), T0.7 for `CertOK`)
  - [s] `step_6_3_descents` — on `SplitEvent(Q_good)` the trial hits w.p. `≥ 1 − 2r₀(ln N)^{−2}`
  - [s] `step_6_3_rate_numeric` — `2e^{−3.1Λ̂} ≤ (1 − 2r₀(ln N)^{−2}) L(1/3,−3.05)`
  - [s] `step_6_3_finish` — `FinishSpec` on good setups (parity, L5.1(1), L5.2, (6.1))
  Next: the refinement `phaseP` ≥ abstract phase − `o(1)` (needs the program), then `step_6_3`.
- [e1] **T6.4** Step 4: expected runtime `≤ L_N[1/3,104]` (program level)
  lean: `Sec6/Budget.lean` :: `step_6_4` (proved from `step_6_4_rec` + `LeL13_of_rec`, closure
  `Asymptotics.lean` :: `strong_induction_closure3` ✅, two recursion scales `√N/2` and `N^{1/10}`);
  `step_6_4_rec` (`T(N) ≤ e^{92Λ} + e^{21.4Λ}S₁ + e^{24Λ}S₂`) proved from the steps, `lemma_4_6_1`
  and `step_6_4_absorb` ✅
  deps: T6.1–T6.3, L4.6(1), T0.3 · paper: 3960–4014 · size: M
  - [s] `step_6_4_base` — `E[T(N)] < ∞` for all `N ≥ 2` (from D9a's caps; not from `step_6_1`)
  - [s] `step_6_4_factor` — worklist: `L(19) + 2log₂N (C₀ + max_{N₀<N₂≤N} E[T_SingleSplit(N₂)])`
  - [s] `step_6_4_singleSplit` — Wald + T6.3: `L(1) + 6 E[T_phase(N)]`
  - [s] `step_6_4_phase` — `L(91) + L(21.2) max_{M≤√N/2} E[T(M)] + L(21.2) max E[T_DescentTree]`
    (frame-charged exponents of §12: Gaussian elimination `L(90.5)`)
- [~] **T6.5** program-level theorem and `theorem_1_1_of_classical`
  lean: `Sec6/Budget.lean` :: `factoring_program_exists` (proved from T6.1, T6.2, T6.4, L2.8(0), C8); `Main.lean` :: `theorem_1_1_of_classical` (proved from `factoring_program_exists`, `Model.compile`, `Model.tm2_to_ktm`, `LeL13_transfer`)
  deps: T6.1–T6.4, T0.8, T0.1 · size: done modulo deps
- [ ] **T6.6** `theorem_1_1` (unconditional, stretch goal M7)
  deps: T6.5, C1–C8 · size: S once the deps are done

---

## 9. Issues / deviations log

Record here any statement change, error found in the paper, weakening of a classical input, or
substitution.

| Date | Item | Issue | Resolution |
|---|---|---|---|
| 2026-11-25 | D5 / C8 | AKS is not formalized | Owner decision: AKS is a `ClassicalInputs` field (C8), `AKSSpec`. |
| 2026-11-25 | C6, C7 | Mathlib's `dedekindZeta` is only the Dirichlet series, and Mathlib has no Artin symbols. | Added classical input `DedekindZetaContinuation` (Hecke); `dzeta K` is the chosen continuation. C7 is stated only for `E = K` and `[E:K] = 2` (non-trivial class = inert primes), a special case of Lagarias–Odlyzko. |
| 2026-11-25 | D2.7 | The paper's parameters come from rounded approximations. | `Params` holds the approximations and rounded integers as data. `Params.Spec` states the tolerances of Def. 2.7. Later results have the form `EvParams Φ`. |
| 2026-11-25 | L3.5(3) | "Two scales in the range of Lemma 2.8(4)" is informal. | Both scales satisfy `Params.TunedGood` with bound `≤ 0.96` and lie in `[B^40, N]`. |
| 2026-11-25 | L3.6(4), L4.4 | L4.4 refers to "the set `A_clean` from Lemma 3.6(4)", built inside a proof. | L3.6(4) is stated as `∃ A, CleanSet A`; L4.4 holds for *every* `A` with `CleanSet A`. |
| 2026-11-25 | L3.6(4) | "`a*_t > 4E_q`" is ambiguous for a pair. | Read as `(a*_t).1 > 4E_q`. |
| 2026-11-25 | L4.4 | The statement is symmetric in `ι`. | The side index is dropped: side `S` carries `q`, side `O` is the other. |
| 2026-11-25 | L5.1(3) | `χ̄_{ℓ,s}(x)` uses `ord_𝔏` and reduction mod `𝔏`. | `FormField.charVal`: write `x ℓ^{−k} = a/b` with `a, b ∉ 𝔏` (by choice); the value is `+1` iff `ab` is a square mod `𝔏`. Well-definedness is part of `lemma_5_1_3_char`. The probability is a count over all `L_ch`-tuples. |
| 2026-11-25 | P2.5(1) | `V_A` must be a subgroup before P2.5(1) is proved. | `lenK_mul`, `lenK_one` are separate sorried lemmas; `VA` is built from them. |
| 2026-11-25 | §5 | Paper objects `K_ι, θ_ι` are attached to `f_{c̃(ι)}`. | §5 is stated for a generic `FormField`; §6 instantiates it (T0.7). |
| 2026-11-25 | T0.3 | Design of the cost model | Option 1b, "frame-local RAM" (§12). Runs that do not halt have time and space `⊤`, so a finite `worstSpace` also certifies halting on every coin sequence (paper §6 Step 1). |
| 2026-11-25 | T0.8 | The machine reads one coin per transition; the program reads coins on demand. | `compile` is stated in distributional form. If a polylog factor is needed, weaken it. |
| 2026-11-25 | L2.8(0) | The algorithm uses parameters computed on demand by its own subroutines. | `ParamProgs` define `pp.toParams N`. Algorithmic statements are about `P = pp.toParams N`, and `pp.Good` gives `Spec`. |
| 2026-11-25 | L4.2(2) | Capped vs uncapped sampler | Only the capped sampler (used in §6) is stated: polylog cost, `FAIL` w.p. `≤ e^{−5(ln N)²}`, TV error `L_N(2/3,−1/2) + e^{−5(ln N)²}`. |
| 2026-11-25 | L4.6(1) | "Visits ≤ … nodes; every integer passed to Factor is ≤ N^{1/10}" refers to the inside of a run. | Stated in cost form: `E[T_DescentTree] ≤ e^{(ln ln N)²} L(1/3,2.06) ((log N)^K + sup_{m ≤ N^{1/10}} E[T_Factor(m)])`, plus the matching space bound. |
| 2026-11-25 | L4.6(2) | `P_alg` is the sampler's output law. | Stated for every law `μ` on `L̃_N ∩ B̃` within `2 L_N(2/3,−1/2)` of `P_Lap` in TV. |
| 2026-11-25 | D4.5, D6.1 | The program is not written yet. | `factorProgram aks pp` is a sorried definition with entry points `factor`, `outerPhase`, `descent`. |
| 2026-11-25 | T6.2, T6.4 | Exponents | Program level: time 104, space 38, as the paper's proof gives. `theorem_1_1_of_classical` turns these into 105 and 40 via `LeL13_transfer`. |

| 2026-11-25 | T0.4b | Cost exponent | The paper quotes `O(n⁶ (log B₀)³)` bit operations. The program is charged the frame size on every statement and recomputes the Gram–Schmidt table in every step, so the proved bound is `2^34 S^12` (`S = n + m + size B0 + 2`). Only polynomiality is used (L4.2(2) needs `(ln N)^{O(1)}`). |
| 2026-11-25 | T0.3, L4.2(2) | `Prog.runFuel` places the input in the scalars of the main frame, and scalars are only addressed by constants, so a `Prog` cannot read a variable-length input such as `PolyCtx.input` (length `d + 3`). | Open. Fix before proving `lemma_4_2_2_sampler` (e.g. also place the input as array `0`, or change the sampler's input encoding). The LLL procedure is usable as a subroutine via `lllCall_spec`. |
| 2026-11-25 | L4.2(4) | The statement is false when `U = ∅` and `εtail < 0` (the lower bound becomes `−εtail ≤ 0`). | Added the hypothesis `0 ≤ εtail` (implicit in the paper; the lemma had no users). |
| 2026-11-25 | D1, D9 | Work order | Owner decision: switch from leaf-first to breadth-first, risk-weighted expansion (D9, §0.2 step 1a, §11). |
| 2026-11-25 | T6.3, D6.1 | `step_6_3` is about `factorProgram`, whose body is `sorry`, so it cannot be expanded. | Abstract layer: the outer phase as an experiment (`Sec6/PhaseCore.lean`), parametric in its subroutines, with interface hypotheses. The abstract phase draws exact uniforms; capped draws and their `o(1)` timeouts go to the refinement step `phaseP` ≥ abstract (to be stated). |
| 2026-11-25 | T6.3 | Sanity check: `rootPrimes g₀ g₁ = ∅` when `g₀ g₁ = 0` (every `q` divides 0). | `step_6_3_p23_numeric`/`smoothRate` assume `g ∈ Gbox`. |
| 2026-11-25 | D6 | Owner permission to review the paper critically before further formalization. | Review in `REVIEW.md`: (1) audit of the exponent ledger, (2) critical read of L3.5(4a) → L3.6(4) → L4.3 → L4.4 → L4.6(2). Lean work on the instantiation of T6.3 paused until the review is done. |
| 2026-11-25 | C8 / D5 | `AKSSpec` (time `O(log¹¹)`, space `O(log⁷)` in the frame-local cost model) was very likely unsatisfiable (REVIEW.md §4). | Done (owner-approved): C8 is now `AKSMachineSpec` (the paper's Turing-machine statement); new primitive `Stmt.primeTest`; `Model.compile` takes C8; the `aks` parameters of `factorProgram`, L4.6, L5.1(3) sampler and T6.1–T6.4 are gone. |
| 2026-11-25 | C2 | Flagged: the Lean Brun–Titchmarsh uses floors. | Withdrawn: primes in `(u, u+h]` = primes in `(⌊u⌋, ⌊u+h⌋]`; the statement is literally Montgomery–Vaughan's. |
| 2026-11-25 | L5.1(3) | Uses `ζ_F = ζ·L(·, χ_{D_F})` for quadratic `F` (Stark → Landau–Page), which was not among the classical inputs. | Done (owner-approved): classical input C9 `QuadraticZetaFactorization`. |
| 2026-11-25 | L4.6(2) | Statement audit: derivative coprimality had crossed indices (`f̃₂′` at `c_{1,d} m_N`). | Fixed to `f̃′_ι(c_{ι,d} m_N)` as in the paper (p. 39). No users. |
| 2026-11-26 | T6.3 | `Phase.Blind` drew trial coins uniformly from a finite type; the concrete trials are probabilistic programs. | Trial coins now carry a finite law `ρ`; `Blind.ofDist` realizes any trial law (coin table over `w`, product weight). `OuterPhase.setup` is a `Dist`. |
| 2026-11-26 | D4.5, D6.1 | Abstract versions (D9). | `Sec6/Descent.lean`, `Sec6/Phase.lean`, in the monad `Dist` (`Sec6/Dist.lean`). Deviations, all to be absorbed by the program refinement: exact uniform draws and exact Bernoulli (no caps/timeouts); `Factor` and Lemma 5.2 replaced by their outputs (true factorization; a chosen `β ∈ ℤ[X]` with `f̃ ∣ β² − Γ̃`); Gaussian elimination = a fixed choice of 3 independent null vectors; `AlgNode` with fuel `J` (FAIL when exhausted; never reached under `Valid`); children visited side `ι` then `ι′`, primes increasing; Step 1 gates checked in the order `g*₁, g*′₁, g*₂, g*′₂` (first value `≠ 1` decides); `P_alg` is a parameter `palg`; Step 2's `I_ch` and Step 4's lengths/characters read field-free from `f̃` (`IchV`, `lval`, `jacobiSym`). |
| 2026-11-26 | L4.6(2) | Was stated against the sorried program and with `μ : Vec →₀ ℝ`. | Restated (no users) against the abstract `descentTree`, with `μ : Dist C.Vec` and `PolyCtx.SamplerLaw`; moved to `Sec6/Lemma46.lean`. |
| 2026-11-26 | T6.3 | Sanity check: `step_6_3_descents` is false for `r₀ = 0` (`x₁ = y₁ = 1` is rejected), `step_6_3_finish` needs `Spec` (`y_{s,a} ≤ y(j)`). | Both stated under `EvParams`. |
| 2026-11-26 | L4.4(1) | Skeleton: the paper proves the moment bounds under `P₀` and transfers them to `P_Lap` at the end ("preserving every stated inequality", `paper.txt:3125–3128`). | Moment steps are stated for both laws with the paper's constants; at depth 2 each splits into its `P₀` part and the transfer (L4.2(3)(c)). If the transfer loses a constant, log it here. `lemma_4_4_1` moved to `Sec4/Lemma441.lean` (statement unchanged; no users). |
| 2026-11-26 | L4.3 | Skeleton (D9) statement choices. | `lemma_4_3` moved to `Sec4/Lemma43.lean` (statement unchanged; no users). Blocks: `blockIdx g = ⌊(g−G)M_G/(G+1)⌋`. "Non-rounding-boundary" is made precise in `Bstar`: the tuned pair of `z_{a,b}` equals `(ū, ȳ)` on all of `I` (with `z` rational, so it is defined off the lattice too). `Prune` counts only pairs with `Y_{a,b} ≠ 0` (weaker than the paper's count, enough). The paper's `≤ 1/300` per `(q₀, I)` is stated as a count (`300·#fail ≤ |I|`) and summed over sub-blocks, so unequal block sizes need no argument. `step_primes` packages "`|Q_exc| = o(Q₀/ln Q₀)`" plus the `q₀ ∣ 3Ng₀g₁` primes with the constants the Markov step needs. |
| 2026-11-26 | L3.6(4) | Skeleton (D9) statement choices. | `lemma_3_6_4` moved to `Sec3/Lemma364.lean` (statement unchanged; no users). `A_clean` is explicit (`AcleanSet`: `4·badCount ≤ |A⁰_clean|`). `step_ii` absorbs the union over the `2r` pairs `(t, Y)` and the two `e^{−150(ln ln N)²}` sub-deletions into one bound `e^{−38(ln ln N)²}|A₀|`. `f♭` is taken with `V = r + 1` (`fflat`), `f'' = f / gcd(f,3)` (`fpp`); `step_fpp_upper` is the general inequality `f'' ≤ f♭K₀^rE_gcd^r L_N(1/3,4.01)` (no assumption `f♭ ≤ H₀`), so the paper's contradiction is the numeric `H₀K₀^rE_gcd^r L_N(1/3,4.01) < L_N(1/3,10.6)`. The paper's final `|A_clean| ≥ (1 − e^{−34(ln ln N)²})|A₀|` needs `4L_N(1/3,1.50) ≤ (e^{−34} − e^{−35})L_N(1/3,3.99)` (in `step_numeric`). `markov_count` moved here from `Sec4/Lemma43.lean`. |
| 2026-11-26 | L3.5(4a) | Skeleton (D9) statement choices. | `lemma_3_5_4a` moved to `Sec3/Lemma354a.lean` (statement unchanged; no users). All sums over `n′` run over `[1, 2z₀]` (contains every support: `ψ₊` lives on `g n′/X₀ ∈ [1/2, 2]`, `X₀ ≤ z₀`). The principal character's sum is `M_ψ` without coprimality (`w′(n′) ≠ 0` forces `gcd(n′, m′) = 1`). `X₁` = nonprincipal `χ mod m′` with `(cond χ, χ*) ∈ X_heavy`, `X₂` = the rest. Lemma 3.1 enters through `CutoffPair` (its conclusion, as a predicate); steps hold for both `ψ₋`, `ψ₊`. The heavy bullet is split into `heavy_each`, `heavy_count`, `numeric`. The paper's `χ(z₀′)` is read as `χ̄(z₀′) = χ(z₀′^{−1})`. Sanity: `m_AP = 0`, `R = 0`, `X₀ ≤ 0` are excluded by the hypotheses (`step_params`; cf. REVIEW.md); `m′ = 1` is fine (`X_all = ∅`). |
| 2026-11-26 | L5.1(3) | Skeleton (D9) statement choices. | `lemma_5_1_3_cert` moved to `Sec5/Lemma513.lean` (statement unchanged; no users). `kerSet I q` asks `χ̄ = 1` for *every* representative of `q`, so well-definedness of `χ̄` on `H′` stays inside `step_inert` (it is not needed for the assembly). `E*` is defined through `NearZero`: *some* representative `x` and *some* quadratic `L ⊇ K` containing `√x` with `ζ_L(β) = 0`, `β ∈ [1 − 20/ln x_ch, 1)` (`dzeta`); `E_exc = E* ∪ {1}` is only used through `|E_exc| ≤ 2` (no subgroup structure needed). Only the upper bound `|I_ch| ≤ (½ + e^{−19})Li(x_ch)` is used; then `(¼ − e^{−19}) ≥ ⅓(½ + e^{−19})` gives `> ⅓|I_ch|`. The Stark/C9 output is packaged as an injection `E* → Σ m : ℕ+, DirichletCharacter ℂ m`; Landau–Page is applied in the assembly with `Z = exp((ln N)²)`. `(L̂₁+1)² ≥ (ln N)²` from `Spec.L1h_near`. |
| 2026-11-26 | L4.6(2) `step_tree` | Skeleton (D9) statement choices for the path telescoping. | `step_tree` moved to `Sec6/Lemma46Tree.lean` with `treeFail` (statement unchanged). The paper's chain argument is recast as a recursion on a *relaxed* tree: children without the filter `p ∤ c_{s,d}` but with `p ∤ b` (program children satisfy it automatically: `p ∣ f_s(a,b)`, `gcd(a,b) = 1`, `p ∤ c_{s,d}`; it makes `p ∣ f(r_p,1)` automatic, so `slice v s ∩ {f(a) = y_s} = slice k s`). Without `p ∤ b` the cancel steps would be false for adversarial `φ` (child slice smaller than the parent's sub-slice). `nodeBad` collects every failure mode (not locally good ⇒ 1; entry checks, trial-loop `FAIL`, non-nice pick); child gates never fail for program children, so `Nice` does not mention them. Root cross-divisibility is restricted to `p₁ ∤ b₀`, as in the paper. History slices include `q ∣ f(r_q,1)` on the special side (as `sliceS` of L4.4(1)). `GoodNode` = `NodeHyp` for some ancestor primes/buckets + both slices meet `B̃_core`. The cancel steps take any `φ ≥ 0` with `K ≥ 0`. |
| 2026-11-26 | T6.2, T6.4 | Skeleton (D9): exponent bookkeeping. (1) The existing closure `runtime_closure_104` has one recursion scale (`M ≤ √N/2`). Bounding the descent's `Factor` calls on `M ≤ N^{1/10}` by it gives `21.15 + 2.06 + 0.1 + 104·2^{-1/3} ≈ 105.9 > 104`: does **not** close. The paper uses the `N^{1/10}` scale (`104·10^{-1/3} < 48.28`). (2) `step_6_1` (halting only, D9a) does not give `C_time < ∞`. (3) Frame-charged costs (§12) change the non-recursive phase cost from the paper's `L(55)` to `L(90.5)`. | (1) New `strong_induction_closure3` (two scales + additive term; also serves the additive space recursion). All terms close: `92 < 104`, `21.4 + 82.55 < 104`, `24 + 48.27 < 104`; space `37.6 < 38`. (2) Separate steps `step_6_4_base`, `step_6_2_base` (finiteness from D9a's caps). (3) Phase step stated with `L(91)`. `step_6_2`, `step_6_4`, `factoring_program_exists` moved to `Sec6/Budget.lean`; `FactorProgram` gets the entry `singleSplit`. Each step is stated for one procedure; the programs' additivity of costs is inside the steps. |
| 2026-11-25 | T6.1, D6.1 | 1:1 interleaving of the randomized thread with trial division is a TM device that does not fit the frame-local language and does not give `O(N log³N)` there. | Done (owner decision, option B, D9a): phase cap `⌈3 ln N⌉` + trial-division fallback; `step_6_1` states correctness and halting only. Revisit (option A) if needed. |
| 2026-11-26 | L4.6(2) `cancel_acc` | The statement needs `μ_node > 0`, which comes from L3.5(3) (hence C1); with `μ_node = 0` the right side `2X_a/0 = 0` would make it false. | `lemma_4_6_2_cancel_acc` now takes `(hC : ClassicalInputs)`; the only call site (`tree_node_cancel`) has `hC`. Proved. |
| 2026-11-26 | L4.6(2) `cancel_kid` | The `GoodNode` conjunct was unprovable as stated: `E_sk(a)` excludes bad primes only up to the tuned `y_{s,a} = ygrid k ℓ*` with `ℓ* ≥ ⌊10·ucap·(½ − κ₀)⌋ > 0`, so `y_{s,a} ≈ e^{−0.15} y(j) < y(j)`, while children range over primes `≤ y(j)`; a child prime in `(y_{s,a}, y(j)]` can be exceptional or skewed (reasoned, no concrete counterexample). The paper implicitly uses `X_a > 0` (an accepted pick has it). | The `GoodNode` conjunct of `cancel_kid` now assumes `0 < X_a` (sorried step, one user). `tree_node_cancel` (statement unchanged) restricts the children term to `X_a > 0`; picks with `X_a = 0` have acceptance 0 by `cancel_acc`. Same pattern in the proved `root_cancel_kid` (`X0a > 0`). Audit for the same class (child validity without `X_a > 0`): no other instance; L4.4(1)/(2) `E_sk` bounds are `X_a`-weighted, `cancel_count` and `tree_local` hold without it. |

---

## 10. Progress log

| Date | Items changed | Audit (`sorryAx` dependents) | Notes |
|---|---|---|---|
| (initial) | — | 1 (`theorem_1_1`) | Plan created. Already done: P2.2(1), P2.3(1), P2.3(2), the conductor part of P2.5(2), part of L5.2, L5.3, Driver, PinnedMod3, IrredCount, runtime closure. |
| 2026-11-25 | infra | 1 | `git init`; `lakefile.toml` (Lean 4.36, local Mathlib); `scripts/status.sh` + `scripts/Audit.lean`; `External/PROVENANCE.md`; `Statement.lean` frozen; decisions recorded. |
| 2026-11-25 | M1, mathematical part | 48 | C0–C7, D2.7, L2.8(1–4,V), L3.1–L3.6, D4.1, L4.2(1,2-tails,3,4), L4.3, L4.4, P2.2(1′,2), P2.4, P2.5(1,2), L5.1(1,2,3), L5.2 bound. |
| 2026-11-25 | M1 complete | 66 (60 direct holes) | Cost model (`Model/Prog.lean`), `compile`, C8, L2.8(0), algorithmic statements, `factorProgram` (sorried), L4.6, T6.1–T6.4. `factoring_program_exists` and `theorem_1_1_of_classical` proved from these. |
| 2026-11-25 | metadata | 66 | `PLAN.md` reorganized (status header, sorry inventory, conventions, Lean wiring); `FORMALIZATION.md` roadmap refreshed. |

| 2026-11-25 | T0.1 | 65 (59 direct holes) | `LeL13_transfer` proved (moved to `Asymp/LNotation.lean`), plus `polylog_le_L13`, `LeL13` closure lemmas, `Fc = L13` bridge. |
| 2026-11-25 | L2.8(S,1,2,3,4,V) | 57 (51 direct holes) | Lemma 2.8 proved except computability L2.8(0). New files `Asymp/Growth.lean`, `Params/{Defs,Basic,Ladder,Part2,Exists,Tuned,Cases}.lean`. |
| 2026-11-25 | L4.2(4) | 56 (50 direct holes) | Laplace sub-averaging proved. |
| 2026-11-25 | L4.2(1) | 55 (49 direct holes) | `lemma_4_2_1` moved to `Sec4/Lemma421.lean` and proved; Gauss mod-p lemma. |
| 2026-11-25 | P2.2(1′) | 54 (48 direct holes) | `|det B| = N` and parallelepiped bound. |
| 2026-11-25 | L3.5(1) (math part) | 53 (47 direct holes) | Support, size and value of `w̃` via permutation counting. |
| 2026-11-25 | P2.5(1) (`lenK_mul`, `lenK_one`) | 47 (45 direct holes) | `VA`, `VA'`, `jointKernel`, `lenK_inv` now sorry-free. |
| 2026-11-25 | T0.4b, T0.3 (generic lemmas) | 47 (45 direct holes) | LLL as a verified program: correctness, termination, lattice preservation, polynomial time/space (`Lattice/*.lean`); program logic `Model/Hoare.lean`. No new holes. |
| 2026-11-25 | plan | 47 (45 direct holes) | Work order changed to breadth-first (D9); Pass 1 defined in §11. |
| 2026-11-25 | T6.3 `[e1]` | 54 (49 direct holes) | Pass 1 skeleton of T6.3: abstract phase, assemblies `phase_success`, `blind_success`, `step_6_3_smoothRate` proved modulo 4 steps. |
| 2026-11-25 | audit | 54 (49 direct holes) | Statement audit of all holes (REVIEW.md §5): `lemma_4_6_2` fixed. `polyCtx_exists` proved (`Sec4/NonVacuity.lean`). Cost ledger in the frame-local model (REVIEW.md §7). |
| 2026-11-25 | C8, C9, D9a | 54 (49 direct holes) | C8 restated as the paper's TM statement + `primeTest` primitive; C9 added; `step_6_1` without the time bound (option B). |
| 2026-11-26 | D4.5, D6.1 (abstract), T6.3 `[e2]`, L4.6(2) | 59 (53 direct holes) | `Sec6/Dist`, `Sec6/Descent`, `Sec6/Phase` (no holes); `step_6_3_abstract` proved modulo 4 new steps; `lemma_4_6_2` restated against the abstract tree. |
| 2026-11-26 | L4.6(2) `[e1]` | 64 (57 direct holes) | `lemma_4_6_2` proved modulo 5 steps (TV transfer, leading coefficient, derivative, path telescoping, numerics); `E2` calculus, `Dist.expect_one_sub`. Sanity: steps checked for vacuity/degenerate cases (`p ≤ B` excluded, `gcd` condition added to `treeFail`, `|Q₀| = 0` handled). |
| 2026-11-26 | L4.4(1) `[e1]` | 72 (64 direct holes) | `lemma_4_4_1` (moved to `Sec4/Lemma441.lean`) proved modulo 8 steps; pair classification, variance, Chebyshev, `E_sk` sum in Lean; `E2` calculus moved to `Sec4/Concentration.lean`. Sanity: `lap = true` steps need `Z₀(U ∩ L̃_N) > 0` (true by L4.2(3)(b)); the assembly derives it from `step_first_lower`. |
| 2026-11-26 | L4.4(2) `[e1]` | 80 (71 direct holes) | `lemma_4_4_2` (moved to `Sec4/Lemma442.lean`, statement unchanged) proved modulo 8 steps; adjacent-bin pair count derived from `RationallyGood` (needs `step_bins`); `E0` calculus with `E0_cheb`. |
| 2026-11-26 | L3.6(4) `[e1]` | 104 (90 direct holes) | `lemma_3_6_4` (moved to `Sec3/Lemma364.lean`) proved modulo 11 steps; union of the five deletions (`lemma_3_6_4_A0clean`), the `f♭` dichotomy (`flat_small`, `sbad_pairs`), Markov by double counting of ordered pairs, partner count. |
| 2026-11-26 | L3.5(4a) `[e1]` | 112 (96 direct holes) | `lemma_3_5_4a` (moved to `Sec3/Lemma354a.lean`) proved modulo 7 steps; reduction, sandwich (`Sig_mono`), orthogonality (`step_orth`, proved via `DirichletCharacter.sum_char_inv_mul_char_eq`), `X₁/X₂` split, assembly. |
| 2026-11-26 | L5.1(3) `[e1]` | 116 (99 direct holes) | `lemma_5_1_3_cert` (moved to `Sec5/Lemma513.lean`) proved modulo 4 steps; Landau–Page repulsion `|E*| ≤ 1`, per-class bound, union bound by counting, numerics (`step_numeric`, proved). |
| 2026-11-26 | L4.3 `[e1]` | 90 (79 direct holes) | `lemma_4_3` (moved to `Sec4/Lemma43.lean`) proved via `lemma_4_3_local` modulo 9 steps; block decomposition, three Markov steps, Chebyshev, union bound, global Markov in Lean. Sanity: `step_det` checked against `Rq0` membership (lattice condition from `q₀ ∣ ag₁ − bg₀`, tuned pair from `Bstar`, squarefreeness from `Prune`). |
| 2026-11-26 | T6.2, T6.4 `[e1]` | 126 (105 direct holes) | `Sec6/Budget.lean`: `step_6_2`, `step_6_4` proved from 4 + 4 steps via `step_6_2_rec`, `step_6_4_rec` (absorption of polylog/`e^{(ln ln N)²}` factors proved), `LeL13_of_rec`; two-scale closure `strong_induction_closure3`, `Lam_rpow_tenth_le`, `exp_loglog_sq_le_L13`. |
| 2026-11-26 | L4.6(2) `step_tree` `[e1]` | 131 (109 direct holes) | `Sec6/Lemma46Tree.lean`: `lemma_4_6_2_step_tree` proved by induction on the depth from 5 steps (localization, bad root/node, two cancel steps); nonnegativity of the relaxed-tree sums. Sanity: cancel steps checked for slice refinement (led to the `p ∤ b` filter, §9). |
| 2026-11-26 | L4.6(2) `tree_node_cancel` `[e1]` | 136 (113 direct holes) | `Sec6/TreeCancel.lean` (now also holds the `step_tree` assembly): proved from `lemma_4_4_1` and 5 steps; generic tower property `E2_tower` (fiberwise averaging), slice identification `slice_eq` from `NodeHyp`. `cancel_clean` needed because `lemma_3_6_4` is existential (its proof builds `AcleanSet`; a version naming `AcleanSet` would discharge it given `AncestorHyp` from `NodeHyp`). |
| 2026-11-26 | numerics, T6.3 core | 122 | `Asymp/Numeric.lean` (eventual comparisons of constants, polylogs, `e^{c(ln ln N)²}`, `L_N(1/3,c)`). Proved all `*_numeric` steps except `step_6_3_p23_numeric` (L3.5(4a), L3.6(4), L4.3, L4.4(1,2), L4.6(2) incl. cancel, L5.1(3) LP range, T6.3 rate). `PhaseCore` sorry-free: `step_direct`, `step_dixon` (twist of draws in `{1,…,N−1}`, `run_rel_spec`), `step_count` (`Sec6/Binomial.lean`: binomial tail by Chebyshev; `hit_mass` from `TrialRate`; `scan_ne_fail`). |
| 2026-11-26 | many leaves | 110 (79 direct holes) | Proved: L3.6(4) `step_N`, `step_clean`, `step_A0`, `step_fpp_lower`; `lemma_3_6_4_AcleanSet`; L4.6(2) `step_tv`, `cancel_count`, `cancel_clean`, `tree_local`; L4.4(1) `step_Xa`, `step_mu`; L4.4(2) `step_X0a`, `step_bins`, `step_mu`; L4.3 `step_det`, `step_primes`; L3.5(4a) `step_params`, `step_reduce`, `step_heavy_count`; T6.3 `step_6_3_p23_numeric`, `step_6_3_descents`. New `Asymp/PrimeCount.lean` (π(x)−π(x/2) from C1). See HANDOFF.md. |
| 2026-11-26 | L4.6(2) `tree_root_cancel` `[x]` | 110 (77 direct holes) | `Sec6/TreeRoot.lean` (new; also holds `step_tree`): `lemma_4_6_2_tree_root_cancel` proved (statement unchanged) from `lemma_4_4_2` and the proved steps `root_cancel_acc`, `_count`, `_kid`; `cancel_kid` restated with `X_a > 0` (§9). Written by an Opus 5.5 (`xhigh`) agent in a model comparison; a Fable 5.2 (`high`) attempt left 3 sorried steps, one likely false, and was discarded. |
| 2026-11-26 | L4.6(2) `cancel_kid`, `tree_root_bad`; L4.3 `step_skew` | 110 (76 direct holes) | `cancel_kid` proved (`NodeHyp.child`, `Xa_pos_range`, `dvd_f_rq_of_inLam`; `f_zmod_eq`, `dvd_f_childRes` moved to `TreeCancel.lean`), so `TreeCancel.lean` is sorry-free. `tree_root_bad` (moved to `TreeRoot.lean`) proved from `lemma_4_4_2`, `root_cancel_acc` and 2 sorried steps `root_bad_timeout` (needs `lemma_3_6_2`), `root_bad_cross` (shape of `step_lead`). L4.3 `step_skew` proved (`skew_card`: ≤ 9q/S² skewed residues). Agents: Opus 5.5 ×2, Sonnet 5.5 (`step_skew`, first Sonnet trial: correct, sorry-free). |
| 2026-11-26 | L4.6(2) `tree_node_bad`, `step_lead`, `step_deriv`, `root_bad_cross`; L4.3 `step_box` | 114 (72 direct holes) | `tree_node_bad` (moved to new `Sec6/TreeNode.lean`) proved from L4.4(1), `cancel_clean`, `cancel_acc` and sorried `node_bad_timeout`. Shift argument once (`Sec6/ShiftCore.lean`: `shift_core`, `shift_prob`, `shift_numeric`, `two_Y2_lt_Q0`; `Sec6/ShiftSteps.lean`: algebra) ⇒ `step_lead`, `step_deriv`, `root_bad_cross`. `step_box` via truncated Möbius (`Sec4/BoxCount.lean`). Read-only truth check of `root_bad_timeout`/`root_bad_cross`: true. Agents: Opus (`tree_node_bad`), Sonnet ×3 (shift steps, `step_box`, truth check). Dependents rise because new helpers rest on `lemma_4_2_2_tails`. |
| 2026-11-26 | L4.4(1) `step_first_upper/lower`, `step_adm`, `step_close`, `step_esk` (depth 2, unbuilt) | — | Each step split into `P₀` sub-lemmas (`lemma_4_4_1_P0_*`) + transfer. One generic sorried transfer `lemma_4_4_1_transfer` (L4.2(3)(c) side by side, `|E_Lap−E_0| ≤ 6εE_0+15ε`, `ε=L(1/3,−5)`, any `[0,1]` function of `f(a₁),f(a₂)` on both sides); `first_upper`, `first_lower`, `adm` assembled from it by real algebra (`fu_alg`, `fl_alg` proved; `fu_numeric`, `fl_small` proved from `Numeric.lean`; `adm_numeric` sorried). Constants we chose (paper has `1+O(e^{−27 (ln ln N)²})`): `P₀` lower `(1−3e^{−27(ln ln N)²})ν_s`. `step_close`, `step_esk`: the transfer is the paper's literal "preserving every stated inequality" (sorried implications): the additive-error transfer does not suffice (close has `E[X_{a₂}]` on the right, possibly tiny for `a₂ ∈ E_q`; esk constant `−0.80` has no slack). `lemma_4_4_1_nu` (ν ≥ L(−0.97), `|latBoxPrim| ≥ L(3.99)`) is to be factored out of `step_mu`'s proof. Helper block (`Xa_nonneg`, …) moved before the steps. |
| 2026-11-26 | L4.4(1) depth 3 (unbuilt) | — | `P0_upper_S/O`, `P0_lower`, `P0_pair` now proved (one-sided, side-generic via `sl/tn/Xs/νs/gs`) from two sorried shift bridges (`lemma_4_4_1_shift_one`, `lemma_4_4_1_shift_pair`) + L3.5(4)(a) + L3.5(3) continuity (mirrors L4.4(2)); `adm_numeric`, `lemma_4_4_1_nu` (incl. admissibility/`|4u(ln y−κ₀)−ln X|≤2` point facts) proved; `transfer0` proved from `lemma_4_2_3(c)` + one sorried evaluation-data lemma `lemma_4_4_1_evalData` (all of `V.Hyp`: L2.8(3) product bound, non-proportionality, coprimality, `q ∤ 3N`). Left: `shift_one`, `shift_pair`, `evalData`, `P0_close`, `close_transfer`, `P0_esk`, `esk_transfer` (close needs `u' ≤ 0.031Υ` and `ln y ≲ Λ_{2/3}` to get `L(0.08)`; esk's three clauses incl. the cross-side one). |
| 2026-11-26 | L4.4(2) box-shift redesign (unbuilt) | — | The line-shift `dir_*` (`avgShift v T`, `ShiftOK`) were unsatisfiable (`T ≤ W/8` vs `T ≥ z₀L(−1/5)/12`, `z₀ ≈ M a^d`). Replaced by the paper's random shift `δ(w)`, `w ∼ Unif([−W₀,W₀]^{n+1})` (`Sec4/BoxWindow.lean`: `boxZ`, `boxS`, `boxRn`, `box_window` from `prop_2_4`; `Lemma442`: `avgBox`, `BoxOK`, `BoxGeom`, `shift_box/upper/lower`, `avgBox_X0a/pair/esk`, `dirVec`, `pairSh`). Finding: the old design also asked `v ∈ ker latHom`, false for `3∑ wₛ X^s(−Y)^{d−s}`; the shifts are now done under `P₀` only and `P_Lap` is reached by Lemma 4.2(3)(c) (`transfer0`, one sorried `evalData`, as in L4.4(1)); `tail_num` now has room `1000`. Remaining holes: `evalData` and `dir_one/far/adj/esk` (parameter arithmetic: `W₀`, `Δ`, `R_min`, `AP4aHyp` for `R ∈ [R_min,R_n]`). |
---

## 11. Next steps (breadth-first, risk-weighted; D9)

### 11.1 Pass 1: one-level skeletons of the risky items

Top-down, so each item's skeleton checks the statements it consumes before those are expanded:

1. **T6.3** outer-phase success `> 1/3` (paper 3878–3959). It consumes P2.3(2), L4.2(2), L4.3,
   L4.6(2), L5.1(1,3), L5.2 and L5.3, so it is the widest test of the M1 statements. Steps follow
   the bullets under T6.3 in §8. **Done to depth 2 (abstract phase), 2026-11-26.**
2. **L4.6(2)** global descent readiness (3247–3371). **Done to depth 1, 2026-11-26**; `step_tree` expanded to depth 2 (`Sec6/Lemma46Tree.lean`).
3. **L4.4(1)**, then **L4.4(2)** (2946–3128). **L4.4(1), L4.4(2) done to depth 1, 2026-11-26.**
4. **L4.3** level-0 rational smoothing (2591–2854). **Done to depth 1, 2026-11-26.**
5. **L3.6(4)** composite bad-conductor avoidance (2123–2277). **Done to depth 1, 2026-11-26.**
6. **L3.5(4a)** Siegel-free AP asymptotic (1661–1908). **Done to depth 1, 2026-11-26.**
7. **L5.1(3)** certification probability (3464–3530). **`lemma_5_1_3_cert` done to depth 1, 2026-11-26.**
8. **T6.2, T6.4** exponent bookkeeping: carry the per-phase exponents through, so a constant that
   does not close shows up now. **Done to depth 1, 2026-11-26** (`Sec6/Budget.lean`): all
   exponents close; the one-scale closure `runtime_closure_104` did not suffice (§9).

`factorProgram` has a sorried *body*, so T6.1–T6.4 say nothing until it exists. D4.5/D6.1 now
exist as abstract algorithms (`Sec6/Descent.lean`, `Sec6/Phase.lean`, 2026-11-26) and T6.3 is
stated against them; L4.6(2) too. T6.2/T6.4 (item 8) need costs, so they stay program-level.

Background work (only as passes need it): fix the input-encoding issue (§9), T0.2, T0.5, T0.6,
T0.7. T0.4 and T0.8 stay deferred.

### 11.2 Coverage table

| Item | Depth | Open steps | Doubtful steps (§9) |
|---|---|---|---|
| T6.3 | 2 (abstract phase) | 4 (`step_6_3_p23_numeric`, `step_6_3_setup`, `step_6_3_descents`, `step_6_3_finish`) + refinement to `phaseP`; `step_count`, `step_dixon`, `step_direct`, `step_6_3_rate_numeric` ✅ | — |
| L4.6(2) | 1 (`step_tree`: 2, `tree_node_cancel`/`tree_root_cancel`/`tree_root_bad`/`tree_node_bad`: 3) | 2 (`root_bad_timeout`, `node_bad_timeout`, both via L3.6(2)); `step_lead`, `step_deriv`, `root_bad_cross`, `step_tv`, `tree_local`, `tree_root_cancel` (+ its 3 steps), `tree_root_bad`, `tree_node_bad` (assemblies), `tree_node_cancel` (all 5 steps incl. `cancel_kid`), `cancel_acc`, `cancel_count`, `cancel_clean`, `step_numeric`, `cancel_numeric` ✅ | — |
| L4.4(1) | 1 | 7 (`step_Xa`, `step_mu`, `step_first_upper`, `step_first_lower`, `step_adm`, `step_close`, `step_esk`); `step_numeric` ✅ | — |
| L4.4(2) | 1 | 7 (`step_X0a`, `step_mu`, `step_bins`, `step_first`, `step_far`, `step_adj`, `step_esk`); `step_numeric` ✅ | — |
| L4.3 | 1 | 4 (`step_mu`, `step_var`, `step_prune`, `step_bins`); `step_box`, `step_primes`, `step_skew`, `step_det`, `step_numeric` ✅ | — |
| L3.6(4) | 1 | 11 (`step_A0`, `step_N`, `step_i`, `step_iii`, `step_ii`, `step_clean`, `step_wedge`, `step_flat_large`, `step_fpp_lower`, `step_fpp_upper`); `step_numeric` ✅ | — |
| L3.5(4a) | 1 | 6 (`step_params`, `step_reduce`, `step_prin`, `step_heavy_each`, `step_heavy_count`, `step_rest`); `step_numeric` ✅ | — |
| L5.1(3) (cert) | 1 | 3 (`step_Ich_upper`, `step_inert`, `step_stark`); `step_LP_numeric` ✅ | — |
| T6.2 | 1 | 4 (`step_6_2_base`, `_factor`, `_singleSplit`, `_phase`) | — |
| T6.4 | 1 | 4 (`step_6_4_base`, `_factor`, `_singleSplit`, `_phase`) | — |

### 11.3 Done under the old leaf-first order

T0.1; Tier 3 except L2.8(0); T0.4b with the T0.3 program logic; L4.2(1), L4.2(4), P2.2(1′),
L3.5(1) (math part), P2.5(1) (`lenK_mul`, `lenK_one`).

---

## 12. Cost-model design record (T0.3; owner approved option 1b, 2026-11-25)

**Constraints.**
1. **Honest costs.** Programs must be first-order syntax in which every operation is a costed
   primitive. A shallow monad with Lean-function continuations would let programs compute for
   free.
2. **Turing-machine costs.** A generic RAM-to-TM simulation loses a factor up to the space
   (`≈ L(1/3, 40)`) per access, which would break the budget.

**Options considered:**
1. A pure stack language (exactly `TM2`). Faithful, but laborious to program.
2. A bit-cost RAM plus a per-program access-pattern argument. Rejected.
3. A shallow free monad. Unsound costs; rejected.
4. **Chosen: 1b, the frame-local RAM.**

**What the paper says** (`paper.txt:395`, `409–454`, `3840–3877`, `3960–4014`):
* The model is a multitape TM; time is transitions and space is cells visited.
* Primitives are black boxes with bit-operation costs. Schoolbook `O(n²)` multiplication
  suffices; HvdH is never needed.
* Memory layout is described only informally: a "single recursive tape segment", overwritten
  scratch, `DescentTree` frames of `O(ln N)` bits, a relation store `≤ L(1/3,37)` bits.
* Head movement over large arrays is never discussed.

**Budget slack** (§6 Step 4):

| Term | Exponent | Room below 103.72 |
|---|---|---|
| recursive `Factor` calls on `x₁, y₁ ≤ √N/2` | 103.72 | none (dominant term) |
| descent trees | 71.60 | ≈ 32 |
| Gaussian elimination | 55 | ≈ 48 |
| Lemma 5.2 | 38 | ≈ 65 |
| Steps 1–2 | 37 | ≈ 66 |

**Option 1b.** Each statement is charged its bit cost plus the current frame size (a "seek"),
and calls get fresh frames. A multistack machine simulates this with constant overhead,
matching the paper's informal layout.

With frame charges the phases cost about:
* Steps 1–2: `L(54)`;
* Step 3 bookkeeping: `L(58)`;
* Gaussian elimination: `L(90.5)`;
* Lemma 5.2: `L(56)`;
* descent: `L(72)`.

The recursive term is unchanged, so the budget closes. These exponents are to be re-derived in
T6.4.
