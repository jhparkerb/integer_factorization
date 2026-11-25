# Lean formalization: "Unconditional Integer Factorization in Time L_N[1/3, O(1)]"

Source: `paper.pdf` (google-research/cogentic_research_papers/integer_factorization).
Toolchain: Lean 4.36.0 (`lean-toolchain`) + local Mathlib (`~/src/mathlib4`, already built),
declared as a path dependency in `lakefile.toml`. Version control: git (branch `main`).

```
lake build            # build the library
scripts/status.sh     # build + audit: lists declarations using `sorry` or non-standard axioms
```

All proved results depend only on `propext`, `Classical.choice`, `Quot.sound`. The single `sorry`
in the project is the main theorem, `theorem_1_1` in `Statement.lean`. `Statement.lean` (the machine
model and the statement `Theorem_1_1`) is **frozen** (see `PLAN.md` D7).

**Current target:** `theorem_1_1_of_classical : ClassicalInputs → Theorem_1_1`, where
`ClassicalInputs` bundles the cited classical theorems of Prop 2.6 and the AKS specification as
explicit hypotheses (never axioms). Code copied from outside projects lives only in `External/`,
with provenance recorded in `External/PROVENANCE.md`.

**Milestone M1 (all statements) complete (2026-11-25).** Every item of the paper is stated in
Lean. `theorem_1_1_of_classical : ClassicalInputs → Theorem_1_1` (`Main.lean`) is *proved* from
the program-level theorem and the compilation theorem; those, in turn, rest on the sorried
statements of §§2–6. Algorithms are expressed in the cost model `Model/Prog.lean` (a
frame-local RAM, `PLAN.md` §12.1), which is compiled to `LVMachine` by `Model/Compile.lean`.
Files: `ClassicalInputs.lean`, `Params.lean`, `ParamsComp.lean`, `Asymp/LNotation.lean`,
`Prop22Box.lean`, `Prop24.lean`, `Alg/Lengths.lean`, `Model/*`, `Sec3/*`, `Sec4/*`, `Sec5/*`,
`Sec6/Machine.lean`, `Main.lean`. `scripts/status.sh` lists every declaration that still depends
on `sorry` (66 at the end of M1).

The detailed, leaf-first work plan (task IDs, dependencies, sub-steps, progress log) is in
`PLAN.md`; keep the table below in sync with it.

## Roadmap: status of every item in the paper

Legend: ✅ fully proved · 🟡 partially proved (what is missing is listed) · ⬜ not started ·
🔶 needs results that are not in Mathlib (listed).

| Paper item | Status | Lean file / main declaration | Missing |
|---|---|---|---|
| **Thm 1.1** (statement) | stated | `Statement.lean` `Theorem_1_1` | the proof (everything below + compiling the machine) |
| Def 2.1 machine model | ✅ (definition) | `Statement.lean` `LVMachine` | — |
| §2.1 primitives: monic irreducible test over 𝔽₃ | ✅ | Mathlib `irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime` | — |
| §2.1 primitives: `≥ 3^d/(2d)` irreducibles | ✅ (any `d ≥ 2`) | `IrredCount.lean` `exists_many_irreducible` | — |
| §2.1 primitives: LLL, arithmetic costs | ⬜ | — | complexity bounds of the algorithms |
| §2.1 primitives: AKS | hypothesis | `ClassicalInputs` field C8 (planned) | deliberately left unproved for now (owner decision) |
| **Prop 2.2(1)** index `[ℤⁿ:Λₙ] = N` | ✅ | `Prop22.lean` `polyForm_surjective` | — |
| Prop 2.2(1) dual lattice, `‖y‖∞ ≥ 1/(4G)` | ✅ | `Prop22.lean` `dual_char`, `dual_sup_norm_ge` | — |
| Prop 2.2(1) LLL basis `‖bⱼ‖ ≤ 2^{(n+3)/2}G` | ✅ | `Prop22LLL.lean` `prop22_LLL` | — |
| Prop 2.2(2) box counts on cosets | ⬜ | — | tiling/volume argument |
| **Prop 2.3(1)** reduced basis is shortest, det bounds, the algorithm | ✅ | `Lattice2.lean` `LGReduced.*`, `lagrangeGauss_spec` | bit-complexity |
| **Prop 2.3(2)** smooth modular-ratio splitting | ✅ | `Prop23.lean` `prop23_2` (with `Prop23Comb.lean` `esymm_lower_bound`, `count_square_products`, `Lattice2.lean` `shortest_vector_eq_ratio`) | — |
| Prop 2.4 equidistribution of linear forms | ⬜ | — | unimodal densities, discrete/continuous comparison |
| **Prop 2.5(2)** `f̃'(θ)𝒪_K ⊆ ℤ[θ]` | ✅ | `Prop25.lean` | — |
| Prop 2.5(1) length valuations; 2.5(2) `dim V_A/(K^×)²` bound | ⬜ | — | lengths on non-maximal orders; unit theorem + Minkowski + ideal counting (Mathlib has the first two) |
| Prop 2.6 classical inputs | 🔶 | — | effective PNT, Brun–Titchmarsh, Pólya–Vinogradov, Landau–Page, multiplicative large sieve, Stark's lemma, effective Chebotarev (Lagarias–Odlyzko). None are in Mathlib in the required form. |
| Def 2.7 / Lemma 2.8 parameters | 🟡 | `Asymptotics.lean` (scale `Λ`, `Λ(√N/2) ≤ 2^{-1/3}Λ(N)`) | the many asymptotic parameter inequalities |
| Lemma 3.1 Gevrey cutoffs | ⬜ | — | smooth bump construction, Mellin/Fourier decay |
| Lemma 3.2 hybrid large sieve | ⬜ 🔶 | — | Prop 2.6(4), Sobolev + Plancherel |
| Lemma 3.3 truncated Brun sieve | ⬜ 🔶 | — | Bonferroni truncation, Mertens, Pólya–Vinogradov |
| **Lemma 3.5** Siegel-free AP asymptotic | ⬜ 🔶 | — | the analytic core (local limit theorem, large sieve, Brun sieve) |
| Lemma 3.6 lattice-box geometry | ⬜ | — | |
| Lemma 4.2 Laplace sampler / decoupling | ⬜ | — | |
| Lemma 4.3 Level-0 smoothing | ⬜ | — | |
| Lemma 4.4 second-moment concentration | ⬜ | — | |
| Def 4.5 / Lemma 4.6 descent tree, path telescoping | ⬜ | — | |
| **Lemma 5.1** Stark–Chebotarev certification | ⬜ 🔶 | — | Prop 2.6(3),(5) |
| **Lemma 5.2** 3-adic Newton–Hensel square root | 🟡 | `Lemma52.lean` `newton_step`, `newton_iterate`, `sqrt_unique_mod_pow`, `span_three_isMaximal`, `lemma52_exact`; `Elementary.lean` `sq_of_pow_quarter`, `four_dvd_three_pow_add_one` | Lagrange-interpolation coefficient bound `|bⱼ| ≤ 2^{B_bit}`; complexity |
| **Lemma 5.3** Dixon fruitfulness | ✅ | `Dixon.lean` `dixon_fruitfulness`, `dixon_fruitfulness_prob` | — |
| §1.2 congruence of squares | ✅ | `Elementary.lean` `congruence_of_squares` | — |
| §1.2/§4 `3 ∤ f(a,b)` by pinning mod 3 | ✅ | `PinnedMod3.lean` `three_not_dvd_homog` | — |
| Def 6.1 `Factor` with verified splitting (zero error) | ✅ | `Driver.lean` `factorWith_correct` | — |
| §6 Step 2 workspace bound | ⬜ | — | |
| §6 Step 3 outer-phase success `> 1/3` | ⬜ | — | assembling 4.2–4.6, 5.1–5.3 |
| §6 Step 4 strong-induction runtime | ✅ (abstract) | `Asymptotics.lean` `strong_induction_closure`, `runtime_closure_104` | the per-phase cost bounds that feed it |
| Compilation of the algorithm into an `LVMachine` | ⬜ | — | an explicit TM2 program and its step/space counts |

## What the proved parts give

* **Correctness (zero error).** The output is the exact factorization whatever the splitter
  does (`factorWith_correct`). A congruence of squares `Z ≢ ±Y` always yields a proper factor
  (`congruence_of_squares`), and the blind Dixon step splits with probability exactly
  `1 − 2^{1−ω(N)}` (`dixon_fruitfulness_prob`).
* **Level-0 root splitting (Prop 2.3).** The full probabilistic statement is proved: the
  normalised Lagrange–Gauss vector of `L_{st²}` factors as `(∏_A p, ∏_B q)` with probability at
  least `C(2r,r)/|Q_N| · (C(M,2r)/2^{ω(N)} − M^r e^{3r+1})`.
* **Lattice tools (Props 2.2(1), 2.3(1)).** These are complete, including a verified
  Lagrange–Gauss algorithm.
* **Algebraic square roots (Lemma 5.2).** The Newton–Hensel iteration invariants are proved.
  So is uniqueness modulo `3^{2^K}` in `ℤ[X]/(f̃)` when `f̃ mod 3` is irreducible, together with
  exact recovery of `±β`.
* **Recursion arithmetic (§6 Step 4).** `L(1/3, 21.15)` overhead plus recursive calls on
  `≤ √N/2` closes at `F_{104}`.

## Main remaining obstacles, in order of size

1. **The classical analytic inputs (Prop 2.6).** Effective Chebotarev and the large sieve are each
   substantial Mathlib projects.
2. **Section 3–4 analysis (Lemmas 3.1–3.6, 4.2–4.6).** This is about 30 pages of new, intricate
   estimates and is the paper's genuinely novel content.
3. **Lemma 5.1.** It depends on (1).
4. **Complexity.** An explicit `TM2` program for the whole algorithm, with step and space
   accounting.
