# Formalization Plan: "Unconditional Integer Factorization in Time L_N[1/3, O(1)]"

This is the **working plan** for finishing the Lean formalization of `paper.pdf`, ordered
**leaf-first**: tiers are listed bottom-up, and every item names the items it depends on.
`FORMALIZATION.md` is the public summary. This file is the to-do list. When an item's status
changes, update both files (see "Update protocol").

Paper line references (`paper.txt:NNNN`) point into `paper.txt`.

**Current goal (owner decision 2026-11-25):** the conditional theorem
`theorem_1_1_of_classical : ClassicalInputs → Theorem_1_1` (milestone M6). Discharging the
classical inputs (M7) is a later stretch goal.

### Build, audit, version control
* Toolchain: Lean `v4.36.0` (`lean-toolchain`). Mathlib is the local checkout
  `~/src/mathlib4`, used as a path dependency in `lakefile.toml`. Its package checkouts are
  reused via `packagesDir`, so nothing is fetched or rebuilt.
* Build: `lake build`.
* Status: `scripts/status.sh` builds and then runs `scripts/Audit.lean`. The audit lists every
  project declaration that depends on `sorryAx` or on a non-standard axiom, and is the
  authoritative sorry count.
* Git: commit after every completed item or coherent step, with a message naming the item IDs
  (for example `L4.2(4): prove Laplace sub-averaging`). Never commit a broken `lake build`.
  Commit `PLAN.md` and `FORMALIZATION.md` changes together with the Lean change they describe.

---

## 0. How to use this file

### Status legend
| Mark | Meaning |
|---|---|
| `[x]` | done: no `sorry`, `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound` |
| `[~]` | in progress or partially done (the note says what is missing) |
| `[s]` | statement written in Lean (compiles, proof is `sorry`) |
| `[ ]` | not started |
| `[H]` | discharged only modulo an explicit `ClassicalInputs` hypothesis (see D2) |
| `[!]` | blocked, or the paper's argument looks wrong (log it in §9 Issues) |

### Update protocol
1. Before starting an item, check that all of its `deps` are `[x]` or `[s]`/`[H]`. Work against
   the sorried statements of dependencies. Do not wait for their proofs.
2. When an item is finished:
   * flip its box;
   * record the Lean declaration name(s) in the item;
   * add a dated line to §10 Progress log;
   * update the matching row in `FORMALIZATION.md`;
   * add any new file to `IntegerFactorization.lean` (the library root);
   * commit.
3. Run `scripts/status.sh` and record the sorry count (the length of the `sorryAx` list) in §10.
4. If a statement has to change (wrong constant, missing hypothesis), fix the statement, mark the
   item `[!]` until downstream users are re-checked, and log it in §9.

### Item template
```
- [ ] **ID** Title — `File.lean` :: `decl_name`
  deps: ID, ID · paper: paper.txt:NNNN · size: S/M/L/XL
  notes / sub-steps
```
Sizes are rough Lean effort: S < 200 lines, M 200–800, L 800–3000, XL > 3000 or a research-level
Mathlib contribution.

---

## 1. Strategic decisions (read before working)

**D1. State everything first (Milestone M1).** Before proving more leaves, write *every*
lemma below as a Lean statement with `sorry`, in its final file, and assemble the top-level proof
from these statements. Leaf-first proving is then safe: every leaf is proved against a statement
that its consumer is known to accept. Mismatched hypotheses (constants, ranges, `N ≥ N₀`
quantifiers) show up immediately instead of after months. Items are `[s]` after this pass.

**D2. Classical inputs are hypotheses, never `axiom`s.** Define
`structure ClassicalInputs : Prop` with one field per Prop 2.6 item, in
`ClassicalInputs.lean`. Every downstream lemma that needs one takes `(hC : ClassicalInputs)`.
The intermediate target is `theorem theorem_1_1_of_classical : ClassicalInputs → Theorem_1_1`.
Each field is later discharged on its own (Tier 1).
**Status: approved.** AKS also goes into `ClassicalInputs`, as field C8 (see D5).
*Note:* `Theorem_1_1` in `Statement.lean` does **not** encode effectivity. Ineffective versions
of the classical inputs (for example Siegel's theorem) are therefore acceptable if they are
easier to prove or already in Mathlib. Record any such substitution in §9.

**D3. Two-level cost model.** Do not reason about `TM2` programs directly in §§4–6.
* **Level A (`Model/Comp.lean`):** a shallow-embedded probabilistic program monad `Comp α`. It
  reads coins from a read-once stream and carries explicit `time` and `space` counters, with
  lemmas for bind, loops, capped rejection loops, restart loops (Wald), and step-for-step
  interleaving. All algorithmic statements (Lemma 2.8 computability, 3.6(2) sampler, 4.2(2),
  4.5, 5.1(3), 5.2, 6.1) are stated about `Comp` programs.
* **Level B (`Model/Compile.lean`):** one compilation theorem from `Comp` (restricted to a
  first-order fragment) to `LVMachine`. Its time overhead must be at most quasi-linear,
  `T ↦ O(T · polylog(T + n))`, and its space overhead `O(S + n)`. Polynomial overhead such as `T²`
  would double the exponent 105, so it is not allowed. This is a long, independent track (T0.8).

**Status: approved.**

**D4. Asymptotics are "eventually" statements.** Use `∀ᶠ N in atTop` together with one
library of `L_N` arithmetic (T0.1). Thresholds `N₀` are existential and need not be computed,
because the Lean statement has no effectivity clause.

**D5. Primality certification.** The paper uses AKS. That is a large standalone formalization,
covering both correctness and an `O((log n)^11)` cost bound. The Lean statement only needs a
zero-error output, so there are two options:
(a) formalize AKS (XL);
(b) use Miller–Rabin as a filter plus Pratt certificates (Mathlib: `lucas_primality`). The
factorizations of `p − 1` would come from recursive `Factor` calls. This changes §6 Step 4: the
recursion is no longer on `≤ √N/2`, so it needs a separate potential argument, with total Pratt
tree size `O(log² N)`.
**Decided (2026-11-25):** follow the paper (AKS), and leave AKS unproved for now as the
`ClassicalInputs` field **C8** `AKS_spec`. C8 says: the deterministic AKS procedure, as a `Comp`
program, decides primality with time `O((log n)^11)` and space `O((log n)^7)`. Option (b) stays
available if C8 ever has to be discharged.

**D6. Assume the paper is correct (owner decision).** Formalize the paper's arguments as
written. Do **not** set out to refute any part of it without the owner's permission.
* If a step resists formalization, first look for a repair within the paper's own framework. Small
  fixes are fine and are logged in §9: an extra hypothesis, a slightly different constant that
  still fits the budget, a missing case.
* If you come to believe a statement is actually false, stop work on that item. Write the
  evidence in §9, mark the item `[!]`, and report to the owner before going further.

The hardest items, which are the most likely to need such repairs, are L3.5(4a), L3.6(4), L4.3,
L4.4, L4.6(2) and L5.1(3).

**D7. Frozen top-level statement (owner approval 2026-11-25).** `Statement.lean` (the machine
model `LVMachine`, `coinMeasure`, `Lambda13`, `LeL13`, `encodeFactorization` and
`Theorem_1_1`) was reviewed and is frozen. Do not edit it without the owner's approval.

Review notes:
* `TM2` with finite stack, label and state types is equivalent to multitape TMs up to a constant
  factor in time and space.
* One coin is injected per transition, so coins are read-once at unit cost.
* `time = ⨅` over halting steps, so it is `⊤` if the machine never halts. `space` is the maximum
  total stack length up to halting and includes the input stack, as in the paper.
* Zero error is required on every halting run. Halting has probability 1 under
  `Measure.infinitePi`.
* `LeL13` is the paper's `limsup` notion (`∀ ε > 0`, eventually).
* No effectivity is encoded (see D2).

**D8. Code from outside projects (owner decision).** Code may be copied or adapted from
projects other than Mathlib (for example PrimeNumberTheoremAnd). Such code:
* lives only under `External/<Project>/`, in namespace `IntegerFactorization.External`, and does
  not import project files;
* is recorded in `External/PROVENANCE.md` before it is committed (source URL, commit, license,
  files, modifications);
* has its own `lean_lib` target in `lakefile.toml`, added when the first files arrive.

Its declarations are subject to the same axiom audit.

---

## 2. Dependency overview (paper items)

```
Tier 0 infrastructure ──────────────────────────────────────────────┐
Tier 1 classical inputs  P2.6(1) P2.6(2) P2.6(3) P2.6(4) P2.6(5)   │
Tier 2 appendix props    P2.2  P2.3  P2.4  P2.5                     │
Tier 3 parameters        D2.7 ── L2.8                               │
                                                                    ▼
L3.1 ─┐   P2.6(4)→L3.2 ─┐  P2.6(2)→L3.3 ─┐
      └──────────────────┴─────────────────┴─► L3.5(1..4) ──► L3.6(1..4)
P2.2 ─► L4.2(1..4)                                 │              │
L3.5,L3.6 ─► L4.3 ;  P2.4,L3.5,L3.6,L4.2 ─► L4.4 ─► D4.5 ─► L4.6
P2.5 ─► L5.1(1,2) ; P2.6(3,5) ─► L5.1(3) ;  P2.5(2) ─► L5.2 ;  L5.3 ✅
P2.3(2), L4.2, L4.3, L4.6, L5.1–5.3 ─► D6.1 ─► §6 Steps 1–4 ─► compile ─► Thm 1.1
```

Who consumes each `Proposition`/`Lemma`, extracted from the text:

| Item | Used by |
|---|---|
| P2.2(1),(2) | L4.2 |
| P2.3(1) | L3.6(2), D6.1 Step 3b |
| P2.3(2) | §6 Step 3 |
| P2.4 | L4.4 |
| P2.5(1),(2) | L5.1, L5.2 (integrality), L4.4 |
| P2.6(1) PNT/BT | L3.5(2),(3), L3.6, L4.3, §6 Step 3 |
| P2.6(2) Pólya–Vinogradov | L3.3(2) |
| P2.6(3) Landau–Page | L5.1(3) |
| P2.6(4) large sieve | L3.2 |
| P2.6(5) Stark + Lagarias–Odlyzko | L5.1(3) |
| L2.8 | almost everything from §3 on |
| L3.1, L3.2, L3.3 | L3.5 |
| L3.5 | L3.6, L4.3, L4.4 |
| L3.6 | L4.3, L4.4, D4.5, L4.6 |
| L4.2 | L4.4, L4.6, §6 |
| L4.3 | L4.6, §6 |
| L4.4 | L4.6 |
| L4.6 | §6 |
| L5.1, L5.2, L5.3 | §6 Step 3 |

---

## 3. Milestones

| ID | Milestone | Done when |
|---|---|---|
| M1 | Skeleton — **done 2026-11-25** | every paper item is at least `[s]`, and `theorem_1_1_of_classical` is assembled from sorried statements (infrastructure items T0.2, T0.4–T0.7 and the generic T0.3 lemmas are stated on demand) |
| M2 | Elementary core | Tiers 0 (except T0.8), 2 and 3 are `[x]` |
| M3 | Analytic core | Tier 4 (§3) is `[x]`/`[H]` |
| M4 | Descent and certification | Tiers 5 and 6 (§§4–5) are `[x]`/`[H]` |
| M5 | Abstract main theorem | §6 proved at `Comp` level: `ClassicalInputs →` (Comp-level Thm 1.1) |
| M6 | Machine (**current goal**) | T0.8 compilation done, giving `theorem_1_1_of_classical` |
| M7 | Unconditional (stretch) | all Tier 1 fields (C1–C8) discharged, so `theorem_1_1` has no `sorry` |

Recommended parallel tracks after M1:
* **A**, analytic: T0.5–T0.6, Tier 4.
* **B**, algebraic: T0.7, P2.5, L5.1(1,2), L5.2.
* **C**, algorithmic/model: T0.2–T0.4, T0.8, sampler parts of L3.6, L4.2, L5.1(3).
* **D**, classical inputs: Tier 1.

---

## 4. Tier 0 — Infrastructure (no paper dependencies)

- [~] **T0.1** `L_N` asymptotics library — `Asymptotics.lean` (extend), new `Asymp/LNotation.lean`
  lean: `Asymp/LNotation.lean` :: `Lambda23`, `Ups`, `L13`, `L23`; `Main.lean` :: `LeL13_transfer` `[s]`
  deps: — · size: M
  Existing: `Lam`, `Fc`, `Lam_mono`, `Lam_half_sqrt_le`, `strong_induction_closure`,
  `runtime_closure_104`. Still needed:
  * `Λ₂/₃`, `Υ`, `L_x(2/3,c)`;
  * `L(α,a)·L(α,b) = L(α,a+b)`;
  * `(ln N)^k ≤ L(1/3,ε)` eventually;
  * `exp((ln ln N)^2) = L(1/3,o(1))`;
  * `LeL13` closure under `+`, `·`, `max`;
  * the bridge `Fc ↔ Lambda13` (Statement.lean's `Lambda13` vs `Lam`).
- [ ] **T0.2** Probability toolkit — `Prob/Basic.lean`
  deps: — · size: M
  * Finite/countable `PMF` helpers.
  * Markov, Chebyshev, union bound.
  * Total-variation distance and the coupling lemma (`|E_μ f − E_ν f| ≤ d_TV` for `f ∈ [0,1]`).
  * Exactness of rejection sampling (law conditioned on acceptance), and the `2^{-T}` failure bound
    for capped loops.
  * Geometric restart loops: `E[#phases] ≤ 1/p` (Wald).
  * Independence of i.i.d. draws, conditioning on a fixed transcript (used in L5.3 ✅ and §6
    Step 3).
- [~] **T0.3** cost model (frame-local RAM) and its semantics — `Model/Prog.lean`
  lean: `Model/Prog.lean` :: `Expr`, `Stmt`, `Frame`, `exec`, `Prog`, `Prog.run/time/space/expTime/worstSpace/prob/Computes/entry` (option 1b, §12.1). Generic lemmas (fuel monotonicity, sequencing, restart/Wald, interleaving) to be stated when first needed
  deps: T0.2 · size: L
  * Semantics `Comp α → (ℕ → Bool) → Option (α × time × space × coinsUsed)`.
  * Expected time as a `lintegral` against `coinMeasure` (match `Statement.lean`).
  * Lemmas: `bind` (time adds, space maxes), bounded loops, capped rejection, restart loop
    (expected time `≤ cost/p`), step-for-step interleaving (time ≤ 2·min, used in D6.1
    SingleSplit), recursion with strong induction (bridge to `runtime_closure_104`).
- [ ] **T0.4** Arithmetic primitives in `Comp` with cost bounds (paper §2.1, `paper.txt:415`)
  deps: T0.3 · size: L (AKS: XL, see D5)
  * add, mul, divmod, extended gcd: `O(n²)` time, `O(n)` space;
  * modular exponentiation;
  * perfect-power extraction;
  * exact uniform `Unif{0..K−1}` and `Bernoulli(P/Q)` sampling;
  * trial division;
  * monic irreducible sampling over 𝔽₃, which needs Rabin's irreducibility test (Mathlib
    `irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime` ✅) and the count
    `exists_many_irreducible` ✅;
  * 𝔽₂ Gaussian elimination: nullspace vectors, rank, cost `O(R³)` (note the TM head-movement
    overhead, see D3);
  * Cantor–Zassenhaus root finding mod ℓ (used in L5.1(3));
  * AKS: called through the `ClassicalInputs` field C8 (D5), not implemented.
- [ ] **T0.4b** LLL *algorithm* (not just the reduced-basis bound) — `Lattice/LLL.lean`
  deps: T0.3, `Prop22LLL.lean` · size: L
  `Prop22LLL.lean` proves bounds for *any* LLL-reduced basis. L4.2(2) needs an algorithm
  that outputs one, with correctness, termination (potential argument), and the
  `O(n⁶ (log B₀)³)` bit-complexity bound (rational GSO arithmetic, size bounds).
- [ ] **T0.5** Elementary multiplicative NT — `NT/Elementary.lean`
  deps: — · size: M
  * `P⁺`, `y`-smooth;
  * `ω(n) ≤ log₂ n`, `Ω`;
  * `φ(m)/m` bounds;
  * the explicit Mertens bound `∑_{p≤z} 1/p ≤ 2 ln ln z + 1` for `z ≥ 16`, from Chebyshev bounds
    (Mathlib `Chebyshev.lean`);
  * `∑_{e|q, ω(e)=m} 1/e ≤ (∑ 1/p)^m / m!`;
  * divisor-tuple count `∑_{n≤X} τ_d(n) ≤ X(1+ln X)^{d−1}`, used in P2.5(2);
  * Bonferroni truncation, generalizing `alternating_sum_bounds` ✅ in `Prop23Comb.lean`;
  * Möbius coprime-pair density in boxes (L4.3).
- [ ] **T0.6** Dirichlet-character infrastructure — `NT/Characters.lean`
  deps: — · size: M
  Mathlib has `DirichletCharacter.conductor`, `IsPrimitive`, `primitiveCharacter` and Gauss sums.
  Needed:
  * enumerating primitive characters of conductor `r` as a `Finset`, for the starred sums;
  * every character mod `m′` is induced from a unique primitive one;
  * orthogonality `1_{n≡a (m′)} = φ(m′)⁻¹ ∑_χ χ̄(a)χ(n)`;
  * `|χ| ≤ 1`, and `χ(n) = 0` iff `gcd(n, m) > 1`.
- [ ] **T0.7** Monogenic-order setup — `Alg/Monogenic.lean`
  deps: — · size: M
  * From a binary form `f` with leading coefficient `c_d`, build `f̃(X) = c_d^{d−1} f(X/c_d, 1)`
    (monic) and `θ = c_d α`, with `A = ℤ[θ] ⊆ 𝒪_K`.
  * `γ(a,b) = c_d a − b θ` and `N_{K/ℚ}(γ(a,b)) = c_d^{d−1} f(a,b)`.
  * The ring homomorphism `φ : ℤ[θ] → ℤ/N`, `θ ↦ c_d m_N`.
  * `disc f̃ = c_d^{(d−1)(d−2)} disc f`.
  * `ℤ[θ]/3 ≅ 𝔽_{3^d}` when `f mod 3` is irreducible (partly in `Lemma52.lean`).
  * Gauss's lemma: irreducibility over ℚ from irreducibility mod 3 with leading coefficient
    `≡ 1 (mod 3)`.
- [s] **T0.8** Compilation `Comp → LVMachine` — `Model/Compile.lean`
  lean: `Model/Compile.lean` :: `compile`, `encodeOut`
  deps: T0.3 · size: XL · independent long track (D3)
  * Encodings of ℕ, lists and arrays on `TM2` stacks.
  * Primitive instruction library with `O(1)`-state programs.
  * Coin injection via `setCoin`.
  * Simulation theorem with quasi-linear time overhead and linear space overhead.
  * Output encoding `encodeFactorization`.
  * Check that `Statement.lean`'s `cfg` semantics and halting handle the zero-coin case.

---

## 5. Tier 1 — Classical inputs (Prop 2.6, `paper.txt:593`)

First write `ClassicalInputs.lean` with one `def` per item and the bundling structure (part of
M1). Each item records its consumers. Check whether a **weaker** statement suffices before
proving the strong one.

- [x] **C0** `ClassicalInputs` structure (statement only) — `ClassicalInputs.lean` · size: S
  lean: `ClassicalInputs.lean` :: `ClassicalInputs` (fields C1–C8)
- [s] **C1** P2.6(1a) PNT with error term `|π(x) − Li x| ≤ C x exp(−c√ln x)`
  lean: `PNTWithError`
  deps: — · size: XL
  Used by L3.5(2),(3), L4.3, §6 Step 3. Mathlib has only `WeakPNT` (no rate). L3.5(3) needs
  `π` on `(y/2, y]` and `∑ 1/p`, `∑ ln p / p` on `(y/2, y]` with relative error `O(1/ln y)`.
  Find the minimal form that suffices: probably `π(x) = Li(x) + O(x/ln³x)`. Check the
  PrimeNumberTheoremAnd project for importable results.
- [s] **C2** P2.6(1b) Brun–Titchmarsh `π(u+h) − π(u) < 2h / ln h`
  lean: `BrunTitchmarsh`
  deps: — · size: L
  Used by L3.5(4b) and L3.6(3). Mathlib has `SelbergSieve.lean`. A constant worse than 2 likely
  suffices; check the slack.
- [s] **C3** P2.6(2) Pólya–Vinogradov `|∑ χ*| < √r ln r`
  lean: `PolyaVinogradov`
  deps: T0.6 · size: M–L
  Used by L3.3(2). Route: Gauss-sum expansion of a primitive character, `|τ(χ)| = √r`, geometric
  sum bound. A worse constant probably suffices.
- [s] **C4** P2.6(3) Landau–Page (at most one exceptional real primitive character)
  lean: `LandauPage`
  deps: T0.6 · size: XL
  Used only in L5.1(3). Needs L-function zero-free region technology.
- [s] **C5** P2.6(4) multiplicative large sieve with constant `L − 1 + Q²`
  lean: `LargeSieve`
  deps: T0.6 · size: L
  Used by L3.2. Route: additive large sieve (Gallagher or Selberg), then Gauss sums. Weaker
  constants (for example `L + Q²` times an absolute constant) likely suffice; check against L3.2's
  `120`.
- [s] **C6** P2.6(5)(i) Stark's lemma (Dedekind zeta has at most one near-real zero, which comes
  lean: `StarkLemma` (+ `DedekindZetaContinuation`, `dzeta`)
  from a quadratic subfield)
  deps: — · size: XL · used only in L5.1(3)
- [s] **C7** P2.6(5)(ii) effective Chebotarev (Lagarias–Odlyzko)
  lean: `EffectiveChebotarev` (cases E = K and [E:K] = 2 only; see §9)
  deps: C6 · size: XL · used only in L5.1(3)
  Mathlib has no Chebotarev. Only quadratic extensions `K(√x)/K` are needed, which may allow a
  simpler special case: Hecke L-functions of quadratic characters of `K`.
- [s] **C8** AKS specification `AKS_spec` (owner decision D5: unproved for now)
  lean: `ClassicalInputs.lean` :: `AKSSpec`, field `ClassicalInputs.aks`
  deps: T0.3 · size: XL if ever discharged
  Used by T0.4, D6.1 and T6.1. Content: a deterministic `Comp` program `aks` such that
  `aks n = decide (Nat.Prime n)`, with time `O((log n)^11)` and space `O((log n)^7)`.
  This is the only field that is algorithmic rather than number-theoretic. State it once T0.3
  fixes the `Comp` interface.

---

## 6. Tier 2 — Appendix propositions (self-contained)

- [x] **P2.2(1)** index, dual lattice and LLL bound — `Prop22.lean`, `Prop22LLL.lean` ::
  `polyForm_surjective`, `dual_char`, `dual_sup_norm_ge`, `prop22_LLL`
- [s] **P2.2(1′)** fundamental parallelepiped: `Vol(P_n) = N`, `sup_{z∈P_n} ‖z‖∞ ≤ n 2^{(n+1)/2} G`
  lean: `Prop22Box.lean` :: `prop22_parallelepiped`
  deps: P2.2(1) · paper: 4016 · size: S
- [s] **P2.2(2)** box counts on cosets `M₀/N (1 ∓ c d₀η/W_min)`
  lean: `Prop22Box.lean` :: `prop22_box`
  deps: P2.2(1′) · paper: 4016–4106 · size: M
  Sub-steps:
  * translates of `P_n` tile `ℝⁿ`, so lattice points of a coset correspond one-to-one with
    translated cells;
  * inner/outer box sandwich by `η`;
  * counting via volume of shrunk and enlarged boxes.
- [x] **P2.3(1)** Lagrange–Gauss reduced basis is shortest, with det bounds — `Lattice2.lean` ::
  `LGReduced.*`, `lagrangeGauss_spec`
- [s] **P2.3(1c)** Lagrange–Gauss cost `O((ln B₀)³)` time, `O(ln B₀)` space as a `Comp` program
  lean: `Sec3/Algorithms.lean` :: `prop_2_3_1_cost`
  deps: T0.3, T0.4 · size: M
- [x] **P2.3(2)** smooth modular-ratio splitting — `Prop23.lean` :: `prop23_2`
- [s] **P2.4** equidistribution of `S_n(w) = ∑ wᵢ aⁱ(−b)^{n−i}` — new `Prop24.lean`
  lean: `Prop24.lean` :: `prop_2_4`
  deps: T0.2 · paper: 4228–4324 · size: L
  - [ ] P2.4a WLOG `|b| = C ≥ |a|` (reversal symmetry).
  - [ ] P2.4b continuous densities `q̃_k`: continuous, even, nonincreasing on `[0,∞)`, support
    `[−R_k, R_k]`, `‖q̃_k‖∞ ≤ 1/(2W₀Cᵏ)`. Key lemma: convolution of even unimodal densities is
    even unimodal (layer-cake + `1_{[−s₁,s₁]} * 1_{[−s₂,s₂]}`).
  - [ ] P2.4c local discrete-vs-continuous comparison `|q_k(z) − q̃_k(z)| ≤ ε_k/(W₀Cᵏ)` by
    induction. Uses the AP of solutions of `aᵏt ≡ z (mod |b|)` and a Riemann-sum error bound for
    unimodal `g`.
  - [ ] P2.4d layer-cake identity `∑ q̃_n f = ∑_R Δq̃_n(R) ∑_{|z|≤R} f(z)` and the two displayed
    bounds.
  - [ ] P2.4e summation-by-parts tail bound `∑_{R<R₀}(2R+1)Δq̃_n(R) ≤ R₀/(W₀Cⁿ)`.
- [s] **P2.5(1)** length valuations — `Prop25.lean`
  lean: `Alg/Lengths.lean` :: `prop_2_5_1`, `lenK_mul`, `lenK_one` (`lenK_inv` proved from them); defs `lenAt`, `lenK`, `monoOrder`
  deps: T0.7 · paper: 4325 · size: M
  - [ ] `l_{p,A}(x) := length_{A_p}(A_p/xA_p)` is finite and additive (short exact sequence).
    Use Mathlib `Module.length`, and possibly `RingTheory/OrderOfVanishing`, which already defines
    order of vanishing via length.
  - [ ] unique extension to a homomorphism `K^× → ℤ`;
  - [ ] for `p ∤ Δ̃`: `A_(p) = 𝒪_{K,(p)}` (index `[𝒪_K : A]² | Δ̃`), maximal ideals biject, and
    `l_{p,A} = ord_P`.
- [~] **P2.5(2)** `dim_{𝔽₂} V_A/(K^×)² ≤ 2d log₂(|Δ̃|+4) + d` and `f̃′(θ)𝒪_K ⊆ A`
  lean: `Alg/Lengths.lean` :: `prop_2_5_2` (statement); defs `VA`, `modSquares`
  deps: P2.5(1), T0.5 · paper: 4325–4400 · size: L
  - [x] `f̃′(θ)𝒪_K ⊆ A` — `Prop25.lean` :: `deriv_mul_ringOfIntegers_mem_adjoin`
  - [ ] `V_A → 𝔽₂^{S_Δ̃}` with kernel `V_A ∩ V_{𝒪_K}`, so
    `dim ≤ |S_Δ̃| + dim V_{𝒪_K}/(K^×)²` and `|S_Δ̃| ≤ d ω(Δ̃)`;
  - [ ] exact sequence `𝒪_K^×/(𝒪_K^×)² → V_{𝒪_K}/(K^×)² → Cl(𝒪_K)[2] → 1`;
  - [ ] `dim 𝒪_K^×/(𝒪_K^×)² ≤ d` (Dirichlet unit theorem plus torsion; Mathlib
    `NumberField.Units`);
  - [ ] `log₂ h_K ≤ ½ log₂|Δ̃| + (d−1) log₂(1+½ ln|Δ̃|)`. Use Minkowski (Mathlib
    `exists_ideal_in_class_of_norm_le`), the count of ideals of norm `n` (at most `τ_d(n)`), and
    T0.5;
  - [ ] `dim Cl[2] ≤ log₂ h_K` and the final arithmetic.

---

## 7. Tier 3 — Parameters (Def 2.7, Lemma 2.8, `paper.txt:673–975`)

- [x] **D2.7** parameter definitions — `Params.lean` · deps: T0.1 · size: M
  lean: `Params.lean` :: `Params`, `Params.Spec`, derived defs, `EvParams`, `θls`, `TMel`, `Mpair`, `MG` (see §9 for the window design)
  Define both the *exact-real* values (`Υ(N)`, `Λ₁/₃(N)`, …) and the *computed* dyadic values
  (`L̂₁`, `Λ̂₁/₃`, `d`, `r₀`, `Q₀`, `B`, `G`, `M`, `K_ξ`, `W`, `W_cut`, `Λ₀`, `J`, `Y_j`, `I_j`,
  `y(j)`, `u_cap`, `L_grid`, `y_{k,ℓ}`, `u₀(X*,Y_k)`, `ℓ*`, `y*`, `E_q`, `B_q`, `S_skew`, `M_bins`,
  `M_wed`, `H₀`, `K₀`, `E_gcd`, `e_{H₀}(p)`, `K_ch`, `x_ch`, `ParamsValid`) and the analytic-only
  values (`θ_ls`, `T_Mel`, `M_pair`, `M_G`). The computed values must be literally the outputs of
  `Comp` programs, or be proved equal to them.
- [s] **L2.8(0)** computability: fixed-point `ln`/`exp` with error bounds; all parameters in
  lean: `ParamsComp.lean` :: `ParamProgs`, `ParamProgs.toParams`, `ParamProgs.Good`, `lemma_2_8_0`; satisfiability `Params.exists_spec`
  `(ln N)^{O(1)}` time and space
  deps: D2.7, T0.3, T0.4 · paper: 862–900 · size: L
  Sub-steps:
  * `ln 2` series truncation;
  * `ln(u/v)` via `z = (s−1)/(s+1)`;
  * range reduction for `exp` plus truncated Taylor series;
  * binary search for `Q₀` and `e_{H₀}(p)`;
  * `G^{d−J−4} > N` check.
- [s] **L2.8(1)** `d` odd, `d ≥ 9`, `d = (½+o(1))Υ`, `r₀ ≥ 10`, `Q₀^{r₀} ≤ √N/2`,
  lean: `lemma_2_8_1`, `lemma_2_8_1_asymp`
  `Q₀^{2r₀} ≥ N/8`, `ln Q₀ = (⅓+o(1))Λ₂/₃`
  deps: D2.7, T0.1 · paper: 901–910 · size: M
- [s] **L2.8(2)** `G^{d−J−4} > N`, `W ≥ L(2/3,7.99)`, `W_cut ≥ L(2/3,6.99)`, LLL-slack inequality
  lean: `lemma_2_8_2`
  deps: L2.8(1) · size: S–M
- [s] **L2.8(3)** ladder: `4 ≤ J ≤ 1.2 ln ln N`, strict ladder,
  lean: `lemma_2_8_3_ladder`, `lemma_2_8_3_chain`
  `Y_j/Y_{j+1} ≥ B^{1/5}`, `E_q ≤ q/L(1/3,6.9)`, `(ln q)/ln y(j) ≤ 16/9 + 10⁻³`, the bucket
  structure of `(B, y(j)]`, chain length `≤ ⌈J/2⌉`, `E_{p_t} > 8E_{p_{t+1}}`, and
  `∑ ln(2E_{p_t}) ≤ 0.40 Λ₂/₃`
  deps: L2.8(1) · paper: 910–930 · size: M
- [s] **L2.8(4)** tuned grid: `#grid ≤ 12 ln N ln ln N`; ranges of `u₀`, `ℓ*`, `y*` in the three
  lean: `lemma_2_8_4` (with `Params.TunedGood`)
  cases; `|4u₀(ln y* − κ₀) − ln X*| ≤ ½`; `(8u₀ ln y*)^{u₀} ≤ L(1/3,0.25)`
  deps: L2.8(1–3) · paper: 931–975 · size: M
- [s] **L2.8(V)** `ParamsValid(N)` eventually holds; `K_ch + 1 ≤ L(1/3,3/5)`
  lean: `lemma_2_8_valid`
  deps: L2.8(1–3) · size: S

---

## 8. Tiers 4–7 — Paper body

### Tier 4 — §3 analytic machinery

- [s] **L3.1** Gevrey-2 cutoffs `ψ±` and Mellin decay — `Sec3/Gevrey.lean`
  lean: `lemma_3_1` (with `GevreyCutoffCommon`)
  deps: — · paper: 989–1130 · size: L
  - [ ] L3.1a `h(s)=e^{−1/s}`: smooth, `|h^{(k)}(s)| ≤ 10ᵏ(k!)²`. Cauchy estimate on the disk
    `|z−s| ≤ s/2`; check Mathlib's `Complex.norm_iteratedDeriv_le` / Cauchy-estimate API.
  - [ ] L3.1b bump `ϕ = I₀⁻¹ h(1+x)h(1−x)`: `∫ϕ = 1`, `‖ϕ^{(k)}‖ ≤ e⁴ 20ᵏ (k!)²` (Leibniz).
  - [ ] L3.1c `G± = 1_{I±} * ρ_σ`, `ψ±(u) = G±(ln u)`: sandwich, supports, `∫|ψ′| = 2`, difference
    bound (part (1)).
  - [ ] L3.1d Mellin = Fourier: `ψ̂±(it) = 1̂_{I±}(t) ϕ̂(σt)`; inversion; `|ψ̂| ≤ 2δ₁`.
  - [ ] L3.1e `|ϕ̂(σt)| ≤ 2e⁶ exp(−√(σ|t|)/10)` (k-fold integration by parts); the three-range
    `L¹` bound `≤ 120 + 4 ln(1/η₁)` and the tail bound.
- [s] **L3.2** explicit hybrid large sieve — `Sec3/HybridLargeSieve.lean`
  lean: `lemma_3_2`
  deps: C5, T0.6 · paper: 1131–1236 · size: M
  Sub-steps:
  * Gallagher/Sobolev pointwise bound `|F(t₀)|² ≤ ∫_{t₀−1}^{t₀}(|F|² + 2|F||F′|)`;
  * integrate over `[−U,U]`;
  * apply C5 to `a_n n^{−it}` and to `(−i ln n) a_n n^{−it}`;
  * Cauchy–Schwarz and constant bookkeeping (`48 < 120`).
- [s] **L3.3** truncated Brun sieve on short intervals — `Sec3/Brun.lean`
  lean: `lemma_3_3_1`, `lemma_3_3_2`
  deps: T0.5, C3 · paper: 1237–1333 · size: M
  - [ ] (1) coprime count. Sub-steps:
    * remove primes `> z`;
    * Bonferroni truncation at `ω(e) ≤ 2ℓ₀ − 1`;
    * tail `∑_{ω(e)=m} 1/e < e^{−0.67m}`;
    * complete to `φ(q_z)/q_z`.
  - [ ] (2) character twist via C3.
- [x] **D3.4** hybrid smooth weight `w_{y₁,u₀}`, `w̃` — `Sec3/Weight.lean`
  lean: `Sec3/Weight.lean` :: `dyadicInts`, `dyadicPrimes`, `weightReps`, `weight`, `wt`
  deps: — · paper: 1334–1352 · size: S
- [s] **L3.5(1)** support `((y₁/2)^{4u₀}, y₁^{4u₀}]`, values in `{1/(4u₀), 1}` when squarefree on
  lean: `lemma_3_5_1` (math), `Sec3/Algorithms.lean` :: `lemma_3_5_1_eval` (evaluator) — both `[s]`
  `P(y₁)`, exact formula, and a polytime evaluator from the factorization
  deps: D3.4, T0.3 · paper: 1461–1478 · size: M
- [s] **L3.5(2)** `|X_heavy| ≤ (ln N)^83`, `|F_bad| ≤ L(1/3,1.46)`
  lean: `lemma_3_5_2` (defs `Xheavy`, `Fbad`, `Pchi`, `QAP`)
  deps: L3.2, C1, L2.8 · paper: 1479–1515 · size: M
- [s] **L3.5(3)** density `ν`, the bounds `ZP^{4u₀−1}/(4u₀)!·[1/(10√u₀), 3/√u₀]`,
  lean: `lemma_3_5_3_bounds`, `lemma_3_5_3_continuity`, `lemma_3_5_3_comparability` (defs `nu`, `nubar`)
  `ν ≥ ½(5u₀ ln y₁)^{−4u₀}`, continuity in `X₀`, `H`, and the tuned-ratio bound `≤ (ln N)^5`
  deps: C1, L2.8(4), T0.2 · paper: 1516–1660 · size: L
  - [ ] law `Q(p) ∝ 1/p` on `P(y₁)`: `ZP`, mean `μ₁ = ln y₁ − κ₀ + O(1/ln y₁)`, variance, and
    characteristic function `φ₁(t) = sin(κ₀t)/(κ₀t) + O((1+|t|)/ln y₁)`. Needs C1 with a rate.
  - [ ] local limit theorem for `∑ ln pᵢ` on windows of width `ln 2` (Fourier inversion);
  - [ ] continuity and comparability estimates.
- [s] **L3.5(4a)** Siegel-free short-interval AP asymptotic — `Sec3/APAsymptotic.lean`
  lean: `lemma_3_5_4a` (with `AP4Hyp`, `avgW`)
  deps: L3.1, L3.3, L3.5(1–3), T0.6, C1 · paper: 1661–1908 · size: XL · **high risk**
  - [ ] reduction to `m′ = m_AP/g_AP`, `z₀′`; `g_AP | m₁` forced;
  - [ ] ψ± smoothing of the interval and orthogonality decomposition `M_prin + X₁ + X₂`;
  - [ ] principal-character main term via L3.3(1); the cancellation `φ(m′)/m′ · 1/φ(m′)`;
    comparison with `ν`;
  - [ ] heavy characters `X₁` via L3.3(2);
  - [ ] remaining characters `X₂`: Mellin inversion, the `P_{y₁}(χ*,it)` bounds from L3.5(2),
    and `L²` plus `C₀,m′` estimates;
  - [ ] assembly, giving relative error `e^{−27(ln ln N)²}`.
- [s] **L3.5(4b)** unconditional upper bound for every `m_AP`
  lean: `lemma_3_5_4b`
  deps: L3.3(1), C2, L3.5(3) · paper: 1909–1936 · size: M
- [s] **L3.6(1)** `|S_bad| ≤ L(1/3,1.48)`, `|Q_exc| ≤ L(1/3,1.49)`
  lean: `Sec3/LatticeBox.lean` :: `lemma_3_6_1` (defs `Sbad`, `Qexc`)
  deps: L3.5(2), L2.8(4) · paper: 2036–2040 · size: S
- [s] **L3.6(2)** non-skewed special-q box count `E_q²/(33q) ≤ # ≤ E_q²/(31q)`, primitive count
  lean: `lemma_3_6_2` (counts), `Sec3/Algorithms.lean` :: `lemma_3_6_2_alg` (test + sampler) — both `[s]`
  `6/π² · E_q²/(32q)(1+O(L(1/3,−1/2)))`, skewness test, and exact rejection sampler
  deps: P2.3(1), P2.3(1c), T0.5, T0.2 · paper: 2041–2068 · size: M
- [s] **L3.6(3)** bad-child rarity in APs
  lean: `lemma_3_6_3` (def `Params.Pbad`)
  deps: L3.5(4b), L3.6(1,2) · paper: 2069–2122 · size: M
- [s] **L3.6(4)** composite bad-conductor avoidance (`A_clean`) — **high risk**
  lean: `lemma_3_6_4` (defs `AncestorData`, `Aalg`, `A0clean`, `mAP`, `APAdmissible`, `CleanSet`, `AncestorHyp`)
  deps: L3.6(1–3), L3.5(2) · paper: 2123–2277 · size: L
  - [ ] sublattice bound and pruning to `A⁰_clean` (conditions (i), (ii), (iii′));
  - [ ] AP-admissible partners and final pruning, giving `|A_clean| ≥ (1 − e^{−34(ln ln N)²}) #prim`.

### Tier 5 — §4 polynomial ensemble and descent

- [x] **D4.1** pinned lattice `L̃_N`, box `B̃`, `B̃_core`, `B̃_mid`, Laplace law `G_Lap`, `P₀`,
  lean: `Sec4/Laplace.lean` :: `PolyCtx` and its defs (`f`, `InLN`, `Bt`, `Bcore`, `Bmid`, `GLap`, `Z0`, `E0`, `P0`)
  `P_Lap` — `Sec4/Laplace.lean` · deps: D2.7, T0.7 · paper: 2288–2320 · size: S
- [s] **L4.2(1)** algebraic and Archimedean properties
  lean: `lemma_4_2_1`
  deps: D4.1, `PinnedMod3.lean` ✅, T0.7, L2.8(2) · paper: 2378–2392 · size: S–M
  * `f(g₀,g₁) ≡ 0 (N)`;
  * irreducible over ℚ;
  * `3 ∤ f(a,b)`;
  * `c_d` range and `c_d ≡ 1 (mod 3)`;
  * `M a^d (1 − K_ξ⁻¹) ≤ f ≤ M a^d (1 + 2K_ξ⁻¹)` on `B_q`.
- [s] **L4.2(2)** layer-cake LLL sampler with `d_TV(P_alg, P_Lap) ≤ L(2/3,−1/2)`, polytime, cap
  lean: `lemma_4_2_2_tails` (tails), `Sec4/Sampler.lean` :: `lemma_4_2_2_sampler` (capped sampler + TV) — both `[s]`
  failure `e^{−5(ln N)²}`, and the global tails
  deps: P2.2(1,2), T0.4b, T0.2, T0.3, L2.8(2) · paper: 2393–2467 · size: L
  - [ ] dyadic layer weights `π̂`, `S̃` and the inversion sampler for each `Rᵢ`;
  - [ ] uniform sampling on `L̃_N ∩ B_R` via LLL basis plus fundamental-domain rejection (P2.2);
  - [ ] TV bound;
  - [ ] tails of `P₀` and `P_Lap` outside `B̃_core` and for `‖·‖∞ > 5W/8`.
- [s] **L4.2(3)** fiber tail, mod-N decoupling (a)(b), expectation transfer (c)
  lean: `lemma_4_2_3` (with `EvalData`)
  deps: P2.2(2), L4.2(2) · paper: 2468–2564 · size: L
- [s] **L4.2(4)** multiplicative Laplace sub-averaging `e^{∓ε_lip}` sandwich
  lean: `lemma_4_2_4`
  deps: D4.1 · paper: 2565–2590 · size: S
- [s] **L4.3** level-0 rational smoothing: with probability ≥ 9/10 over `(g₀,g₁)`,
  lean: `Sec4/Level0.lean` :: `lemma_4_3` (defs `Gbox`, `rootPrimes`, `Rq0`, `RationallyGood`, `goodRootPrimes`); rejection-sampler acceptance stated as `(G+1)² < 4|G_box|`
  `|Q₀(g₀,g₁)| ≥ ⅘|P₀|`
  deps: L3.5(1,3,4a,4b), L3.6(1,2), T0.5, T0.2 · paper: 2591–2854 · size: XL · **high risk**
  - [ ] `|G_box| ≈ (3/π²)G²` and Markov reduction to fixed `q₀` and sub-block `I`;
  - [ ] skewed residues and the smoothing variable;
  - [ ] first moment on `I`;
  - [ ] second moment and Chebyshev (via L3.5(4a) along `g₁`);
  - [ ] squarefree pruning and slope-bin clustering.
- [s] **L4.4(1)** local second-moment concentration at algebraic nodes:
  lean: `Sec4/Concentration.lean` :: `lemma_4_4_1` (defs `NodeData`, `NodeHyp`, `Xa`, `μnode`, `Esk`, `E2`)
  * `μ_node ≥ L(1/3,2.04)`;
  * `E[X_a] ≤ (1+e^{−26(ln ln N)²})ν₁ν₂`;
  * `Pr[Z̃_clean < μ/2] ≤ e^{−25(ln ln N)²}`;
  * `E[∑ X_a 1_{E_sk}] ≤ L(1/3,−0.4)μ`.

  deps: P2.4, L3.5(3,4a,4b), L3.6(2–4), L4.2(1,3,4), L2.8(3) · paper: 2946–3079 · size: XL
  · **high risk**
  - [ ] setup and shift parametrization by the ancestor-vanishing polynomial `P_anc`;
  - [ ] upper and lower moment bounds (apply P2.4 with `C = a₁`);
  - [ ] non-admissible pairs, Chebyshev, and `E_sk`;
  - [ ] transfer from `P₀` to `P_Lap` (L4.2(3c)).
- [s] **L4.4(2)** level-0 algebraic roots, the analogue for `X_a^{(0)}`
  lean: `lemma_4_4_2`
  deps: as L4.4(1), plus L4.3 · paper: 3080–3128 · size: M
- [s] **D4.5** `DescentTree` / `AlgNode` as a `Comp` program — `Sec4/DescentTree.lean`
  lean: `Sec6/Machine.lean` :: `factorProgram` (body `sorry`), entry `FactorProgram.descent`
  deps: D2.7, L3.5(1), L3.6(2), T0.3, T0.4 · paper: 3129–3214 · size: M
- [s] **L4.6(1)** tree size `≤ (log₂N)^{⌈J/2⌉+1} ≤ exp((ln ln N)²)` and cofactors `≤ N^{1/10}`
  lean: `lemma_4_6_1` (stated in cost form; see §9)
  deps: D4.5, L2.8(3), L4.2(1) · paper: 3233–3246 · size: M
- [s] **L4.6(2)** global descent readiness, with probability ≥ 9/10: `|Q_good| ≥ ¾|P₀|`
  lean: `lemma_4_6_2`
  deps: L4.6(1), L4.2(2–4), L4.3, L4.4 · paper: 3247–3371 · size: L · **high risk**
  - [ ] leading-coefficient and derivative coprimality (shift by `3(g₁X − g₀Y)uX^{d−1}`);
  - [ ] local goodness and backward path telescoping: `(3 log₂N)^{⌈J/2⌉}·2e^{−25(ln ln N)²}`.

### Tier 6 — §5 certification and square roots

- [s] **L5.1(1)** local length away from `c_d`: `N(γ) = c_d^{d−1} f(a,b)`, and the valuation sits
  lean: `Sec5/Certification.lean` :: `lemma_5_1_1` (with `FormField`)
  at the unique degree-1 ideal `(p, θ − c_d a b⁻¹)`
  deps: P2.5(1), T0.7 · paper: 3430–3441 · size: M
- [s] **L5.1(2)** `D_ι = dim H′_ι ≤ 2d log₂(|Δ̃|+4) + d + d log₂ c_d ≤ (ln N)²`;
  lean: `lemma_5_1_2`, `lemma_5_1_2_size`
  `|Δ_{L[x]}| ≤ 4^d c_d^d |Δ̃|^{d+3}`
  deps: P2.5(2), L5.1(1), L2.8 · paper: 3442–3463 · size: M
  Includes the Hadamard bound on the Sylvester determinant, `|Δ̃| ≤ d^{3d}(2M)^{d²}`, and the
  discriminant of `K(√x)` from the `a b²` factorization.
- [s] **L5.1(3)** Adleman characters `χ̄_{ℓ,s}`: they are homomorphisms, they factor through
  lean: `lemma_5_1_3_char`, `lemma_5_1_3_cert`, `Sec5/Algorithms.lean` :: `lemma_5_1_3_sampler` — all `[s]`
  products, the sampler cost, and `Pr[dim(E₁×E₂) ≤ 2] ≥ 99/100`
  deps: L5.1(2), C4, C6, C7, T0.4 (Cantor–Zassenhaus) · paper: 3464–3530 · size: XL · **high risk**
- [~] **L5.2** 3-adic Newton–Hensel square root — `Lemma52.lean`
  deps: P2.5(2) ✅ part, T0.7 · paper: 3531–3637 · size: M
  - [x] Newton invariants, uniqueness mod `3^{2^K}`, exact recovery of `±β` (`newton_step`,
    `newton_iterate`, `sqrt_unique_mod_pow`, `span_three_isMaximal`, `lemma52_exact`)
  - [s] integrality: `Γ̃ = y²` implies `y ∈ f̃′(θ)𝒪_K ⊆ ℤ[θ]` (uses `Prop25` ✅); part of
    `lemma_5_2_bound`;
  - [s] Lagrange-interpolation coefficient bound `|b_j| ≤ 2^{B_bit}` (with integrality) —
    `Sec5/Certification.lean` :: `lemma_5_2_bound`. Needs a Cauchy root bound
    and `|Δ̃| ≥ 1`, so `|f̃′(θ_s)|⁻¹ ≤ (d(2M)^d)^{d−1}`;
  - [s] the algorithm as a program with cost `O(d³B_bit²)`, space `O(d²B_bit)`, deciding
    squareness — `Sec5/Algorithms.lean` :: `lemma_5_2_alg`.
- [x] **L5.3** Dixon fruitfulness — `Dixon.lean` :: `dixon_fruitfulness`, `dixon_fruitfulness_prob`

### Tier 7 — §6 algorithm and main theorem

- [s] **D6.1** `Factor` / `SingleSplit` as `Comp` programs — `Sec6/Machine.lean`
  lean: `Sec6/Machine.lean` :: `factorProgram aks pp` (body `sorry`), `FactorProgram`
  deps: D4.5, L4.2(2), L5.1(3), L5.2, T0.4, P2.3(1c) · paper: 3676–3828 · size: L
  Relate to `Driver.lean` `factorWith` ✅ (abstract splitter).
- [s] **T6.1** Step 1: zero-error correctness and deterministic termination within
  lean: `step_6_1`
  `C₁ N (log₂N)³`
  deps: D6.1, `factorWith_correct` ✅, T0.3 (interleaving) · paper: 3829–3839 · size: M
- [s] **T6.2** Step 2: worst-case workspace `S_M(N) ≤ L_N[1/3,40]`
  lean: `step_6_2` (program level, exponent 38)
  deps: D6.1, L4.6(1), L5.1(3), L5.2, T0.1 · paper: 3840–3877 · size: M
- [s] **T6.3** Step 3: outer-phase success probability `> 1/3`
  lean: `step_6_3`
  deps: P2.3(2) ✅, L4.2(2), L4.3, L4.6(2), L5.1(1,3), L5.2, L5.3 ✅, T0.2, C1 · paper: 3878–3959
  · size: L
  Sub-steps:
  * Step 1 succeeds with probability ≥ ¾ (L4.2(2), L4.3, L4.6(2));
  * characters: probability ≥ 98/100 (L5.1(3));
  * relation acceptance probability `≥ L(1/3,−3.05)` per trial (P2.3(2) with
    `Q = Q_good`) and Chebyshev on `S_acc`;
  * parity bookkeeping ⇒ `Γ_{T_x} ∈ V′_A` (L5.1(1));
  * kernel argument ⇒ a genuine square ⇒ L5.2 ⇒ `Y² ≡ ∏ w_m`;
  * L5.3 ⇒ split probability ≥ ½.
- [~] **T6.4** Step 4: expected runtime `≤ L_N[1/3,105]` by strong induction
  lean: `step_6_4` `[s]` (program level, exponent 104)
  deps: T6.1–T6.3, L4.6(1), T0.3 · paper: 3960–4014 · size: M
  Abstract closure done (`strong_induction_closure`, `runtime_closure_104`). Per-phase cost
  bounds are missing.
- [~] **T6.5** `theorem_1_1_of_classical` — `Main.lean` (not `Statement.lean`, which is frozen, D7)
  lean: `Main.lean` :: `theorem_1_1_of_classical` — **proved** from `factoring_program_exists`, `Model.compile`, `LeL13_transfer` (all still sorried); `Sec6/Machine.lean` :: `factoring_program_exists` proved from T6.1, T6.2, T6.4, L2.8(0)
  deps: T6.1–T6.4, T0.8 · size: M
- [ ] **T6.6** `theorem_1_1` (unconditional, stretch goal M7) — deps: T6.5, C1–C8 · size: S

---

## 9. Issues / deviations log

Record here any statement change, error found in the paper, weakening of a classical input, or
substitution (for example Pratt instead of AKS).

| Date | Item | Issue | Resolution |
|---|---|---|---|
| 2026-11-25 | D5 / C8 | AKS is not formalized | Owner decision: AKS is a `ClassicalInputs` field (C8) for now. |
| 2026-11-25 | C6, C7 | Mathlib's `dedekindZeta` is only the Dirichlet series (no continuation), and has no Artin symbols. | Added classical input `DedekindZetaContinuation` (Hecke); `dzeta K` is the chosen continuation. C7 is stated only for the two cases used in L5.1(3): `E = K` (prime ideal theorem) and `[E:K] = 2` (non-trivial class = inert primes). This is a special case of Lagarias–Odlyzko. |
| 2026-11-25 | D2.7 | The paper's parameters come from rounded approximations. | `Params` holds the approximations and rounded integers as data. `Params.Spec` states exactly the tolerances/windows of Def. 2.7, and the other parameters are defined by the paper's formulas. Every later result has the form `EvParams Φ`: for large `N`, *every* record meeting the spec satisfies `Φ`. |
| 2026-11-25 | L3.5(3) | "Two scales in the range of Lemma 2.8(4)" is informal. | Formalized as: both scales satisfy `Params.TunedGood` with bound `≤ 0.96`, and lie in `[B^40, N]`. |
| 2026-11-25 | L3.6(4), L4.4 | L4.4 refers to "the set `A_clean` from Lemma 3.6(4)", which is built inside a proof. | L3.6(4) is stated as `∃ A, CleanSet A`; L4.4 holds for *every* `A` with `CleanSet A`. |
| 2026-11-25 | L3.6(4) | "`a*_t > 4E_q`" is ambiguous for a pair. | Read as the first coordinate: `(a*_t).1 > 4E_q`. |
| 2026-11-25 | L4.4 | The statement is symmetric in `ι`. | The side index is dropped: "special" side `S` (carrying `q`) and "other" side `O`. |
| 2026-11-25 | L5.1(3) | `χ̄_{ℓ,s}(x)` uses `ord_𝔏` and reduction mod `𝔏`. | `FormField.charVal` writes `x ℓ^{−k} = a/b` with `a, b ∉ 𝔏` (by choice); the value is `+1` iff `ab` is a square mod `𝔏`. Well-definedness and multiplicativity are part of `lemma_5_1_3_char`. The probability `≥ 99/100` is a count over all `L_ch`-tuples. |
| 2026-11-25 | P2.5(1) | `V_A` must be a subgroup before P2.5(1) is proved. | `lenK_mul` and `lenK_one` are split out as separate (sorried) lemmas, and `VA` is built from them. |
| 2026-11-25 | §5 | Paper objects `K_ι, θ_ι` are attached to `f_{c̃(ι)}`. | §5 is stated for a generic `FormField` (any number field `K = ℚ(θ)` with `minpoly θ = f̃`). §6 must instantiate it, for example with `AdjoinRoot f̃`. |

| 2026-11-25 | T0.3 | Design of the cost model | Owner approved option 1b ("frame-local RAM", §12.1). Every statement is charged the current frame size. Runs that do not halt have time and space `⊤`, so a finite `worstSpace` also certifies halting on every coin sequence (paper §6 Step 1). |
| 2026-11-25 | T0.8 | Coins: the machine reads one per transition, the program reads them on demand. | `compile` is stated in distributional form: halting probability, zero error, expected time and worst-case space, with constant overhead plus input length. If the simulation needs a polylog factor, weaken the statement (still absorbed by `L_N[1/3, ·]`). |
| 2026-11-25 | L2.8(0), algorithms | The algorithm uses the parameters its own subroutines compute (`ln̂`, `E_q`, … on demand). | `ParamProgs` (programs) define `pp.toParams N`. Algorithmic statements are about `P = pp.toParams N`. Parameter results (`EvParams`) apply because `pp.Good` gives `Spec`. |
| 2026-11-25 | L4.2(2) | Capped vs uncapped sampler | Only the capped sampler (the one used in §6) is stated: deterministic polylog cost, `FAIL` with probability `≤ e^{−5(ln N)²}`, TV error `L_N(2/3,−1/2) + e^{−5(ln N)²}`. |
| 2026-11-25 | L4.6(1) | "Visits ≤ … nodes; every integer passed to Factor is ≤ N^{1/10}" refers to the inside of a run. | Stated in cost form: `E[T_DescentTree] ≤ e^{(ln ln N)²} L(1/3,2.06) ((log N)^K + sup_{m ≤ N^{1/10}} E[T_Factor(m)])`, plus the matching space bound. This is exactly what T6.4 consumes. |
| 2026-11-25 | L4.6(2) | `P_alg` is the output law of the sampler. | Stated for every law `μ` on `L̃_N ∩ B̃` within `2 L_N(2/3,−1/2)` of `P_Lap` in TV. |
| 2026-11-25 | D4.5, D6.1 | The program is not written yet. | `factorProgram aks pp : FactorProgram` is a sorried definition with entry points `factor`, `outerPhase`, `descent`. |
| 2026-11-25 | T6.2 | Space exponent | The program-level statement uses 38 (the paper's Step 2 proves 38). `theorem_1_1_of_classical` turns it into 40 via `LeL13_transfer` (which costs one unit). Likewise time: 104 becomes 105. |
---

## 10. Progress log

| Date | Items changed | Sorry count | Notes |
|---|---|---|---|
| (initial) | — | 1 (`theorem_1_1`) | Plan created. Done: P2.2(1), P2.3(1), P2.3(2), P2.5(2)-part, L5.2-part, L5.3, Driver, PinnedMod3, IrredCount, runtime closure. |
| 2026-11-25 | infra | 1 (`theorem_1_1`) | `git init`; `build.sh` replaced by `lakefile.toml` (Lean 4.36, local Mathlib path dependency); `scripts/status.sh` + `scripts/Audit.lean`; `External/PROVENANCE.md`; `Statement.lean` frozen (D7); decisions D2, D3, D5, D6, D8 recorded. |
| 2026-11-25 | M1 (math part) | 48 declarations depend on `sorry` (audit) | Statements written: C0–C7, D2.7, L2.8(1–4,V), L3.1–L3.6, D4.1, L4.2(1,2-tails,3,4), L4.3, L4.4, P2.2(1′,2), P2.4, P2.5(1,2), L5.1(1,2,3), L5.2(bound). Remaining for M1: the `Comp` interface (§12, awaiting owner review), then all algorithmic statements. |
| 2026-11-25 | M1 complete | 66 declarations depend on `sorry`; `theorem_1_1_of_classical` depends only on `sorryAx` + standard axioms | Cost model `Model/Prog.lean` (option 1b), `compile` (T0.8), C8, L2.8(0), all algorithmic statements, `factorProgram` (sorried def), L4.6, T6.1–T6.4. `factoring_program_exists` and `theorem_1_1_of_classical` are **proved** from these statements. |

---

## 11. Next steps

M1 is complete. Suggested order for proving (leaf-first, cheapest unblocking first):
1. `LeL13_transfer` (T0.1) and the remaining T0.1 lemmas.
2. Tier 3: L2.8(1–4, V), then `Params.exists_spec`.
3. Algebraic track: P2.5(1), P2.5(2), L5.1(1), L5.1(2), `lemma_5_2_bound`.
4. Elementary analytic leaves: L3.3, D3.4 / L3.5(1), L4.2(1), L4.2(4), P2.2(1′), P2.2(2).
5. Cost-model infrastructure: generic T0.3 lemmas, then T0.4 primitives.

### First sprint (completed)

1. **M1 skeleton** for the elementary-to-mid tiers:
   * `ClassicalInputs.lean` (C0);
   * `Params.lean` (D2.7) with statements of L2.8(1–4);
   * `Sec3/Weight.lean` (D3.4) with statements of L3.5(1–4);
   * statements of L3.6, L4.2–L4.6 and L5.1.

   Expect to discover missing hypotheses here. Log them in §9.
2. Cheap leaves that unblock the most: T0.1, T0.5, P2.2(1′), P2.2(2), L4.2(1), L4.2(4), L3.5(1),
   L2.8(1–3).
3. The algebraic track (B): P2.5(1), then P2.5(2), then L5.1(1,2) and the L5.2 coefficient bound.
   Mathlib support is good here.
4. Design the `Comp` interface (T0.3) before any algorithmic item, since C8 and all cost
   statements depend on it.

---

## 12. Design sketch for T0.3 (`Comp`) — **decided: option 1b (§12.1), implemented in `Model/Prog.lean`**

**Why it matters.** Every algorithmic statement (L2.8(0), the evaluator in L3.5(1), the samplers
in L3.6(2), L4.2(2) and L5.1(3), D4.5, L4.6, the L5.2 algorithm, D6.1, T6.1–T6.4, C8) is phrased
in this model. The compilation theorem T0.8 must then turn it into an `LVMachine` while
preserving the `L_N[1/3, ·]` exponents.

**Constraint 1: costs must be honest.** A shallow monad whose continuations are arbitrary Lean
functions (`Comp α := … (α → Comp β) …`) lets a program do unbounded computation "for free"
between costed steps (for example, factor `N` inside a `fun`). So programs must be written in a
**first-order syntax** in which every operation is a costed primitive. A shallow semantics is
only used to *reason* about those programs.

**Constraint 2: the costs must be Turing-machine costs.** A random-access model is simulated by a
multitape machine with overhead up to a factor of the space `S` per access. With
`S ≈ L_N[1/3, 37–40]` that would ruin the `105` budget. The model must charge what a
multitape/multistack machine actually pays.

**Options.**

1. **Structured stack language (recommended).**
   * A small deep-embedded language over a fixed finite set of *stacks* of bits/symbols:
     `push`, `pop`, `peek`, `if`, `while`, procedure call (with an explicit call stack, so
     `Factor` can recurse), and `coin`.
   * Its cost model is exactly `TM2` steps up to a constant factor, because `TM2` *is* a
     multistack machine. T0.8 is then a near-direct translation into `Turing.TM2.Stmt`.
   * Arithmetic, gcd, sorting, LLL, Gaussian elimination, etc. are written as library procedures
     in this language, each with a proved correctness and cost lemma. Higher-level combinators
     (streaming map/fold over a stack, copy, compare) keep the paper-level programs readable.
   * Semantics: a fuel-indexed evaluator
     `eval : Prog → State → (ℕ → Bool) → ℕ → Option (State × steps × maxSpace × coinsUsed)`.
     Expected time and worst-case space are defined against `coinMeasure` exactly as in
     `Statement.lean`.
   * Cost: the most code to write, but T0.8 becomes mostly mechanical and every cost is
     faithful.
2. **Bit-cost RAM with a separate access-pattern argument.** This is easier for writing
   algorithms. Each RAM program would need an extra proof that its memory accesses are
   "sequential enough" for a multitape simulation with polylog overhead. That proof is per
   program and informal-flavored. Not recommended.
3. **Shallow free monad over costed primitives, with first-order-ness enforced by
   convention.** Cheapest to start, but unsound as a cost model unless restricted (constraint 1),
   and the restriction has to be re-imposed in T0.8 anyway. Not recommended.

**Proposed next steps once a direction is approved:**
* (a) Define the Option 1 syntax, evaluator and cost/space semantics, plus the generic
  lemmas listed in T0.3 (sequencing, loops, capped rejection, restart loop / Wald,
  step-for-step interleaving), all as statements.
* (b) State C8 and every algorithmic item against it.
* (c) State `theorem_1_1_of_classical` and finish M1.

### 12.1 What the paper itself says about the model (owner question, 2026-11-25)

**What the paper does say:**
* Def 2.1 (`paper.txt:395`): a multitape TM with a read-once coin tape. Time = number of
  transitions; space = cells visited.
* The standard primitives of §2.1 (arithmetic `O(n²)`, LLL, AKS, perfect powers, sampling) are
  quoted as black boxes with bit-operation costs. HvdH `O(n log n)` multiplication is mentioned
  but never needed; schoolbook `O(n²)` suffices everywhere.
* §6 Step 2 (`paper.txt:3840`) gives the memory layout informally:
  * failed phases overwrite their scratch;
  * every recursive `Factor` call "reuses a single recursive tape segment";
  * `DescentTree` uses stack depth `≤ ⌈J/2⌉` with `O(ln N)` bits per frame;
  * the relation store plus sealed array is `≤ L(1/3, 37)` bits.
* Step-for-step interleaving with trial division is a two-thread simulation (separate tapes).

**What the paper does not say:** the cost of moving the head across large arrays. It never
discusses access patterns. Every phase is costed as if data access were free beyond the
bit-operation count.

**The budget has slack, and in one place only it does not** (§6 Step 4, `paper.txt:3960–4014`).

| Term | Exponent | Room below 103.72 |
|---|---|---|
| recursive `Factor` calls on `x₁, y₁ ≤ √N/2` | 103.72 | none: this is the dominant term |
| descent trees | 71.60 | ≈ 32 |
| Gaussian elimination | 55 | ≈ 48 |
| Lemma 5.2 | 38 | ≈ 65 |
| Steps 1–2 | 37 | ≈ 66 |

Every non-recursive phase therefore tolerates an extra multiplicative overhead of at least
about `L(1/3, 30)`. That is more than a full scan of the phase's working memory per step:
* the relation store is `L(37)`, accessed only `M_cap = L(21.15)` times;
* Gaussian elimination: `R³ · R² = L(90.5)`;
* the descent trees work in `polylog` frames.

The recursive calls must be charged *without* any overhead proportional to the parent's memory.

**Consequence for the design (refined option 1b, "frame-local RAM").** This is a deep-embedded
first-order language with:
* integer variables and arrays;
* `coin`, `if`, `while`;
* procedure calls, where each call gets a **fresh frame**.

Cost of each primitive = the bit cost of the operation **plus the bit size of the current frame**
(a "seek" charge). A call costs the size of the copied arguments and results plus the callee's
own cost. Space = the sum of the frame sizes on the call stack.

This model is simulated by a multitape/multistack machine with constant overhead: frames are
laid out as a stack, and any access scans at most the current frame. The paper's layout
("single recursive tape segment", "overwritten scratch") is exactly this.

With the table above, every phase stays within budget:
* Steps 1–2: `≤ L(54)`;
* Step 3 bookkeeping: `L(58)`;
* Gaussian elimination: `L(90.5)`;
* Lemma 5.2: `≈ L(56)`;
* descent: `≈ L(72)`.

The recursive term is unchanged. Algorithms are much easier to write than in the pure stack
language of option 1, and T0.8 stays a constant-overhead simulation.

Before committing, the per-phase exponents above must be re-derived as part of T6.4.
