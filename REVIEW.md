# Critical review of the paper (owner-approved, 2026-11-25; `PLAN.md` §9)

Goal: decide whether the new estimates hold *before* investing further in the Lean
instantiation. Verdicts: ✅ checked, convinced · 🟡 plausible, not checked in detail ·
❌ gap/false · ⬜ not yet read.

## 1. Exponent ledger (`L` means `L_N(1/3, ·)`)

| Quantity | Value | Source | Check |
|---|---|---|---|
| per-trial smooth split (P2.3(2)) | `≥ L(−3.05)` | `(1/8)(4r₀ ln Q₀)^{−2r₀}`, `2r₀ ln(4r₀ ln Q₀) ≈ 3Υ lnln N = 3Λ_{1/3}` | ✅ |
| descent success per trial | `≥ 3/4` | union bound `2r₀(ln N)^{−2}` | ✅ |
| `R_tot` | `L(18+o(1))` | `≈ (1+2d)π(B)`, `B = L(18)` | ✅ |
| `M_cap` | `L(21.1+o(1))` | `8R_tot e^{3.1Λ}` | ✅ |
| `Factor` on `≤ √N/2` | `L(82.56)` | `104·2^{−1/3} = 82.545` | ✅ |
| `Factor` on `≤ N^{1/10}` | `L(48.30)` | `104·10^{−1/3} = 48.27` | ✅ |
| smooth-ratio calls | `L(103.72)` | `21.15 + 82.56` | ✅ |
| descent calls | `L(71.60)` | `21.15 + 2.05 + 48.30 + 0.1` | ✅ |
| linear algebra | `L(55)` | `R_tot³ = L(54)` | ✅ |
| one phase, ×2 interleave, ×3 phases | `6C·L(103.75) ≤ (C/2)F₁₀₄` | | ✅ |
| node candidates `E_q²/q` | `L(4)` | `E_q = √q L(2)/8` | ✅ |
| smoothness of `f(a)/q`, `f′(a)` | `4u₀ ≤ 0.95Υ`, density `≥ L(−0.97)` each | L2.8(4), L3.5(3) | ✅ |
| `µ_node ≥ L(2.04)` | `L(4) · L(−1.94)` (minus lattice index) | L4.4 | ✅ |
| `T_try ≤ L(2.05)` | trials per node | Def 4.5 | ✅ |

Heuristic sanity: the descent ladder needs, at every node, `L(4)` candidates against a joint
smoothness density `≈ L(−0.64)` (two values, `u ≈ 0.95Υ`). That is the usual NFS-descent
heuristic with generous constants. The `L(1/3, 105)` exponent reflects recursive `Factor`
calls on `√N`-size numbers instead of a sieve, not a weakness of the descent.

**Verdict:** the ledger closes. No arithmetic error found.

## 2. The descent argument

| Item | Verdict | Notes |
|---|---|---|
| Overall design | ✅ | It avoids rational-side smoothness after level 0 by cancelling `ag₁ − bg₀` between `φ₁`, `φ₂`. Level 0 only needs `(ag₁ − bg₀)/q₀` `B`-smooth: `u ≈ 0.157Υ`, cheap. |
| L4.6(2): adaptivity / path telescoping | ✅ | The classic trap is selection depending on rejected candidates. Here rejection sampling with acceptance `X_a` gives `Pr[a chosen] = X_a/Z̃ ≤ 2X_a/µ` on the locally good event, linear in a function of the chosen point's values only. Decompose by the first bad node on the chain and sum over chains. Condition on the ancestors' values (a slice); the tower property telescopes `E[X_a | slice]` via L4.4. Children are a deterministic function of the ancestors' values. `(3 log₂N)^{0.65 lnln N} ≪ e^{25(lnln N)²}`. I could not find a hole. |
| L4.4(1): shift parametrization | ✅ (scales) | The shift `3P_anc(b₂X − a₂Y)·(degree-n form)` fixes the ancestors, `f(a₂)` and the special-q condition, and moves `f(a₁)` along an AP with modulus `m₁ = 3∏Δ_t·|det|/q`. I checked `H/X₀ ≈ L(−0.15)`, matching the paper's `L(−0.16)`. A first read suggested an extra factor `E_q` in `K_sh`, but that was a text-extraction artifact; the PDF has `(2E_q)`. |
| L4.4(1): variance classes | 🟡 | Admissible pairs ✅ via L3.5(4a). Classes (ii), (iii) rely on L3.6(4) and L3.5(4b) constants (`−0.53`, `−0.05`); the margin in (iii) is thin (`0.08 − 0.14 + 0.01`). |
| L4.4(1): lower bound / `q² ∤ f` | 🟡 | |
| L3.5(4a): AP asymptotic with modulus `m ≤ Q_AP` ≫ `y₁` | ✅ (mechanism) | My first worry: with `m ≫ y₁`, character sums over primes `≤ y₁` mod `m` are beyond Burgess, and the plain large sieve gives error/main `≈ √(m/y₁)`. The paper avoids this. It bounds one factor `C₁` pointwise by `θ_ls = L(−3/5)` (moduli free of `F_bad`), and the `L²` mean of `|C₁|²` over `χ mod m′` exactly by counting `k`-fold prime products in a residue class (`y₁^k ≥ m′`). It bounds `C₀′` trivially. Net `L(−3/5 + 1/5 + 0.25 + 0.005) = L(−0.14)`. Heavy small-conductor characters: Pólya–Vinogradov on the free integer `m₁` (conductor `≤ y₁^{3/5}`), so no Siegel zeros. Correct as far as I can see. |
| L3.5(2): `|F_bad| ≤ L(1.46)` | ✅ (heuristic) | Hybrid large sieve with `Q²T ≤ x₁` (since `y₁^{1/8} ≥ L(2.2) > T_Mel = L(1)`): `#bad ≲ u₀!(ln y₁)^{u₀}·ln x₁/θ² ≈ L(0.25 + 1.2) = L(1.45)`. Matches. |
| L3.5(3): density bounds | ⬜ | Local limit for `∑ ln pᵢ`; lower risk. |
| L3.6(4): bad-conductor avoidance | ✅ | Proof read. Pruning to `A⁰_clean` uses the sublattice bound (3.2) (`≤ 1` point once the modulus exceeds `E_q²/q`). Pigeonhole spreads `f''` over the `V = r + 1` factors. If `f♭ > H₀`: CRT lattice of index `> E_q²/q`, so one point per (map, `f`), `≤ L(1.50)` in total. If `f♭ ≤ H₀`: impossible on `A⁰_clean` since `f'' ≤ f♭K₀^r E_gcd^r L(4.01) ≤ L(8.25) < L(10.6) ≤ f''` (classes: powerful parts via (iii′), repeated primes via `R_anc` and (ii), single primes inside `f♭`). Final Markov pruning is fine. |
| L4.2(3): mod-`N` decoupling | ✅ | (a) Kernel of the `R` evaluations is `P_V · (degree n−1 forms)` with two-sided coefficient bounds; tail `(36(d+1)2^R)^n e^{−3Λ₀/16} ≤ L(−5.5)`. (b) Uses `gcd(P_V(g₀,g₁), N) = 1` and Prop 2.2(1) at degree `n − 1 ≥ d − J − 4` (`G^{d−J−4} > N`); reduced basis `≤ L(2/3, 4.2) ≪ W`, so `G_Lap` is flat on tiles. (c) Follows. L4.4 uses at most `r + 2 ≤ ⌈J/2⌉ + 3` evaluations, with `∏(2v) ≤ L(2/3, 0.75)`. |
| Prop 2.4: equidistribution | 🟡 | Statement fits its use exactly: the layer-cake mixture of symmetric intervals `[−R, R]` is what the AP average of L3.5(4a) needs. Proof not read. |
| L4.3: level-0 smoothing | ✅ | Two pairs in the same class `r = a/b mod q₀` are perfectly correlated (both need `g₀/g₁ ≡ r`). This is handled correctly: `∑_{a∈Λ_r} ν_a` is shown uniform over non-skewed `r` by sub-box lattice counting, so `Var ≤ 10⁻⁵µ²`. Second moment via fibres `(g₀,g₁) + t(a₂,b₂)`, on which `z_{a₂}` is constant and `z_{a₁}` moves by `±Dt`, `D ≤ L(4.01)` free of `S_bad`. AP span `H/X₀ ≈ 1/M_G` is inside the range of L3.5(4a). |
| L3.1–L3.3 | ⬜ | Standard tools with explicit constants. |
| L5.1(3): certification | ✅ (given C4, C6, C7 as stated) | Lagarias–Odlyzko range `ln x ≥ 10·2d(ln d_L)²` holds (`ln d_L ≤ (ln N)²` vs `ln x_ch = L(8/15)`). Stark threshold `c(2d)! ln d_L = L(1/3, 1/3 + o(1)) ≪ ln x_ch/20`. Odd `d` means `K` has no quadratic subfield, so exceptional classes give distinct fundamental discriminants `≤ e^{(ln N)²}`, and Landau–Page leaves at most one: `E_exc` has dim `≤ 1` per side. Other classes: inert density `≥ (1/4 − e^{−19})Li(x) > |I_ch|/3`; union bound `2·2^{D}(2/3)^{L_ch} ≤ 2(32/81)^{(ln N)²}(2/3)^{40}`. `L` is unramified in `K(√x)` because `ℓ` is astronomically larger than the norms of `a`, `c`. **To do:** compare the Lean statements C6, C7 with Stark's Lemma 8 and Lagarias–Odlyzko Thm 1.3. |

## 3. Summary so far

* No error found. Everything examined is coherent, carefully engineered, and its constants close.
* The two places where a rigorous L[1/3] NFS proof usually breaks are handled with sound
  mechanisms:
  * adaptive conditioning across the descent (rejection sampling + slice conditioning);
  * smoothness in APs with large moduli without Siegel zeros (one free integer + `L²` counting
    + exceptional conductors).
* Second pass (L3.6(4), L4.2(3), L4.3, L5.1(3)): all hold up. The correlation traps (same
  residue class in L4.3, composite bad conductors spread over several factors in L3.6(4)) are
  handled explicitly.
* Not yet examined: proofs of Prop 2.4, L3.1–L3.3, L3.5(3), L4.2(2), L5.2(bound); whether the
  classical inputs are stated faithfully (C1–C7 in `ClassicalInputs.lean`).
* Assessment: the remaining risk is in routine-but-long analytic lemmas and constant
  bookkeeping, not in the architecture. Formalization can resume; the analytic core (L3.5(4a),
  L3.6(4), L4.4) is where a residual error would most likely surface, so it should be
  expanded early (D9).

## 4. Literature check of the classical inputs (`ClassicalInputs.lean`, C0′–C8)

Purpose: every field is a hypothesis of `theorem_1_1_of_classical`. If one is false, the
bundle is unsatisfiable and the main theorem becomes vacuous. Checked against the cited
sources (from memory of the standard statements; page-level verification still to do).

| Input | Source | Verdict | Notes |
|---|---|---|---|
| C1 PNT with error | de la Vallée Poussin; Davenport ch. 18 | ✅ | `Li` from 2; `C` absorbs small `x`. |
| C2 Brun–Titchmarsh | Montgomery–Vaughan 1973, Thm 2 | 🟡 | MV state `π(x+y) − π(x) ≤ 2y/log y` for real `x`, `y > 1`. The Lean form counts primes in `(⌊u⌋, ⌊u+h⌋]`, an integer interval of length up to `⌈h⌉`, which can exceed `h`. Probably still true (MV's sharper `2y/(log y + 5/6)` covers the extra integer), but it is not literally the cited statement. **Fix:** state it for real endpoints (`π(x+h) − π(x)` with `Nat.primeCounting ⌊·⌋₊` is the same as primes in `(x, x+h]`, so only the claim “equal to MV” needs a line of proof), or weaken to `≤ 2(h+1)/log h`. |
| C3 Pólya–Vinogradov | Montgomery–Vaughan, *Multiplicative NT I*, Thm 9.18 | ✅ | Strict `< √q log q` for primitive `χ`, `q > 1`. Spot checks `q = 3, 4, 5` are fine. |
| C4 Landau–Page | Davenport ch. 14 | ✅ | At most one real primitive `χ` of conductor `≤ Z` with a zero `β ≥ 1 − c/log Z`. The trivial character (`r = 1`, `ζ`) has no real zero in `(0, 1)`, so it is harmless. |
| C5 large sieve | Montgomery–Vaughan, Thm 7.13 | ✅ | `(N − 1 + Q²)` with weights `r/φ(r)`, the `r = 1` term included. |
| C0′ Hecke continuation | classical | ✅ | Continuation is unique, so `dzeta` is well-defined. |
| C6 Stark | Stark 1974, Lemmas 3 and 8 | ✅ | (a)/(b) Lemma 3: at most one zero in the box, real and simple, `n_E > 1`. (c) Lemma 8 for general `E` uses the normal closure (degree `≤ n!`); the existential `c_St` makes the Lean form weaker than any explicit version, which is safe. Check the exact form of Lemma 8 when verifying page-level. |
| C7 effective Chebotarev | Lagarias–Odlyzko 1977, Thm 1.3 | ✅ | Range `log x ≥ 10 n_L (log d_L)²`; error `Li(x^{β₀})|C|/|G| + c₁x exp(−c₂ n_L^{−1/2} √log x)`. Both special cases (`E = K`; quadratic `E/K` with inert primes) match. |
| **C8 AKS** | AKS 2004 + errata | ❌ **likely unsatisfiable as stated** | `AKSSpec` asks for time `O((log n)^11)` and space `O((log n)^7)` **in our frame-local cost model**, where every statement is charged the size of the current frame. AKS keeps polynomials of `r` coefficients (`r ≤ log⁵ n`), so the frame holds `≥ r log n = log⁶ n` bits. Even one linear pass over a polynomial costs `r · log⁶ n = log¹¹ n`, and AKS does `≈ √r log n · log n ≈ log^{4.5} n` polynomial exponentiation steps, each needing at least such a pass. That is `≥ log^{15} n` before schoolbook multiplication. The paper's `log¹¹` is a Turing-machine figure with fast multiplication; it does not transfer to our model. If no `Prog` meets `AKSSpec`, `ClassicalInputs` is false and `theorem_1_1_of_classical` is vacuous. |

### Missing inputs (used by the paper but not in the bundle)

* **Quadratic Dedekind zeta factorization.** L5.1(3) passes from Stark's conclusion
  `ζ_F(β) = 0` (`F` quadratic) to Landau–Page, which is about `L(β, χ_D)` for a real primitive
  character of conductor `|D_F|`. This needs `ζ_F = ζ · L(·, χ_{D_F})` and the identification of
  the Kronecker character of `F` as a real primitive Dirichlet character of conductor `|D_F|`.
  This is classical but not in Mathlib (as far as I know) and not in `ClassicalInputs`. Either
  add it as an input (C9) or plan to prove it.
* Everything else the proofs use (Minkowski bound, Dedekind–Kummer, Hadamard, Gauss's lemma,
  Mertens-type bounds) is in Mathlib or elementary.

### Budget slack for weakening C8

The exponents of AKS matter in two places:
* L5.1(3) sampler: each AKS test on `ℓ ≈ x_ch` costs `(log x_ch)^{k_t} = L(1/3, (8/15)k_t)`;
* the budgets: Steps 1–2 must stay `≤ L(1/3, 37)` within the `L(1/3, 103.75)` phase cost
  (slack `≈ 66`), space `≤ L(1/3, 38)`.

So any `k_t ≤ 60`, `k_s ≤ 60` keeps the main theorem's constants (`105`, `40`). The statement of
`lemma_5_1_3_sampler` (`L(1/3, 7)` time, `L(1/3, 4)` space) would become
`L(1/3, (8/15)k_t + 1)` and `L(1/3, (8/15)k_s + 1)`.
