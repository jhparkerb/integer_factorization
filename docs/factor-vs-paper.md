# `Factor` against the paper: Definitions 6.1 and 4.5, line by line

Every anchor (a name followed by its `File.lean:N`) is at commit `42369c4` (the last commit changing a `.lean` file as of this re-pin). Line references
inside the Reason column (`:N`, `File.lean:N` without a name) are pinned to commit `7345234`.
Paths are under `IntegerFactorization/`. The paper is paper.pdf (search: `paper.txt`):

- Definition 6.1 (`Factor`, `SingleSplit`, Steps 1–5): PDF pp. 44–46, `paper.txt:3676-3824`.
- Definition 4.5 (`DescentTree`, `AlgNode`): PDF pp. 38–39, `paper.txt:3125-3215`.

The root `Theorem_1_1` `Statement.lean:268` is about `Factor` `Sec6/FactorC.lean:1390`. This
document is the audit its docstring asks the reader for: each clause of the two definitions, the
Lean that executes it (one level unfolded, to primitives, charges or named sub-procedures), and a
verdict. Each row was checked for (i) constants and caps, (ii) the order of the checks, (iii) the
outcome of each branch, (iv) ranges (strict or not, floor or exact, `ℕ` or real division), and
(v) what is stored or passed on and read later.

**Tags.**

- `=`: the code does what the clause says.
- `D(slug)`: the `docs/DEVIATIONS.md` entry `(slug)` covers the difference (a slug is letters, digits and `-`).
- `§A`, `§B`, `§C`: a `docs/costs.md` charge.
  - `§A`: the paper charges the step nothing.
  - `§B`: the step is one charge whose value is fixed by definition and whose cost is the paper's
    stated cost: a §2.1 primitive or model rule (`prim.mul`, `capLoop`, `iterate`, …), or one of
    the stated-cost fields of v1 (`params`, `tuned`, `E_q` with its `T_try` window), all now computed
    from the §2.1 primitives — §C; v2 has no stated-cost field.
  - `§C`: the step is a composition of §2.1 primitives, charged what they cost, whether or not the
    paper states a cost for it (`docs/costs.md` §C, and the composition rows listed in §B:
    "Stated costs met by compositions of §2.1 primitives", `sqrtChargeC`, `yzComp`, `eH0C`).
- `CM`: a cost-model choice stated in the `CostModel.lean` or `Statement.lean` docstrings.

The anchor column lists each declaration as its name followed by its `File.lean:N`
(`scripts/FactorMap.lean` checks every such pair). Theorems cited as evidence are in the reason
column.

## 1. `Factor(N)` (Definition 6.1, PDF p. 44 to the top of p. 45)

| Id | Paper clause | Lean anchor | Tag | Reason |
|---|---|---|---|---|
| F0 | `Factor(N)` takes any `N ≥ 2` and returns its sorted certified prime-power factorization | `Factor` `Sec6/FactorC.lean:1390`; `factorC` `Sec6/FactorC.lean:1103`; `sortedFactorization` `Statement.lean:63`; `Theorem_1_1` `Statement.lean:268` | = | `Factor` is an abbrev for `factorC`; the output is `facList N`, which `Theorem_1_1` states as `sortedFactorization N` (`allOut_factorC`, `factorC_returns_meas_out_eq`). Inputs `0, 1` are outside the paper's domain and outside the theorem's (`N ≥ 2`). |
| F1.1 | (1) If `N ≤ N_alg = 2^10000` | `factorC` `Sec6/FactorC.lean:1103`; `Nalg` `Params/Consts.lean:20` | = | `if N ≤ Nalg` (non-strict, as the paper). |
| F1.2 | … factor `N` completely by deterministic trial division up to `N` | `baseC` `Sec6/FactorC.lean:767`; `basePass` `Sec6/FactorC.lean:617`; `trialDivC` `Sec6/FactorC.lean:360` | =, D(loop-bounds) | Each pass trial-divides the cofactor `m` by `2, …, m` and strips the first divisor; `lg N` passes suffice (`baseFold_spec`). The loop bound is never reached (`D(loop-bounds)` draft, N1). |
| F1.3 | … certify each prime factor by AKS, check that the product equals `N`, and return | `finishC` `Sec6/FactorC.lean:688` | = | Same code as step (3) (row F3). |
| F2.1 | (2) Strip off `2^{v₂(N)}` | `strip2C` `Sec6/FactorC.lean:461`; `halvePass` `Sec6/FactorC.lean:434` | =, D(loop-bounds) | `divmod` by 2 until the remainder is nonzero; returns `(N/2^v, v)` (`out_strip2C`). `lg N` passes suffice. |
| F2.2 | `W := {N/2^{v₂(N)}}` (if `> 1`); O holds `v₂(N)` copies of 2 | `factorC` `Sec6/FactorC.lean:1103`; `procC` `Sec6/FactorC.lean:968` | = | `O = replicate v 2 ++ procC (N/2^v)`; `procC N₁` returns `[]` unless `3 ≤ N₁`, which for the odd `N₁` is `N₁ > 1`. |
| F2.3 | While `W ≠ ∅`, pop `N₁ ∈ W` | `procC` `Sec6/FactorC.lean:968`; `Comp.iterate` `Capped.lean:208` | D(worklist-order) | The worklist is depth-first recursion; each of the `k₂` pushed pairs is processed separately (`:846-848`), exactly as `k₂` popped copies would be, so the multiset O and the work are the paper's. The pop order (free in the paper) is fixed. Space of the recursion: `docs/costs.md` row "`Factor`'s own workspace" (`procC_space_le`). |
| F2.4 | Extract `N₁ = N₂^{k₂}` deterministically (§2.1; `N₂ ≥ 3` not a perfect power) | `ppExtC` `Sec6/FactorC.lean:557`; `ppPass` `Sec6/FactorC.lean:521`; `DetPrimitives.perfectPower` `CostModel.lean:723` | =, D(value-not-failure), D(loop-bounds) | Iterated §2.1 check, `lg N₁` passes (`out_ppExtC`). The guard `2 ≤ N₂ ≤ N₁` (`:841`, else `[]`) cannot fail (`D(value-not-failure)` draft, C2). |
| F2.5 | Test `N₂` by AKS; if prime, insert `k₂` copies into O and continue | `procC` `Sec6/FactorC.lean:968`; `DetPrimitives.aks` `CostModel.lean:718` | = | `:842-843`: `replicate k₂ N₂`. |
| F2.6 | If `N₂ ≤ N_alg`: `d* := min{t ≥ 3 : t ∣ N₂}` | `findDivC` `Sec6/FactorC.lean:852`; `minDivC` `Sec6/FactorC.lean:377` | =, D(value-not-failure) | `minDivC` tries every `3 ≤ t < N₂`, even ones too; on the odd `N₂` the value is the same (C6, unreachable difference). Its fallback `1` cannot occur on an odd composite (`allOut_minDivC`; `D(value-not-failure)` draft). |
| F2.7 | Else `B = B(N₂)`; trial-divide by all odd `3 ≤ t ≤ min(B, N₂ − 2)` | `findDivC` `Sec6/FactorC.lean:852`; `paramBCore` `Sec6/ParamBComp.lean:1272`; `oddList` `Sec6/FactorC.lean:200`; `trialDivC` `Sec6/FactorC.lean:360` | =, D(paramB-cost), §C | `oddList U = 3, 5, …, ≤ U` (`mem_oddList`), `U = min B (N₂ − 2)`, stopping at the first divisor. `B` is computed from §2.1 primitives (`paramBCore`, `docs/costs.md` §C row "`B = B(N₂)`"); its value is `(Params.ofN N₂).B` (`ParamB.BVal_eq`) and its cost `detB_paramBCore`, no longer a stated charge (DEVIATIONS (paramB-cost)). |
| F2.8 | Divisor `1 < d* < N₂` found: push `k₂` copies of `d*` and of `N₂/d*` | `procC` `Sec6/FactorC.lean:968` | D(extra-divcheck), D(worklist-order) | `:844-848`: the extra `divmod` check on every `d*` is D(extra-divcheck); the copies are processed by recursion (row F2.3). `N₂/d*` is `ℕ` division of an exact multiple. |
| F2.9 | Else `d* ← SingleSplit(N₂)`; verify `1 < d* < N₂`, `d* ∣ N₂`; push | `findDivC` `Sec6/FactorC.lean:852`; `singleSplitC` `Sec6/FactorC.lean:834`; `procC` `Sec6/FactorC.lean:968` | D(extra-divcheck), D(value-not-failure) | The verification is `:844-845`. On failure the paper names no action; the code returns `[]`, a branch that cannot run (`allOut_findDivC`, `allOut_procC`). |
| F3 | (3) Sort and group O, verify AKS primality of each `pᵢ` and `∏ pᵢ^{eᵢ} = N`, return | `finishC` `Sec6/FactorC.lean:688`; `groupL` `Sec6/FactorC.lean:664`; `finishLC` `Sec6/FactorC.lean:678`; `aksPass` `Sec6/FactorC.lean:668`; `mulPowPass` `Sec6/FactorC.lean:674` | =, D(value-not-failure) | AKS loop, then the product loop, in the paper's order. If either check fails the code returns `[]` (`:576`) and `aksPass` answers `false` for `p < 2` (`:565`); neither can run (`out_finishC`, `allOut_factorC`). |
| F-rec | `Factor` and `SingleSplit` are mutually recursive (`Factor(x₁)`, `Factor(y₁)`, `FactorPos`) | `factorC` `Sec6/FactorC.lean:1103`; `facBelow` `Sec6/FactorC.lean:1112`; `findDivC` `Sec6/FactorC.lean:852`; `FacSpec` `Sec6/DescentTreeChecks.lean:84` | D(factor-cutoff) | The phases get `Factor(m)` only for `m < N₂` (`[]` otherwise). Every call site checks `m ≤ ⌊½√N₂⌋ < N₂` first: `PhaseTrialC.lean:342→344`, `DescentTreeComp.lean:738-739→740`, `:807→809`, `:828→833`, and `n′_alg` (`:954`) was range-checked at `:739` in the accepted trial. So the cut-off is never reached; the proofs use only `FacSpec` (`facSpec_facBelow`). |

## 2. `SingleSplit(N)` (Definition 6.1, PDF p. 45)

| Id | Paper clause | Lean anchor | Tag | Reason |
|---|---|---|---|---|
| S0 | Input: odd composite, not a prime power, `> N_alg`, no prime factor `≤ B` | `procC` `Sec6/FactorC.lean:968`; `findDivC` `Sec6/FactorC.lean:852` | = | Called only after AKS said composite, `N₂` is not a perfect power (so not a prime power), `N₂ > N_alg`, and trial division up to `min(B, N₂ − 2)` found nothing. |
| S0.1 | Compute the Definition 2.7 parameters; test `ParamsValid(N)` | `singleSplitC` `Sec6/FactorC.lean:834`; `Params.ofN` `Params/Exists.lean:57`; `Params.Valid` `Params/Defs.lean:173`; `paramsC` `Sec6/FactorC.lean:825`; `Params.storedBits` `Sec6/FactorC.lean:296` | §B, D(ln-precision), D(fixedpoint-precision) | One Lemma 2.8 charge for the record and the test (`paramsC`); `SingleSplit` holds the record while its phases run, and its bits (`Params.storedBits`, `≤ 200 (ln N + 1)²`, `storedBits_ofN_le`) are counted in space. The record's rounding is D(ln-precision) and its fixed-point routines D(fixedpoint-precision); the record itself (Def. 2.7 against `Params/Exists.lean`) is outside this audit (plan D1 = B). |
| S0.2 | `ParamsValid(N)` false: return `min{t ≥ 3 : t ∣ N}` | `singleSplitC` `Sec6/FactorC.lean:834`; `minDivC` `Sec6/FactorC.lean:377` | = | As F2.6. |
| S0.3 | Else run the outer-phase loop interleaved 1:1 with background trial division by `3, 5, …, N − 2` | `race` `Sec6/RaceC.lean:54`; `bgC` `Sec6/FactorC.lean:384`; `RaceAdmissible` `CostModel.lean:871`; `loopOut` `CostModel.lean:850`; `firstSuccess` `CostModel.lean:845` | CM, D(value-not-failure) | `bgC` divides by `oddList (N − 2)` = `3, 5, …, N − 2` for odd `N`. The race is the documented choice `RaceAdmissible` (time `2 · min`). Its fallback `1` cannot occur (`allOut_bgC`). |
| S0.4 | Whichever thread first finds `d* ∈ (1, N)`, `d* ∣ N`, halts both and returns it | `raceVal` `Sec6/RaceC.lean:41` | CM | C3 confirmed: the foreground wins a tie (`lt ≤ bt`), which the `RaceC` module docstring states; `RaceAdmissible` allows either thread, and every bound is proved for every admissible race (`raceAdmissible_race`). |
| S0.5 | Each iteration overwrites its phase workspace | `race` `Sec6/RaceC.lean:54`; `phaseCoins` `CostModel.lean:837` | CM | Space `sup_j phase space + background space` (`RaceAdmissible`; `docs/costs.md` row "The race of `SingleSplit`"): the machine holds both threads' workspaces at once, and the phases overwrite each other's (N4, fixed). |
| S0.6 | Every elementary uniform-integer draw capped at `⌈10(L̂₁+1)²⌉` attempts; restart on timeout | `Tel` `Sec6/Caps.lean:29`; `drawU` `PrimSteps.lean:130` | =, D(descenttree-timeout) | Every `drawU` call passes `P.Tel` (`GboxDraw.lean:97,99`, `DescentTreeComp.lean:654,656`, `CharSampler.lean:1061,1062`, `PhaseTrialC.lean:268`; `CharSampler.lean:78` and `LatticeDraw.lean:162` receive `P.Tel` from their callers `chPrime`, `latDraw`). A timeout restarts the phase, except inside `DescentTree`, where Definition 4.5 says FAIL (reject `m`) and the code follows Definition 4.5 (N2). The radii of Lemma 4.2(2) are fair bits, not a capped draw. |

### Step 1 (PDF p. 45)

| Id | Paper clause | Lean anchor | Tag | Reason |
|---|---|---|---|---|
| S1.1 | `(g₀, g₁) ∼ Unif(G_box)` (Lemma 4.3), capped at `⌈10³(L̂₁+1)²⌉` proposals | `step1C` `Sec6/PhaseSetupC.lean:215`; `gboxDraw` `Sec6/GboxDraw.lean:70`; `gboxProp` `Sec6/GboxDraw.lean:61`; `gboxCheck` `Sec6/GboxDraw.lean:47`; `TGbox` `Sec6/Caps.lean:32`; `Gbox` `Sec4/Level0.lean:23` | = | Proposal `G + u`, `u ∈ {0, …, G}` per coordinate, accepted iff `gcd(g₀, g₁) = gcd(g₀g₁, 3N) = 1`, the set of `paper.txt:2593`. Law: `gboxDraw_some`; timeout bound `gboxDraw_none_le`. |
| S1.2 | `h₀ ∈ 𝔽₃[X]` monic irreducible of odd degree `d`, capped at `⌈20d(L̂₁+1)²⌉` proposals | `drawH0` `Sec6/PhaseSetupC.lean:105`; `Th0` `Sec6/PhaseSetupC.lean:100`; `Primitives.irredF3` `CostModel.lean:799` | = | The §2.1 primitive with cap `Th0`; its law is the primitive's field (items 1A/1B), and so is its support (every returned `h₀` is a monic irreducible of degree `d`, on every coin sequence). The branch `d < 3` (timeout) cannot run under `ParamsValid` (`9 ≤ d`) (C6). |
| S1.3 | `c̃⁽¹⁾, c̃⁽²⁾ ∼ P_alg` independently via Lemma 4.2(2), each LLL-box loop capped at `⌈10(L̂₁+1)²⌉` | `lapSampler` `Sec6/LapSampler.lean:237`; `latDraw` `Sec6/LatticeDraw.lean:1253` | = | Two calls in sequence (independent coins by the split). `latDraw` caps the rejection loop at `P.Tel` (`capLoop`). Law: `lapSampler_outProb`, `lapSampler_none_le`. |
| S1.4 | Restart the phase on any timeout | `step1C` `Sec6/PhaseSetupC.lean:215` | = | Each `none` gives `.fail` (restart). |
| S1.5 | `f_ι := f_{c̃⁽ι⁾}` | `ctxOf` `Sec6/PhaseSetupC.lean:122`; `coeffC` `Sec6/PhaseSetupC.lean:179`; `ftilC` `Sec6/PhaseSetupC.lean:196`; `Phase.Setup.storedBits` `Sec6/PhaseSetupC.lean:350`; `PolyCtx.ftil` `Sec6/Descent.lean:34` | =, §C | The context stores `g₀, g₁, h̄`. At the head of each side's gate (`gateSideC`), `coeffC` computes `c⁽ι⁾ = c̄ + 3c̃⁽ι⁾` and `ftilC` the coefficients of `f̃_ι`, by §2.1 `mul` and `add`; the setup stores both (`Setup.storedBits`), and later steps read them as `PolyCtx.coeff`, `PolyCtx.cd`, `PolyCtx.ftil`. |
| S1.6 | For `ι ∈ {1, 2}`: `g* = gcd(c_{ι,d}, N)`, `g*′ = gcd(g₁^{d−1} f̃′_ι(c_{ι,d} m_N), N)`; return if in `(1, N)`, restart if `= N` | `gateSideC` `Sec6/PhaseSetupC.lean:205`; `gateRes` `Sec6/PhaseSetupC.lean:131`; `gateValC` `Sec6/PhaseSetupC.lean:160`; `gateVal` `Sec6/PhaseSetupC.lean:126`; `fdC` `Sec6/PhaseSetupC.lean:153` | =, D(gate-gcd-order) | Side 1 fully before side 2; within a side both gcds are computed, then `g*` proper → return it, `g*′` proper → return it, either `= N` → restart. The paper does not say which wins when one is proper and the other is `N`; the code returns (N3). Continuing needs `g* = 1` on both sides, which is Definition 4.5's precondition `gcd(c_{1,d}c_{2,d}, N) = 1`. |

### Step 2 (PDF p. 45)

| Id | Paper clause | Lean anchor | Tag | Reason |
|---|---|---|---|---|
| S2.1 | Primes `p ≤ B`; `F_ι(B)` = roots `s < p` of `f̃_ι mod p`, `p ∤ c_{ι,d}` | `enumC` `Sec6/PhaseSetupC.lean:334`; `primesB` `Sec6/Phase.lean:107`; `fbV` `Sec6/PhaseSetupC.lean:234`; `factorBase` `Sec6/Phase.lean:172` | §C | §2.1 primitives (costs.md §C, enumeration row): trial division by `divmod` (`primesUpToC`), `p ∤ c_{ι,d}` by `divmod`, `f̃_ι mod p` (`ftilModC`) and its values mod `p` by Horner (`ftilEvalModC`); `out_enumC` returns the three lists, `detB_enumC` bounds the cost by the paper's (costs.md §D); `fbV_eq` ties `fbV` to `factorBase`. Filters: `p` prime, `p ∤ c_{ι,d}`, `s < p`, `p ∣ f̃_ι(s)`, all `≤ B`. |
| S2.2 | `2L_ch` pairs `(ℓ, s) ∈ I_ch(ι)` via Lemma 5.1(3), caps `⌈exp(2Λ̂)⌉` proposals and `⌈20d(L̂₁+1)²⌉` CZ splits; restart on timeout | `charsC` `Sec6/PhaseSetupC.lean:341`; `iidDraw` `Sec6/CharTuple.lean:85`; `chDraw` `Sec6/CharSampler.lean:1130`; `Params.Tout` `Params/Defs.lean:71` (rounded, `Spec.Tout_win`); `Tcz` `Sec6/CharSampler.lean:1125`; `czRootsC` `Sec6/CharSampler.lean:106`; `Lch` `Sec5/Certification.lean:38` | =, D(cz-cap-counting) | `L_ch` i.i.d. capped draws per side, side 1 then side 2; a timeout gives `.fail`. The CZ cap is applied per proposal (per factorization of `g`) and counts split attempts (each a draw of `u` and one gcd), C4. Law: `chDraw_out`, `iidDraw_law`; timeouts `chDraw_none_le`. |
| S2.3 | `D_row = 3 + π(B) + \|F₁\| + \|F₂\| + 2L_ch`; `R_tot = D_row + 3` | `capsC` `Sec6/PhaseSetupC.lean:364`; `Drow` `Sec6/Phase.lean:206`; `Rtot` `Sec6/Phase.lean:211` | = | §2.1 additions on the list lengths `enumC` returned. |

### Step 3 (PDF pp. 45–46)

| Id | Paper clause | Lean anchor | Tag | Reason |
|---|---|---|---|---|
| S3.0 | `M_cap := ⌈8 R_tot exp(3.1 Λ̂)⌉` | `capsC` `Sec6/PhaseSetupC.lean:364`; `Mcap` `Sec6/Phase.lean:215`; `Mcap_ge` `Sec6/Phase.lean:218` | D(mcap-factor) | `M_cap = R_tot · M_cf ≥ ⌈8 R_tot e^{3.1Λ̂}⌉`. |
| S3.1 | `m = 1, …, M_cap`, stopping once `R_tot` relations are accepted | `step3C` `Sec6/PhaseTrialC.lean:495`; `collectPass` `Sec6/PhaseTrialC.lean:477` | = | `List.range M_cap` (`m = 0, …, M_cap − 1`: a relabelling, C8); a pass with `R ≤ acc.length` does nothing. |
| S3.a1 | Draw `z_m ∼ Unif({1, …, N − 1})` | `drawZC` `Sec6/PhaseTrialC.lean:292` | = | `u ∼ Unif{0, …, N − 2}` capped at `P.Tel`, `z = u + 1`; timeout restarts. |
| S3.a2 | `g* = gcd(z_m, N) > 1`: return `g*` (note `1 < g* < N`) | `trialC` `Sec6/PhaseTrialC.lean:367` | = | `:337`; the extra branch `g* = N` (restart) cannot run for `1 ≤ z ≤ N − 1` (C6). |
| S3.a3 | Store `z_m` in a sealed array not read until Step 5; `w_m := z_m² mod N` | `collectPass` `Sec6/PhaseTrialC.lean:477`; `sqModC` `Sec6/PhaseTrialC.lean:306` | = | Every reject or accept appends `z` (`:444-447`), so `zs[m] = z_m`; `zs` is read only by `yzComp` (Step 5). The indexing `zs.getD (ms.getD i 0) 0` reads `z_{m_i}`: `bridge_scan`, `getD_map_of_prefix` (C8). |
| S3.b1 | Lagrange–Gauss on `L_{w_m}`; shortest nonzero `(x₁, y₁)` with `x₁ > 0` | `lgOutC` `Sec6/LagrangeGaussComp.lean:122`; `lgC` `Sec6/LagrangeGaussComp.lean:114`; `lgOut` `Prop23Lattice.lean:344` | =, D(loop-bounds) | Basis `(N, 0), (w, 1)`, sign flipped if `x₁ < 0` (`out_lgOutC`). The loop length is never reached (`out_lgAuxC`; N1), nor the halts at `w₁ = 0`, `w₂′ = 0` (`lgPassC_basis`, `det2_lgOut_basis`). |
| S3.b2 | `g* = gcd(x₁, N)`, `g*′ = gcd(y₁, N)`, return if in `(1, N)`; check `2 ≤ x₁, y₁ ≤ ⌊½√N⌋`, `g* = g*′ = 1`, else reject | `trialC` `Sec6/PhaseTrialC.lean:367`; `sqrtHalfC` `Sec6/DescentTreeComp.lean:518` | = | `:339-343`, in the paper's order. `s = ⌊√N⌋ div 2 = ⌊½√N⌋`, computed once per phase (`step3C`). |
| S3.b3 | `Factor(x₁)`, `Factor(y₁)`; verify `x₁ = ∏_{A_m} q₀`, `y₁ = ∏_{B_m} q₀`, disjoint `r₀`-sets in `P₀(g₀, g₁)` avoiding `p ∣ c_{1,d}c_{2,d}`, else reject | `trialC` `Sec6/PhaseTrialC.lean:367`; `relCheckC` `Sec6/PhaseTrialC.lean:330`; `RelShape` `Sec6/PhaseTrialC.lean:315`; `rootPrimes` `Sec4/Level0.lean:29`; `Q0` `Params/Defs.lean:105` | =, D(factor-cutoff) | `:344-345`. Products, `q₀ ∤ 3Ng₀g₁`, `q₀ ∤ c_{1,d}c_{2,d}`, exponents 1, `r₀` each, all distinct, `Q₀/2 < q₀ ≤ Q₀` (`ℕ` floor; equivalent for integer `q₀`): exactly `P₀(g₀, g₁)` of `paper.txt:2596`. `Factor` is the truncated one (F-rec). |
| S3.c1 | `DescentTree(q₀)` for each `q₀ ∈ A_m ∪ B_m`; SPLIT: verify and return; FAIL: reject `m` | `treesC` `Sec6/PhaseTrialC.lean:353`; `descentTreeC` `Sec6/DescentTreeComp.lean:874`; `trialC` `Sec6/PhaseTrialC.lean:367` | =, D(value-not-failure) | Trees in the order `A` sorted, then `B` sorted (paper: any order; D(worklist-order) draft), stopping at the first FAIL or SPLIT. A SPLIT whose verification fails is rejected (`:349`); that branch cannot run (`allOut_descentTreeC_split`). |
| S3.c2 | Sign assembly: roots `+1` on `A_m`, `−1` on `B_m`; child `(a, −σ_par)` on side `ι`, `(a, +σ_par)` on `ι′`; `−σ_par` to children on `ι`, `+σ_par` on `ι′` | `sideList` `Sec6/Phase.lean:84`; `algNodeC` `Sec6/DescentTreeComp.lean:844` | = | Nodes store `σ_par` relative to the root (`algNodeC` passes `-σ` to side-`ι` children, `σ` to side-`ι′`; the root's children get `1`); `sideList` multiplies by the root sign `σ₀` and puts the root pair on side 1 only. |
| S3.c3 | Record the lists, the exponents of (6.1) and the parity vector `v_m` | `parityC` `Sec6/PhaseTrialC.lean:238`; `parity` `Sec6/Phase.lean:195`; `cdExponentTerms` `Sec6/PhaseTrialC.lean:199`; `expGTerms` `Sec6/PhaseTrialC.lean:206`; `expU` `Sec6/Phase.lean:101`; `lval` `Sec6/Phase.lean:178`; `charProd` `Sec6/Phase.lean:190` | =, §C, D(step4-recompute) | `v_m` is computed by §2.1 primitives (`docs/costs.md` §C) in `parity`'s coordinate order. The accepted record stores `w_m`, `(A_m, B_m)`, the trees (with every factorization `FactorPos` returned) and `v_m`, but not the exponents: Step 4 recomputes them (`yC`), see S4.4 and N5. Exponents per root: `e_{m,1} −σ₀`, `e_{m,g} +σ₀`, `u_{m,p} −σ₀ v_p(n_rat)`, matching `q₀ ≡ c_{1,d}^{-1} g₁ n_rat^{-1} φ₁(γ₁(a₀))`. |
| S3.e | Fewer than `R_tot` accepted after `M_cap`: restart | `step3C` `Sec6/PhaseTrialC.lean:495` | = | `acc.length < R_tot → .fail`; otherwise exactly `R_tot` records. |

### Steps 4–5 (PDF p. 46)

| Id | Paper clause | Lean anchor | Tag | Reason |
|---|---|---|---|---|
| S4.1 | `𝔽₂` Gaussian elimination on the `D_row × R_tot` matrix; 3 independent null vectors | `gaussC` `Sec6/GaussComp.lean:140`; `redStepC` `Sec6/GaussComp.lean:107`; `gaussKernel` `Sec6/Gauss.lean:84`; `storedV` `Sec6/PhaseC.lean:349`; `step45C` `Sec6/PhaseC.lean:360` | =, D(value-not-failure) | Rows `R_tot − 3 = D_row`, columns the stored `v_m`. `gaussC` runs the elimination of `gaussKernel` with each column reduction two `xorVec` (`docs/costs.md` §D, Gaussian elimination row): value `gaussKernel` (`detB_gaussC`, `gaussKernel_sound`), time `≤ 2C R_tot³`, space `≤ (2C + 9) R_tot² + 2` (`detB_gaussC_of_le`). The `none → restart` branch cannot run since `R_tot = D_row + 3` (`gaussKernel_complete`). |
| S4.2 | `λ ∈ 𝔽₂³ ∖ {0}` in lexicographic order; `x = Σ λ_s x⁽ˢ⁾`; `T_x ≠ ∅` | `lambdas` `Sec6/Phase.lean:233`; `lamPass` `Sec6/PhaseC.lean:96`; `xvecC` `Sec6/GaussComp.lean:280`; `xvec` `Sec6/Step3.lean:877`; `Tset` `Sec6/Step3.lean:882`; `rsOf` `Sec6/Step3.lean:887` | = | `001, 010, …, 111`. `x` by at most three `xorVec` (`xvecC`, value `xvec`, `detB_xvecC`; `docs/costs.md` §C). `T_x ≠ ∅` is a fact (independent vectors), not a test, in both. |
| S4.3 | `Γ̃_{x,ι} = f̃′_ι(θ)² ∏_{T_x} ∏_ν γ_ι(a, b)`; Lemma 5.2 on both; first `λ` where both succeed; restart if none | `sqrtSideC` `Sec6/PhaseC.lean:72`; `pairs` `Sec6/Phase.lean:276`; `sqrtChargeC` `Sec6/Finisher.lean:48`; `formOf` `Sec6/Finisher.lean:65`; `step45C` `Sec6/PhaseC.lean:360` | D(free-formfield-test), D(gamma-space), §C | C7 refuted: Lemma 5.2's input is the pair list; its `Γ̃` includes `f̃′(θ)²` by definition (`paper.txt:3531-3536`; `FormField.Γtil`). Signs are dropped, as in the paper's `Γ̃`. `sqrtChargeC` is the algorithm `prim.sqrtC` (`sqrtChargeC_eq`), whose step 1 `Γ̃(X) mod f̃` is computed from §2.1 primitives (`gamC`, `detB_gamListC`; costs.md §C) and no longer charged. |
| S4.4 | `Ẽ_s = Σ_{T_x} e_{m,s}`, `U_p = Σ_{T_x} u_{m,p}`; `Y = …` | `yC` `Sec6/PhaseC.lean:228`; `sideYC` `Sec6/PhaseC.lean:203`; `primeYC` `Sec6/PhaseC.lean:216`; `gamInvC` `Sec6/PhaseC.lean:196`; `Yval` `Sec6/Phase.lean:247` | §C, D(step4-recompute) | The value is the paper's `Y` (`Yval`). The exponents are recomputed from the stored trees (`primeYC`: `v_p(n_rat)` for every prime `p ≤ B` and every tree of `T_x`), at the time of the §2.1 primitives that do it, `≤ L_N(1/3, 37)` (`tm_yzComp`, `yz_total`), not the `L_N(1/3, 19)` the paper states for the evaluation from recorded exponents (N5, fixed; D(step4-recompute)). |
| S4.5 | Check `gcd(Y, N) = 1` and `Y² ≡ ∏_{T_x} w_m`; restart if either fails | `yzComp` `Sec6/PhaseC.lean:254` | = | `:245-249`; does not try the next `λ` (as the paper). |
| S5 | Unseal; `Z = ∏_{T_x} z_m`; `d* = gcd(Z − Y, N)`; return if in `(1, N)`, else restart | `yzComp` `Sec6/PhaseC.lean:254` | =, §C | `:250-252`; `zs` indexed as in S3.a3. |
| S-ph | One phase = Steps 1–5; "restart" = `none` | `phaseC` `Sec6/PhaseC.lean:404`; `setupC` `Sec6/PhaseSetupC.lean:390`; `step2C` `Sec6/PhaseSetupC.lean:377` | = | `.split d → some d`, `.fail`/`.ok → none` (restart); zero error `phaseC_proper`. |

### Sub-procedures at their interface (plan step 3)

| Id | Sub-procedure | Lean anchor | Tag | Inputs, cap, timeout, law |
|---|---|---|---|---|
| I1 | Lemma 4.3 `G_box` draw | `gboxDraw` `Sec6/GboxDraw.lean:70` | = | `P`; cap `TGbox` proposals, `Tel` per coordinate; timeout `none` → restart; `gboxDraw_some`, `gboxDraw_none_le`. |
| I2 | §2.1 irreducible `h₀` | `Primitives.irredF3` `CostModel.lean:799` | = | `d`, cap `Th0`; timeout → restart; law and support are the primitive's field (item 1A/1B). |
| I3 | Lemma 4.2(2) sampler | `lapSampler` `Sec6/LapSampler.lean:237` | =, D(radius-fixedpoint) | `ctxOf P g h`; LLL-box loop cap `Tel`; timeout → restart; `lapSampler_outProb`, `lapSampler_none_le`. The binary search for each radius and its probes `S̃(a)` are computed by §2.1 primitives (`radiusSearchC`), `S̃` in fixed point (D(radius-fixedpoint)). |
| I4 | Lemma 5.1(3) character sampler | `chDraw` `Sec6/CharSampler.lean:1130` | =, D(cz-cap-counting) | `f̃_ι`; caps `Tout`, `Tcz`, `Tel`; timeout → restart; `chDraw_out`, `chDraw_none_le`. |
| I5 | Proposition 2.3(1) | `lgOutC` `Sec6/LagrangeGaussComp.lean:122` | = | `N`, `w_m`; no cap needed; `out_lgOutC`. |
| I6 | Definition 4.5 | `descentTreeC` `Sec6/DescentTreeComp.lean:874` | = | Line by line in §3. |
| I7 | Lemma 5.2 | `sqrtSideC` `Sec6/PhaseC.lean:72` | D(free-formfield-test), D(gamma-space), §C | Pairs of side `ι`, `N`, `M`; deterministic; `detVal_sqrtC`, `sqrtChargeC_eq`. Step 1 of the algorithm, `Γ̃(X) mod f̃`, is computed from §2.1 primitives (`gamC`, `detB_gamListC`) and is no longer a stated charge (costs.md §C; DEVIATIONS (gamma-space)). |
| I8 | Definition 2.7 parameters | `Params.ofN` `Params/Exists.lean:57` | §B, D(ln-precision), D(fixedpoint-precision) | Record `Params.ofN N` with `Params.ofN_spec`; not audited line by line (D1 = B). |

## 3. `DescentTree(q₀)` (Definition 4.5, PDF pp. 38–39)

| Id | Paper clause | Lean anchor | Tag | Reason |
|---|---|---|---|---|
| T0 | Given `(N, g₀, g₁, f₁, f₂)`, `ParamsValid(N)`, `gcd(c_{1,d}c_{2,d}, N) = 1`, `q₀ ∈ P₀(g₀, g₁)`, `q₀ ∤ c_{1,d}c_{2,d}` | `descentTreeC` `Sec6/DescentTreeComp.lean:874`; `relCheckC` `Sec6/PhaseTrialC.lean:330`; `gateSideC` `Sec6/PhaseSetupC.lean:205` | = | Not checked inside, as in the paper; the callers establish them (S0.1, S1.6, S3.b3). |
| T0.1 | Every internal coordinate or Bernoulli draw capped at `⌈10(L̂₁+1)²⌉` attempts, FAIL on timeout | `boxPropC` `Sec3/Lemma362.lean:159`; `drawB` `Sec6/DescentTreeComp.lean:380`; `Tel` `Sec6/Caps.lean:29` | =, D(descenttree-timeout) | Both draws use `P.Tel`; a timeout is `TrialStep.fail`, so the tree FAILs and `m` is rejected (not a phase restart, see S0.6). `drawB`'s guard `P ≤ Q, 1 ≤ Q` cannot fail for `p_acc ∈ [0, 1]` (`D(value-not-failure)` draft). |
| R1.1 | `r_{q₀}^{rat} := g₀ g₁^{−1} mod q₀`; skewed → FAIL | `descentTreeC` `Sec6/DescentTreeComp.lean:874`; `resC` `Sec6/DescentTreeComp.lean:370`; `nonSkewC` `Sec3/Lemma362.lean:91` | =, §C | `:948-949`; the test (with its reduced basis) is Lagrange–Gauss and the check `‖v₁‖₂² S_skew² ≥ q` by §2.1 arithmetic, at Lemma 3.6(2)'s stated cost (`detB_nonSkewC`). |
| R1.2 | `T_try,0 := ⌈8(L̂₁+1)³⌈E_{q₀}²/(31q₀)⌉/exp(2.75Λ̂)⌉` | `eqTtryC` `Sec6/EqTtryComp.lean:2118`; `Ttry` `Sec6/Descent.lean:137` | D(ttry-window), §B | `κ = 2.75`; window `[T, 2T]`. |
| R1.3 | Repeat up to `T_try,0` trials; none accepts → FAIL | `trialLoopC` `Sec6/DescentTreeComp.lean:275`; `TrialStep.toDOut` `Sec6/DescentTreeComp.lean:104` | = | A skip runs the next trial; FAIL, SPLIT or accept ends the loop. |
| R1.4 | Draw `a₀ ∼ Unif(Λ_{q₀,r} ∩ B_{q₀})`, capped at `⌈10⁴(L̂₁+1)³⌉` proposals; FAIL if exceeded | `boxDrawC` `Sec6/DescentTreeComp.lean:548`; `Tbox` `Sec6/DescentTreeComp.lean:141`; `boxPtC` `Sec3/Lemma362.lean:140`; `boxSetupC` `Sec3/Lemma362.lean:126`; `Comp.capLoop` `Capped.lean:424` | =, §B, §C | Lemma 3.6(2)'s exact rejection sampler from the reduced basis `nonSkewC` returned; `B_q` test `3E ≤ 4a ≤ 4E`, `E ≤ 8b ≤ 2E` (`Params.Bq`); the rest of a proposal by §2.1 arithmetic (`detB_boxPtC`), within the stated per-proposal cost. |
| R1.5 | `gcd(a₀, b₀) = 1` (else skip); `g* = gcd(a₀g₁ − b₀g₀, N)`: SPLIT if proper, skip if `N` | `rootTrialC` `Sec6/DescentTreeComp.lean:645`; `gateC` `Sec6/DescentTreeComp.lean:251` | = | `:732-735`, in order. |
| R1.6 | `n_rat = (a₀g₁ − b₀g₀)/q₀`, `n_alg = f₁(a₀)`, `n′_alg = f₂(a₀)`; all in `ℤ ∩ [1, ⌊½√N⌋]`, else skip | `rootTrialC` `Sec6/DescentTreeComp.lean:645`; `rangeC` `Sec6/DescentTreeComp.lean:628` | = | `:736-739`; "`∈ ℤ`" is the zero remainder of `divC`. |
| R1.7 | `FactorPos(n_rat)`, `FactorPos(n_alg)` | `factorPosC` `Sec6/DescentTreeComp.lean:508` | =, D(factor-cutoff) | `:740`, after the range checks. `m = 1 → []`, else `Factor(m)`. |
| R1.8 | `(y_r, u_r)` tuned to `(n_rat, B)`, `(y_a, u_a)` to `(M a₀^d, Y₂)`; check `y_r, y_a ≥ 2^100`, else skip | `tunedC` `Sec6/DescentTreeComp.lean:590`; `tuned` `Params/Defs.lean:155`; `Y` `Params/Defs.lean:126` | =, §B | `:741-744`; `Y_J = B`, so `tunedC n_rat 1 J` is `(n_rat, B)`. |
| R1.9 | `w̃_{y_r,u_r}(n_rat) > 0` and `v_p(n_rat) ≤ 1` on `P(y_r)`, else skip | `Primitives.wtC` `Sec6/WeightComp.lean:117`; `sqfreeDyC` `Sec6/DescentTreeComp.lean:577` | =, §C | `:745-746`. `wtC` reads the factorization `fr` that `FactorPos(n_rat)` returned (Lemma 3.5(1) computes it from the factorization, §C). |
| R1.10 | `p_acc = w̃_{y_a,u_a}(n_alg)`; exact `Bernoulli(p_acc)`; 1 → accept | `Primitives.wtC` `Sec6/WeightComp.lean:117`; `drawB` `Sec6/DescentTreeComp.lean:380` | = | `:747-751`. |
| R1.11 | Else run `FactorPos(n′_alg)`; record the root relation | `descentTreeC` `Sec6/DescentTreeComp.lean:874`; `TreeOut` `Sec6/DescentTreeComp.lean:125` | =, D(factor-cutoff) | `:954`; `n′_alg` was range-checked at `:739` in the accepted trial. `TreeOut` keeps `a₀`, `n_rat` and the factorizations. |
| R1.12 | Each prime `p₁ ∈ (B, Y₂]` dividing `n_alg`, `p₁ ∤ c_{1,d}`, `v_{p₁}(n_alg)` odd | `kidsC` `Sec6/DescentTreeComp.lean:821`; `childOkC` `Sec6/DescentTreeComp.lean:804` | =, D(worklist-order) | `B < p ≤ y` strict/non-strict as the paper; children in increasing `p` (order free in the paper). |
| R1.13 | `gcd(p₁, N)`: SPLIT / FAIL if `N`; `p₁ ∤ b₀` else FAIL; `AlgNode(1, p₁, a₀b₀^{−1} mod p₁; [(a₀, n_alg, n′_alg)])` | `childGateC` `Sec6/DescentTreeComp.lean:787`; `algNodeC` `Sec6/DescentTreeComp.lean:844` | =, D(loop-bounds) | `:955-956`: side 1, `H = [(a₀, n_alg, n′_alg)]`, relative sign `1`, depth bound `J` (never reached, N1). |
| N0.1 | `AlgNode(ι, q, r_q; H)`, `ι′ = 3 − ι`; `gcd(q, N)`: SPLIT / FAIL if `N` | `algNodeC` `Sec6/DescentTreeComp.lean:844` | = | `:920`. |
| N0.2 | Non-skewed, `q ∤ y*_{t,ι′}` (all `t`), `q ∤ \|b*_{t₁}a*_{t₂} − a*_{t₁}b*_{t₂}\|` (all `t₁ < t₂`); any fails → FAIL | `nonSkewC` `Sec3/Lemma362.lean:91`; `Comp.anyC` `Sec6/DescentTreeComp.lean:206`; `Comp.anyPairC` `Sec6/DescentTreeComp.lean:233`; `crossC` `Sec6/DescentTreeComp.lean:687` | =, §C | `:921-925`, in the paper's order. |
| N0.3 | `q ∈ I_j = (Y_{j+1}, Y_j]` | `bucketC` `Sec6/DescentTreeComp.lean:779`; `InBucket` `Params/Defs.lean:129` | = | First `j` with `Y_{j+1} < q`; `ParamsValid` makes `Y` strictly decreasing to `Y_J = B`, so this is the bucket (`out_bucketC_of_valid`). |
| N0.4 | `T_try(q)` with `κ = 2.00`; repeat up to `T_try(q)` trials | `eqTtryC` `Sec6/EqTtryComp.lean:2118`; `trialLoopC` `Sec6/DescentTreeComp.lean:275` | D(ttry-window), §B | `:927-929`. |
| N1.1 | Draw `a ∼ Unif(Λ_{q,r_q} ∩ B_q)` capped; `gcd(a, b) = 1` else skip; `g* = gcd(ag₁ − bg₀, N)`: SPLIT / skip | `nodeTrialC` `Sec6/DescentTreeComp.lean:738`; `boxDrawC` `Sec6/DescentTreeComp.lean:548` | = | `:818-824`. |
| N1.2 | For each `t < r`: `Δ_t = \|b*_t a − a*_t b\|`; check `1 ≤ Δ_t ≤ ⌊½√N⌋` and `M_wed Δ_t ≥ a*_t E_q` (else skip) before `FactorPos(Δ′_t)` | `ancCheckC` `Sec6/DescentTreeComp.lean:723`; `Comp.allC` `Sec6/DescentTreeComp.lean:185` | D(check-order) | `:805-808`; stops at the first `t` that fails. |
| N1.3 | `Δ′_t = Δ_t / q^{v_q(Δ_t)}`; `FactorPos(Δ′_t)` | `stripC` `Sec6/DescentTreeComp.lean:445`; `factorPosC` `Sec6/DescentTreeComp.lean:508` | =, D(factor-cutoff), D(loop-bounds) | `:809`; `out_stripC` (the pass bound `Δ_t` is never reached); `1 ≤ Δ′_t ≤ Δ_t ≤ ⌊½√N⌋`. |
| N1.4 | From the factorization: `gcd(Δ′_t, y*_{t,1}y*_{t,2}) ≤ E_gcd`; cross-prime product `≤ E_gcd`; `∏ p^{min(v_p, e_{H₀}(p))} ≤ K₀` over `p² ≤ H₀`, `v_p ≥ 2` | `facChecksC` `Sec6/DescentTreeComp.lean:701`; `vcapC` `Sec6/DescentTreeComp.lean:419` | =, D(eh0-repeated-mul) | In the paper's order; `e_{H₀}(p)` by §2.1 `mul` (`eH0C`; the proof of Lemma 2.8, PDF p. 13). |
| N1.5 | `C_ι = f_ι(a)/q`, `C_ι′ = f_ι′(a)` in `ℤ ∩ [1, ⌊½√N⌋]`; `(y_{s,a}, u_{s,a})` tuned to `(M a^d/q, y(j))`, `(M a^d, y(j))`; both `≥ 2^100`, else skip | `nodeTrialC` `Sec6/DescentTreeComp.lean:738`; `tunedC` `Sec6/DescentTreeComp.lean:590`; `ycap` `Params/Defs.lean:132` | =, §B | `:826-832`; `Y_{min(j+2, J)} = y(j)` (Lemma 4.4(1), `paper.txt:2878`). |
| N1.6 | `FactorPos(C_ι)`, `FactorPos(C_ι′)`; `p_acc = w̃(C_ι) w̃(C_ι′)`; Bernoulli; accept | `factorPosC` `Sec6/DescentTreeComp.lean:508`; `Primitives.wtC` `Sec6/WeightComp.lean:117`; `drawB` `Sec6/DescentTreeComp.lean:380` | =, §B, §C, D(factor-cutoff) | `:833-839`; `wtC` reads the factorizations of `C_ι`, `C_ι′`; the product fraction is `pn/pd` (not reduced; same coin). |
| N2.1 | No trial accepts → FAIL; else record `(ι, a)` | `trialLoopC` `Sec6/DescentTreeComp.lean:275`; `NodeOut` `Sec6/DescentTreeComp.lean:113` | = | `:929-931`. |
| N2.2 | If `j ≤ J − 3`: for `s ∈ {ι, ι′}`, primes `p′ ∈ (B, y(j)]` dividing `C_s`, `p′ ∤ c_{s,d}`, `v_{p′}(C_s)` odd: `gcd(p′, N)` SPLIT/FAIL, `p′ ∤ b` else FAIL, recurse on `(s, p′, ab^{−1} mod p′; H ∥ [(a, f₁(a), f₂(a))])` | `algNodeC` `Sec6/DescentTreeComp.lean:844`; `kidsC` `Sec6/DescentTreeComp.lean:821`; `childOkC` `Sec6/DescentTreeComp.lean:804`; `childGateC` `Sec6/DescentTreeComp.lean:787` | =, D(worklist-order) | `:932-939`: `j + 3 ≤ J`; side `ι` (factorization of `C_ι`) then `ι′`, each in increasing `p′`; `H′` entry `(a, f₁(a), f₂(a))` for either `ι`. |
| N2.3 | Propagate FAIL or SPLIT immediately | `Comp.bindDC` `Sec6/DescentTreeComp.lean:292`; `Comp.seqC` `Sec6/DescentTreeComp.lean:319` | = | |
| N2.4 | (no bound in the paper) | `algNodeC` `Sec6/DescentTreeComp.lean:844` | D(loop-bounds) | Out of fuel (`J` levels) → FAIL. Never reached: the bucket index rises by `≥ 2` per level under `ParamsValid`, so more fuel than the depth budget `(J − j(q) + 1)/2` changes nothing (`algNodeC_fuel_succ`, for every `N > N_alg`; `algNodeC_fail` for the failure bound). |

## 4. DEVIATIONS.md back-check

| Entry | Cited by |
|---|---|
| D(check-order) | N1.2 |
| D(lemma441-transfer) | none: a proof-only entry (Lemma 4.4(1)'s moment transfer), not a step of `Factor` |
| D(mcap-factor) | S3.0 |
| D(ln-precision) | S0.1, I8 |
| D(free-formfield-test) | S4.3, I7 |
| D(extra-divcheck) | F2.8, F2.9 |
| D(ttry-window) | R1.2, N0.4 |
| D(factor-cutoff) | F-rec, S3.b3, R1.7, R1.11, N1.3, N1.6 |
| D(value-not-failure) | F2.4, F2.6, F2.9, F3, S0.3, S3.c1, S4.1, T0.1 |
| D(cz-cap-counting) | S2.2, I4 |
| D(worklist-order) | F2.3, F2.8, R1.12, N2.2 |
| D(loop-bounds) | F1.2, F2.1, F2.4, S3.b1, R1.13, N1.3, N2.4 |
| D(descenttree-timeout) | S0.6, T0.1 |
| D(gate-gcd-order) | S1.6 |
| D(step4-recompute) | S3.c3, S4.4 |
| D(radius-fixedpoint) | I3 |
| D(eh0-repeated-mul) | N1.4 |
| D(fixedpoint-precision) | S0.1, I8 |
| D(mul-charge) | none: it is the time charged to the hypothesis field `DetPrimitives.mul`, which every §2.1 arithmetic step of `Factor` reads (`Factor` takes `Primitives` as a hypothesis). The unbalanced charge is at most the balanced one (`mulCost_le_sq`), so it is a stronger hypothesis: no row's value, tag or cost changes, and the steps that need only the balanced bound are charged through `DetPrimitives.mulSq`. |
| D(add-charge) | none: it is the time charged to the hypothesis field `DetPrimitives.add`, which every §2.1 addition and subtraction step of `Factor` reads (`Factor` takes `Primitives` as a hypothesis). The linear charge is at most the quadratic one (`addCost_le_sq`), so it is a stronger hypothesis: no row's value, tag or cost changes, and the steps whose surrounding bound is quadratic are charged through `DetPrimitives.addSq`. |
| D(gamma-space) | S4.3, I7 |
| D(paramB-cost) | F2.7 |
| D(lll-postcondition) | none: it is a postcondition of the hypothesis field `DetPrimitives.lll`, which the lattice set-up of Lemma 4.2(2) reads (`Factor` takes `Primitives` as a hypothesis). The added bound on the reduced basis entries, `|b_{ji}| ≤ n B₀`, is the length bound that comes with LLL reduction and that `Witness.lll` proves, so asking for it is a stronger hypothesis: no row's value, tag or cost changes. It is what lets the `A_adj` step of p. 30 be shown at the stated `O(d³ ln N)` space (`Primitives.detB_aadjC_of_lllV`); the composition of Lemma 4.2(2) still charges that step the same, looser, uniform exponent as before. |

## 5. Findings and where they went

C1 → D(factor-cutoff) (F-rec, S3.b3, R1.7, R1.11, N1.3, N1.6); C2 → D(value-not-failure) (F2.4, F2.6, F2.9, F3, S0.3, S3.c1,
S4.1, T0.1); C4 → D(cz-cap-counting) (S2.2, I4); C5 → D(worklist-order) (F2.3, F2.8, R1.12, N2.2); N1 → D(loop-bounds) (F1.2, F2.1,
F2.4, S3.b1, R1.13, N1.3, N2.4); N2 → D(descenttree-timeout) (S0.6, T0.1); N3 → D(gate-gcd-order) (S1.6); N4 (S0.5): the race's
space is the sum, a cost-accounting fix with no entry; N5 (S3.c3, S4.4): `yzComp` at its
primitives' time, then entry D(step4-recompute). C3, C6, C7, C8: no entry (see S0.4; F2.6, S1.2, S3.a2; S4.3;
S3.1, S3.a3). D(irredf3-draws) is excluded: it is about the witness of the field `Primitives.irredF3`, and
`Factor` reads that field as a hypothesis (S1.2, I2), so no row of `Factor` changes.
