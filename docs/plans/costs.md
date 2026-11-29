# Costs: every charged step, against what the paper says (2026-11-29)

Owner instruction: "Fix. All. Costs. To. What. The. Paper. Says. Cite page and section."
Binding rule (`docs/plans/v0.md` §1): each step is charged exactly the cost the paper states for
it; a §2.1 primitive at its §2.1 cost (PDF pp. 7–8); a step whose cost the paper states, at that
cost (constant `prim.C`); a step the paper builds from sub-steps, as that composition. Nothing the
paper does not charge is charged. Where the paper states no cost, the step is marked
**paper silent** (pages checked) and its charge is left as it was.

Page numbers are PDF pages of `paper.pdf` (they equal the printed page numbers). Quotes were read
from the page images (`pdftoppm -r 100`), checked against `pdftotext -layout`.

`(ln N)^{O(1)}` is read as `C · (lg N)^C` with the one constant `C = prim.C` (as before).

## A. Charges removed (the paper charges none of these)

The paper counts bit operations of its §2.1 primitives (p. 7: "Addition, multiplication, division
with remainder, and extended Euclidean gcd on `n`-bit integers run deterministically in `O(n²)`
bit operations and `O(n)` space") and states costs for named steps; it never charges a
comparison, equality or zero test, negation, loop counter, Boolean connective or normalisation.
Checked pages: 7–8 (§2.1), 24–25 (Lemma 3.6(2)), 28–30 (Lemma 4.2), 32 (Lemma 4.3), 38–39
(Definition 4.5), 41–42 (Lemma 5.1(3)), 44–49 (Definition 6.1, proof of Theorem 1.1), 50
(Proposition 2.3 proof).

| Removed | Where it was | Now |
|---|---|---|
| `leC`, `ltC`, `eqC`, `negC` (comparison / test / negation charged as a §2.1 subtraction) | `CostModel.lean` (section "Comparisons…"), used in every file below | deleted; tests are plain `if`/`decide`, negation is `-x` (free) |
| `loopStep`, `loopStop` (zero test + decrement per pass) | `Capped.lean`; `bitsDraw`, `radiiDraw` (RadiusDraw); `mapC`, `drawVec`, `dotC`, `testC`, `pow2C` (LatticeDraw); `powC`, `hornC` (LapSampler); `iidDraw` (CharTuple); every list loop of FlPolyComp; `allC`, `anyC`, `anyPairC`, `prodC`, `vcapC`, `hornerC`, `trialLoopC`, `seqC`, `bucketC` (DescentTreeComp) | deleted; loops are overwrite loops `Comp.iterate` |
| `capLoop`'s attempt counter (`eqC` per attempt, `subC` per rejection); `capLoop` took `prim` | `Capped.lean` | `Comp.capLoop T prop`: only the proposals are charged |
| Boolean tests restructured so that each bit is "consumed by a branch" | `gboxCheck` (GboxDraw), `isZeroC` (Lagrange–Gauss), `testC` (LatticeDraw) | `gboxCheck` computes both gcds and tests `gcd = 1 ∧ gcd = 1` (as the paper writes the test, p. 32); `isZeroC`, `testC` deleted |
| Normalisation tests (strip trailing zeros, one charged zero test per coefficient) | `flDropC`/`flNormC` (FlPolyComp) | `flNormC l = pure (normV l)` |
| Equality of stored polynomials, one charged test per coefficient | `flEqListC`/`flEqC` (FlPolyComp) | `flEqC a b = pure (decide (a = b))` |
| Exponent halving (`divmod` by 2) and parity test in square-and-multiply; index advance `k + 1` (`add`) in the derivative | `flPowAuxC`, `flScaleC` (FlPolyComp) | uncharged (loop control) |
| Arithmetic done only to feed a comparison (`lo + 1` in `hi ≤ lo + 1`) | `csqrtC` (LatticeDraw) | uncharged with its comparison |
| Zero tests before `divmod` (`2N = 0`, `N = 0`, `b = 0`) and the index test `j = 0` | `rdC`, `entC` (LatticeDraw), `modC` (LapSampler), `divC` (DescentTreeComp) | uncharged |

## B. Steps whose cost the paper states — charged that cost

| Step | File / def | Paper (page, section, sentence) | Charge (time; space) | Change |
|---|---|---|---|---|
| Fair coin | `CostModel.lean` `Comp.coin` | p. 7, Def. 2.1: "independent fair coin flips … at unit cost per bit read" | `1`; `0` | none |
| `add`, `mul`, `divmod`, `xgcd` (and `subC = add a (−b)`) | `CostModel.lean` `Primitives` | p. 7, §2.1: "Addition, multiplication, division with remainder, and extended Euclidean gcd on `n`-bit integers run deterministically in `O(n²)` bit operations and `O(n)` space" | `C·n²`; `C·n` | none |
| `modpow` | `Primitives.modpow` | p. 7, §2.1: "Modular exponentiation `aᵉ mod m` runs in `O((log₂(e+1))(log₂ m)²)` bit operations and `O(log₂ m)` space" | `C·lg e·lg² m`; `C·lg m` | none |
| `lll` | `Primitives.lll` | p. 7, §2.1: "in deterministic `O(n⁶(log₂ B₀)³)` bit operations and `O(n³ log₂ B₀)` space" | as stated | none |
| `aks` | `Primitives.aks` | pp. 7–8, §2.1: "`O((log₂ n)¹¹)` bit operations and `O((log₂ n)⁷)` space" | as stated | none |
| `perfectPower` | `Primitives.perfectPower` | p. 8, §2.1: "This takes total time `O((log₂ n)⁴)` and space `O(log₂ n)`" | as stated | none |
| `uniform`, `bernoulli` (capped) | `Primitives.uniform/bernoulli` | p. 8, §2.1: "taking expected time `O(log₂(K+1))` and deterministic space `O(log₂(K+1))`"; "Capping at `T` attempts fails with probability `< 2⁻ᵀ`" | as stated | none |
| `irredF3` (capped) | `Primitives.irredF3` | p. 8, §2.1: "each proposal succeeds with probability `≥ 1/(2d)`, taking expected `O(d⁵)` bit operations and deterministic `O(d²)` space" | as stated | none |
| Capped rejection loop | `Capped.lean` `Comp.capLoop` | p. 8, §2.1: "Capping at `T` attempts …"; p. 45, Def. 6.1: "capping every elementary uniform-integer draw at `⌈10(L̂₁+1)²⌉` attempts" — only attempts are charged | sum of the proposals' charges | counter charge removed |
| Every loop (state overwritten) | `Capped.lean` `Comp.iterate` | p. 8, §2.1: "by overwriting `u`"; p. 45, Def. 6.1: "Each iteration of the outer-phase loop overwrites its phase workspace"; p. 50: "each step takes … `O(ln B₀)` space, giving … space `O(ln B₀)`" | time: sum of the passes; space: max over the passes of (bits of the state read + the pass's space) | loops were recursion inside `bind`, whose space summed the held values of all passes. Converted: `capLoop` (`capPass`), Lagrange–Gauss (`lgPassC`); RadiusDraw `bitsDraw` (`bitPass`), `radiiDraw` (`radiusPass`); LatticeDraw `mapC` (`mapPass`), `drawVec` (`vecPass`), `dotC`, `pow2C`, `csqrtC`; LapSampler `powC`, `hornC`; CharTuple `iidDraw` (`iidPass`); FlPolyComp `flMapC`, `flZipC`, `flMulRawC`, `flDivAuxC`, `flGcdAuxC`, `flPowAuxC`, `flScaleC`, `flProdLinC`. DescentTreeComp `allC` (`allPass`), `anyC` (`anyPass`), `anyPairC` (`anyPairPass`, over the positions `t₁`), `trialLoopC` (`trialPass`), `seqC` (`seqPass`; `kidsC` through it), `prodC` (`prodPass`), `vcapC` (`vcapPass`), `stripC` (`stripPass`), `hornerC` (`hornerPass`), `bucketC` (`bucketPass`); a loop that stops early keeps its final state through the remaining passes at no cost. Not a loop: the node recursion `algNodeC` (Def. 4.5(2), p. 39: "call `AlgNode` recursively on `(s, p′, ab⁻¹ mod p′; …)`. Propagate any `FAIL` or `SPLIT` immediately"); pp. 38–40, 45, 48–49 say nothing of a node overwriting its children's workspace, so it stays a recursion |
| One Lagrange–Gauss step | `Sec6/LagrangeGaussComp.lean` `lgStepC`, `lgAuxC`, `lgC`, `lgOutC` | p. 50, proof of Prop. 2.3(1): "All vectors remain bounded in norm by `B₀`, so each step takes `O((ln B₀)²)` bit operations and `O(ln B₀)` space" | per step `C·(lg B₀)²`; `C·lg B₀` (`B₀ = lgB0 w₁ w₂ ≥ 2`, p. 9) | was a loop of `mul`/`add`/`divmod` plus charged tests |
| Binary search for one radius | `Sec6/RadiusDraw.lean` `radiusDraw` | p. 30, proof of Lemma 4.2(2): "by binary search in `⌈log₂ W⌉` steps (time `(ln N)^{O(1)}`, space `O(P)`)" | `C·(lg N)^C`; `C·P` | none |
| `4P` fair bits | `Comp.bitsDraw` | p. 30: "Draw `U ∈ 2^{−4P}ℤ ∩ [0,1)` from `4P` fair bits" (Def. 2.1 unit cost) | `4P`; `0` | counter removed |
| `A_adj` | `Sec6/LatticeDraw.lean` `aadjC` | p. 30: "compute `A_adj := N B_lat⁻¹` … by exact Gaussian elimination in deterministic `(ln N)^{O(1)}` time and `O(d³ ln N)` space" | `C·(lg N)^C`; `C·d³·lg N` | none |
| LLL on the standard basis | `lllC` | p. 30: "apply deterministic (3/4)-LLL reduction (Section 2.1)" | §2.1 `lll` | none |
| Coordinate draws `x ∼ Unif(ℤ^{d+1} ∩ B_R⁺)` | `drawVec` | p. 30 and p. 29: "each coordinate uniform draw at `⌈10(L̂₁+1)²⌉` attempts" | §2.1 `uniform` | counter removed |
| `G_box` coordinate draws | `Sec6/GboxDraw.lean` `gboxProp` | p. 32 (Lemma 4.3): "sampled by rejection from `(ℤ ∩ [G, 2G])²`"; p. 45 cap | §2.1 `uniform` | none |
| Non-skewness test and reduced basis | `Sec6/DescentTreeComp.lean` `nonSkewC` | p. 24, Lemma 3.6(2): "A deterministic algorithm tests non-skewness in `O((ln N)³)` time and `O(ln N)` space"; p. 25 (proof): "Apply Proposition 2.3(1) to the basis `(q, 0), (r_q, 1)` … to obtain a reduced basis `(v₁, v₂)` in deterministic `O((ln N)³)` time and `O(ln N)` space, and test non-skewness" | one charge `C·(lg N)³`; `C·lg N`, returning the test and the basis | the sampler set-up's second Lagrange–Gauss run is removed (the paper reuses `(v₁, v₂)`); citation corrected from "p. 21" to pp. 24–25 |
| One box proposal | `boxPropC`, `boxPtC` | p. 24, Lemma 3.6(2): "an exact rejection sampler draws from `Unif(Λ_{q,r_q} ∩ B_q)` with per-proposal acceptance probability `≥ 1/825`, taking `O((ln N)²)` time and deterministic `O(ln N)` space per proposal" | the two coordinate draws (§2.1 `uniform`, they read coins) + one charge `C·(lg N)²`; `C·lg N` for the rest of the proposal | was `mul`/`add`/`subC` plus four charged comparisons |
| `E_q`, `T_try` window, `e_{H₀}(p)`, `(y*, u₀)` | `eqTtryC`, `tunedC`, `polyLogC` | p. 12, Lemma 2.8: "all algorithmic quantities in Definition 2.7 (evaluating `E_q`, `e_{H₀}(p)`, and `(y*(X*, Y_k), u₀(X*, Y_k))` on demand, …) are deterministically computable in `(ln N)^{O(1)}` bit operations and `(ln N)^{O(1)}` space" | `C·(lg N)^C`; same | none |
| `w̃_{y,u}(n)` | `wtC` | p. 18, Lemma 3.5(1): "the exact reduced fraction `w̃_{y₁,u₀}(n)` is deterministically computable in `(ln N)^{O(1)}` bit operations and `(ln N)^{O(1)}` space" | `C·(lg N)^C`; same | none |
| Bernoulli(`p_acc`) coin | `drawB` | p. 39, Def. 4.5: "flip an exact Bernoulli(`p_acc`) coin"; p. 8 §2.1 | §2.1 `bernoulli` | none |
| Lemma 5.2 | `Sec6/Finisher.lean` `lemma52Comp` | p. 43, Lemma 5.2: "There is a deterministic algorithm running in `O(d³ B_bit²)` bit operations and `O(d² B_bit)` space" | as stated | none |
| Enumeration of the primes `p ≤ B` and of `F₁(B)`, `F₂(B)` (Def. 6.1 Step 2) | `Sec6/PhaseSetupC.lean` `enumC` | p. 48, proof of Thm 1.1 Step 4: "enumerating `F_ι(B)` uses `O(dB²(ln N)²)`"; p. 47 Step 2: "Step 2 uses `O(dB ln N) + L_N(1/3, 4)` space" (the `L_N(1/3,4)` is the character sampler's) | one charge `C d B² (lg N)²`; `C d B lg N` (the primes are enumerated within it) | new |
| `F₂` Gaussian elimination (Def. 6.1 Step 4) | `Sec6/PhaseC.lean` `gaussC` | p. 49: "Gaussian elimination takes `O(R_tot³)`"; p. 47: "Step 4 performs Gaussian elimination in `O(R_tot²)` … space" | `C R_tot³`; `C R_tot²` | new |
| Lemma 5.2 invocations of Step 4 (2 per `λ`, at most 14) | `Sec6/PhaseC.lean` `sqrtSideC` | p. 49: "at most 14 invocations of Lemma 5.2"; Lemma 5.2's own cost (p. 43) | `lemma52Comp` each | new |
| `Y`, its two checks, `Z`, `gcd(Z − Y, N)` (Def. 6.1 Steps 4–5) | `Sec6/PhaseC.lean` `yzC` | p. 49: "evaluating `Y, Z, gcd(Z − Y, N)` takes `≤ L_N(1/3, 19)`" | `⌈L_N(1/3, 19)⌉` time; the paper states no space for it: the same number is charged as space (**reported**) | new |

## C. Paper silent — charge left as it was (§2.1 arithmetic at §2.1 cost unless noted)

| Step | File / def | Pages checked | Current charge |
|---|---|---|---|
| `ζ̂` ("truncating `∑(−α_Lap)ⁱ/i!` in precision `2P`") | RadiusDraw `zetaComp` | 29–30 | `C·(lg N)^C` time and space (the lemma's total, p. 29) |
| `S̃(a)` table | RadiusDraw `sTil` (inside `radiusDraw`) | 30 | none of its own (evaluated within the binary-search charge) |
| Basis entries `−m_Nⁱ mod N` | LatticeDraw `entC` | 30 | `modpow`, `add` |
| `η_{d+1} = ⌈(d+1)2^{(d+2)/2}G⌉` | LatticeDraw `etaC`, `pow2C`, `csqrtC` | 30 | `add`, `mul`, `divmod` |
| `B_R⁺` bounds `Rᵢ + η`, `2(Rᵢ+η)+1` | LatticeDraw `latBounds` | 30 | `add`, `mul` |
| `y = A_adj(x − c̃₀)`, `k`, `c̃ = c̃₀ + B_lat k` | LatticeDraw `detC`, `dotC`, `rdC` | 30 | `add`, `mul`, `divmod` |
| `m_N`, `r_N` | LapSampler `mNC`, `rNC`, `modC`, `powC`, `hornC`, `f0C` | 28 | `xgcd`, `mul`, `add`, `divmod` |
| `g_i = G + u_i`; test `gcd(g₀,g₁) = gcd(g₀g₁,3N) = 1` | GboxDraw `gboxPair`, `gboxCheck` | 32, 45 | `add`; `xgcd`, `mul` |
| All `𝔽_ℓ[X]` arithmetic (reduction, sum, difference, product, division, gcd, power, derivative, `∏(X − s)`) | FlPolyComp | 41–42 | `add`, `mul`, `divmod`, `xgcd` on coefficients |
| `T_try(q)` (evaluated with `E_q`) | DescentTreeComp `eqTtryC` | 38 | `C·(lg N)^C` (Lemma 2.8's cost, as for `E_q`) |
| `K_i = ⌊2E_q/‖v_i‖⌋` | DescentTreeComp `kC` | 25 | `mul`, `add`, `divmod`, square-root search |
| `⌊½√N⌋` | DescentTreeComp `sqrtHalfC`, `fsqrtC` | 38 | `mul`, `add`, `divmod`, `subC` |
| `f_ι(a, b)` | DescentTreeComp `fC`, `hornerC` | 38–39 | `mul`, `add` |
| `r_q = a b⁻¹ mod q`, gcds, divisibility, `Δ` products, `v_p` | DescentTreeComp `resC`, `gcdC`, `divC`, `dvdC`, `crossC`, `prodC`, `vcapC`, `stripC`, `powC` | 38–39 | `xgcd`, `mul`, `add`, `subC`, `divmod` |
| `L_ch` i.i.d. draws | CharTuple `iidDraw` | 41, 45 | none of its own (the draws' charges) |
| `g₁^{d−1} f̃′_ι(c_{ι,d} m_N)` (Def. 6.1 Step 1 gate value) | `Sec6/PhaseSetupC.lean` `gateSideC` | 45, 47–48 | `C (lg N)^C` (`polyLogC`): charged at Step 1's stated total, p. 48 "Step 1 uses `(ln N)^{O(1)}` bit operations", p. 47 "Step 1 uses `(ln N)^{O(1)}` space" (**reported**: the paper states this cost for the whole of Step 1, not for the value alone); `g*`, `g*′` by `xgcd` |
| `D_row`, `R_tot`, `M_cap = R_tot M_cf` | `Sec6/PhaseSetupC.lean` `capsC` | 45 | `add`, `mul` |
| `z_m = u + 1`, `w_m = z_m² mod N`, `gcd(z_m, N)`, `gcd(x₁, N)`, `gcd(y₁, N)` (Step 3(a)–(b)) | `Sec6/PhaseTrialC.lean` `drawZC`, `sqModC`, `trialC` | 45 | `add`; `mul`, `divmod`; `xgcd` |
| `⌊½√N⌋` (once per phase) | `Sec6/PhaseTrialC.lean` `step3C` (`sqrtHalfC`) | 45 | as in DescentTreeComp |
| Step 3(b) verification `x₁ = ∏ q₀`, `y₁ = ∏ q₀`, `q₀ ∤ 3Ng₀g₁`, `q₀ ∤ c_{1,d}c_{2,d}` | `Sec6/PhaseTrialC.lean` `relCheckC` | 45 | `mul` (`prodC`), `mul`, `divmod` (`dvdC`); counts, disjointness and range tests uncharged |
| Verification of a descent's `SPLIT(g*)` | `Sec6/PhaseTrialC.lean` `trialC` | 45 | `divmod` (`dvdC`) |
| Parity vector `v_m` (Step 3(c)) | `Sec6/PhaseTrialC.lean` `parityC` | 46, 48–49 | exponents: `add` (`sumC`); `v_p(n_rat)`: `divmod` (`vcapC`); `l_{𝔭,A_ι}(γ_ι(a,b))` via Lemma 5.1(1): `f_ι(a,b)` (Horner `fC`), `p ∣ f_ι(a,b)` (`dvdC`), `c_d a b⁻¹ mod p` (`mul`, `resC`), `v_p` (`vcapC`); characters: Legendre symbol `((c_d a − b s)/ℓ)` by Euler's criterion (`mul`, `add`, `divmod`, `modpow`); sign assembly and the product of signs uncharged |
| `ℓ = (⌊x_ch/2⌋ + 1) + v` from the drawn `v` (`⌊x_ch/2⌋ + 1` taken as a parameter) | CharSampler `chBody` | 42 | one `add` |
| `ℓ ∤ 2N` | CharSampler `chPrime` | 42 | `mul` (`2N`), `divmod` (remainder test uncharged) |
| `gcd(f̃, f̃′) = 1` in `𝔽_ℓ[X]` | CharSampler `chPrime` | 42 | the `𝔽_ℓ[X]` row (`flRedC`, `flDerivC`, `flGcdC`); the test `= 1` uncharged |
| `g = gcd(X^ℓ − X, f̃)`, computed as `gcd(f̃, (X^ℓ mod f̃) − X)` | CharSampler `chPrime` | 42 | the `𝔽_ℓ[X]` row (`flPowModC`, `flSubC`, `flGcdC`) |
| `m = (ℓ − 1)/2` | CharSampler `chPrime` | 42 | `subC`, `divmod` |
| One Cantor–Zassenhaus split `gcd((X + u)^m mod g₁ − 1, g₁)`, `g₁/h` | CharSampler `czSplitC` | 42 | the `𝔽_ℓ[X]` row (`flPowModC`, `flSubC`, `flGcdC`, `flDivModC`); the draw `u` is the §2.1 capped `uniform` (§B); the properness test `0 < deg h < deg g₁` uncharged |
| Roots `s = −a mod ℓ` of the linear factors `X + a` | CharSampler `czFinishC` | 42 | `negModC` (one `divmod`) per root |
| Sorting `s₁ < ⋯ < s_r` | CharSampler `czFinishC` | 42 | uncharged (comparisons) |
| "verified zero-error by multiplication": `∏(X − s_m) = g` | CharSampler `czFinishC` | 42 | the `𝔽_ℓ[X]` row (`flProdLinC`); the equality test `flEqC` uncharged |
| Output `(ℓ, s_k)` if `k ≤ r_ℓ` | CharSampler `chPrime` | 42 | uncharged (comparison, list read) |

## D. Derived classes (owner, 2026-11-29: confirm each derivation the paper gives)

| Routine | Derived class (paper, page) | Proved by |
|---|---|---|
| Lagrange–Gauss, time | `O((ln B₀)³)`: "every non-final swap shrinks `‖w₂′‖₂² ≤ ⅓‖w₁‖₂²`, capping the iteration count at `2 + log₃(B₀²)` … each step takes `O((ln B₀)²)` bit operations …, giving total time `O((ln B₀)³)`" (p. 50) | `lg_shrink` (the shrink argument), `Primitives.time_lgAuxC_le` (at most `2 + log₃ M` steps × `C (lg B₀)²`), `Primitives.time_lgC_le`, `Primitives.time_lgOutC_le`: time `≤ 4C · (lg B₀)³` on every coin sequence (Sec6/LagrangeGaussComp.lean) |
| Lagrange–Gauss, space | `O(ln B₀)`: "All vectors remain bounded in norm by `B₀`, so each step takes `O((ln B₀)²)` bit operations and `O(ln B₀)` space, giving total time `O((ln B₀)³)` and space `O(ln B₀)`" (p. 50) | the loop is the overwrite loop `Comp.iterate` (`lgPassC`); `nsq_sizeReduce_le` ("all vectors remain bounded"), `bits_le_of_nsq_le`, `Primitives.space_lgPassC_le`, `Primitives.space_lgAuxC_le`, `Primitives.space_lgC_le`, `Primitives.space_lgOutC_le`: space `≤ (C + 13) · lg B₀` on every coin sequence (Sec6/LagrangeGaussComp.lean) |
| Lemma 4.2(2) sampler | expected time and deterministic space `(ln N)^{O(1)}`; capped: deterministic `(ln N)^{O(1)}` time (p. 29), from the step costs of p. 30 | `PolyCtx.expTime_lapSampler_le` (expected time `≤ 2^20 (C+1)³ (lg N)^(C+14)`), `PolyCtx.space_lapSampler_le` (space `≤ 2^20 (C+1)² (lg N)^(C+8)` on every coin sequence), for `Spec`, `LargeN`, `C.Hyp`, `RadiusParams` (Sec6/LapSamplerCost.lean). The exponent carries `C` because `ζ̂`, the binary search and `A_adj` are charged `C (lg N)^C`. The capped deterministic-time claim is **not proved**: the §2.1 uniform primitive is given expected time only |
| Non-skewness test (Lemma 3.6(2)) | "Apply Proposition 2.3(1) to the basis `(q, 0), (r_q, 1)` … to obtain a reduced basis `(v₁, v₂)` in deterministic `O((ln N)³)` time and `O(ln N)` space" (p. 25) | `lgB0_basis_le`, `lg_lgB0_basis_le`, `Primitives.time_lgC_basis_le` (`≤ 32 C (lg N)³`), `Primitives.space_lgC_basis_le` (`≤ 2(C + 13) lg N`), for `r < q ≤ N` (Sec6/LagrangeGaussComp.lean). The algorithm itself charges the stated cost in one step (`nonSkewC`, §B) |
| Box proposal (Lemma 3.6(2)) | "taking `O((ln N)²)` time and deterministic `O(ln N)` space per proposal" (p. 24) | `DescCtx.expTime_boxPropC_le` (expected `≤ 3 C (lg N)²`: the two §2.1 uniform draws plus `boxPtC`'s stated charge), `DescCtx.space_boxPropC_le` (`≤ 3 C lg N` on every coin sequence), for `2K_i + 1 ≤ N` (Sec6/BoxCost.lean). The paper states no total for the capped box draw; none is proved |
| `𝔽_ℓ[X]` routines (p. 42) | none: p. 42 states a class only for the whole character sampler of Lemma 5.1(3) ("total expected time `≤ L_N(1/3, 7)`", "deterministic workspace `≤ L_N(1/3, 4)`"), not for any `𝔽_ℓ[X]` routine (paper silent, §C) | used only for the Lemma 5.1(3) count: on every coin sequence, for lists of length `≤ n` with entries in `𝔽_ℓ`, one §2.1 call on `≤ κ = 2C lg ℓ` bits costing `U = Cκ²`, `W = Cκ` (Sec6/FlPolyCost.lean, `Comp.Bnd`): `bnd_flSubC` `3nU`, `bnd_flMulC` `n(6n+2)U`, `bnd_flDivModC`/`bnd_flRemC` `9n²U`, `bnd_flGcdC` `22n³U`, `bnd_flPowModC` `106n² lg(e) U` (value `Bᵉ mod G`, shorter than `G`), `bnd_flDerivC` `2nU`, `bnd_flRedC` `n C A²`, `bnd_flProdLinC` `k·9(2k+2)²U`; every one in space `O(n) W` (overwrite loops, `Comp.bnd_iterate`) |
| Lemma 4.3 draw / Step 1 | "Step 1 uses `(ln N)^{O(1)}` bit operations" (p. 48), for the `G_box` draw "capped at `⌈10³(L̂₁+1)²⌉` proposals" (p. 45), proposals "by rejection from `(ℤ∩[G, 2G])²`" (p. 32) | `Params.expTime_gboxProp_le` (one proposal: two §2.1 uniform draws, two `add`, the test: expected `≤ 11 C (lg N)²`), `Params.TGbox_le` (`T_G ≤ 10⁴ (lg N)²`), `Comp.expTime_capLoop_le`, **`Params.expTime_gboxDraw_le`**: expected time `≤ 110000 C (lg N)⁴` for `Spec`, `LargeN` (Sec6/GboxDraw.lean). Only the `G_box` part of Step 1; the rest of Step 1 (irreducible `h₀`, the two Lemma 4.2(2) draws, the gcds) is not yet composed |
| Lemma 5.1(3) | "expected bit operations `≤ L_N(1/3, 7)` and deterministic space `≤ L_N(1/3, 4)`" (p. 41), from "AKS (Section 2.1) in `O((log₂ x_ch)¹¹) ≤ L_N(1/3, 6.0)` time and `O((log₂ x_ch)⁷) ≤ L_N(1/3, 3.8)` space", "Each sample therefore needs expected `O(d ln x_ch) ≤ L_N(1/3, 0.6)` proposals, giving total expected time `≤ L_N(1/3, 7)`", "using deterministic workspace `≤ L_N(1/3, 4)`" (p. 42) | **`lemma_5_1_3_cost`** (Sec6/CharCostL.lean), for `ClassicalInputs`, every `Primitives` and every large `N` (`EvParams`), `CertHyp P F`: (1) one proposal `chProp` has expected time `≤ L_N(1/3, 6)` and space `≤ L_N(1/3, 3.8)` on every coin sequence (`ebnd_chProp`, Sec6/CharCost.lean: `≤ C Λ¹¹ + (n+7) C Λ² + (T_cz+1)(C Λ + 330 n³ Λ C(2CΛ)²)` time, `≤ C Λ⁷ + 14 C Λ + 160 n C(2CΛ)` space, `Λ` = bits of every integer handled, `Λ ≤ 2(K_ch+1)` for large `N` (`x_ch = 2^{K_ch}`); AKS dominates; `𝔽_ℓ[X]` steps, `ebnd_chPrime`; Cantor–Zassenhaus, `ebnd_czRootsC`); (2) the expected number of proposals `∑_{k<T_out} rᵏ ≤ 16 d ln x_ch ≤ L_N(1/3, 0.6)` (`Comp.expTime_capLoop_props`: `E[capLoop] ≤ E[proposal] · ∑ rᵏ`, not the cap; `chDraw_props_le`, Sec6/CharDrawCost.lean); (3) the `L_ch` i.i.d. capped draws `Comp.iidDraw (chDraw P f̃) L_ch` for one `ι` have expected time `≤ L_N(1/3, 7)/2`, so `ι ∈ {1, 2}` together `≤ L_N(1/3, 7)` (`2 L_ch ≤ L_N(1/3, 0.4)`; `time_final`) and space `≤ L_N(1/3, 4)` on every coin sequence (`Comp.ebnd_iidDraw`, `ebnd_chDraw`). The paper's `O(·)` constants are explicit (`C³` times polylogarithms of `N`), absorbed by the margins `6 − 88/15 = 2/15`, `3.8 − 56/15 = 1/15`, `0.6 − 8/15 = 1/15` for large `N`. Law, timeout `≤ L_N(1/3, −1)` and Step 2's `98/100`: `chDraw_some_le`, `chDraw_mass` (Sec6/CharLaw.lean), `chDraw_timeout_le`, `step2_char_ge` (Sec6/CharStep2.lean) |
| Step 4 | "Gaussian elimination takes `O(R_tot³)`", "at most 14 invocations of Lemma 5.2" (p. 49) | not yet (Gaussian elimination is not yet a `Comp`) |
| DescentTree per node, trial count | "running at most `T_try ≤ L_N(1/3, 2.05)` trials per node" (p. 49, Step 4 of the proof of Theorem 1.1); the paper gives no arithmetic for it, which is filled in from `T_try(q) = ⌈8(L̂₁+1)³⌈E_q²/(31q)⌉/exp(κ Λ̂_{1/3})⌉` (Def. 4.5, p. 38), the window `T_try ≤ 2 T_try,lo` and `E_q = 8⌈(1/8)√q exp(2Λ̂_{1/3})⌉` (Def. 2.7(4)): `E_q ≤ 10√q e^{2Λ̂}`, `⌈E_q²/(31q)⌉ ≤ 5e^{4Λ̂}`, `T_try ≤ 82(L̂₁+1)³e^{2Λ̂} ≤ 656e²(ln N)³e^{2Λ_{1/3}} ≤ L_N(1/3, 2.05)` | **`Params.Ttry_le_L13`**: `T_try(q, κ) ≤ L_N(1/3, 2.05)` for `q ∈ (B, Q₀]`, `κ ∈ {2.00, 2.75}`, `Spec`, `LargeN` (Sec6/CapNumeric.lean) |
| DescentTree per node / per tree, time | p. 49, Step 4: "each visiting at most `exp((ln ln N)²)` nodes (Lemma 4.6(1)), running at most `T_try ≤ L_N(1/3, 2.05)` trials per node, and calling `Factor` on at most `r + 3 ≤ ln ln N` integers in `[2, N^{1/10}]` per trial. By the induction hypothesis …, each call costs at most `C_time L_N(1/3, 48.30)`" | not yet: the class is derived from `Factor`'s expected time (the strong induction of Step 4, not yet a `Comp` statement) and Lemma 4.6(1) for the capped tree (proved only for the old program layer, `Sec6/Machine.lean`); the per-trial cost outside `Factor` is paper silent (inside the `+ 0.1`) |
