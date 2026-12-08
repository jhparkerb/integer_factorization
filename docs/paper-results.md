# The paper's numbered results in the proof of Theorem 1.1

The owner's rule: every numbered result of the paper that the proof of Theorem 1.1 uses appears in
Lean in the paper's form (its hypotheses, distribution, constants and quantifiers), and the proof
of `Theorem_1_1` goes through it as the paper's proof does. Where the algorithm draws differently
from the lemma's setting, the paper's own reduction is formalized too.

One row per result, and per numbered part where the parts are used separately. Columns:

- **Use**: where the paper's argument uses the result (`paper.txt` lines).
- **Paper form in Lean**: the declaration whose statement is the paper's, or MISSING; any
  difference from the paper is stated.
- **Path**: ON if the declaration is reachable from `Theorem_1_1` through the constants that types
  and values use (the cone of `scripts/Audit.lean` and `scripts/Unused.lean`), off if not.
- **Variant used / status**: what the proof uses where it does not go through the paper-form
  statement, and whether the row is open.

Paths are under `IntegerFactorization/`. The paper is `paper.pdf` (search: `paper.txt`).

## Summary

45 rows. All 45 are in the paper's form and on the path, the paper's use matched: the 23 that already
were; the 4 restored after the dead-code removal (Lemma 5.3, Lemma 2.8(1), Lemma 2.8(3), Lemma
3.6(4)) and the 2 restated before this pass (Lemma 4.3, Proposition 2.4); 11 closed in this
pass (Proposition 2.2(1), 2.3(1), 2.5(1), 2.5(2), the Brun–Titchmarsh half of 2.6(1), 2.6(5)(i);
Lemma 3.5(1), 3.5(3), 5.1(1), 5.1(2), 5.1(3)), with the remaining uses of Lemma 2.8(1) and 2.8(3)
rerouted; Proposition 2.6(5)(ii) (general Chebotarev), closed after that pass; Lemma 4.6(1),
stated after that pass (its uses go through the more general `descentTreeC_visits_factorRange`, as
its row records); Lemma 5.2, closed by the fix of the defect under "Bug fixes"; Lemma 4.2(2),
closed after that pass; and Lemma 3.6(2), closed after that pass (its programs moved before the
proofs of Lemma 3.6(4) and 4.3, Sec3/Lemma362.lean). None is open. The defects found on the way
are recorded under "Bug fixes".

The other declarations with a paper number that dead-code removal deleted are named here without
code quotes, since they no longer exist:
lemma_4_6_2 and its six lemma_4_6_2_* steps were about the deleted exact-draw tree (the proof uses
Lemma 4.6(2) for Definition 4.5's capped tree, `lemma_4_6_2C_palg`); the deleted lemma_4_2_2 stated
part of Lemma 4.2(2) (law, timeout and total variation, without costs or tails), and the name now
belongs to the full statement (Sec6/Lemma422.lean); prop22_LLL was the LLL
clause of Proposition 2.2(1) alone; lemma_5_2_bound, lemma_4_4_2_Z0_ne and meas_lemma52Comp were
proof steps.

## Section 2

| Result | Use (`paper.txt`) | Paper form in Lean | Path | Variant used / status |
|---|---|---|---|---|
| Prop. 2.2(1) | L4.2(2) proof 2424; L4.2(3)(b) proof 2530-2534 | `prop_2_2_1` (Prop22Box.lean): `[ℤⁿ : Λₙ] = N` (the index of `lambdaSub`), the dual bound, and for every `(3/4)`-LLL-reduced basis `|det| = N`, `‖b_j‖₂ ≤ 2^{(n+3)/2} G`, `Vol(P_n) = N`, `sup ‖z‖_∞ ≤ n 2^{(n+1)/2} G`. Hypotheses weaker than the paper's (`N, G ≥ 1`, any `m` with `g₁ m ≡ g₀`, no `gcd(g₁, N) = 1`). | ON | The sampler (`LatticeDraw.lean`), `short_rep` (Sec4/Laplace.lean) and Prop. 2.2(2)'s proof use it. At 2530-2534 the paper applies the dual bound to `q₁ y` and repeats the LLL induction; `sub_basis` (Sec4/FiberLattice.lean) takes the dual bound from `prop_2_2_1` and runs the induction (`lll_tile_sup_le_of_scaled_lambda_sub`). |
| Prop. 2.2(2) | L4.2(2) proof 2435 | `prop22_box` (Prop22Box.lean) | ON | Used through `Params.boxCoset_card_bounds_of_width_ge` (a corollary with `W_min` replaced by a lower bound). |
| Prop. 2.3(1) | L3.6 proofs 2041, 2058, 2130; Def. 6.1 Step 3(b) 3732 | `prop_2_3_1` (Sec6/LagrangeGaussComp.lean): `lagrangeGauss` returns a reduced basis of `Λ`; for every `Primitives`, `Primitives.lgC` returns it on every coin sequence in time `≤ 752C lg(B₀+1)³ + 12C lg(B₀+1)²` and space `≤ (4C+50) lg(B₀+1)`, each step by §2.1 arithmetic (`Primitives.detB_lgStepC`); every reduced basis has the quadratic-form bound, `‖v₁‖₂ = λ₁`, `‖v₂‖₂ = λ₂` and `det ≤ ‖v₁‖₂‖v₂‖₂ ≤ (2/√3) det`. | ON | Prop. 2.3(2)'s proof (`lgOut_eq`, Prop23.lean); Lemma 3.6(2)'s proof (`exists_redBasis`, `RedBasis.nsq_v₂_le`, Sec3/LatticeBox.lean; `redBasis_lg`, `coord_sq_le`, Sec3/Lemma362.lean); Step 3(b)'s value (`lgOut_inLz`, Sec6/Step3.lean) and cost (`time_lgOutC_le`, `space_lgOutC_le`, then `bnd_lgOutC`). The non-skewness test runs it (`DescCtx.detB_nonSkewC`, row Lemma 3.6(2)). |
| Prop. 2.3(2) | Thm 1.1 Step 3, 3899-3910 | `splitEvent_prob_ge` (Prop23.lean). Hypotheses weaker than the paper's; the bound is the paper's (`|Q_N| 2^{ω(N)} = φ(N)`). | ON | Used as the paper does (`s = 1`, `Q = Q_good`). |
| Prop. 2.4 | L4.4 proof 2991; L4.3, L4.4(2) | `prop_2_4` (Prop24.lean); the clause `R_n ≤ (n+1)W₀Cⁿ` is added (`Rn_le_succ_mul_pow`). The expectation over `w ∼ Unif` is written as the average over the box. | ON | Used through `box_window`. |
| Prop. 2.5(1) | L5.1 proofs 3448-3450; §4.5 3116 | `prop_2_5_1` (Alg/Lengths.lean), for any `θ ∈ 𝓞_K` generating `K` (the paper's `θ = a_d α_rt` is a case): lengths finite and additive, the unique extension to a homomorphism `K^× → ℤ`, and for `p ∤ Δ̃`: `A ⊗ ℤ_(p) = 𝓞_K ⊗ ℤ_(p)` (every `y ∈ 𝓞_K` has `m y ∈ A` for some `m` prime to `p`), the bijection of primes, `l = ord_𝔓` on `K^×`. | ON | Lemma 5.1's proofs use it (`even_ordO_of_mem_VA_c`, Sec5/RelDisc.lean). |
| Prop. 2.5(2) | L5.1(2) proof 3448; L5.2 proof 3555 | `prop_2_5_2` (Alg/Lengths.lean): `(K^×)² ⊆ V_A`, `dim_{𝔽₂} V_A/(K^×)² ≤ 2d log₂(|Δ̃|+4) + d` (`dimF2Sq`), `f̃′(θ)𝓞_K ⊆ A`. | ON | Lemma 5.1(2)'s proof (`VA'_card_bound`, Sec5/Certification.lean; `card_modSquares_VA_le`, Sec5/VAprime.lean) and Lemma 5.2's proof (Sec5/Lemma52Root.lean, Sec5/Certification.lean) use it. |
| Prop. 2.6(1), PNT | L3.5 proofs 1479, 1521; Step 3 3901 | `ClassicalInputs.pnt` (`PNTWithError`) | ON | |
| Prop. 2.6(1), Brun–Titchmarsh | L3.5(3) proof 1610 | `ClassicalInputs.brunTitchmarsh` (`BrunTitchmarsh`) | ON | `prime_count_short` (Sec3/APAsymptotic.lean) bounds the primes of the short window by Brun–Titchmarsh, as at 1610. The earlier proof bounded the same count by the PNT error term at both ends of the window (`ln y ≥ 17 Λ_{1/3} ≫ (ln ln N)⁴` made it smaller than the window's mass). With Brun–Titchmarsh the window count is `≤ 13 δy/ln y`, so `tuple_window_mass` gives `80 δ Z_P^{4u₀−1}` (the paper's `30` uses `Z_P ≥ 0.68/ln y₁`; here `Z_P ≥ 1/(3 ln y₁)`), absorbed by `cont_const` (`1600 √u₀ ≤ e^{(ln ln N)²}`). |
| Prop. 2.6(2) | L3.3(2) proof 1324 | `ClassicalInputs.polyaVinogradov` | ON | |
| Prop. 2.6(3) | L5.1(3) proof 3504 | `ClassicalInputs.landauPage` | ON | |
| Prop. 2.6(4) | L3.2 proof 1203 | `ClassicalInputs.largeSieve` | ON | |
| Prop. 2.6(5)(i) | L5.1(3) proof 3492-3499 | `ClassicalInputs.stark` (`StarkLemma`): at most one zero in Stark's box, real and simple, and the quadratic-subfield clause. Zeros range over `s ≠ 1` (the continuation's value at the pole is unconstrained). | ON | The proof uses the third clause; the possible exceptional term is the sup over real box zeros (`exceptionalTerm`), which the first clause makes the one `β₀`. |
| Prop. 2.6(5)(ii) | L5.1(3) proof 3492, 3516 | `ClassicalInputs.chebotarev` (`EffectiveChebotarev`): every Galois `E/K` with `n_E > 1`, every conjugacy class `C ⊆ Gal(E/K)` and `x ≥ exp(10 n_E (ln d_E)²)`; `π_C(x, E/K)` counts the nonzero primes `𝔭` of `𝓞_K` unramified in `E` (`Algebra.IsUnramifiedIn`) with `N𝔭 ≤ x` and a Frobenius in `C` at some `𝔓 ∣ 𝔭` (`ArtinSymbolEq`, through `IsArithFrobAt`); error `|C|/|G| · Li(x^{β₀}) + C_LO x exp(−c_LO n_E^{−1/2} √(ln x))`, the first term the sup over real Stark-box zeros (`exceptionalTerm`). | ON | The proof applies it to `K_ι/K_ι` and to quadratic `L_{[x]}/K_ι` as at 3492 and 3516, through `EffectiveChebotarev.trivial_and_quadratic` (Sec5/ChebCases.lean): for `E = K` every nonzero prime has the trivial symbol (`artinSymbolEq_of_finrank_eq_one`); for `[E:K] = 2` the inert primes are those with symbol `{σ₀}`, `σ₀ ≠ 1` (`isPrime_map_iff_artinSymbolEq`, from `g e f = 2` and a Frobenius `σ` at an unramified prime has `σ = 1 ⟺ f(𝔓) = 1`). `ArtinSymbolEq.unique` and `exists_artinSymbolEq` check that each unramified prime has exactly one symbol. |
| Lemma 2.8, head | Thm 1.1 3827; Step 3 3879 | `valid_and_Kch_add_one_le` (Params.lean). Computability is proved: `paramsCoreC` computes the record from the §2.1 primitives (`detB_paramsCoreC`). | ON | |
| Lemma 2.8(1) | Step 3 3901 | `lemma_2_8_1` (Params.lean): the non-asymptotic clauses and the `o(1)` clauses (`∀ ε > 0`, from some threshold on). | ON | `FiberLaplace.lean` uses `lemma_2_8_1.1`; Step 3's `L13_le_splitEventBound` (Sec6/Step3.lean) takes `Q₀^{r₀} ≤ √N/2` and `Q₀^{2r₀} ≥ N/8` from it, as at 3901. |
| Lemma 2.8(2) | L4.2(2) proof 2435 | `lemma_2_8_2` (Params.lean) | ON | |
| Lemma 2.8(3) | L3.6 proof 2053; L4.4 proofs 2946, 3056, 3102; L4.6(1) proof 3233 | `lemma_2_8_3` (Params.lean): ladder (`descent_ladder_bounds`) and chain (`descent_chain_bounds`). | ON | DescentNodeBound and DescentCostNum use it; the two chain uses of Sec4/Lemma441 (`ev_prod_bound`, `prodΔ_le`) take its chain clause (`Params.DescentChain`) from `lemma_2_8_3`'s threshold (`eventually_descentChain`). |
| Lemma 2.8(4) | L3.5 proof 1430; L3.6 proof 2036; L4.3 2663; L4.4 3081 | `lemma_2_8_4` (Params.lean) | ON | |

## Section 3

| Result | Use (`paper.txt`) | Paper form in Lean | Path | Variant used / status |
|---|---|---|---|---|
| Lemma 3.1(1), (2) | L3.5 proofs 1695-1890 | `lemma_3_1` (Sec3/Gevrey.lean) | ON | |
| Lemma 3.2 | L3.5 proofs 1491, 1505 | `lemma_3_2` (Sec3/HybridLargeSieve.lean) | ON | |
| Lemma 3.3(1), (2) | L3.5 proofs 1741-1799 | `lemma_3_3_1`, `lemma_3_3_2` (Sec3/Brun.lean) | ON | |
| Lemma 3.5(1) | L4.4 2821 | `lemma_3_5_1` (Sec3/Weight.lean): support, range, denominators, the values `1/(4u₀)` and `1`. Computability: the step `Primitives.wtC` (Sec6/WeightComp.lean) computes `w̃(n)` from the factorization by §2.1 arithmetic, following the proof (`wtFrac_facList`, from the closed form `wt_eq_inv_prod_factorial`, `weight_eq_multinomial`), in time `≤ (3E+3) C W²` and space `≤ 7(W+1) + C W`, `W = E² + E + 2`, for `n < 2^E` (`detB_wtC`). | ON | |
| Lemma 3.5(2) | L3.6 2037 | `lemma_3_5_2` (Sec3/APAsymptotic.lean) | ON | |
| Lemma 3.5(3) | L4.3, L4.4 proofs 2663-2824, 2949-3081; 2120 | `lemma_3_5_3` (Sec3/APAsymptotic.lean). "In the range of Lemma 2.8(4)" is `TunedGood` with `4u₀ ≤ 0.96 Υ(N)` and a rational `X*` with numerator and denominator `≤ N²`, the domain on which Lemma 2.8's proof evaluates Definition 2.7(3) (PDF p. 12). | ON | Uses go through its parts `nu_bounds_ZP_pow_and_lower`, `abs_nu_sub_nu_le`, `abs_nu_nubar_sub_nu_le` and `nu_tuned_le_log_pow_mul`, each proved from `lemma_3_5_3`; Lemma 3.5(4)'s proofs use them too. |
| Lemma 3.5(4)(a) | L4.3, L4.4 | `lemma_3_5_4a` (Sec3/Lemma354a/Assembly.lean) | ON | |
| Lemma 3.5(4)(b) | L4.4 | `lemma_3_5_4b` (Sec3/APAsymptotic.lean) | ON | |
| Lemma 3.6(1) | L4.4 | `lemma_3_6_1` (Sec3/LatticeBox.lean) | ON | |
| Lemma 3.6(2) | L4.4 2776, 2950; Def. 4.5 3138; L4.6 3288 | `lemma_3_6_2` (Sec3/Lemma362.lean), four parts: (1) from some `N₀` on, for every prime `q ∈ (B, Q₀]` and `r_q < q` with `(q, r_q)` non-skewed: `E_q²/(33q) ≤ \|Λ_{q,r_q} ∩ B_q\| ≤ E_q²/(31q)`, the primitive count `(6/π²)(E_q²/(32q))(1 + O(L_N(1/3, −1/2)))`, and per-proposal acceptance `≥ 1/825` of the paper's proposal `boxPropU` (coordinates by the uncapped §2.1 draw `uniformUncapped`) on any reduced basis of `Λ_{q,r_q}`; (2) the test `nonSkewC` returns, on every coin sequence, the bit "`(q, r_q)` non-skewed" and the reduced basis `lagrangeGauss((q, 0), (r_q, 1))`, and for `r_q < q ≤ N` runs in time `≤ 6075C (lg N)³` and space `≤ (8C+100) lg N`; (3) the sampler is exact: the setup computes `K_i = ⌊2E_q/‖v_i‖₂⌋` and the paper's proposal accepts every point of `Λ_{q,r_q} ∩ B_q` with the same probability and nothing else; (4) the algorithm's proposal `boxPropC` takes expected time `≤ 194C (lg N)²` and space `≤ (4C+46) lg N` on every coin sequence (for `2K_i + 1 ≤ N`, `\|E_q\| ≤ N`, `N ≥ 2` and the basis entries `≤ N`, `BoxDataBounded`). Differences: part 4 is stated for the algorithm's proposal, whose coordinate draws are capped at `⌈10(L̂₁+1)²⌉` attempts (Definition 6.1); the paper's uncapped loop of proposals appears through its per-proposal facts; parts 2–4 hold without the hypotheses they do not use; the test and the rest of a proposal are computed by §2.1 arithmetic: Lagrange–Gauss (`Primitives.time_lgC_basis_le`, `Primitives.space_lgC_basis_le`) and the check `‖v₁‖₂² S_skew² ≥ q` (`nonSkewed_iff_le_nsq_mul`, `DescCtx.detB_nonSkewC`); `DescCtx.detB_boxPtC`. | ON | The counts (part 1) at L3.6(4) (`Params.latBoxPrim_card_ge`, `Params.latBoxPrim_card_ge_E`, Sec3/Lemma364), L4.3 (`mu_card_primskew`, `box_skew_prim_card`, Sec4/Lemma43) and L4.4/L4.6 (`nodeTrial_prob_skip_le`, `rootTrial_prob_skip_le`); Def. 4.5's capped draw, derived from the paper's proposal as the paper does (off a timeout the capped proposal is the paper's, thinned: `outProb_boxPropAt_eq`, Sec3/Lemma362.lean): its timeout from part 1's acceptance (`boxDrawC_none_le` through `boxPropAt_accept_ge` and `boxPropC_reject_le`, Sec6/BoxSampler.lean; `NodeTimeoutC.lean`, `RootTimeoutC.lean`) and its law from part 3 (`boxDrawC_some`); the descent's cost from parts 2 and 4 (`cst_descentTreeC`, `cst_algNodeC_succ`, `cst_boxPropC`); the reduced basis of part 2 at `TrialLoopC.lean`, `TreeLocalCBase.lean` and the two timeout files. Closed: the test and sampler programs moved to Sec3/Lemma362.lean (with the §2.1 helpers they use, `PrimSteps.lean`), before Lemma 3.6(4) and 4.3. |
| Lemma 3.6(3) | L4.4 | `lemma_3_6_3` (Sec3/LatticeBox.lean) | ON | |
| Lemma 3.6(4) | L4.4 2887ff; L4.6 3292, 3305 | `lemma_3_6_4` (Sec3/Lemma364/Assembly.lean), restored: `∃ A_clean`, `CleanSet`. | ON | The descent analysis uses `Params.acleanOf`, the set `lemma_3_6_4` provides (`cleanSet_acleanOf`). |

## Sections 4 and 5

| Result | Use (`paper.txt`) | Paper form in Lean | Path | Variant used / status |
|---|---|---|---|---|
| Lemma 4.2(1) | L5.2, Def. 4.5 | `lemma_4_2_1` (Sec4/Lemma421.lean) | ON | |
| Lemma 4.2(2) | Step 3 3882; L4.6 3217-3309 | `lemma_4_2_2` (Sec6/Lemma422.lean), for `N ≥ N₀` and every `(g₀, g₁, h₀)` satisfying Definition 4.1 (`C.Hyp`); the conclusion `PolyCtx.PalgSamplers`. (a) The uniform zero-error Las Vegas machine `PolyCtx.lapSamplerU` (Sec6/LapSamplerU.lean: the algorithm of p. 30 with the LLL-box loop uncapped, `Comp.untilLoop`, and each coordinate drawn by §2.1's uncapped uniform draw, `Primitives.drawUU`) halts with probability 1 (`halt_lapSamplerU`), outputs only points of `L̃_N ∩ B̃` (`allOut_lapSamplerU`), has law exactly `P_alg` (`outProb_lapSamplerU`; `PolyCtx.Palg` is this law's closed form), `d_TV(P_alg, P_Lap) ≤ L_N(2/3, −1/2)` (`Palg_tv`), expected time `≤ 2^20 (C+1)³ (lg N)^(C+14)` (`expTime_lapSamplerU_le`), space `≤ 2^20 (C+1)² (lg N)^(C+8)` on every run that returns (`rspace_lapSamplerU_of`; a run that never returns is charged `⊤` by the cost model). (b) The capped machine `lapSampler` returns on every coin sequence in time `≤ 2^20 (C+1)³ (lg N)^(C+16)` (`time_lapSampler_le`, Sec6/LapSamplerTime.lean) and space `≤ 2^20 (C+1)² (lg N)^(C+8)`, fails with probability `≤ e^{−5(ln N)²}` (`lapSampler_none_le`), `Pr_cap[c̃] ≤ P_alg(c̃)` with total deficit the timeout mass (`lapSampler_some_le`, `lapSampler_mass`), and outputs only points of `L̃_N ∩ B̃` on every coin sequence. The global tails (`P0_PLap_tails_le`). The capped law given success is not exactly `P_alg` in general: the timeout probability depends on the radii, so success reweights the mixture over `R`. | ON | Lemma 4.6(2) and Step 3 (3882) through `palgDist_samplerLaw_and_pair_ge` (Sec6/LapSamplerDist.lean), which takes `SamplerLaw` from (a) and the capped pair bound from (b). Step 1's costs and outputs (`tb_lap`, `sb_lap`, Sec6/SetupCostC.lean) through `SetupFacts.samplers` (`tb_lapSampler`, `sb_lapSampler`). |
| Lemma 4.2(3)(a)-(c) | L4.4 | `lemma_4_2_3` (Sec4/Laplace.lean) | ON | |
| Lemma 4.2(4) | L4.4 | `lemma_4_2_4` (Sec4/Laplace.lean). It assumes `0 ≤ ε_tail` where the paper's `P₀(·∣U)` presumes `Z₀(U) > 0`; the paper's hypotheses imply `0 ≤ ε_tail`. | ON | |
| Lemma 4.3 | Step 3 3882 | `lemma_4_3` (Sec4/Lemma43/Final.lean), a probability under `uniformOn G_box` with the acceptance probability `> 1/4`; the count is `card_Gbox_good_ge`. | ON | `step1C_ge` (PhaseStep1C.lean) converts the probability to counts. |
| Lemma 4.4(1) | L4.6 | `lemma_4_4_1` (Sec4/Lemma441/Assembly.lean) | ON | |
| Lemma 4.4(2) | L4.6 | `lemma_4_4_2` (Sec4/Lemma442/Assembly.lean) | ON | |
| Lemma 4.6(1) | Step 2 3845; Step 4 3996 | `lemma_4_6_1` (Sec6/Lemma461.lean), with the paper's hypotheses (`N ≥ N₀` without prime factors `≤ B`, `(g₀, g₁) ∈ G_box` with `4|P₀| ≤ 5|Q₀|`, `C.Hyp`, `c̃⁽¹⁾, c̃⁽²⁾` in the support `L̃_N ∩ B̃` of `P_alg`, `q₀ ∈ P₀(g₀, g₁)`, `Factor` returning with zero error), for Def. 4.5's capped tree (`descentTreeC`): every execution, on any coin sequence and whatever it outputs (`FAIL`, `SPLIT` or a tree), returns and visits at most `(log₂ N)^{⌈J/2⌉+1}` nodes (`descentVisits`: the count of the root and the `AlgNode` calls of the run, read off an instrumented copy `descentTreeV` that projects onto `descentTreeC`, `proj_descentTreeV`, Sec6/DescentVisits.lean); `(log₂ N)^{⌈J/2⌉+1} ≤ exp((ln ln N)²)`; `DescentTree(q₀)` is the same computation for every `Factor` that agrees on `[2, N^{1/10}]`, so it passes `Factor` no other integer (a `Factor` diverging elsewhere still returns on every coin sequence); `N^{1/10} ≤ ⌊½√N⌋`. Derived from the general `descentTreeC_visits_factorRange`, which shows what part (1) uses: the visit count needs `N ≥ N₁` and `Factor` with zero error on `[2, ½√N]`; the range needs `DescHyp` (`C.Hyp`, `c̃⁽ι⁾ ∈ B̃`) and `q₀` a prime in `(Q₀/2, Q₀]`; no prime factor `≤ B`, `G_box` and `4|P₀| ≤ 5|Q₀|` are unused. | ON | The uses go through `descentTreeC_visits_factorRange`, as the hypotheses of `lemma_4_6_1` are not available there: Step 4's expected time (`descentTreeC_tb`) has `DescHyp` (`c̃⁽ι⁾ ∈ B̃`, the predicate of Step 3's count) and `q₀` a prime in `(Q₀/2, Q₀]`; Step 2's space (`descentTreeC_sb_of_descHypBox`) has `DescHypBox` only. `descentTreeC_tb` replaces `Factor` off `[2, N^{1/10}]` by a free return, the same tree by the range clause, and counts on that; both take the node clause of `TreeOKAll`/`TreeOK` from the visit count (`allOut_nodes_of_visits`: a returned tree has visited its root and its `nodes`; `nodes_le_exp`). The time count bounds the work of failing executions by its own potential (`nodeCnt`, `cst_algNodeC`), the sum `∑_{r ≤ r_max} (log₂ N)^r` of the proof, which also bounds the visit count (`allOut_algNodeV`). |
| Lemma 4.6(2) | Step 3 3882 | `lemma_4_6_2C_palg` (Sec6/Lemma46C.lean), for Def. 4.5's capped tree (the paper caps it; DEVIATIONS (descenttree-timeout)). | ON | |
| Lemma 5.1(1) | Step 3 3932-3933 | `lemma_5_1_1` (Sec5/Certification.lean), with `𝔭₀` of degree 1 (`|A/𝔭₀| = p`). | ON | |
| Lemma 5.1(2) | L5.1(3) proof 3488 | `lemma_5_1_2` (Sec5/Certification.lean): `dim_{𝔽₂} H′` (`dimF2Sq`) `≤ 2d log₂(|Δ̃|+4) + d + d log₂ c_d`, the quadratic extensions' degree and discriminant, and `≤ (ln N)²` from some `N` on under `|c_i| ≤ 2M` (implied by Lemma 4.2(1)). | ON | Lemma 5.1(3)'s proof (Sec5/Lemma513.lean) uses it. |
| Lemma 5.1(3) | Steps 2-4 | `lemma_5_1_3` (Sec6/CharCert.lean): the characters (homomorphisms, Legendre-symbol formula; with `Q₀ < ℓ`, `c_d < ℓ`, which `ℓ > x_ch/2` gives), the sampling cost from some `N` on for every `Primitives`, the timeout `≤ L_N(1/3, −1)`, and `P[|E₁||E₂| ≤ 4] ≥ 99/100` under the uniform law on `I_ch(1)^{L_ch} × I_ch(2)^{L_ch}` (`|E₁||E₂| ≤ 4` is `dim_{𝔽₂}(E₁ × E₂) ≤ 2`). | ON | Step 2's `98/100` (`chDraw_jointKernel_card_le_four_ge`, as at 3886), Step 2's time (`tb_charsC`) and Step 3's character values (Sec6/Step3.lean) use it. The space bound on every coin sequence uses the per-proposal bounds `chDraw_cost_le_of_props_le`, which hold for every input. |
| Lemma 5.2 | Step 3 3948; Step 4 4002 | `lemma_5_2_alg` (Sec6/Lemma52Main.lean): for `F.Hyp`, `M ≥ 1`, `|c_i| ≤ 2M`, `f̃ mod 3` irreducible and primitive pairs in `[1, N]²`, the algorithm `prim.sqrtC` reads no coins, runs in time `≤ K d³ B_bit² + K` and space `≤ K' d² B_bit + K'` on every coin sequence, returns `none` exactly when `Γ̃` is not a square, and otherwise `β̂` with `deg β̂ < d`, `|β̂_j| ≤ 2^{B_bit}`, `β̂(θ)² = Γ̃`. | ON | Step 3 (3948): the finisher's square-root clauses (`paperFinisher_admissible` through `sqrtCVList_spec`, Sec6/Finisher.lean) are its value clauses. Step 4 (4002): `exists_sqrtCostBound` (Sec6/Step45CostC.lean) is its cost and output clauses; the hypothesis `f̃ mod 3` irreducible comes from `h₀ ∈ IrredF3 d` on every coin sequence (`SetupOKAll.h0`, Sec6/SetupCostC.lean). |
| Lemma 5.3 | Step 3 3952 | `lemma_5_3` (Dixon.lean) restored, in probability form | ON | Step 3's Dixon bound `Phase.Blind.step_dixon` goes through it after the conditioning of 3893-3898 (`Phase.cond_units_prefix`, Sec6/DrawCond.lean). |

## Open rows

None.

## Bug fixes

Bugs found during this pass and queued (owner instruction), then fixed: each with its location,
the class it belongs to, and the fix.

- **`Primitives.irredF3` may return a reducible `h₀` (v0), fixed.** Location: the field `irredF3` of
  `Primitives` (CostModel.lean), its uses in Steps 1–2 (`h0C`, Sec6/PhaseSetupC.lean) and the
  every-coin-sequence space analysis of Steps 4–5 (`Step45HypAll`, Sec6/Step45CostC.lean). What
  is wrong: the specification fixes only the law of a successful output (uniform on `IrredF3 d`),
  so on a null set of coin sequences a returned `h₀` may be reducible, `f̃_ι mod 3` is then
  reducible, and Step 4 runs Lemma 5.2's algorithm outside the lemma's hypothesis. The cost
  bound it applies (`Primitives.detB_sqrtC`) does not need the hypothesis, so no theorem is
  false, but `Factor` reaches inputs the paper's argument excludes. Class: a sampler's
  specification constrains its law and not the support of every output, so an analysis over
  every coin sequence sees outputs outside the support; `uniformCapped` and `bernoulli` have the same
  form of specification and are to be audited with it. Fix: `irredF3`'s specification states that
  every returned `h` lies in `IrredF3 d` on every coin sequence, which the witness proves
  (`Witness.irredC_support`: it returns only polynomials that pass its irreducibility test);
  `h₀ ∈ IrredF3 P.d` is a field of `SetupOKAll` (from `PhaseC.allOut_drawH0`); `SideHyp` and
  `SqrtCostBound` carry `f̃ mod 3` irreducible, and `exists_sqrtCostBound` is proved from
  `lemma_5_2_alg`.
- **Audit of the class (v0), fixed.** The other §2.1 samplers and the Lemma 4.2(2) sampler were
  checked for outputs that the analysis over every coin sequence leaves outside the paper's range.
  Found and fixed:
  `Primitives.uniformCapped` fixed only the law, so the `G_box` draw was bounded on every coin sequence
  by the bits of `u` (`g_i < G + 2^{C lg(G+1)}`), with a parameter condition
  `G + 2^{C lg(G+1)} ≤ N` the paper does not have; the field now states `k < K` for every
  returned `k` (`Witness.uniformC_support`), `Primitives.drawU_lt` carries it, the `G_box`
  outputs satisfy `G ≤ g_i ≤ 2G` (`Params.allOut_gboxDraw`), and `SetupFacts.GN` is `2G ≤ N`
  (`two_G_le_N`). `Primitives.bernoulli` fixed only the law, so an accepted `Bernoulli(0/Q)` coin
  had `P > 0` only almost surely; the field now states that a returned `b` is `u < P` for some
  `u < Q`, and `Primitives.allOut_drawB` gives `P > 0` on every coin sequence. The radius of
  Lemma 4.2(2) was bounded by `W + 1` on every coin sequence (`bsearch_mem` allowed the excluded
  endpoint), so `DescHypAll` put `c̃` in `B_{W+1}`; the search never returns its excluded endpoint,
  so `R_i ≤ max(W_cut, W)` (`radiusDraw_mem`), `W_max = max(W_cut, W)`, and `DescHypAll` and
  `SetupOKAll` state `c̃⁽ι⁾ ∈ B̃`. A drawn `z_m` lies in `{1, …, N − 1}` on every coin sequence
  (`PhaseC.drawZC_mem`).
- **`c̃ ∈ L̃_N` only almost surely (v0), fixed.** Same class, in Lemma 4.2(2)'s sampler: the
  every-coin-sequence analysis (`SetupOKAll`, `DescHypAll`) put `c̃⁽ι⁾` in `B̃` only, and `L̃_N`
  membership came from the sampler's law (a lemma that the capped sampler's mass outside `L̃_N ∩ B̃` is zero, since removed). Every proposal is
  `c̃₀ + B_lat k` with the reduced basis in `Λ_{d+1}` and `c̃₀` in the coset of `r_N` (PDF p. 30),
  so under Definition 4.1's hypotheses every output lies in `L̃_N` on every coin sequence
  (`PolyCtx.allOut_lapSampler_InLN`, `allOut_lapSampler_LNBt`). Definition 4.1's hypotheses hold
  on every coin sequence of Step 1, from the support clauses of the `G_box` and `irredF3` draws
  (`gbox_of_GQ`, `hyp_ctxOf`). `SetupOKAll.c_mem` and `DescHypAll` state `c̃⁽ι⁾ ∈ L̃_N ∩ B̃`;
  the almost-sure field `lnbt` of `SetupOK` is removed (it is `SetupOKAll.c_mem`); the descent space bounds read the sizes only
  (`DescHypBox`, with `DescHypAll.box`). Still stated almost surely: the tree acceptance
  invariants (Sec6/TreeAccC.lean, Sec6/TreeInvC.lean), which `Primitives.allOut_drawB` makes
  derivable on every coin sequence. Audit: no every-coin-sequence analysis uses them. They feed
  only `PhaseC.aeOut_treesC` (Sec6/PhaseAccC.lean) and from it `tailClean_ae`
  (Sec6/PhaseCleanC.lean), an almost-sure step of the probability argument; the
  every-coin-sequence counts of Steps 3–5 (Sec6/Step3CostC.lean, `Step45HypAll.trees`) use
  `DescCtx.TreeOKAll`, proved on every coin sequence without them. Left almost sure.
- **Stale names after the naming audit (v1), fixed before the owner's instruction.** balC N l
  (in Sec6/ZPolyInt.lean) and esk_side (in Sec4/Lemma441.lean) named declarations that 475b94c
  renamed (now `balListC` and `E0_sl_badg_le`). Found by the extended `scripts/DocRefs.lean` and fixed in the commit that extends it;
  the checker is the audit of the class.
