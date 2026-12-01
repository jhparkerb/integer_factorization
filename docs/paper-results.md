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

45 rows. 23 were in the paper's form and on the path already. 4 deleted by the dead-code removal
(`e112cbd`, `7b4bf17`) are restored in the paper's form and are on the path: Lemma 5.3 (the
proof's Step 3 goes through it, with the conditioning of `paper.txt:3893-3898` formalized), Lemma
2.8(1), Lemma 2.8(3) and Lemma 3.6(4). 2 are restated in the paper's form and the proof
rerouted: Lemma 4.3 (a probability under `Unif(G_box)`) and Proposition 2.4 (the clause
`R_n ≤ (n+1)W₀Cⁿ`). 16 are open; they are listed at the end with the work each needs.

The other declarations with a paper number that dead-code removal deleted are named here without
code quotes, since they no longer exist:
lemma_4_6_2 and its six lemma_4_6_2_* steps were about the deleted exact-draw tree (the proof uses
Lemma 4.6(2) for Definition 4.5's capped tree, `lemma_4_6_2C_palg`); lemma_4_2_2 stated part of
Lemma 4.2(2) (law, timeout and total variation, without costs or tails); prop22_LLL was the LLL
clause of Proposition 2.2(1) alone; lemma_5_2_bound, lemma_4_4_2_Z0_ne and meas_lemma52Comp were
proof steps.

## Section 2

| Result | Use (`paper.txt`) | Paper form in Lean | Path | Variant used / status |
|---|---|---|---|---|
| Prop. 2.2(1) | L4.2(2) proof 2424; L4.2(3)(b) proof 2530-2534 | MISSING as one statement. The clauses are separate theorems: `dual_sup_norm_ge` (Prop22.lean), `lambda_lll_det_and_tile_sup_le` and `volume_tileAt` (Prop22Box.lean), `lll_norm_sq_le_of_scaled_lambda_sub` (Prop22LLL.lean, for sublattices `S ⊇ q₁Λₙ`; `q₁ = 1` is the paper's). The index `[ℤⁿ : Λₙ] = N` is not stated. | pieces ON | The pieces are used directly. Open. |
| Prop. 2.2(2) | L4.2(2) proof 2435 | `prop22_box` (Prop22Box.lean) | ON | Used through `Params.boxCoset_card_bounds_of_width_ge` (a corollary with `W_min` replaced by a lower bound). |
| Prop. 2.3(1) | L3.6 proofs 2041, 2058, 2130; Def. 6.1 Step 3(b) 3732 | MISSING as one statement. Pieces: `lagrangeGauss_spec`, `LGReduced`, `LGReduced.norm_ge_v1`, `LGReduced.norm_ge_v2`, `LGReduced.det_sq_bounds` (Lattice2.lean; `λ₂` only implicitly, the determinant bound squared), `lagrangeGauss_form_bound` (Elementary.lean, on scalars); cost `Primitives.time_lgC_le`, `Primitives.space_lgC_le` given the stated per-step cost. | pieces ON | Open. |
| Prop. 2.3(2) | Thm 1.1 Step 3, 3899-3910 | `splitEvent_prob_ge` (Prop23.lean). Hypotheses weaker than the paper's; the bound is the paper's (`|Q_N| 2^{ω(N)} = φ(N)`). | ON | Used as the paper does (`s = 1`, `Q = Q_good`). |
| Prop. 2.4 | L4.4 proof 2991; L4.3, L4.4(2) | `prop_2_4` (Prop24.lean); the clause `R_n ≤ (n+1)W₀Cⁿ` is added (`Rn_le_succ_mul_pow`). The expectation over `w ∼ Unif` is written as the average over the box. | ON | Used through `box_window`. |
| Prop. 2.5(1) | L5.1 proofs 3448-3450; §4.5 3116 | Differs from the paper: `lenAt_mul_and_comap_eq` (Alg/Lengths.lean) in a general setting (any number field, `θ ∈ O_K`); uniqueness of the extension to `K^×`, `A ⊗ ℤ_(p) = O_K ⊗ ℤ_(p)` and `l = ord` on `K^×` are not stated. | ON | Used directly. Open. |
| Prop. 2.5(2) | L5.1(2) proof 3448; L5.2 proof 3555 | Split over several theorems: `sqSub_le_VA_and_card_modSquares_le` (Lengths.lean; the dimension bound as a cardinality `≤ 2^…`) and `deriv_mul_ringOfIntegers_mem_adjoin` (Prop25.lean). | ON | Used directly. Open. |
| Prop. 2.6(1), PNT | L3.5 proofs 1479, 1521; Step 3 3901 | `ClassicalInputs.pnt` (`PNTWithError`) | ON | |
| Prop. 2.6(1), Brun–Titchmarsh | L3.5(3) proof 1610 | `ClassicalInputs.brunTitchmarsh` (`BrunTitchmarsh`) | off (no proof reads the field) | The Lean proof of the step at 1610 does not use it; how it bounds that prime count was not checked. Open. |
| Prop. 2.6(2) | L3.3(2) proof 1324 | `ClassicalInputs.polyaVinogradov` | ON | |
| Prop. 2.6(3) | L5.1(3) proof 3504 | `ClassicalInputs.landauPage` | ON | |
| Prop. 2.6(4) | L3.2 proof 1203 | `ClassicalInputs.largeSieve` | ON | |
| Prop. 2.6(5)(i) | L5.1(3) proof 3492-3499 | Differs from the paper: `ClassicalInputs.stark` states the second sentence only (a real zero `β < 1` in the box); "at most one zero, real and simple" is dropped. | ON | A weaker assumption; the proof takes the sup over real zeros. Open. |
| Prop. 2.6(5)(ii) | L5.1(3) proof 3492, 3516 | Differs from the paper: `ClassicalInputs.chebotarev` states two cases (`E = K`; `[E:K] = 2` with the inert class); the paper's statement covers any Galois `E/K` and any class `C`. | ON | The two cases are what the proof uses. Open (large). |
| Lemma 2.8, head | Thm 1.1 3827; Step 3 3879 | `valid_and_Kch_add_one_le` (Params.lean). Computability is the cost-model hypothesis `StatedStepCosts`. | ON | |
| Lemma 2.8(1) | Step 3 3901 | `lemma_2_8_1` (Params.lean), restored: the non-asymptotic clauses and the `o(1)` clauses (`∀ ε > 0`, from some threshold on). | ON | `FiberLaplace.lean` uses `lemma_2_8_1.1`. Step 3 (`L13_le_splitEventBound`, Step3.lean) derives its numerics from `Params` facts under `LargeN` directly. Partly open. |
| Lemma 2.8(2) | L4.2(2) proof 2435 | `lemma_2_8_2` (Params.lean) | ON | |
| Lemma 2.8(3) | L3.6 proof 2053; L4.4 proofs 2946, 3056, 3102; L4.6(1) proof 3233 | `lemma_2_8_3` (Params.lean), restored: ladder (`descent_ladder_bounds`) and chain (`descent_chain_bounds`). | ON | DescentNodeBound and DescentCostNum use it. The chain clause at `Lemma441.lean` (two sites) uses `Params.chain` under `Spec` and `LargeN` directly. Partly open. |
| Lemma 2.8(4) | L3.5 proof 1430; L3.6 proof 2036; L4.3 2663; L4.4 3081 | `lemma_2_8_4` (Params.lean) | ON | |

## Section 3

| Result | Use (`paper.txt`) | Paper form in Lean | Path | Variant used / status |
|---|---|---|---|---|
| Lemma 3.1(1), (2) | L3.5 proofs 1695-1890 | `lemma_3_1` (Sec3/Gevrey.lean) | ON | |
| Lemma 3.2 | L3.5 proofs 1491, 1505 | `lemma_3_2` (Sec3/HybridLargeSieve.lean) | ON | |
| Lemma 3.3(1), (2) | L3.5 proofs 1741-1799 | `lemma_3_3_1`, `lemma_3_3_2` (Sec3/Brun.lean) | ON | |
| Lemma 3.5(1) | L4.4 2821 | A theorem and a charge: `wt_support_range` (Sec3/Weight.lean) states the arithmetic part; computability is the charge `StatedStepCosts.wTilde`. | ON | Open. |
| Lemma 3.5(2) | L3.6 2037 | `lemma_3_5_2` (Sec3/APAsymptotic.lean) | ON | |
| Lemma 3.5(3) | L4.3, L4.4 proofs 2663-2824, 2949-3081; 2120 | MISSING as one statement: `nu_bounds_ZP_pow_and_lower`, `abs_nu_nubar_sub_nu_le`, `nu_tuned_le_log_pow_mul`; part (iii) adds hypotheses (`TunedGood`, `num/den ≤ N²`, `b ≤ 0.96`). | pieces ON | Open. |
| Lemma 3.5(4)(a) | L4.3, L4.4 | `lemma_3_5_4a` (Sec3/Lemma354a.lean) | ON | |
| Lemma 3.5(4)(b) | L4.4 | `lemma_3_5_4b` (Sec3/APAsymptotic.lean) | ON | |
| Lemma 3.6(1) | L4.4 | `lemma_3_6_1` (Sec3/LatticeBox.lean) | ON | |
| Lemma 3.6(2) | L4.4 2776, 2950; Def. 4.5 3138; L4.6 3288 | Split over several theorems: the counts are `card_latBox_bounds_of_nonSkewed` (LatticeBox.lean); the non-skewness test cost is the charge `StatedStepCosts.nonSkew`; the sampler facts are proved for Def. 4.5's capped sampler. | ON | Open. |
| Lemma 3.6(3) | L4.4 | `lemma_3_6_3` (Sec3/LatticeBox.lean) | ON | |
| Lemma 3.6(4) | L4.4 2887ff; L4.6 3292, 3305 | `lemma_3_6_4` (Sec3/Lemma364.lean), restored: `∃ A_clean`, `CleanSet`. | ON | The descent analysis now uses `Params.acleanOf`, the set `lemma_3_6_4` provides (`cleanSet_acleanOf`), instead of the explicit `AcleanSet`. |

## Sections 4 and 5

| Result | Use (`paper.txt`) | Paper form in Lean | Path | Variant used / status |
|---|---|---|---|---|
| Lemma 4.2(1) | L5.2, Def. 4.5 | `lemma_4_2_1` (Sec4/Lemma421.lean) | ON | |
| Lemma 4.2(2) | Step 3 3882; L4.6 3217-3309 | MISSING as one statement. Pieces: `PolyCtx.Palg`, `lapSampler_some_le`, `lapSampler_none_le`, `Palg_tv`, `P0_PLap_tails_le`, `expTime_lapSampler_le`, `space_lapSampler_le`. There is no uncapped sampler; time is bounded in expectation. | pieces ON | The capped pair law is `palgDist_samplerLaw_and_pair_ge`; the paper makes the same step (3882-3885). Open. |
| Lemma 4.2(3)(a)-(c) | L4.4 | `lemma_4_2_3` (Sec4/Laplace.lean) | ON | |
| Lemma 4.2(4) | L4.4 | `lemma_4_2_4` (Sec4/Laplace.lean). It assumes `0 ≤ ε_tail` where the paper's `P₀(·∣U)` presumes `Z₀(U) > 0`; the paper's hypotheses imply `0 ≤ ε_tail`. | ON | |
| Lemma 4.3 | Step 3 3882 | `lemma_4_3` (Sec4/Lemma43/Final.lean), restated as a probability under `uniformOn G_box` with the acceptance probability `> 1/4`; the count is `card_Gbox_good_ge`. | ON | `step1C_ge` (PhaseStep1C.lean) converts the probability to counts. |
| Lemma 4.4(1) | L4.6 | `lemma_4_4_1` (Sec4/Lemma441.lean) | ON | |
| Lemma 4.4(2) | L4.6 | `lemma_4_4_2` (Sec4/Lemma442.lean) | ON | |
| Lemma 4.6(1) | Step 2 3845; Step 4 3996 | MISSING. The node count and the range of the integers passed to `Factor` exist only inside the cost framework (`TreeOKAll`, `Tenth`, the `FacB` charges). | — | Open (large). |
| Lemma 4.6(2) | Step 3 3882 | `lemma_4_6_2C_palg` (Sec6/Lemma46C.lean), for Def. 4.5's capped tree (the paper caps it; DEVIATIONS (m)). | ON | |
| Lemma 5.1(1) | Step 3 3932-3933 | `lemma_5_1_1` (Sec5/Certification.lean); `𝔭` of degree 1 is not stated. | ON | Open (small). |
| Lemma 5.1(2) | L5.1(3) proof 3488 | Split over several theorems: `card_modSquares_VA'_and_discr_le` and its `2^{(ln N)²}` form (Certification.lean); cardinality form, `|c_i| ≤ 2M` in place of "4.2(1)". | ON | Open. |
| Lemma 5.1(3) | Steps 2-4 | MISSING as one statement: `charVal_hom_eq_prod_jacobiSym`, `chDraw_cost_le`, `chDraw_timeout_le`, `jointKernel_card_le_four_frac_ge` (99/100 in counts). | pieces ON | `chDraw_jointKernel_card_le_four_ge` (98/100), as the paper at 3886. Open. |
| Lemma 5.2 | Step 3 3948; Step 4 4002 | `lemma_5_2_alg` (Sec6/Lemma52Main.lean) | off (Unused keep-list) | Bypassed: Step 4 uses `FormField.sqrtV_spec`, `Primitives.sqrtCV_eq`, `detB_sqrtC`, `detVal_sqrtC` directly. The cost argument applies the cost on setups where `f̃ mod 3` need not be irreducible, outside the lemma's hypotheses; the value argument (`sqrtCVList_spec`) has no `Primitives` in scope. Open. |
| Lemma 5.3 | Step 3 3952 | `lemma_5_3` (Dixon.lean) restored, in probability form | ON | Step 3's Dixon bound `Phase.Blind.step_dixon` goes through it after the conditioning of 3893-3898 (`Phase.cond_units_prefix`, Sec6/DrawCond.lean). |

## Open rows

- **Small** (state the paper's form from existing pieces, route the uses through it):
  Proposition 2.2(1) (needs `[ℤⁿ : Λₙ] = N`), 2.3(1), 2.5(1), 2.5(2); Lemma 3.5(1), 3.5(3),
  5.1(1), 5.1(2); and the remaining uses of Lemma 2.8(1) (Step 3's numerics in Step3.lean) and of
  the chain clause of Lemma 2.8(3) (two sites in Sec4/Lemma441.lean, which need the threshold of
  `lemma_2_8_3` threaded through their callers).
- **Medium**: Lemma 3.6(2) (the algorithmic half is a charge); Lemma 4.2(2) (one statement; large
  if the uncapped Las Vegas sampler must be modelled); Lemma 5.1(3) (one statement, in
  probability form); Lemma 5.2 (route Step 4's cost and values through `lemma_5_2_alg`: the cost
  bound is applied on setups without `f̃ mod 3` irreducible, and the value lemma
  `sqrtCVList_spec` has no `Primitives` in scope).
- **Large**: Lemma 4.6(1) (not stated at all); Proposition 2.6(5)(ii) (general Chebotarev for any
  Galois `E/K` and class, then the derivation of the two cases used).
- **Classical inputs**: Proposition 2.6(5)(i) is assumed in a weaker form; Brun–Titchmarsh is
  assumed and never used, since the Lean proof of the step at `paper.txt:1610` does not use it
  (how it does without it was not checked).
