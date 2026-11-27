# Handoff (2026-11-26)

## Where things are
* **Branch `breadth-first`** (checked out). `main` and tag `leaf-first-end` point at `f758b4e`, the
  last commit before the switch to the breadth-first work order.
* `lake build` is clean. `scripts/status.sh`: **114** declarations depend on `sorryAx` (72 direct holes); no non-standard axioms. The count rises under breadth-first by design;
  track progress in `PLAN.md` §11.2 (coverage table), not the sorry count.
* Read first: `PLAN.md` (decisions §1, issues log §9, progress §10, next steps §11),
  `REVIEW.md` (critical review of the paper), `FORMALIZATION.md` (public summary).

## Work done this session
* **`Sec6/Dist.lean`**: monad `Dist` of finitely supported distributions (weighted lists), with
  `expect`, `prob`, `Valid`, `uniform`, `bernoulli`, `map`, `All` and their calculus. Used instead
  of Mathlib's `PMF` (being retired in favour of `Measure`; supports not finite).
* **`Sec6/PhaseCore.lean` refactor**: trial coins carry a finite law `ρ` (was uniform);
  `Blind.ofDist` realizes any trial law `ZMod N → Dist (TrialOut Rel)` (coin table over `w`),
  `ofDist_marginal`, `ofDist_trialRate` proved; `OuterPhase.setup` is a `Dist`.
* **D4.5 abstract** (`Sec6/Descent.lean`): `DescCtx.descentTree`, `algNode`, `rootTrial`,
  `nodeTrial`, `trialLoop`, `childGate`, step by step as in Def 4.5 (checked against the PDF,
  pp. 38–39); validity of all laws proved (`valid_descentTree`, macro `valid_step`).
  `PolyCtx.ftil`, `PolyCtx.cd` moved here from `Machine.lean`.
* **L4.6(2)** restated against the abstract tree, `Sec6/Lemma46.lean` (`SamplerLaw`, `Qgood`,
  `DescentReady`).
* **D6.1 abstract** (`Sec6/Phase.lean`): `setupLaw` (Steps 1–2), `trialLaw` (Step 3(b–c)), field-free
  `finish` (Step 4: signs, exponents of (6.1), parity vectors, 3 null vectors, `β` with
  `f̃ ∣ β² − Γ̃`, `Y`), `outerPhase` as a `Phase.OuterPhase`; `Setup.Good`, `CertOK`.
* **T6.3 at depth 2** (`Sec6/Step3.lean`): `Phase.step_6_3_abstract` (success `> 1/3`) proved
  modulo `step_6_3_setup`, `step_6_3_descents`, `step_6_3_rate_numeric`, `step_6_3_finish`
  (+ the older `step_6_3_p23_numeric`, `step_count`, `step_dixon`, `step_direct`).
  `step_6_3_splitsProper` proved. Sanity check found `descents` false for `r₀ = 0` and `finish`
  needing `Spec`; both now under `EvParams` (§9).
* All deviations of the abstract algorithms are in `PLAN.md` §9 (2026-11-26 rows).

## Work done in the follow-up session
* **L4.6(2) depth 1** (`Sec6/Lemma46.lean`): `lemma_4_6_2` proved from 5 sorried steps
  (`lemma_4_6_2_step_tv`, `_lead`, `_deriv`, `_tree`, `_numeric`) via the pointwise union bound
  `PolyCtx.bad_le_badBound` and an `E2` (product Laplace expectation) calculus. Helper
  `Params.rootPrimes_gt_B` proved; `Dist.expect_one_sub` added.
* Statement choices: `treeFail` also requires `gcd(c_{1,d}c_{2,d}, N) = 1` (weaker step than the
  paper's, harmless for the assembly); `step_lead` is stated for primes `p > B`, `p ∤ g₀g₁`.

## Work done in the third session
* **L4.4(1) depth 1** (`Sec4/Lemma441.lean`, new; `lemma_4_4_1` moved there from
  `Sec4/Concentration.lean`, statement unchanged): proved from 8 sorried steps (`step_Xa`,
  `_mu`, `_first_upper`, `_first_lower`, `_adm`, `_close`, `_esk`, `_numeric`). The assembly
  classifies pairs of `A_clean²` (diagonal / `E_q` / class (ii) via L3.6(4)(a) / class (iii) via
  L3.6(4)(b) / AP-admissible), bounds the variance, applies Chebyshev (`E2_cheb`), sums `E_sk`.
* Moment steps are stated for both laws (`lap`), with the `P₀ → P_Lap` transfer inside (§9 row).
* The generic `E2` calculus moved from `Sec6/Lemma46.lean` to `Sec4/Concentration.lean`; new
  `E2_nonneg`, `E2_one`, `E2_cheb`, `E2_mul` (product law factorizes), `E2_of_Z0_eq_zero`.
* **L4.4(2) depth 1** (`Sec4/Lemma442.lean`, new; `lemma_4_4_2` moved there): proved from 8
  steps; adjacent-bin pairs counted from `Params.RationallyGood` (`sum_adjPartners_le`, needs
  `step_bins`: slope bins `< M_bins`). `E0` calculus (`E0_mono/add/const_mul/sum/one/cheb`).
* `lemma_4_4_1`, `lemma_4_4_2` need `set_option maxHeartbeats 400000` (long assembly proofs).

## Work done in the fourth session
* **L4.3 depth 1** (`Sec4/Lemma43.lean`, new; `lemma_4_3` moved there from `Sec4/Level0.lean`,
  statement unchanged): `lemma_4_3_local` (per admissible `q₀` and sub-block `I`:
  `300·#fail ≤ |I|`) proved from 7 steps (`step_skew`, `_mu`, `_var`, `_prune`, `_det`, `_bins`,
  `_numeric`) by a union bound with Chebyshev/Markov in counting form (`markov_count`);
  `lemma_4_3` proved from it plus `step_box`, `step_primes` (sum over sub-blocks via
  `Params.card_G0_filter`, then Markov over `(g₀, g₁)`).
* Statement choices (§9 row): `Bstar` makes "off the rounding boundary" precise; `Prune` counts
  only pairs with `Y ≠ 0`; `adjSum` is the last conjunct of `RationallyGood` (defeq).

## Work done in the fifth session
* **L3.6(4) depth 1** (`Sec3/Lemma364.lean`, new; `lemma_3_6_4` moved there from
  `Sec3/LatticeBox.lean`, statement unchanged): proved from 11 sorried steps (`step_A0`, `_N`,
  `_i`, `_iii`, `_ii`, `_clean`, `_wedge`, `_flat_large`, `_fpp_lower`, `_fpp_upper`, `_numeric`).
  Intermediate results proved: `lemma_3_6_4_A0clean` (union of the five deletions),
  `lemma_3_6_4_flat_small` (`f♭ ≤ H₀` impossible), `lemma_3_6_4_sbad_pairs` (claim (a)).
  `A_clean` is the explicit `Params.AcleanSet`; Markov by double counting of ordered pairs.
* `markov_count` moved from `Sec4/Lemma43.lean` to `Sec3/Lemma364.lean` (Lemma43 imports it).
* Statement choices in `PLAN.md` §9 (L3.6(4) row).

## Work done in the sixth session
* **L3.5(4a) depth 1** (`Sec3/Lemma354a.lean`, new; `lemma_3_5_4a` moved there from
  `Sec3/APAsymptotic.lean`, statement unchanged): proved from 7 sorried steps (`step_params`,
  `_reduce`, `_prin`, `_heavy_each`, `_heavy_count`, `_rest`, `_numeric`). Proved here: the
  sandwich `Σ₋ ≤ Σ ≤ Σ₊` (`AP4a.Sig_mono`), orthogonality mod `m′` (`lemma_3_5_4a_step_orth`, via
  Mathlib's `DirichletCharacter.sum_char_inv_mul_char_eq`), the split `X_all = X₁ ∪ X₂`, and the
  `¼ + ¼ + ¼` assembly. Lemma 3.1 enters through `AP4a.CutoffPair` (its conclusion as a predicate).
* Statement choices in `PLAN.md` §9 (L3.5(4a) row).

## Work done in the seventh session
* **L5.1(3) cert depth 1** (`Sec5/Lemma513.lean`, new; `lemma_5_1_3_cert` moved there from
  `Sec5/Certification.lean`, statement unchanged): proved from 4 sorried steps (`step_Ich_upper`,
  `_inert`, `_stark`, `_LP_numeric`); `step_numeric` proved. Proved here: `|E_exc| ≤ 2` from
  Landau–Page (`Cert.card_Eexc_le`), `kerSet_card`, union bound `card_bad_le`, `count_final`,
  `jointKernel_subset`. Statement choices in `PLAN.md` §9 (L5.1(3) row).
* `lemma_5_1_3_char` and the sampler were not expanded (not on the risk list).

## Work done in the eighth session
* **T6.2, T6.4 depth 1** (`Sec6/Budget.lean`, new; `step_6_2`, `step_6_4`, `factoring_program_exists`
  moved there from `Sec6/Machine.lean`, statements unchanged; `Main.lean` imports `Budget`).
  Proved from 4 + 4 per-procedure steps (`step_6_{2,4}_base`, `_factor`, `_singleSplit`, `_phase`)
  and `lemma_4_6_1`, via `step_6_2_rec`/`step_6_4_rec` (proved; polylog and `e^{(ln ln N)²}`
  absorption in `step_6_4_absorb`) and `LeL13_of_rec`. `FactorProgram` has a new entry `singleSplit`.
* **Finding (§9):** the old one-scale closure `runtime_closure_104` does not close the descent term
  (`≈105.9`); new `strong_induction_closure3` (scales `√N/2` and `N^{1/10}`, `Asymptotics.lean`)
  closes all terms (`92`, `21.4 + 82.55`, `24 + 48.27 < 104`; space `37.6 < 38`). `step_6_1` does
  not give `C_time < ∞` → separate `_base` steps. Phase step uses the frame-charged `L(91)`.
* New helpers: `Lam_rpow_tenth_le`, `ten_rpow_neg_third_lt`, `exp_loglog_sq_le_L13` (LNotation),
  `L13_le_L13`, `logb_rpow_le_L13`, `exp_loglog_sq_mono` (Budget).

## Work done in the ninth session
* **L4.6(2) `step_tree` depth 1** (`Sec6/Lemma46Tree.lean`, new; `step_tree` and `treeFail` moved
  there from `Sec6/Lemma46.lean`, statements unchanged): proved by induction on the depth from 5
  sorried steps (`lemma_4_6_2_tree_local`, `_tree_root_bad`, `_tree_node_bad`, `_tree_root_cancel`,
  `_tree_node_cancel`). Relaxed tree `TNode`/`kids`/`rootKids`, failure functionals
  `nodeBad`/`rootBad`, one-level functionals `nodeStep`/`rootStep`, depth sums `badSum`/`rootSum`,
  history slices `PolyCtx.slice`, `GoodNode`, `PolyCtx.core`.
* Sanity finding: relaxed children must keep `p ∤ b` (else child slices are smaller than the
  parent's sub-slice and the cancel steps are false); §9 row.

## Work done in the tenth session
* **`tree_node_cancel` depth 1** (`Sec6/TreeCancel.lean`, new; it also holds the `step_tree`
  assembly now, so `Lemma46.lean` imports `TreeCancel`): proved from `lemma_4_4_1` and 5 steps
  (`lemma_4_6_2_cancel_acc`, `_count`, `_kid`, `_clean`, `_numeric`). Proved helpers: generic tower
  property (`sum_eq_sum_fiber_avg`, `sum_tower_le`, `PolyCtx.E2_tower`), `E2_swap`, `E2_list_sum`,
  `PolyCtx.slice_eq` (history slices = `sliceS/sliceO ∩ L̃_N` under `NodeHyp`), `kids_congr`,
  `nice_congr`, `Xa_congr`.
* `cancel_clean` exists only because `lemma_3_6_4` concludes `∃ Aclean`; restating it (or adding a
  corollary) for `AcleanSet` would reduce it to "`NodeHyp` ⇒ `AncestorHyp`".

## Work done in the eleventh session
* **Numerics** (`Asymp/Numeric.lean`, new, imported by `Params/Defs.lean`): eventual comparisons
  `eventually_const_le_L13`, `eventually_exp_loglog_sq_le_L13`, `eventually_const_mul_exp_loglog_le`,
  `eventually_exp_loglog_le`, `eventually_polylog_L13_le(_exp_loglog)`, `eventually_const_mul_L13_le`,
  `eventually_polylog_mul_L13_le`, `eventually_L13_le_exp_loglog_mul`,
  `eventually_loglog_cube_mul_log_quarter_le` (`(ln ln N)³(ln N)^{1/4} = o(Λ)`), `two_exp_add_one_le`.
  Pattern: `refine EvParams.of_eventually ?_; filter_upwards [...] with N h₁ … P hPN hP; subst hPN`.
* Proved: `lemma_3_5_4a_step_numeric`, `lemma_3_6_4_step_numeric` (product part split off as
  `lemma_3_6_4_numeric_prod`, uses the windows of `H₀, K₀, E_gcd` and `J ≤ 1.2 ln ln N`),
  `lemma_4_3_step_numeric`, `lemma_4_4_1_step_numeric`, `lemma_4_4_2_step_numeric`,
  `lemma_4_6_2_step_numeric` (+ `card_primeFactors_mul_log_two_le`, `Lambda13_le_Lambda23`),
  `lemma_4_6_2_cancel_numeric`, `lemma_5_1_3_step_LP_numeric`, `Phase.step_6_3_rate_numeric`.
* **`Sec6/PhaseCore.lean` is sorry-free**: `step_direct` (`scan_split_or_nonunit`), `step_dixon`
  (`run_rel_spec`: `rel T Y` ⇒ `T ≠ ∅`, `Y` unit, `Y² = ∏_T w`; twist `twistF` of the draws in
  `{1,…,N−1}` via `code`), `step_count` (`Sec6/Binomial.lean`: `binomial_tail`; `hit_mass`,
  `p_le_one_of_trialRate`, `scan_ne_fail`). `step_count` was moved after the Dixon helpers.
* Gotcha: `1.5` and `1.50` are different literals (`L13 N 1.5` vs `L13 N 1.50` do not unify);
  `set x := …` does not rewrite hypotheses introduced later — gather `hP` facts before `set`.

## Work done in the twelfth session (continuation)
* Audit **114** `sorryAx` dependents, **86** direct holes (was 122 / 99 at the start of this part).
* Proved (statements unchanged):
  * L3.6(4): `step_fpp_lower`, `step_N` and `step_clean` (both via the second half of (3.2):
    `Params.latBoxPrim_eq_of_dvd(')`, `Bq_det_bound`, `eq_of_cross_eq_zero`, `five_Efun_sq_lt`),
    `step_A0` (from L3.6(2)); `omega_Sbad_le`.
  * `lemma_3_6_4_AcleanSet` (L3.6(4) for the named set `AcleanSet`; `lemma_3_6_4` is now a
    corollary) ⇒ `lemma_4_6_2_cancel_clean` via `PolyCtx.NodeHyp.ancestorHyp`
    (`NodeHyp.jj_chain`, `jj_lt_j`, `Params.chain_step` for disjoint boxes and `4E_q < a*`).
  * L4.6(2): `step_tv` (`Dist.expect_eq_sum_prob`, `prob_eq_sum`, `PolyCtx.Elap`,
    `expect_le_Elap`, `Elap_Elap_eq_E2`), `cancel_count` (`childPrimes_length_mul_log_le`,
    `PolyCtx.f_abs_le`, `Params.M_add_le_N`).
  * L4.4(2) `step_X0a`, `step_bins`; L4.4(1) `step_Xa` (`wt_nonneg`, `wt_le_one`,
    `Params.TunedGood.bounds`, now in `Sec3/Weight.lean`); L4.3 `step_det` (`inLam_rrat`).
  * L3.5(4a) `step_params`, `step_heavy_count` (`changeLevel_eq_of_sigma_eq`).
* Later in the session (audit **112**, **81** direct holes): L3.5(4a) `step_reduce`
  (`w'_eq_weight`, AP window ↔ residue class bijection); L4.4(2) `step_mu`, L4.4(1) `step_mu`
  (from L3.5(3) bounds/comparability, `latBoxPrim_card_ge`, `alg_X_range`, `root_X_range`,
  `TunedGood.admissible`); L4.3 `step_primes` and T6.3 `step_6_3_p23_numeric` (new
  `Asymp/PrimeCount.lean`: `primeCounting_half_ge` from C1, `card_Ioc_filter_prime`;
  `Params.rootPrimes_card_ge`, `card_sqSub_mul_le`, `card_primeFactors_mul_log_le`,
  pure real core `p23_real_ineq`). Gotcha: in long proofs with many `set`s, `linarith` /
  `positivity` / `field_simp` can time out in `isDefEq`; use term-mode lemmas
  (`mul_pos`, `div_le_div_of_nonneg_left`, ...) or move arithmetic to a standalone lemma.
* Then (audit **110**, **79** direct holes): T6.3 `step_6_3_descents` (`DOut.pfail`,
  `pfail_bindD_le`, `pfail_seqList_le`, `SplitOK`/`all_descentTree`: descent splits are proper,
  `side_facts`), and L4.6(2) `tree_local` (in `Sec6/Lemma46Tree.lean`: `DOut.okVal`,
  `pfail_bindD`, `expect_ok_eq_sum/le/le_key`, `nodeTrial_acc`, `rootTrial_acc`,
  `Params.bucket_eq`, `PolyCtx.not_dvd_snd`, `nodeCont`/`algNode_succ`/`rootCont`/
  `descentTree_eq` (definitional unfoldings, keep unification cheap), `pfail_kids_le`,
  `DescCtx.depth`, `algNode_pfail` (induction on the fuel)). The `DOut.pfail` block moved from
  `Step3.lean` to `Lemma46Tree.lean`.
* Then L4.6(2) `cancel_acc` (statement now with `hC`, §9): `trialLoop_prob_ok_le`, `nodeF` /
  `nodeTrial_eq` (definitional), `nodeF_accept_le/eq`, `nodeTrial_prob_accept`,
  `prob_skip_add_accept_le`, `acc_le_core` + pure `acc_arith`, `pass_of_aclean` (all filters of
  the trial pass on `A_clean` when `X_a > 0`: `ancData_eq_anc`, `dvd_f_of_inLam`, `Q0_four_le`,
  `tuned_pow_le`, `alg_X_quarter`). Gotcha: unification of `X.acc v w` with a `trialLoop`
  term can try to evaluate `Ttry` — `unfold acc trialOut` first.
* Next cheap targets (older note): L3.5(4a) `step_reduce` (bijection `weightReps` ↔ `redReps`, needs
  `gcd(z₀′, m′) = 1`), L4.6(2) `cancel_kid`/`cancel_acc`, `tree_local` (program union bound).

## Work done in the thirteenth session
* **L4.6(2) `tree_root_cancel` proved** (`Sec6/TreeRoot.lean`, new; statement unchanged) from `lemma_4_4_2` and three
  proved steps `lemma_4_6_2_root_cancel_acc` (every `a₀ ∈ R_{q₀}` passes all root-trial filters; new `f_range`:
  `f_c̃(a) ∈ [1, ⌊½√N⌋]` on `B̃`), `_count` (`≤ log₂ N` children), `_kid` (child slices; `GoodNode` needs `X0a > 0`).
  `lemma_4_6_2_step_tree` moved to `TreeRoot.lean` (text unchanged); `Lemma46.lean` imports `TreeRoot`.
* **Bug fix (§9):** `cancel_kid`'s `GoodNode` conjunct was unprovable (`E_sk` covers primes only up to
  `y_{s,a} < y(j)`); it now assumes `0 < X_a`, and `tree_node_cancel` restricts children to `X_a > 0`.
  Same-class audit: no other instance.
* Audit: **110** `sorryAx` dependents, **77** direct holes.

## Work done in the fourteenth session (agents in worktrees, cherry-picked)
* **L4.6(2) `cancel_kid` proved** (Opus; statement unchanged): `PolyCtx.NodeHyp.child` (pure: `NodeHyp`
  passes to a child), `Xa_pos_range` (factored out of `pass_of_aclean`), `dvd_f_rq_of_inLam`,
  `Params.Q0_mul_sqrtHalf_le`, `NodeHyp.two_mul_r_le`, `getElem_snoc_cases`, `Side.other_other`.
  `f_zmod_eq`, `dvd_f_childRes` moved from `TreeRoot.lean` to `TreeCancel.lean`. `TreeCancel.lean` is sorry-free.
  Observation: the kids guard `bucket q + 3 ≤ J` is not needed for the child's `r ≤ (J+1)/2`.
* **L4.6(2) `tree_root_bad` depth 1** (Opus; moved to `Sec6/TreeRoot.lean`, statement unchanged): proved from
  `lemma_4_4_2`, `root_cancel_acc`, `cancel_numeric` and 2 sorried steps `root_bad_timeout` (needs `lemma_3_6_2`),
  `root_bad_cross` (same shape as `step_lead`; relies on `n_rat` being `B`-smooth). Helpers: `rootTrial_accR`,
  `accRoot_eq_zero`, `crossP`/`divF`/`crossInd`, `crossP_card_le`, `E2_X0a_crossInd_le`, `rootBad_pt`,
  `root_bad_numeric`.
* **L4.3 `step_skew` proved** (Sonnet 5.5, first trial: correct, sorry-free, ~24 min): `Params.skew_card`
  (≤ 9q/S² skewed residues), `card_class_le`, `block_diam`, `block_card_ge`, `eskew_card_le`, `skew_numerics`.
* Audit: **110** `sorryAx` dependents, **76** direct holes (the §0.4 count excludes the def `factorProgram`).
* The repo's commit-msg hook rejects `Co-Authored-By`/`Claude-Session` lines; commits go without them.
* Worktree agents: `cp -a <main>/.lake/build .lake/` first avoids a full rebuild.

## Work done in the fifteenth session (second agent batch)
* **L4.6(2) `tree_node_bad` depth 1** (Opus; moved to new `Sec6/TreeNode.lean`, statement unchanged; `TreeRoot`
  now imports `TreeNode`): from L4.4(1), `cancel_clean` (`|A_alg ∖ A_clean| ≤ 5L(1.50)`), `cancel_acc` and one
  sorried step `node_bad_timeout` (needs `lemma_3_6_2`, same shape as `root_bad_timeout`). Helpers `nodeTrial_accA`,
  `acc_le_inv`, `NodeHyp.entry_ok`, `nodeBad_pt`, `E2_orient`, `sliceSO_core_nonempty`, `node_bad_numeric`.
* **Shift argument** (Sonnet): `Sec6/ShiftCore.lean` (`shift_core`: lattice shift + L4.2(4) + tails of L4.2(2);
  `shift_prob`, `shift_numeric` (`B ≤ shiftU0`), `two_Y2_lt_Q0`), `Sec6/ShiftSteps.lean` (algebra: `vecSh`,
  `mN_mul`, `deriv_cong`, `f_shift`) ⇒ `step_lead`, `step_deriv`, `root_bad_cross` proved.
  `n_rat` `B`-smoothness: `lemma_3_5_1` + `TunedGood` from `rat_case` (not the `ygrid` window).
* **L4.3 `step_box` proved** (Sonnet): truncated Möbius in `Sec4/BoxCount.lean` (no `Params` dependency).
* Read-only truth check (Sonnet) of `root_bad_timeout`, `root_bad_cross`: both true as stated.
* Audit: **114** `sorryAx` dependents (new helpers on `lemma_4_2_2_tails`), **72** direct holes.
* Model choice (evaluated this session; owner approved the resulting batch): Sonnet 5.5 succeeded on 4/4 well-specified tasks (statement fixed, model proof
  or direct paper argument); use Opus where the decomposition into steps must be designed.
* `cp -a` of `.lake/build` into a worktree did not keep timestamps usable in one case (full rebuild of the chain).

## Next steps
1. L4.6(2) is down to `root_bad_timeout`, `node_bad_timeout` (both need `lemma_3_6_2`, `Sec3/LatticeBox.lean`)
   plus its upstream inputs (L4.4(1,2) steps, L4.2(2) tails). `lemma_3_6_2` unlocks both timeouts.
2. Expand the new T6.3 steps one level: `step_6_3_setup` (chain L4.3 (now `lemma_4_3`, depth 1) → L4.6(2) → L5.1(3) through
   the nested `Dist.bind`s of `setupLaw`; needs a T0.7 step "a `FormField` matching `(C, c)`
   exists" for `CertOK`), `step_6_3_descents` (union bound over `DOut.seqList`; Step 3(b) checks
   from `SplitEvent`), `step_6_3_finish` (the algebraic heart of Step 4).
3. State the refinement: program `phaseP` ≥ abstract phase − `o(1)` (needs the program); then
   `step_6_3` follows from `step_6_3_abstract`.
4. Open, lower priority: input encoding of `Prog.runFuel` (§9); `FormField.Hyp` non-vacuity (T0.7);
   page-level check of Stark/LO.

## Gotchas
* `paper.txt` is a lossy text extraction. Before flagging an error, check the PDF:
  `pdftoppm -f P -l P -r 110 -png paper.pdf /tmp/pg` and view the image.
* Validity proofs of `Dist` programs: use `classical` first, then `repeat valid_step`
  (macro in `Sec6/Descent.lean`); `apply` of `valid_ite` otherwise fails to synthesize the
  classical `Decidable` instance. Plain `exact valid_pure _` on a big `ite` times out in `whnf`
  (the macro uses `with_reducible`).
* Definitions under a `variable (σ : …)` only take `σ` if they use it (`sideList`, `expC`, … do not).
* Don't run `write` and `git add` in the same parallel tool batch.
* Inside long proofs, avoid `positivity`/`nlinarith` on goals with `set` variables that hide big
  terms (`t := m − μ/2`): they hit `isDefEq` timeouts. Give explicit terms (`sq_nonneg t`,
  `mul_le_mul_of_nonneg_left`), then `linarith`. Also write `18 * (a / μ)`, not `18 * a / μ`, if
  `linarith` must use a bound on `a / μ`.
* `set` may fail to abstract a term coming from an unfolded `def` (seen with `CleanSet`'s
  `L13 P.N (-0.14)` and `P.A0clean …`); finish with `convert h' using 2`.
* Big assembly proofs: put pure counting/arithmetic into separate lemmas (`count_final`);
  `set` over goals containing big filters timed out (`whnf`) in the main proof.
* `rw [h] at h'` where `h : v.ι = .one` does not touch `v.toND …` (no syntactic `v.ι`), so
  `cases hι : v.ι` + rewriting hypotheses is safe; `hsl ▸ h` fails when `h`'s type mentions a
  `set` variable — use `have : … := by rw [← hsl]; exact h`.
* `DescCtx.kids_congr rfl …` needs explicit `(X := …) (X' := …)`, else `rfl` unifies `X = X'`.
* Build single files with `lake build IntegerFactorization.<Module>`.
* New files must be imported from `IntegerFactorization.lean`.
* Characters mod `m′`: `DirichletCharacter.fintype` needs `import Mathlib.NumberTheory.DirichletCharacter.Orthogonality`.
  `Finset.filter_ne'` may fail to rewrite through a classical `Decidable` instance; use
  `Finset.sum_congr (by ext; simp)` instead. `Nat.Coprime.mul` does not exist: `Nat.Coprime.mul_left`.
* `lake env lean File.lean` uses the *built* oleans of imports: after editing an imported file
  (e.g. `Dist.lean`), rebuild it first with `lake build`.
* ENNReal ↔ real: `simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]`
  folds sums/products of `ofReal`s (positivity uses hypotheses `0 ≤ x`; unfold `L13` first or give
  `0 ≤ L13 …` as hypotheses).
* `PolyCtx.N` is an `abbrev` for `C.P.N`, but `omega` does not see through it: use
  `show C.P.N ≠ 0; omega`, or `simp only [PolyCtx.N] at *` before `linarith`.
* For sums of indicators, use named defs (`PolyCtx.ind`, `F1`, `F2`, `pTerm`, `qTerm`) instead of
  inline `if`s; otherwise `split_ifs` splits the wrong conditions and elaboration times out.
* `EvParams` facts needing the parameter ladder: `EvParams.of_eventually` +
  `filter_upwards [eventually_LargeN] with N hL P hPN hP` (see `Params.rootPrimes_gt_B`).

## Sonnet drafts: Step 4 length bookkeeping (all UNBUILT, never compiled)
* **Model bugs fixed**: (1) `Setup.Good` now includes `σ.chι j ∈ IchV` (else `CertOK` is about junk
  characters and `finish_cand` is false); (2) `coin p` has no `true` atom of mass `0` (the collector
  `Blind.ofDist`/`FinishSpec` quantifies over all atoms, including zero-weight ones, so accepted
  relations need not satisfy the weight-positivity invariants otherwise). `valid_coin`,
  `coin_map_prob` adapted.
* New files: `Sec6/TreeInvBase.lean` (`OkAll`/`TAcc` combinators moved out of `Step3.lean`),
  `Sec6/TreeBal.lean` (`EntryOK`, `NodePost`, `TreePost`: parity balance of `lv_s(p,t,a)` along
  `AlgNode`/`DescentTree`, `inv_algNode2`, `inv_descentTree2`, `inv_trialLaw2`, core arithmetic
  `bal_core`/`bal_root`), `Sec6/IdealPar.lean` (ideal-level parity of `l_𝔭(Γ)` via `lemma_5_1_1`).
* `Step3.lean`: `step_6_3_finish_cand` assembled; `finish_bookkeeping` = `finish_VA` (proved from the
  above) + `finish_char` (proved from `lemma_5_1_3_char`). Remaining sorry: `step_6_3_xch_bounds`
  (`Q₀ < x_ch/2`, `2M < x_ch/2`; asymptotics on the windows of `K_ch`, `Q₀`, `M`).
* Upstream sorries still used: `lemma_5_1_1` (`len_pOf`), `lemma_5_1_3_char`, `VA'_card_bound`,
  `prop_2_5_1`.
