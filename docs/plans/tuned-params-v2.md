# Plan: empty `StatedStepCosts` (discharge `tuned` and `params`) — v2

**Supersedes** `tuned-v2-discharge.md`. Branch `v2-tuned` off `main`.

## Status

- **Phase 0 (spike): done.** Found that `tuned`/`params` cannot be discharged while `lnh`,
  `Yfun`, `ygrid` are free window-specified function fields of `Params` (an arbitrary
  window-valued function is not computable). Owner approved the combined refactor.
- **Phase R (function-field refactor): done, green, committed to `main` (`fcab085`).**
  `lnh`, `Yfun`, `ygrid` are now derived defs equal to their `Params.ofN` formulas
  (`FixedPoint.lnDy` / `expFloor` / `expDy` at `P_log`); their windows are the theorems
  `Spec.lnh_spec` / `Spec.Y_win` / `Spec.ygrid_win` (same names → call sites unchanged).
  `Params.ofN` staging collapsed. Build 0/0; Audit, DocRefs, GlueAudit, FactorMap all green.
- **Phase T (discharge `tuned`): in progress on `v2-tuned`.** Evaluator value/cost layer under way
  in `Sec6/TunedComp.lean` (builds green). Committed so far:
  - `ceilDivIntC` / `floorDivIntC` (+ `out`, `ok`, `ceilDivInt_val = ⌈a/b⌉`, `ediv_eq_rat_floor`).
  - `lnhC`: `lnhC_eq` (value bridge `P.lnh x = lnDyNum/2^Plog`), `detB_lnhC` (cost from `detB_lnDyC`
    under `LnFixBound` + `hRh`).
  - `Q0C`: `Q0_eq_rootFloor` (`Q0 = rootFloor (2r₀) ⌊N/4⌋`), `out_Q0C` (under root fuel `hAL`).
  - `ygridC`: `detB_ygridC` (value `= ygridVal = P.ygrid` via `scaleFloor_neg`; cost from
    `detB_expScaleFloorC`) under `ScaleBound`, `ℓ > 0`, `u_cap > 0`.
  - `kappa0C`: reads the stored field `κ0h` as scaled integer `κ0h.num·2^Plog/κ0h.den`
    (`dyadic_scale_eq`, `kappa0C_eq`). **Wrinkle:** for a general `Spec` `P`, `κ0h` is only
    *window*-dyadic (`κ0h_spec`), not `= halfLn2Dy`, so it must be read, not recomputed.
  - Design wrinkles resolved: `(max 1 _ : ℚ)` in `Params.ygrid` elaborates as `max` in ℚ (use
    `Nat.cast_max`); floor exp variants have no pure `out` lemma, values come via
    `detB_expScaleFloorC`/`detB_expFloorC` + `scaleFloor_*`; `ygrid` needs an `ℓ = 0` / `t = 0`
    guard (handled by requiring `ℓ > 0` in `detB_ygridC`).
  - **VALUE LAYER COMPLETE (green, committed):** `out_lnhC`; `u0C` + `out_u0C`
    (`⌈a/(4(b−2^{Plog−1}))⌉`, scale identity); `lstarC` + `out_lstarC`
    (`⌊10 ucap(4u0(b−c)−a)/(4u0·2^{Plog})⌋`, scale identity through `lnh`/`κ0h`);
    `tunedC` + `out_tunedC` (`= Params.tuned X k`). **Key simplification:** `tunedC`'s range guard
    references `P.J`, `P.Y k`, `P.N`, `P.Lgrid` directly in the `if` (free comparisons / loop
    control, like `ttryC`'s guard), so **no separate `JC`/`YC`/`YfunC`/`LgridC` charged evaluators
    are needed** for the value — only `u0C`/`lstarC`/`ygridC`. `out_tunedC` takes the three
    evaluators' `out`-values at `Y_k` as hypotheses (discharged by Coarse).
  - **Cost architecture (mirror `eqTtry`, now understood):** the `eqTtry` field removal spans
    `EqTtryComp.detB_eqTtryC` (per-evaluator DetB, operand hyps) → `EqTtryCoarse.detB_eqTtryC_coarse`
    (discharge all hyps at coarse `E = 2^30 (B+1)²`, `B = (C+3)·16ℓ²`, `ℓ = lg N`; **the hard ~70%**)
    → `DescentCostTree.cst_eqTtryC` (wrap into `.Cst` via `X.Sz`/`X.Num.coarse` + call-site bounds)
    → `SpaceFinDesc.finB_eqTtryC` (space finiteness). `DescCtx.eqTtryC` exposes only `ok` + `out`.
  - **COST DetB LAYER COMPLETE (green, committed):** `detB_floorDivIntC`, `detB_ceilDivIntC`
    (mirror `detB_ceilDivNatC`), `detB_kappa0C` (pow2C+mul+divmod, reuses `detB_floorDivIntC`),
    `detB_u0C` (two `lnhC` `DetB` facts + pow2C + ceilDivIntC; space telescoped via `max`),
    `detB_lstarC` (six sub-`DetB` facts), `detB_tunedC` (compose `u0C`/`lstarC`/`ygridC` `DetB`
    facts + the free guard → `DetB (tunedC …) (P.tuned X k) (tU+tL+tG) (telescoped space)`). Each
    `detB_*` for a composite **takes its sub-evaluators' `DetB` facts as hypotheses** (symbolic
    costs `tX sX …`), so the coarse layer supplies them. Helpers: `prim.detB_{add,mul,divmod,pow2C}`
    (`LapSamplerCost.lean`, uniform `C E²`/`C E`), `Primitives.two_pow_natAbs`, `LapCost.bits_int_le`.
  - **Remaining in Phase T — the hard research tail (`detB_tunedC_coarse`).** The `EqTtry` template
    (`EqTtryCoarse.detB_eqTtryC_coarse`) discharges operand bounds via dedicated
    `scaleBound_eqEighth_coarse` / `scaleBound_ttry_coarse` / `expBound_eqEighth_coarse` lemmas
    (`EqTtryComp.lean:1283–1470`) + `Coarse P (lg N)` (struct `EqTtryComp.lean:646`, built by
    `coarse_of_spec`:669) + `operandE`/`operandB` + `linear_lt_operandE`, then `omega`. For `tuned`
    the analogues **must be built new**:
    * **`LnFixBound`-coarse — DONE (commit `d58f113`).** `Tuned.lnFixBound_gen` and
      `Tuned.lnFixRh_gen` (`TunedComp.lean`, after `detB_lnhC`): for ANY scale `1 ≤ v ≤ u < 2^k` and
      coarse `E` with the single hypothesis `(k+2)*(2*lnPrec P u v + 1) < E`, they produce
      `LnFixBound (lnPrec P u v) u v E` and the rounding headroom `hRh`. Mirrors ParamBComp's
      `lnFixBound_one`/`two` + `lnFixRh_one`/`two` but generic in the scale bit length `k` — so it
      serves BOTH `lnh X` and `lnh Y_k` by instantiating `u,v,k`. The dominating field is `main.den`
      `(2W+1)(u+2^m v+1)^{2W+1} < 2^{(k+2)(2W+1)}`; every field reduces to `omega` on the two atoms
      `k*(2W+1)` and `(2W+1)`. These feed `detB_lnhC`'s `hlf`/`hRh` directly.
    * **Still to do for the ln calls:** a thin `detB_lnhC_coarse` wrapper that, from `1 ≤ x` (⇒
      `x.den ≤ x.num.toNat`) and raw scale bounds, supplies `detB_lnhC`'s hyps via `lnFixBound_gen`/
      `lnFixRh_gen`. NOTE the call sites pass `X* = (num:ℚ)/den`, so `lnhC` sees the REDUCED
      `X.num.toNat`/`X.den` (≤ raw `num`/`den`); the size bounds transfer (reduction only shrinks).
    * **`ScaleBound`-coarse — DONE (commit `137f46f`).** `Tuned.expBound_gen` + `Tuned.scaleBound_gen`
      (`TunedComp.lean`, after `detB_lnhC_coarse`): `ExpBound`/`ScaleBound` at ANY operand sizes
      (`c+1≤2^kc`, `d+1≤2^kd`, `n≤nB`, `n+1≤2^kn`, `an+1≤2^ka`, `ad+1≤2^kad`) under dominating-`E`
      hypotheses. New ingredient vs `lnFixBound_gen`: the series denominator factorial, bounded
      `n! ≤ n^n ≤ 2^{kn·n}` (`Nat.factorial_le_pow` + `pow_le_two_pow`). Helper `expSum_add_pow_le`
      (`expSum+2^W ≤ 2·(2^W(c+1)^n(n+1))`). Still TODO: a `detB_ygridC_coarse` wrapper instantiating
      `scaleBound_gen` for the `ygrid` scale `ygT = -ℓ/(10 ucap)` (bound `expW`/`expM`/reduced
      num/den/`max 1 yk` in terms of `ℓ,ucap,P.Plog`), mirroring `detB_lnhC_coarse`.
    * **descent `num`/`den`/`k` bounds** at the 3 call-site shapes (root `k=2`, alg `k=min(j+2,J)`,
      rational `k=J`), feeding the bit bounds `haE`/`hbE`/`hcE`/`hu0E`/`hlsE`/`hygE`/`hnumE`/`hdenE`.
    * **`ygrid` `ℓ=0` boundary — RESOLVED (recipe; lemma not yet written).** `detB_ygridC` needs
      `0<ℓ` (its value identity uses `scaleFloor_neg`, which needs `t<0`), but the guard allows
      `ℓ*=0`. At `ℓ=0`: `ygT P 0 = 0`, so `(-(ygT P 0)).num.toNat = 0`, `.den = 1`, `expM 0 = 0`, and
      `expSum W 0 1 n = 2^W` (only the `i=0` Taylor term survives — prove via `Finset.sum_eq_single 0`
      with `expTerm W 0 1 0 = 2^W`, `expTerm W 0 1 i = 0` for `i≠0` by `Nat.zero_pow`). Then
      `detB_expScaleFloorC _ true` certifies value `(an·2^W)/(1·expSum) = (an·2^W)/(1·2^W) = an`
      (`Int.mul_ediv_cancel`), and `ygridVal P yk 0 = ⌊an · expDy P 0⌋ = ⌊an · 1⌋ = an` (since
      `expDy P 0 = 2^W/2^W = 1` via `expSumAt P 0 = 2^W`). So both equal `max 1 yk`. Build
      `detB_ygridC_zero` (mirror `detB_ygridC`) + case-split on `ℓstar.toNat = 0` in the assembly.
    * **Coarse `E` — DECIDED.** Reuse `eqTtry`'s `operandE (operandB C ℓ) = 2^30 (operandB+1)^2 ∼ ℓ^4`
      (`ℓ = lg N`). Tuned's worst operand need is `(k+2)(2W+1) ∼ 4ℓ²` (scales `≤ N²` so `k ∼ 2ℓ`,
      `W = lnPrec P.Plog ∼ ℓ` via `Plog_le_lg`), which fits. Keeps the `Cst`-wrapping shared with
      `cst_eqTtryC` at the same descent step.
    * κ0h dyadicity + `0<u0raw` (`10≤u0raw` in the good case) from `Spec`. (still TODO)
    * **the `detB_tunedC_coarse` assembly — composition DONE (commit `84f833b`).**
      `detB_u0C_coarse` (`02e56d1`, bundles two `detB_lnhC_coarse` into `detB_u0C`),
      `detB_lstarC_coarse` (`15a2bbe`, bundles `lnhC`×2 + `kappa0C` into `detB_lstarC`, takes the
      `u0C` fact), and `detB_tunedC_coarse` (`84f833b`, composes `hU`/`hL` + a supplied `hYg` ygrid
      fact via `detB_tunedC`; value `P.tuned X k`). The ygrid `ℓ*=0` split is kept OUT of
      `detB_tunedC_coarse`: it takes `hYg` as a hypothesis, built by the caller from
      `detB_ygridC_coarse` (ℓ>0) / `detB_ygridC_zero` (ℓ=0) + `.of_eq (by rw [ygridVal_eq])`.
      **What REMAINS (the wiring, to delegate):** discharge `detB_tunedC_coarse`'s ~25 bit-bound
      hypotheses from the `DescCtx` `Num`/`Sz`/`Spec` context at `E = operandE(operandB C ℓ)`
      (reduced↔raw num/den: reduction only shrinks, so raw `num,den ≤ N²` give the reduced bounds),
      build `hYg` with the `ℓ*=0` split, wrap into `cst_tunedC` (+ `finB_tunedC`) mirroring
      `cst_eqTtryC`, rewire `DescCtx.tunedC`, remove the field, gates.
  - **Then:** `DescCtx.cst_tunedC` + `finB_tunedC`; rewire `DescCtx.tunedC` (`DescentTreeComp.lean:608`,
    currently `polyLogC (sc.tuned N) (P.tuned (num/den) k)`) to `Tuned.tunedC`, value via `out_tunedC`,
    discharge the 3 call-site operand conditions; **remove the `tuned` field**; four gates.
- **COST WIRING LANDED (green, 6 commits `52ab8de`→`03222ca`, delegated + verified 2026-12-06).**
  The analog of eqTtry commit `c4cd5c0`: `TunedCoarse.lean` (`Tuned.Coarse`, `detB_tunedC_discharge`,
  `detB_tunedC_ctx` — `tunedC` is `DetB` at value `P.tuned X k`, time `2300(ℓ+1)²·C·E²`, space
  `42(E+1)+2CE`, `E = operandE(operandB C ℓ)`, `Lx=2ℓ`, `Ly=ℓ`); `Num.tuned_coarse` (new `Num` field
  from `Spec`/`LargeN`); `Tuned.unitTime = 2^74(ℓ+1)²(B+1)²`, `unitSpace = 100·E`; `cst_tunedC`
  (`.Cst` on `Tuned.tunedC` under `hS`/`hX`/`Xr.den ≤ N`); `finB_tunedC` (+ 8 new `finB_*` leaves).
  Build 0/0, `main` untouched.
  - **BUG FIXED (cost-soundness) + AUDIT OWED (final phase).** The old `tunedC` evaluated `ygridC`
    at `ℓ* = (ℓstar X k).toNat` *unconditionally*; when the guard fails `ℓ*` is unbounded, so the
    `expDy` series length (hence cost) is not polylog. Fix (`52ab8de`): split the guard into
    `TunedIn` (`2≤X≤N, 2≤k≤J, 4≤Y k`) before `u0C`/`lstarC`, then `TunedOut` (`10≤u0, 0≤ℓ*≤Lgrid`)
    before `ygridC`; sentinel `(10,0)` otherwise. `tuned_eq` proves this equals `Params.tuned`
    (whose spec already carries the same guard + sentinel), so the value is unchanged — verified.
    `out_tunedC` is gone; value now comes from `detB_tunedC` + `tuned_eq`. **Same-class audit for
    the final phase:** sweep every charged `Comp` evaluator for a cost-unbounded sub-op (`expDy`/
    series/iterate/fuel) evaluated *outside* the range guard that bounds it.
  - **REMAINING — the rewire (item 5, atomic multi-file; agent's verified map):** replace
    `DescCtx.tunedC`'s body (`DescentTreeComp.lean:608`) with `Tuned.tunedC ... (2*lg N) (lg N)`.
    (1) *Cost constants:* add `Tuned.unitTime`/`unitSpace` where `EqTtry.unitTime/unitSpace` already
    thread — `trialA`/`nodeFr` (`DescentCostTree`), root-trial `a`/`nodeFr` (`DescentCostRoot:234,262`),
    `nodeU` polynomial bounds (`DescentCostBound:180+`). (2) *Value layer:* `out_tunedC` consumers
    (`TreeAccC:73,128,129,205,208`; `RootTrialC:189`; `NodeTrialC:249`; `TreeLocalC`; `TreeInvC:304,503`)
    rewritten to thread `Spec`/`LargeN`/`Coarse`/`0<den≤N` (old was `rfl`). (3) *Small:* `finB_step`
    macro rule for `Tuned.finB_tunedC`; delete/replace `StatedStepCostsExact.lean:35`; drop
    `@[stated_cost tuned, glue_ledger …]` (`DescentTreeComp.lean:606`). Tree is RED until all done.
- **Phase P (discharge `params`): not started.**

## Locked design — the value machinery (verified)

All arithmetic is on integer numerators at scale `2^{P_log}`, exactly as `EqTtryComp.lean`
works with `expDy`. Key bridges:

- `lnh x = lnDy P_log x`, and for `x ≥ 1`, `lnDy_eq_num`:
  `lnDy P x = (lnDyNum P x.num.toNat x.den : ℚ) / 2^P`. `Primitives.lnDyC` computes `lnDyNum`
  via `detB_lnDyC` (operand bound: `LnFixBound (lnPrec P u v) u v E`, plus `hRh`).
  Precedent: `Sec6/ParamBComp.lean:1355–1384` builds these for `N` and `u1/v1`.
- `κ̂₀ = halfLn2Dy P_log` is a **stored field** `P.κ0h` (read, not recomputed).
- `Yfun j = expFloor P_log ((3/4)^j ℓ_Q)`, `ℓ_Q = lnh (max 2 Q0)`; `expFloorC` / `detB_expFloorC`.
- `ygrid k ℓ = ⌊(max 1 (Y k)) · expDy P_log (−ℓ/(10 ucap))⌋₊`; `expScaleFloorC` at a negative
  argument, `detB_expScaleFloorC` (bound `ScaleBound`).
- `Q0 = findGreatest (q ↦ 4 q^{2 r0} ≤ N) N = ⌊(N/4)^{1/(2 r0)}⌋`-shape → `rootFloorC (2 r0)`
  / `detB_rootFloorC` (value lemma: identify `findGreatest` with `rootFloor`).
- `J = min{j : (3/4)^j ℓ_Q ≤ ℓ_B + 1}`, `ℓ_B = lnh (max 2 B)` → a bounded overwrite loop over
  §2.1 `mul` (the `eH0C` / `eH0Pass` pattern, `Sec6/DescentTreeComp.lean:616`), fuel = a `J`
  upper bound (`Params.grid_size`).
- `u0raw X k = ⌈lnh X / (4 (lnh (Y k) − 1/2))⌉`, `ℓstar X k = ⌊10 ucap (lnh (Y k) − κ̂₀ −
  lnh X/(4 u0raw))⌋`: dyadic ceil/floor-division of scaled integers by one `divmod` and a
  conditional `add` — the `Primitives.ceilDivNatC` pattern (`EqTtryComp.lean:58`), generalised to
  signed operands (`ceilDivIntC` / `floorDivIntC`).

No new fixed-point primitive is needed. The new Comp defs are the `ceilDivIntC`/`floorDivIntC`
wrapper and the `JC` bounded loop; everything else composes existing routines.

## Phase T — files and obligations (on `v2-tuned`)

New file `Sec6/TunedComp.lean` (import `ParamBComp` + `AuditAttr`, mirror `EqTtryComp.lean`),
namespace `IntegerFactorization.Tuned`. Build bottom-up; each evaluator gets `def`, `ok_`, and a
`DetB` lemma taking an operand-size hypothesis, plus a value lemma to the `Params` def:

1. `lnhC P x` (keystone) — `lnDyC` wrapper; `detB_lnhC` from `detB_lnDyC`; value `= P.lnh x`.
2. `Q0C P` — `rootFloorC`; value `= P.Q0`.
3. `JC P` — bounded `mul` loop; value `= P.J`.
4. `YC P k` — branches on `JC`; `lnhC`→`ℓQ`, `expFloorC`→`Yfun`; value `= P.Y k`.
5. `ygridC P k ℓ` — `expScaleFloorC`; value `= P.ygrid k ℓ`.
6. `u0C` / `lstarC` — the dyadic divisions; values `= P.u0raw` / `P.ℓstar`.
7. `tunedC P X k` — the range guard + `(u0.toNat, ygridC k lstar.toNat)` / sentinel; value
   `= P.tuned X k` (`out_tunedC`), cost `detB_tunedC`, space `finB_tunedC`.
8. `Tuned.Coarse` / `coarse_of_spec` — the operand-size bundle discharging every evaluator's
   hypothesis (`LnFixBound`, `ScaleBound`, root/loop fuel, division operand bits) from
   `Params.Spec` + the descent-tree bounds on `num`, `den`, `k`. **This is the hard ~70%**
   (template: `EqTtry.Coarse` / `coarse_of_spec`).

Then (Sonnet-appropriate):
- `DescCtx.cst_tunedC` (time, from `detB_tunedC`) and `DescCtx.finB_tunedC` (space); rewire
  `DescCtx.tunedC` (DescentTreeComp.lean:608) to `Tuned.tunedC`; discharge the call-site operand
  conditions; remove the `tuned` field from `StatedStepCosts`.
- Gates: Audit (`tuned` off `polyLogCharges`; one field `params`), GlueAudit (classify the new
  free ops via `rPrec`/`rExpArg`), DocRefs, FactorMap (re-pin + header bump).

## Phase P — discharge `params` (empties the class)

`paramsC` returns `Params.ofN N`'s **finite** fields only; the three former function fields are
already derived defs, computed on demand at each use site under its own charge (the evaluators of
Phase T: `lnhC`, `YC`/`YfunC`, `ygridC`). Prove the finite record is computed from primitives
(scalar routines of `FixedPointRoutines` + `ParamBComp` chain), remove the `params` field. Then
`StatedStepCosts` is empty: delete the class, `#audit_stated_costs`, and the `sc` hypothesis;
`Theorem_1_1` takes `Primitives` + `ClassicalInputs` only. Tag v2.

## Execution

`v2-tuned` off `main`; coordinator (Opus 4.8) or self-fork for the value/cost proofs and
`Coarse`; Sonnet for rewiring, docs, gates. **No Fable or Opus 5/5.5 agents.** One background
waiter per build (`tail -f /dev/null --pid`); bounded build-fix loops; red-green on every `DetB`.
`main` stays green; ff-merge only a green, field-removed result. No push until authorized.
