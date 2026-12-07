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
  - **Remaining in Phase T:** `detB_ceilDivIntC`/`detB_floorDivIntC`, `detB_kappa0C`, `detB_u0C`,
    `detB_lstarC`, `detB_tunedC` (compose; mechanical, Sonnet-appropriate); then
    **`Tuned.detB_tunedC_coarse` (discharge every operand hyp from `Spec` + descent num/den/k
    bounds — the hard ~70%)**; `DescCtx.cst_tunedC` + `finB_tunedC`; rewire `DescCtx.tunedC`
    (`DescentTreeComp.lean:608`) to `Tuned.tunedC`, update its value proof to `out_tunedC`, discharge
    the 3 call-site operand conditions; remove the `tuned` field; then the four gates.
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
