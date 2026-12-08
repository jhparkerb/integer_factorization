# Known defects: work the paper charges and `Factor` did free

`scripts/GlueAudit.lean` walks the code of `Factor` and lists every computation done outside a
charge. The glue audit found the v0 defects below: the paper charges this work, or the run read a
value it never computed. Their fixes were deferred until the planned v1 work was done, and each
finding was covered by a `knownDefect` entry of the glue audit's allowlist, whose reason cited its
class here.

**All V classes are fixed, and so is F1.** The glue audit reports 0 known defects, and its
allowlist has no `knownDefect` entry. The class F1 (last section) is outside the glue audit's
reach (it is about values inside charges, which the audit lists as ledger lines without auditing
them); with `params` and `tuned` discharged in v2, it is now fixed as well. The mechanism stays:
a new deferred v0 defect gets a section here with an
HTML anchor `v-x` and `knownDefect` entries whose reasons cite it
(`v0 defect V-X …; docs/known-defects.md#v-x`); the audit counts and lists them apart from the
allowed findings, as a warning, on every run, and fails on an entry that covers nothing.

The fix was the same for every class. The paper states no cost for this arithmetic, so by the
`docs/costs.md` §C convention it is §2.1 arithmetic at §2.1 cost: compute the value once with the
§2.1 primitives (`(prim.mul a b).run`, `(prim.add a b).run`, `prim.subC`, `(prim.divmod a b h).run`,
…) bound into the run with `>>=ᶜ`, read it where it is used, and repair the value lemmas, the
`finB_*` lemmas and the cost lemmas. The bit-length and comparison tests stay uncharged
(`docs/costs.md` §A).

The sections below record each class (V-B … V-F): what the run did free, and how it was fixed.

<a id="v-b"></a>
## Operands of primitives computed outside a charge (V-B), fixed

The bounds of several draws and one matrix height were computed by free arithmetic before they
were passed to a primitive: `G + 1` (`Params.gboxProp`), `N − 1` (`PhaseC.drawZC`), `2 K_i + 1`
(`DescCtx.boxPropC`), `x_ch` and its halves (`Primitives.chProp`, `Primitives.chBody`), and
`D_row = R_tot − 3` (`PhaseC.step45C`).

Fixed in commit 078142f: each is computed once by charged §2.1 primitives and passed down; the old
laws are stated at the bounds the primitives compute. Constants forced by the extra cost: Steps 4–5
and `drawZC` gained additive terms, `4C` and `10C` polylog constants, and `p1` doubled.

<a id="v-c"></a>
## Duplicate primality decision in the character sampler (V-C), fixed

After the §2.1 AKS test had returned `b = decide (Nat.Prime ℓ)`, `chBody` decided `ℓ.Prime` again,
free, to obtain the `Fact ℓ.Prime` that `chPrime` needs.

Fixed in commit 3db0858: `DetCost.runSpec` returns the primitive's value with the proof that it is
that value, so `chBody` takes the `Fact ℓ.Prime` from the AKS charge. The charge is the same as
`DetCost.run`'s.

<a id="v-d"></a>
## Step 4 read the global list of primes (V-D), fixed

`yC` iterated over `Phase.primesB`, the primes `p ≤ B` as a mathematical list, instead of the list
Step 2 enumerated and stored.

Fixed in commit d6025c2: `yC` and `yzComp` take the stored list (`step45C` passes it); the value and
cost lemmas take its equality with `primesB` (`SetupOKAll`, `Step45Hyp`).

<a id="v-e"></a>
## The moduli `3^{2^k}` of Lemma 5.2 computed outside a charge (V-E), fixed

The algorithm of Lemma 5.2 (`prim.sqrtC`, PDF pp. 43–44) works modulo `(3^{2^k}, f̃_ι)`. `kC`
computed `3, 3², 3⁴, …, 3^{2^K}` by charged `mul` but kept only the last power; every reduction
`mod3C` then divided by `3 ^ n` computed free, `balStepC` subtracted `3 ^ N` computed free, and
`chainC`, `chainPass`, `newtonPassC` and `sqrtC` formed their moduli free.

Fixed in commit 3ba626b: `kC` keeps the table `[3^{2^0}, …, 3^{2^K}]` (`pow3Table`) its passes
compute, `sqrtC` holds it, and `chainC`, `chainPass`, `newtonPassC`, `newtonC` and `finalC` read
their moduli from it; `mod3C`, the Sec6/ZPolyComp.lean routines and `balStepC` take the modulus
itself. The value lemmas are stated at the modulus `3^n`. `detB_kC`'s space grew from
`10(B+3) + 2C(B+2)` to `20(B+3) + 2C(B+2)` (the table, `≤ 2^{K+2} + K` bits); `sqrtSpaceConst`
and `sqrtTimeConst` absorb it, and `lemma_5_2_alg` and Theorem 1.1's bounds are unchanged.

<a id="v-f"></a>
## The coefficient vectors `c(c̃)` and the coefficients of `f̃_ι` were never computed (V-F), fixed

Lemma 4.2(1) (PDF p. 28) sets `c(c̃) := c̄ + 3c̃` with `c̄ = (h̄₀, …, h̄_{d−1}, M + 3W + 1)`, and
Definition 6.1 Step 1 (PDF p. 45) sets `f_ι := f_{c̃(ι)}`; the polynomial
`f̃_ι(X) = X^d + ∑_{i<d} c_i c_d^{d−1−i} X^i` (Section 4) is used by Step 1's gate, the character
sampler (Step 2) and Lemma 5.2 (Step 4). No step computed either: `PolyCtx.cd`, `PhaseC.cfN`,
`DescCtx.cds`, `DescCtx.cf` and `Phase.cdS` read `c̄_i + 3c̃_i`, and `PolyCtx.ftil` and
`FormField.flist` the products and powers of `f̃`, without a charge, and the `Sized` instance of
`Setup` counted `c̃` alone.

Fixed: Step 1 computes both once, charged, and the setup stores them.
- `gateSideC` (Sec6/PhaseSetupC.lean), Step 1 on side `ι`, first runs `coeffC` (`M + 3W + 1` by
  `mul`, `add`, `add`, then `c_i = c̄_i + 3c̃_i` by `mul`, `add` per index) and `ftilC` (the
  coefficients `c_k c_d^{d−1−k}` by `mul`, with the power of `c_d` carried), then the gate.
  `out_coeffC` and `out_ftilC` give their values; `detB_coeffC` and `detB_ftilC`
  (Sec6/SetupGateC.lean) their costs. The plan placed `f̃_ι` in Step 2; it is computed in Step 1
  because Step 1's gate already evaluates `f̃′_ι` (PDF p. 45).
- `Setup.storedBits`, the `Sized` instance of `Setup`, counts `c⁽¹⁾`, `c⁽²⁾` and the coefficient
  lists of `f̃_1`, `f̃_2`; `bitsU` (Sec6/SetupCostC.lean) bounds them, and `ev_bits` now uses
  `(lg N + 1)³ L_N(1/3, 18) ≤ L_N(1/3, 18.2)`.
- The readers keep their names as the names of the stored values. The glue audit accepts them by
  `setupStored` entries, checked by `setupStoredOk` against what `Setup.storedBits` reads, with its
  own self-test. `FormField.flist` at `sqrtC` is an `allow` entry: it is
  Lemma 5.2's input, and `Factor` passes the form whose `f̃` is the stored `f̃_ι`. The same
  holds for the leading coefficient `FormField.cd` that `sqrtC` hands to `gamC`: it is the
  stored `c_{ι,d}`, and the products `c_d a_ν` the schedule needs are charged, one `mul` per
  pass of `gamPassC` (costs.md §C, the `Γ̃(X) mod f̃` row).
- Constants: `gateS` grew from `100(C+1)(E+1)` to `100(C+d+1)(E+1)` (the two lists held during the
  gate); `gateT` has the slack for the `4d + 5` new operations. `poly_sp` keeps `2^22`, and
  Theorem 1.1's bounds are unchanged.

<a id="held-uncounted"></a>
## Audit: data held across a bind but not counted by its `Sized` instance

A value a later step reads is held across the bind that passes it, and the bind's space counts it
by the value's `Sized` instance. V-F was one case: the setup's instance did not count `c⁽ι⁾` or
`f̃_ι`. The same class was audited for every type with its own `Sized` instance that `Factor`'s
run holds (types built from `×`, `Option`, `List` and `Fin n → α` are counted entry by entry by
the generic instances of CostModel.lean). Nothing uncounted was found.

| Type held | Instance | Fields read later | Check |
|---|---|---|---|
| `Params` (the record, Steps 0–5) | `Params.storedBits` | the stored numbers; the derived functions `lnh`, `Yfun`, `ygrid`, `Efun`, `Tfun` (defs, not stored fields) only inside charges (§B rows) | glue audit, `uncounted` |
| `Setup` (Steps 1–5) | `Setup.storedBits` | `C`, `c₁`, `c₂`, `ch₁`, `ch₂`, and through `C` the `PolyCtx` fields `g₀`, `g₁`, `hbar` (`PolyCtx.P` is the record above) | glue audit, `uncounted` |
| `DescCtx` (`Setup.X`, descent trees) | none of its own: `Setup.X` builds it from the counted `C`, `c₁`, `c₂` | `C`, `c₁`, `c₂` | by hand |
| `NodeOut`, `TreeOut` (descent outputs) | all fields (the side of a node is the leading `1` bit) | all | glue audit for projections; by hand for reads by `match` |
| `DOut`, `TrialStep`, `TrOut` (outcomes) | tag bit plus the payload of each constructor | the payloads, by `match` | by hand |
| `ℤ[X]` (Step 4), `Polynomial (ZMod 3)` (`h₀`), `ZMod 2`, `Bool`, subtypes | coefficients `0, …, natDegree`; `2(deg + 1)`; one bit; one bit; the value | all | by hand |

The glue audit now checks the first rows mechanically: every non-class projection of `Params`,
`Setup`, `PolyCtx`, `NodeOut` or `TreeOut` read in `Factor`'s code must be used by that type's
`Sized` instance, unless it returns a proof. Its blind spot: a field read by `match` or `casesOn`
is not a projection, so the outcome types and the `match` reads of `NodeOut` and `TreeOut` stay a
manual check (rows above).

<a id="f1"></a>
## Lemma 2.8 quantities charged as exact roundings of real numbers (F1), fixed

Lemma 2.8 (PDF p. 12) states that the quantities of Definition 2.7 are computable in
`(ln N)^{O(1)}` bit operations and space, and its proof (pp. 12–13) computes them by fixed-point
arithmetic: `ln` by the `atanh` series with `ln 2`, binary search on cubes and fourth powers,
rounding to `2^{−30}ℤ`, exponentials to relative error `2^{−P_log}` followed by an integer ceiling
or floor. Definition 2.7 only asks for values in rounding windows (`Params.Spec`: `expWin`,
dyadic errors `2^{−25}`, `2^{−20}`, `2^{−P_log}`). The code charged these quantities as single
`(ln N)^{O(1)}` steps (the v1 stated-cost fields `params`, `smoothnessBound`, `eqTtry`, `tuned`)
whose values were exact roundings of real numbers: `Params.ofN` (Params/Exists.lean) took
the floor-roundings `⌊x 2^k⌋/2^k` of `ln N`, `ln ln N`, `Λ_{1/3}`, … and `⌈exp x⌉`, `⌊exp x⌋` of real
arguments, `Efun` (`E_q`) was `8⌈exp(·)⌉`, and `Tfun` was the exact `TtryLo`. An exact floor or
ceiling of a transcendental number is computable, but no polylogarithmic bound on its cost is
known in general (it depends on how close the number is to an integer), so the charges priced
values that the paper's algorithm does not compute and that are not known to be computable at
that price. The paper's algorithm returns some value in each window, which is all the proofs
use. The same class appeared outside Lemma 2.8 at `sTil` (Sec6/RadiusDraw.lean), the exact
nearest rounding of `Ŝ(a)/Ẑ₁` (the paper rounds the value "evaluated to error `2^{−5P}`",
p. 30); that one is fixed: `sTil` is computed in fixed point by `radiusSearchC`
(`docs/DEVIATIONS.md` (radius-fixedpoint)).

Fixed so far:
- `e_{H₀}(p)` (field `eH0`, removed). Its value `Params.eH0` was already exact integer arithmetic;
  the charge is replaced by the computation `DescCtx.eH0C` (§2.1 `mul` in an overwrite loop,
  `out_eH0C`, `cst_eH0C`: `≤ lg N` units; `docs/costs.md` §B, `docs/DEVIATIONS.md` (eh0-repeated-mul)).
- The values. `Params.ofN N` (Params/Exists.lean) is now the record the paper's fixed-point
  algorithm returns: `ln N`, `ln ln N` at `P₀ = 2⌈log₂ b⌉ + 80` and the roots on the `2^{−30}`
  grid (Params/Computed.lean), `ln̂ = FixedPoint.lnDy P_log`, `κ̂₀ = halfLn2Dy P_log`, and every
  integer rounding of an exponential, `E_q` and `T_try` from `FixedPoint.expDy`
  (Params/FixedPoint.lean, `docs/DEVIATIONS.md` (ln-precision), (fixedpoint-precision)). `Params.ofN_spec` is proved from
  their error analysis (`lnDy_err`, `expDy_err`, `rootDy_err`, …).

- The two series. `Primitives.expSumC` and `Primitives.atanhSumC` (Sec6/FixedPointComp.lean)
  compute `FixedPoint.expSum` and `FixedPoint.atanhSum` by §2.1 `pow2C`, `mul`, `divmod`, `add`
  (`detB_expSumC`, `detB_atanhSumC`: time `O((W + n) E²)`, space `O(E)` for operands below
  `2^E`).
- The scalar routines built on the two series (Sec6/FixedPointRoutines.lean), each returning
  exactly its `Params/FixedPoint.lean` value, with a `DetB` cost polynomial in the precision and
  the operand bit bound `E`: `log2FloorC` (`⌊log₂(u/v)⌋` with `2^m`, by the halving loop),
  `roundDyC`, `lnFixC`, `lnDyC`, `halfLn2DyC` (`κ̂₀`), `rootFloorC`, `rootDyC`, `reduce2C`
  (a dyadic in lowest terms, which the `num`/`den` of `lnDy`'s and `expDy`'s argument need) and
  `expCeilC` / `expFloorC` (`⌈expDy P t⌉`, `⌊expDy P t⌋` for `t ≥ 0`). `rootFloorC` is the paper's
  binary search on `k`-th powers (PDF pp. 12–13), `L` passes of one `divmod`, one `add` and `k`
  `mul`, in place of `FixedPoint.rootFloor`'s `Nat.findGreatest`.
- `smoothnessBound` (`B = B(N₂)`, field removed). `Primitives.paramBCore`
  (Sec6/ParamBComp.lean) composes the scalar routines above into the chain of the proof of
  Lemma 2.8, and `Primitives.findDivC` runs it in place of the charge: value
  `(Params.ofN N₂).B` (`ParamB.BVal_eq`), cost `Primitives.detB_paramBCore` — time
  `2^64 (C E⁸)`, space `2^32 ((C+1) E³)` for `N_alg < N₂ < 2^E` (`docs/costs.md` §C,
  `docs/DEVIATIONS.md` (paramB-cost); the bound is polylogarithmic, and not of the departed field's
  `C (lg N₂)^C` shape, which at `C = 1` no computation of `B` can meet).
- `E_q` and `T_try` are no longer record fields that may hold any function in their windows:
  `Params.Efun` and `Params.Tfun` are derived from `P_log`, `L̂₁`, `Λ̂_{1/3}` by `eqEighth` and
  `ttryVal` (Params/Values.lean), and `Spec.E_win`, `Spec.Ttry_win` are theorems.

Fixed in v2 — the remaining charges `E_q`/`T_try`, `params` and `tuned`:

- `E_q`, `T_try` (the former `eqTtry` charge, gone). `DescCtx.eqTtryC` computes both from the
  §2.1 primitives (`EqTtry.eqEighthC`, `EqTtry.ttryC`): `sqrtDy` is the binary search at `k = 2`
  (`FixedPoint.rootFloor_two`, `FixedPoint.sqrtDy_eq_rootFloor`) and the scaled roundings
  `⌈a·expDy P t⌉`, `⌊a·expDy P t⌋` for a rational `a ≥ 0` are `Primitives.expScaleCeilC`,
  `Primitives.expScaleFloorC`. `DescCtx.eqTtryC` takes the rational `2` or `11/4` and returns
  `Params.TtryQ` (`Params.Ttry_two`, `Params.Ttry_root` identify the two values with Definition
  4.5's `T_try`). The operand-size chain is a bit bound `E` for every operand, derived from
  `Params.Spec` via `EqTtry.Coarse`/`EqTtry.coarse_of_spec`; the step is charged
  `DescCtx.cst_eqTtryC` (time, from `EqTtry.detB_eqTtryC`) and `DescCtx.finB_eqTtryC` (space).
- `params`. `Primitives.paramsCoreC N` (Sec6/ParamBase.lean) computes the stored fields of the
  record `Params.ofN N` from the §2.1 primitives, with the polylogarithmic cost `detB_paramsCoreC`
  (Sec6/ParamsCostC.lean): time `2^69 (C E⁸)`, space `2^32 ((C+1) E³)` for `N < 2^E`. The three
  derived functions — `lnh : ℚ → ℚ`, `Yfun : ℕ → ℕ`, `ygrid : ℕ → ℕ → ℕ` — are not returned (a bit
  computation cannot return a function); each use site evaluates them on demand under its own
  charge, by `Tuned.lnhC` and `Tuned.ygridC` (Sec6/TunedComp.lean), with the space bounds
  `finB_lnhC`, `finB_ygridC` (Sec6/SpaceFinDesc.lean). The classical `decide (Params.ofN N).Valid`
  that `paramsCoreC` also returns rides free through a glue-audit oracle entry (`paramsTailC`,
  cost `detB_paramsTailC`); that allowance lives in the glue-audit allowlist, not in this class.
- `tuned`. `Tuned.tunedC` (Sec6/TunedComp.lean) computes `Params.tuned` — the pair `(u₀, ygrid)`
  — from the §2.1 primitives (`Tuned.u0C`, `Tuned.lstarC`, `Tuned.ygridC`) inside its range
  guards, with cost `detB_tunedC`. `Q₀` is `Tuned.Q0C` (the binary-search root `rootFloorC` at
  `k = 2 r₀`, in place of the `Nat.findGreatest`), `J` is a derived parameter computed by
  `paramsCoreC`, and the `ygrid` reciprocal branch (`expDy` at a negative argument) is covered by
  `Primitives.expScaleFloorC`.

With `params` and `tuned` discharged, the `StatedStepCosts` structure was removed, so
`Theorem_1_1` takes only `Primitives` and `ClassicalInputs` (v2). Nothing of this class stays
open: every Definition 2.7 / 4.5 quantity is computed from the §2.1 primitives with a proven
polylogarithmic cost, returning an in-window value, not an exact rounding of a real.

