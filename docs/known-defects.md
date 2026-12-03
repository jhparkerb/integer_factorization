# Known defects: work the paper charges and `Factor` did free

`scripts/GlueAudit.lean` walks the code of `Factor` and lists every computation done outside a
charge. The glue audit found the v0 defects below: the paper charges this work, or the run read a
value it never computed. Their fixes were deferred until the planned v1 work was done, and each
finding was covered by a `knownDefect` entry of the glue audit's allowlist, whose reason cited its
class here.

**All classes are fixed.** The glue audit reports 0 known defects, and its allowlist has no
`knownDefect` entry. The mechanism stays: a new deferred v0 defect gets a section here with an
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
  Lemma 5.2's input, and `Factor` passes the form whose `f̃` is the stored `f̃_ι`.
- Constants: `gateS` grew from `100(C+1)(E+1)` to `100(C+d+1)(E+1)` (the two lists held during the
  gate); `gateT` has the slack for the `4d + 5` new operations. `poly_sp` keeps `2^22`, and
  Theorem 1.1's bounds are unchanged.
