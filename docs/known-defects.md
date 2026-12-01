# Known defects: work the paper charges and `Factor` does free

`scripts/GlueAudit.lean` walks the code of `Factor` and lists every computation done outside a
charge. The findings below are v0 defects: the paper charges this work, or the run reads a value it
never computed. Their fixes are deferred until the planned v1 work is done. Each finding is covered
by a `knownDefect` entry of the glue audit's allowlist, whose reason cites its class here; the
audit counts and lists these apart from the allowed findings, as a warning, on every run, and fails
on an entry that covers nothing.

The fix is the same for every class. The paper states no cost for this arithmetic, so by the
`docs/costs.md` §C convention it is §2.1 arithmetic at §2.1 cost: compute the value once with the
§2.1 primitives (`(prim.mul a b).run`, `(prim.add a b).run`, `prim.subC`, `(prim.divmod a b h).run`,
…) bound into the run with `>>=ᶜ`, read it where it is used, and repair the value lemmas, the
`finB_*` lemmas and the cost lemmas. Where the existing bound has slack the downstream statements
stay as they are; where a constant must change, it changes and the ripple is followed. The
docstring of each changed definition and the matching `docs/costs.md` §C row change with it. The
bit-length and comparison tests stay uncharged (`docs/costs.md` §A). Once a class is fixed, the
glue audit lists none of its findings and its `knownDefect` entries are removed.

Each class has a short ID (V-B … V-F), which the glue audit's reasons cite. Each table lists a
class's findings: the site (the definition of `Factor`'s code) and the op (the constant computed
free there), as the glue audit prints them.

<a id="v-b"></a>
## Operands of primitives computed outside a charge (V-B)

The bounds of several draws and one matrix height are computed by free arithmetic before they are
passed to a primitive.

| Site | Ops | Computed free |
|---|---|---|
| `Params.gboxProp` | `HAdd.hAdd@Nat` | the bound `G + 1` of `u ∼ Unif({0,…,G})` (Sec6/GboxDraw.lean; PDF p. 32) |
| `PhaseC.drawZC` | `HSub.hSub@Nat` | the bound `N − 1` of `z_m ∼ Unif({1,…,N−1})` (Sec6/PhaseTrialC.lean; PDF p. 45) |
| `DescCtx.boxPropC` | `HAdd.hAdd@Nat`, `HMul.hMul@Nat` | the bounds `2 K_i + 1` (Sec6/DescentTreeComp.lean; PDF p. 24) |
| `Primitives.chProp` | `HDiv.hDiv@Nat`, `HSub.hSub@Nat`, `Params.xch` | `x_ch` and `x_ch − ⌊x_ch/2⌋`, on every proposal (Sec6/CharSampler.lean) |
| `Primitives.chBody` | `HAdd.hAdd@Nat`, `HDiv.hDiv@Nat`, `HSub.hSub@Nat`, `Params.xch` | `x_ch`, `x_ch − ⌊x_ch/2⌋` and `⌊x_ch/2⌋ + 1`, on every proposal (Sec6/CharSampler.lean) |
| `PhaseC.step45C` | `HSub.hSub@Nat` | the matrix height `D_row = R_tot − 3` (Sec6/PhaseC.lean) |

`Params.latBounds`, by contrast, charges its `2h + 1`. The record stores `K_ch`, and
`x_ch = 2^{K_ch}` is not stored (PDF p. 12: "representing `x_ch = 2^{K_ch}` by `K_ch`"). `capsC`
computes `D_row` by `add` and drops it, and `step45C` recomputes it from `R_tot`.

Fix:
- `G + 1`: compute it once by `(prim.add P.G 1).run` before the two draws.
- `N − 1`: `prim.subC`.
- `2 K_i + 1`: `mul` and `add`, as `Params.latBounds` does.
- `x_ch`: compute `h = 2^{K_ch − 1}` (which equals `x_ch − ⌊x_ch/2⌋ = ⌊x_ch/2⌋` for `K_ch ≥ 1`;
  `Params.Spec` must give that bound) with `prim.pow2C` (Sec6/LatticeDraw.lean, `k` doublings by
  `mul`), once per character draw in `chDraw` outside the `capLoop`, and pass it down; `h + 1` by
  `add`. The proposal's bound `≤ L_N(1/3, 6)` has slack, since the AKS term `Λ¹¹` dominates. The
  cost proofs are in Sec6/CharCost.lean (`ebnd_chProp`, `ebnd_chPrime`), Sec6/CharCostL.lean and
  Sec6/CharDrawCost.lean; the law in Sec6/CharLaw.lean and Sec6/CharStep2.lean; the space in
  Sec6/SpaceFinPhase.lean.
- `D_row`: charge `prim.subC`, or keep the value `capsC` computed.

<a id="v-c"></a>
## Duplicate primality decision in the character sampler (V-C)

| Site | Op | Computed free |
|---|---|---|
| `Primitives.chBody` | `Nat.decidablePrime` | whether `ℓ` is prime, decided a second time (Sec6/CharSampler.lean) |

After the §2.1 AKS test has returned `b = decide (Nat.Prime ℓ)`, `chBody` decides `ℓ.Prime` again
(`if hpr : lz.toNat.Prime`), free, to obtain the `Fact ℓ.Prime` that `chPrime` needs.

Fix: the branch reads the AKS result. For example, a step returns the AKS value together with its
specification: `DetCost`'s value is fixed by its type, so
`Comp.charge (prim.aks n h).time (prim.aks n h).space ⟨_, rfl⟩` has value
`{b // b = decide (Nat.Prime n)}`, with a `Sized` instance for the subtype that counts the value's
bits; then `if hb : b.1 then haveI := Fact.mk (…) …`. Any construction does if the glue audit
shows no free primality decision and the charge is exactly the AKS primitive's.

<a id="v-d"></a>
## Step 4 reads the global list of primes (V-D)

| Site | Op | Read without being computed |
|---|---|---|
| `PhaseC.yC` | `Phase.primesB` | the primes `p ≤ B` (Sec6/PhaseC.lean) |

`yC` iterates over `Phase.primesB`, the primes `p ≤ B` as a mathematical list (a sorted
`Finset.filter Nat.Prime`), instead of the list Step 2 enumerated and stored. `enumC`
(Sec6/PhaseSetupC.lean, the `StatedStepCosts.factorBase` charge) returns the list as the first
component of its result, and the phase holds it in its setup data `D` (as D.2.2.1).

Fix: pass the stored list into `yC`, through `yzComp` and `step45C` (which already has `D`), so the
run reads the list it computed. The value proofs then need that list to equal `primesB`, which
`SetupOKAll` (Sec6/SetupCostC.lean) and `Good2` (Sec6/PhaseStep2C.lean) give. The time and space
proofs of Steps 4–5 (Sec6/Step45TimeC.lean, Sec6/Step45CostC.lean, Sec6/SpaceFin*.lean) use its
length `π(B)`.

<a id="v-e"></a>
## The moduli `3^{2^k}` of Lemma 5.2 computed outside a charge (V-E)

| Sites | Op | Computed free |
|---|---|---|
| `Primitives.mod3C` | `HPow.hPow@Int` | the modulus `3^n` of every reduction (Sec6/ZPolyComp.lean) |
| `Primitives.balStepC` | `HPow.hPow@Int` | the `3^N` of the balanced representative (Sec6/ZPolyInt.lean) |
| `Primitives.chainC`, `Primitives.chainPass`, `Primitives.newtonPassC`, `Primitives.sqrtC` | `HPow.hPow@Nat` | the moduli of the passes (Sec6/Lemma52Comp.lean) |

The algorithm of Lemma 5.2 (`prim.sqrtC`, PDF pp. 43–44) works modulo `(3^{2^k}, f̃_ι)` for
`k = K, …, 0`. `kC` computes `3, 3², 3⁴, …, 3^{2^K}` by §2.1 `mul` (charged) but keeps only the
last power and `K`, and `sqrtC` then drops the power and keeps `K`. Every reduction `mod3C n a`
then divides by `3 ^ n` (with `n = 2^k`) computed free, and `balStepC` subtracts `3 ^ N` computed
free: numbers of up to `B_bit` bits, once per coefficient per pass. The exponent `2^k` is index
arithmetic (it is at most `B_bit + 2`); the free work is the power `3^{2^k}`.

Fix: the run computes each modulus once, charged, and reads it where it is used. For example, `kC`
keeps the list `[3^{2^0}, …, 3^{2^K}]` (its passes already compute these by `mul`), `sqrtC` holds
it (its bits are counted by the bind; they sum to `O(B_bit)`, within Lemma 5.2's `O(d² B_bit)`
space), and `chainC`, `newtonC` and `newtonPassC`, `zRedC`, `zLinC`, `zMulC`, `zRemC`, `mod3C`,
`finalC`, `balListC` and `balStepC` take the modulus (an entry of the table) instead of recomputing
`3 ^ n`. The value proofs (the `detVal_*` lemmas, Sec6/Lemma52Main.lean, Sec6/Lemma52Newton.lean)
get the table's entries from `detB_kC`. The cost proofs (`detB_kC`, `detB_chainC`,
`detB_newtonPassC`, `detB_newtonC`, `detB_finalC`, `Primitives.detB_sqrtC`, the constants
`sqrtTimeConst` and `sqrtSpaceConst`) and the `docs/costs.md` §C rows for `kC`, the residues, the
Newton pass and the balanced representative follow. `sqrtChargeC_eq` and `detVal_sqrtC`
(Sec6/Finisher.lean) keep working.

<a id="v-f"></a>
## The coefficient vectors `c(c̃)` and the coefficients of `f̃_ι` are never computed (V-F)

| Sites | Op | Read without being computed |
|---|---|---|
| `DescCtx.algNodeC`, `DescCtx.descentTreeC` | `DescCtx.cds` | the coefficients `c(c̃)` (descent tree) |
| `DescCtx.fC` | `DescCtx.cf` | the coefficients `c(c̃)` (descent tree) |
| `PhaseC.chiC`, `PhaseC.gamInvC`, `PhaseC.lvalC`, `PhaseC.relCheckC`, `PhaseC.sideYC`, `PhaseC.yC` | `Phase.cdS` | the coefficients `c(c̃)` (phase steps) |
| `PhaseC.fdPass` | `PhaseC.cfN` | the coefficients `c(c̃)` (Step 2, `f̃′`) |
| `PhaseC.fdPass`, `PhaseC.gateSideC`, `PhaseC.gateValC` | `PolyCtx.cd` | the coefficients `c(c̃)` (Step 2) |
| `PhaseC.step2C` | `PolyCtx.ftil` | the coefficients of `f̃_ι` (Step 2) |
| `Primitives.sqrtC` | `FormField.flist` | the coefficients of `f̃_ι` (Lemma 5.2) |

Lemma 4.2(1) (PDF p. 28) sets `c(c̃) := c̄ + 3c̃` with `c̄ = (h̄₀, …, h̄_{d−1}, M + 3W + 1)`, and
Definition 6.1 Step 1 (PDF p. 45) sets `f_ι := f_{c̃(ι)}`. The polynomial
`f̃_ι(X) = X^d + ∑_{i<d} c_i c_d^{d−1−i} X^i` (Section 4) is used by the character sampler (Step 2)
and by Lemma 5.2 (Step 4). In the Lean code no step computes either. `PolyCtx.coeff`,
`PolyCtx.cd`, `PhaseC.cfN`, `DescCtx.cds`, `DescCtx.cf` and `Phase.cdS` evaluate `c̄_i + 3c̃_i` on
every read; `PolyCtx.ftil` and `FormField.flist` evaluate the products and powers of `f̃`; and the
`Sized` instance of `Setup`, in Sec6/PhaseSetupC.lean, counts `c̃`, and neither `c` nor `f̃`.

Fix: compute both once, charged, and store them.
- In Step 1 (`step1C`, Sec6/PhaseSetupC.lean), after each `c̃⁽ι⁾` is drawn, compute `c⁽ι⁾` by §2.1
  `mul` and `add`. The top coefficient `M + 3W + 1` is already computed by `f0C` with charged `mul`
  and `add`.
- In Step 2 (`step2C`), compute the coefficients `c_i c_d^{d−1−i}` of `f̃_ι` by `mul`, as `fdPass`
  does for `f̃′`.
- Count the bits of `c⁽¹⁾`, `c⁽²⁾` and of the coefficient lists of `f̃_ι` in the `Sized` instance
  of `Setup` (or in what the phase holds), so they are held while Steps 3–5 run.

The readers may keep their Lean names (`X.cds ι`, `cdS σ ι`, `C.ftil c`, `F.flist` …) as the names
of the stored values, as the stored Definition 2.7 quantities are read through `Params` helpers.
The glue audit then accepts those reads the way it accepts stored parameters (its `stored` entries
and `storedOk`, checked against `Params.storedBits`), by an analogous check against what the
`Sized` instance of `Setup` counts, with its own self-test case. The cost proofs to repair are
those of Steps 1–2 (`setupC_tb`, `setupC_sb` in Sec6/SetupCostC.lean and the files they use;
Sec6/PhaseStep2C.lean; Sec6/SetupDrawsC.lean) and the space of the held setup wherever the `Sized`
instance of `Setup` is bounded. The laws keep their values, but their proofs must step over the new
deterministic binds (`outProb_charge_bind`, Sec6/PhaseStep2C.lean, is one helper).
