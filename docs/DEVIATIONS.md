# Deviations from the paper

This file is the code↔paper correspondence ledger: one entry per place where the Lean
development and the paper's prose differ, or per place checked and found not to differ. Each entry
carries a stable slug identifier `(slug)` — letters, digits and `-` — fixed once and never
renumbered on reorder, and a badge:

- **Deviation** — the code changes what the algorithm does, assumes, or is charged, in a way
  that only strengthens a hypothesis or is proved to help the paper's argument.
- **Difference, no effect** — the code differs from the paper's prose in a way proved not to
  change what the theorem proves.

Entries are cited as `D(slug)` from `docs/factor-vs-paper.md` (every entry by ≥ 1 row, every tag
back to an entry; `scripts/FactorMap.lean` checks this). The modelling choices of the cost model
itself (`Primitives` as a hypothesis, the race `RaceAdmissible` as a choice, the coin split, space
as `Comp` units) are stated in the module docstrings of `CostModel.lean` and `Statement.lean`;
every charged step against the paper's stated cost is in `docs/costs.md`.

## Deviations

- **(mul-charge) `mul` is charged the unbalanced schoolbook bound (a stronger hypothesis, no weakening).** · _Deviation._
  §2.1 (PDF p. 7) states `O(n²)` bit operations for multiplication "on `n`-bit integers" and says
  nothing about a product of a large and a small integer. `DetPrimitives.mul a b` is charged time
  `C · ilg a · ilg b`, the schoolbook count of digit products (Shoup, *A Computational
  Introduction to Number Theory and Algebra*, 2nd ed., Thm 3.3(ii): `O(len a · len b)`, the
  reference already cited for `mul` in `docs/costs.md` and `Model/PrimitivesWitness.lean`), which
  is §2.1's `O(n²)` when both operands have `n` bits; the space is unchanged. The charge is at
  most the balanced one (`mulCost_le_sq`: `C · ilg a · ilg b ≤ C · max (ilg a) (ilg b) ^ 2`), so
  `Primitives` is a stronger hypothesis than before and no bound of any lemma or of
  `Theorem_1_1` changed: the steps whose operands share one bound are charged through
  `DetPrimitives.mulSq`, the field loosened to the balanced bound. It is needed because the
  paper's own counts are unbalanced products: the proof of Lemma 5.2 (p. 44) computes `Γ̃(X)`
  sequentially in `ℤ[X]/(f̃_ι)`, where "Each linear-factor update multiplies `O(d)` coefficients
  of `O(B_bit)` bits by `O(ln N + d ln M)`-bit integers, taking total time `O(d³B²_bit)`"; with
  `m` updates and `m · s ≤ B_bit` that total needs a `B`-bit × `s`-bit product at `O(B · s)`,
  while the balanced charge gives `Θ(d · m · B²)`, above the stated bound whenever `m ≫ d²` (in
  `Factor`, `m ≈ R_tot = L_N(1/3, ~18)`). With this charge §2.1's parenthetical
  `O(n log n)` [8] (Harvey–van der Hoeven) is not needed: the `Γ̃` count is the one count of the
  paper stated for products of operands of different sizes (the counts of pp. 12–13, 18–19,
  24–25, 30, 38–39, 41–42 and 45–50 are `(ln N)^{O(1)}`, or are stated for operands under one
  bound, so the balanced charge reproduces them), and the unbalanced schoolbook bound reproduces
  it, so no count this development reproduces needs fast multiplication. Under the balanced
  charge the parenthetical would have been needed (`d B² log B ≤ d³B²` eventually), which is why
  the `mul` docstring's earlier "its parenthetical `O(n log n)` [8] is not needed" was wrong
  before this change.
- **(add-charge) `add` is charged the linear schoolbook bound (a stronger hypothesis, no weakening).** · _Deviation._
  §2.1 (PDF p. 7) states one blanket `O(n²)` bit operations for addition, multiplication, division
  with remainder and gcd "on `n`-bit integers". For addition that is an **upper** bound well above
  the standard cost of the reference the development cites for these primitives: one pass over the
  two operands with a carry, `O(len a + len b)` (Shoup, *A Computational Introduction to Number
  Theory and Algebra*, 2nd ed., Thm 3.3(i), the reference already cited for `add` in
  `docs/costs.md` and `Model/PrimitivesWitness.lean`). `DetPrimitives.add a b` is charged time
  `C · max (ilg a) (ilg b)`; the space is unchanged, and so is the charge of `subC a b`
  (`= add a (−b)`). The charge is at most the quadratic one (`addCost_le_sq`:
  `C · max (ilg a) (ilg b) ≤ C · max (ilg a) (ilg b) ^ 2`), so `Primitives` is a stronger
  hypothesis than before and no bound of any lemma or of `Theorem_1_1` changed: the steps whose
  surrounding bound is quadratic are charged through `DetPrimitives.addSq`, the field loosened to
  the quadratic bound. It is needed because the paper's own count of `Γ̃(X)` leaves the additions
  unpriced: the proof of Lemma 5.2 (p. 44) computes `Γ̃(X)` sequentially in `ℤ[X]/(f̃_ι)` and
  prices only the multiplications of each linear-factor update, "taking total time `O(d³B²_bit)`";
  each update also performs `O(d)` additions and subtractions of two `O(B_bit)`-bit coefficients,
  free in that accounting because they are linear. Charged `C · max (ilg a) (ilg b) ^ 2` those
  additions alone cost `Θ(m · d · C · B²_bit)` with `m = M_fac`, above the stated `O(d³B²_bit)`
  whenever `m ≫ d²` (in `Factor`, `m ≈ R_tot = L_N(1/3, ~18)`) — the same failure that (mul-charge)
  removed from the products of the same count, and `m · s ≤ B_bit` cannot absorb it, the
  quadratic charge being quadratic in the operand size rather than linear in a short operand.
  `divmod` and `xgcd` keep §2.1's quadratic charge: no count this development reproduces needs
  either of them tighter, and the quotient of `divmod` and the cofactors of `xgcd` are not
  computable in linear time, so the quadratic charge is the standard one there (Shoup,
  Thm 3.3(iii) and Thm 4.4, the references cited for them).
- **(lll-postcondition) The `lll` primitive's postcondition carries the length bound of the reduced rows.** · _Deviation._ §2.1
  (PDF p. 7) states for the `(3/4)`-LLL primitive only its time `O(n⁶ log³ B₀)` and space
  `O(n³ log B₀)`, citing [11, Prop. 1.26]; it does not display a bound on the entries of the
  reduced basis. The `lll` field (`CostModel.lean`) asks for one: `|b_{ji}| ≤ n B₀`, alongside
  "the same lattice" and `ReducedBasis b`. It is not an extra assumption in substance — it is the
  length bound that comes with LLL reduction (`‖b_j‖² ≤ n B₀²`), the witness proves it for the
  integral LLL algorithm of `Lattice/LLLTerm.lean` (`LLL.RowsInv`, `Witness.lll`), and the
  paper's own sizes on p. 30 use entries of `O(ln N)` bits. Asking for it is what lets the step
  the paper prices there be reproduced at the price it states: `A_adj` by exact Gaussian
  elimination in space `O(d³ ln N)` (`Primitives.detB_aadjC_of_lllV`, with
  `Primitives.lllV_natAbs_le`). Without it the only bound a caller has on the entries is the
  primitive's own space `C n³ lg N` (`Primitives.lllV_bits`, which bounds the bits of the whole
  matrix and so of each entry); that forces the elimination's operand exponent to
  `E = Ω(C d⁴ lg N)` and its space to `Ω(C d⁶ lg N)`, a factor `C d³` above the stated
  `O(d³ ln N)`. Nothing else changed: no stated bound moved (the `lll` field's own time and space
  are what they were), Lemma 4.2(2)'s bounds and `Theorem_1_1`'s
  `L_N(1/3, 55.05)` / `L_N(1/3, 37.3)` are untouched, and the composition of Lemma 4.2(2) still
  charges this step against its one uniform exponent `Ebig C L = 16(C+1)L⁵` and so still pays the
  loose `e = C n³ lg N` there (`Params.EadjOK`, `Params.Ba`); that looseness inflates the
  lemma's own exponents, which are themselves loose, and is a charge above the paper's, never
  below it.
- **(gamma-space) `Γ̃(X) mod f̃` is computed from §2.1 primitives, and its space is `Θ(d B_bit)`: inside
  the paper's `O(d² B_bit)`, but not `C d² B_bit` for the one constant `C ≥ 1`.** · _Deviation._ The proof of
  Lemma 5.2 (PDF p. 44) computes `Γ̃(X)` "sequentially in `ℤ[X]/(f̃_ι)`", pricing the schedule at
  "total time `O(d³B²_bit)` and space `O(d²B_bit)`". `Primitives.gamC` (Sec6/GammaComp.lean) is
  that schedule — `f̃′` from the stored `f̃`, `f̃′² mod f̃`, then one linear-factor update per pair,
  each update the product `c_d a_ν`, `O(d)` unbalanced products and `O(d)` linear additions — and
  `Primitives.detB_gamListC` (Sec6/Lemma52Newton.lean) prices it from the §2.1 charges alone:
  time `≤ 100 C d³ B²_bit`, space `≤ (8d+3)(5B_bit+3) + 7 + C(5B_bit+2)`. The step is therefore no
  longer a stated-cost field of v1 (the four that remained were all Lemma 2.8's), and
  `docs/costs.md` moves its row from §B to §C.

  The time is of the stated shape; the space is not. The schedule holds `Θ(d)` coefficients of
  `Θ(B_bit)` bits (the development's bound on a coefficient of `Γ̃ mod f̃` is `Q³`, i.e. `3B_bit`
  bits: `FormField.cb_Γrem` and `B_bit = ⌈log₂ Q⌉`), and a `Comp` overwrite loop's space is at
  least the bits of the state it reads on every pass, so the honest space is `Θ(d B_bit)` with a
  constant above `1`: at `C = 1` and `d = 3` the loop state alone is `d(3B_bit + 1) = 9B_bit + 3`
  bits where `C d² B_bit = 9B_bit`, and the schedule holds two more lists of that order at its
  peak. `Θ(d B_bit)` is inside the paper's `O(d² B_bit)` — smaller by a factor `d ≥ 3` — so no
  fidelity to the paper is lost. What fails is only this development's convention of reading each
  `O(·)` as `C · (…)` with the single constant `C = prim.C ≥ 1` of §2.1 (`docs/costs.md`, the
  rule at the head), which here is stricter than the `O(·)` it stands for.

  Nothing needs the stricter form. The one obligation is the enclosing `Primitives.detB_sqrtC`,
  whose bounds `sqrtTimeConst · d³B²_bit + sqrtTimeConst` and
  `sqrtSpaceConst · d²B_bit + sqrtSpaceConst` (`sqrtTimeConst = 500000(C+1)³`,
  `sqrtSpaceConst = 5000(C+1)²`) absorb both counts many times over; no stated bound changed
  (`detB_sqrtC`'s two bounds, `lemma_5_2_alg`, `sqrtChargeC` and `Theorem_1_1`'s
  `LeL13Paper` bounds are what they were). This is the accounting of the Gaussian-elimination
  discharge (`PhaseC.detB_gaussC_of_le`: time `2C·R_tot³`, space `(2C+9)R_tot² + 2`, against the
  paper's `O(R_tot³)` and `O(R_tot²)`) — a step the paper prices, computed here, whose honest
  count the enclosing bound absorbs. Tightening the `Q³` coefficient bound of `cb_Γrem` (towards
  `Q^{1+2/d}`) would shrink the constant but not change the shape, and is deferred.
- **(paramB-cost) `B = B(N₂)` is computed from §2.1 primitives, and its cost is `2^64 C E⁸` time and
  `2^32 (C+1) E³` space for `N_alg < N₂ < 2^E`: inside the paper's `(ln N₂)^{O(1)}`, but not
  `C (lg N₂)^C` for the one constant `C ≥ 1`.** · _Deviation._ Lemma 2.8 (PDF p. 12) states that "all
  algorithmic quantities in Definition 2.7 … are deterministically computable in `(ln N)^{O(1)}`
  bit operations and `(ln N)^{O(1)}` space", and its proof (pp. 12–13) gives the chain for
  `B = ⌈exp(18 Λ̂_{1/3})⌉`: `ln̂ N₂` at `P₀`, its reduction to lowest terms, `ln̂ ln̂ N₂`, the
  rounding `L̂₂` to `2^{−30}ℤ`, `P_log = ⌈60 L̂₂² + 40⌉`, `Λ̂_{1/3}` by the binary search on cubes,
  `t = 18 Λ̂_{1/3}` in lowest terms, `m = ⌈2t⌉`, and the exponential series.
  `Primitives.paramBCore` (Sec6/ParamBComp.lean) is that chain and `Primitives.detB_paramBCore`
  prices it from the §2.1 charges alone: value `(Params.ofN N₂).B` (`ParamB.BVal_eq`), time
  `≤ 2^64 (C E⁸)`, space `≤ 2^32 ((C+1) E³)`, the honest count being at most `206585 E²`
  primitive steps on operands below `2^{BE E}`, `BE E = 2^22 E³`. The step is therefore no longer
  a stated-cost field of v1 (the three that remained were all Lemma 2.8's), and `docs/costs.md`
  moves its row from §B to §C.

  The bound is polylogarithmic in `N₂`, which is what `(ln N₂)^{O(1)}` asks. What fails is only
  this development's convention of reading each `O(·)` as `C · (…)` with the single constant
  `C = prim.C ≥ 1` (`docs/costs.md`, the rule at the head): at `C = 1` the field's
  `C (lg N₂)^C` asks for `lg N₂` bit operations, and no computation of `B` can meet that. The
  chain's first step divides `N₂` itself, and §2.1 charges a division with remainder on `n`-bit
  operands `C n²` (PDF p. 7), so any `B` computed from the §2.1 primitives costs at least
  `C (lg N₂)²`. Here the stated shape is **unreachable**, where in (gamma-space) the honest count was
  smaller than the stated one; in both cases the count is inside the paper's own `O(·)`.

  Nothing needs the stricter form. The charge is read by `Primitives.findDivC_expTime_le` (the
  expected time of the search for `d*`), `Primitives.fdS` and `Primitives.aS` (its workspace),
  `Primitives.time_findDivC_le` and `Primitives.fQ` (the worst case) and the real constant of
  `factorC_expTime_le_singleSplitC`, and each is absorbed where the paper absorbs it: into
  `L_N(1/3, 19)` for the own steps of the `< 2 log₂ N` worklist items (PDF p. 48,
  `Primitives.time_absorb`) and into `L_N(1/3, 1)` for `Factor`'s own workspace (p. 47,
  `Primitives.space_absorb`); both swallow any fixed polynomial in `lg N`. No stated bound
  changed: `Theorem_1_1`'s `LeL13Paper … 105` and `… 40` and Steps 4–5's `L_N(1/3, 55.05)` and
  `L_N(1/3, 37.3)` are what they were. What moved are the internal constants of the absorptions
  (`time_absorb`'s polylog factor `9 + e²⁰` became `2^64 + 8 + e²⁰`, `Primitives.sS_le`'s `100`
  became `2^33` with `space_absorb` following, `Primitives.fQ_le`'s `16` became `2^66`, and the
  existential constant of `exists_factorC_time_le` with it). This is the accounting of (gamma-space) and of
  the Gaussian-elimination discharge: a step the paper prices, computed here, whose honest count
  the enclosing bound absorbs.

  The two explicit constants are loose. `2^64` and `2^32` come from charging every step of the
  chain against **one** operand exponent `ParamB.BE E = 2^22 E³`, the maximum over the chain
  (§4 of Sec6/ParamBComp.lean), rather than against its own operands, which are mostly `O(E)` or
  `O(E²)` bits. Per-step exponents would shrink both constants by many orders of magnitude
  without changing the shape, and are deferred.
- **(step4-recompute) Step 4 recomputes the exponents of (6.1) instead of reading recorded ones.** · _Deviation._ Step 3(c)
  (PDF p. 46) records `e_{m,1}, e_{m,2}, e_{m,g}, (u_{m,p})_{p ≤ B}` with each accepted relation,
  and Step 4 sums them over `T_x`; p. 49 states "evaluating `Y, Z, gcd(Z − Y, N)` takes
  `≤ L_N(1/3, 19)`" for that. The code records the descent trees (with `n_rat` and the
  factorizations `FactorPos` returned) and the parity vector, and Step 4 recomputes the exponents
  from the trees (`yC`, `primeYC`, `Sec6/PhaseC.lean`). This is charged at the time of the §2.1
  primitives that do it, `≤ L_N(1/3, 37)` (`tm_yzComp`, `yz_total`, `Sec6/Step45TimeC.lean`),
  more than the stated `L_N(1/3, 19)` and still inside Step 4's `L_N(1/3, 55.05)`
  (`step45C_tb`). The values are the paper's (`Yval`).
- **(mcap-factor) `M_cf ≈ 16 e^{3.1 Λ̂_{1/3}}` instead of the paper's factor `8`.** · _Deviation._ The paper (PDF p. 45) sets
  `M_cap = ⌈8 R_tot e^{3.1 Λ̂_{1/3}}⌉`. The code computes `M_cf` to a window around
  `16 e^{3.1 Λ̂_{1/3}}` (`Params/Exists.lean`, `Spec.Mcf_win` in `Params/Defs.lean`) and sets
  `M_cap = R_tot · M_cf` (`Sec6/Phase.lean`), so `M_cap ≥ ⌈8 R_tot e^{3.1 Λ̂_{1/3}}⌉` (`Mcap_ge`).
  A larger cap only helps the paper's argument.
- **(irredf3-draws) The `irredF3` witness proposes with up to 3 raw draws.** · _Deviation._ §2.1 (PDF p. 8) draws `h₀`
  "uniformly from the `3ᵈ` monic degree-`d` polynomials" and counts `≥ 3ᵈ/(2d)` irreducibles, "so
  each proposal succeeds with probability `≥ 1/(2d)`". From fair coins, a draw uniform on `3ᵈ`
  values that halts on every coin sequence must fail with positive probability (`3ᵈ` is not a
  power of 2), and a proposal of one such draw then succeeds with probability below
  `|IrredF3 d|/3ᵈ`, which the paper's count does not place above `1/(2d)` (the true count, about
  `3ᵈ/d`, has room for one draw; `exists_many_irreducible` proves the paper's count). The witness
  (`Witness.irredProp`, `Model/IrredF3Witness.lean`) makes a proposal of up to 3 raw draws of
  `⌈log₂ 3ᵈ⌉` bits, each accepting each irreducible with probability `2^{−⌈log₂ 3ᵈ⌉}` and so some
  irreducible with probability `≥ 1/(4d)`; three succeed with probability `≥ 1/(2d)`. The law
  given success, the failure bound `(1 − 1/(2d))ᵀ` and the `O(d⁵)` time and `O(d²)` space of the
  field `Primitives.irredF3` hold as stated; the constant is 3 times larger.
- **(ttry-window) `T_try` computed to a window.** · _Deviation._ Definition 4.5 (PDF p. 38) sets
  `T_try(q) := ⌈8(L̂₁+1)³⌈E_q²/(31q)⌉/exp(κ Λ̂_{1/3})⌉` exactly (`κ = 2.75` at the root, `2.00` at
  algebraic nodes). The code's `Params.Ttry` is the computed `ttryVal` (`Params.Tfun`), which
  lies in `[T_try(q), 2 T_try(q)]` (`Spec.Ttry_win`, `TtryLo` in `Params/Defs.lean`), because the
  exact ceiling of a real involving `exp` of a rational is not computable. More trials only help the success bounds; the cost bound
  `T_try ≤ L_N(1/3, 2.05)` (p. 49) is proved for the whole window (`Params.Ttry_le_L13`,
  `Sec6/CapNumeric.lean`).
- **(fixedpoint-precision) The fixed-point routines of Lemma 2.8 differ in their working precisions.** · _Deviation._ The proof of
  Lemma 2.8 (PDF pp. 12–13) computes `ln x` at `P_work(P*) = P* + ⌈log₂ b⌉ + 60` from a rounded
  `ẑ` and a precomputed `ln̂ 2`, and `exp(t)` by range reduction `t = m ln̂ 2 + v̂`, `|v̂| < 0.35`.
  The code (`Params/FixedPoint.lean`) keeps the paper's reductions for `ln`
  (`ln(u/v) = m ln 2 + 2 atanh(z)`, `ln 2 = 2 atanh(1/3)`, `lnFix`) but floors each series term
  of the exact rational `z` at precision `2P + m + 10` (`lnDy`); it evaluates `exp` without range
  reduction, from `⌈2|t|⌉ + W + 2` terms of the series at `|t|` (`expDy`, its reciprocal for
  `t < 0`). Every argument the record exponentiates is `O(Λ_{2/3}(N))`, so the number of series
  terms and their bit lengths stay polynomial in `ln N`, and the error theorems (`lnDy_err`,
  `expDy_err`) give the tolerances of Definition 2.7 directly. Where Definition 2.7 exponentiates `ln W − Λ̂_{2/3}`,
  `ln Y_k − ℓ/(10 u_cap)` and `ln 16 + 3.1 Λ̂_{1/3}`, the code multiplies `W`, `Y_k`, `16` by the
  exponential of the rest (`ceil_mul_expDy_mem`); the window is the same. `κ̂₀` is
  `lnFix(2, 1)/2^{W+1}` rounded to `2^{−P_log}ℤ` (`halfLn2Dy`). `T_try` is
  `⌈(8/7) A · expDy 3 (−κ Λ̂_{1/3})⌉`, which lies in the window of (ttry-window) (`ttryVal_win`,
  `Params/Values.lean`). `E_q` and `T_try` are derived parameters of the record (`Params.Efun`,
  `Params.Tfun`), computed from `P_log`, `L̂₁` and `Λ̂_{1/3}` as the algorithm computes them.
- **(ln-precision) `ln̂` approximates to `2^{−P−1}` before rounding.** · _Deviation._ Definition 2.7(1) (PDF p. 11)
  approximates to `2^{−P−2}` and rounds to the nearest multiple of `2^{−P}`; the code approximates
  to `2^{−P−1}` and rounds to the nearest multiple (`FixedPoint.lnDy`, `Params/FixedPoint.lean`).
  The result stays within the stated tolerance `2^{−P}` (`lnDy_err`), which is all the proofs
  use.
- **(free-formfield-test) Free existence test before Lemma 5.2.** · _Deviation._ `PhaseC.sqrtSideC` looks up the form field of
  `c̃⁽ι⁾` (`Phase.formOf`, `Sec6/Finisher.lean`), in effect a free test that `f̃` gives a form
  field. The sampler's outputs always pass it, so it never changes the run.
- **(extra-divcheck) Extra divisibility check on every `d*`.** · _Deviation._ See the `procC` docstring (`Sec6/FactorC.lean`):
  the paper verifies only `SingleSplit`'s `d*`; the code also verifies (one `divmod`) the `d*` of
  the trial-division and minimum-divisor branches.

## Differences checked — no effect on the theorem

- **(factor-cutoff) The recursive `Factor` inside a phase is cut off at `N₂` (no deviation).** · _Difference, no effect._ Definition 6.1
  calls `Factor` with no restriction (Step 3(b), PDF p. 45; `FactorPos`, p. 38). The code gives
  the outer phases of `SingleSplit(N₂)` the function `Factor(m)` for `m < N₂` and the empty list
  otherwise (`factorC`, `findDivC`, `Sec6/FactorC.lean`), so that Lean sees the recursion
  terminate. Every call comes after a check `m ≤ ⌊½√N₂⌋` that the paper makes first (`trialC`,
  `Sec6/PhaseTrialC.lean`; `rootTrialC`, `descentTreeC`, `ancCheckC`, `nodeTrialC`,
  `Sec6/DescentTreeComp.lean`), and `⌊½√N₂⌋ < N₂`, so the cut-off never applies; the proofs use
  the phase's `Factor` only through `FacSpec` (`facSpec_facBelow`).
- **(loop-bounds) Loop bounds that only make Lean's recursion terminate (no deviation).** · _Difference, no effect._ The
  paper's loops run until done. The code bounds some by a count:
  - `AlgNode`'s depth by `J` (`algNodeC`; children lie at least two buckets deeper and are spawned
    only for `j ≤ J − 3`, so the depth is at most `⌊(J − 1)/2⌋ + 1`, as in the proof of Lemma
    4.6(1), PDF p. 39) and the bucket search by `J` passes (`bucketC`): never reached, for every
    `N > N_alg`. `SingleSplit` runs its phases only under `ParamsValid` (`singleSplitC`), whose
    ladder `B = Y_J < ⋯ < Y_0 = Q₀` puts every `q ∈ (B, Q₀]` in exactly one bucket, which the
    `J` passes find (`out_bucketC_of_valid`); once the fuel covers the depth budget
    `(J − j(q) + 1)/2`, more fuel gives the same computation (`algNodeC_fuel_succ`,
    `algNodeC_fuel_add`), and the root's fuel `J` covers it (`depth_le_J`)
    (`Sec6/FuelValid.lean`);
  - the strip `Δ_t/q^{v_q(Δ_t)}` by `Δ_t` passes (`stripC`, `out_stripC`);
  - Lagrange–Gauss by `‖w₁‖² + ‖w₂‖² + 1` passes (`lgC`, `out_lgAuxC`); its halts at `w₁ = 0`
    and at `w₂′ = 0`, which the paper's loop does not have, are never taken on a basis: the pass
    is then the paper's step and the swapped pair is again a basis (`lgPassC_basis`,
    `det2_sizeReduce_swap`), and Step 3(b) starts on the basis `(N, 0), (z, 1)`
    (`det2_lgOut_basis`);
  - the base case, the strip of `2^{v₂(N)}` and the perfect-power extraction by `lg N` passes
    (`baseFold_spec`, `out_strip2C`, `out_ppExtC`).
- **(value-not-failure) Checks that cannot fail end in a value, not in a failure (no deviation).** · _Difference, no effect._ Where the
  paper verifies something and names no action on failure, and the check always passes, the code
  returns a harmless value:
  - step (3) of `Factor` and its base case return `[]` if the AKS or product check fails
    (`finishLC`; `aksPass` answers `false` below 2);
  - the worklist returns `[]` if the extracted base is not in `[2, N₁]` or `d*` fails
    `1 < d* < N₂`, `d* ∣ N₂` (`procC`);
  - the trial-division searches return `1` if nothing divides (`minDivC`, `bgC`) (all
    `Sec6/FactorC.lean`);
  - Step 3(c) rejects `m` if a `SPLIT` fails its verification (`trialC`,
    `Sec6/PhaseTrialC.lean`);
  - Step 4 restarts if Gaussian elimination finds fewer than three null vectors (`step45C`,
    `Sec6/PhaseC.lean`);
  - the Bernoulli coin times out if `p_acc` is not in `[0,1]` (`drawB`,
    `Sec6/DescentTreeComp.lean`).

  None of these branches runs (`allOut_factorC`, `allOut_procC`, `allOut_minDivC`, `allOut_bgC`,
  `allOut_descentTreeC_split`, `gaussKernel_complete`, `wt_le_one`).
- **(worklist-order) The worklist is recursion, and orders the paper leaves free are fixed (no deviation).** · _Difference, no effect._
  Definition 6.1 (2) (PDF pp. 44–45) pushes `k₂` copies of `d*` and of `N₂/d*` onto a worklist
  and pops in any order. `procC` (`Sec6/FactorC.lean`) processes each pushed pair by recursion,
  depth first, once per copy, so the multiset `O` and the steps executed are the paper's; the
  recursion's space is in `docs/costs.md` ("`Factor`'s own workspace"). Likewise the `2r₀`
  descent trees of Step 3(c) run for `A_m` then `B_m`, each in increasing order (`trialC`,
  `Sec6/PhaseTrialC.lean`), and a node's children run on side `ι` before side `ι′`, each in
  increasing prime order (`algNodeC`, `descentTreeC`, `Sec6/DescentTreeComp.lean`).
- **(gate-gcd-order) Step 1's gate returns a proper gcd before restarting on `gcd = N` (no deviation).** · _Difference, no effect._
  Definition 6.1 Step 1 (PDF p. 45) computes `g* = gcd(c_{ι,d}, N)` and
  `g*′ = gcd(g₁^{d−1} f̃′_ι(c_{ι,d} m_N), N)`: "if either lies in `(1, N)`, return it, and if
  either equals `N`, restart the phase", without an order for one proper and one equal to `N`.
  The code (`gateRes`, `Sec6/PhaseSetupC.lean`) returns `g*` if proper, else `g*′` if proper,
  else restarts if either equals `N`, side 1 before side 2.
- **(descenttree-timeout) A timeout inside `DescentTree` rejects the trial instead of restarting the phase (no
  deviation).** · _Difference, no effect._ Definition 6.1 (PDF p. 45) caps "every elementary uniform-integer draw … and
  restart[s] on timeout"; Definition 4.5 (PDF p. 38), which Step 3(c) runs, caps "every internal
  coordinate or Bernoulli uniform draw …, returning FAIL on timeout", and Step 3(c) rejects `m` on
  FAIL. The code follows Definition 4.5 inside `DescentTree` (`boxDrawC`, `drawB`,
  `Sec6/DescentTreeComp.lean`; `trialC`, `Sec6/PhaseTrialC.lean`) and restarts the phase on every
  other timeout.
- **(cz-cap-counting) The Cantor–Zassenhaus cap counts split attempts per proposal (no deviation).** · _Difference, no effect._ Lemma 5.1(3)
  and Definition 6.1 Step 2 (PDF pp. 41, 45) cap the character sampler "at `⌈exp(2Λ̂_{1/3})⌉`
  proposals and `⌈20d(L̂₁+1)²⌉` Cantor–Zassenhaus splits" without saying whether the second cap is
  per proposal or per draw, or whether a split is an attempt or a proper split. The code caps the
  attempts (each one draw of `u` and one gcd) of each proposal's root finding (`czRootsC`,
  `chPrime`, `Sec6/CharSampler.lean`). Counting only proper splits would make the cap vacuous (at
  most `d − 1` are needed); the timeout bound is proved for this reading (`czRootsC_none_le`).
- **(radius-fixedpoint) The probes `S̃(a)` of the radius search are computed in fixed point (no deviation; a
  v1 fix).** · _Difference, no effect._ The proof of Lemma 4.2(2) (PDF p. 30) defines `S̃(a)` by "rounding `Ŝ(a)/Ẑ₁`
  (evaluated to error `2^{−5P}`) to the nearest multiple of `2^{−4P}`" and states the cost of the
  binary search: "time `(ln N)^{O(1)}`, space `O(P)`". Through v1 the code defined `sTil` by
  rounding the exact rational `Ŝ(a)/Ẑ₁`, a value no step computed, and charged the search its
  stated cost (through a stated-cost field of the v1 hypothesis). Now `sTil` is the value the
  algorithm computes (`radiusSearchC`, `sTilC`): `Ŝ(a)/Ẑ₁` as `A/B` at the scale `t = 2^{6P}`,
  from the paper's closed form for `Ŝ(a)` with the common factor `1 − ζ̂` cleared
  (`one_sub_mul_Shat`) and the powers `t ζ̂ᵐ` by square-and-multiply truncated at each step
  (`fxPow_err`), to error `≤ 2^{−5P}` (`RadiusParams.ratio_err`), rounded to the nearest multiple
  of `2^{−4P}` (ties up). So `|S̃(a) − Ŝ(a)/Ẑ₁| ≤ 2^{−4P−1} + 2^{−5P}` (`RadiusParams.sTil_err`;
  before, `2^{−4P−1}`), `|q̃(R) − q̂(R)| ≤ 2^{−4P} + 2 · 2^{−5P}` (`RadiusParams.qTil_sub_qHat`),
  and the paper's `q̃ = (1 + O(W^{−2})) q̂` (`RadiusParams.qTil_near`) and `RadiusGood`
  (`S̃` strictly decreasing, from `qTil_near` by `RadiusParams.radiusGood`) hold as before. The
  search costs time `≤ 8 C (12P+8)² (P+4)²` and space `≤ 28(12P+9) + C(12P+8)`
  (`Params.detB_radiusSearchC`), and the v1 stated-cost hypothesis no longer has a field for it. The paper does not say how
  `Ŝ(a)/Ẑ₁` is evaluated; the fixed-point method is the code's choice.
- **(eh0-repeated-mul) `e_{H₀}(p)` by repeated multiplication (no deviation).** · _Difference, no effect._ The proof of Lemma 2.8 (PDF
  p. 13) says "Binary search and multiplication compute `Q₀` and `e_{H₀}(p)` in `(ln N)^{O(1)}`
  time and space". `DescCtx.eH0C` (`Sec6/DescentTreeComp.lean`) computes
  `e_{H₀}(p) = max{e : pᵉ ≤ H₀}` by multiplication alone: from `(0, 1)` it multiplies by `p`
  (§2.1 `mul`) while the product stays `≤ H₀`, at most `⌊log₂ H₀⌋ + 1 ≤ lg N` products on
  operands `≤ N` (`cst_eH0C`), within the stated `(ln N)^{O(1)}`; a binary search over
  `e ≤ log₂ H₀` would recompute powers and cost more. Its value is `Params.eH0` on every coin
  sequence (`out_eH0C`).
- **(lemma441-transfer) Lemma 4.4(1) `close`/`esk` transfer follows the paper (no deviation).** · _Difference, no effect._ The paper proves
  the moments of Lemma 4.4(1) under `P₀` and transfers them to `P_Lap` in one additive application
  of Lemma 4.2(3)(c) at the end of the proof (PDF p. 38: "transfers every single-side first
  moment, second moment, and `E_sk` expectation … within error `≪ e^{−30(ln ln N)²}ν₁ν₂`,
  preserving every stated inequality"; Lemma 4.2(3)(c) itself, p. 29, is additive:
  `|E_Lap − E_P₀| ≤ 2ε·E_P₀ + 5ε`). The code's additive steps (`E2_Xa_mul_le_of_classB`,
  `E2_Esk_Xa_le`, and the `P₀` sub-lemmas, `Sec4/Lemma441`) render this faithfully.
  Read as an isolated two-sided `P_Lap` bound, the paper's close inequality is not meaningful: the
  transfer additive `e^{−30(ln ln N)²}ν₁ν₂` exceeds the close right-hand side
  `≈ L_N(1/3,−3.80)` by a factor `→ ∞`; it is correct only aggregated into the variance sum, where
  the independent part cancels. The code's explicit additive, absorbed in that sum
  (`node_concentration_add_numeric`), is that reading. `E2_Esk_Xa_le_P0` states the paper's
  displayed clean `P₀` bound `L_N(1/3,−0.80)ν₁ν₂` (its box-shift tail `6L_N(1/3,−5)` is folded
  into the `−0.85 → −0.80` slack). Code-only differences: the single-side pair additive is
  `3L_N(1/3,−5)` where the paper writes `2L_N(1/3,−5)` (`E0_gU_gV_mul_le_of_APAdmissible`; same tail, looser
  constant), and the box-shift and transfer tails are carried explicitly (`+3ε`, `+15ε` under
  `P₀`; `+100ε`, `+30ε` under `P_Lap`). The public `lemma_4_4_1` is paper-exact.
- **(check-order) Order of the `Δ′_t` checks follows the paper (no deviation).** · _Difference, no effect._ The paper (§4.5, PDF
  pp. 38–39) checks `1 ≤ Δ_t ≤ ⌊½√N⌋` and `M_wed` (condition (i)) BEFORE calling `Factor` on
  `Δ′_t`. The computation `ancCheckC` (`Sec6/DescentTreeComp.lean`, called by `nodeTrialC`)
  checks first and calls `FactorPos(Δ′_t)` only after both checks pass. The cofactor bound `2 ≤ m ≤ N^{1/10}` for `Δ′_t`
  relies on the check coming first.
