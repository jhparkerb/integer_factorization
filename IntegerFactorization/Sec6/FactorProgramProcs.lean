import IntegerFactorization.Sec6.FactorProgramBase

/-!
# The factoring program, part 2: the §6 procedures (PDF pp. 38–39, 44–46), items D4.5, D6.1

`Factor` (0), `SingleSplit` (1), the outer phase (2) with its Steps 1–2 (15), Step 3(b–c) (16)
and Steps 4–5 (17), `DescentTree` (3) and `AlgNode` (4), as `Stmt` trees over fixed registers.
Conventions, data words and the leaf interface: Sec6/FactorProgramBase.lean. Each procedure
follows its abstract counterpart step by step:

| procedure | abstract object |
|---|---|
| `factorS` | Def. 6.1 `Factor` (zero-error; checked by `step_6_1`) |
| `singleSplitS` | Def. 6.1 `SingleSplit`, phase cap `⌈3 L̂₁⌉` + trial division (D9a) |
| `phaseS`, `phaseSetupS` | `Phase.outerPhase`: `Phase.setupLaw`, the collector `Blind.scan` |
| `phaseTrialS` | `Phase.trialLaw` |
| `phaseFinishS` | `Phase.finish` and Step 5 (`Blind.outcome`) |
| `descentS` | `DescCtx.descentTree` / `descentTreeT` (`rootTrial`, `childGate`) |
| `algNodeS` | `DescCtx.algNode` / `algNodeT` (`nodeChecks`, `bucket`, `nodeTrial`) |

The `FactorPos` calls are placed exactly where `DescCtx.descentTreeT` logs them (`Sec6/
DescentTrace.lean`): `Δ′_t` for every ancestor after the gcd gate, `C_ι`, `C_ι′` after their range
check, `n_rat`, `n_alg` after the range check of the root, `n′_alg` after the root accepts. As in
the paper, `1 ≤ Δ_t ≤ ⌊½√N⌋` and `M_wed Δ_t ≥ a*_t E_q` are checked for every `t` (leaf `aalg`,
mode `0`) before any `FactorPos(Δ′_t)`.

Leaf calls use the start frame of the leaf's specifying lemma (Sec6/LeafSpecs.lean and the
§3–§5 algorithm files): `callA`/`callB` for conventions (A)/(B), and an explicit `.call` with
scalars and arrays for the three leaves of convention (C) (`ich`, `wt`, `sqrt`).

A "restart" of the outer phase ends the phase with output `[]` (`SetupOut.restart`, value `0`);
`SingleSplit` then runs the next phase.
-/

namespace IntegerFactorization

open Model

namespace FP

/-! ### `Factor` (procedure 0) -/

/-! Registers of `Factor`. Scalars: `N` (input), `n1` popped element, `n2`, `k2` with
`n1 = n2^k2`, `isP` AKS bit, `dd` the divisor `d*`, `B` = `B(n2)`, `hi`, `lo`, `step` trial
division bounds, `q2 = n2 / d*`, `i`, `j` counters, `ok`, `prod`, `p`, `ex` for the final check.
Arrays: `0` output, `W` worklist, `O` multiset of certified primes, `tmp`, `prm` parameter word. -/
namespace RF
abbrev N : ℕ := 0
abbrev n1 : ℕ := 1
abbrev n2 : ℕ := 2
abbrev k2 : ℕ := 3
abbrev isP : ℕ := 4
abbrev dd : ℕ := 5
abbrev B : ℕ := 6
abbrev hi : ℕ := 7
abbrev i : ℕ := 8
abbrev ok : ℕ := 9
abbrev prod : ℕ := 10
abbrev p : ℕ := 11
abbrev ex : ℕ := 12
abbrev j : ℕ := 13
abbrev lo : ℕ := 14
abbrev step : ℕ := 15
abbrev q2 : ℕ := 16
-- arrays
abbrev W : ℕ := 1
abbrev O : ℕ := 2
abbrev tmp : ℕ := 3
abbrev prm : ℕ := 4
end RF

open RF in
/-- One iteration of the worklist loop of `Factor(N)` (Def. 6.1 (2), the three bullets): pop
`N₁`, extract `N₁ = N₂^{k₂}`; a prime `N₂` goes to `O` (`k₂` copies); otherwise find a divisor
`d*` (trial division if `N₂ ≤ N_alg`; else trial division up to `min(B(N₂), N₂ − 2)`, then
`SingleSplit(N₂)`, verified) and push `k₂` copies of `d*` and of `N₂/d*` onto `W`. A failed
verification of `SingleSplit` (unreachable when it is zero-error) falls back to trial division. -/
def factorStepS (L : LibIx) : Stmt :=
  seqs [
    .assign n1 (ix W (.sub (.len W) (C 1))), .pop W,
    callA L.perfPow [n1] tmp, .assign n2 (ix tmp (C 0)), .assign k2 (ix tmp (C 1)),
    .primeTest isP (V n2),
    .ite (V isP) (pushK O (V n2) (V k2) i)
      (seqs [
        .assign dd (C 0), .assign lo (C 3), .assign step (C 2),
        .ite (le (V n2) (C (Nalg : ℤ)))
          (seqs [.assign hi (V n2), callA Idx.trialDiv [n2, lo, hi, step] tmp,
            when (.lt (C 0) (.len tmp)) (.assign dd (ix tmp (C 0)))])
          (seqs [callA L.params [n2] prm, .assign B (ix prm (C PW.B)),
            .assign hi (.sub (V n2) (C 2)), when (.lt (V B) (V hi)) (.assign hi (V B)),
            callA Idx.trialDiv [n2, lo, hi, step] tmp,
            when (.lt (C 0) (.len tmp)) (.assign dd (ix tmp (C 0))),
            when (.eq (V dd) (C 0)) (seqs [
              callA Idx.singleSplit [n2] tmp,
              when (.lt (C 0) (.len tmp)) (.assign dd (ix tmp (C 0))),
              when (notE (andE (btw (C 1) (V dd) (V n2)) (.eq (.mod (V n2) (V dd)) (C 0))))
                (seqs [.assign hi (V n2), callA Idx.trialDiv [n2, lo, hi, step] tmp,
                  .assign dd (ix tmp (C 0))])])]),
        .assign q2 (.div (V n2) (V dd)),
        pushK W (V dd) (V k2) i, pushK W (V q2) (V k2) i])]

open RF in
/-- **`Factor(N)`** (Def. 6.1), convention (A), input `[N]`, output the factorization word
`[p₁, e₁, …, p_k, e_k]`. (1) `N ≤ N_alg`: complete trial division. (2) Otherwise strip `2^{v₂(N)}`
into `O` and run the worklist loop `factorStepS`. (3) Sort and group `O`, certify every `pᵢ` by
AKS and check `∏ pᵢ^{eᵢ} = N`; on failure (unreachable) the output is `[]`. -/
def factorS (L : LibIx) : Stmt :=
  seqs [
    .clear 0, .clear W, .clear O,
    .ite (le (V N) (C (Nalg : ℤ))) (callA Idx.tdFactor [N] O)
      (seqs [.assign n1 (V N),
        .while (.eq (.mod (V n1) (C 2)) (C 0))
          (.seq (.assign n1 (.div (V n1) (C 2))) (.push O (C 2))),
        when (.lt (C 1) (V n1)) (.push W (V n1)),
        .while (.lt (C 0) (.len W)) (factorStepS L)]),
    .call Idx.sortGroup [] [0, O] [] [0],
    .assign ok (C 1), .assign prod (C 1),
    forS i (C 0) (.div (.len 0) (C 2)) (seqs [
      .assign p (ix 0 (.mul (C 2) (V i))), .assign ex (ix 0 (.add (.mul (C 2) (V i)) (C 1))),
      .primeTest isP (V p), .assign ok (andE (V ok) (V isP)),
      forS j (C 0) (V ex) (.assign prod (.mul (V prod) (V p)))]),
    when (notE (andE (V ok) (.eq (V prod) (V N)))) (.clear 0)]

/-! ### `SingleSplit` (procedure 1) -/

/-! Registers of `SingleSplit`. Scalars: `N` (input), `valid` = `ParamsValid(N)`, `cap` the phase
cap, `k` phase counter, `dd` the divisor found (`0` = none), `g`, `lo`, `hi`, `step`.
Arrays: `0` output, `prm` parameter word, `tmp`. -/
namespace RS
abbrev N : ℕ := 0
abbrev valid : ℕ := 1
abbrev cap : ℕ := 2
abbrev k : ℕ := 3
abbrev dd : ℕ := 4
abbrev g : ℕ := 5
abbrev lo : ℕ := 6
abbrev hi : ℕ := 7
abbrev step : ℕ := 8
-- arrays
abbrev prm : ℕ := 1
abbrev tmp : ℕ := 2
end RS

open RS in
/-- **`SingleSplit(N)`** (Def. 6.1 with owner decision D9a), convention (A), input `[N]`, output
`[d*]`. If `ParamsValid(N)`: at most `⌈3 L̂₁⌉` outer phases, stopping at the first verified
proper divisor; then (or if `ParamsValid(N)` fails) trial division by `3, 5, …, N − 2`.

**Deviation (owner-accepted 2026-11-28):** the phase cap is `⌈3 L̂₁⌉`, `L̂₁` the computable
approximation of `ln N` in the parameter word (`PW.phaseCap`), not D9a's `⌈3 ln N⌉`. See
`docs/DEVIATIONS-draft.md`. D9a is to be undone (owner decision 2026-11-27). -/
def singleSplitS (L : LibIx) : Stmt :=
  seqs [
    .clear 0, callA L.params [N] prm,
    .assign valid (ix prm (C PW.valid)), .assign cap (ix prm (C PW.phaseCap)),
    .assign dd (C 0), .assign k (C 0),
    when (V valid) (.while (andE (.eq (V dd) (C 0)) (.lt (V k) (V cap))) (seqs [
      callA Idx.outerPhase [N] tmp,
      when (.lt (C 0) (.len tmp)) (seqs [.assign g (ix tmp (C 0)),
        when (andE (btw (C 1) (V g) (V N)) (.eq (.mod (V N) (V g)) (C 0))) (.assign dd (V g))]),
      .assign k (.add (V k) (C 1))])),
    when (.eq (V dd) (C 0)) (seqs [
      .assign lo (C 3), .assign hi (.sub (V N) (C 2)), .assign step (C 2),
      callA Idx.trialDiv [N, lo, hi, step] tmp,
      when (.lt (C 0) (.len tmp)) (.assign dd (ix tmp (C 0)))]),
    .push 0 (V dd)]

/-! ### The outer phase, Steps 1–2 (procedure 15) -/

/-! Registers of the setup (Steps 1–2). Scalars: `N` (input), `g0`, `g1`, `d`, `i`, `j`
counters, `g` a gate value, `st` status (`0` running, `1` restart, `2` early split),
`nch` = `L_ch`, `M`, `W`, `Kch`. Arrays: `0` status word, `sw` setup word, `prm`, `tmp`,
`cin` = `C.input`, `c1`, `c2`, `buf`. -/
namespace RP
abbrev N : ℕ := 0
abbrev g0 : ℕ := 1
abbrev g1 : ℕ := 2
abbrev d : ℕ := 3
abbrev i : ℕ := 4
abbrev j : ℕ := 5
abbrev g : ℕ := 6
abbrev st : ℕ := 7
abbrev nch : ℕ := 8
abbrev M : ℕ := 9
abbrev W : ℕ := 10
abbrev Kch : ℕ := 11
-- arrays
abbrev sw : ℕ := 1
abbrev prm : ℕ := 2
abbrev tmp : ℕ := 3
abbrev cin : ℕ := 4
abbrev c1 : ℕ := 5
abbrev c2 : ℕ := 6
abbrev buf : ℕ := 7
end RP

open RP in
/-- `buf := F.input` for the form with coefficient vector array `c`:
`F.input = [c₀, …, c_d]`, `cᵢ = h̄ᵢ + 3c̃ᵢ` (`i < d`), `c_d = M + 3W + 1 + 3c̃_d`
(`PolyCtx.coeff`). -/
def ichInputS (c : ℕ) : Stmt :=
  seqs [.clear buf,
    forS i (C 0) (V d)
      (.push buf (.add (ix cin (.add (C 3) (V i))) (.mul (C 3) (ix c (V i))))),
    .push buf (.add (.add (.add (V M) (.mul (C 3) (V W))) (C 1)) (.mul (C 3) (ix c (V d))))]

open RP in
/-- Draw the `L_ch` characters of one side (Lemma 5.1(3) sampler, `[]` = restart) and append
them to the setup word. The sampler is entered from the frame of `lemma_5_1_3_sampler`: scalars
`[N, K_ch]`, array `0` = `F.input`. -/
def charsS (L : LibIx) (c : ℕ) : Stmt :=
  seqs [ichInputS c,
    forS j (C 0) (V nch) (when (.eq (V st) (C 0)) (seqs [.call L.ich [N, Kch] [buf] [] [tmp],
      .ite (.eq (.len tmp) (C 0)) (.assign st (C 1)) (appendA sw tmp i)]))]

open RP in
/-- **Steps 1–2 of an outer phase** (`Phase.setupLaw`), convention (A), input `[N]`. Arrays on
exit: `0` = `[0]` (restart), `[1, g]` (early proper split, `SetupOut.early`) or `[2]` (setup
done); `1` = the setup word; `2` = the parameter word. Steps: `(g₀, g₁) ∼ Unif(G_box)`,
`h₀ ∼ irrF3`, `c̃⁽¹⁾, c̃⁽²⁾ ∼ P_alg`, the gates `Phase.gate` in the order of `Phase.gates`, the
`2 L_ch` characters. Any sampler timeout restarts. -/
def phaseSetupS (L : LibIx) : Stmt :=
  seqs [
    .clear 0, .clear sw, .assign st (C 0),
    callA L.params [N] prm, .assign d (ix prm (C PW.d)), .assign nch (ix prm (C PW.Lch)),
    .assign M (ix prm (C PW.M)), .assign W (ix prm (C PW.W)), .assign Kch (ix prm (C PW.Kch)),
    callA L.gbox [N] tmp,
    .ite (.eq (.len tmp) (C 0)) (.assign st (C 1))
      (.seq (.assign g0 (ix tmp (C 0))) (.assign g1 (ix tmp (C 1)))),
    when (.eq (V st) (C 0)) (seqs [callA L.irrF3 [N] tmp,
      .ite (.eq (.len tmp) (C 0)) (.assign st (C 1))
        (seqs [.clear cin, .push cin (V N), .push cin (V g0), .push cin (V g1),
          appendA cin tmp i])]),
    when (.eq (V st) (C 0))
      (.seq (callB L.palg cin c1) (when (.eq (.len c1) (C 0)) (.assign st (C 1)))),
    when (.eq (V st) (C 0))
      (.seq (callB L.palg cin c2) (when (.eq (.len c2) (C 0)) (.assign st (C 1)))),
    when (.eq (V st) (C 0)) (seqs [
      copyA buf cin i, appendA buf c1 i, appendA buf c2 i, callB L.gates buf tmp,
      forS j (C 0) (.len tmp) (seqs [.assign g (ix tmp (V j)),
        when (andE (.eq (V st) (C 0)) (neE (V g) (C 1)))
          (.ite (.lt (V g) (V N)) (.seq (setOut [C 1, V g]) (.assign st (C 2)))
            (.assign st (C 1)))])]),
    when (.eq (V st) (C 0)) (seqs [copyA sw buf i, charsS L c1, charsS L c2]),
    .ite (.eq (V st) (C 0)) (setOut [C 2]) (when (.eq (V st) (C 1)) (setOut [C 0]))]

/-! ### The outer phase, Step 3(b–c) (procedure 16) -/

/-! Registers of one trial (Step 3(b–c)). Scalars: `N`, `w` (inputs), `x1`, `y1` the reduced
vector, `g`, `g2` its gcds with `N`, `sh` = `⌊½√N⌋`, `ok`, `d`, `i`, `j` counters, `q` current
root, `st` (`0` running, `1` reject, `2` split), `tag`, `nA` = `|A|`, `r0`, `Q0`, `g0`, `g1`,
`cdp` = `c_{1,d} c_{2,d}`, `M`, `W`, `zero`, `one`, `gs` the split value. Arrays: `0` output, `sw`
setup word, `prm`, `tmp`, `facX`, `facY`, `din` descent input, `trees`, `dres` descent output,
`roots` (`A` then `B`), `nil` (always empty). -/
namespace RT
abbrev N : ℕ := 0
abbrev w : ℕ := 1
abbrev x1 : ℕ := 2
abbrev y1 : ℕ := 3
abbrev g : ℕ := 4
abbrev g2 : ℕ := 5
abbrev sh : ℕ := 6
abbrev ok : ℕ := 7
abbrev d : ℕ := 8
abbrev i : ℕ := 9
abbrev q : ℕ := 10
abbrev st : ℕ := 11
abbrev tag : ℕ := 12
abbrev nA : ℕ := 13
abbrev r0 : ℕ := 14
abbrev Q0 : ℕ := 15
abbrev g0 : ℕ := 16
abbrev g1 : ℕ := 17
abbrev cdp : ℕ := 18
abbrev M : ℕ := 19
abbrev W : ℕ := 20
abbrev zero : ℕ := 21
abbrev one : ℕ := 22
abbrev j : ℕ := 23
abbrev gs : ℕ := 24
-- arrays
abbrev sw : ℕ := 1
abbrev prm : ℕ := 2
abbrev tmp : ℕ := 3
abbrev facX : ℕ := 4
abbrev facY : ℕ := 5
abbrev din : ℕ := 6
abbrev trees : ℕ := 7
abbrev dres : ℕ := 8
abbrev roots : ℕ := 9
abbrev nil : ℕ := 10
end RT

open RT in
/-- `c_{ι,d} = M + 3W + 1 + 3c̃⁽ι⁾_d` read from the setup word at index `idx`. -/
def cdT (idx : Expr) : Expr :=
  .add (.add (.add (V M) (.mul (C 3) (V W))) (C 1)) (.mul (C 3) (ix sw idx))

open RT in
/-- Step 3(c): the `2r₀` descent trees, roots `A` then `B` increasing (`DOut.seqList`), stopping
at the first FAIL (reject) or SPLIT (verified, else reject); output the relation word. -/
def descentsS : Stmt :=
  let d3 : Expr := .add (V d) (C 3)
  seqs [
    .clear roots,
    forS i (C 0) (.div (.len facX) (C 2)) (.push roots (ix facX (.mul (C 2) (V i)))),
    .assign nA (.len roots),
    forS i (C 0) (.div (.len facY) (C 2)) (.push roots (ix facY (.mul (C 2) (V i)))),
    .assign st (C 0), .clear trees,
    forS j (C 0) (.len roots) (when (.eq (V st) (C 0)) (seqs [
      .assign q (ix roots (V j)),
      .clear din, appendRange din sw i (C 0) d3, .push din (V q),
      appendRange din sw i d3 (.add (.mul (C 3) (V d)) (C 5)),
      callB Idx.descent din dres, .assign tag (ix dres (C 0)),
      .ite (.eq (V tag) (C 0)) (.assign st (C 1))
        (.ite (.eq (V tag) (C 1))
          (seqs [.assign gs (ix dres (C 1)),
            .ite (andE (btw (C 1) (V gs) (V N)) (.eq (.mod (V N) (V gs)) (C 0)))
              (.assign st (C 2)) (.assign st (C 1))])
          (seqs [.push trees (V q), .push trees (.sub (.len dres) (C 1)),
            appendRange trees dres i (C 1) (.len dres)]))])),
    .ite (.eq (V st) (C 1)) (setOut [C 0])
      (.ite (.eq (V st) (C 2)) (setOut [C 1, V gs])
        (seqs [setOut [C 2, V nA], appendRange 0 roots i (C 0) (V nA),
          .push 0 (.sub (.len roots) (V nA)), appendRange 0 roots i (V nA) (.len roots),
          appendA 0 trees i]))]

open RT in
/-- **One trial of Step 3(b–c)** (`Phase.trialLaw`) on a unit `w = z² mod N`. Arrays on entry:
`1` setup word, `2` parameter word. Output `[0]` (reject), `[1, g]` (proper split) or
`2 ::` relation word. Lagrange–Gauss on `L_w` (basis `(N, 0), (w, 1)`, `lgOut`), the two gcd
gates, the range check, `Factor(x₁)`, `Factor(y₁)`, the root-set check (`relCheck`), the
descents. -/
def phaseTrialS (L : LibIx) : Stmt :=
  let rng (x : ℕ) : Expr := andE (le (C 2) (V x)) (le (V x) (V sh))
  seqs [
    .clear 0, .assign zero (C 0), .assign one (C 1),
    callA L.lg [N, zero, w, one] tmp,
    .assign x1 (ix tmp (C 0)), .assign y1 (ix tmp (C 1)),
    when (.lt (V x1) (C 0))
      (.seq (.assign x1 (.sub (C 0) (V x1))) (.assign y1 (.sub (C 0) (V y1)))),
    callA Idx.gcd [x1, N] tmp, .assign g (ix tmp (C 0)),
    callA Idx.gcd [y1, N] tmp, .assign g2 (ix tmp (C 0)),
    .ite (btw (C 1) (V g) (V N)) (setOut [C 1, V g])
    (.ite (btw (C 1) (V g2) (V N)) (setOut [C 1, V g2])
    (seqs [
      .assign sh (ix prm (C PW.sqrtHalf)),
      .assign ok (andE (andE (rng x1) (rng y1)) (andE (.eq (V g) (C 1)) (.eq (V g2) (C 1)))),
      .ite (notE (V ok)) (setOut [C 0])
      (seqs [
        callA Idx.factorPos [x1] facX, callA Idx.factorPos [y1] facY,
        .assign d (ix prm (C PW.d)), .assign r0 (ix prm (C PW.r0)),
        .assign Q0 (ix prm (C PW.Q0)), .assign M (ix prm (C PW.M)),
        .assign W (ix prm (C PW.W)),
        .assign g0 (ix sw (C 1)), .assign g1 (ix sw (C 2)),
        .assign cdp (.mul (cdT (.add (.mul (C 2) (V d)) (C 3)))
          (cdT (.add (.mul (C 3) (V d)) (C 4)))),
        .call Idx.relCheck [N, g0, g1, Q0, r0, cdp] [nil, facX, facY] [] [tmp],
        .ite (notE (ix tmp (C 0))) (setOut [C 0]) descentsS])]))]

/-! ### The outer phase, Steps 4–5 (procedure 17) -/

/-! Registers of Steps 4–5. Scalars: `N`, `R` (inputs; `R = R_tot` accepted relations), `off`
offset in the relation store, `r`, `i`, `t` counters, `Ln` a relation length, `found`, `D` row
length, `Y`, `Z`, `g`, `x`, `lhs`, `rhs`, `side`, `l1`, `l2`, `l3` (the bits of `λ`), `d`, `M`,
`W`. Arrays: `0` output, `sw`, `prm`, `wacc` (`w_m`), `zacc` (sealed `z_m`), `rels` (relation
words, each preceded by its length), `mat` parity matrix, `tmp`, `buf`, `ker`, `xsel` (`x`),
`sl` side list, `beta1`, `beta2` (outputs of Lemma 5.2, tag first), `sqIn` (`F.input`). -/
namespace RZ
abbrev N : ℕ := 0
abbrev R : ℕ := 1
abbrev off : ℕ := 2
abbrev r : ℕ := 3
abbrev Ln : ℕ := 4
abbrev i : ℕ := 5
abbrev t : ℕ := 6
abbrev found : ℕ := 7
abbrev D : ℕ := 8
abbrev Y : ℕ := 9
abbrev Z : ℕ := 10
abbrev g : ℕ := 11
abbrev x : ℕ := 12
abbrev lhs : ℕ := 13
abbrev rhs : ℕ := 14
abbrev side : ℕ := 15
abbrev l1 : ℕ := 16
abbrev l2 : ℕ := 17
abbrev l3 : ℕ := 18
abbrev d : ℕ := 19
abbrev M : ℕ := 20
abbrev W : ℕ := 21
-- arrays
abbrev sw : ℕ := 1
abbrev prm : ℕ := 2
abbrev wacc : ℕ := 3
abbrev zacc : ℕ := 4
abbrev rels : ℕ := 5
abbrev mat : ℕ := 6
abbrev tmp : ℕ := 7
abbrev buf : ℕ := 8
abbrev ker : ℕ := 9
abbrev xsel : ℕ := 10
abbrev sl : ℕ := 11
abbrev beta1 : ℕ := 12
abbrev beta2 : ℕ := 13
abbrev sqIn : ℕ := 14
end RZ

open RZ in
/-- Append to `dst` the relations `r` with `x_r = 1`, each preceded by its length. -/
def selRelsS (dst : ℕ) : Stmt :=
  let o1 : Expr := .add (V off) (C 1)
  seqs [.assign off (C 0),
    forS r (C 0) (V R) (seqs [
      .assign Ln (ix rels (V off)),
      when (.eq (ix xsel (V r)) (C 1))
        (.seq (.push dst (V Ln)) (appendRange dst rels i o1 (.add o1 (V Ln)))),
      .assign off (.add o1 (V Ln))])]

open RZ in
/-- Side `ι` (`side = 0, 1`) of Step 4: the side list of the selected relations
(`Phase.sideList`), then Lemma 5.2 into `beta`, entered from the frame of `lemma_5_2_prog`: scalars
`[N, M]`, arrays `F.input` (built in `sqIn`) and the pairs `sl`; `coff` is the offset of `c̃⁽ι⁾`
in the setup word. -/
def sqrtSideS (L : LibIx) (s : ℤ) (beta : ℕ) (coff : Expr) : Stmt :=
  seqs [
    .assign side (C s), copyA buf sw i, .push buf (V side), selRelsS buf,
    callB L.sideList buf sl,
    .clear sqIn,
    forS i (C 0) (V d)
      (.push sqIn (.add (ix sw (.add (C 3) (V i))) (.mul (C 3) (ix sw (.add coff (V i)))))),
    .push sqIn (.add (.add (.add (V M) (.mul (C 3) (V W))) (C 1))
      (.mul (C 3) (ix sw (.add coff (V d))))),
    .call L.sqrt [N, M] [sqIn, sl] [] [beta]]

open RZ in
/-- **Steps 4–5** (`Phase.finish`, then `gcd(∏_T z − Y, N)`), arrays on entry: `1` setup word,
`2` parameter word, `3` the `w_m`, `4` the `z_m`, `5` the relation words of the `R` accepted
trials. Output `[d*]` (proper) or `[]` (restart). Parity matrix (`parityRow`), three null-space
vectors (`kernel3`), the nonzero `λ ∈ 𝔽₂³` in lexicographic order (`λ = (t/4, t/2 mod 2,
t mod 2)`, `t = 1, …, 7`, `Phase.lambdas`) until both square roots exist, `Y`, the checks
`gcd(Y, N) = 1`, `Y² ≡ ∏_T w_m`, and Step 5. -/
def phaseFinishS (L : LibIx) : Stmt :=
  let o1 : Expr := .add (V off) (C 1)
  let xr : Expr :=
    .add (.add (.mul (V l1) (ix ker (V r))) (.mul (V l2) (ix ker (.add (V R) (V r)))))
      (.mul (V l3) (ix ker (.add (.mul (C 2) (V R)) (V r))))
  seqs [
    .clear 0, .assign d (ix prm (C PW.d)), .assign M (ix prm (C PW.M)),
    .assign W (ix prm (C PW.W)),
    .clear mat, .assign off (C 0), .assign D (C 0),
    forS r (C 0) (V R) (seqs [
      .assign Ln (ix rels (V off)), copyA buf sw i, appendRange buf rels i o1 (.add o1 (V Ln)),
      callB L.parityRow buf tmp, .assign D (.len tmp), appendA mat tmp i,
      .assign off (.add o1 (V Ln))]),
    .clear buf, .push buf (V R), .push buf (V D), appendA buf mat i,
    callB L.kernel3 buf ker,
    when (.lt (C 0) (.len ker)) (seqs [
      .assign found (C 0),
      forS t (C 1) (C 8) (when (.eq (V found) (C 0)) (seqs [
        .assign l1 (.div (V t) (C 4)), .assign l2 (.mod (.div (V t) (C 2)) (C 2)),
        .assign l3 (.mod (V t) (C 2)),
        .clear xsel, forS r (C 0) (V R) (.push xsel (.mod xr (C 2))),
        sqrtSideS L 0 beta1 (.add (V d) (C 3)),
        sqrtSideS L 1 beta2 (.add (.mul (C 2) (V d)) (C 4)),
        when (andE (.eq (ix beta1 (C 0)) (C 1)) (.eq (ix beta2 (C 0)) (C 1))) (seqs [
          .assign found (C 1), copyA buf sw i, selRelsS buf, .push buf (.len beta1),
          appendA buf beta1 i, appendA buf beta2 i,
          callB L.yval buf tmp, .assign Y (ix tmp (C 0))])])),
      when (V found) (seqs [
        callA Idx.gcd [Y, N] tmp, .assign g (ix tmp (C 0)),
        .assign lhs (.mod (.mul (V Y) (V Y)) (V N)), .assign rhs (C 1), .assign Z (C 1),
        forS r (C 0) (V R) (when (.eq (ix xsel (V r)) (C 1)) (seqs [
          .assign rhs (.mod (.mul (V rhs) (ix wacc (V r))) (V N)),
          .assign Z (.mod (.mul (V Z) (ix zacc (V r))) (V N))])),
        when (andE (.eq (V g) (C 1)) (.eq (V lhs) (.mod (V rhs) (V N)))) (seqs [
          .assign x (.mod (.sub (V Z) (V Y)) (V N)), callA Idx.gcd [x, N] tmp,
          .assign g (ix tmp (C 0)),
          when (btw (C 1) (V g) (V N)) (setOut [V g])])])])]

/-! ### The outer phase (procedure 2) -/

/-! Registers of the outer phase. Scalars: `N` (input), `st` (`0` running, `1` finished), `R` =
`R_tot`, `Mc` = `M_cap`, `m` trial counter, `acc` accepted count, `z`, `g`, `w`, `K` = `N − 1`,
`cap` draw cap, `tag`, `i`. Arrays: `0` output, `sw`, `prm`, `tmp`, `wacc`, `zacc`, `rels`,
`dims`, `nil`. -/
namespace RO
abbrev N : ℕ := 0
abbrev st : ℕ := 1
abbrev R : ℕ := 2
abbrev Mc : ℕ := 3
abbrev m : ℕ := 4
abbrev acc : ℕ := 5
abbrev z : ℕ := 6
abbrev g : ℕ := 7
abbrev w : ℕ := 8
abbrev K : ℕ := 9
abbrev cap : ℕ := 10
abbrev tag : ℕ := 11
abbrev i : ℕ := 12
-- arrays
abbrev sw : ℕ := 1
abbrev prm : ℕ := 2
abbrev tmp : ℕ := 3
abbrev wacc : ℕ := 4
abbrev zacc : ℕ := 5
abbrev rels : ℕ := 6
abbrev dims : ℕ := 7
abbrev nil : ℕ := 8
end RO

open RO in
/-- Step 3(a) and one trial (`Blind.scan`, one element): `z ∼ Unif{1, …, N − 1}` (capped;
timeout restarts), `gcd(z, N) > 1` returns it, else the trial on `w = z² mod N`; an accepted
trial stores `w`, the sealed `z`, and its relation word. -/
def phaseStepS : Stmt :=
  seqs [
    callA Idx.unif [K, cap] tmp,
    .ite (.eq (.len tmp) (C 0)) (.assign st (C 1))
      (seqs [
        .assign z (.add (ix tmp (C 0)) (C 1)), callA Idx.gcd [z, N] tmp,
        .assign g (ix tmp (C 0)),
        .ite (.lt (C 1) (V g)) (.seq (setOut [V g]) (.assign st (C 1)))
          (seqs [
            .assign w (.mod (.mul (V z) (V z)) (V N)),
            .call Idx.phaseTrial [N, w] [nil, sw, prm] [] [tmp],
            .assign tag (ix tmp (C 0)),
            .ite (.eq (V tag) (C 1)) (.seq (setOut [ix tmp (C 1)]) (.assign st (C 1)))
              (when (.eq (V tag) (C 2)) (seqs [
                .push wacc (V w), .push zacc (V z), .push rels (.sub (.len tmp) (C 1)),
                appendRange rels tmp i (C 1) (.len tmp), .assign acc (.add (V acc) (C 1))]))])]),
    .assign m (.add (V m) (C 1))]

open RO in
/-- **One outer phase** (Def. 6.1 Steps 1–5; `Phase.outerPhase`), convention (A), input `[N]`,
output `[d*]` (a proper divisor) or `[]` (restart). Steps 1–2 (`phaseSetupS`), then up to `M_cap`
trials stopping once `R_tot` are accepted (`Blind.scan`), then Steps 4–5 (`phaseFinishS`); fewer
than `R_tot` accepted trials restart. -/
def phaseS (L : LibIx) : Stmt :=
  seqs [
    .clear 0, .assign st (C 0),
    .call Idx.phaseSetup [N] [] [] [tmp, sw, prm],
    .assign tag (ix tmp (C 0)),
    .ite (.eq (V tag) (C 1)) (.seq (setOut [ix tmp (C 1)]) (.assign st (C 1)))
      (when (.eq (V tag) (C 0)) (.assign st (C 1))),
    when (.eq (V st) (C 0)) (seqs [
      callB L.dims sw dims, .assign R (ix dims (C 1)), .assign Mc (ix dims (C 2)),
      .assign m (C 0), .assign acc (C 0), .clear wacc, .clear zacc, .clear rels,
      .assign K (.sub (V N) (C 1)), .assign cap (ix prm (C PW.drawCap)),
      .while (andE (.eq (V st) (C 0)) (andE (.lt (V m) (V Mc)) (.lt (V acc) (V R)))) phaseStepS,
      when (.eq (V st) (C 0))
        (.ite (.lt (V acc) (V R)) (.assign st (C 1))
          (seqs [.call Idx.phaseFinish [N, R] [nil, sw, prm, wacc, zacc, rels] [] [0],
            .assign st (C 1)]))])]

/-! ### `DescentTree` (procedure 3) and `AlgNode` (procedure 4) -/

/-! Registers shared by `DescentTree` and `AlgNode`. Scalars `0–4` are the `AlgNode` inputs
`side` (`0` = `ι = 1`), `q`, `r_q`, `sig` = `σ_par`, `fuel` (for `DescentTree`, `q` = `q₀`,
`rq` = `r^{rat}_{q₀}`). Then `N`, `g0`, `g1`, `d`, `g`, `ok`, `Sk` = `S_skew`, `j` bucket, `J`,
`found`, `T` = `T_try`, `E` = `E_q`, `k` trial counter, `res` (`0` running, `1` accepted, `2` FAIL,
`3` SPLIT), `a`, `b` the drawn pair, `got`, `att`, `pcap` proposal cap, `r` = `|H|`, `t`, `t2`
counters, `dl` = `Δ_t`, `dp` = `Δ′_t`, `sh` = `⌊½√N⌋`, `fi`, `Ci` = `C_ι`, `Ci2` = `C_ι′`, `X`,
`one`, `kk` = `min(j + 2, J)`, `u1`, `y1`, `u2`, `y2` tuned pairs, `num1`, `den1`, `num2`, `den2`,
`dcap` draw cap, `num`, `den`, `i`, `M`, `W`, `B`, `ycp` = `y(j)`, `cdS`, `cdO` leading
coefficients, `p`, `cr` child residue, `s2`, `sig2`, `fuel2` child inputs, `tag`, `kap`, `other` =
`1 − side`, `nrat`, `ex`, `big` = `2^100`, `nalg`, `nalg2`.
Arrays: `0` output, `ctx` the descent input, `H` history (`a*, b*, y*₁, y*₂` per entry), `prm`,
`tmp`, `fin` leaf input, `cres` child output, `nil`, `kids` (`side, p` pairs), `rels`
collected node words, `facs` (`AlgNode`: the `Δ′_t` factorizations; root: that of `n_rat`),
`facC` (`C_ι`; root: `n_alg`), `facC2` (`C_ι′`; root: `n′_alg`), `H2` child history, `aIn`, `kt`. -/
namespace RN
abbrev side : ℕ := 0
abbrev q : ℕ := 1
abbrev rq : ℕ := 2
abbrev sig : ℕ := 3
abbrev fuel : ℕ := 4
abbrev N : ℕ := 5
abbrev g0 : ℕ := 6
abbrev g1 : ℕ := 7
abbrev d : ℕ := 8
abbrev g : ℕ := 9
abbrev ok : ℕ := 10
abbrev Sk : ℕ := 11
abbrev j : ℕ := 12
abbrev J : ℕ := 13
abbrev found : ℕ := 14
abbrev T : ℕ := 15
abbrev E : ℕ := 16
abbrev k : ℕ := 17
abbrev res : ℕ := 18
abbrev a : ℕ := 19
abbrev b : ℕ := 20
abbrev got : ℕ := 21
abbrev att : ℕ := 22
abbrev pcap : ℕ := 23
abbrev r : ℕ := 24
abbrev t : ℕ := 25
abbrev t2 : ℕ := 26
abbrev dl : ℕ := 27
abbrev dp : ℕ := 28
abbrev sh : ℕ := 29
abbrev fi : ℕ := 30
abbrev Ci : ℕ := 31
abbrev Ci2 : ℕ := 32
abbrev X : ℕ := 33
abbrev one : ℕ := 34
abbrev kk : ℕ := 35
abbrev u1 : ℕ := 36
abbrev y1 : ℕ := 37
abbrev u2 : ℕ := 38
abbrev y2 : ℕ := 39
abbrev num1 : ℕ := 40
abbrev den1 : ℕ := 41
abbrev num2 : ℕ := 42
abbrev den2 : ℕ := 43
abbrev dcap : ℕ := 44
abbrev num : ℕ := 45
abbrev den : ℕ := 46
abbrev i : ℕ := 47
abbrev M : ℕ := 48
abbrev W : ℕ := 49
abbrev B : ℕ := 50
abbrev ycp : ℕ := 51
abbrev cdS : ℕ := 52
abbrev cdO : ℕ := 53
abbrev p : ℕ := 54
abbrev cr : ℕ := 55
abbrev s2 : ℕ := 56
abbrev sig2 : ℕ := 57
abbrev fuel2 : ℕ := 58
abbrev tag : ℕ := 59
abbrev kap : ℕ := 60
abbrev other : ℕ := 61
abbrev nrat : ℕ := 62
abbrev ex : ℕ := 63
abbrev big : ℕ := 64
abbrev nalg : ℕ := 65
abbrev nalg2 : ℕ := 66
-- arrays
abbrev ctx : ℕ := 1
abbrev H : ℕ := 2
abbrev prm : ℕ := 3
abbrev tmp : ℕ := 4
abbrev fin : ℕ := 5
abbrev cres : ℕ := 7
abbrev nil : ℕ := 8
abbrev kids : ℕ := 9
abbrev rels : ℕ := 10
abbrev facs : ℕ := 11
abbrev facC : ℕ := 12
abbrev facC2 : ℕ := 13
abbrev H2 : ℕ := 14
abbrev aIn : ℕ := 15
abbrev kt : ℕ := 16
end RN

open RN in
/-- Read `N, g₀, g₁` from the descent input and the parameters from the parameter word. -/
def loadCtxS (L : LibIx) : Stmt :=
  seqs [
    .assign N (ix ctx (C 0)), .assign g0 (ix ctx (C 1)), .assign g1 (ix ctx (C 2)),
    callA L.params [N] prm,
    .assign d (ix prm (C PW.d)), .assign J (ix prm (C PW.J)), .assign M (ix prm (C PW.M)),
    .assign W (ix prm (C PW.W)), .assign B (ix prm (C PW.B)), .assign Sk (ix prm (C PW.Sskew)),
    .assign sh (ix prm (C PW.sqrtHalf)), .assign pcap (ix prm (C PW.propCap)),
    .assign dcap (ix prm (C PW.drawCap)), .assign one (C 1), .assign big (C (2 ^ 100))]

open RN in
/-- `dst := Y_k` (`Params.Y`: `Y₀ = Q₀`, the ladder for `k < J`, `B` beyond). -/
def yAtS (dst : ℕ) (kE : Expr) : Stmt :=
  .ite (.eq kE (C 0)) (.assign dst (ix prm (C PW.Y0)))
    (.ite (.lt kE (V J)) (.assign dst (ix prm (.add (C PW.Y0) kE)))
      (.assign dst (ix prm (C PW.B))))

open RN in
/-- Offset of `c̃⁽ι⁾` in the descent input (`ι` given as `0/1`). -/
def coffE (sideE : Expr) : Expr :=
  .add (.add (V d) (C 4)) (.mul sideE (.add (V d) (C 1)))

open RN in
/-- `c_{ι,d} = M + 3W + 1 + 3c̃⁽ι⁾_d` (`DescCtx.cds`). -/
def cdE (sideE : Expr) : Expr :=
  .add (.add (.add (V M) (.mul (C 3) (V W))) (C 1)) (.mul (C 3) (ix ctx (.add (coffE sideE) (V d))))

open RN in
/-- `dst := f_ι(a, b)` (`DescCtx.fs`, via the `formEval` leaf). -/
def formEvalS (L : LibIx) (sideE : Expr) (dst : ℕ) : Stmt :=
  seqs [.clear fin, appendRange fin ctx i (C 0) (.add (V d) (C 3)),
    appendRange fin ctx i (coffE sideE) (.add (coffE sideE) (.add (V d) (C 1))),
    .push fin (V a), .push fin (V b), callB L.formEval fin tmp, .assign dst (ix tmp (C 0))]

open RN in
/-- `a ∼ Unif(Λ_{q,r_q} ∩ B_q)` by at most `⌈10⁴(L̂₁+1)³⌉` proposals (`got = 0`: timeout). -/
def drawS (L : LibIx) : Stmt :=
  seqs [.assign got (C 0), .assign att (C 0),
    .while (andE (.eq (V got) (C 0)) (.lt (V att) (V pcap))) (seqs [
      callA L.boxProp [q, rq, E] tmp,
      when (.lt (C 0) (.len tmp))
        (seqs [.assign a (ix tmp (C 0)), .assign b (ix tmp (C 1)), .assign got (C 1)]),
      .assign att (.add (V att) (C 1))])]

open RN in
/-- `[nu, de] := w̃_{y,u}(n)` with `n` given by the factorization word `fac`. The evaluator is
entered from the frame of `lemma_3_5_1_eval`: scalars `[y₁, u₀]`, array `0` = `fac`. -/
def wtS (L : LibIx) (y u fac nu de : ℕ) : Stmt :=
  seqs [.call L.wt [y, u] [fac] [] [tmp], .assign nu (ix tmp (C 0)), .assign de (ix tmp (C 1))]

open RN in
/-- `X := M a^d`. -/
def powMS : Stmt := .seq (.assign X (V M)) (forS i (C 0) (V d) (.assign X (.mul (V X) (V a))))

open RN in
/-- `1 ≤ x ≤ ⌊½√N⌋`. -/
def inRange (x : ℕ) : Expr := andE (le (C 1) (V x)) (le (V x) (V sh))

open RN in
/-- The gate before a child call and the call (`DescCtx.childGate`): `g* = gcd(p, N)` (SPLIT if
proper, FAIL if `N`), `p ∤ b` (else FAIL), then `AlgNode(s2, p, a b⁻¹ mod p; hist)` with sign
`sig2` and fuel `fuel2`; its node words are appended to `rels`. Sets `tag` (`1` FAIL, `3` SPLIT
with value `g`). -/
def childCallS (hist : ℕ) : Stmt :=
  seqs [
    callA Idx.gcd [p, N] tmp, .assign g (ix tmp (C 0)),
    .ite (btw (C 1) (V g) (V N)) (.assign tag (C 3))
    (.ite (.eq (V g) (V N)) (.assign tag (C 1))
    (.ite (.eq (.mod (V b) (V p)) (C 0)) (.assign tag (C 1))
    (seqs [
      callA Idx.modInv [b, p] tmp,
      .assign cr (.mod (.mul (.mod (V a) (V p)) (ix tmp (C 0))) (V p)),
      .call Idx.algNode [s2, p, cr, sig2, fuel2] [nil, ctx, hist, prm] [] [cres],
      .ite (.eq (ix cres (C 0)) (C 0)) (.assign tag (C 1))
        (.ite (.eq (ix cres (C 0)) (C 1)) (.seq (.assign g (ix cres (C 1))) (.assign tag (C 3)))
          (appendRange rels cres i (C 1) (.len cres)))])))]

open RN in
/-- One trial of the root step (`DescCtx.rootTrial` / `rootTrialT`). -/
def rootTrialS (L : LibIx) : Stmt :=
  seqs [drawS L,
    .ite (.eq (V got) (C 0)) (.assign res (C 2))
    (seqs [callA Idx.gcd [a, b] tmp,
      when (.eq (ix tmp (C 0)) (C 1)) (seqs [
        .assign X (.sub (.mul (V a) (V g1)) (.mul (V b) (V g0))),
        callA Idx.gcd [X, N] tmp, .assign g (ix tmp (C 0)),
        .ite (btw (C 1) (V g) (V N)) (.assign res (C 3))
        (when (neE (V g) (V N)) (seqs [
          .assign nrat (.div (V X) (V q)),
          formEvalS L (C 0) nalg, formEvalS L (C 1) nalg2,
          when (andE (andE (inRange nrat) (inRange nalg)) (inRange nalg2)) (seqs [
            callA Idx.factorPos [nrat] facs, callA Idx.factorPos [nalg] facC,
            callA L.tuned [N, nrat, one, J] tmp,
            .assign u1 (ix tmp (C 0)), .assign y1 (ix tmp (C 1)),
            powMS, .assign kk (C 2), callA L.tuned [N, X, one, kk] tmp,
            .assign u2 (ix tmp (C 0)), .assign y2 (ix tmp (C 1)),
            when (andE (le (V big) (V y1)) (le (V big) (V y2))) (seqs [
              wtS L y1 u1 facs num1 den1,
              .assign ok (.lt (C 0) (V num1)),
              forS i (C 0) (.div (.len facs) (C 2)) (seqs [
                .assign p (ix facs (.mul (C 2) (V i))),
                .assign ex (ix facs (.add (.mul (C 2) (V i)) (C 1))),
                when (andE (andE (.lt (.div (V y1) (C 2)) (V p)) (le (V p) (V y1)))
                    (.lt (C 1) (V ex))) (.assign ok (C 0))]),
              when (V ok) (seqs [
                wtS L y2 u2 facC num den,
                callA Idx.bern [num, den, dcap] tmp,
                .ite (.eq (.len tmp) (C 0)) (.assign res (C 2))
                  (when (.eq (ix tmp (C 0)) (C 1)) (.assign res (C 1)))])])])]))])])]

open RN in
/-- After the root accepts `a₀`: `FactorPos(n′_alg)`, the children `p₁ ∈ (B, Y₂]` of `n_alg`
(`childPrimes`), each gated and descended into with `AlgNode(1, p₁, a₀b₀⁻¹ mod p₁;
[(a₀, n_alg, n′_alg)])`, sign `+1`, fuel `J`. -/
def rootAcceptS : Stmt :=
  seqs [
    callA Idx.factorPos [nalg2] facC2,
    yAtS ycp (C 2), .assign cdS (cdE (C 0)),
    .call Idx.childPrimes [B, ycp, cdS] [nil, facC] [] [kids],
    .clear H, .push H (V a), .push H (V b), .push H (V nalg), .push H (V nalg2),
    .clear rels, .assign tag (C 0),
    .assign s2 (C 0), .assign sig2 (C 1), .assign fuel2 (V J),
    forS t (C 0) (.len kids)
      (when (.eq (V tag) (C 0)) (.seq (.assign p (ix kids (V t))) (childCallS H))),
    .ite (.eq (V tag) (C 0)) (.seq (setOut [C 2, V a, V b, V nrat]) (appendA 0 rels i))
      (.ite (.eq (V tag) (C 3)) (setOut [C 1, V g]) (setOut [C 0]))]

open RN in
/-- **`DescentTree(q₀)`** (Def. 4.5(1); `DescCtx.descentTree`), convention (B): array `0` =
`descentInput C q₀ c₁ c₂`, output the descent word (`encodeDOut`). The precondition
`q₀ ∈ P₀(g₀, g₁)`, `q₀ ∤ c_{1,d} c_{2,d}` is not checked (it is a hypothesis of the laws). -/
def descentS (L : LibIx) : Stmt :=
  seqs [
    copyA ctx 0 i, .clear 0, loadCtxS L,
    .assign q (ix ctx (.add (V d) (C 3))),
    callA Idx.modInv [g1, q] tmp,
    .assign rq (.mod (.mul (.mod (V g0) (V q)) (ix tmp (C 0))) (V q)),
    callA L.nonSkew [q, rq, Sk] tmp,
    .ite (notE (ix tmp (C 0))) (setOut [C 0])
    (seqs [
      .assign kap (C 0), callA L.ttry [N, q, kap] tmp, .assign T (ix tmp (C 0)),
      callA L.efun [N, q] tmp, .assign E (ix tmp (C 0)),
      .assign res (C 0), .assign k (C 0),
      .while (andE (.eq (V res) (C 0)) (.lt (V k) (V T)))
        (.seq (rootTrialS L) (.assign k (.add (V k) (C 1)))),
      .ite (.eq (V res) (C 1)) rootAcceptS
        (.ite (.eq (V res) (C 3)) (setOut [C 1, V g]) (setOut [C 0]))])]

open RN in
/-- The checks of `AlgNode` before its trials (`DescCtx.nodeChecks`): `(q, r_q)` non-skewed,
`q ∤ y*_{t,ι′}`, `q ∤ b*_{t₁} a*_{t₂} − a*_{t₁} b*_{t₂}` (`t₁ < t₂`); result in `ok`. -/
def nodeChecksS (L : LibIx) : Stmt :=
  let h (o : Expr) (tt : ℕ) : Expr := ix H (.add (.mul (C 4) (V tt)) o)
  seqs [
    callA L.nonSkew [q, rq, Sk] tmp, .assign ok (ix tmp (C 0)),
    .assign r (.div (.len H) (C 4)),
    forS t (C 0) (V r)
      (when (.eq (.mod (h (.add (C 2) (V other)) t) (V q)) (C 0)) (.assign ok (C 0))),
    forS t (C 0) (V r) (forS t2 (.add (V t) (C 1)) (V r) (seqs [
      .assign X (.sub (.mul (h (C 1) t) (h (C 0) t2)) (.mul (h (C 0) t) (h (C 1) t2))),
      when (.eq (.mod (V X) (V q)) (C 0)) (.assign ok (C 0))]))]

open RN in
/-- The bucket `j` with `q ∈ I_j = (Y_{j+1}, Y_j]`, `j < J`, else `J` (`Params.bucket`). -/
def bucketS : Stmt :=
  seqs [.assign j (C 0), .assign found (C 0),
    .while (andE (.eq (V found) (C 0)) (.lt (V j) (V J))) (seqs [
      yAtS y1 (.add (V j) (C 1)), yAtS y2 (V j),
      .ite (andE (.lt (V y1) (V q)) (le (V q) (V y2))) (.assign found (C 1))
        (.assign j (.add (V j) (C 1)))])]

open RN in
/-- One trial of `AlgNode` (`DescCtx.nodeTrial` / `nodeTrialT`, Def. 4.5(2) bullets). -/
def nodeTrialS (L : LibIx) : Stmt :=
  let h (o : Expr) : Expr := ix H (.add (.mul (C 4) (V t)) o)
  seqs [drawS L,
    .ite (.eq (V got) (C 0)) (.assign res (C 2))
    (seqs [callA Idx.gcd [a, b] tmp,
      when (.eq (ix tmp (C 0)) (C 1)) (seqs [
        .assign X (.sub (.mul (V a) (V g1)) (.mul (V b) (V g0))),
        callA Idx.gcd [X, N] tmp, .assign g (ix tmp (C 0)),
        .ite (btw (C 1) (V g) (V N)) (.assign res (C 3))
        (when (neE (V g) (V N)) (seqs [
          .clear facs,
          -- paper order: range and `M_wed` checks on every `Δ_t` first (leaf mode 0) ...
          .clear aIn, .push aIn (C 0), .push aIn (V N), .push aIn (V g0), .push aIn (V g1),
          .push aIn (V q), .push aIn (V rq), .push aIn (V a), .push aIn (V b), .push aIn (V r),
          appendA aIn H i,
          callB L.aalg aIn tmp,
          when (.eq (ix tmp (C 0)) (C 1)) (seqs [
          -- ... then `FactorPos(Δ′_t)`, then the rest of `A_alg` (leaf mode 1).
          forS t (C 0) (V r) (seqs [
            assignAbs dl (.sub (.mul (h (C 1)) (V a)) (.mul (h (C 0)) (V b))),
            .assign dp (V dl),
            when (andE (neE (V dp) (C 0)) (.lt (C 1) (V q)))
              (.while (.eq (.mod (V dp) (V q)) (C 0)) (.assign dp (.div (V dp) (V q)))),
            callA Idx.factorPos [dp] tmp, .push facs (.len tmp), appendA facs tmp i]),
          .clear aIn, .push aIn (C 1), .push aIn (V N), .push aIn (V g0), .push aIn (V g1),
          .push aIn (V q), .push aIn (V rq), .push aIn (V a), .push aIn (V b), .push aIn (V r),
          appendA aIn H i, appendA aIn facs i,
          callB L.aalg aIn tmp,
          when (.eq (ix tmp (C 0)) (C 1)) (seqs [
            formEvalS L (V side) fi,
            when (.eq (.mod (V fi) (V q)) (C 0)) (seqs [
              .assign Ci (.div (V fi) (V q)), formEvalS L (V other) Ci2,
              when (andE (inRange Ci) (inRange Ci2)) (seqs [
                callA Idx.factorPos [Ci] facC, callA Idx.factorPos [Ci2] facC2,
                powMS,
                callA L.tuned [N, X, q, kk] tmp,
                .assign u1 (ix tmp (C 0)), .assign y1 (ix tmp (C 1)),
                callA L.tuned [N, X, one, kk] tmp,
                .assign u2 (ix tmp (C 0)), .assign y2 (ix tmp (C 1)),
                when (andE (le (V big) (V y1)) (le (V big) (V y2))) (seqs [
                  wtS L y1 u1 facC num1 den1, wtS L y2 u2 facC2 num2 den2,
                  .assign num (.mul (V num1) (V num2)), .assign den (.mul (V den1) (V den2)),
                  callA Idx.bern [num, den, dcap] tmp,
                  .ite (.eq (.len tmp) (C 0)) (.assign res (C 2))
                    (when (.eq (ix tmp (C 0)) (C 1)) (.assign res (C 1)))])])])])])]))])])]

open RN in
/-- After `AlgNode` accepts `a`: if `j + 3 ≤ J`, the children `p′ ∈ (B, y(j)]` of `C_ι` (side `ι`,
sign `−σ_par`) then of `C_ι′` (side `ι′`, sign `σ_par`), with history `H ++ [(a, f₁(a), f₂(a))]`
and fuel `fuel − 1`; output `2 :: [side, a, b, σ_par] ++` the children's node words. The
factorizations of `C_ι`, `C_ι′` are those of the accepting trial. -/
def nodeAcceptS (L : LibIx) : Stmt :=
  seqs [
    .ite (le (.add (V j) (C 3)) (V J))
    (seqs [
      copyA H2 H i, .push H2 (V a), .push H2 (V b),
      formEvalS L (C 0) fi, .push H2 (V fi), formEvalS L (C 1) fi, .push H2 (V fi),
      yAtS ycp (V kk), .assign cdS (cdE (V side)), .assign cdO (cdE (V other)),
      .clear kids,
      .call Idx.childPrimes [B, ycp, cdS] [nil, facC] [] [kt],
      forS t (C 0) (.len kt) (.seq (.push kids (V side)) (.push kids (ix kt (V t)))),
      .call Idx.childPrimes [B, ycp, cdO] [nil, facC2] [] [kt],
      forS t (C 0) (.len kt) (.seq (.push kids (V other)) (.push kids (ix kt (V t)))),
      .clear rels, .assign tag (C 0), .assign fuel2 (.sub (V fuel) (C 1)),
      forS t (C 0) (.div (.len kids) (C 2)) (when (.eq (V tag) (C 0)) (seqs [
        .assign s2 (ix kids (.mul (C 2) (V t))),
        .assign p (ix kids (.add (.mul (C 2) (V t)) (C 1))),
        .ite (.eq (V s2) (V side)) (.assign sig2 (.sub (C 0) (V sig))) (.assign sig2 (V sig)),
        childCallS H2])),
      .ite (.eq (V tag) (C 0))
        (.seq (setOut [C 2, V side, V a, V b, V sig]) (appendA 0 rels i))
        (.ite (.eq (V tag) (C 3)) (setOut [C 1, V g]) (setOut [C 0]))])
    (setOut [C 2, V side, V a, V b, V sig])]

open RN in
/-- **`AlgNode(ι, q, r_q; H)`** with sign `σ_par` and fuel (Def. 4.5(2); `DescCtx.algNode`).
Scalars `[side, q, r_q, σ_par, fuel]`, arrays `[_, ctx, H, prm]` (`ctx` the descent input);
output `[0]`, `[1, g]` or `2 ::` node words. Fuel `0` is FAIL (as `algNode 0`). -/
def algNodeS (L : LibIx) : Stmt :=
  seqs [
    .clear 0, loadCtxS L, .assign other (.sub (C 1) (V side)),
    .ite (.eq (V fuel) (C 0)) (setOut [C 0])
    (seqs [
      callA Idx.gcd [q, N] tmp, .assign g (ix tmp (C 0)),
      .ite (btw (C 1) (V g) (V N)) (setOut [C 1, V g])
      (.ite (.eq (V g) (V N)) (setOut [C 0])
      (seqs [
        nodeChecksS L,
        .ite (notE (V ok)) (setOut [C 0])
        (seqs [
          bucketS,
          .assign kap (C 1), callA L.ttry [N, q, kap] tmp, .assign T (ix tmp (C 0)),
          callA L.efun [N, q] tmp, .assign E (ix tmp (C 0)),
          .assign kk (.add (V j) (C 2)), when (.lt (V J) (V kk)) (.assign kk (V J)),
          .assign res (C 0), .assign k (C 0),
          .while (andE (.eq (V res) (C 0)) (.lt (V k) (V T)))
            (.seq (nodeTrialS L) (.assign k (.add (V k) (C 1)))),
          .ite (.eq (V res) (C 1)) (nodeAcceptS L)
            (.ite (.eq (V res) (C 3)) (setOut [C 1, V g]) (setOut [C 0]))])]))])]

/-! ### The procedures in table order -/

/-- Procedures `0 … 17` of the table, for the leaf entries `L`. -/
def mainProcs (L : LibIx) : List Stmt :=
  [factorS L, singleSplitS L, phaseS L, descentS L, algNodeS L, gcdS, modInvS, trialDivS,
    tdFactorS, unifS, bernS, factorPosS, childPrimesS, sortGroupS, relCheckS, phaseSetupS L,
    phaseTrialS L, phaseFinishS L]

theorem mainProcs_length (L : LibIx) : (mainProcs L).length = nMain := rfl

end FP

end IntegerFactorization
