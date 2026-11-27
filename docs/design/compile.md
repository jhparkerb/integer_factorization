# `Model.compile` and the cost model — design

Scope: (1) the correspondence between the cost model of `Model/Prog.lean` and the primitive
costs of the paper's §2.1 (PDF pp. 7–8); (2) the restated `Model.compile` and the chain of
`Main.lean`; (3) the proof design of `compile`; (4) `Prog.runFr`.

Skeleton (all build; statements with `sorry`, definitions complete):

| file | content |
|---|---|
| `Model/Prog.lean` | `linCost`, `mulCost`, `divCost`; `costE` uses `divCost`; cost table in the header |
| `Model/Compile/ExecFacts.lean` | facts about `exec`/`costE`; König lemma for `Prog` |
| `Model/Compile/Resample.lean` | `Selection`, `select`, the resampling lemma |
| `Model/Compile/StackLang.lean` | the intermediate language `SM`, `SM.Run`, `SM.Program.toLV`, `toLV_sim` |
| `Model/Compile/Layout.lean` | stacks, alphabet, encodings, invariant `RepE`, subroutine specifications |
| `Model/Compile/Sim.lean` | the compiler `compS`, `sim_exec`, `sim_run`, `compile_pointwise` |
| `Model/Compile.lean` | `compile`, **proved** from `compile_pointwise`, `lintegral_select`, `exists_run_congr_prefix` |
| `Main.lean` | chain adjusted; closes |

## 1. Cost model ↔ paper §2.1

### 1.1 What `exec` charges

`F` = `fr.size` (current frame, in cells), `la`, `lb` = bit lengths of operand values.

| construct | time charged | space | machine implementation (`Layout.lean`) |
|---|---|---|---|
| every statement except `seq` | seek `F + 1` | `≥ F` | a constant number of passes over the frame on the `L`/`R` tape |
| `const z` / `var x` | `bitlen + 1` | | push constant / one pass, copy the scalar (`exists_constCode`, `exists_varCode`) |
| `add sub lt eq` | `linCost = max la lb + 1` | `O(la+lb)` | one ripple pass (`exists_binopCode`) |
| `mul` | `mulCost = (la+1)(lb+1)` | `O(la+lb)` | shift-and-add, `lb` additions of `la+1` cells |
| `div mod` | `divCost` (§1.2) | `O(la+lb)` | restoring long division, one quotient bit per `O(lb)` steps |
| `get arr i` | `listSize arr` | | one pass, counting down a copy of `i` (`exists_getCode`) |
| `len arr` | `length + 1` | | one pass with a binary counter (`exists_lenCode`) |
| `assign`, `push` | `costE` | new frame | rewrite the frame in one pass (`exists_storeScCode`, `exists_pushArrCode`) |
| `set arr i e` | `costE i + costE e + listSize arr + padding` | new frame | one pass; one push per padding cell (`exists_setArrCode`) |
| `pop`, `clear` | — | `F` (see §1.3) | one pass |
| `coin x` | — | new frame | one coin, one pass (`exists_coinCode`) |
| `ite`, `while` test | `costE c` | | `condCode` = evaluate, pop into `flag 0` |
| `call` | `callee.size + o.fr.size` | `F + callee space` | §4.4 |
| `primeTest x e` | `costE e + (bitlen v + 1)^11` | `F + (bitlen v + 1)^7` | AKS `KTM` on two stacks per tape (`exists_primeCode`) |

Each machine cost is `O(charge)` with a constant depending on the program only (the number of
leaves of an expression, the constant indices `x`, `arr`, the lists `args`, `rets`). That is
the content of the `exists_…` lemmas, and why `compile` has `∃ C` after `p`.

### 1.2 Paper §2.1 primitives

`n` = operand bit length.

| paper primitive | paper cost | in `Prog` | cost in `Prog` | relation |
|---|---|---|---|---|
| add, sub, compare | `O(n²)` time, `O(n)` space | `Expr` | `max la lb + 1` | ≤ paper |
| multiplication | `O(n²)` (`O(n log n)` HvdH in parentheses) | `Expr.mul` | `(la+1)(lb+1)` | = paper's `O(n²)`; HvdH not used |
| division with remainder | `O(n²)` | `Expr.div/mod` | `divCost` | ≤ paper |
| extended gcd | `O(n²)` | program (Euclid) | `O(n²)` by `sum_divCost_le` + `O(n)` seeks of `O(n)` | = paper, **after the change below** |
| `a^e mod m` | `O(log e · (log m)²)` | program | `log e` × (`mulCost` + `divCost` on `2 log m` bits) | = paper |
| LLL | `O(n⁶ (log B₀)³)`, space `O(n³ log B₀)` | `Lattice/LLLProg.lean` | as proved there | (not re-checked here) |
| AKS | `O((log n)^11)`, space `O((log n)^7)` | `primeTest` | `(bitlen+1)^11`, `(bitlen+1)^7` | = paper; `AKSMachineSpec` supplies the machine |
| perfect power | `O((log n)⁴)`, space `O(log n)` | program | `log n` exponents × `(log n)/k` bisections × `k` mults | = paper |
| fair coin | unit | `coin` | `F + 1` | seek factor |
| uniform on `{0..K-1}` | expected `O(log K)` | program | expected `O((log K)²)` | **dearer by the seek factor** |
| irreducible over `F₃` | expected `O(d⁵)`, space `O(d²)` | program | not analysed here | |

Deviations a reviewer should know:

* **Seek factor.** Every statement pays `F + 1`. A loop of `m` steps over an `m`-bit frame costs
  `m²` where the paper's machine pays `m`. This only ever multiplies a paper bound by the frame
  size, a power of `log N`; the sampler statements (`lemma_3_6_2_alg`: `T²` per proposal) are
  already stated in this model.
* **Multiplication** is charged schoolbook; the `O(n log n)` remark of the paper is unused.
* **Free padding.** Extending the scalar list or the array table up to a constant index
  (`assign x`, `setAr arr`, results of a `call`) is not charged per cell. Bounded by a constant
  of the program; absorbed in `C`.

### 1.3 Changes to the charges

1. **Done: `div`/`mod` are charged `divCost la lb`** instead of `(la+1)(lb+1)`:
   `divCost la lb = min ((la+1)(lb+1)) ((la-lb+1)(lb+1) + la + lb + 1)`.
   Reason: with the rectangle charge Euclid's algorithm costs `Θ(n³)` in the model (`n`
   divisions of `n²`), against the paper's `O(n²)` for the extended gcd. The quotient-sensitive
   charge is what long division costs on the machine and gives `O(n²)` (`sum_divCost_le`).
   Since `divCost ≤ (la+1)(lb+1)` (`divCost_le_mulCost`), every existing upper bound stays
   valid; the only proof touched is `costE_le` (`Model/Hoare.lean`), split into a `mul` case and
   a `div`/`mod` case.
2. **Bug found, not fixed: `pop` and `clear` report space `fr.size`**, not
   `max fr.size fr'.size`. When `arr` is beyond the current array table, `setAr` pads the table
   and the final frame is larger than the reported space, by at most `arr + 1` cells. Same class
   checked in every other constructor: all others take the `max`. Harmless for `compile` (a
   constant of the program; `Prog.exists_size_le_space` carries it), but `worstSpace`
   under-reports. Fix: `max fr.size fr'.size` in both lines of `exec`. It changes the statement
   of `spec_clear` (extra hypothesis `(fr.setAr arr []).size ≤ S`) and its two uses
   (`LLLProg.lean:333` `specClearT`, `LLLMain.lean:324`). Not done here because it edits proved
   LLL lemmas; see open question 1.

## 2. Statements changed

* `Model.compile` (`Model/Compile.lean`): hypothesis `(∀ ω, (p.run [N] ω).isSome)` added after
  `2 ≤ N`; first conclusion `coinMeasure {M.time = ⊤} = coinMeasure {p.run = none}` replaced by
  `∀ ω, M.time N ω ≠ ⊤`. Other three conclusions unchanged.
* `costE` (`Model/Prog.lean`): `div`/`mod` charge, §1.3(1). `costE_le` statement unchanged.
* `Main.lean`: proof only. `hH` (the program halts on every `ω`, from `hcorr`) is passed to
  `compile`; the halting clause is now `{ω | K.time N ω = ⊤} = ∅`.
* `encodeOut` moved from `Model/Compile.lean` to `Model/Compile/Layout.lean` (same name).

## 3. Architecture

```
Prog --compS/sim_exec--> SM (structured multi-stack) --toLV/toLV_sim--> LVMachine --tm2_to_ktm--> KTM
        same ω, same coin positions          machine ω ↦ resample ω            (proved)
```

`tm2_to_ktm` simulates one fixed machine by another. `compile` is a compiler, and its
subroutines (arithmetic, frame passes, the AKS machine) are nested loops. Writing them as `TM2`
label tables and proving each against `TM2.step` would repeat the label bookkeeping some thirty
times. So there is one intermediate language:

**`SM`** (`StackLang.lean`): finitely many stacks over one alphabet, a finite register,
statements `op | push | pop | coin | seq | ite | while | call i`, procedures. Semantics is the
inductive big-step relation `SM.Run procs ω s c pos c' pos' t sp`: coins on demand (as in
`exec`), time = executed constructors (`call` = 2), space = total stack length + call depth.

**`SM.Program.toLV`**: continuation-passing. A label is the list of statements still to run in
the current procedure (`conts`, a `Finset` built by `reachK`); one extra control stack `none`
holds return labels; the internal state is `(coin, register, popped label)`. One `SM` time unit
is exactly one transition, so the simulation is exact:

```lean
theorem toLV_sim_run (N ω) (h : Run P.procs (P.resample N ω) s c pos c' pos' T S)
    (r ctl t₀) (hs : s :: r ∈ P.conts) (hm : P.Match N ω c ctl pos (s :: r) t₀) :
    P.Match N ω c' ctl pos' r (t₀ + T) ∧ ∀ t, t₀ ≤ t → t ≤ t₀ + T →
      P.toLV.cfgSpace (P.toLV.cfg N ω t) ≤ S + ctl.length ∧
      (t < t₀ + T → (P.toLV.cfg N ω t).l ≠ none)
theorem toLV_sim (N ω) (h : Run P.procs (P.resample N ω) (P.body P.main) (P.initCfg N) 0 c' pos' T S) :
    P.toLV.time N ω = (T + 1 : ℕ) ∧ P.toLV.space N ω ≤ S ∧
    ∀ t, Halted (cfg N ω t) → ∀ a, (cfg N ω t).stk (some a) = c'.stk a
```

`Match` is the invariant: label `= lbl k`, register and stacks agree, control stack `= ctl`, and
`Nat.count IsCoinLbl t = pos` (the number of coin-reading transitions so far equals the `SM`
coin position). Proof by induction on the derivation of `Run`, one transition per rule;
`conts_closed` shows `lbl` never returns junk.

## 4. Stack layout (`Layout.lean`)

Parametrised by the AKS machine `A : KTM`.

### 4.1 Stacks, alphabet, register

* `Stk`: `inp`, `out`, `L`, `R`, `E`, `W 0..3`, and `aL i`, `aR i` for each tape `i` of `A`.
* `Sym`: `b0 b1` (bits), `pos neg` (integer terminator carrying the sign), `endL`, `endF`,
  `o x` (output symbol), `aks g origin` (a cell of `A`, flag = cell `0`).
* `Reg`: 8 flags, 2 symbol buffers, the state `q` of `A` and its `k` scanned symbols. Fields
  may be added by whoever writes the code; statements mention only `flag 0` and `q`.

### 4.2 Integers, lists, frames

```
encInt z   = bits |z| (LSB first) ++ [pos | neg]            -- bitlen z + 1 cells
encList l  = encInt l₀ ++ … ++ [endL]                       -- Frame.listSize l cells
encFrame f = encList f.sc ++ encList f.ar₀ ++ … ++ [endF]   -- f.size + 1 cells
```

The cell counts equal the model's sizes exactly (`length_encInt` proved, `length_encList`,
`length_encFrame`), which is why `Frame.size` is the right seek charge.

### 4.3 Invariant

`RepE ctx fr es c`: `R = encFrame fr`, `L = ctx`, `E = encInt es₀ ++ encInt es₁ ++ …`, all
other stacks empty. `Rep ctx fr := RepE ctx fr []` holds between statements. `L`/`R` are the
two halves of one tape with the head at the left end of the current frame; a pass over the
frame moves cells `R → L` and back.

### 4.4 Call stack, `call`/return

`ctx` is the call stack: the saved frames of the callers, nearest first, each stored reversed.
`callPreCode args arrArgs`: one pass per argument copies it to a work stack (building
`calleeFrame`), then the whole caller frame is moved `R → L`
(`ctx' = (encFrame fr).reverse ++ ctx`), then the callee frame is moved to `R`. `SM`'s `call p`
transfers control (the return label goes on the control stack of `toLV`). `callPostCode rets
arrRets`: extract the results from the callee's final frame, pop it, move the caller frame
`L → R`, store the results. Costs `O(fr.size + callee.size)` and `O(fr.size + o.fr.size)`: the
seek charge and the copy charge of `exec`. Space: `|ctx'| = |ctx| + fr.size + 1`, which is the
`fr.size + o.space` of `exec`.

### 4.5 Arithmetic

`exists_binopCode op`: replaces the top two entries `b`, `a` of `E` by `op.eval a b` in time
`C · op.cost (bitlen a) (bitlen b)` and extra space `C (bitlen a + bitlen b + 1)`.
`BinOp.cost` is `linCost`/`mulCost`/`divCost`, and `costE_add … costE_mod` (`rfl`) tie it to
`costE`. Signs are handled around unsigned kernels; `Int` division is `ediv`/`emod`
(`a / 0 = 0`, `a % 0 = a`).

### 4.6 `.set` padding

`exists_setArrCode`: one pass to array `arr`, walk `i` entries; when the array ends first, push
`i + 1 - length` encoded zeros, one cell each. Time bound
`C (fr.size + bitlen i + bitlen v + (i.toNat + 1 - length) + 1)`: the last term is exactly the
padding charge of `exec`. Without that charge the lemma would be false (the fixed `Prog` bug).

### 4.7 AKS splice: `KTM → SM`, one tape = two stacks

`TapesRep kc c`: for each tape `i`, `aR i` holds the cells from the head rightwards, `aL i` the
cells left of the head (nearest first), cells beyond are blank, the origin mark is on cell `0`,
`c.reg.q = kc.q`.

```lean
theorem exists_ktmCode : ∃ (code : Code A) (C : ℕ), ∀ (n t : ℕ) (c : MCfg A),
    A.Halted (A.cfg n (fun _ => false) t) → TapesRep A (A.initCfg n) c →
    ∀ procs ω pos, ∃ c' T S, Run procs ω code c pos c' pos T S ∧
      TapesRep A (A.cfg n (fun _ => false) t) c' ∧
      (∀ k, (∀ i, k ≠ .aL i ∧ k ≠ .aR i) → c'.stk k = c.stk k) ∧
      T ≤ C * (t + 1) ∧ (S : ℕ∞) ≤ c.size + C * (A.space n (fun _ => false) + 1)
```

Generic in `A` (no use of `AKSMachineSpec`). The code is `while q ≠ halt do step`, `step` = pop
the `k` scanned cells into `rd`, apply `A.δ` with coin `false`, push the written cells (not on
`kin`: read-only), move one cell between the halves per head move, creating a blank at an empty
stack. `AKSMachineSpec` is quantified over all `ω`, so the constant coin suffices and its first
clause (coin independence) is not used.

`exists_primeCode (hA : AKSMachineSpec A)`: top `v` of `E` ↦ `1`/`0` in time
`C (bitlen v + 1)^11`, extra space `C (bitlen v + 1)^7`. `v < 2`: immediate. Else write `v` MSB
first on `aR kin`, run, walk the output tape to the origin mark, read `Outputs`, empty the tape
stacks (≤ running time of `A`). Bounds from `hA` and `logb_le_bitlen`.

### 4.8 Input decode and output; the `|N|` term

`exists_initCode`: from `inp = bits N` (LSB on top, `LVMachine.initCfg`) to
`Rep [] ⟨[N], []⟩` in `C (|N| + 1)` time and space. `exists_outCode`: from `Rep [] fr` to
`out = (encodeOut (fr.getAr 0)).map Sym.o` in `C (fr.size + 1)`. The final frame size is bounded
through `Run.size_le` (stacks grow one cell per time unit) by `|N| + ` time so far, so no
separate program-level lemma is needed. These two are the `|N|` and `+1` terms of `compile`.

## 5. Coins

The program reads coin `pos` on demand; `LVMachine` injects `ω t` at transition `t`. The
machine uses the coin of the transition that executes an `SM` `coin` statement.

* `IsCoinLbl l`: `l` is a `coin f :: r` label, or `none` (halted).
* `coinTime N ω j := Nat.nth (fun t => IsCoinLbl (cfg N ω t).l) j`, `resample N ω := select
  (coinTime N) ω`, `select τ ω j := ω (τ ω j)`.
* `toLV_sim_run` is stated for the `SM` run on `resample N ω`. In the `coin` case the machine is
  at time `t` with `count = pos`, so `coinTime N ω pos = t` (`Nat.nth_count`) and the coin it
  uses, `ω t`, is `resample N ω pos`. Nothing else in the simulation mentions coins:
  `Prog → SM` uses the same `ω` and the same positions.
* `Selection τ`: `∀ ω, StrictMono (τ ω)` and `∀ ω ω' j, (∀ i < τ ω j, ω i = ω' i) → τ ω' j = τ ω j`
  (the `j`-th time is decided by earlier coins). `coinTime_selection`: holds for `coinTime N`
  when the machine halts on every `ω` (halted times count, so there are infinitely many;
  predictability from `toLV_cfg_congr`).

**Resampling lemma** (`Resample.lean`), with the new hypothesis in the finite form:

```lean
theorem coinMeasure_inter_coord (E) (k) (b)
    (hE : ∀ ω, ω ∈ E ↔ Function.update ω k (!ω k) ∈ E) :
    coinMeasure (E ∩ {ω | ω k = b}) = (1 / 2) * coinMeasure E
theorem coinMeasure_select_prefix (hτ : Selection τ) (n) (b : Fin n → Bool) :
    coinMeasure {ω | ∀ j : Fin n, select τ ω j = b j} = (1 / 2) ^ n
theorem lintegral_select (hτ : Selection τ) (f : (ℕ → Bool) → ℝ≥0∞) (n)
    (hf : ∀ ω ω', (∀ i < n, ω i = ω' i) → f ω = f ω') :
    ∫⁻ ω, f (select τ ω) ∂coinMeasure = ∫⁻ ω, f ω ∂coinMeasure
```

`coinMeasure_select_prefix` is the coin-tree induction (on the depth `n`): split by the value
`t` of `τ ω n`; the event "first `n` selected coins are `b`, and `τ ω n = t`" is decided by
coins `< t`, so coin `t` halves it; sum over `t`. `lintegral_select` writes `f` as a finite sum
over prefixes. The pointwise-halting hypothesis is what makes `f = p.time [N]` depend on a
bounded prefix: `Prog.exists_uniform_fuel` (König, by compactness of `ℕ → Bool`) and
`Prog.exists_run_congr_prefix`. Without it one needs the full statement
`Measure.map (select τ) coinMeasure = coinMeasure` and measurability of `p.time`.

## 6. Simulation invariant and per-constructor lemmas (`Sim.lean`)

`compS hA n : Stmt → Code A`, structural:

```
skip ↦ op id                     assign x e ↦ evalCode e ; storeScCode x
set a i e ↦ eval i ; eval e ; setArrCode a      push a e ↦ eval e ; pushArrCode a
pop a ↦ popArrCode a   clear a ↦ clearArrCode a   coin x ↦ coinCode x
seq s t ↦ seq (compS s) (compS t)
ite c s t ↦ condCode c ; ite flag0 (compS s) (compS t)
while c s ↦ condCode c ; while flag0 (compS s ; condCode c)
call p … ↦ callPreCode ; callCode n p ; callPostCode     (callCode = call p, or op id if p ≥ n)
primeTest x e ↦ eval e ; primeCode hA ; storeScCode x
```

`smProcs` = compiled procedures ++ `[initCode ; callCode n main ; outCode]` (entry, index `n`).

```lean
theorem sim_exec (hA) (p : Prog) : ∃ C : ℕ, 0 < C ∧ ∀ ω fuel s fr pos o,
    s ∈ p.stmts → exec p.procs ω fuel s fr pos = some o →
    ∀ ctx c, Rep A ctx fr c →
      ∃ c' t sp, Run (smProcs hA p) ω (compS hA p.procs.length s) c pos c' o.pos t sp ∧
        Rep A ctx o.fr c' ∧ t + 1 ≤ C * o.time ∧ sp ≤ ctx.length + C * o.space
```

* `s ∈ p.stmts` (sub-statements of the procedures, a finite list) is needed: `C` is not uniform
  over all statements (free padding, number of leaves).
* `t + 1 ≤ C · o.time`: the `+ 1` pays for the `seq`/`ite`/`while` glue of `SM`, using
  `exec_time_pos`.
* `sp ≤ |ctx| + C · o.space`: `ctx` is not scaled, so the bound composes through `call`.
* Per-constructor lemmas: `sim_atomic` (one case per atomic constructor, from the `exists_…`
  specifications and `bitlen_evalE_le_costE`), `sim_cond`, and `exists_callPreCode` /
  `exists_callPostCode` for `call`. `seq`, `ite`, `while`, `call` are the induction on the fuel
  (shape of `exec_mono`).

## 7. Assembly

1. `sim_run`: `p.run [N] ω = some r` ⟹ the entry procedure runs from `initCfg N` with
   `out = encodeOut r.out`, `T + 1 ≤ C (r.time + |N| + 1)`, `S ≤ C (r.space + |N| + 1)`.
2. `compile_pointwise`: `M := (smProgram hA p).toLV`, `τ N := coinTime N`. For each `ω` apply
   `sim_run` at `resample N ω` (the program halts there by hypothesis) and `toLV_sim`. So `M`
   halts on every `ω`; then `coinTime_selection`.
3. `compile` (**proved** in `Model/Compile.lean`): halting and output are pointwise; expected
   time is `lintegral_mono` + `lintegral_select` with `f = p.time [N]`; space is `iSup_le`.
4. `Main.lean`: unchanged except for `hH` and the halting clause.

## 8. `Prog.runFr`

`compile` concerns `p.run [N]` only. `runFr` changes nothing for it provided (a) `exec` keeps
its signature and equations, and (b) `Prog.run input`, `Prog.time`, `Prog.space` keep their
current unfolding (`run` may become `runFr ⟨input, []⟩` if that is definitional or comes with a
rewrite lemma; `Model/Compile.lean` uses `simp only [Prog.time, hr]` and `[Prog.space, hr]`
with `hr : p.run … = some r`, and `sim_run` unfolds `run` to `exec` on `⟨[N], []⟩`). A compiled
`runFr` with arrays in the initial frame would need a longer `initCode`; nobody needs it.
Merge: this branch edits `costE` and the header of `Prog.lean`, not the `Prog` namespace.

## 9. Sizes and who can fill what

S = Sonnet with a compiler, given the statements here. O = needs Opus for the code/invariant
design of that piece; proofs then S.

| piece | file | lines | who |
|---|---|---|---|
| `costE_*`, `le_divCost*` | ExecFacts | done | |
| `sum_divCost_le`, `bitlen_evalE_le_costE`, `exists_bitlen_evalE_le` | ExecFacts | 120 | S |
| `exec_time_pos`, `exec_size_le_space`, `exec_pos_le`, `exec_congr`, `exec_pos_lt`, `exists_size_le_space`, `run_eq_runFuel` | ExecFacts | 250 | S (template `exec_mono`) |
| `exists_uniform_fuel`, `exists_run_congr_prefix` | ExecFacts | 100 | S, O if the compactness step stalls |
| `coinMeasure_map_flip`, `coinMeasure_inter_coord`, `measurableSet_of_prefix` | Resample | 120 | S |
| `coinMeasure_select_prefix`, `lintegral_select` | Resample | 250 | O (measure bookkeeping) |
| `Run.size_le`, `Run.time_pos`, `Run.congr`, `conts_closed`, `toLV_cfg_congr` | StackLang | 200 | S |
| `toLV_sim_run`, `toLV_sim`, `coinTime_selection` | StackLang | 600 | O for `toLV_sim_run` (first two rules), then S |
| `SM` Hoare kit: frame rule, loop rules, move/copy/reverse a block between stacks | new `Compile/Kit.lean` | 400 | O to fix the rules, S to prove |
| `length_encList`, `length_encFrame`, `logb_le_bitlen` | Layout | 60 | S |
| add / sub / lt / eq | Layout (binop) | 400 | S |
| mul | Layout (binop) | 300 | S |
| div / mod | Layout (binop) | 600 | O (code + loop invariant), S |
| frame passes: var, get, len, storeSc, setArr, pushArr, popArr, clearArr, flag, coin, const | Layout | 900 | O for the first two (pass + rewrite pattern), then S |
| `exists_evalCode` | Layout | 150 | S |
| callPre / callPost | Layout | 500 | S after the frame passes |
| `exists_ktmCode` | Layout | 500 | O (tape/stack invariant under head moves, space vs `KTM.space`) |
| `exists_primeCode` | Layout | 300 | S after `exists_ktmCode` |
| init / out | Layout | 300 | S |
| `sim_atomic`, `sim_cond` | Sim | 400 | S |
| `sim_exec` | Sim | 350 | O for `call` and `while`, rest S |
| `sim_run`, `compile_pointwise` | Sim | 200 | S |

Total ≈ 7 000 lines (the review's estimate was 3 000–6 000; the intermediate language adds
≈ 1 200 and removes label reasoning from everything else). Order: Kit → frame passes →
arithmetic → eval → statements → `sim_exec`; `StackLang`, `Resample`, `ExecFacts`,
`exists_ktmCode` are independent of that line and of each other.

## 10. Risks

* **`Reg` and `Sym` are a first guess.** The subroutines may need more flags or symbols (e.g. a
  marked bit for the multiplication offset). They are free to extend both; no statement
  depends on the exact fields except `flag 0`, `q`, and the `Sym` constructors used by the
  encodings. Extending `Sym` means extending its `Fintype` instance.
* **Existential code.** `evalCode` etc. are `Classical.choose` of the `exists_…` lemmas, so the
  compiler is not computable. Fine for `compile` (an existence theorem). If explicit code is
  preferred, replace each `exists_…` by a `def` plus a `Sp` theorem; statements downstream do
  not change.
* **`exists_ktmCode` space.** `KTM.space` counts cells read before halting; the stacks also hold
  the cell under each head at the halting time and the initial input. The `+ 1` under `C`
  covers the former, `c.size` the latter. Check on the first attempt.
* **`toLV_sim` asserts exact time `T + 1`.** If exactness is awkward, `≤` suffices downstream.
* **`divCost` implementation.** The machine must not do `la` rounds of `lb` work when
  `la ≫ lb` is false, i.e. it must preload `lb - 1` bits; otherwise it only meets the rectangle
  bound, not `divCost`.
* Nothing in this design was proved beyond `compile` from its three inputs, the `costE_*`
  identities and the two `divCost` lower bounds. The `exists_…` cost bounds were checked by hand
  against `exec`, not by Lean.

## 11. Open questions for the owner

1. Fix the `pop`/`clear` space report (§1.3(2))? It changes `spec_clear` and two LLL proofs.
2. Keep the `divCost` change (§1.3(1))? Alternative: keep the rectangle and document that gcd
   costs `O(n³)` in the model.
3. Existential code (`Classical.choose`) for the subroutines, or explicit `def`s?
