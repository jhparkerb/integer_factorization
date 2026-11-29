import IntegerFactorization.Model.KTM

/-!
# The frame-local RAM cost model (cost model for §2.1 and Definition 2.1)

A small deep-embedded first-order language. Every algorithm of the paper is written in it.
Its cost semantics is designed to be simulated by a multitape/multistack machine with constant
overhead (T0.8, `Model/Compile.lean`).

* **Data.** Each procedure activation has a *frame*: a list of integer scalars and a list of
  integer arrays (all default `0` / empty).
* **Statements.** Assignment, array update/push/pop/clear, `coin` (read the next fair coin into
  a scalar), sequencing, `if`, `while`, and `call` of a procedure of the program (recursion
  allowed). A call runs the callee in a **fresh frame** initialised with copies of the argument
  scalars/arrays, then copies the designated results back.
* **Cost.** Every statement execution is charged its *bit cost* (operands' bit lengths; schoolbook
  `O(n²)` for `*`, `/`, `%`; full array length for indexed access; for an array update `set` at
  an index past the end, also one unit per cell appended by the zero padding, so that every cell
  a run creates is paid for, as on the paper's multitape machine, Def. 2.1) **plus the size of
  the current frame** (the "seek" charge). A call is additionally charged the size of what it
  copies. The costs of the callee are charged as they occur, without any charge for the caller's
  frame.
* **Space.** The sum of the sizes of the frames on the call stack (maximum over the run).
* **Primality.** `primeTest` is a primitive charged the paper's AKS cost (time `O(log¹¹)`,
  space `O(log⁷)`, paper §2.1); its implementation is supplied to the compilation theorem by the
  classical input C8.
* **Coins.** Coins are read sequentially from `ω : ℕ → Bool`, one per `coin` statement.

## Correspondence with the primitive costs of the paper's §2.1 (PDF pp. 7–8)

`n` is the bit length of the operands, `F` the size of the current frame. Every statement pays
the seek charge `F + 1` on top of the entries below; this factor has no counterpart in the paper
(its primitives are stated for a machine whose operands are under the heads) and is what makes
the model simulable with constant overhead (`Model.compile`). Full table, with the machine
implementation of each line: `docs/design/compile.md`, §1.

| paper §2.1 primitive | paper cost | here | charge |
|---|---|---|---|
| add, subtract, compare | `O(n²)` time, `O(n)` space | `Expr.add/sub/lt/eq` | `max la lb + 1` |
| multiplication | `O(n²)` (`O(n log n)` not used) | `Expr.mul` | `mulCost = (la+1)(lb+1)` |
| division with remainder | `O(n²)` | `Expr.div/mod` | `divCost ≈ (la-lb+1)(lb+1)+la+lb+1` |
| extended gcd | `O(n²)` | a program (Euclid) | `O(n²)`: `sum_divCost_le`, `O(n)` seeks |
| `a^e mod m` | `O(log e · (log m)²)` | a program (square and multiply) | same |
| LLL | `O(n⁶ (log B₀)³)` | a program (`Lattice/LLLProg.lean`) | see there |
| AKS primality | time `O((log n)^11)`, space `O((log n)^7)` | `primeTest` | `(n+1)^11`, `(n+1)^7` |
| perfect power | `O((log n)⁴)` | a program | same |
| one fair coin | unit cost | `Stmt.coin` | `F + 1` |
| uniform on `{0,…,K-1}` | expected `O(log K)` | a program (rejection) | `O((log K)²)` |

The last line is the one place where a primitive is dearer here than in the paper, by the seek
factor `F ≈ log K`; the statements of the samplers (e.g. `lemma_3_6_2_alg`) are stated with the
cost in this model.

Semantics is a fuel-indexed evaluator. `Prog.run` uses the least sufficient fuel (`none` = the
run does not halt). Non-halting runs have time `⊤` and space `⊤` (so a finite `worstSpace` also
certifies that every run halts, as the paper claims in §6 Step 1).
-/

namespace IntegerFactorization.Model

open MeasureTheory
open scoped ENNReal

/-- Bit length of an integer. -/
def bitlen (z : ℤ) : ℕ := Nat.size z.natAbs

/-- Set entry `i` of a list, padding with `d` if necessary. -/
def setPad {α : Type} (l : List α) (i : ℕ) (a : α) (d : α) : List α :=
  if i < l.length then l.set i a else l ++ List.replicate (i - l.length) d ++ [a]

/-- Expressions (integer valued; comparisons return `1`/`0`). -/
inductive Expr
  | const (z : ℤ)
  | var (x : ℕ)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | div (a b : Expr)
  | mod (a b : Expr)
  | lt (a b : Expr)
  | eq (a b : Expr)
  | get (arr : ℕ) (i : Expr)
  | len (arr : ℕ)

/-- Statements. -/
inductive Stmt
  | skip
  | assign (x : ℕ) (e : Expr)
  | set (arr : ℕ) (i e : Expr)
  | push (arr : ℕ) (e : Expr)
  | pop (arr : ℕ)
  | clear (arr : ℕ)
  | coin (x : ℕ)
  | seq (s t : Stmt)
  | ite (c : Expr) (s t : Stmt)
  | while (c : Expr) (s : Stmt)
  /-- `call p args arrArgs rets arrRets`: run procedure `p` in a fresh frame whose scalars are
  the values of `args` and whose arrays are copies of `arrArgs`. Afterwards caller scalar
  `rets[i]` receives callee scalar `i`, and caller array `arrRets[i]` receives callee array `i`. -/
  | call (p : ℕ) (args arrArgs rets arrRets : List ℕ)
  /-- `primeTest x e`: deterministic primality certification (AKS, paper §2.1), a primitive of
  the paper's machine model. Sets scalar `x` to `1` if the value `v` of `e` is a prime and to
  `0` otherwise. Charged the paper's cost: time `(bitlen v + 1)^11` and extra workspace
  `(bitlen v + 1)^7` (classical input C8 supplies a Turing machine within these bounds up to a
  constant, used by the compilation theorem). -/
  | primeTest (x : ℕ) (e : Expr)

/-- An activation frame. -/
structure Frame where
  sc : List ℤ := []
  ar : List (List ℤ) := []

namespace Frame

variable (fr : Frame)

def getSc (x : ℕ) : ℤ := fr.sc.getD x 0
def getAr (a : ℕ) : List ℤ := fr.ar.getD a []
def setSc (x : ℕ) (v : ℤ) : Frame := { fr with sc := setPad fr.sc x v 0 }
def setAr (a : ℕ) (l : List ℤ) : Frame := { fr with ar := setPad fr.ar a l [] }

/-- Size of a list of integers in bits (one extra cell per entry and per list). -/
def listSize (l : List ℤ) : ℕ := (l.map fun z => bitlen z + 1).sum + 1

/-- Frame size in bits. -/
def size : ℕ := listSize fr.sc + (fr.ar.map listSize).sum

end Frame

/-- Value of an expression. -/
def evalE (fr : Frame) : Expr → ℤ
  | .const z => z
  | .var x => fr.getSc x
  | .add a b => evalE fr a + evalE fr b
  | .sub a b => evalE fr a - evalE fr b
  | .mul a b => evalE fr a * evalE fr b
  | .div a b => evalE fr a / evalE fr b
  | .mod a b => evalE fr a % evalE fr b
  | .lt a b => if evalE fr a < evalE fr b then 1 else 0
  | .eq a b => if evalE fr a = evalE fr b then 1 else 0
  | .get arr i => (fr.getAr arr).getD (evalE fr i).toNat 0
  | .len arr => (fr.getAr arr).length

/-- Charge for one linear-time operation (`+`, `-`, `<`, `=`) on operands of `la` and `lb`
bits: `max la lb + 1` (one pass over both operands). Paper §2.1: within `O(n²)`. -/
def linCost (la lb : ℕ) : ℕ := max la lb + 1

/-- Charge for one schoolbook multiplication of an `la`-bit by an `lb`-bit integer:
`(la + 1)(lb + 1)`. Paper §2.1: `O(n²)` bit operations for `n`-bit operands. (The paper's
parenthetical `O(n log n)` of Harvey–van der Hoeven is not used.) -/
def mulCost (la lb : ℕ) : ℕ := (la + 1) * (lb + 1)

/-- Charge for one schoolbook division with remainder of an `la`-bit dividend by an `lb`-bit
divisor: `Θ((la - lb + 1)(lb + 1) + la + lb + 1)`, i.e. (number of quotient bits) × (divisor
length) plus one pass over the operands; the `min` with `mulCost` only records that this never
exceeds the rectangle `(la + 1)(lb + 1)`. Paper §2.1: `O(n²)` for `n`-bit operands. The
quotient-sensitive form is what long division costs on a multitape machine, and it is what makes
the Euclidean algorithm cost `O(n²)` in total, as §2.1 states for the extended gcd. -/
def divCost (la lb : ℕ) : ℕ :=
  min (mulCost la lb) ((la - lb + 1) * (lb + 1) + la + lb + 1)

theorem divCost_le_mulCost (la lb : ℕ) : divCost la lb ≤ (la + 1) * (lb + 1) :=
  min_le_left _ _

/-- Bit cost of evaluating an expression (the table in the header: `linCost`, `mulCost`,
`divCost` per operation, operand length per leaf, full array length per indexed access). -/
def costE (fr : Frame) : Expr → ℕ
  | .const z => bitlen z + 1
  | .var x => bitlen (fr.getSc x) + 1
  | .add a b | .sub a b | .lt a b | .eq a b =>
      costE fr a + costE fr b + max (bitlen (evalE fr a)) (bitlen (evalE fr b)) + 1
  | .mul a b =>
      costE fr a + costE fr b + (bitlen (evalE fr a) + 1) * (bitlen (evalE fr b) + 1)
  | .div a b | .mod a b =>
      costE fr a + costE fr b + divCost (bitlen (evalE fr a)) (bitlen (evalE fr b))
  | .get arr i => costE fr i + Frame.listSize (fr.getAr arr)
  | .len arr => (fr.getAr arr).length + 1

/-- Outcome of executing a statement: final frame, next coin index, time, and the maximum
space (current frame plus callees) reached. -/
structure Outcome where
  fr : Frame
  pos : ℕ
  time : ℕ
  space : ℕ

/-- Fuel-indexed execution of statement `s` in frame `fr`, with procedures `procs` and coins `ω`
read from index `pos`. `none` means "out of fuel". -/
def exec (procs : List Stmt) (ω : ℕ → Bool) : ℕ → Stmt → Frame → ℕ → Option Outcome
  | 0, _, _, _ => none
  | fuel + 1, s, fr, pos =>
    let seek := fr.size + 1
    match s with
    | .skip => some ⟨fr, pos, seek, fr.size⟩
    | .assign x e =>
        let fr' := fr.setSc x (evalE fr e)
        some ⟨fr', pos, seek + costE fr e, max fr.size fr'.size⟩
    | .set arr i e =>
        let fr' := fr.setAr arr (setPad (fr.getAr arr) (evalE fr i).toNat (evalE fr e) 0)
        some ⟨fr', pos, seek + costE fr i + costE fr e + Frame.listSize (fr.getAr arr) +
          ((evalE fr i).toNat + 1 - (fr.getAr arr).length), max fr.size fr'.size⟩
    | .push arr e =>
        let fr' := fr.setAr arr (fr.getAr arr ++ [evalE fr e])
        some ⟨fr', pos, seek + costE fr e, max fr.size fr'.size⟩
    | .pop arr =>
        let fr' := fr.setAr arr (fr.getAr arr).dropLast
        some ⟨fr', pos, seek, max fr.size fr'.size⟩
    | .clear arr =>
        let fr' := fr.setAr arr []
        some ⟨fr', pos, seek, max fr.size fr'.size⟩
    | .coin x =>
        let fr' := fr.setSc x (if ω pos then 1 else 0)
        some ⟨fr', pos + 1, seek, max fr.size fr'.size⟩
    | .seq s t => do
        let o₁ ← exec procs ω fuel s fr pos
        let o₂ ← exec procs ω fuel t o₁.fr o₁.pos
        pure ⟨o₂.fr, o₂.pos, o₁.time + o₂.time, max o₁.space o₂.space⟩
    | .ite c s t => do
        let o ← exec procs ω fuel (if evalE fr c ≠ 0 then s else t) fr pos
        pure ⟨o.fr, o.pos, seek + costE fr c + o.time, max fr.size o.space⟩
    | .while c body =>
        if evalE fr c ≠ 0 then do
          let o₁ ← exec procs ω fuel body fr pos
          let o₂ ← exec procs ω fuel (.while c body) o₁.fr o₁.pos
          pure ⟨o₂.fr, o₂.pos, seek + costE fr c + o₁.time + o₂.time,
            max fr.size (max o₁.space o₂.space)⟩
        else some ⟨fr, pos, seek + costE fr c, fr.size⟩
    | .primeTest x e =>
        let v := evalE fr e
        let fr' := fr.setSc x (if v.toNat.Prime ∧ 0 ≤ v then 1 else 0)
        some ⟨fr', pos, seek + costE fr e + (bitlen v + 1) ^ 11,
          max (fr.size + (bitlen v + 1) ^ 7) fr'.size⟩
    | .call p args arrArgs rets arrRets => do
        let callee : Frame := ⟨args.map fr.getSc, arrArgs.map fr.getAr⟩
        let o ← exec procs ω fuel (procs.getD p .skip) callee pos
        let fr₁ := (List.range rets.length).foldl
          (fun f i => f.setSc (rets.getD i 0) (o.fr.getSc i)) fr
        let fr₂ := (List.range arrRets.length).foldl
          (fun f i => f.setAr (arrRets.getD i 0) (o.fr.getAr i)) fr₁
        pure ⟨fr₂, o.pos, seek + callee.size + o.fr.size + o.time,
          max (fr.size + o.space) fr₂.size⟩

/-- A program: a table of procedures and the index of the main procedure. The input is placed in
the scalars of the main frame; the output is the main frame's array `0`. -/
structure Prog where
  procs : List Stmt
  main : ℕ

/-- Result of a halting run. -/
structure Result where
  out : List ℤ
  time : ℕ
  space : ℕ

namespace Prog

variable (p : Prog)

/-- Run with a fixed fuel. -/
def runFuel (input : List ℤ) (ω : ℕ → Bool) (fuel : ℕ) : Option Result :=
  (exec p.procs ω fuel (p.procs.getD p.main .skip) ⟨input, []⟩ 0).map
    fun o => ⟨o.fr.getAr 0, o.time, o.space⟩

/-- The run halts (some fuel suffices). -/
def Halts (input : List ℤ) (ω : ℕ → Bool) : Prop := ∃ fuel, (p.runFuel input ω fuel).isSome

open Classical in
/-- The result of the run (with the least sufficient fuel), or `none` if it does not halt. -/
noncomputable def run (input : List ℤ) (ω : ℕ → Bool) : Option Result :=
  if h : p.Halts input ω then p.runFuel input ω (Nat.find h) else none

/-- Running time `∈ ℕ ∪ {⊤}`. -/
noncomputable def time (input : List ℤ) (ω : ℕ → Bool) : ℕ∞ :=
  match p.run input ω with
  | some r => r.time
  | none => ⊤

/-- Space `∈ ℕ ∪ {⊤}`. -/
noncomputable def space (input : List ℤ) (ω : ℕ → Bool) : ℕ∞ :=
  match p.run input ω with
  | some r => r.space
  | none => ⊤

/-- Expected running time. -/
noncomputable def expTime (input : List ℤ) : ℝ≥0∞ :=
  ∫⁻ ω, (p.time input ω : ℝ≥0∞) ∂coinMeasure

/-- Worst-case space over all coin sequences. -/
noncomputable def worstSpace (input : List ℤ) : ℕ∞ := ⨆ ω, p.space input ω

/-- Probability that the run halts with an output in `S`. -/
noncomputable def prob (input : List ℤ) (S : Set (List ℤ)) : ℝ≥0∞ :=
  coinMeasure {ω | ∃ r, p.run input ω = some r ∧ r.out ∈ S}

/-- `p` computes `f` on `dom` deterministically (for every coin sequence), within time `T` and
space `S`. -/
def Computes (dom : List ℤ → Prop) (f : List ℤ → List ℤ) (T S : List ℤ → ℝ) : Prop :=
  ∀ x, dom x → ∀ ω, ∃ r, p.run x ω = some r ∧ r.out = f x ∧ (r.time : ℝ) ≤ T x ∧
    (r.space : ℝ) ≤ S x

/-- `p` with procedure `i` as the entry point (to state properties of subroutines). -/
def entry (i : ℕ) : Prog := { p with main := i }

/-! ### Running from an initial frame (variable-length inputs)

`runFuel`/`run` place the input in the *scalars* of the main frame, where expressions can only
read it by constant index — so a `Prog` cannot loop over a variable-length input (the hazard noted
in the program-level review). `runFr` fixes this additively: it starts the main procedure from an
arbitrary initial `Frame`, so a variable-length input can be supplied in an array (e.g. array `0`)
and iterated over with `.get`/`.len`. The output convention is unchanged (the main frame's final
array `0`). All of `time`/`space`/`expTime`/`worstSpace`/`prob` have frame-started analogues, and
`run_eq_runFr` records that the old entry point is the special case `⟨input, []⟩`. -/

/-- Run from an initial frame `fr` with a fixed fuel. -/
def runFuelFr (fr : Frame) (ω : ℕ → Bool) (fuel : ℕ) : Option Result :=
  (exec p.procs ω fuel (p.procs.getD p.main .skip) fr 0).map
    fun o => ⟨o.fr.getAr 0, o.time, o.space⟩

/-- The run from frame `fr` halts (some fuel suffices). -/
def HaltsFr (fr : Frame) (ω : ℕ → Bool) : Prop := ∃ fuel, (p.runFuelFr fr ω fuel).isSome

open Classical in
/-- The result of the run from `fr` (least sufficient fuel), or `none` if it does not halt. -/
noncomputable def runFr (fr : Frame) (ω : ℕ → Bool) : Option Result :=
  if h : p.HaltsFr fr ω then p.runFuelFr fr ω (Nat.find h) else none

/-- Running time from `fr`, `∈ ℕ ∪ {⊤}`. -/
noncomputable def timeFr (fr : Frame) (ω : ℕ → Bool) : ℕ∞ :=
  match p.runFr fr ω with
  | some r => r.time
  | none => ⊤

/-- Space from `fr`, `∈ ℕ ∪ {⊤}`. -/
noncomputable def spaceFr (fr : Frame) (ω : ℕ → Bool) : ℕ∞ :=
  match p.runFr fr ω with
  | some r => r.space
  | none => ⊤

/-- Expected running time from `fr`. -/
noncomputable def expTimeFr (fr : Frame) : ℝ≥0∞ :=
  ∫⁻ ω, (p.timeFr fr ω : ℝ≥0∞) ∂coinMeasure

/-- Worst-case space from `fr` over all coin sequences. -/
noncomputable def worstSpaceFr (fr : Frame) : ℕ∞ := ⨆ ω, p.spaceFr fr ω

/-- Probability that the run from `fr` halts with an output in `S`. -/
noncomputable def probFr (fr : Frame) (S : Set (List ℤ)) : ℝ≥0∞ :=
  coinMeasure {ω | ∃ r, p.runFr fr ω = some r ∧ r.out ∈ S}

@[simp] theorem runFuelFr_input (input : List ℤ) (ω : ℕ → Bool) (fuel : ℕ) :
    p.runFuelFr ⟨input, []⟩ ω fuel = p.runFuel input ω fuel := rfl

@[simp] theorem runFr_input (input : List ℤ) (ω : ℕ → Bool) :
    p.runFr ⟨input, []⟩ ω = p.run input ω := rfl

/-- The scalar-started run is the frame-started run from `⟨input, []⟩`. -/
@[simp] theorem time_eq_timeFr (input : List ℤ) (ω : ℕ → Bool) :
    p.time input ω = p.timeFr ⟨input, []⟩ ω := rfl

end Prog

end IntegerFactorization.Model
