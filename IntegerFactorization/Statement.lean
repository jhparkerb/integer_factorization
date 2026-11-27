import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure

/-!
# Statement of Theorem 1.1

We formalize the computational model of Definition 2.1 (PDF p. 7) and the statement of
Theorem 1.1 (PDF p. 2).

## Model

A `KTM` is a probabilistic `k`-tape Turing machine: finitely many states, a finite tape alphabet
with a blank, and `k` two-way infinite tapes (cells indexed by `ℤ`), each with its own head that
moves one cell left, one cell right, or stays. In addition there is a read-only, one-way coin
tape holding the fair coin flips `ω ∈ {0,1}^ℕ`: its head starts at cell `0` and may only move
right. Given `(N, ω)` the run is deterministic. One transition reads the symbols under all heads
and the coin under the coin head, then changes state, writes on the `k` tapes, moves the `k`
heads, and possibly advances the coin head. The machine stops on entering the state `halt`.

The input tape `kin` and the output tape `kout` are distinct; the input tape is read-only (writes
on it are ignored). The input `N` is written in standard binary (most significant bit first) in
cells `0, 1, …` of the tape `kin`; every other cell is blank. On halting, the output is read from
cell `0` of the tape `kout` up to the first cell that does not decode to an output symbol
(`Outputs`).

* time `T_M(N; ω)`: the number of transitions before halting (`⊤` if the machine never halts);
* space `S_M(N; ω)`: the number of distinct cells visited, i.e. read by some transition, on the
  `k` tapes (input, work and output). As in Def 2.1, the coin tape is not counted.

## Statement

`Theorem_1_1` asserts the existence of one such machine which, for every `N ≥ 2`,
* halts with probability `1`,
* on every halting run outputs exactly the factorization of `N` (zero error),
* has expected running time `≤ L_N[1/3, 105]`,
* has worst-case workspace `≤ L_N[1/3, 40]`.

Both bounds are in the paper's square-bracket sense (abstract, PDF p. 1): `T(N) ≤ L_N[α, c]`
means `limsup_{N→∞} ln max(1, T(N)) / ((ln N)^α (ln ln N)^{1-α}) ≤ c`; see `LeL13`.

This file only states the theorem. `theorem_1_1_of_classical` in `Main.lean` reduces it to the
classical inputs of Proposition 2.6 and §2.1, taken as hypotheses; that reduction still depends
on open `sorry`s (see `scripts/status.sh`).

**Not formalized:** the effectivity of the constants (paper Remark 1.2(a), PDF p. 2: every implied
constant and finite threshold is effectively computable), and the description in Theorem 1.1(1)
of how the output is certified (deterministically, via AKS and direct multiplication), which is
about the algorithm rather than its input/output behaviour. `Theorem_1_1` asserts only the
existence of the machine, its exact output, and the asymptotic bounds.

**FROZEN.** The definitions in this file and the statement `Theorem_1_1` were reviewed and frozen
on 2026-11-25; the machine model was replaced by `KTM` with the owner's approval on 2026-11-27, and
made to match Def 2.1 (distinct, read-only input tape; most significant bit first; space counts
the cells read; output numbers most significant bit first) on the same day.
Do not change them without the project owner's approval.
Add new results (e.g. `theorem_1_1_of_classical`) in other files.
-/

namespace IntegerFactorization

open MeasureTheory Filter Real
open scoped ENNReal NNReal

/-! ### Output encoding -/

/-- Output alphabet: binary digits and a separator. -/
inductive OutSym
  | zero | one | sep
  deriving DecidableEq

/-- Binary digits, most significant first. -/
def encodeNat (n : ℕ) : List OutSym :=
  (Nat.bits n).reverse.map fun b => if b then OutSym.one else OutSym.zero

/-- Encoding of a factorization `p₁^e₁ ⋯ p_k^e_k` (`p₁ < ⋯ < p_k`) as
`p₁ # e₁ # p₂ # e₂ # ⋯`. -/
def encodeFactorization (N : ℕ) : List OutSym :=
  ((N.primeFactors.sort (· ≤ ·)).map fun p =>
      encodeNat p ++ [OutSym.sep] ++ encodeNat (N.factorization p) ++ [OutSym.sep]).flatten

/-! ### Machines -/

/-- A head move. -/
inductive Move
  | left | right | stay

/-- The displacement of a head move. -/
def Move.delta : Move → ℤ
  | .left => -1
  | .right => 1
  | .stay => 0

/-- A uniform probabilistic `k`-tape Turing machine with a one-way read-only coin tape. -/
structure KTM where
  /-- Number of tapes (input, work and output; the coin tape is extra). -/
  k : ℕ
  /-- Tape alphabet; `default` is the blank. -/
  Γ : Type
  [finΓ : Fintype Γ]
  [inhΓ : Inhabited Γ]
  /-- States. -/
  Q : Type
  [finQ : Fintype Q]
  [decQ : DecidableEq Q]
  start : Q
  halt : Q
  /-- Transition: from the state, the symbols under the `k` heads and the coin under the coin
  head, give the new state, the symbols to write, the head moves, and whether to advance the coin
  head. -/
  δ : Q → (Fin k → Γ) → Bool → Q × (Fin k → Γ) × (Fin k → Move) × Bool
  /-- Input tape (read-only) and the encoding of input bits. -/
  kin : Fin k
  inEnc : Bool → Γ
  /-- Output tape and the decoding of output symbols (`none`: end of output). -/
  kout : Fin k
  outDec : Γ → Option OutSym
  /-- The input and output tapes are distinct. -/
  kin_ne_kout : kin ≠ kout

namespace KTM

variable (M : KTM)

attribute [instance] KTM.finΓ KTM.inhΓ KTM.finQ KTM.decQ

/-- A configuration: state, tape contents, head positions, and the coin-head position. -/
structure Cfg where
  q : M.Q
  tape : Fin M.k → ℤ → M.Γ
  head : Fin M.k → ℤ
  coin : ℕ

/-- Initial configuration on input `N`: the bits of `N`, most significant first, in cells
`0, 1, …` of tape `kin`, everything else blank, all heads at cell `0`. -/
def initCfg (N : ℕ) : M.Cfg where
  q := M.start
  tape i p := if i = M.kin ∧ 0 ≤ p then ((Nat.bits N).reverse.map M.inEnc).getD p.toNat default
    else default
  head _ := 0
  coin := 0

/-- One transition, reading the coin `ω c.coin`. The input tape `kin` is read-only. -/
def step (ω : ℕ → Bool) (c : M.Cfg) : M.Cfg :=
  let (q, w, m, adv) := M.δ c.q (fun i => c.tape i (c.head i)) (ω c.coin)
  { q := q
    tape := fun i => if i = M.kin then c.tape i else Function.update (c.tape i) (c.head i) (w i)
    head := fun i => c.head i + (m i).delta
    coin := if adv then c.coin + 1 else c.coin }

def Halted (c : M.Cfg) : Prop := c.q = M.halt

/-- Configuration after `t` transitions with coin sequence `ω`
(a halted configuration stays put). -/
def cfg (N : ℕ) (ω : ℕ → Bool) : ℕ → M.Cfg
  | 0 => M.initCfg N
  | t + 1 => let c := cfg N ω t; if c.q = M.halt then c else M.step ω c

/-- Running time `T_M(N; ω) ∈ ℕ ∪ {∞}`: the number of transitions before halting. -/
noncomputable def time (N : ℕ) (ω : ℕ → Bool) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : M.Halted (M.cfg N ω t)), (t : ℕ∞)

/-- Workspace `S_M(N; ω)`: the number of distinct cells visited, i.e. read by one of the
transitions `0, …, T_M(N; ω) - 1`, summed over the `k` tapes (the coin tape is not counted). -/
noncomputable def space (N : ℕ) (ω : ℕ → Bool) : ℕ∞ :=
  ∑ i, {p : ℤ | ∃ t : ℕ, (t : ℕ∞) < M.time N ω ∧ (M.cfg N ω t).head i = p}.encard

/-- Worst-case deterministic workspace `S_M(N) = sup_ω S_M(N; ω)`. -/
noncomputable def worstSpace (N : ℕ) : ℕ∞ := ⨆ ω, M.space N ω

/-- The output tape holds the word `w`: cells `0, …, |w| - 1` of tape `kout` decode to `w`,
and cell `|w|` decodes to `none`. -/
def Outputs (c : M.Cfg) (w : List OutSym) : Prop :=
  ∀ j ≤ w.length, M.outDec (c.tape M.kout j) = w[j]?

end KTM

/-- The law of the fair coin sequence `ω ∈ {0,1}^ℕ`. -/
noncomputable def coinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ =>
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

/-- `Λ_{1/3}(N) = (ln N)^{1/3} (ln ln N)^{2/3}`. -/
noncomputable def Lambda13 (x : ℝ) : ℝ := (log x) ^ ((1 : ℝ) / 3) * (log (log x)) ^ ((2 : ℝ) / 3)

/-- `f(N) ≤ L_N[1/3, c]` in the paper's square-bracket notation (abstract, PDF p. 1), which is a
`limsup` bound: `limsup_{N→∞} ln max(1, f N) / Λ_{1/3}(N) ≤ c`. It is phrased here as: for every
`ε > 0`, eventually `f N ≤ exp((c + ε) Λ_{1/3}(N))`. For `c ≥ 0` (the case of Theorem 1.1:
`c = 105` and `c = 40`) the two are equivalent. For `c < 0` they are not: the `limsup` form is
then never satisfied (`ln max(1, ·) ≥ 0`), while this form holds whenever `f N` tends to `0`
fast enough. -/
def LeL13 (f : ℕ → ℝ≥0∞) (c : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ N : ℕ in atTop, f N ≤ ENNReal.ofReal (exp ((c + ε) * Lambda13 N))

/-- **Theorem 1.1** (PDF p. 2). The time and space clauses are the paper's `limsup` bounds
`L_N[1/3, 105]` and `L_N[1/3, 40]` (`LeL13`). Reduced to the classical inputs by
`theorem_1_1_of_classical` (`Main.lean`), which still depends on open `sorry`s. -/
def Theorem_1_1 : Prop :=
  ∃ M : KTM,
    -- (1) halts with probability one
    (∀ N ≥ 2, coinMeasure {ω | M.time N ω = ⊤} = 0) ∧
    -- (1) zero error: every halting execution outputs the exact factorization
    (∀ N ≥ 2, ∀ ω t, M.Halted (M.cfg N ω t) →
      M.Outputs (M.cfg N ω t) (encodeFactorization N)) ∧
    -- (2) expected time `≤ L_N[1/3, 105]`
    LeL13 (fun N => ∫⁻ ω, (M.time N ω : ℝ≥0∞) ∂coinMeasure) 105 ∧
    -- (2) worst-case workspace `≤ L_N[1/3, 40]`
    LeL13 (fun N => (M.worstSpace N : ℝ≥0∞)) 40

end IntegerFactorization
