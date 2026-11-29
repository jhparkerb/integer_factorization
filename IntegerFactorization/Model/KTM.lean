import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure
import IntegerFactorization.CostModel

/-!
# The Turing-machine model of the frozen statement (legacy)

The probabilistic `k`-tape Turing machine `KTM` and the output encoding of the earlier, frozen
`Statement.lean` (2026-11-25/27). Version 0 states Theorem 1.1 in the paper's cost model
(`Statement.lean`, `docs/plans/v0.md` §1); these definitions remain only for the program layer
(`Model/Prog.lean`, `Model/TM2Machine.lean`, …), which is removed in the v0 removal cut
(`docs/plans/v0.md` §4), together with this file.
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

end IntegerFactorization
