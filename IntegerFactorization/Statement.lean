import Mathlib

/-!
# Statement of Theorem 1.1

We formalize the computational model of Definition 2.1 and the statement of Theorem 1.1.

## Model

A *Las Vegas multi-stack machine* is a Mathlib `Turing.TM2` program with **finite** stack
index type, stack alphabets, labels and internal-state type (so each step performs `O(1)` work),
together with a coin-injection map `setCoin : σ → Bool → σ`: before each transition the
`t`-th fair coin `ω t` is written into the internal state. This realises a read-once random-bit
tape at unit cost per bit. A multitape Turing machine and a multi-stack machine simulate each
other with constant-factor time and space overhead (one tape = two stacks), so `L_N[1/3, c]`
bounds transfer between the models up to `c ↦ c + o(1)`.

The input `N` is placed in binary (least significant bit first) on stack `kin`; the output stack
`kout` must contain, on halting, the canonical encoding of the prime factorization of `N`.

## Statement

`Theorem_1_1` asserts the existence of one such machine which, for every `N ≥ 2`,
* halts with probability `1`,
* on every halting run outputs exactly the factorization of `N` (zero error),
* has expected running time `≤ L_N[1/3, 105]`,
* has worst-case workspace `≤ L_N[1/3, 40]`.

Both bounds are in the paper's square-bracket sense (abstract, PDF p. 1): `T(N) ≤ L_N[α, c]`
means `limsup_{N→∞} ln max(1, T(N)) / ((ln N)^α (ln ln N)^{1-α}) ≤ c`; see `LeL13`.

This file only states the theorem. It is proved, from the classical inputs of Proposition 2.6
and §2.1 taken as hypotheses, as `theorem_1_1_of_classical` in `Main.lean`.

**Not formalized:** the effectivity of the constants (paper Remark 1.2(a), PDF p. 2: every implied
constant and finite threshold is effectively computable). `Theorem_1_1` asserts only the
existence of the machine and the asymptotic bounds.

**FROZEN.** The definitions in this file and the statement `Theorem_1_1` were reviewed and frozen
on 2026-11-25. Do not change them without the project owner's approval.
Add new results (e.g. `theorem_1_1_of_classical`) in other files.
-/

namespace IntegerFactorization

open MeasureTheory Filter Real Turing
open scoped ENNReal NNReal

/-! ### Output encoding -/

/-- Output alphabet: binary digits and a separator. -/
inductive OutSym
  | zero | one | sep
  deriving DecidableEq

/-- Binary digits, least significant first. -/
def encodeNat (n : ℕ) : List OutSym :=
  (Nat.bits n).map fun b => if b then OutSym.one else OutSym.zero

/-- Encoding of a factorization `p₁^e₁ ⋯ p_k^e_k` (`p₁ < ⋯ < p_k`) as
`p₁ # e₁ # p₂ # e₂ # ⋯`. -/
def encodeFactorization (N : ℕ) : List OutSym :=
  ((N.primeFactors.sort (· ≤ ·)).map fun p =>
      encodeNat p ++ [OutSym.sep] ++ encodeNat (N.factorization p) ++ [OutSym.sep]).flatten

/-! ### Machines -/

/-- A uniform Las Vegas multi-stack (= multitape) machine with a read-once fair-coin source. -/
structure LVMachine where
  K : Type
  [decK : DecidableEq K]
  [finK : Fintype K]
  Γ : K → Type
  [finΓ : ∀ k, Fintype (Γ k)]
  Λ : Type
  [finΛ : Fintype Λ]
  [inhΛ : Inhabited Λ]
  σ : Type
  [finσ : Fintype σ]
  [inhσ : Inhabited σ]
  /-- The program. -/
  prog : Λ → TM2.Stmt Γ Λ σ
  /-- Inject the next fair coin into the internal state. -/
  setCoin : σ → Bool → σ
  /-- Input stack and its encoding of bits. -/
  kin : K
  inEnc : Bool → Γ kin
  /-- Output stack and its decoding. -/
  kout : K
  outDec : Γ kout → OutSym

namespace LVMachine

variable (M : LVMachine)

attribute [instance] LVMachine.decK LVMachine.finK LVMachine.inhΛ LVMachine.inhσ

/-- Initial configuration on input `N`. -/
def initCfg (N : ℕ) : TM2.Cfg M.Γ M.Λ M.σ :=
  TM2.init M.kin ((Nat.bits N).map M.inEnc)

/-- Configuration after `t` transitions with coin sequence `ω`
(a halted configuration stays put). -/
def cfg (N : ℕ) (ω : ℕ → Bool) : ℕ → TM2.Cfg M.Γ M.Λ M.σ
  | 0 => M.initCfg N
  | t + 1 =>
    let c := cfg N ω t
    (TM2.step M.prog { c with var := M.setCoin c.var (ω t) }).getD c

def Halted (c : TM2.Cfg M.Γ M.Λ M.σ) : Prop := c.l = none

/-- Running time `T_M(N; ω) ∈ ℕ ∪ {∞}`: the number of transitions before halting. -/
noncomputable def time (N : ℕ) (ω : ℕ → Bool) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : M.Halted (M.cfg N ω t)), (t : ℕ∞)

/-- Space used by a configuration: total length of all stacks. -/
def cfgSpace (c : TM2.Cfg M.Γ M.Λ M.σ) : ℕ := ∑ k, (c.stk k).length

/-- Workspace `S_M(N; ω)`: maximum space over all configurations visited before halting. -/
noncomputable def space (N : ℕ) (ω : ℕ → Bool) : ℕ∞ :=
  ⨆ (t : ℕ) (_ : (t : ℕ∞) ≤ M.time N ω), (M.cfgSpace (M.cfg N ω t) : ℕ∞)

/-- Worst-case deterministic workspace `S_M(N) = sup_ω S_M(N; ω)`. -/
noncomputable def worstSpace (N : ℕ) : ℕ∞ := ⨆ ω, M.space N ω

/-- The output read off the output stack. -/
def output (c : TM2.Cfg M.Γ M.Λ M.σ) : List OutSym := (c.stk M.kout).map M.outDec

end LVMachine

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
`L_N[1/3, 105]` and `L_N[1/3, 40]` (`LeL13`). Proved from the classical inputs as
`theorem_1_1_of_classical` (`Main.lean`). -/
def Theorem_1_1 : Prop :=
  ∃ M : LVMachine,
    -- (1) halts with probability one
    (∀ N ≥ 2, coinMeasure {ω | M.time N ω = ⊤} = 0) ∧
    -- (1) zero error: every halting execution outputs the exact factorization
    (∀ N ≥ 2, ∀ ω t, M.Halted (M.cfg N ω t) → M.output (M.cfg N ω t) = encodeFactorization N) ∧
    -- (2) expected time `≤ L_N[1/3, 105]`
    LeL13 (fun N => ∫⁻ ω, (M.time N ω : ℝ≥0∞) ∂coinMeasure) 105 ∧
    -- (2) worst-case workspace `≤ L_N[1/3, 40]`
    LeL13 (fun N => (M.worstSpace N : ℝ≥0∞)) 40

end IntegerFactorization
