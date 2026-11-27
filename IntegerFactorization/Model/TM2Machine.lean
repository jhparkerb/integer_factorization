import IntegerFactorization.Statement

/-!
# Las Vegas multi-stack machines (`TM2`) and their simulation by `KTM`

`LVMachine` was the statement-level machine model until 2026-11-27: a Mathlib `Turing.TM2`
program with **finite** stack index type, stack alphabets, labels and internal-state type,
together with a coin-injection map `setCoin : σ → Bool → σ`: before the `t`-th transition the
fair coin `ω t` is written into the internal state. The input `N` is placed in binary (least
significant bit first) on stack `kin`; the output is read off stack `kout`.

It remains the target of the compilation theorem `Model.compile`. `Model.tm2_to_ktm` transfers
its runs to the `KTM` model of `Statement.lean` with constant overhead.
-/

namespace IntegerFactorization

open Turing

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

namespace Model

/-- **TM2 → KTM simulation** (constant overhead, pointwise in `ω`). Every `LVMachine` `M` is
simulated by a `KTM` `K` that, on every input `N` and coin sequence `ω`,
* halts iff `M` halts;
* on halting, holds on its output tape the output of a halting configuration of `M`;
* runs in time `≤ C (T_M(N; ω) + |N| + 1)` and space `≤ C (S_M(N; ω) + 1)`.

Construction: one tape per stack, with the head on the top cell, so that push, peek and pop cost
`O(1)` transitions; the finite label and state of `M` live in the state of `K`. `K` advances its
coin head exactly once per simulated transition of `M`, so it reads `ω t` where `M` injects
`ω t`. On halting, `K` copies the output stack to cells `0, 1, …` of its output tape. This copy
costs `O(T_M + |N|)` transitions, since the output stack may be the input stack; hence the
input-length term `|N| = Nat.size N` in the time bound. The input of `K` is most significant bit
first on a read-only tape; with the stack bottom at cell `0` this is the cell order of `M`'s input
stack, so `K` starts by copying it, in `O(|N|)` transitions and cells.

Open: the proof is `sorry`. -/
theorem tm2_to_ktm (M : LVMachine) : ∃ (K : KTM) (C : ℕ), ∀ (N : ℕ) (ω : ℕ → Bool),
    (K.time N ω = ⊤ ↔ M.time N ω = ⊤) ∧
    (∀ t, K.Halted (K.cfg N ω t) →
      ∃ s, M.Halted (M.cfg N ω s) ∧ K.Outputs (K.cfg N ω t) (M.output (M.cfg N ω s))) ∧
    K.time N ω ≤ C * (M.time N ω + Nat.size N + 1) ∧
    K.space N ω ≤ C * (M.space N ω + 1) := by
  sorry

end Model

end IntegerFactorization
