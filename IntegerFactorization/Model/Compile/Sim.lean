import IntegerFactorization.Model.Compile.SimDefs

/-!
# The compiler `Prog → SM` and its simulation theorem (skeleton)

Design note `docs/design/compile.md`, §6–§7.

`compS` translates a statement structurally (`seq ↦ seq`, `ite ↦ ite`, `while ↦ while`,
`call ↦ call` between a prologue and an epilogue), using the subroutines of `Layout.lean` for
the atomic statements. `smProgram` adds the entry procedure: decode the input, call `main`, write
the output. `sim_exec` is the simulation theorem, pointwise in the coin sequence and with the
same coin positions as `exec`. `compile_pointwise` combines it with `SM.Program.toLV_sim`.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable (A : KTM)
variable {A}

/-! ### Simulation -/

/-- **Per-constructor lemma (atomic statements).** For each of `skip`, `assign`, `set`, `push`,
`pop`, `clear`, `coin`, `primeTest`: the compiled code takes a representation of `fr` to a
representation of the frame `exec` produces, reads the same coins, in time `≤ C · o.time - 1`
and space `≤ |ctx| + C · o.space`. One case per constructor, each a composition of the `exists_…`
specifications of `Layout.lean` with `bitlen_evalE_le_costE`. -/
theorem sim_atomic (hA : AKSMachineSpec A) (n : ℕ) (s : Stmt) (hs : Atomic s) : ∃ C : ℕ,
    ∀ (procs : List Stmt) (procs' : List (Code A)) (ω : ℕ → Bool) (fuel : ℕ) (fr : Frame)
      (pos : ℕ) (o : Outcome), exec procs ω fuel s fr pos = some o →
      ∀ (ctx : List (Sym A)) (c : MCfg A), Rep A ctx fr c →
        ∃ c' t sp, Run procs' ω (compS hA n s) c pos c' o.pos t sp ∧ Rep A ctx o.fr c' ∧
          t + 1 ≤ C * o.time ∧ sp ≤ ctx.length + C * o.space := by
  sorry

/-- **Per-constructor lemma (conditions of `ite` and `while`).** -/
theorem sim_cond (c : Expr) : ∃ C : ℕ,
    ∀ (procs' : List (Code A)) (ω : ℕ → Bool) (pos : ℕ) (ctx : List (Sym A)) (fr : Frame)
      (m : MCfg A), Rep A ctx fr m →
      ∃ m' t sp, Run procs' ω (condCode c) m pos m' pos t sp ∧ Rep A ctx fr m' ∧
        m'.reg.flag 0 = decide (evalE fr c ≠ 0) ∧
        t + 1 ≤ C * (fr.size + 1 + costE fr c) ∧ sp ≤ ctx.length + C * fr.size := by
  sorry

/-- **Simulation theorem.** For every statement `s` of the program, every finished run of `s`
under `exec` is matched by a run of the compiled code: same coins, the frame invariant is
preserved with the same saved context `ctx`, time within a constant factor, space within a
constant factor above the saved context.

Proof: the constant is the maximum over the finite list `p.stmts` of the constants of
`sim_atomic`, `sim_cond`, `exists_callPreCode`, `exists_callPostCode`, and of
`Prog.exists_size_le_space`. Then induction on the fuel, following the equations of `exec`
(as in `exec_mono`): `seq`, `ite`, `while` compose by the rules of `Run`; for `call`, the callee
runs with context `(encFrame fr).reverse ++ ctx`, whose length `fr.size + 1 + |ctx|` is what
`exec` accounts for by `fr.size + o.space`. -/
theorem sim_exec (hA : AKSMachineSpec A) (p : Prog) : ∃ C : ℕ, 0 < C ∧
    ∀ (ω : ℕ → Bool) (fuel : ℕ) (s : Stmt) (fr : Frame) (pos : ℕ) (o : Outcome),
      s ∈ p.stmts → exec p.procs ω fuel s fr pos = some o →
      ∀ (ctx : List (Sym A)) (c : MCfg A), Rep A ctx fr c →
        ∃ c' t sp, Run (smProcs hA p) ω (compS hA p.procs.length s) c pos c' o.pos t sp ∧
          Rep A ctx o.fr c' ∧ t + 1 ≤ C * o.time ∧ sp ≤ ctx.length + C * o.space := by
  sorry

/-- **The compiled program simulates `Prog.run`** (before the passage to the machine): on input
`N` and any coin sequence on which `p` halts, the entry procedure halts with `encodeOut` of the
output on the output stack, in time `O(time + |N| + 1)` and space `O(space + |N| + 1)`.
From `exists_initCode`, `sim_exec` for the body of `main`, `exists_outCode`, and `Run.size_le`
(the final frame is no longer than the time spent). -/
theorem sim_run (hA : AKSMachineSpec A) (p : Prog) : ∃ C : ℕ, 0 < C ∧
    ∀ (N : ℕ) (ω : ℕ → Bool) (r : Result), p.run [(N : ℤ)] ω = some r →
      ∃ c' pos' T S, Run (smProcs hA p) ω ((smProgram hA p).body (smProgram hA p).main)
          ((smProgram hA p).initCfg N) 0 c' pos' T S ∧
        c'.stk .out = (encodeOut r.out).map Sym.o ∧
        T + 1 ≤ C * (r.time + Nat.size N + 1) ∧ S ≤ C * (r.space + Nat.size N + 1) := by
  sorry

end Compile

open Compile in
/-- **Compilation, pointwise form.** There are a machine `M`, a constant `C` and, for each `N`,
coin-reading times `τ N` such that, whenever `p` halts on `[N]` for every coin sequence: `τ N` is
a selection rule, and the run of `M` on `(N, ω)` simulates the run of `p` on the selected coins
`select (τ N) ω`, with time and space within the factor `C` (plus the input length) and the
encoded output on the output stack of every halted configuration.

Proof: `M := (smProgram hA p).toLV`, `τ N := coinTime N`; `sim_run` at the coin sequence
`resample N ω` and `toLV_sim` give the pointwise claims, hence `M` halts on every `ω`, hence
`coinTime_selection`. -/
theorem compile_pointwise (hA : ∃ M : KTM, AKSMachineSpec M) (p : Prog) :
    ∃ (M : LVMachine) (C : ℕ) (τ : ℕ → (ℕ → Bool) → ℕ → ℕ), 0 < C ∧
    ∀ N : ℕ, 2 ≤ N → (∀ ω, (p.run [(N : ℤ)] ω).isSome) →
      Selection (τ N) ∧
      ∀ ω, ∃ r, p.run [(N : ℤ)] (select (τ N) ω) = some r ∧
        M.time N ω ≤ ((C * (r.time + Nat.size N + 1) : ℕ) : ℕ∞) ∧
        M.space N ω ≤ ((C * (r.space + Nat.size N + 1) : ℕ) : ℕ∞) ∧
        ∀ t, M.Halted (M.cfg N ω t) → M.output (M.cfg N ω t) = encodeOut r.out := by
  sorry

end IntegerFactorization.Model
