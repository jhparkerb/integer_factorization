import IntegerFactorization.Model.Hoare

/-!
# Facts about `exec` used by the compilation theorem (skeleton)

Structural facts about the cost semantics of `Model/Prog.lean` that the simulation proof of
`Model.compile` needs, and the explicit correspondence between `costE` and the per-operation
charges `linCost`, `mulCost`, `divCost` (design note `docs/design/compile.md`, §1).

All proofs here are routine inductions on the fuel (template: `exec_mono` in `Model/Hoare.lean`)
or on the expression.
-/

namespace IntegerFactorization.Model

/-! ### The charges of `costE`, one operation at a time (checkable by `rfl`) -/

theorem costE_add (fr : Frame) (a b : Expr) : costE fr (.add a b) =
    costE fr a + costE fr b + linCost (bitlen (evalE fr a)) (bitlen (evalE fr b)) := rfl

theorem costE_sub (fr : Frame) (a b : Expr) : costE fr (.sub a b) =
    costE fr a + costE fr b + linCost (bitlen (evalE fr a)) (bitlen (evalE fr b)) := rfl

theorem costE_lt (fr : Frame) (a b : Expr) : costE fr (.lt a b) =
    costE fr a + costE fr b + linCost (bitlen (evalE fr a)) (bitlen (evalE fr b)) := rfl

theorem costE_eq (fr : Frame) (a b : Expr) : costE fr (.eq a b) =
    costE fr a + costE fr b + linCost (bitlen (evalE fr a)) (bitlen (evalE fr b)) := rfl

theorem costE_mul (fr : Frame) (a b : Expr) : costE fr (.mul a b) =
    costE fr a + costE fr b + mulCost (bitlen (evalE fr a)) (bitlen (evalE fr b)) := rfl

theorem costE_div (fr : Frame) (a b : Expr) : costE fr (.div a b) =
    costE fr a + costE fr b + divCost (bitlen (evalE fr a)) (bitlen (evalE fr b)) := rfl

theorem costE_mod (fr : Frame) (a b : Expr) : costE fr (.mod a b) =
    costE fr a + costE fr b + divCost (bitlen (evalE fr a)) (bitlen (evalE fr b)) := rfl

/-- Lower bound for `divCost`: it pays for one pass over both operands. -/
theorem le_divCost (la lb : ℕ) : la + lb + 1 ≤ divCost la lb := by
  unfold divCost mulCost
  refine le_min ?_ ?_
  · nlinarith [Nat.zero_le (la * lb)]
  · omega

/-- Lower bound for `divCost`: (number of quotient bits) × (divisor length). -/
theorem le_divCost' (la lb : ℕ) : (la - lb + 1) * (lb + 1) ≤ divCost la lb := by
  unfold divCost mulCost
  refine le_min (Nat.mul_le_mul (by omega) le_rfl) (by omega)

/-- **Euclid's algorithm costs `O(n²)` under `divCost`** (paper §2.1, extended gcd): along a
remainder sequence `l₀ ≥ l₁ ≥ ⋯` of bit lengths bounded by `n`, the division charges sum to at
most `3 (n + 1) (n + k + 1)`, where `k` is the number of divisions (`k ≤ 2 n + 2` for Euclid).
Stated for an arbitrary antitone sequence of lengths. -/
theorem sum_divCost_le (l : ℕ → ℕ) (hl : Antitone l) (n k : ℕ) (hn : l 0 ≤ n) :
    ∑ i ∈ Finset.range k, divCost (l i) (l (i + 1)) ≤ 3 * (n + 1) * (n + k + 1) := by
  sorry

/-- The value of an expression is no longer than its evaluation cost: every operation is
charged at least the length of its result. -/
theorem bitlen_evalE_le_costE (fr : Frame) (e : Expr) : bitlen (evalE fr e) ≤ costE fr e := by
  sorry

/-- Intermediate values of a fixed expression are linear in the frame size (so the evaluation
stack of the compiled machine stays within a constant factor of the frame). -/
theorem exists_bitlen_evalE_le (e : Expr) :
    ∃ c : ℕ, ∀ fr : Frame, bitlen (evalE fr e) ≤ c * (fr.size + 1) := by
  sorry

/-! ### Structural facts about `exec` -/

variable {procs : List Stmt} {ω : ℕ → Bool} {fuel : ℕ} {s : Stmt} {fr : Frame} {pos : ℕ}
  {o : Outcome}

/-- Every statement execution is charged at least one unit. -/
theorem exec_time_pos (h : exec procs ω fuel s fr pos = some o) : 1 ≤ o.time := by
  sorry

/-- The space of a run is at least the size of the frame it starts in. -/
theorem exec_size_le_space (h : exec procs ω fuel s fr pos = some o) : fr.size ≤ o.space := by
  sorry

/-- The statements `exec` can reach from `s` without a call: `s` and its sub-statements. -/
def Stmt.subs : Stmt → List Stmt
  | .seq s t => .seq s t :: (subs s ++ subs t)
  | .ite c s t => .ite c s t :: (subs s ++ subs t)
  | .while c s => .while c s :: subs s
  | s => [s]

/-- All statements a run of the program can execute (`skip` is the body of a missing
procedure). A finite list: constants that depend on the statement are bounded over it. -/
def Prog.stmts (p : Prog) : List Stmt := .skip :: p.procs.flatMap Stmt.subs

/-- The space of a run is at least the size of the frame it ends in, up to a constant of the
program. The constant is needed only for `pop`/`clear` of an array index beyond the current
array table: `exec` reports `fr.size` for them although the padded table is larger (see the
design note, §1.3; with that fixed the constant is `0`). -/
theorem Prog.exists_size_le_space (p : Prog) : ∃ K : ℕ,
    ∀ (ω : ℕ → Bool) (fuel : ℕ) (s : Stmt) (fr : Frame) (pos : ℕ) (o : Outcome),
      s ∈ p.stmts → exec p.procs ω fuel s fr pos = some o → o.fr.size ≤ o.space + K := by
  sorry

/-- Coins are read in order, and each coin read costs at least one time unit. -/
theorem exec_pos_le (h : exec procs ω fuel s fr pos = some o) :
    pos ≤ o.pos ∧ o.pos ≤ pos + o.time := by
  sorry

/-- A run depends on the coin sequence only through the coins it reads. -/
theorem exec_congr (h : exec procs ω fuel s fr pos = some o) {ω' : ℕ → Bool}
    (hω : ∀ i, pos ≤ i → i < o.pos → ω' i = ω i) :
    exec procs ω' fuel s fr pos = some o := by
  sorry

/-- A run with fuel `fuel` reads fewer than `2 ^ fuel` coins. -/
theorem exec_pos_lt (h : exec procs ω fuel s fr pos = some o) : o.pos < pos + 2 ^ fuel := by
  sorry

namespace Prog

variable (p : Prog) (input : List ℤ)

/-- `run` agrees with `runFuel` at any sufficient fuel. -/
theorem run_eq_runFuel {ω : ℕ → Bool} {fuel : ℕ} (h : (p.runFuel input ω fuel).isSome) :
    p.run input ω = p.runFuel input ω fuel := by
  sorry

/-- **König's lemma for `Prog`.** If the program halts on every coin sequence, one fuel suffices
for all of them. (Compactness of `ℕ → Bool`: the sets `{ω | (runFuel ω F).isSome}` are open by
`exec_congr`/`exec_pos_lt`, increasing in `F` by `exec_mono`, and cover the space.) -/
theorem exists_uniform_fuel (h : ∀ ω, (p.run input ω).isSome) :
    ∃ F : ℕ, ∀ ω, (p.runFuel input ω F).isSome := by
  sorry

/-- If the program halts on every coin sequence, its run depends only on a bounded prefix of the
coins. -/
theorem exists_run_congr_prefix (h : ∀ ω, (p.run input ω).isSome) :
    ∃ B : ℕ, ∀ ω ω' : ℕ → Bool, (∀ i < B, ω i = ω' i) → p.run input ω = p.run input ω' := by
  sorry

end Prog

end IntegerFactorization.Model
