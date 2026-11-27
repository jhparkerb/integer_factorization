import Mathlib.Algebra.Order.Star.Int
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Data.Nat.Size
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Interval.Finset.Box
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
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

open Classical

attribute [local instance] LVMachine.finΓ LVMachine.finΛ LVMachine.finσ

namespace Sim

variable (M : LVMachine)

/-- Tape symbols: blank, or a stack symbol tagged with its stack. -/
abbrev Sig := Option (Σ k, M.Γ k)

/-- The finite set of statements occurring in the program. -/
noncomputable def stmtSet : Finset (TM2.Stmt M.Γ M.Λ M.σ) :=
  Finset.univ.biUnion fun l => TM2.stmts₁ (M.prog l)

/-- States of the simulating machine. -/
inductive QS
  /-- about to start a `TM2` step at the label (reads the coin) -/
  | fetch : Option M.Λ → M.σ → QS
  /-- executing a sub-statement; the flag is the phase of a `push` -/
  | run : {s // s ∈ stmtSet M} → M.σ → Bool → QS
  /-- copying the output stack to the output tape -/
  | copy : QS
  | halt : QS
  /-- copying the read-only input tape onto the stack tape of `kin` (flag: phase) -/
  | init : Bool → QS

noncomputable instance : Fintype (QS M) :=
  Fintype.ofEquiv (Option M.Λ × M.σ ⊕ ({s // s ∈ stmtSet M} × M.σ × Bool) ⊕ Unit ⊕ Unit ⊕ Bool)
    { toFun := fun
        | .inl (l, v) => .fetch l v
        | .inr (.inl (s, v, b)) => .run s v b
        | .inr (.inr (.inl _)) => .copy
        | .inr (.inr (.inr (.inl _))) => .halt
        | .inr (.inr (.inr (.inr b))) => .init b
      invFun := fun
        | .fetch l v => .inl (l, v)
        | .run s v b => .inr (.inl (s, v, b))
        | .copy => .inr (.inr (.inl ()))
        | .halt => .inr (.inr (.inr (.inl ())))
        | .init b => .inr (.inr (.inr (.inr b)))
      left_inv := by rintro (⟨l, v⟩ | ⟨s, v, b⟩ | ⟨⟩ | ⟨⟩ | b) <;> rfl
      right_inv := by rintro (l | s | _ | _ | b) <;> rfl }

/-- Enter a statement (junk if it is not in the program). -/
noncomputable def mkQ (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) : QS M :=
  if h : q ∈ stmtSet M then .run ⟨q, h⟩ v false else .fetch none v

/-- The tape of stack `k` (list `L`, top at cell `p`, growing upwards towards `p + |L| - 1`). -/
def tapeRep (k : M.K) (L : List (M.Γ k)) (p : ℤ) : ℤ → Sig M :=
  fun x => if p ≤ x then (L[(x - p).toNat]?).map (fun a => ⟨k, a⟩) else none

/-- Decode a tape symbol as a symbol of stack `k`. -/
def decS (k : M.K) : Sig M → Option (M.Γ k)
  | some ⟨j, a⟩ => if h : j = k then some (h ▸ a) else none
  | none => none

/-- Decode a tape symbol as an output symbol. -/
def outDecS : Sig M → Option OutSym
  | some ⟨j, a⟩ => if h : j = M.kout then some (M.outDec (h ▸ a)) else none
  | none => none

/-- Tape index of stack `k`. -/
noncomputable def idx (k : M.K) : Fin (Fintype.card M.K + 2) :=
  Fin.castAdd 2 (Fintype.equivFin M.K k)

/-- The output tape. -/
noncomputable def outI : Fin (Fintype.card M.K + 2) := Fin.natAdd (Fintype.card M.K) 1

/-- The read-only input tape. -/
noncomputable def inI : Fin (Fintype.card M.K + 2) := Fin.natAdd (Fintype.card M.K) 0

theorem inI_ne_outI : inI M ≠ outI M := by
  simp [inI, outI, Fin.ext_iff]

theorem idx_ne_inI (k : M.K) : idx M k ≠ inI M := by
  simp only [idx, inI, ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  have := (Fintype.equivFin M.K k).2
  omega

theorem idx_ne_outI (k : M.K) : idx M k ≠ outI M := by
  simp only [idx, outI, ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  have := (Fintype.equivFin M.K k).2
  omega

theorem idx_inj {k k' : M.K} (h : idx M k = idx M k') : k = k' := by
  simpa [idx] using h

theorem fin_cases' (i : Fin (Fintype.card M.K + 2)) :
    (∃ k, i = idx M k) ∨ i = inI M ∨ i = outI M := by
  induction i using Fin.addCases with
  | left j => exact Or.inl ⟨(Fintype.equivFin M.K).symm j, by simp [idx]⟩
  | right j =>
    fin_cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- single-tape operation -/
def op1 {n : ℕ} (q : QS M) (i : Fin n) (a : Sig M) (m : Move) (adv : Bool) (syms : Fin n → Sig M) :
    QS M × (Fin n → Sig M) × (Fin n → Move) × Bool :=
  (q, Function.update syms i a, fun j => if j = i then m else .stay, adv)

/-- operation not touching any tape -/
def op0 {n : ℕ} (q : QS M) (adv : Bool) (syms : Fin n → Sig M) :
    QS M × (Fin n → Sig M) × (Fin n → Move) × Bool :=
  (q, syms, fun _ => .stay, adv)

/-- The transition function. -/
noncomputable def delta : QS M → (Fin (Fintype.card M.K + 2) → Sig M) → Bool →
    QS M × (Fin (Fintype.card M.K + 2) → Sig M) × (Fin (Fintype.card M.K + 2) → Move) × Bool
  | .fetch none v, syms, _ => op0 M .copy false syms
  | .fetch (some l) v, syms, b => op0 M (mkQ M (M.prog l) (M.setCoin v b)) true syms
  | .run ⟨.push k f q, _⟩ v false, syms, _ =>
      op1 M (.run ⟨.push k f q, ‹_›⟩ v true) (idx M k) (syms (idx M k)) .left false syms
  | .run ⟨.push k f q, _⟩ v true, syms, _ =>
      op1 M (mkQ M q v) (idx M k) (some ⟨k, f v⟩) .stay false syms
  | .run ⟨.peek k f q, _⟩ v _, syms, _ =>
      op0 M (mkQ M q (f v (decS M k (syms (idx M k))))) false syms
  | .run ⟨.pop k f q, _⟩ v _, syms, _ =>
      if syms (idx M k) = none then
        op0 M (mkQ M q (f v (decS M k (syms (idx M k))))) false syms
      else op1 M (mkQ M q (f v (decS M k (syms (idx M k))))) (idx M k) none .right false syms
  | .run ⟨.load f q, _⟩ v _, syms, _ => op0 M (mkQ M q (f v)) false syms
  | .run ⟨.branch f q₁ q₂, _⟩ v _, syms, _ => op0 M (mkQ M (cond (f v) q₁ q₂) v) false syms
  | .run ⟨.goto f, _⟩ v _, syms, _ => op0 M (.fetch (some (f v)) v) false syms
  | .run ⟨.halt, _⟩ v _, syms, _ => op0 M (.fetch none v) false syms
  | .init false, syms, _ =>
      if syms (inI M) = none then op0 M (.fetch (some default) default) false syms
      else op1 M (.init true) (idx M M.kin) (syms (idx M M.kin)) .left false syms
  | .init true, syms, _ =>
      (.init false, Function.update syms (idx M M.kin) (syms (inI M)),
        fun j => if j = inI M then .right else .stay, false)
  | .copy, syms, _ =>
      if syms (idx M M.kout) = none then op0 M .halt false syms
      else (.copy, Function.update syms (outI M) (syms (idx M M.kout)),
        fun j => if j = idx M M.kout ∨ j = outI M then .right else .stay, false)
  | .halt, syms, _ => op0 M .halt false syms

/-- The simulating machine. -/
@[reducible] noncomputable def toKTM : KTM where
  k := Fintype.card M.K + 2
  Γ := Sig M
  Q := QS M
  decQ := Classical.decEq _
  start := .init false
  halt := .halt
  δ := delta M
  kin := inI M
  inEnc b := some ⟨M.kin, M.inEnc b⟩
  kout := outI M
  outDec := outDecS M
  kin_ne_kout := inI_ne_outI M

abbrev KC := (toKTM M).Cfg

/-- One transition, except that the halted state stays put (as in `KTM.cfg`). -/
noncomputable def Fn (ω : ℕ → Bool) (c : KC M) : KC M :=
  if c.q = QS.halt then c else (toKTM M).step ω c

theorem cfg_eq_iter (N : ℕ) (ω : ℕ → Bool) (t : ℕ) :
    (toKTM M).cfg N ω t = (Fn M ω)^[t] ((toKTM M).initCfg N) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ← ih]; rfl

section fields
variable {M} {ω : ℕ → Bool} {c : KC M} {q' : QS M} {w : Fin (Fintype.card M.K + 2) → Sig M}
  {m : Fin (Fintype.card M.K + 2) → Move} {adv : Bool}

theorem Fn_fields (hq : c.q ≠ QS.halt)
    (hd : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) = (q', w, m, adv)) :
    (Fn M ω c).q = q' ∧ (∀ i, (Fn M ω c).tape i =
      if i = inI M then c.tape i else Function.update (c.tape i) (c.head i) (w i)) ∧
    (∀ i, (Fn M ω c).head i = c.head i + (m i).delta) ∧
    (Fn M ω c).coin = if adv then c.coin + 1 else c.coin := by
  unfold Fn
  rw [if_neg hq]
  refine ⟨?_, fun _ => ?_, fun _ => ?_, ?_⟩ <;> simp only [KTM.step, hd] <;> try rfl

theorem Fn_op0 (hq : c.q ≠ QS.halt)
    (hd : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) =
      op0 M q' adv (fun i => c.tape i (c.head i))) :
    (Fn M ω c).q = q' ∧ (Fn M ω c).tape = c.tape ∧ (Fn M ω c).head = c.head ∧
    (Fn M ω c).coin = if adv then c.coin + 1 else c.coin := by
  obtain ⟨h1, h2, h3, h4⟩ := Fn_fields hq hd
  refine ⟨h1, funext fun i => ?_, funext fun i => ?_, h4⟩
  · rw [h2]; split_ifs <;> first | rfl | exact Function.update_eq_self _ _
  · rw [h3]; simp [Move.delta]

theorem Fn_op1 {i : Fin (Fintype.card M.K + 2)} {a : Sig M} {mv : Move} (hi : i ≠ inI M)
    (hq : c.q ≠ QS.halt)
    (hd : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) =
      op1 M q' i a mv adv (fun i => c.tape i (c.head i))) :
    (Fn M ω c).q = q' ∧
    (Fn M ω c).tape = Function.update c.tape i (Function.update (c.tape i) (c.head i) a) ∧
    (Fn M ω c).head = Function.update c.head i (c.head i + mv.delta) ∧
    (Fn M ω c).coin = if adv then c.coin + 1 else c.coin := by
  obtain ⟨h1, h2, h3, h4⟩ := Fn_fields hq hd
  refine ⟨h1, funext fun j => ?_, funext fun j => ?_, h4⟩
  · rw [h2]
    by_cases hj : j = i
    · subst hj; simp [op1, hi]
    · by_cases hj' : j = inI M
      · subst hj'; rw [if_pos rfl]; exact (Function.update_of_ne hj _ _).symm
      · simp [op1, hj, hj']
  · rw [h3]
    by_cases hj : j = i
    · subst hj; simp [op1, Function.update_self]
    · simp [op1, hj, Move.delta]

end fields


/-! ### Tape representation of a stack -/

theorem tapeRep_nil (k : M.K) (p x : ℤ) : tapeRep M k [] p x = none := by
  unfold tapeRep; simp

theorem tapeRep_at (k : M.K) (L : List (M.Γ k)) (p : ℤ) :
    tapeRep M k L p p = L.head?.map (fun a => ⟨k, a⟩) := by
  unfold tapeRep; cases L <;> simp

theorem tapeRep_push (k : M.K) (a : M.Γ k) (L : List (M.Γ k)) (p : ℤ) :
    tapeRep M k (a :: L) (p - 1) = Function.update (tapeRep M k L p) (p - 1) (some ⟨k, a⟩) := by
  funext x
  by_cases h1 : x = p - 1
  · subst h1; simp [tapeRep]
  · rw [Function.update_of_ne h1]
    by_cases h2 : p ≤ x
    · have h3 : p - 1 ≤ x := by omega
      have h4 : (x - (p - 1)).toNat = (x - p).toNat + 1 := by omega
      simp [tapeRep, h2, h3, h4]
    · have h3 : ¬ p - 1 ≤ x := by omega
      simp [tapeRep, h2, h3]

theorem tapeRep_pop (k : M.K) (a : M.Γ k) (L : List (M.Γ k)) (p : ℤ) :
    Function.update (tapeRep M k (a :: L) p) p none = tapeRep M k L (p + 1) := by
  funext x
  by_cases h1 : x = p
  · subst h1; simp [tapeRep]
  · rw [Function.update_of_ne h1]
    by_cases h2 : p + 1 ≤ x
    · have h3 : p ≤ x := by omega
      have h4 : (x - p).toNat = (x - (p + 1)).toNat + 1 := by omega
      simp [tapeRep, h2, h3, h4]
    · have h3 : ¬ p ≤ x := by omega
      simp [tapeRep, h2, h3]

theorem decS_some (k : M.K) (a : M.Γ k) : decS M k (some ⟨k, a⟩) = some a := by
  simp [decS]

theorem decS_head (k : M.K) (L : List (M.Γ k)) (p : ℤ) :
    decS M k (tapeRep M k L p p) = L.head? := by
  rw [tapeRep_at]; cases L <;> simp [decS_some, decS]

/-- The cost (number of simulating transitions) of a statement. -/
def cost : TM2.Stmt M.Γ M.Λ M.σ → ℕ
  | .push _ _ q => cost q + 2
  | .peek _ _ q => cost q + 1
  | .pop _ _ q => cost q + 1
  | .load _ q => cost q + 1
  | .branch _ q₁ q₂ => max (cost q₁) (cost q₂) + 1
  | .goto _ => 1
  | .halt => 1

theorem sub_mem {s q : TM2.Stmt M.Γ M.Λ M.σ} (hs : s ∈ stmtSet M) (hq : q ∈ TM2.stmts₁ s) :
    q ∈ stmtSet M := by
  simp only [stmtSet, Finset.mem_biUnion, Finset.mem_univ, true_and] at hs ⊢
  obtain ⟨l, hl⟩ := hs
  exact ⟨l, TM2.stmts₁_trans hl hq⟩

theorem mkQ_of_mem {q : TM2.Stmt M.Γ M.Λ M.σ} (hq : q ∈ stmtSet M) (v : M.σ) :
    mkQ M q v = .run ⟨q, hq⟩ v false := by
  simp [mkQ, hq]

/-! ### The invariant -/

/-- The simulation invariant between a `TM2` stack tuple and a `K`-configuration. -/
def RepJ (N : ℕ) (j : ℤ) (S : ∀ k, List (M.Γ k)) (c : KC M) : Prop :=
  (∀ k, c.head (idx M k) = -((S k).length : ℤ) ∧
      c.tape (idx M k) = tapeRep M k (S k) (-((S k).length : ℤ))) ∧
  c.head (outI M) = 0 ∧ c.tape (outI M) = (fun _ => none) ∧
  c.head (inI M) = j ∧
  c.tape (inI M) = ((toKTM M).initCfg N).tape (inI M)

/-- The invariant once the input has been copied (input head at its end). -/
abbrev Rep (N : ℕ) (S : ∀ k, List (M.Γ k)) (c : KC M) : Prop :=
  RepJ M N ((Nat.bits N).length : ℤ) S c

/-- All heads are within distance `B` of the origin. -/
def HeadOK (B : ℕ) (h : Fin (Fintype.card M.K + 2) → ℤ) : Prop := ∀ i, |h i| ≤ B

theorem HeadOK_of_RepJ {N : ℕ} {j : ℤ} {S : ∀ k, List (M.Γ k)} {c : KC M} {B : ℕ}
    (hr : RepJ M N j S c) (hS : ∀ k, (S k).length ≤ B) (hn : |j| ≤ B) : HeadOK M B c.head := by
  intro i
  rcases fin_cases' M i with ⟨k, rfl⟩ | rfl | rfl
  · rw [(hr.1 k).1, abs_neg]; exact_mod_cast hS k
  · rw [hr.2.2.2.1]; exact hn
  · rw [hr.2.1]; simp

theorem HeadOK_of_Rep {N : ℕ} {S : ∀ k, List (M.Γ k)} {c : KC M} {B : ℕ} (hr : Rep M N S c)
    (hS : ∀ k, (S k).length ≤ B) (hn : (Nat.bits N).length ≤ B) : HeadOK M B c.head := by
  intro i
  rcases fin_cases' M i with ⟨k, rfl⟩ | rfl | rfl
  · rw [(hr.1 k).1, abs_neg]; exact_mod_cast hS k
  · rw [hr.2.2.2.1]; exact_mod_cast hn
  · rw [hr.2.1]; simp

theorem HeadOK_update {B : ℕ} {h : Fin (Fintype.card M.K + 2) → ℤ} (hh : HeadOK M B h)
    (i : Fin (Fintype.card M.K + 2)) {x : ℤ} (hx : |x| ≤ B) :
    HeadOK M B (Function.update h i x) := by
  intro j
  by_cases hj : j = i
  · subst hj; simpa using hx
  · rw [Function.update_of_ne hj]; exact hh j

theorem Rep_same {N : ℕ} {j : ℤ} {S : ∀ k, List (M.Γ k)} {c c' : KC M} (hr : RepJ M N j S c)
    (ht : c'.tape = c.tape) (hh : c'.head = c.head) : RepJ M N j S c' := by
  unfold RepJ at *; rw [ht, hh]; exact hr

theorem Rep_update {N : ℕ} {j : ℤ} {S : ∀ k, List (M.Γ k)} {c c' : KC M} (hr : RepJ M N j S c)
    (k : M.K)
    (L : List (M.Γ k))
    (ht : c'.tape = Function.update c.tape (idx M k) (tapeRep M k L (-(L.length : ℤ))))
    (hh : c'.head = Function.update c.head (idx M k) (-(L.length : ℤ))) :
    RepJ M N j (Function.update S k L) c' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  refine ⟨fun k' => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hk : k' = k
    · subst hk
      simp [ht, hh]
    · have hne : idx M k' ≠ idx M k := fun h => hk (idx_inj M h)
      simp only [Function.update_of_ne hk, ht, hh, Function.update_of_ne hne]
      exact h1 k'
  · simp [hh, Function.update_of_ne (idx_ne_outI M k).symm, h2]
  · simp [ht, Function.update_of_ne (idx_ne_outI M k).symm, h3]
  · simp [hh, Function.update_of_ne (idx_ne_inI M k).symm, h4]
  · simp [ht, Function.update_of_ne (idx_ne_inI M k).symm, h5]

/-- A trace of `n` non-halting steps from `c` keeping the heads within `B`. -/
def Tr (ω : ℕ → Bool) (B : ℕ) (c : KC M) (n : ℕ) : Prop :=
  ∀ i ≤ n, ((Fn M ω)^[i] c).q ≠ QS.halt ∧ HeadOK M B ((Fn M ω)^[i] c).head

theorem Tr_add {ω : ℕ → Bool} {B : ℕ} {c : KC M} {n m : ℕ} (h1 : Tr M ω B c n)
    (h2 : Tr M ω B ((Fn M ω)^[n] c) m) : Tr M ω B c (n + m) := by
  intro i hi
  by_cases h : i ≤ n
  · exact h1 i h
  · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
    have := h2 j (by omega)
    rwa [← Function.iterate_add_apply, Nat.add_comm] at this

theorem Tr_one {ω : ℕ → Bool} {B : ℕ} {c : KC M} (h0 : c.q ≠ QS.halt) (h0' : HeadOK M B c.head)
    (h1 : (Fn M ω c).q ≠ QS.halt) (h1' : HeadOK M B (Fn M ω c).head) : Tr M ω B c 1 := by
  intro i hi
  interval_cases i
  · exact ⟨h0, h0'⟩
  · exact ⟨h1, h1'⟩

theorem Tr_zero {ω : ℕ → Bool} {B : ℕ} {c : KC M} (h0 : c.q ≠ QS.halt) (h0' : HeadOK M B c.head) :
    Tr M ω B c 0 := by
  intro i hi
  have : i = 0 := by omega
  subst this
  exact ⟨h0, h0'⟩


/-! ### Helpers for chaining steps -/

section chain
variable {M} {ω : ℕ → Bool} {B : ℕ}

theorem chain {P : KC M → Prop} {c : KC M} {m m' : ℕ} (h1 : Tr M ω B c 1) (hm : m + 1 ≤ m')
    (h2 : ∃ n ≤ m, Tr M ω B (Fn M ω c) n ∧ P ((Fn M ω)^[n] (Fn M ω c))) :
    ∃ n ≤ m', Tr M ω B c n ∧ P ((Fn M ω)^[n] c) := by
  obtain ⟨n, hn, ht, hp⟩ := h2
  refine ⟨n + 1, by omega, ?_, ?_⟩
  · have := Tr_add M h1 (n := 1) (m := n) (by simpa using ht)
    rwa [Nat.add_comm] at this
  · rwa [Function.iterate_succ_apply]

theorem noop_step {c : KC M} {q' : QS M} {adv : Bool} (hq : c.q ≠ QS.halt) (hq' : q' ≠ QS.halt)
    (hH : HeadOK M B c.head)
    (hd : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) =
      op0 M q' adv (fun i => c.tape i (c.head i))) :
    Tr M ω B c 1 ∧ (Fn M ω c).q = q' ∧ (Fn M ω c).tape = c.tape ∧ (Fn M ω c).head = c.head ∧
      (Fn M ω c).coin = if adv then c.coin + 1 else c.coin := by
  obtain ⟨h1, h2, h3, h4⟩ := Fn_op0 hq hd
  refine ⟨Tr_one M hq hH (by rw [h1]; exact hq') (by rw [h3]; exact hH), h1, h2, h3, h4⟩

theorem op1_step {c : KC M} {q' : QS M} {adv : Bool} {i : Fin (Fintype.card M.K + 2)} {a : Sig M}
    {mv : Move} (hi : i ≠ inI M) (hq : c.q ≠ QS.halt) (hq' : q' ≠ QS.halt)
    (hH : HeadOK M B c.head) (hx : |c.head i + mv.delta| ≤ B)
    (hd : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) =
      op1 M q' i a mv adv (fun i => c.tape i (c.head i))) :
    Tr M ω B c 1 ∧ (Fn M ω c).q = q' ∧
      (Fn M ω c).tape = Function.update c.tape i (Function.update (c.tape i) (c.head i) a) ∧
      (Fn M ω c).head = Function.update c.head i (c.head i + mv.delta) ∧
      (Fn M ω c).coin = if adv then c.coin + 1 else c.coin := by
  obtain ⟨h1, h2, h3, h4⟩ := Fn_op1 hi hq hd
  exact ⟨Tr_one M hq hH (by rw [h1]; exact hq') (by rw [h3]; exact HeadOK_update M hH i hx),
    h1, h2, h3, h4⟩

theorem len_stepAux (s : TM2.Stmt M.Γ M.Λ M.σ) :
    ∀ (v : M.σ) (S : ∀ k, List (M.Γ k)) (k : M.K),
      ((TM2.stepAux s v S).stk k).length ≤ (S k).length + cost M s := by
  induction s with
  | push k' f q ih =>
    intro v S k
    have := ih v (Function.update S k' (f v :: S k')) k
    simp only [TM2.stepAux, cost]
    by_cases h : k = k'
    · subst h; simp at this; omega
    · rw [Function.update_of_ne h] at this; omega
  | peek k' f q ih =>
    intro v S k
    have := ih (f v (S k').head?) S k
    simp only [TM2.stepAux, cost]; omega
  | pop k' f q ih =>
    intro v S k
    have := ih (f v (S k').head?) (Function.update S k' (S k').tail) k
    simp only [TM2.stepAux, cost]
    by_cases h : k = k'
    · subst h; simp at this; omega
    · rw [Function.update_of_ne h] at this; omega
  | load a q ih =>
    intro v S k
    have := ih (a v) S k
    simp only [TM2.stepAux, cost]; omega
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S k
    simp only [TM2.stepAux, cost]
    cases f v
    · have := ih₂ v S k; simp only [cond_false]; omega
    · have := ih₁ v S k; simp only [cond_true]; omega
  | goto f => intro v S k; simp [TM2.stepAux, cost]
  | halt => intro v S k; simp [TM2.stepAux, cost]

end chain

-- BEGIN run

/-! ### Running a statement -/

/-- Postcondition of running statement `s`. -/
def Post (N : ℕ) (s : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) (c0 c' : KC M) :
    Prop :=
  c'.q = .fetch (TM2.stepAux s v S).l (TM2.stepAux s v S).var ∧ c'.coin = c0.coin ∧
    Rep M N (TM2.stepAux s v S).stk c'

theorem run_stmt (N : ℕ) (ω : ℕ → Bool) (B : ℕ) (hn : (Nat.bits N).length ≤ B)
    (s : TM2.Stmt M.Γ M.Λ M.σ) :
    ∀ (hs : s ∈ stmtSet M) (v : M.σ) (S : ∀ k, List (M.Γ k)) (c : KC M),
      c.q = .run ⟨s, hs⟩ v false → Rep M N S c → (∀ k, (S k).length + cost M s ≤ B) →
      ∃ n ≤ cost M s, Tr M ω B c n ∧ Post M N s v S c ((Fn M ω)^[n] c) := by
  induction s with
  | load a q ih =>
    intro hs v S c hq hr hB
    have hq' : q ∈ stmtSet M := sub_mem M hs (by
      simp only [TM2.stmts₁]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
    have hne : c.q ≠ QS.halt := by rw [hq]; exact nofun
    have hH : HeadOK M B c.head :=
      HeadOK_of_Rep M hr (fun k => by have := hB k; omega) hn
    have hd : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) =
        op0 M (.run ⟨q, hq'⟩ (a v) false) false (fun i => c.tape i (c.head i)) := by
      rw [hq]; simp only [delta]; rw [mkQ_of_mem M hq']
    obtain ⟨ht, h1, h2, h3, h4⟩ := noop_step hne (by exact nofun) hH hd
    have hr1 : Rep M N S (Fn M ω c) := Rep_same M hr h2 h3
    obtain ⟨n', hn', ht', h1', h2', h3'⟩ := ih hq' (a v) S (Fn M ω c) h1 hr1
      (fun k => by have := hB k; simp only [cost] at this; omega)
    refine chain (P := Post M N (.load a q) v S c) ht (m := cost M q) (by simp [cost])
      ⟨n', hn', ht', ?_, ?_, ?_⟩
    · simpa [TM2.stepAux] using h1'
    · rw [h2', h4]; simp
    · simpa [TM2.stepAux] using h3'
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro hs v S c hq hr hB
    have hq₁ : q₁ ∈ stmtSet M := sub_mem M hs (by
      simp only [TM2.stmts₁]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ TM2.stmts₁_self))
    have hq₂ : q₂ ∈ stmtSet M := sub_mem M hs (by
      simp only [TM2.stmts₁]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ TM2.stmts₁_self))
    have hne : c.q ≠ QS.halt := by rw [hq]; exact nofun
    have hH : HeadOK M B c.head :=
      HeadOK_of_Rep M hr (fun k => by have := hB k; omega) hn
    cases hfv : f v
    · have hd : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) =
          op0 M (.run ⟨q₂, hq₂⟩ v false) false (fun i => c.tape i (c.head i)) := by
        rw [hq]; simp only [delta, hfv, cond_false]; rw [mkQ_of_mem M hq₂]
      obtain ⟨ht, h1, h2, h3, h4⟩ := noop_step hne (by exact nofun) hH hd
      have hr1 : Rep M N S (Fn M ω c) := Rep_same M hr h2 h3
      obtain ⟨n', hn', ht', h1', h2', h3'⟩ := ih₂ hq₂ v S (Fn M ω c) h1 hr1
        (fun k => by have := hB k; simp only [cost] at this; omega)
      refine chain (P := Post M N (.branch f q₁ q₂) v S c) ht (m := cost M q₂)
        (by simp only [cost]; omega) ⟨n', hn', ht', ?_, ?_, ?_⟩
      · simpa [TM2.stepAux, hfv] using h1'
      · rw [h2', h4]; simp
      · simpa [TM2.stepAux, hfv] using h3'
    · have hd : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) =
          op0 M (.run ⟨q₁, hq₁⟩ v false) false (fun i => c.tape i (c.head i)) := by
        rw [hq]; simp only [delta, hfv, cond_true]; rw [mkQ_of_mem M hq₁]
      obtain ⟨ht, h1, h2, h3, h4⟩ := noop_step hne (by exact nofun) hH hd
      have hr1 : Rep M N S (Fn M ω c) := Rep_same M hr h2 h3
      obtain ⟨n', hn', ht', h1', h2', h3'⟩ := ih₁ hq₁ v S (Fn M ω c) h1 hr1
        (fun k => by have := hB k; simp only [cost] at this; omega)
      refine chain (P := Post M N (.branch f q₁ q₂) v S c) ht (m := cost M q₁)
        (by simp only [cost]; omega) ⟨n', hn', ht', ?_, ?_, ?_⟩
      · simpa [TM2.stepAux, hfv] using h1'
      · rw [h2', h4]; simp
      · simpa [TM2.stepAux, hfv] using h3'
  | goto f =>
    intro hs v S c hq hr hB
    have hne : c.q ≠ QS.halt := by rw [hq]; exact nofun
    have hH : HeadOK M B c.head :=
      HeadOK_of_Rep M hr (fun k => by have := hB k; omega) hn
    have hd : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) =
        op0 M (.fetch (some (f v)) v) false (fun i => c.tape i (c.head i)) := by
      rw [hq]; simp only [delta]
    obtain ⟨ht, h1, h2, h3, h4⟩ := noop_step hne (by exact nofun) hH hd
    refine ⟨1, by simp [cost], ht, ?_, ?_, ?_⟩
    · simpa [TM2.stepAux] using h1
    · simpa using h4
    · simpa [TM2.stepAux] using Rep_same M hr h2 h3
  | halt =>
    intro hs v S c hq hr hB
    have hne : c.q ≠ QS.halt := by rw [hq]; exact nofun
    have hH : HeadOK M B c.head :=
      HeadOK_of_Rep M hr (fun k => by have := hB k; omega) hn
    have hd : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) =
        op0 M (.fetch none v) false (fun i => c.tape i (c.head i)) := by
      rw [hq]; simp only [delta]
    obtain ⟨ht, h1, h2, h3, h4⟩ := noop_step hne (by exact nofun) hH hd
    refine ⟨1, by simp [cost], ht, ?_, ?_, ?_⟩
    · simpa [TM2.stepAux] using h1
    · simpa using h4
    · simpa [TM2.stepAux] using Rep_same M hr h2 h3
  | peek k f q ih =>
    intro hs v S c hq hr hB
    have hq' : q ∈ stmtSet M := sub_mem M hs (by
      simp only [TM2.stmts₁]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
    have hne : c.q ≠ QS.halt := by rw [hq]; exact nofun
    have hH : HeadOK M B c.head :=
      HeadOK_of_Rep M hr (fun k => by have := hB k; omega) hn
    have hdec : decS M k (c.tape (idx M k) (c.head (idx M k))) = (S k).head? := by
      rw [(hr.1 k).2, (hr.1 k).1]; exact decS_head M k _ _
    have hd : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) =
        op0 M (.run ⟨q, hq'⟩ (f v (S k).head?) false) false (fun i => c.tape i (c.head i)) := by
      rw [hq]; simp only [delta]; rw [hdec, mkQ_of_mem M hq']
    obtain ⟨ht, h1, h2, h3, h4⟩ := noop_step hne (by exact nofun) hH hd
    have hr1 : Rep M N S (Fn M ω c) := Rep_same M hr h2 h3
    obtain ⟨n', hn', ht', h1', h2', h3'⟩ := ih hq' (f v (S k).head?) S (Fn M ω c) h1 hr1
      (fun k => by have := hB k; simp only [cost] at this; omega)
    refine chain (P := Post M N (.peek k f q) v S c) ht (m := cost M q) (by simp [cost])
      ⟨n', hn', ht', ?_, ?_, ?_⟩
    · simpa [TM2.stepAux] using h1'
    · rw [h2', h4]; simp
    · simpa [TM2.stepAux] using h3'
  | pop k f q ih =>
    intro hs v S c hq hr hB
    have hq' : q ∈ stmtSet M := sub_mem M hs (by
      simp only [TM2.stmts₁]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
    have hne : c.q ≠ QS.halt := by rw [hq]; exact nofun
    have hH : HeadOK M B c.head :=
      HeadOK_of_Rep M hr (fun k => by have := hB k; omega) hn
    have hsy : c.tape (idx M k) (c.head (idx M k)) = ((S k).head?).map (fun a => ⟨k, a⟩) := by
      rw [(hr.1 k).2, (hr.1 k).1]; exact tapeRep_at M k _ _
    have hBk := hB k
    simp only [cost] at hBk
    cases hL : S k with
    | nil =>
      rw [hL] at hsy hBk
      simp only [List.head?_nil, Option.map_none] at hsy
      have hd : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) =
          op0 M (.run ⟨q, hq'⟩ (f v none) false) false (fun i => c.tape i (c.head i)) := by
        rw [hq]; simp only [delta, hsy, if_true, decS]
        rw [mkQ_of_mem M hq']
      obtain ⟨ht, h1, h2, h3, h4⟩ := noop_step hne (by exact nofun) hH hd
      have hr1 : Rep M N S (Fn M ω c) := Rep_same M hr h2 h3
      have hS' : Function.update S k [] = S := by
        funext k'
        by_cases h : k' = k
        · subst h; simp [hL]
        · rw [Function.update_of_ne h]
      obtain ⟨n', hn', ht', h1', h2', h3'⟩ := ih hq' (f v none) S (Fn M ω c) h1 hr1
        (fun k' => by have := hB k'; simp only [cost] at this; omega)
      refine chain (P := Post M N (.pop k f q) v S c) ht (m := cost M q) (by simp [cost])
        ⟨n', hn', ht', ?_, ?_, ?_⟩
      · simpa [TM2.stepAux, hL, hS'] using h1'
      · rw [h2', h4]; simp
      · simpa [TM2.stepAux, hL, hS'] using h3'
    | cons a L =>
      rw [hL] at hsy hBk
      simp only [List.length_cons] at hBk
      simp only [List.head?_cons, Option.map_some] at hsy
      have hd : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) =
          op1 M (.run ⟨q, hq'⟩ (f v (some a)) false) (idx M k) none .right false
            (fun i => c.tape i (c.head i)) := by
        rw [hq]; simp only [delta, hsy]
        simp only [reduceCtorEq, if_false, decS_some]
        rw [mkQ_of_mem M hq']
      have hx : |c.head (idx M k) + Move.right.delta| ≤ B := by
        rw [(hr.1 k).1, hL]; simp only [Move.delta, List.length_cons]
        have : (-(((L.length + 1 : ℕ)) : ℤ) + 1) = -(L.length : ℤ) := by push_cast; ring
        rw [this, abs_neg]; exact_mod_cast (by omega : L.length ≤ B)
      obtain ⟨ht, h1, h2, h3, h4⟩ := op1_step (idx_ne_inI M k) hne (by exact nofun) hH hx hd
      have hr1 : Rep M N (Function.update S k L) (Fn M ω c) := by
        refine Rep_update M hr k L ?_ ?_
        · rw [h2, (hr.1 k).2, (hr.1 k).1, hL]
          have e : (-(((a :: L).length : ℕ) : ℤ)) + 1 = -(L.length : ℤ) := by
            simp only [List.length_cons]; push_cast; ring
          rw [tapeRep_pop, ← e]
        · rw [h3, (hr.1 k).1, hL]
          simp only [Move.delta, List.length_cons]; push_cast; ring_nf
      obtain ⟨n', hn', ht', h1', h2', h3'⟩ := ih hq' (f v (some a)) (Function.update S k L)
        (Fn M ω c) h1 hr1 (fun k' => by
          by_cases h : k' = k
          · subst h; simp; omega
          · rw [Function.update_of_ne h]; have := hB k'; simp only [cost] at this; omega)
      refine chain (P := Post M N (.pop k f q) v S c) ht (m := cost M q) (by simp [cost])
        ⟨n', hn', ht', ?_, ?_, ?_⟩
      · simpa [TM2.stepAux, hL] using h1'
      · rw [h2', h4]; simp
      · simpa [TM2.stepAux, hL] using h3'
  | push k f q ih =>
    intro hs v S c hq hr hB
    have hq' : q ∈ stmtSet M := sub_mem M hs (by
      simp only [TM2.stmts₁]; exact Finset.mem_insert_of_mem TM2.stmts₁_self)
    have hne : c.q ≠ QS.halt := by rw [hq]; exact nofun
    have hH : HeadOK M B c.head :=
      HeadOK_of_Rep M hr (fun k => by have := hB k; omega) hn
    have hBk := hB k
    simp only [cost] at hBk
    have hd1 : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) =
        op1 M (.run ⟨.push k f q, hs⟩ v true) (idx M k) (c.tape (idx M k) (c.head (idx M k)))
          .left false (fun i => c.tape i (c.head i)) := by
      rw [hq]; simp only [delta]
    have hx1 : |c.head (idx M k) + Move.left.delta| ≤ B := by
      rw [(hr.1 k).1]; simp only [Move.delta]
      have : (-((S k).length : ℤ)) + -1 = -(((S k).length + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, abs_neg]; exact_mod_cast (by omega : (S k).length + 1 ≤ B)
    obtain ⟨ht1, g1, g2, g3, g4⟩ := op1_step (idx_ne_inI M k) hne (by exact nofun) hH hx1 hd1
    have hH1 : HeadOK M B (Fn M ω c).head := by rw [g3]; exact HeadOK_update M hH _ hx1
    have hne1 : (Fn M ω c).q ≠ QS.halt := by rw [g1]; exact nofun
    have hd2 : delta M (Fn M ω c).q (fun i => (Fn M ω c).tape i ((Fn M ω c).head i))
        (ω (Fn M ω c).coin) =
        op1 M (.run ⟨q, hq'⟩ v false) (idx M k) (some ⟨k, f v⟩) .stay false
          (fun i => (Fn M ω c).tape i ((Fn M ω c).head i)) := by
      rw [g1]; simp only [delta]; rw [mkQ_of_mem M hq']
    have hx2 : |(Fn M ω c).head (idx M k) + Move.stay.delta| ≤ B := by
      simp only [Move.delta, add_zero]; exact hH1 _
    obtain ⟨ht2, k1, k2, k3, k4⟩ :=
      op1_step (idx_ne_inI M k) hne1 (by exact nofun) hH1 hx2 hd2
    have hc1tape : (Fn M ω c).tape = c.tape := by
      rw [g2]; simp
    have hc1head : (Fn M ω c).head (idx M k) = -(((S k).length + 1 : ℕ) : ℤ) := by
      rw [g3, (hr.1 k).1]; simp only [Move.delta, Function.update_self]; push_cast; ring
    have hr2 : Rep M N (Function.update S k (f v :: S k)) (Fn M ω (Fn M ω c)) := by
      refine Rep_update M hr k (f v :: S k) ?_ ?_
      · rw [k2, hc1tape, hc1head, (hr.1 k).2]
        have e : (-(((f v :: S k).length : ℕ) : ℤ)) = -((S k).length : ℤ) - 1 := by
          simp only [List.length_cons]; push_cast; ring
        have e2 : -(((S k).length + 1 : ℕ) : ℤ) = -((S k).length : ℤ) - 1 := by push_cast; ring
        rw [e, e2, tapeRep_push]
      · rw [k3, g3]
        simp only [Move.delta, add_zero, Function.update_idem, Function.update_self]
        rw [(hr.1 k).1]; simp only [List.length_cons]; push_cast; ring_nf
    obtain ⟨n', hn', ht', h1', h2', h3'⟩ := ih hq' v (Function.update S k (f v :: S k))
      (Fn M ω (Fn M ω c)) k1 hr2 (fun k' => by
        by_cases h : k' = k
        · subst h; simp; omega
        · rw [Function.update_of_ne h]; have := hB k'; simp only [cost] at this; omega)
    refine chain (P := Post M N (.push k f q) v S c) ht1 (m := cost M q + 1) (by simp [cost]) ?_
    refine chain (P := Post M N (.push k f q) v S c) ht2 (m := cost M q) (by omega)
      ⟨n', hn', ht', ?_, ?_, ?_⟩
    · simpa [TM2.stepAux] using h1'
    · rw [h2', k4, g4]; simp
    · simpa [TM2.stepAux] using h3'
-- END run

-- BEGIN init

/-! ### The input-copying phase -/

/-- The input as a list of stack symbols, most significant first. -/
def inList (N : ℕ) : List (M.Γ M.kin) := (Nat.bits N).reverse.map M.inEnc

/-- The stacks after `j` symbols of the input have been pushed. -/
def initS (N : ℕ) (j : ℕ) : ∀ k, List (M.Γ k) :=
  Function.update (fun _ => []) M.kin ((inList M N).take j).reverse

theorem inList_length (N : ℕ) : (inList M N).length = (Nat.bits N).length := by
  simp [inList]

theorem initCfg_tape_in (N : ℕ) (j : ℕ) :
    ((toKTM M).initCfg N).tape (inI M) j = ((inList M N)[j]?).map (fun a => ⟨M.kin, a⟩) := by
  simp [KTM.initCfg, inList, List.getD_eq_getElem?_getD, Option.map_map, Function.comp_def]
  simp only [← List.map_reverse, List.getElem?_map]
  cases (Nat.bits N).reverse[j]? with
  | none => rfl
  | some a => simp

theorem Rep_update' {N : ℕ} {j : ℤ} {S : ∀ k, List (M.Γ k)} {c c' : KC M} (hr : RepJ M N j S c)
    (k : M.K) (L : List (M.Γ k)) (j' : ℤ)
    (ht : c'.tape = Function.update c.tape (idx M k) (tapeRep M k L (-(L.length : ℤ))))
    (hh : ∀ i, i ≠ inI M → c'.head i = Function.update c.head (idx M k) (-(L.length : ℤ)) i)
    (hin : c'.head (inI M) = j') :
    RepJ M N j' (Function.update S k L) c' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  refine ⟨fun k' => ?_, ?_, ?_, hin, ?_⟩
  · by_cases hk : k' = k
    · subst hk
      simp [ht, hh _ (idx_ne_inI M k')]
    · have hne : idx M k' ≠ idx M k := fun h => hk (idx_inj M h)
      simp only [Function.update_of_ne hk, ht, hh _ (idx_ne_inI M k'), Function.update_of_ne hne]
      exact h1 k'
  · simp [hh _ (inI_ne_outI M).symm, Function.update_of_ne (idx_ne_outI M k).symm, h2]
  · simp [ht, Function.update_of_ne (idx_ne_outI M k).symm, h3]
  · simp [ht, Function.update_of_ne (idx_ne_inI M k).symm, h5]

/-- The step in phase `init true`. -/
theorem Fn_init_true {ω : ℕ → Bool} {c : KC M} (hq : c.q = .init true) :
    (Fn M ω c).q = .init false ∧
    (Fn M ω c).tape = Function.update c.tape (idx M M.kin)
      (Function.update (c.tape (idx M M.kin)) (c.head (idx M M.kin))
          (c.tape (inI M) (c.head (inI M)))) ∧
    (Fn M ω c).head = Function.update c.head (inI M) (c.head (inI M) + 1) ∧
    (Fn M ω c).coin = c.coin := by
  have hne : c.q ≠ QS.halt := by rw [hq]; exact nofun
  have hd : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) =
      (.init false, Function.update (fun i => c.tape i (c.head i)) (idx M M.kin)
        (c.tape (inI M) (c.head (inI M))),
        fun j => if j = inI M then .right else .stay, false) := by
    rw [hq]; simp only [delta]
  obtain ⟨h1, h2, h3, h4⟩ := Fn_fields hne hd
  refine ⟨h1, funext fun i => ?_, funext fun i => ?_, by simpa using h4⟩
  · rw [h2]
    by_cases hi : i = inI M
    · subst hi; simp [Function.update_of_ne (idx_ne_inI M M.kin).symm]
    · by_cases hk : i = idx M M.kin
      · subst hk; simp [hi]
      · simp [hi, hk]
  · rw [h3]
    by_cases hi : i = inI M
    · subst hi; simp [Move.delta]
    · simp [hi, Move.delta]

/-- Invariant during the input-copying phase. -/
def InitInv (N : ℕ) (j : ℕ) (c : KC M) : Prop :=
  c.q = .init false ∧ c.coin = 0 ∧ RepJ M N (j : ℤ) (initS M N j) c

/-- Postcondition of the input-copying phase. -/
def InitDone (N : ℕ) (c : KC M) : Prop :=
  c.q = .fetch (some (default : M.Λ)) (default : M.σ) ∧ c.coin = 0 ∧
    Rep M N (M.initCfg N).stk c

theorem initS_len_kin (N : ℕ) {j : ℕ} (hj : j ≤ (Nat.bits N).length) :
    (initS M N j M.kin).length = j := by
  simp [initS, inList_length]; omega

theorem initS_len_le (N : ℕ) {j : ℕ} (hj : j ≤ (Nat.bits N).length) (k : M.K) :
    (initS M N j k).length ≤ j := by
  by_cases h : k = M.kin
  · subst h; rw [initS_len_kin M N hj]
  · simp [initS, Function.update_of_ne h]

theorem initS_succ (N : ℕ) {j : ℕ} (hj : j < (Nat.bits N).length) :
    initS M N (j + 1) M.kin =
      (inList M N)[j]'(by rw [inList_length]; exact hj) :: initS M N j M.kin := by
  have hj' : j < (inList M N).length := by rw [inList_length]; exact hj
  have h := List.getElem?_eq_getElem hj'
  simp only [initS, Function.update_self]
  rw [List.take_succ, h]
  simp

theorem initS_update (N : ℕ) (j : ℕ) :
    Function.update (initS M N j) M.kin (initS M N (j + 1) M.kin) = initS M N (j + 1) := by
  simp [initS, Function.update_idem]

theorem initS_full (N : ℕ) : initS M N (Nat.bits N).length = (M.initCfg N).stk := by
  have : (inList M N).take (Nat.bits N).length = inList M N := by
    apply List.take_of_length_le; rw [inList_length]
  unfold initS
  rw [this]
  show Function.update (fun _ => []) M.kin ((inList M N).reverse) =
    Function.update (fun _ => []) M.kin ((Nat.bits N).map M.inEnc)
  congr 1
  simp only [inList]
  rw [List.map_reverse, List.reverse_reverse]

theorem init_final (N : ℕ) (ω : ℕ → Bool) (B : ℕ) (hn : (Nat.bits N).length ≤ B) (c : KC M)
    (hc : InitInv M N (Nat.bits N).length c) :
    Tr M ω B c 1 ∧ InitDone M N (Fn M ω c) := by
  obtain ⟨hq, hco, hr⟩ := hc
  have hne : c.q ≠ QS.halt := by rw [hq]; exact nofun
  have hH : HeadOK M B c.head := HeadOK_of_RepJ M hr
    (fun k => (initS_len_le M N le_rfl k).trans hn) (by simpa using hn)
  have hread : c.tape (inI M) (c.head (inI M)) = none := by
    rw [hr.2.2.2.1, hr.2.2.2.2]
    have := initCfg_tape_in M N (Nat.bits N).length
    simp only [Nat.cast_id] at this ⊢
    rw [this, List.getElem?_eq_none (by rw [inList_length])]; rfl
  have hd : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) =
      op0 M (.fetch (some (default : M.Λ)) (default : M.σ)) false
        (fun i => c.tape i (c.head i)) := by
    rw [hq]; simp only [delta, hread]; simp
  obtain ⟨ht, h1, h2, h3, h4⟩ := noop_step hne (by exact nofun) hH hd
  refine ⟨ht, h1, by simpa [hco] using h4, ?_⟩
  have := Rep_same M hr h2 h3
  rwa [initS_full] at this

theorem init_two (N : ℕ) (ω : ℕ → Bool) (B : ℕ) (hn : (Nat.bits N).length ≤ B) (j : ℕ)
    (hj : j < (Nat.bits N).length) (c : KC M) (hc : InitInv M N j c) :
    Tr M ω B c 1 ∧ Tr M ω B (Fn M ω c) 1 ∧ InitInv M N (j + 1) (Fn M ω (Fn M ω c)) := by
  obtain ⟨hq, hco, hr⟩ := hc
  have hne : c.q ≠ QS.halt := by rw [hq]; exact nofun
  have hH : HeadOK M B c.head := HeadOK_of_RepJ M hr
    (fun k => (initS_len_le M N hj.le k).trans (by omega)) (by simp; omega)
  have hlen : (initS M N j M.kin).length = j := initS_len_kin M N hj.le
  have hread : c.tape (inI M) (c.head (inI M)) =
      some ⟨M.kin, (inList M N)[j]'(by rw [inList_length]; exact hj)⟩ := by
    have hj' : j < (inList M N).length := by rw [inList_length]; exact hj
    rw [hr.2.2.2.1, hr.2.2.2.2, initCfg_tape_in, List.getElem?_eq_getElem hj']
    rfl
  have hd1 : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) =
      op1 M (.init true) (idx M M.kin) (c.tape (idx M M.kin) (c.head (idx M M.kin))) .left false
        (fun i => c.tape i (c.head i)) := by
    rw [hq]; simp only [delta, hread]; simp
  have hx1 : |c.head (idx M M.kin) + Move.left.delta| ≤ B := by
    rw [(hr.1 M.kin).1, hlen]; simp only [Move.delta]
    have : (-(j : ℤ)) + -1 = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, abs_neg]; exact_mod_cast (by omega : j + 1 ≤ B)
  obtain ⟨ht1, g1, g2, g3, g4⟩ := op1_step (idx_ne_inI M M.kin) hne (by exact nofun) hH hx1 hd1
  have hH1 : HeadOK M B (Fn M ω c).head := by rw [g3]; exact HeadOK_update M hH _ hx1
  have hc1tape : (Fn M ω c).tape = c.tape := by rw [g2]; simp
  have hc1in : (Fn M ω c).head (inI M) = c.head (inI M) := by
    rw [g3]; exact Function.update_of_ne (idx_ne_inI M M.kin).symm _ _
  obtain ⟨k1, k2, k3, k4⟩ := Fn_init_true M (ω := ω) (c := Fn M ω c) g1
  have hx2 : |(Fn M ω c).head (inI M) + 1| ≤ B := by
    rw [hc1in, hr.2.2.2.1]
    have : ((j : ℤ)) + 1 = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this]; simp only [Int.abs_natCast]; omega
  have hH2 : HeadOK M B (Fn M ω (Fn M ω c)).head := by
    rw [k3]; exact HeadOK_update M hH1 _ hx2
  refine ⟨ht1, Tr_one M (by rw [g1]; exact nofun) hH1 (by rw [k1]; exact nofun) hH2, ?_, ?_, ?_⟩
  · exact k1
  · rw [k4, g4]; simpa using hco
  · have hS := initS_succ M N hj
    have hr' := Rep_update' M hr (c' := Fn M ω (Fn M ω c)) M.kin (initS M N (j + 1) M.kin)
        ((j + 1 : ℕ) : ℤ) ?_ ?_ ?_
    · rwa [initS_update] at hr'
    · have hh1 : (Fn M ω c).head (idx M M.kin) = -(j : ℤ) - 1 := by
        rw [g3, Function.update_self, (hr.1 M.kin).1, hlen]; simp [Move.delta]; ring
      have hj' : j < (inList M N).length := by rw [inList_length]; exact hj
      have hlen' : (-((((inList M N)[j] :: initS M N j M.kin).length : ℕ) : ℤ)) = -(j : ℤ) - 1 := by
        simp [hlen]; ring
      rw [k2, hc1tape, hc1in, hread, hh1, hS, hlen', (hr.1 M.kin).2, hlen]
      congr 1
      exact (tapeRep_push M M.kin _ _ (-(j : ℤ))).symm
    · intro i hi
      have : c.head (idx M M.kin) + Move.left.delta =
          -(((initS M N (j + 1) M.kin).length : ℕ) : ℤ) := by
        rw [(hr.1 M.kin).1, hS]; simp [Move.delta, hlen]; ring
      rw [k3, Function.update_of_ne hi, g3, this]
    · rw [k3]; simp [hc1in, hr.2.2.2.1]

theorem init_loop (N : ℕ) (ω : ℕ → Bool) (B : ℕ) (hn : (Nat.bits N).length ≤ B) :
    ∀ (m j : ℕ) (c : KC M), j + m = (Nat.bits N).length → InitInv M N j c →
      ∃ n ≤ 2 * m + 1, Tr M ω B c n ∧ InitDone M N ((Fn M ω)^[n] c) := by
  intro m
  induction m with
  | zero =>
    intro j c hj hc
    have : j = (Nat.bits N).length := by omega
    subst this
    obtain ⟨h1, h2⟩ := init_final M N ω B hn c hc
    exact ⟨1, by omega, h1, by simpa using h2⟩
  | succ m ih =>
    intro j c hj hc
    obtain ⟨h1, h2, h3⟩ := init_two M N ω B hn j (by omega) c hc
    obtain ⟨n, hn', ht, hd⟩ := ih (j + 1) _ (by omega) h3
    refine chain (P := InitDone M N) h1 (m := 2 * m + 2) (by omega) ?_
    refine chain (P := InitDone M N) h2 (m := 2 * m + 1) (by omega) ⟨n, hn', ht, hd⟩

theorem init_phase (N : ℕ) (ω : ℕ → Bool) (B : ℕ) (hn : (Nat.bits N).length ≤ B) :
    ∃ n ≤ 2 * (Nat.bits N).length + 1, Tr M ω B ((toKTM M).initCfg N) n ∧
      InitDone M N ((Fn M ω)^[n] ((toKTM M).initCfg N)) := by
  refine init_loop M N ω B hn _ 0 _ (by omega) ?_
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, rfl⟩
  · intro k
    have : initS M N 0 k = [] := by
      by_cases h : k = M.kin
      · subst h; simp [initS]
      · simp [initS, Function.update_of_ne h]
    rw [this]
    refine ⟨rfl, ?_⟩
    funext p
    rw [tapeRep_nil]
    simp [KTM.initCfg, idx_ne_inI M k]
    rfl
  · rfl
  · funext p
    simp [KTM.initCfg, (inI_ne_outI M).symm]
    rfl
  · rfl
-- END init

-- BEGIN copy

/-! ### The output-copying phase -/

theorem tapeRep_snoc (k : M.K) (P : List (M.Γ k)) (a : M.Γ k) :
    Function.update (tapeRep M k P 0) (P.length : ℤ) (some ⟨k, a⟩) = tapeRep M k (P ++ [a]) 0 := by
  funext x
  by_cases hx : x = (P.length : ℤ)
  · subst hx; simp [tapeRep]
  · rw [Function.update_of_ne hx]
    unfold tapeRep
    by_cases h0 : 0 ≤ x
    · simp only [h0, if_true, sub_zero]
      have : x.toNat ≠ P.length := by omega
      rcases lt_or_gt_of_ne this with h | h
      · rw [List.getElem?_append_left h]
      · rw [List.getElem?_append_right h.le,
          List.getElem?_eq_none (show [a].length ≤ x.toNat - P.length by simp; omega),
          List.getElem?_eq_none (show P.length ≤ x.toNat by omega)]
    · simp [h0]

theorem outDecS_some (k : M.K) (hk : k = M.kout) (a : M.Γ k) :
    outDecS M (some ⟨k, a⟩) = some (M.outDec (hk ▸ a)) := by
  simp [outDecS, hk]

theorem outDecS_kout (a : M.Γ M.kout) : outDecS M (some ⟨M.kout, a⟩) = some (M.outDec a) := by
  simp [outDecS]

/-- Invariant during the output-copying loop (`j` symbols copied). -/
def CopyInv (N : ℕ) (S : ∀ k, List (M.Γ k)) (j : ℕ) (c : KC M) : Prop :=
  c.q = .copy ∧
  (∀ k, c.tape (idx M k) = tapeRep M k (S k) (-((S k).length : ℤ))) ∧
  (∀ k, k ≠ M.kout → c.head (idx M k) = -((S k).length : ℤ)) ∧
  c.head (idx M M.kout) = -((S M.kout).length : ℤ) + j ∧
  c.head (outI M) = j ∧ c.tape (outI M) = tapeRep M M.kout ((S M.kout).take j) 0 ∧
  c.head (inI M) = ((Nat.bits N).length : ℤ) ∧
  c.tape (inI M) = ((toKTM M).initCfg N).tape (inI M)

theorem HeadOK_copy {N : ℕ} {S : ∀ k, List (M.Γ k)} {j : ℕ} {c : KC M} {B : ℕ}
    (hc : CopyInv M N S j c) (hj : j ≤ (S M.kout).length) (hS : ∀ k, (S k).length ≤ B)
    (hn : (Nat.bits N).length ≤ B) : HeadOK M B c.head := by
  obtain ⟨hq, ht, hh, hk, ho, _, hi, _⟩ := hc
  intro i
  rcases fin_cases' M i with ⟨k, rfl⟩ | rfl | rfl
  · by_cases h : k = M.kout
    · subst h
      rw [hk, abs_le]
      have := hS M.kout
      constructor <;> omega
    · rw [hh k h, abs_neg]; exact_mod_cast hS k
  · rw [hi]; exact_mod_cast hn
  · rw [ho]; have := hS M.kout; simp only [Int.abs_natCast]; omega

theorem copy_step (N : ℕ) (ω : ℕ → Bool) (B : ℕ) (S : ∀ k, List (M.Γ k))
    (hS : ∀ k, (S k).length ≤ B) (hn : (Nat.bits N).length ≤ B) (j : ℕ)
    (hj : j < (S M.kout).length) (c : KC M) (hc : CopyInv M N S j c) :
    Tr M ω B c 1 ∧ CopyInv M N S (j + 1) (Fn M ω c) := by
  have hc' := hc
  obtain ⟨hq, ht, hh, hk, ho, hot, hi, hit⟩ := hc
  have hne : c.q ≠ QS.halt := by rw [hq]; exact nofun
  have hH : HeadOK M B c.head := HeadOK_copy M hc' hj.le hS hn
  have hsy : c.tape (idx M M.kout) (c.head (idx M M.kout)) =
      some ⟨M.kout, (S M.kout)[j]⟩ := by
    rw [ht, hk]
    unfold tapeRep
    rw [if_pos (by omega)]
    have e : (-((S M.kout).length : ℤ) + j - -((S M.kout).length : ℤ)) = (j : ℤ) := by ring
    rw [e, Int.toNat_natCast, List.getElem?_eq_getElem hj]; rfl
  have hnn : c.tape (idx M M.kout) (c.head (idx M M.kout)) ≠ none := by rw [hsy]; exact nofun
  have hd : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) =
      (.copy, Function.update (fun i => c.tape i (c.head i)) (outI M)
        (c.tape (idx M M.kout) (c.head (idx M M.kout))),
        fun i => if i = idx M M.kout ∨ i = outI M then .right else .stay, false) := by
    rw [hq]; simp only [delta]; rw [if_neg hnn]
  obtain ⟨h1, h2, h3, h4⟩ := Fn_fields hne hd
  have hh3 : ∀ i, (Fn M ω c).head i = c.head i +
      (if i = idx M M.kout ∨ i = outI M then (1 : ℤ) else 0) := by
    intro i; rw [h3]; split_ifs <;> simp [Move.delta]
  have hw : ∀ i, i ≠ outI M → Function.update (fun i => c.tape i (c.head i)) (outI M)
      (c.tape (idx M M.kout) (c.head (idx M M.kout))) i = c.tape i (c.head i) :=
    fun i hi => Function.update_of_ne hi _ _
  have hwo : Function.update (fun i => c.tape i (c.head i)) (outI M)
      (c.tape (idx M M.kout) (c.head (idx M M.kout))) (outI M) =
      some ⟨M.kout, (S M.kout)[j]⟩ := by rw [Function.update_self, hsy]
  have hci : CopyInv M N S (j + 1) (Fn M ω c) := by
    refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      have := h2 (idx M k)
      rw [if_neg (idx_ne_inI M k), hw _ (idx_ne_outI M k), Function.update_eq_self] at this
      rw [this]; exact ht k
    · intro k hk'
      rw [hh3, hh k hk', if_neg (not_or.mpr ⟨fun h => hk' (idx_inj M h), idx_ne_outI M k⟩),
          add_zero]
    · rw [hh3, if_pos (Or.inl rfl), hk]; push_cast; ring
    · rw [hh3, if_pos (Or.inr rfl), ho]; push_cast; ring
    · have := h2 (outI M)
      rw [if_neg (inI_ne_outI M).symm, hwo] at this
      have hl : (List.take j (S M.kout)).length = j := by simp; omega
      have hsn := tapeRep_snoc M M.kout (List.take j (S M.kout)) (S M.kout)[j]
      rw [hl] at hsn
      rw [this, ho, hot, hsn]
      congr 1
      rw [List.take_succ, List.getElem?_eq_getElem hj]; simp
    · rw [hh3, if_neg (not_or.mpr ⟨(idx_ne_inI M _).symm, inI_ne_outI M⟩),
        hi, add_zero]
    · have := h2 (inI M)
      rw [if_pos rfl] at this
      rw [this, hit]
  exact ⟨Tr_one M hne hH (by rw [h1]; exact nofun) (HeadOK_copy M hci (by omega) hS hn), hci⟩

theorem copy_final (N : ℕ) (ω : ℕ → Bool) (B : ℕ) (S : ∀ k, List (M.Γ k))
    (hS : ∀ k, (S k).length ≤ B) (hn : (Nat.bits N).length ≤ B) (c : KC M)
    (hc : CopyInv M N S (S M.kout).length c) :
    c.q ≠ QS.halt ∧ HeadOK M B c.head ∧ (Fn M ω c).q = QS.halt ∧ HeadOK M B (Fn M ω c).head ∧
      (Fn M ω c).tape (outI M) = tapeRep M M.kout (S M.kout) 0 := by
  have hc' := hc
  obtain ⟨hq, ht, hh, hk, ho, hot, hi, hit⟩ := hc
  have hne : c.q ≠ QS.halt := by rw [hq]; exact nofun
  have hH : HeadOK M B c.head := HeadOK_copy M hc' le_rfl hS hn
  have hsy : c.tape (idx M M.kout) (c.head (idx M M.kout)) = none := by
    rw [ht, hk]
    unfold tapeRep
    rw [if_pos (by omega)]
    have e : (-((S M.kout).length : ℤ) + (S M.kout).length - -((S M.kout).length : ℤ)) =
        ((S M.kout).length : ℤ) := by ring
    rw [e, Int.toNat_natCast, List.getElem?_eq_none le_rfl]; rfl
  have hd : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) =
      op0 M .halt false (fun i => c.tape i (c.head i)) := by
    rw [hq]; simp only [delta, hsy]; simp
  obtain ⟨h1, h2, h3, h4⟩ := Fn_op0 hne hd
  refine ⟨hne, hH, h1, by rw [h3]; exact hH, ?_⟩
  rw [h2, hot, List.take_of_length_le le_rfl]

theorem copy_loop (N : ℕ) (ω : ℕ → Bool) (B : ℕ) (S : ∀ k, List (M.Γ k))
    (hS : ∀ k, (S k).length ≤ B) (hn : (Nat.bits N).length ≤ B) :
    ∀ (m j : ℕ) (c : KC M), j + m = (S M.kout).length → CopyInv M N S j c →
      ∃ n ≤ m, Tr M ω B c n ∧ CopyInv M N S (S M.kout).length ((Fn M ω)^[n] c) := by
  intro m
  induction m with
  | zero =>
    intro j c hj hc
    have : j = (S M.kout).length := by omega
    subst this
    obtain ⟨h1, h2, -⟩ := copy_final M N ω B S hS hn c hc
    exact ⟨0, le_rfl, Tr_zero M h1 h2, hc⟩
  | succ m ih =>
    intro j c hj hc
    obtain ⟨h1, h2⟩ := copy_step M N ω B S hS hn j (by omega) c hc
    obtain ⟨n, hn', ht, hd⟩ := ih (j + 1) _ (by omega) h2
    exact chain (P := CopyInv M N S (S M.kout).length) h1 (m := m) (by omega) ⟨n, hn', ht, hd⟩
-- END copy

-- BEGIN claim

/-! ### The simulation of all steps -/

/-- Bound on the cost of one program statement. -/
noncomputable def Dmax : ℕ := Finset.univ.sup fun l => cost M (M.prog l)

theorem cost_le_Dmax (l : M.Λ) : cost M (M.prog l) ≤ Dmax M :=
  Finset.le_sup (f := fun l => cost M (M.prog l)) (Finset.mem_univ l)

theorem prog_mem (l : M.Λ) : M.prog l ∈ stmtSet M := by
  simp only [stmtSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨l, TM2.stmts₁_self⟩

theorem cfg_succ_some (N : ℕ) (ω : ℕ → Bool) (t : ℕ) {l : M.Λ}
    (hl : (M.cfg N ω t).l = some l) :
    M.cfg N ω (t + 1) =
      TM2.stepAux (M.prog l) (M.setCoin (M.cfg N ω t).var (ω t)) (M.cfg N ω t).stk := by
  have : M.cfg N ω (t + 1) =
      (TM2.step M.prog { M.cfg N ω t with var := M.setCoin (M.cfg N ω t).var (ω t) }).getD
        (M.cfg N ω t) := rfl
  rw [this]
  generalize M.cfg N ω t = c at hl ⊢
  obtain ⟨l', v, S⟩ := c
  simp only at hl
  subst hl
  rfl

theorem cfg_succ_none (N : ℕ) (ω : ℕ → Bool) (t : ℕ) (hl : (M.cfg N ω t).l = none) :
    M.cfg N ω (t + 1) = M.cfg N ω t := by
  have : M.cfg N ω (t + 1) =
      (TM2.step M.prog { M.cfg N ω t with var := M.setCoin (M.cfg N ω t).var (ω t) }).getD
        (M.cfg N ω t) := rfl
  rw [this]
  generalize M.cfg N ω t = c at hl ⊢
  obtain ⟨l', v, S⟩ := c
  simp only at hl
  subst hl
  rfl

theorem len_cfg_le (N : ℕ) (ω : ℕ → Bool) (t : ℕ) (k : M.K) :
    ((M.cfg N ω t).stk k).length ≤ (Nat.bits N).length + Dmax M * t := by
  induction t with
  | zero =>
    show ((M.initCfg N).stk k).length ≤ _
    simp only [LVMachine.initCfg, TM2.init, mul_zero, add_zero]
    by_cases h : k = M.kin
    · subst h; simp
    · simp [Function.update_of_ne h]
  | succ t ih =>
    cases hl : (M.cfg N ω t).l with
    | none => rw [cfg_succ_none M N ω t hl]; nlinarith
    | some l =>
      rw [cfg_succ_some M N ω t hl]
      have := len_stepAux (M := M) (M.prog l) (M.setCoin (M.cfg N ω t).var (ω t))
          (M.cfg N ω t).stk k
      have h2 := cost_le_Dmax M l
      nlinarith

/-- The simulation claim: after `τ` transitions the simulating machine is about to simulate
step `t`. -/
theorem sim_claim (N : ℕ) (ω : ℕ → Bool) :
    ∀ (t B : ℕ), (Nat.bits N).length ≤ B →
      (∀ s ≤ t, ∀ k, ((M.cfg N ω s).stk k).length + Dmax M ≤ B) →
      (∀ s < t, (M.cfg N ω s).l ≠ none) →
      ∃ τ, t ≤ τ ∧ τ ≤ (2 * (Nat.bits N).length + 1) + (Dmax M + 1) * t ∧
        Tr M ω B ((toKTM M).initCfg N) τ ∧
        ((Fn M ω)^[τ] ((toKTM M).initCfg N)).q =
          .fetch (M.cfg N ω t).l (M.cfg N ω t).var ∧
        ((Fn M ω)^[τ] ((toKTM M).initCfg N)).coin = t ∧
        Rep M N (M.cfg N ω t).stk ((Fn M ω)^[τ] ((toKTM M).initCfg N)) := by
  intro t
  induction t with
  | zero =>
    intro B hn hB _
    obtain ⟨n, hn', ht, h1, h2, h3⟩ := init_phase M N ω B hn
    exact ⟨n, Nat.zero_le _, by omega, ht, h1, h2, h3⟩
  | succ t ih =>
    intro B hn hB hl
    obtain ⟨τ, h1, h2, h3, h4, h5, h6⟩ :=
      ih B hn (fun s hs => hB s (by omega)) (fun s hs => hl s (by omega))
    set c := (Fn M ω)^[τ] ((toKTM M).initCfg N) with hc
    obtain ⟨l, hlt⟩ : ∃ l, (M.cfg N ω t).l = some l := by
      cases h : (M.cfg N ω t).l with
      | none => exact absurd h (hl t (by omega))
      | some l => exact ⟨l, rfl⟩
    have hne : c.q ≠ QS.halt := (h3 τ le_rfl).1
    have hH : HeadOK M B c.head := (h3 τ le_rfl).2
    rw [hlt] at h4
    have hd : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) =
        op0 M (.run ⟨M.prog l, prog_mem M l⟩ (M.setCoin (M.cfg N ω t).var (ω t)) false) true
          (fun i => c.tape i (c.head i)) := by
      rw [h4]; simp only [delta]; rw [mkQ_of_mem M (prog_mem M l), h5]
    obtain ⟨ht, g1, g2, g3, g4⟩ := noop_step hne (by exact nofun) hH hd
    have hr1 : Rep M N (M.cfg N ω t).stk (Fn M ω c) := Rep_same M h6 g2 g3
    have hbound : ∀ k, ((M.cfg N ω t).stk k).length + cost M (M.prog l) ≤ B := fun k => by
      have := hB t (by omega) k; have := cost_le_Dmax M l; omega
    obtain ⟨n', hn', ht', hP1, hP2, hP3⟩ := run_stmt M N ω B hn (M.prog l) (prog_mem M l)
      (M.setCoin (M.cfg N ω t).var (ω t)) (M.cfg N ω t).stk (Fn M ω c) g1 hr1 hbound
    have hcfg := cfg_succ_some M N ω t hlt
    have hiter : (Fn M ω)^[τ + (1 + n')] ((toKTM M).initCfg N) = (Fn M ω)^[n'] (Fn M ω c) := by
      rw [show τ + (1 + n') = n' + 1 + τ by ring, Function.iterate_add_apply,
        Function.iterate_add_apply]
      rfl
    refine ⟨τ + (1 + n'), by omega, ?_, ?_, ?_, ?_, ?_⟩
    · have := cost_le_Dmax M l; nlinarith
    · exact Tr_add M h3 (Tr_add M ht (by simpa using ht'))
    · rw [hiter, hP1, hcfg]
    · rw [hiter, hP2, g4, h5]; simp
    · rw [hiter, hcfg]; exact hP3
-- END claim

-- BEGIN halt

/-- The halting run: when `M` first halts at `T`, `K` copies the output and halts at `τ*`. -/
theorem halt_claim (N : ℕ) (ω : ℕ → Bool) (T B : ℕ) (hn : (Nat.bits N).length ≤ B)
    (hB : ∀ s ≤ T, ∀ k, ((M.cfg N ω s).stk k).length + Dmax M ≤ B)
    (hl : ∀ s < T, (M.cfg N ω s).l ≠ none) (hT : (M.cfg N ω T).l = none) :
    ∃ τ', τ' ≤ (2 * (Nat.bits N).length + 1) + (Dmax M + 1) * T + 2 +
        ((M.cfg N ω T).stk M.kout).length ∧
      (∀ t < τ', ((Fn M ω)^[t] ((toKTM M).initCfg N)).q ≠ QS.halt ∧
        HeadOK M B ((Fn M ω)^[t] ((toKTM M).initCfg N)).head) ∧
      ((Fn M ω)^[τ'] ((toKTM M).initCfg N)).q = QS.halt ∧
      ((Fn M ω)^[τ'] ((toKTM M).initCfg N)).tape (outI M) =
        tapeRep M M.kout ((M.cfg N ω T).stk M.kout) 0 := by
  obtain ⟨τ, h1, h2, h3, h4, h5, h6⟩ := sim_claim M N ω T B hn hB hl
  set c := (Fn M ω)^[τ] ((toKTM M).initCfg N) with hc
  set S := (M.cfg N ω T).stk with hS
  have hSB : ∀ k, (S k).length ≤ B := fun k => by
    have := hB T le_rfl k
    show ((M.cfg N ω T).stk k).length ≤ B
    omega
  have hne : c.q ≠ QS.halt := (h3 τ le_rfl).1
  have hH : HeadOK M B c.head := (h3 τ le_rfl).2
  rw [hT] at h4
  have hd : delta M c.q (fun i => c.tape i (c.head i)) (ω c.coin) =
      op0 M .copy false (fun i => c.tape i (c.head i)) := by
    rw [h4]; simp only [delta]
  obtain ⟨ht, g1, g2, g3, g4⟩ := noop_step hne (by exact nofun) hH hd
  have hci : CopyInv M N S 0 (Fn M ω c) := by
    obtain ⟨r1, r2, r3, r4, r5⟩ := h6
    refine ⟨g1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k; rw [g2]; exact (r1 k).2
    · intro k _; rw [g3]; exact (r1 k).1
    · rw [g3, (r1 M.kout).1]; simp
    · rw [g3, r2]; simp
    · rw [g2, r3]; simp only [List.take_zero]; funext x; rw [tapeRep_nil]
    · rw [g3, r4]
    · rw [g2, r5]
  obtain ⟨n, hn', ht', hcn⟩ := copy_loop M N ω B S hSB hn (S M.kout).length 0 (Fn M ω c)
    (by omega) hci
  obtain ⟨f1, -, f2, -, f3⟩ := copy_final M N ω B S hSB hn _ hcn
  have hiter : (Fn M ω)^[τ + (1 + n) + 1] ((toKTM M).initCfg N) =
      Fn M ω ((Fn M ω)^[n] (Fn M ω c)) := by
    rw [show τ + (1 + n) + 1 = 1 + (n + 1 + τ) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_add_apply]
    rfl
  have hiter2 : (Fn M ω)^[τ + (1 + n)] ((toKTM M).initCfg N) = (Fn M ω)^[n] (Fn M ω c) := by
    rw [show τ + (1 + n) = n + 1 + τ by ring, Function.iterate_add_apply,
      Function.iterate_add_apply]
    rfl
  have hTr : Tr M ω B ((toKTM M).initCfg N) (τ + (1 + n)) :=
    Tr_add M h3 (Tr_add M ht (by simpa using ht'))
  refine ⟨τ + (1 + n) + 1, by omega, ?_, ?_, ?_⟩
  · intro t ht2
    exact hTr t (by omega)
  · rw [hiter]; exact f2
  · rw [hiter]; exact f3
-- END halt

-- BEGIN asm

/-! ### Assembly -/

theorem time_eq_top_iff {P : ℕ → Prop} :
    (⨅ (t : ℕ) (_ : P t), (t : ℕ∞)) = ⊤ ↔ ∀ t, ¬ P t := by
  simp only [iInf_eq_top]
  constructor
  · intro h t ht; exact absurd (h t ht) (ENat.coe_ne_top t)
  · intro h t ht; exact absurd ht (h t)

theorem time_eq {P : ℕ → Prop} {T : ℕ} (hT : P T) (hmin : ∀ s < T, ¬ P s) :
    (⨅ (t : ℕ) (_ : P t), (t : ℕ∞)) = T := by
  apply le_antisymm
  · exact iInf₂_le T hT
  · refine le_iInf₂ fun t ht => ?_
    have : T ≤ t := by
      by_contra h
      exact hmin t (by omega) ht
    exact_mod_cast this

theorem Kcfg_succ (N : ℕ) (ω : ℕ → Bool) (t : ℕ) :
    (toKTM M).cfg N ω (t + 1) = Fn M ω ((toKTM M).cfg N ω t) := by
  rw [cfg_eq_iter, cfg_eq_iter, Function.iterate_succ_apply']

theorem Kcfg_halt (N : ℕ) (ω : ℕ → Bool) {a : ℕ} (h : ((toKTM M).cfg N ω a).q = QS.halt)
    (j : ℕ) : (toKTM M).cfg N ω (a + j) = (toKTM M).cfg N ω a := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc, Kcfg_succ, ih]
    unfold Fn
    rw [if_pos h]

theorem space_le (N : ℕ) (ω : ℕ → Bool) (B : ℕ)
    (h : ∀ t : ℕ, (t : ℕ∞) < (toKTM M).time N ω →
      HeadOK M B ((toKTM M).cfg N ω t).head) :
    (toKTM M).space N ω ≤ ((Fintype.card M.K + 2) * (2 * B + 1) : ℕ) := by
  unfold KTM.space
  have hi : ∀ i : Fin (toKTM M).k,
      {p : ℤ | ∃ t : ℕ, (t : ℕ∞) < (toKTM M).time N ω ∧ ((toKTM M).cfg N ω t).head i = p}.encard
        ≤ ((2 * B + 1 : ℕ) : ℕ∞) := by
    intro i
    have hsub : {p : ℤ | ∃ t : ℕ, (t : ℕ∞) < (toKTM M).time N ω ∧
        ((toKTM M).cfg N ω t).head i = p} ⊆ ((Finset.Icc (-(B : ℤ)) B : Finset ℤ) : Set ℤ) := by
      rintro p ⟨t, ht, rfl⟩
      have := h t ht i
      rw [abs_le] at this
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact this
    refine (Set.encard_le_encard hsub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    simp only [Int.card_Icc]
    have : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
    rw [this]
  calc _ ≤ ∑ _i : Fin (toKTM M).k, ((2 * B + 1 : ℕ) : ℕ∞) := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rfl
-- END asm

-- BEGIN asm2

/-- The constant of the simulation. -/
noncomputable def Cc : ℕ := (Fintype.card M.K + 2) * (2 * Dmax M + 3)

theorem Cc_pos : 0 < Cc M := by
  unfold Cc; positivity

theorem len_le_cfgSpace (c : TM2.Cfg M.Γ M.Λ M.σ) (k : M.K) :
    (c.stk k).length ≤ M.cfgSpace c :=
  Finset.single_le_sum (f := fun k => (c.stk k).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)

theorem Ktime_of_claim (N : ℕ) (ω : ℕ → Bool) {B τ' : ℕ}
    (hnh : ∀ t < τ', ((Fn M ω)^[t] ((toKTM M).initCfg N)).q ≠ QS.halt ∧
        HeadOK M B ((Fn M ω)^[t] ((toKTM M).initCfg N)).head)
    (hq : ((Fn M ω)^[τ'] ((toKTM M).initCfg N)).q = QS.halt) :
    (toKTM M).time N ω = τ' := by
  unfold KTM.time
  refine time_eq (P := fun t => (toKTM M).Halted ((toKTM M).cfg N ω t)) ?_ ?_
  · show ((toKTM M).cfg N ω τ').q = QS.halt
    rw [cfg_eq_iter]; exact hq
  · intro s hs h
    apply (hnh s hs).1
    have : ((toKTM M).cfg N ω s).q = QS.halt := h
    rwa [cfg_eq_iter] at this

theorem space_final (N : ℕ) (ω : ℕ → Bool) (S : ℕ)
    (h : ∀ t : ℕ, (t : ℕ∞) < (toKTM M).time N ω →
      HeadOK M (S + Dmax M) ((toKTM M).cfg N ω t).head) :
    (toKTM M).space N ω ≤ (Cc M : ℕ∞) * ((S : ℕ∞) + 1) := by
  refine (space_le M N ω (S + Dmax M) h).trans ?_
  have : (Fintype.card M.K + 2) * (2 * (S + Dmax M) + 1) ≤ Cc M * (S + 1) := by
    unfold Cc
    have h1 : 2 * (S + Dmax M) + 1 ≤ (2 * Dmax M + 3) * (S + 1) := by nlinarith
    calc _ ≤ (Fintype.card M.K + 2) * ((2 * Dmax M + 3) * (S + 1)) :=
          Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  exact_mod_cast this

theorem main_halt (N : ℕ) (ω : ℕ → Bool) (T : ℕ) (hT : (M.cfg N ω T).l = none)
    (hmin : ∀ s < T, (M.cfg N ω s).l ≠ none) :
    ((toKTM M).time N ω = ⊤ ↔ M.time N ω = ⊤) ∧
    (∀ t, (toKTM M).Halted ((toKTM M).cfg N ω t) →
      ∃ s, M.Halted (M.cfg N ω s) ∧
        (toKTM M).Outputs ((toKTM M).cfg N ω t) (M.output (M.cfg N ω s))) ∧
    (toKTM M).time N ω ≤ (Cc M : ℕ∞) * (M.time N ω + (Nat.size N : ℕ∞) + 1) ∧
    (toKTM M).space N ω ≤ (Cc M : ℕ∞) * (M.space N ω + 1) := by
  have hMtime : M.time N ω = T := by
    unfold LVMachine.time
    exact time_eq (P := fun t => M.Halted (M.cfg N ω t)) hT (fun s hs h => hmin s hs h)
  have hn0 : (Nat.bits N).length = Nat.size N := Nat.size_eq_bits_len N ▸ rfl
  -- a first claim, with a generous bound
  have hB0 : ∀ s ≤ T, ∀ k, ((M.cfg N ω s).stk k).length + Dmax M ≤
      (Nat.bits N).length + Dmax M * T + Dmax M := by
    intro s hs k
    have := len_cfg_le M N ω s k
    have : Dmax M * s ≤ Dmax M * T := Nat.mul_le_mul_left _ hs
    omega
  obtain ⟨τ', hτ, hnh, hq, htape⟩ := halt_claim M N ω T _ (by omega) hB0 hmin hT
  have hKt := Ktime_of_claim M N ω hnh hq
  have hKhalt : ((toKTM M).cfg N ω τ').q = QS.halt := by rw [cfg_eq_iter]; exact hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hKt, hMtime]; simp
  · intro t ht
    have hge : τ' ≤ t := by
      by_contra hlt
      apply (hnh t (by omega)).1
      have : ((toKTM M).cfg N ω t).q = QS.halt := ht
      rwa [cfg_eq_iter] at this
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
    refine ⟨T, hT, ?_⟩
    rw [Kcfg_halt M N ω hKhalt j]
    intro j' hj'
    have hgoal : ((toKTM M).cfg N ω τ').tape (outI M) = tapeRep M M.kout
        ((M.cfg N ω T).stk M.kout) 0 := by rw [cfg_eq_iter]; exact htape
    show outDecS M (((toKTM M).cfg N ω τ').tape (outI M) (j' : ℤ)) = _
    rw [hgoal]
    unfold tapeRep
    simp only [Nat.cast_nonneg, if_true, sub_zero, Int.toNat_natCast, LVMachine.output,
      List.getElem?_map]
    cases ((M.cfg N ω T).stk M.kout)[j']? with
    | none => rfl
    | some a => simp [outDecS_kout]
  · rw [hKt, hMtime, ← hn0]
    have hL := len_cfg_le M N ω T M.kout
    have key : τ' ≤ Cc M * (T + (Nat.bits N).length + 1) := by
      have hC : 2 * Dmax M + 3 ≤ Cc M := by
        unfold Cc
        have : 2 ≤ Fintype.card M.K + 2 := by omega
        nlinarith
      have : τ' ≤ (2 * Dmax M + 3) * (T + (Nat.bits N).length + 1) := by nlinarith
      exact this.trans (Nat.mul_le_mul_right _ hC)
    exact_mod_cast key
  · by_cases hS : M.space N ω = ⊤
    · rw [hS, top_add, ENat.mul_top (by exact_mod_cast (Cc_pos M).ne')]
      exact le_top
    · obtain ⟨S, hS'⟩ := ENat.ne_top_iff_exists.mp hS
      have hSb : ∀ s : ℕ, (s : ℕ∞) ≤ M.time N ω → M.cfgSpace (M.cfg N ω s) ≤ S := by
        intro s hs
        have : (M.cfgSpace (M.cfg N ω s) : ℕ∞) ≤ M.space N ω :=
          le_iSup₂ (f := fun (t : ℕ) (_ : (t : ℕ∞) ≤ M.time N ω) =>
            (M.cfgSpace (M.cfg N ω t) : ℕ∞)) s hs
        rw [← hS'] at this
        exact_mod_cast this
      have hn : (Nat.bits N).length ≤ S + Dmax M := by
        have h0 := hSb 0 (by simp)
        have h1 := len_le_cfgSpace M (M.cfg N ω 0) M.kin
        have h2 : (Nat.bits N).length ≤ ((M.cfg N ω 0).stk M.kin).length := by
          show _ ≤ ((M.initCfg N).stk M.kin).length
          simp [LVMachine.initCfg, TM2.init]
        omega
      have hB : ∀ s ≤ T, ∀ k, ((M.cfg N ω s).stk k).length + Dmax M ≤ S + Dmax M := by
        intro s hs k
        have := hSb s (by rw [hMtime]; exact_mod_cast hs)
        have := len_le_cfgSpace M (M.cfg N ω s) k
        omega
      obtain ⟨τ'', -, hnh', hq', -⟩ := halt_claim M N ω T _ hn hB hmin hT
      have hKt' := Ktime_of_claim M N ω hnh' hq'
      rw [← hS']
      refine space_final M N ω S fun t ht => ?_
      rw [hKt'] at ht
      rw [cfg_eq_iter]
      exact (hnh' t (by exact_mod_cast ht)).2

theorem main_nohalt (N : ℕ) (ω : ℕ → Bool) (hall : ∀ s, (M.cfg N ω s).l ≠ none) :
    ((toKTM M).time N ω = ⊤ ↔ M.time N ω = ⊤) ∧
    (∀ t, (toKTM M).Halted ((toKTM M).cfg N ω t) →
      ∃ s, M.Halted (M.cfg N ω s) ∧
        (toKTM M).Outputs ((toKTM M).cfg N ω t) (M.output (M.cfg N ω s))) ∧
    (toKTM M).time N ω ≤ (Cc M : ℕ∞) * (M.time N ω + (Nat.size N : ℕ∞) + 1) ∧
    (toKTM M).space N ω ≤ (Cc M : ℕ∞) * (M.space N ω + 1) := by
  have hMtime : M.time N ω = ⊤ := by
    unfold LVMachine.time
    exact time_eq_top_iff.mpr (fun t ht => hall t ht)
  have hhead : ∀ (t B : ℕ), (Nat.bits N).length ≤ B →
      (∀ s ≤ t, ∀ k, ((M.cfg N ω s).stk k).length + Dmax M ≤ B) →
      ((toKTM M).cfg N ω t).q ≠ QS.halt ∧ HeadOK M B ((toKTM M).cfg N ω t).head := by
    intro t B hn hB
    obtain ⟨τ, h1, -, h3, -⟩ := sim_claim M N ω t B hn hB (fun s _ => hall s)
    rw [cfg_eq_iter]
    exact h3 t h1
  have hKt : (toKTM M).time N ω = ⊤ := by
    unfold KTM.time
    refine time_eq_top_iff.mpr fun t ht => ?_
    have hB0 : ∀ s ≤ t, ∀ k, ((M.cfg N ω s).stk k).length + Dmax M ≤
        (Nat.bits N).length + Dmax M * t + Dmax M := by
      intro s hs k
      have := len_cfg_le M N ω s k
      have : Dmax M * s ≤ Dmax M * t := Nat.mul_le_mul_left _ hs
      omega
    exact (hhead t _ (by omega) hB0).1 ht
  refine ⟨by rw [hKt, hMtime], ?_, ?_, ?_⟩
  · intro t ht
    exfalso
    have hB0 : ∀ s ≤ t, ∀ k, ((M.cfg N ω s).stk k).length + Dmax M ≤
        (Nat.bits N).length + Dmax M * t + Dmax M := by
      intro s hs k
      have := len_cfg_le M N ω s k
      have : Dmax M * s ≤ Dmax M * t := Nat.mul_le_mul_left _ hs
      omega
    exact (hhead t _ (by omega) hB0).1 ht
  · rw [hKt, hMtime, top_add, top_add, ENat.mul_top (by exact_mod_cast (Cc_pos M).ne')]
  · by_cases hS : M.space N ω = ⊤
    · rw [hS, top_add, ENat.mul_top (by exact_mod_cast (Cc_pos M).ne')]
      exact le_top
    · obtain ⟨S, hS'⟩ := ENat.ne_top_iff_exists.mp hS
      have hSb : ∀ s : ℕ, M.cfgSpace (M.cfg N ω s) ≤ S := by
        intro s
        have : (M.cfgSpace (M.cfg N ω s) : ℕ∞) ≤ M.space N ω :=
          le_iSup₂ (f := fun (t : ℕ) (_ : (t : ℕ∞) ≤ M.time N ω) =>
            (M.cfgSpace (M.cfg N ω t) : ℕ∞)) s (by rw [hMtime]; exact le_top)
        rw [← hS'] at this
        exact_mod_cast this
      have hn : (Nat.bits N).length ≤ S + Dmax M := by
        have h0 := hSb 0
        have h1 := len_le_cfgSpace M (M.cfg N ω 0) M.kin
        have h2 : (Nat.bits N).length ≤ ((M.cfg N ω 0).stk M.kin).length := by
          show _ ≤ ((M.initCfg N).stk M.kin).length
          simp [LVMachine.initCfg, TM2.init]
        omega
      rw [← hS']
      refine space_final M N ω S fun t _ => ?_
      refine (hhead t _ hn fun s _ k => ?_).2
      have := hSb s
      have := len_le_cfgSpace M (M.cfg N ω s) k
      omega

theorem tm2_to_ktm_aux (M : LVMachine) : ∃ (K : KTM) (C : ℕ), ∀ (N : ℕ) (ω : ℕ → Bool),
    (K.time N ω = ⊤ ↔ M.time N ω = ⊤) ∧
    (∀ t, K.Halted (K.cfg N ω t) →
      ∃ s, M.Halted (M.cfg N ω s) ∧ K.Outputs (K.cfg N ω t) (M.output (M.cfg N ω s))) ∧
    K.time N ω ≤ C * (M.time N ω + Nat.size N + 1) ∧
    K.space N ω ≤ C * (M.space N ω + 1) := by
  refine ⟨toKTM M, Cc M, fun N ω => ?_⟩
  by_cases hex : ∃ T, (M.cfg N ω T).l = none
  · classical
    exact main_halt M N ω (Nat.find hex) (Nat.find_spec hex) (fun s hs => Nat.find_min hex hs)
  · push_neg at hex
    exact main_nohalt M N ω hex
-- END asm2

end Sim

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
 -/
theorem tm2_to_ktm (M : LVMachine) : ∃ (K : KTM) (C : ℕ), ∀ (N : ℕ) (ω : ℕ → Bool),
    (K.time N ω = ⊤ ↔ M.time N ω = ⊤) ∧
    (∀ t, K.Halted (K.cfg N ω t) →
      ∃ s, M.Halted (M.cfg N ω s) ∧ K.Outputs (K.cfg N ω t) (M.output (M.cfg N ω s))) ∧
    K.time N ω ≤ C * (M.time N ω + Nat.size N + 1) ∧
    K.space N ω ≤ C * (M.space N ω + 1) :=
  Sim.tm2_to_ktm_aux M

end Model

end IntegerFactorization
