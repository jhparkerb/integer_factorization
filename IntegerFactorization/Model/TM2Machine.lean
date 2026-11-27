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

theorem Fn_op1 {i : Fin (Fintype.card M.K + 2)} {a : Sig M} {mv : Move} (hi : i ≠ inI M) (hq : c.q ≠ QS.halt)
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
def Rep (N : ℕ) (S : ∀ k, List (M.Γ k)) (c : KC M) : Prop :=
  (∀ k, c.head (idx M k) = -((S k).length : ℤ) ∧
      c.tape (idx M k) = tapeRep M k (S k) (-((S k).length : ℤ))) ∧
  c.head (outI M) = 0 ∧ c.tape (outI M) = (fun _ => none) ∧
  c.head (inI M) = ((Nat.bits N).length : ℤ) ∧
  c.tape (inI M) = ((toKTM M).initCfg N).tape (inI M)

/-- All heads are within distance `B` of the origin. -/
def HeadOK (B : ℕ) (h : Fin (Fintype.card M.K + 2) → ℤ) : Prop := ∀ i, |h i| ≤ B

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

theorem Rep_same {N : ℕ} {S : ∀ k, List (M.Γ k)} {c c' : KC M} (hr : Rep M N S c)
    (ht : c'.tape = c.tape) (hh : c'.head = c.head) : Rep M N S c' := by
  unfold Rep at *; rw [ht, hh]; exact hr

theorem Rep_update {N : ℕ} {S : ∀ k, List (M.Γ k)} {c c' : KC M} (hr : Rep M N S c) (k : M.K)
    (L : List (M.Γ k))
    (ht : c'.tape = Function.update c.tape (idx M k) (tapeRep M k L (-(L.length : ℤ))))
    (hh : c'.head = Function.update c.head (idx M k) (-(L.length : ℤ))) :
    Rep M N (Function.update S k L) c' := by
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
