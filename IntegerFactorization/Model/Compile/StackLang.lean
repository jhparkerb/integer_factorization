import Mathlib.Data.Nat.Nth
import IntegerFactorization.Model.TM2Machine
import IntegerFactorization.Model.Compile.Resample

/-!
# `SM`: structured multi-stack programs, and their compilation to `LVMachine` (skeleton)

The intermediate language of the compilation theorem (design note `docs/design/compile.md`, §3).
An `SM.Program` has finitely many stacks over one finite alphabet, a finite register, and a
table of procedures written with `seq`/`ite`/`while`/`call` over the primitive stack operations.
Its big-step semantics `SM.Run` reads coins on demand, exactly like `Model.exec`, and counts

* time: one unit per executed constructor (two for a `call`: the call and the return);
* space: the total length of all stacks plus the depth of the call stack (maximum over the run).

`SM.Program.toLV` compiles a program to an `LVMachine` in continuation-passing style: a label is
the list of statements still to run in the current procedure; return labels live on one extra
control stack. One `SM` time unit is exactly one machine transition, so `toLV_sim_run` is an
exact simulation. The machine uses the coin of the transition at which it executes a `coin`
statement; `coinTime` enumerates those transitions and `resample` is the coin sequence the
`SM` program sees.

This layer isolates everything about labels, `goto` and coin timing. All subroutines of
`Model.compile` (arithmetic, frame access, the AKS machine) are written and verified against
`SM.Run` only.
-/

namespace IntegerFactorization.Model

open Turing

namespace SM

/-- Statements over stacks `K`, alphabet `Γ` and register type `σ`. -/
inductive Stmt (K Γ σ : Type) : Type
  /-- update the register -/
  | op (f : σ → σ)
  /-- push a symbol computed from the register -/
  | push (k : K) (f : σ → Γ)
  /-- pop (`none` on an empty stack, which stays empty) into the register -/
  | pop (k : K) (f : σ → Option Γ → σ)
  /-- read the next coin into the register -/
  | coin (f : σ → Bool → σ)
  | seq (a b : Stmt K Γ σ)
  | ite (c : σ → Bool) (a b : Stmt K Γ σ)
  | while (c : σ → Bool) (b : Stmt K Γ σ)
  /-- call procedure `i` of the program (no arguments: all state is on the stacks) -/
  | call (i : ℕ)

/-- A configuration: register and stacks (head of the list = top). -/
structure Cfg (K Γ σ : Type) where
  reg : σ
  stk : K → List Γ

variable {K Γ σ : Type}

/-- Total length of the stacks. -/
def Cfg.size [Fintype K] (c : Cfg K Γ σ) : ℕ := ∑ k, (c.stk k).length

/-- Big-step semantics: `Run procs ω s c pos c' pos' t sp` says that `s` started in `c` with the
coins `ω pos, ω (pos + 1), …` halts in `c'` having read the coins before `pos'`, in time `t` and
space `sp`. -/
inductive Run [Fintype K] [DecidableEq K] (procs : List (Stmt K Γ σ)) (ω : ℕ → Bool) :
    Stmt K Γ σ → Cfg K Γ σ → ℕ → Cfg K Γ σ → ℕ → ℕ → ℕ → Prop
  | op (f : σ → σ) (c : Cfg K Γ σ) (pos : ℕ) :
      Run procs ω (.op f) c pos ⟨f c.reg, c.stk⟩ pos 1 c.size
  | push (k : K) (f : σ → Γ) (c : Cfg K Γ σ) (pos : ℕ) :
      Run procs ω (.push k f) c pos ⟨c.reg, Function.update c.stk k (f c.reg :: c.stk k)⟩ pos 1
        (c.size + 1)
  | pop (k : K) (f : σ → Option Γ → σ) (c : Cfg K Γ σ) (pos : ℕ) :
      Run procs ω (.pop k f) c pos
        ⟨f c.reg (c.stk k).head?, Function.update c.stk k (c.stk k).tail⟩ pos 1 c.size
  | coin (f : σ → Bool → σ) (c : Cfg K Γ σ) (pos : ℕ) :
      Run procs ω (.coin f) c pos ⟨f c.reg (ω pos), c.stk⟩ (pos + 1) 1 c.size
  | seq {a b : Stmt K Γ σ} {c c₁ c₂ : Cfg K Γ σ} {p p₁ p₂ t₁ t₂ s₁ s₂ : ℕ} :
      Run procs ω a c p c₁ p₁ t₁ s₁ → Run procs ω b c₁ p₁ c₂ p₂ t₂ s₂ →
      Run procs ω (.seq a b) c p c₂ p₂ (t₁ + t₂ + 1) (max s₁ s₂)
  | iteT {cnd : σ → Bool} {a b : Stmt K Γ σ} {c c' : Cfg K Γ σ} {p p' t s : ℕ} :
      cnd c.reg = true → Run procs ω a c p c' p' t s →
      Run procs ω (.ite cnd a b) c p c' p' (t + 1) s
  | iteF {cnd : σ → Bool} {a b : Stmt K Γ σ} {c c' : Cfg K Γ σ} {p p' t s : ℕ} :
      cnd c.reg = false → Run procs ω b c p c' p' t s →
      Run procs ω (.ite cnd a b) c p c' p' (t + 1) s
  | whileF {cnd : σ → Bool} {b : Stmt K Γ σ} {c : Cfg K Γ σ} {p : ℕ} :
      cnd c.reg = false → Run procs ω (.while cnd b) c p c p 1 c.size
  | whileT {cnd : σ → Bool} {b : Stmt K Γ σ} {c c₁ c₂ : Cfg K Γ σ} {p p₁ p₂ t₁ t₂ s₁ s₂ : ℕ} :
      cnd c.reg = true → Run procs ω b c p c₁ p₁ t₁ s₁ →
      Run procs ω (.while cnd b) c₁ p₁ c₂ p₂ t₂ s₂ →
      Run procs ω (.while cnd b) c p c₂ p₂ (t₁ + t₂ + 1) (max s₁ s₂)
  | call {i : ℕ} {c c' : Cfg K Γ σ} {p p' t s : ℕ} :
      Run procs ω (procs.getD i (.op id)) c p c' p' t s →
      Run procs ω (.call i) c p c' p' (t + 2) (s + 1)

section RunFacts

variable [Fintype K] [DecidableEq K] {procs : List (Stmt K Γ σ)} {ω : ℕ → Bool}
  {s : Stmt K Γ σ} {c c' : Cfg K Γ σ} {pos pos' t sp : ℕ}

theorem size_update (stk : K → List Γ) (k : K) (l : List Γ) :
    ∑ j, (Function.update stk k l j).length + (stk k).length =
      ∑ j, (stk j).length + l.length := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ (fun j => (stk j).length) (Finset.mem_univ k)]
  have : ∑ j ∈ Finset.univ.erase k, (Function.update stk k l j).length =
      ∑ j ∈ Finset.univ.erase k, (stk j).length :=
    Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this]
  simp only [Function.update_self]
  omega

/-- Stacks grow by at most one cell per time unit, and the space bounds both end points. -/
theorem Run.size_le (h : Run procs ω s c pos c' pos' t sp) :
    c'.size ≤ c.size + t ∧ c.size ≤ sp ∧ c'.size ≤ sp := by
  induction h with
  | op f c pos => simp [Cfg.size]
  | push k f c pos =>
    have := size_update c.stk k (f c.reg :: c.stk k)
    simp only [Cfg.size, List.length_cons] at this ⊢
    omega
  | pop k f c pos =>
    have := size_update c.stk k (c.stk k).tail
    simp only [Cfg.size, List.length_tail] at this ⊢
    omega
  | coin f c pos => simp [Cfg.size]
  | seq _ _ ih₁ ih₂ => omega
  | iteT _ _ ih => omega
  | iteF _ _ ih => omega
  | whileF _ => simp
  | whileT _ _ _ ih₁ ih₂ => omega
  | call _ ih => omega

/-- Every run takes at least one time unit and reads its coins in order. -/
theorem Run.time_pos (h : Run procs ω s c pos c' pos' t sp) : 1 ≤ t ∧ pos ≤ pos' := by
  induction h <;> omega

/-- A run depends on the coin sequence only through the coins it reads. -/
theorem Run.congr (h : Run procs ω s c pos c' pos' t sp) {ω' : ℕ → Bool}
    (hω : ∀ i, pos ≤ i → i < pos' → ω' i = ω i) : Run procs ω' s c pos c' pos' t sp := by
  induction h generalizing ω' with
  | op f c pos => exact .op f c pos
  | push k f c pos => exact .push k f c pos
  | pop k f c pos => exact .pop k f c pos
  | coin f c pos =>
    have := hω pos le_rfl (Nat.lt_succ_self _)
    rw [← this]
    exact .coin f c pos
  | seq h₁ h₂ ih₁ ih₂ =>
    have := h₁.time_pos
    have := h₂.time_pos
    exact .seq (ih₁ fun i h1 h2 => hω i h1 (by omega))
      (ih₂ fun i h1 h2 => hω i (by omega) h2)
  | iteT hc _ ih => exact .iteT hc (ih hω)
  | iteF hc _ ih => exact .iteF hc (ih hω)
  | whileF hc => exact .whileF hc
  | whileT hc h₁ h₂ ih₁ ih₂ =>
    have := h₁.time_pos
    have := h₂.time_pos
    exact .whileT hc (ih₁ fun i h1 h2 => hω i h1 (by omega))
      (ih₂ fun i h1 h2 => hω i (by omega) h2)
  | call _ ih => exact .call (ih hω)

end RunFacts

/-- A program: procedures, entry point, input/output stacks and their encodings. -/
structure Program where
  K : Type
  [decK : DecidableEq K]
  [finK : Fintype K]
  Γ : Type
  [finΓ : Fintype Γ]
  σ : Type
  [finσ : Fintype σ]
  [inhσ : Inhabited σ]
  procs : List (Stmt K Γ σ)
  main : ℕ
  /-- Input stack and the encoding of input bits. -/
  kin : K
  inEnc : Bool → Γ
  /-- Output stack and the decoding of its symbols. -/
  kout : K
  outDec : Γ → OutSym

namespace Program

variable (P : Program)

attribute [instance] Program.decK Program.finK Program.finΓ Program.finσ Program.inhσ

/-- The statements of `P`. -/
abbrev St := Stmt P.K P.Γ P.σ

/-- Body of procedure `i` (a no-op if `i` is out of range). -/
def body (i : ℕ) : P.St := P.procs.getD i (.op id)

/-- Initial configuration on input `N`: the bits of `N`, least significant on top, on `kin`. -/
def initCfg (N : ℕ) : Cfg P.K P.Γ P.σ :=
  ⟨default, fun k => if k = P.kin then (Nat.bits N).map P.inEnc else []⟩

open Classical in
/-- The continuations reachable while running `s` with continuation `r`. -/
noncomputable def reachK : P.St → List P.St → Finset (List P.St)
  | .seq a b, r => insert (.seq a b :: r) (reachK a (b :: r) ∪ reachK b r)
  | .ite c a b, r => insert (.ite c a b :: r) (reachK a r ∪ reachK b r)
  | .while c b, r => insert (.while c b :: r) (reachK b (.while c b :: r))
  | .op f, r => {.op f :: r}
  | .push k f, r => {.push k f :: r}
  | .pop k f, r => {.pop k f :: r}
  | .coin f, r => {.coin f :: r}
  | .call i, r => {.call i :: r}

open Classical in
/-- All continuations of the program: the labels of the compiled machine. -/
noncomputable def conts : Finset (List P.St) :=
  insert [] ((Finset.range (P.procs.length + 1)).biUnion fun i => P.reachK (P.body i) [])

/-- Labels: continuations (statements still to run in the current procedure). -/
abbrev Lbl := {k : List P.St // k ∈ P.conts}

open Classical in
/-- The label of a continuation (junk outside `conts`). -/
noncomputable def lbl (k : List P.St) : P.Lbl :=
  if h : k ∈ P.conts then ⟨k, h⟩ else ⟨[], Finset.mem_insert_self _ _⟩

noncomputable instance : Inhabited P.Lbl := ⟨P.lbl [P.body P.main]⟩

/-- Stack alphabets of the machine: the control stack `none` holds return labels. -/
def Γ' : Option P.K → Type
  | none => P.Lbl
  | some _ => P.Γ

noncomputable instance : ∀ o, Fintype (P.Γ' o)
  | none => inferInstanceAs (Fintype P.Lbl)
  | some _ => P.finΓ

/-- Internal state of the machine: the coin of the transition, the register, and the return
label just popped. -/
abbrev σ' := Bool × P.σ × Option P.Lbl

/-- The machine program. -/
noncomputable def prog (l : P.Lbl) : TM2.Stmt P.Γ' P.Lbl P.σ' :=
  match l.1 with
  | [] => .pop none (fun v x => (v.1, v.2.1, x))
      (.branch (fun v => v.2.2.isSome) (.goto fun v => v.2.2.getD default) .halt)
  | .op f :: r => .load (fun v => (v.1, f v.2.1, v.2.2)) (.goto fun _ => P.lbl r)
  | .push k f :: r => .push (some k) (fun v => f v.2.1) (.goto fun _ => P.lbl r)
  | .pop k f :: r => .pop (some k) (fun v x => (v.1, f v.2.1 x, v.2.2)) (.goto fun _ => P.lbl r)
  | .coin f :: r => .load (fun v => (v.1, f v.2.1 v.1, v.2.2)) (.goto fun _ => P.lbl r)
  | .seq a b :: r => .goto fun _ => P.lbl (a :: b :: r)
  | .ite c a b :: r =>
      .branch (fun v => c v.2.1) (.goto fun _ => P.lbl (a :: r)) (.goto fun _ => P.lbl (b :: r))
  | .while c b :: r =>
      .branch (fun v => c v.2.1) (.goto fun _ => P.lbl (b :: .while c b :: r))
        (.goto fun _ => P.lbl r)
  | .call i :: r => .push none (fun _ => P.lbl r) (.goto fun _ => P.lbl [P.body i])

/-- The compiled machine. It starts at the label `[body main]` with an empty control stack and
halts when a procedure ends with nothing to return to. -/
noncomputable def toLV : LVMachine where
  K := Option P.K
  Γ := P.Γ'
  Λ := P.Lbl
  σ := P.σ'
  prog := P.prog
  setCoin v b := (b, v.2)
  kin := some P.kin
  inEnc := P.inEnc
  kout := some P.kout
  outDec := P.outDec

/-- The transition out of this label uses its coin (or the machine has halted, so that there are
infinitely many such times on a halting run). -/
def IsCoinLbl : Option P.Lbl → Prop
  | none => True
  | some l => ∃ f r, l.1 = .coin f :: r

open Classical in
/-- Time of the `j`-th coin-reading transition of the machine on `(N, ω)`. -/
noncomputable def coinTime (N : ℕ) (ω : ℕ → Bool) (j : ℕ) : ℕ :=
  Nat.nth (fun t => P.IsCoinLbl (P.toLV.cfg N ω t).l) j

/-- The coins the machine uses on `(N, ω)`: the coin sequence its `SM` program sees. -/
noncomputable def resample (N : ℕ) (ω : ℕ → Bool) : ℕ → Bool := select (P.coinTime N) ω

open Classical in
/-- The machine at time `t` is about to run the continuation `k`, with register and stacks as in
`c`, control stack `ctl`, having used `pos` coins. -/
def Match (N : ℕ) (ω : ℕ → Bool) (c : Cfg P.K P.Γ P.σ) (ctl : List P.Lbl) (pos : ℕ)
    (k : List P.St) (t : ℕ) : Prop :=
  (P.toLV.cfg N ω t).l = some (P.lbl k) ∧
  (P.toLV.cfg N ω t).var.2.1 = c.reg ∧
  (∀ a : P.K, (P.toLV.cfg N ω t).stk (some a) = c.stk a) ∧
  (P.toLV.cfg N ω t).stk none = ctl ∧
  Nat.count (fun t => P.IsCoinLbl (P.toLV.cfg N ω t).l) t = pos

theorem self_mem_reachK (s : P.St) (r : List P.St) : s :: r ∈ P.reachK s r := by
  cases s <;> simp [reachK]

/-- Closure property of `reachK` (by induction on the statement). -/
theorem reachK_closed (s : P.St) :
    ∀ (r0 : List P.St), ∀ k ∈ P.reachK s r0, ∃ x r, k = x :: r ∧
      (r ∈ P.reachK s r0 ∨ r = r0) ∧
      (∀ a b, x = .seq a b → a :: b :: r ∈ P.reachK s r0) ∧
      (∀ c a b, x = .ite c a b → a :: r ∈ P.reachK s r0 ∧ b :: r ∈ P.reachK s r0) ∧
      (∀ c b, x = .while c b → b :: x :: r ∈ P.reachK s r0) := by
  induction s with
  | op f => intro r0 k hk; simp [reachK] at hk; subst hk; simp
  | push k f => intro r0 k' hk; simp [reachK] at hk; subst hk; simp
  | pop k f => intro r0 k' hk; simp [reachK] at hk; subst hk; simp
  | coin f => intro r0 k hk; simp [reachK] at hk; subst hk; simp
  | call i => intro r0 k hk; simp [reachK] at hk; subst hk; simp
  | seq a b iha ihb =>
    intro r0 k hk
    have sub1 : P.reachK a (b :: r0) ⊆ P.reachK (.seq a b) r0 := fun x hx => by
      simp only [reachK, Finset.mem_insert, Finset.mem_union]; exact Or.inr (Or.inl hx)
    have sub2 : P.reachK b r0 ⊆ P.reachK (.seq a b) r0 := fun x hx => by
      simp only [reachK, Finset.mem_insert, Finset.mem_union]; exact Or.inr (Or.inr hx)
    have hb : b :: r0 ∈ P.reachK (.seq a b) r0 := sub2 (self_mem_reachK P b r0)
    simp only [reachK, Finset.mem_insert, Finset.mem_union] at hk
    rcases hk with rfl | hk | hk
    · refine ⟨_, r0, rfl, Or.inr rfl, ?_, ?_, ?_⟩
      · intro a' b' h
        cases h
        exact sub1 (self_mem_reachK P a (b :: r0))
      · intro c a b h; cases h
      · intro c b h; cases h
    · obtain ⟨x, r, rfl, h1, h2, h3, h4⟩ := iha _ _ hk
      refine ⟨x, r, rfl, ?_, fun a' b' h => sub1 (h2 a' b' h),
        fun c a' b' h => ⟨sub1 (h3 c a' b' h).1, sub1 (h3 c a' b' h).2⟩,
        fun c b' h => sub1 (h4 c b' h)⟩
      rcases h1 with h1 | h1
      · exact Or.inl (sub1 h1)
      · exact Or.inl (h1 ▸ hb)
    · obtain ⟨x, r, rfl, h1, h2, h3, h4⟩ := ihb _ _ hk
      refine ⟨x, r, rfl, ?_, fun a' b' h => sub2 (h2 a' b' h),
        fun c a' b' h => ⟨sub2 (h3 c a' b' h).1, sub2 (h3 c a' b' h).2⟩,
        fun c b' h => sub2 (h4 c b' h)⟩
      rcases h1 with h1 | h1
      · exact Or.inl (sub2 h1)
      · exact Or.inr h1
  | ite c a b iha ihb =>
    intro r0 k hk
    have sub1 : P.reachK a r0 ⊆ P.reachK (.ite c a b) r0 := fun x hx => by
      simp only [reachK, Finset.mem_insert, Finset.mem_union]; exact Or.inr (Or.inl hx)
    have sub2 : P.reachK b r0 ⊆ P.reachK (.ite c a b) r0 := fun x hx => by
      simp only [reachK, Finset.mem_insert, Finset.mem_union]; exact Or.inr (Or.inr hx)
    simp only [reachK, Finset.mem_insert, Finset.mem_union] at hk
    rcases hk with rfl | hk | hk
    · refine ⟨_, r0, rfl, Or.inr rfl, ?_, ?_, ?_⟩
      · intro a' b' h; cases h
      · intro c' a' b' h
        cases h
        exact ⟨sub1 (self_mem_reachK P a r0), sub2 (self_mem_reachK P b r0)⟩
      · intro c b h; cases h
    · obtain ⟨x, r, rfl, h1, h2, h3, h4⟩ := iha _ _ hk
      refine ⟨x, r, rfl, ?_, fun a' b' h => sub1 (h2 a' b' h),
        fun c a' b' h => ⟨sub1 (h3 c a' b' h).1, sub1 (h3 c a' b' h).2⟩,
        fun c b' h => sub1 (h4 c b' h)⟩
      rcases h1 with h1 | h1
      · exact Or.inl (sub1 h1)
      · exact Or.inr h1
    · obtain ⟨x, r, rfl, h1, h2, h3, h4⟩ := ihb _ _ hk
      refine ⟨x, r, rfl, ?_, fun a' b' h => sub2 (h2 a' b' h),
        fun c a' b' h => ⟨sub2 (h3 c a' b' h).1, sub2 (h3 c a' b' h).2⟩,
        fun c b' h => sub2 (h4 c b' h)⟩
      rcases h1 with h1 | h1
      · exact Or.inl (sub2 h1)
      · exact Or.inr h1
  | «while» c b ihb =>
    intro r0 k hk
    have sub1 : P.reachK b (.while c b :: r0) ⊆ P.reachK (.while c b) r0 := fun x hx => by
      simp only [reachK, Finset.mem_insert]; exact Or.inr hx
    simp only [reachK, Finset.mem_insert] at hk
    rcases hk with rfl | hk
    · refine ⟨_, r0, rfl, Or.inr rfl, ?_, ?_, ?_⟩
      · intro a' b' h; cases h
      · intro c' a' b' h; cases h
      · intro c' b' h
        cases h
        exact sub1 (self_mem_reachK P b _)
    · obtain ⟨x, r, rfl, h1, h2, h3, h4⟩ := ihb _ _ hk
      refine ⟨x, r, rfl, ?_, fun a' b' h => sub1 (h2 a' b' h),
        fun c a' b' h => ⟨sub1 (h3 c a' b' h).1, sub1 (h3 c a' b' h).2⟩,
        fun c b' h => sub1 (h4 c b' h)⟩
      rcases h1 with h1 | h1
      · exact Or.inl (sub1 h1)
      · exact Or.inl (by
          simp only [reachK, Finset.mem_insert]; subst h1; exact Or.inl rfl)

theorem nil_mem_conts : ([] : List P.St) ∈ P.conts := by simp [conts]

theorem body_mem_conts (i : ℕ) : [P.body i] ∈ P.conts := by
  simp only [conts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range]
  by_cases hi : i < P.procs.length + 1
  · exact Or.inr ⟨i, hi, self_mem_reachK P _ _⟩
  · refine Or.inr ⟨P.procs.length, Nat.lt_succ_self _, ?_⟩
    have h1 : P.body i = .op id := List.getD_eq_default _ _ (by omega)
    have h2 : P.body P.procs.length = .op id := List.getD_eq_default _ _ le_rfl
    rw [h1, ← h2]
    exact self_mem_reachK P _ _

/-- Continuations are closed under the steps of `prog`: whenever `s :: r` is a label, so are the
labels `prog` jumps to from it. (Used to see that `lbl` never produces junk.) -/
theorem conts_closed {s : P.St} {r : List P.St} (h : s :: r ∈ P.conts) :
    r ∈ P.conts ∧
    (∀ a b, s = .seq a b → a :: b :: r ∈ P.conts) ∧
    (∀ c a b, s = .ite c a b → a :: r ∈ P.conts ∧ b :: r ∈ P.conts) ∧
    (∀ c b, s = .while c b → b :: s :: r ∈ P.conts) ∧
    (∀ i, [P.body i] ∈ P.conts) := by
  have hc : ∃ i, i < P.procs.length + 1 ∧ s :: r ∈ P.reachK (P.body i) [] := by
    simp only [conts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range] at h
    rcases h with h | h
    · cases h
    · exact h
  obtain ⟨i, hi, hk⟩ := hc
  have up : ∀ k ∈ P.reachK (P.body i) [], k ∈ P.conts := fun k hk => by
    simp only [conts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range]
    exact Or.inr ⟨i, hi, hk⟩
  obtain ⟨x, r', hxr, h1, h2, h3, h4⟩ := reachK_closed P _ _ _ hk
  obtain ⟨rfl, rfl⟩ := List.cons.inj hxr
  refine ⟨?_, ?_, ?_, ?_, P.body_mem_conts⟩
  · rcases h1 with h1 | h1
    · exact up _ h1
    · rw [h1]; exact P.nil_mem_conts
  · intro a b e; exact up _ (h2 a b e)
  · intro c a b e; exact ⟨up _ (h3 c a b e).1, up _ (h3 c a b e).2⟩
  · intro c b e; exact up _ (h4 c b e)

variable {P} {N : ℕ} {ω : ℕ → Bool}

theorem lbl_val {k : List P.St} (hk : k ∈ P.conts) : (P.lbl k).1 = k := by
  simp [lbl, hk]

/-- One machine transition out of a label `l`. -/
theorem cfg_succ (t : ℕ) {l : P.Lbl} (h : (P.toLV.cfg N ω t).l = some l) :
    P.toLV.cfg N ω (t + 1) =
      TM2.stepAux (P.prog l) (ω t, (P.toLV.cfg N ω t).var.2) (P.toLV.cfg N ω t).stk := by
  show (TM2.step P.prog _).getD _ = _
  generalize P.toLV.cfg N ω t = c at h ⊢
  obtain ⟨l', v, S⟩ := c
  simp only at h
  subst h
  rfl

theorem cfgSpace_of {c : Cfg P.K P.Γ P.σ} {ctl : List P.Lbl} {t : ℕ}
    (h3 : ∀ a : P.K, (P.toLV.cfg N ω t).stk (some a) = c.stk a)
    (h4 : (P.toLV.cfg N ω t).stk none = ctl) :
    P.toLV.cfgSpace (P.toLV.cfg N ω t) = ctl.length + c.size := by
  unfold LVMachine.cfgSpace Cfg.size
  refine (Fintype.sum_option (fun k : Option P.K => ((P.toLV.cfg N ω t).stk k).length)).trans ?_
  rw [h4]
  congr 1
  exact Finset.sum_congr rfl fun a _ => congrArg List.length (h3 a)

theorem Match.space {c : Cfg P.K P.Γ P.σ} {ctl : List P.Lbl} {pos : ℕ} {k : List P.St} {t : ℕ}
    (hm : P.Match N ω c ctl pos k t) :
    P.toLV.cfgSpace (P.toLV.cfg N ω t) = ctl.length + c.size :=
  cfgSpace_of hm.2.2.1 hm.2.2.2.1

/-- A halted machine stays put. -/
theorem cfg_succ_none (t : ℕ) (h : (P.toLV.cfg N ω t).l = none) :
    P.toLV.cfg N ω (t + 1) = P.toLV.cfg N ω t := by
  show (TM2.step P.prog _).getD _ = _
  generalize P.toLV.cfg N ω t = c at h ⊢
  obtain ⟨l', v, S⟩ := c
  simp only at h
  subst h
  rfl

theorem cfg_add_halted (t : ℕ) (h : (P.toLV.cfg N ω t).l = none) (k : ℕ) :
    P.toLV.cfg N ω (t + k) = P.toLV.cfg N ω t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, cfg_succ_none (t + k) (by rw [ih]; exact h), ih]

open Classical in
theorem IsCoinLbl_none : P.IsCoinLbl none := trivial

theorem not_isCoinLbl {k : List P.St} (hk : k ∈ P.conts) (h : ∀ f r, k ≠ .coin f :: r) :
    ¬ P.IsCoinLbl (some (P.lbl k)) := by
  rintro ⟨f, r, e⟩
  rw [lbl_val hk] at e
  exact h f r e

open Classical in
theorem Match.count_non {c : Cfg P.K P.Γ P.σ} {ctl : List P.Lbl} {pos t : ℕ}
    {k : List P.St} (hm : P.Match N ω c ctl pos k t) (hk : k ∈ P.conts)
    (h : ∀ f r, k ≠ .coin f :: r) :
    Nat.count (fun t => P.IsCoinLbl (P.toLV.cfg N ω t).l) (t + 1) = pos := by
  rw [Nat.count_succ, hm.2.2.2.2]
  have : ¬ P.IsCoinLbl (P.toLV.cfg N ω t).l := by
    rw [hm.1]; exact not_isCoinLbl hk h
  simp [this]

theorem Match.finish1 {c c' : Cfg P.K P.Γ P.σ} {ctl : List P.Lbl} {pos pos' S t₀ : ℕ}
    {k r : List P.St}
    (hm : P.Match N ω c ctl pos k t₀) (hm' : P.Match N ω c' ctl pos' r (t₀ + 1))
    (h1 : c.size ≤ S) (h2 : c'.size ≤ S) :
    P.Match N ω c' ctl pos' r (t₀ + 1) ∧ ∀ t, t₀ ≤ t → t ≤ t₀ + 1 →
      P.toLV.cfgSpace (P.toLV.cfg N ω t) ≤ S + ctl.length ∧
      (t < t₀ + 1 → (P.toLV.cfg N ω t).l ≠ none) := by
  refine ⟨hm', fun t ht1 ht2 => ?_⟩
  obtain rfl | rfl : t = t₀ ∨ t = t₀ + 1 := by omega
  · rw [hm.space]
    exact ⟨by omega, fun _ => by rw [hm.1]; exact Option.some_ne_none _⟩
  · rw [hm'.space]
    exact ⟨by omega, fun h => by omega⟩

/-- **Simulation invariant** (exact, one transition per time unit). If the `SM` statement `s`
runs from `c` to `c'` on the resampled coins, and the machine at time `t₀` is about to run
`s :: r` in a state matching `c`, then at time `t₀ + T` it is about to run `r` in a state
matching `c'`, with the same control stack; in between it has not halted and its stacks have
total length at most `S + |ctl|`. Proof: induction on the derivation of `Run`; the `coin` case
is `Nat.nth_count`. -/
theorem toLV_sim_run (N : ℕ) (ω : ℕ → Bool) {s : P.St} {c c' : Cfg P.K P.Γ P.σ}
    {pos pos' T S : ℕ} (h : Run P.procs (P.resample N ω) s c pos c' pos' T S)
    (r : List P.St) (ctl : List P.Lbl) (t₀ : ℕ) (hs : s :: r ∈ P.conts)
    (hm : P.Match N ω c ctl pos (s :: r) t₀) :
    P.Match N ω c' ctl pos' r (t₀ + T) ∧
    ∀ t, t₀ ≤ t → t ≤ t₀ + T →
      P.toLV.cfgSpace (P.toLV.cfg N ω t) ≤ S + ctl.length ∧
      (t < t₀ + T → (P.toLV.cfg N ω t).l ≠ none) := by
  classical
  induction h generalizing r ctl t₀ with
  | op f c pos =>
    have hsz := (Run.op (procs := P.procs) (ω := P.resample N ω) f c pos).size_le
    have hm0 := hm
    obtain ⟨hl, hv, hst, hctl, hcnt⟩ := hm
    have e := cfg_succ (N := N) (ω := ω) t₀ hl
    have hp : P.prog (P.lbl (.op f :: r)) =
        .load (fun v => (v.1, f v.2.1, v.2.2)) (.goto fun _ => P.lbl r) := by
      simp [prog, lbl_val hs]
    have hrc := (conts_closed P hs).1
    have hm' : P.Match N ω ⟨f c.reg, c.stk⟩ ctl pos r (t₀ + 1) := by
      unfold Match
      rw [e, hp]
      simp only [TM2.stepAux]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rfl
      · simp [hv]
      · intro a; simpa using hst a
      · simpa using hctl
      · exact hm0.count_non hs (by simp)
    exact hm0.finish1 hm' hsz.2.1 hsz.2.2
  | push k f c pos =>
    have hsz := (Run.push (procs := P.procs) (ω := P.resample N ω) k f c pos).size_le
    have hm0 := hm
    obtain ⟨hl, hv, hst, hctl, hcnt⟩ := hm
    have e := cfg_succ (N := N) (ω := ω) t₀ hl
    have hp : P.prog (P.lbl (.push k f :: r)) =
        .push (some k) (fun v => f v.2.1) (.goto fun _ => P.lbl r) := by
      simp [prog, lbl_val hs]
    have hrc := (conts_closed P hs).1
    have hm' : P.Match N ω ⟨c.reg, Function.update c.stk k (f c.reg :: c.stk k)⟩ ctl pos r
        (t₀ + 1) := by
      unfold Match
      rw [e, hp]
      simp only [TM2.stepAux]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rfl
      · exact hv
      · intro a
        by_cases ha : a = k
        · subst ha
          erw [Function.update_self]
          rw [Function.update_self, hst a, hv]
          try rfl
        · erw [Function.update_of_ne (show (some a : Option P.K) ≠ some k by simpa using ha)]
          rw [Function.update_of_ne ha]
          exact hst a
      · erw [Function.update_of_ne (show (none : Option P.K) ≠ some k by simp)]
        exact hctl
      · exact hm0.count_non hs (by simp)
    exact hm0.finish1 hm' hsz.2.1 hsz.2.2
  | pop k f c pos =>
    have hsz := (Run.pop (procs := P.procs) (ω := P.resample N ω) k f c pos).size_le
    have hm0 := hm
    obtain ⟨hl, hv, hst, hctl, hcnt⟩ := hm
    have e := cfg_succ (N := N) (ω := ω) t₀ hl
    have hp : P.prog (P.lbl (.pop k f :: r)) =
        .pop (some k) (fun v x => (v.1, f v.2.1 x, v.2.2)) (.goto fun _ => P.lbl r) := by
      simp [prog, lbl_val hs]
    have hrc := (conts_closed P hs).1
    have hm' : P.Match N ω ⟨f c.reg (c.stk k).head?, Function.update c.stk k (c.stk k).tail⟩
        ctl pos r (t₀ + 1) := by
      unfold Match
      rw [e, hp]
      simp only [TM2.stepAux]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rfl
      · show f _ _ = _
        rw [hv, hst k]
        try rfl
      · intro a
        by_cases ha : a = k
        · subst ha
          erw [Function.update_self]
          rw [Function.update_self, hst a]
          try rfl
        · erw [Function.update_of_ne (show (some a : Option P.K) ≠ some k by simpa using ha)]
          rw [Function.update_of_ne ha]
          exact hst a
      · erw [Function.update_of_ne (show (none : Option P.K) ≠ some k by simp)]
        exact hctl
      · exact hm0.count_non hs (by simp)
    exact hm0.finish1 hm' hsz.2.1 hsz.2.2
  | coin f c pos =>
    have hsz := (Run.coin (procs := P.procs) (ω := P.resample N ω) f c pos).size_le
    have hm0 := hm
    obtain ⟨hl, hv, hst, hctl, hcnt⟩ := hm
    have e := cfg_succ (N := N) (ω := ω) t₀ hl
    have hp : P.prog (P.lbl (.coin f :: r)) =
        .load (fun v => (v.1, f v.2.1 v.1, v.2.2)) (.goto fun _ => P.lbl r) := by
      simp [prog, lbl_val hs]
    have hrc := (conts_closed P hs).1
    have hcoin : P.IsCoinLbl (P.toLV.cfg N ω t₀).l := by
      rw [hl]; exact ⟨f, r, lbl_val hs⟩
    have hnth : P.resample N ω pos = ω t₀ := by
      unfold resample select coinTime
      rw [← hcnt, Nat.nth_count hcoin]
    have hm' : P.Match N ω ⟨f c.reg (P.resample N ω pos), c.stk⟩ ctl (pos + 1) r (t₀ + 1) := by
      unfold Match
      rw [e, hp]
      simp only [TM2.stepAux]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rfl
      · show f _ _ = _
        rw [hv, hnth]
      · intro a; exact hst a
      · exact hctl
      · rw [Nat.count_succ, hcnt]
        simp [hcoin]
    exact hm0.finish1 hm' hsz.2.1 hsz.2.2
  | @seq a b c c₁ c₂ p p₁ p₂ t₁ t₂ s₁ s₂ h₁ h₂ ih₁ ih₂ =>
    have hsz := (Run.seq h₁ h₂).size_le
    have hm0 := hm
    obtain ⟨hl, hv, hst, hctl, hcnt⟩ := hm
    have e := cfg_succ (N := N) (ω := ω) t₀ hl
    have hp : P.prog (P.lbl (.seq a b :: r)) = .goto fun _ => P.lbl (a :: b :: r) := by
      simp [prog, lbl_val hs]
    have hab := (conts_closed P hs).2.1 a b rfl
    have hbr : b :: r ∈ P.conts := (conts_closed P hab).1
    have hm1 : P.Match N ω c ctl p (a :: b :: r) (t₀ + 1) := by
      unfold Match
      rw [e, hp]
      simp only [TM2.stepAux]
      exact ⟨rfl, hv, hst, hctl, hm0.count_non hs (by simp)⟩
    obtain ⟨hA, hA'⟩ := ih₁ (b :: r) ctl (t₀ + 1) hab hm1
    obtain ⟨hB, hB'⟩ := ih₂ r ctl (t₀ + 1 + t₁) hbr hA
    have hT : t₀ + (t₁ + t₂ + 1) = t₀ + 1 + t₁ + t₂ := by omega
    rw [hT]
    refine ⟨hB, fun t ht1 ht2 => ?_⟩
    by_cases h0 : t = t₀
    · subst h0
      rw [hm0.space]
      exact ⟨by have := hsz.2.1; omega, fun _ => by rw [hm0.1]; exact Option.some_ne_none _⟩
    · by_cases h1 : t < t₀ + 1 + t₁
      · obtain ⟨x1, x2⟩ := hA' t (by omega) h1.le
        exact ⟨by omega, fun _ => x2 h1⟩
      · obtain ⟨x1, x2⟩ := hB' t (by omega) ht2
        exact ⟨by omega, x2⟩
  | @iteT cnd a b c c' p p' tt s hc h ih =>
    have hsz := (Run.iteT (b := b) hc h).size_le
    have hm0 := hm
    obtain ⟨hl, hv, hst, hctl, hcnt⟩ := hm
    have e := cfg_succ (N := N) (ω := ω) t₀ hl
    have hp : P.prog (P.lbl (.ite cnd a b :: r)) = .branch (fun v => cnd v.2.1)
        (.goto fun _ => P.lbl (a :: r)) (.goto fun _ => P.lbl (b :: r)) := by
      simp [prog, lbl_val hs]
    have ha := ((conts_closed P hs).2.2.1 cnd a b rfl).1
    have hc' : cnd (P.toLV.cfg N ω t₀).var.2.1 = true := by rw [hv]; exact hc
    have hm1 : P.Match N ω c ctl p (a :: r) (t₀ + 1) := by
      unfold Match
      rw [e, hp]
      simp only [TM2.stepAux, hc', Bool.cond_true]
      exact ⟨rfl, hv, hst, hctl, hm0.count_non hs (by simp)⟩
    obtain ⟨hA, hA'⟩ := ih r ctl (t₀ + 1) ha hm1
    have hT : t₀ + (tt + 1) = t₀ + 1 + tt := by omega
    rw [hT]
    refine ⟨hA, fun t ht1 ht2 => ?_⟩
    by_cases h0 : t = t₀
    · subst h0
      rw [hm0.space]
      exact ⟨by have := hsz.2.1; omega, fun _ => by rw [hm0.1]; exact Option.some_ne_none _⟩
    · obtain ⟨x1, x2⟩ := hA' t (by omega) ht2
      exact ⟨x1, x2⟩
  | @iteF cnd a b c c' p p' tt s hc h ih =>
    have hsz := (Run.iteF (a := a) hc h).size_le
    have hm0 := hm
    obtain ⟨hl, hv, hst, hctl, hcnt⟩ := hm
    have e := cfg_succ (N := N) (ω := ω) t₀ hl
    have hp : P.prog (P.lbl (.ite cnd a b :: r)) = .branch (fun v => cnd v.2.1)
        (.goto fun _ => P.lbl (a :: r)) (.goto fun _ => P.lbl (b :: r)) := by
      simp [prog, lbl_val hs]
    have hb := ((conts_closed P hs).2.2.1 cnd a b rfl).2
    have hc' : cnd (P.toLV.cfg N ω t₀).var.2.1 = false := by rw [hv]; exact hc
    have hm1 : P.Match N ω c ctl p (b :: r) (t₀ + 1) := by
      unfold Match
      rw [e, hp]
      simp only [TM2.stepAux, hc', Bool.cond_false]
      exact ⟨rfl, hv, hst, hctl, hm0.count_non hs (by simp)⟩
    obtain ⟨hA, hA'⟩ := ih r ctl (t₀ + 1) hb hm1
    have hT : t₀ + (tt + 1) = t₀ + 1 + tt := by omega
    rw [hT]
    refine ⟨hA, fun t ht1 ht2 => ?_⟩
    by_cases h0 : t = t₀
    · subst h0
      rw [hm0.space]
      exact ⟨by have := hsz.2.1; omega, fun _ => by rw [hm0.1]; exact Option.some_ne_none _⟩
    · obtain ⟨x1, x2⟩ := hA' t (by omega) ht2
      exact ⟨x1, x2⟩
  | @whileF cnd b c p hc =>
    have hsz := (Run.whileF (procs := P.procs) (ω := P.resample N ω) (b := b) (p := p) hc).size_le
    have hm0 := hm
    obtain ⟨hl, hv, hst, hctl, hcnt⟩ := hm
    have e := cfg_succ (N := N) (ω := ω) t₀ hl
    have hp : P.prog (P.lbl (.while cnd b :: r)) = .branch (fun v => cnd v.2.1)
        (.goto fun _ => P.lbl (b :: .while cnd b :: r)) (.goto fun _ => P.lbl r) := by
      simp [prog, lbl_val hs]
    have hr := (conts_closed P hs).1
    have hc' : cnd (P.toLV.cfg N ω t₀).var.2.1 = false := by rw [hv]; exact hc
    have hm' : P.Match N ω c ctl p r (t₀ + 1) := by
      unfold Match
      rw [e, hp]
      simp only [TM2.stepAux, hc', Bool.cond_false]
      exact ⟨rfl, hv, hst, hctl, hm0.count_non hs (by simp)⟩
    exact hm0.finish1 hm' hsz.2.1 hsz.2.2
  | @whileT cnd b c c₁ c₂ p p₁ p₂ t₁ t₂ s₁ s₂ hc h₁ h₂ ih₁ ih₂ =>
    have hsz := (Run.whileT hc h₁ h₂).size_le
    have hm0 := hm
    obtain ⟨hl, hv, hst, hctl, hcnt⟩ := hm
    have e := cfg_succ (N := N) (ω := ω) t₀ hl
    have hp : P.prog (P.lbl (.while cnd b :: r)) = .branch (fun v => cnd v.2.1)
        (.goto fun _ => P.lbl (b :: .while cnd b :: r)) (.goto fun _ => P.lbl r) := by
      simp [prog, lbl_val hs]
    have hb := (conts_closed P hs).2.2.2.1 cnd b rfl
    have hc' : cnd (P.toLV.cfg N ω t₀).var.2.1 = true := by rw [hv]; exact hc
    have hm1 : P.Match N ω c ctl p (b :: .while cnd b :: r) (t₀ + 1) := by
      unfold Match
      rw [e, hp]
      simp only [TM2.stepAux, hc', Bool.cond_true]
      exact ⟨rfl, hv, hst, hctl, hm0.count_non hs (by simp)⟩
    obtain ⟨hA, hA'⟩ := ih₁ (.while cnd b :: r) ctl (t₀ + 1) hb hm1
    obtain ⟨hB, hB'⟩ := ih₂ r ctl (t₀ + 1 + t₁) hs hA
    have hT : t₀ + (t₁ + t₂ + 1) = t₀ + 1 + t₁ + t₂ := by omega
    rw [hT]
    refine ⟨hB, fun t ht1 ht2 => ?_⟩
    by_cases h0 : t = t₀
    · subst h0
      rw [hm0.space]
      exact ⟨by have := hsz.2.1; omega, fun _ => by rw [hm0.1]; exact Option.some_ne_none _⟩
    · by_cases h1 : t < t₀ + 1 + t₁
      · obtain ⟨x1, x2⟩ := hA' t (by omega) h1.le
        exact ⟨by omega, fun _ => x2 h1⟩
      · obtain ⟨x1, x2⟩ := hB' t (by omega) ht2
        exact ⟨by omega, x2⟩
  | @call i c c' p p' tt s h ih =>
    have hsz := (Run.call h).size_le
    have hm0 := hm
    obtain ⟨hl, hv, hst, hctl, hcnt⟩ := hm
    have e := cfg_succ (N := N) (ω := ω) t₀ hl
    have hp : P.prog (P.lbl (.call i :: r)) =
        .push none (fun _ => P.lbl r) (.goto fun _ => P.lbl [P.body i]) := by
      simp [prog, lbl_val hs]
    have hbi : [P.body i] ∈ P.conts := P.body_mem_conts i
    have hm1 : P.Match N ω c (P.lbl r :: ctl) p [P.body i] (t₀ + 1) := by
      unfold Match
      rw [e, hp]
      simp only [TM2.stepAux]
      refine ⟨rfl, hv, ?_, ?_, hm0.count_non hs (by simp)⟩
      · intro a
        erw [Function.update_of_ne (show (some a : Option P.K) ≠ none by simp)]
        exact hst a
      · erw [Function.update_self]
        rw [hctl]
        try rfl
    obtain ⟨hA, hA'⟩ := ih [] (P.lbl r :: ctl) (t₀ + 1) hbi hm1
    obtain ⟨hl2, hv2, hst2, hctl2, hcnt2⟩ := hA
    have e2 := cfg_succ (N := N) (ω := ω) (t₀ + 1 + tt) hl2
    have hp2 : P.prog (P.lbl []) = .pop none (fun v x => (v.1, v.2.1, x))
        (.branch (fun v => v.2.2.isSome) (.goto fun v => v.2.2.getD default) .halt) := by
      simp [prog, lbl_val P.nil_mem_conts]
    have hT : t₀ + (tt + 2) = t₀ + 1 + tt + 1 := by omega
    have hr := (conts_closed P hs).1
    have hm' : P.Match N ω c' ctl p' r (t₀ + 1 + tt + 1) := by
      unfold Match
      rw [e2, hp2]
      simp only [TM2.stepAux, hctl2]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rfl
      · exact hv2
      · intro a
        exact hst2 a
      · rfl
      · rw [Nat.count_succ, hcnt2]
        have : ¬ P.IsCoinLbl (P.toLV.cfg N ω (t₀ + 1 + tt)).l := by
          rw [hl2]; exact not_isCoinLbl P.nil_mem_conts (by simp)
        simp [this]
    refine ⟨by rw [hT]; exact hm', fun t ht1 ht2 => ?_⟩
    by_cases h0 : t = t₀
    · subst h0
      rw [hm0.space]
      exact ⟨by have := hsz.2.1; omega, fun _ => by rw [hm0.1]; exact Option.some_ne_none _⟩
    · by_cases h1 : t ≤ t₀ + 1 + tt
      · obtain ⟨x1, x2⟩ := hA' t (by omega) h1
        simp only [List.length_cons] at x1
        refine ⟨by omega, fun _ => ?_⟩
        by_cases h2 : t < t₀ + 1 + tt
        · exact x2 h2
        · have : t = t₀ + 1 + tt := by omega
          subst this
          rw [hl2]; exact Option.some_ne_none _
      · have : t = t₀ + (tt + 2) := by omega
        subst this
        rw [hT, hm'.space]
        exact ⟨by have := hsz.2.2; omega, fun h => by omega⟩

/-- The machine configuration at time `t` depends only on the coins before `t`. -/
theorem toLV_cfg_congr (N : ℕ) {ω ω' : ℕ → Bool} (t : ℕ) (h : ∀ i < t, ω i = ω' i) :
    P.toLV.cfg N ω t = P.toLV.cfg N ω' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 : P.toLV.cfg N ω t = P.toLV.cfg N ω' t := ih fun i hi => h i (by omega)
    have h2 : ω t = ω' t := h t (by omega)
    show (TM2.step P.prog _).getD _ = (TM2.step P.prog _).getD _
    rw [h1, h2]

/-- **`SM` → `LVMachine`.** If the entry procedure of `P` halts on the resampled coins of
`(N, ω)` in time `T` and space `S`, then the machine halts at time `T + 1` within space `S`, and
every halted configuration holds the final stacks of the `SM` run. -/
theorem toLV_sim (N : ℕ) (ω : ℕ → Bool) {c' : Cfg P.K P.Γ P.σ} {pos' T S : ℕ}
    (h : Run P.procs (P.resample N ω) (P.body P.main) (P.initCfg N) 0 c' pos' T S) :
    P.toLV.time N ω = (T + 1 : ℕ) ∧ P.toLV.space N ω ≤ (S : ℕ∞) ∧
    ∀ t, P.toLV.Halted (P.toLV.cfg N ω t) →
      ∀ a : P.K, (P.toLV.cfg N ω t).stk (some a) = c'.stk a := by
  classical
  have hs0 : [P.body P.main] ∈ P.conts := P.body_mem_conts _
  have hm0 : P.Match N ω (P.initCfg N) [] 0 [P.body P.main] 0 := by
    refine ⟨rfl, rfl, ?_, rfl, Nat.count_zero _⟩
    intro a
    by_cases ha : a = P.kin
    · subst ha
      simp only [LVMachine.cfg, LVMachine.initCfg, TM2.init, initCfg, toLV, ite_true]
      erw [Function.update_self]
      rfl
    · simp only [LVMachine.cfg, LVMachine.initCfg, TM2.init, initCfg, toLV, ha, ite_false]
      erw [Function.update_of_ne (show (some a : Option P.K) ≠ some P.kin by simpa using ha)]
      rfl
  obtain ⟨hM, hS⟩ := toLV_sim_run N ω h [] [] 0 hs0 hm0
  obtain ⟨hl, hv, hst, hctl, hcnt⟩ := hM
  have hp2 : P.prog (P.lbl []) = .pop none (fun v x => (v.1, v.2.1, x))
      (.branch (fun v => v.2.2.isSome) (.goto fun v => v.2.2.getD default) .halt) := by
    simp [prog, lbl_val P.nil_mem_conts]
  have e := cfg_succ (N := N) (ω := ω) (0 + T) hl
  have hnone : (P.toLV.cfg N ω (T + 1)).l = none := by
    rw [show T + 1 = 0 + T + 1 by omega, e, hp2]
    simp only [TM2.stepAux, hctl]
    rfl
  have hstk : ∀ a : P.K, (P.toLV.cfg N ω (T + 1)).stk (some a) = c'.stk a := by
    intro a
    rw [show T + 1 = 0 + T + 1 by omega, e, hp2]
    simp only [TM2.stepAux, hctl]
    exact hst a
  have hctl' : (P.toLV.cfg N ω (T + 1)).stk none = [] := by
    rw [show T + 1 = 0 + T + 1 by omega, e, hp2]
    simp only [TM2.stepAux, hctl]
    rfl
  have hbefore : ∀ t, t ≤ T → (P.toLV.cfg N ω t).l ≠ none := by
    intro t ht
    by_cases h1 : t < T
    · exact (hS t (Nat.zero_le _) (by omega)).2 (by omega)
    · have : t = T := by omega
      subst this
      rw [show t = 0 + t by omega, hl]
      exact Option.some_ne_none _
  have htime : P.toLV.time N ω = ((T + 1 : ℕ) : ℕ∞) := by
    apply le_antisymm
    · exact iInf₂_le (f := fun t (_ : P.toLV.Halted (P.toLV.cfg N ω t)) => ((t : ℕ) : ℕ∞))
        (T + 1) hnone
    · refine le_iInf₂ fun t ht => ?_
      by_contra hlt
      have : t ≤ T := by
        have : t < T + 1 := by exact_mod_cast not_le.1 hlt
        omega
      exact hbefore t this ht
  refine ⟨htime, ?_, ?_⟩
  · unfold LVMachine.space
    rw [htime]
    refine iSup₂_le fun t ht => ?_
    have ht' : t ≤ T + 1 := by exact_mod_cast ht
    by_cases h1 : t ≤ T
    · have := (hS t (Nat.zero_le _) (by omega)).1
      simp only [List.length_nil, Nat.add_zero] at this
      exact_mod_cast this
    · have : t = T + 1 := by omega
      subst this
      rw [cfgSpace_of hstk hctl']
      have := (Run.size_le h).2.2
      have h2 : ([] : List P.Lbl).length + c'.size ≤ S := by simpa using this
      exact_mod_cast h2
  · intro t ht a
    have h1 : T + 1 ≤ t := by
      by_contra hlt
      exact hbefore t (by omega) ht
    have := cfg_add_halted (N := N) (ω := ω) (T + 1) hnone (t - (T + 1))
    rw [show T + 1 + (t - (T + 1)) = t by omega] at this
    rw [this]
    exact hstk a

/-- If the machine halts on every coin sequence, its coin-reading times are a selection rule
(strictly increasing because after halting every time counts; predictable by
`toLV_cfg_congr`). -/
theorem coinTime_selection (N : ℕ) (h : ∀ ω, P.toLV.time N ω ≠ ⊤) :
    Selection (P.coinTime N) := by
  classical
  have hinf : ∀ ω, (Set.ofPred fun t => P.IsCoinLbl (P.toLV.cfg N ω t).l).Infinite := by
    intro ω
    obtain ⟨t₁, ht₁⟩ : ∃ t, P.toLV.Halted (P.toLV.cfg N ω t) := by
      by_contra hne
      push Not at hne
      apply h ω
      unfold LVMachine.time
      exact iInf_eq_top.2 fun t => iInf_eq_top.2 fun ht => absurd ht (hne t)
    refine Set.infinite_of_forall_exists_gt fun a => ⟨max t₁ a + 1, ?_, by omega⟩
    show P.IsCoinLbl (P.toLV.cfg N ω (max t₁ a + 1)).l
    have : P.toLV.cfg N ω (max t₁ a + 1) = P.toLV.cfg N ω t₁ := by
      have := cfg_add_halted (N := N) (ω := ω) t₁ ht₁ (max t₁ a + 1 - t₁)
      rwa [show t₁ + (max t₁ a + 1 - t₁) = max t₁ a + 1 by omega] at this
    rw [this, ht₁]
    exact trivial
  refine ⟨fun ω => Nat.nth_strictMono (hinf ω), fun ω ω' j hω => ?_⟩
  have hpt : P.IsCoinLbl (P.toLV.cfg N ω (P.coinTime N ω j)).l :=
    Nat.nth_mem_of_infinite (hinf ω) j
  have hcnt : Nat.count (fun t => P.IsCoinLbl (P.toLV.cfg N ω t).l) (P.coinTime N ω j) = j :=
    Nat.count_nth_of_infinite (hinf ω) j
  have hagree : ∀ t' ≤ P.coinTime N ω j, P.toLV.cfg N ω t' = P.toLV.cfg N ω' t' :=
    fun t' h' => toLV_cfg_congr N t' fun i hi => hω i (by omega)
  have hp' : P.IsCoinLbl (P.toLV.cfg N ω' (P.coinTime N ω j)).l := by
    rw [← hagree _ le_rfl]; exact hpt
  have hc0 : Nat.count (fun t => P.IsCoinLbl (P.toLV.cfg N ω' t).l) (P.coinTime N ω j) =
      Nat.count (fun t => P.IsCoinLbl (P.toLV.cfg N ω t).l) (P.coinTime N ω j) := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro x hx
    rw [hagree x (by simp only [Finset.mem_range] at hx; omega)]
  have hc' := hc0.trans hcnt
  show Nat.nth (fun t => P.IsCoinLbl (P.toLV.cfg N ω' t).l) j = P.coinTime N ω j
  have := Nat.nth_count (p := fun t => P.IsCoinLbl (P.toLV.cfg N ω' t).l) hp'
  rwa [hc'] at this

end Program

end SM

end IntegerFactorization.Model
