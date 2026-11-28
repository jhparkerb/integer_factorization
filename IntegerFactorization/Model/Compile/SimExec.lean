import IntegerFactorization.Model.Compile.SimAtomic

/-!
# Simulation of `exec` (the induction on the fuel)

Design note `docs/design/compile.md`, §6. The per-statement constants, the closure of
`Prog.stmts` and the statement of the induction; `sim_exec` itself is in `Sim.lean`.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-! ### The statement list -/

theorem mem_subs_self (Y : Stmt) : Y ∈ Stmt.subs Y := by
  cases Y <;> simp [Stmt.subs]

theorem subs_closed (Y : Stmt) : ∀ x ∈ Stmt.subs Y,
    (∀ a b, x = .seq a b → a ∈ Stmt.subs Y ∧ b ∈ Stmt.subs Y) ∧
    (∀ c a b, x = .ite c a b → a ∈ Stmt.subs Y ∧ b ∈ Stmt.subs Y) ∧
    (∀ c a, x = .while c a → a ∈ Stmt.subs Y) := by
  induction Y with
  | skip => intro x hx; simp [Stmt.subs] at hx; subst hx; simp
  | assign x e => intro y hx; simp [Stmt.subs] at hx; subst hx; simp
  | set a i e => intro y hx; simp [Stmt.subs] at hx; subst hx; simp
  | push a e => intro y hx; simp [Stmt.subs] at hx; subst hx; simp
  | pop a => intro y hx; simp [Stmt.subs] at hx; subst hx; simp
  | clear a => intro y hx; simp [Stmt.subs] at hx; subst hx; simp
  | coin x => intro y hx; simp [Stmt.subs] at hx; subst hx; simp
  | primeTest x e => intro y hx; simp [Stmt.subs] at hx; subst hx; simp
  | call q a b c d => intro y hx; simp [Stmt.subs] at hx; subst hx; simp
  | seq s t ih1 ih2 =>
    intro x hx
    have hs : s ∈ Stmt.subs (.seq s t) := by simp [Stmt.subs, mem_subs_self]
    have ht : t ∈ Stmt.subs (.seq s t) := by simp [Stmt.subs, mem_subs_self]
    have l1 : ∀ y ∈ Stmt.subs s, y ∈ Stmt.subs (.seq s t) := fun y hy => by simp [Stmt.subs, hy]
    have l2 : ∀ y ∈ Stmt.subs t, y ∈ Stmt.subs (.seq s t) := fun y hy => by simp [Stmt.subs, hy]
    simp only [Stmt.subs, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · refine ⟨(fun a b h => ?_), (fun c a b h => by cases h), (fun c a h => by cases h)⟩
      cases h
      exact ⟨hs, ht⟩
    · obtain ⟨h1, h2, h3⟩ := ih1 x hx
      exact ⟨fun a b h => ⟨l1 _ (h1 a b h).1, l1 _ (h1 a b h).2⟩,
        fun c a b h => ⟨l1 _ (h2 c a b h).1, l1 _ (h2 c a b h).2⟩,
        fun c a h => l1 _ (h3 c a h)⟩
    · obtain ⟨h1, h2, h3⟩ := ih2 x hx
      exact ⟨fun a b h => ⟨l2 _ (h1 a b h).1, l2 _ (h1 a b h).2⟩,
        fun c a b h => ⟨l2 _ (h2 c a b h).1, l2 _ (h2 c a b h).2⟩,
        fun c a h => l2 _ (h3 c a h)⟩
  | ite c s t ih1 ih2 =>
    intro x hx
    have hs : s ∈ Stmt.subs (.ite c s t) := by simp [Stmt.subs, mem_subs_self]
    have ht : t ∈ Stmt.subs (.ite c s t) := by simp [Stmt.subs, mem_subs_self]
    have l1 : ∀ y ∈ Stmt.subs s, y ∈ Stmt.subs (.ite c s t) :=
      fun y hy => by simp [Stmt.subs, hy]
    have l2 : ∀ y ∈ Stmt.subs t, y ∈ Stmt.subs (.ite c s t) :=
      fun y hy => by simp [Stmt.subs, hy]
    simp only [Stmt.subs, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · refine ⟨(fun a b h => by cases h), (fun c' a b h => ?_), (fun c a h => by cases h)⟩
      cases h
      exact ⟨hs, ht⟩
    · obtain ⟨h1, h2, h3⟩ := ih1 x hx
      exact ⟨fun a b h => ⟨l1 _ (h1 a b h).1, l1 _ (h1 a b h).2⟩,
        fun c a b h => ⟨l1 _ (h2 c a b h).1, l1 _ (h2 c a b h).2⟩,
        fun c a h => l1 _ (h3 c a h)⟩
    · obtain ⟨h1, h2, h3⟩ := ih2 x hx
      exact ⟨fun a b h => ⟨l2 _ (h1 a b h).1, l2 _ (h1 a b h).2⟩,
        fun c a b h => ⟨l2 _ (h2 c a b h).1, l2 _ (h2 c a b h).2⟩,
        fun c a h => l2 _ (h3 c a h)⟩
  | «while» c s ih =>
    intro x hx
    have hs : s ∈ Stmt.subs (.while c s) := by simp [Stmt.subs, mem_subs_self]
    have l1 : ∀ y ∈ Stmt.subs s, y ∈ Stmt.subs (.while c s) :=
      fun y hy => by simp [Stmt.subs, hy]
    simp only [Stmt.subs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · refine ⟨(fun a b h => by cases h), (fun c a b h => by cases h), (fun c' a h => ?_)⟩
      cases h
      exact hs
    · obtain ⟨h1, h2, h3⟩ := ih x hx
      exact ⟨fun a b h => ⟨l1 _ (h1 a b h).1, l1 _ (h1 a b h).2⟩,
        fun c a b h => ⟨l1 _ (h2 c a b h).1, l1 _ (h2 c a b h).2⟩,
        fun c a h => l1 _ (h3 c a h)⟩

theorem stmts_closed (p : Prog) : ∀ x ∈ p.stmts,
    (∀ a b, x = .seq a b → a ∈ p.stmts ∧ b ∈ p.stmts) ∧
    (∀ c a b, x = .ite c a b → a ∈ p.stmts ∧ b ∈ p.stmts) ∧
    (∀ c a, x = .while c a → a ∈ p.stmts) := by
  intro x hx
  have up : ∀ Y ∈ p.procs, ∀ y ∈ Stmt.subs Y, y ∈ p.stmts := fun Y hY y hy => by
    simp only [Prog.stmts, List.mem_cons, List.mem_flatMap]
    exact Or.inr ⟨Y, hY, hy⟩
  simp only [Prog.stmts, List.mem_cons, List.mem_flatMap] at hx
  rcases hx with rfl | ⟨Y, hY, hx⟩
  · exact ⟨(fun a b h => by cases h), (fun c a b h => by cases h), (fun c a h => by cases h)⟩
  · obtain ⟨h1, h2, h3⟩ := subs_closed Y x hx
    exact ⟨fun a b h => ⟨up Y hY _ (h1 a b h).1, up Y hY _ (h1 a b h).2⟩,
      fun c a b h => ⟨up Y hY _ (h2 c a b h).1, up Y hY _ (h2 c a b h).2⟩,
      fun c a h => up Y hY _ (h3 c a h)⟩

theorem getD_mem_stmts (p : Prog) (q : ℕ) : p.procs.getD q .skip ∈ p.stmts := by
  by_cases h : q < p.procs.length
  · simp only [Prog.stmts, List.mem_cons, List.mem_flatMap]
    refine Or.inr ⟨p.procs.getD q .skip, ?_, mem_subs_self _⟩
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [Prog.stmts]

/-! ### Calls -/

theorem smProcs_getD (hA : AKSMachineSpec A) (p : Prog) (q : ℕ) (hq : q < p.procs.length) :
    (smProcs hA p).getD q (.op id) = compS hA p.procs.length (p.procs.getD q .skip) := by
  rw [List.getD_eq_getElem _ _ (by simp [smProcs]; omega), List.getD_eq_getElem _ _ hq]
  simp only [smProcs]
  rw [List.getElem_append_left (by simpa using hq)]
  simp

theorem smProcs_main (hA : AKSMachineSpec A) (p : Prog) :
    (smProcs hA p).getD p.procs.length (.op id) =
      .seq (initCode A) (.seq (callCode p.procs.length p.main) (outCode A)) := by
  simp [smProcs, List.getD_eq_getElem?_getD]

/-- The call of procedure `q` (or the `skip` replacing a missing one) runs the compiled body. -/
theorem callCode_run (hA : AKSMachineSpec A) (p : Prog) (q : ℕ) {ω : ℕ → Bool}
    {c c' : MCfg A} {pos pos' t sp : ℕ}
    (h : Run (smProcs hA p) ω (compS hA p.procs.length (p.procs.getD q .skip)) c pos c' pos' t sp) :
    ∃ t' sp', Run (smProcs hA p) ω (callCode (A := A) p.procs.length q) c pos c' pos' t' sp' ∧
      t' ≤ t + 2 ∧ sp' ≤ sp + 1 := by
  by_cases hq : q < p.procs.length
  · refine ⟨t + 2, sp + 1, ?_, le_rfl, le_rfl⟩
    simp only [callCode, hq, if_true]
    refine Run.call ?_
    rw [← smProcs_getD hA p q hq] at h
    exact h
  · refine ⟨t, sp, ?_, by omega, by omega⟩
    simp only [callCode, hq, if_false]
    rw [List.getD_eq_default _ _ (by omega)] at h
    simpa [compS] using h

theorem head_endF (fr : Frame) (ctx : List (Sym A)) :
    ((encFrame A fr).reverse ++ ctx).head? = some .endF := by
  simp [encFrame]

/-- The constants of the call statement. -/
def CallOK (args arrArgs rets arrRets : List ℕ) (C : ℕ) : Prop :=
  (∀ (ctx : List (Sym A)) (fr : Frame) (c : MCfg A), Rep A ctx fr c →
    Sp A (callPreCode A args arrArgs) c
      (Rep A ((encFrame A fr).reverse ++ ctx) (calleeFrame fr args arrArgs))
      (C * (fr.size + (calleeFrame fr args arrArgs).size + 1))
      (ctx.length + C * (fr.size + (calleeFrame fr args arrArgs).size + 1))) ∧
  (∀ (ctx : List (Sym A)) (fr ofr : Frame) (c : MCfg A),
    (ctx = [] ∨ ctx.head? = some Sym.endF) → Rep A ((encFrame A fr).reverse ++ ctx) ofr c →
    Sp A (callPostCode A rets arrRets) c (Rep A ctx (retFrame fr ofr rets arrRets))
      (C * (fr.size + ofr.size + 1)) (ctx.length + C * (fr.size + ofr.size + 1)))

theorem CallOK.mono {args arrArgs rets arrRets : List ℕ} {C C' : ℕ}
    (h : CallOK (A := A) args arrArgs rets arrRets C) (hC : C ≤ C') :
    CallOK (A := A) args arrArgs rets arrRets C' :=
  ⟨fun ctx fr c hc => (h.1 ctx fr c hc).mono (fun _ h => h) (Nat.mul_le_mul_right _ hC)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hC) _),
    fun ctx fr ofr c hx hc => (h.2 ctx fr ofr c hx hc).mono (fun _ h => h)
      (Nat.mul_le_mul_right _ hC) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hC) _)⟩

theorem exists_callOK (args arrArgs rets arrRets : List ℕ) :
    ∃ C, CallOK (A := A) args arrArgs rets arrRets C := by
  obtain ⟨C1, h1⟩ := (exists_callPreCode A args arrArgs).choose_spec
  obtain ⟨C2, h2⟩ := (exists_callPostCode A rets arrRets).choose_spec
  refine ⟨max C1 C2, ?_, ?_⟩
  · intro ctx fr c hc
    exact (h1 ctx fr c hc).mono (fun _ h => h) (Nat.mul_le_mul_right _ (le_max_left _ _))
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_left _ _)) _)
  · intro ctx fr ofr c hx hc
    exact (h2 ctx fr ofr c hx hc).mono (fun _ h => h) (Nat.mul_le_mul_right _ (le_max_right _ _))
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_right _ _)) _)

/-- The constants of one statement (monotone in `C`). -/
def StmtOK (hA : AKSMachineSpec A) (n : ℕ) (s : Stmt) (C : ℕ) : Prop :=
  (Atomic s → AtomSpec hA n s C) ∧ (∀ c a b, s = .ite c a b → CondSpec (A := A) c C) ∧
  (∀ c b, s = .while c b → CondSpec (A := A) c C) ∧
  (∀ q args arrArgs rets arrRets, s = .call q args arrArgs rets arrRets →
    CallOK (A := A) args arrArgs rets arrRets C)

theorem StmtOK.mono {hA : AKSMachineSpec A} {n : ℕ} {s : Stmt} {C C' : ℕ}
    (h : StmtOK hA n s C) (hC : C ≤ C') : StmtOK hA n s C' :=
  ⟨fun ha => (h.1 ha).mono hC, fun c a b e => (h.2.1 c a b e).mono hC,
    fun c b e => (h.2.2.1 c b e).mono hC,
    fun q args arrArgs rets arrRets e => (h.2.2.2 q args arrArgs rets arrRets e).mono hC⟩

theorem exists_stmtOK (hA : AKSMachineSpec A) (n : ℕ) (s : Stmt) : ∃ C, StmtOK hA n s C := by
  by_cases ha : Atomic s
  · obtain ⟨C, hC⟩ := sim_atomic hA n s ha
    refine ⟨C, fun _ => hC, ?_, ?_, ?_⟩
    all_goals
      intros
      subst_vars
      exact absurd ha (by simp [Atomic])
  · cases s with
    | seq a b => exact ⟨0, fun h => absurd h ha, by intros; simp_all, by intros; simp_all,
        by intros; simp_all⟩
    | ite c a b =>
      obtain ⟨C, hC⟩ := sim_cond (A := A) c
      refine ⟨C, fun h => absurd h ha, ?_, by intros; simp_all, by intros; simp_all⟩
      intro c' a' b' e
      cases e
      exact hC
    | «while» c b =>
      obtain ⟨C, hC⟩ := sim_cond (A := A) c
      refine ⟨C, fun h => absurd h ha, by intros; simp_all, ?_, by intros; simp_all⟩
      intro c' b' e
      cases e
      exact hC
    | call q args arrArgs rets arrRets =>
      obtain ⟨C, hC⟩ := exists_callOK (A := A) args arrArgs rets arrRets
      refine ⟨C, fun h => absurd h ha, by intros; simp_all, by intros; simp_all, ?_⟩
      intro q' args' arrArgs' rets' arrRets' e
      cases e
      exact hC
    | _ => exact absurd trivial ha

theorem exists_uniform {α : Type} {P : α → ℕ → Prop} (hmono : ∀ a C C', C ≤ C' → P a C → P a C')
    (l : List α) (h : ∀ a ∈ l, ∃ C, P a C) : ∃ C, ∀ a ∈ l, P a C := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨C₁, h₁⟩ := h a (List.mem_cons_self ..)
    obtain ⟨C₂, h₂⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨max C₁ C₂, ?_⟩
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hmono _ _ _ (le_max_left _ _) h₁
    · exact hmono _ _ _ (le_max_right _ _) (h₂ b hb)

theorem exists_stmtsOK (hA : AKSMachineSpec A) (p : Prog) :
    ∃ C, ∀ s ∈ p.stmts, StmtOK hA p.procs.length s C :=
  exists_uniform (P := fun s C => StmtOK hA p.procs.length s C)
    (fun s _ _ hC h => StmtOK.mono h hC) p.stmts
    (fun s _ => exists_stmtOK hA _ s)

end Compile

end IntegerFactorization.Model
