import IntegerFactorization.Model.Compile.SimExec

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

/-- **Simulation theorem.** For every statement `s` of the program, every finished run of `s`
under `exec` is matched by a run of the compiled code: same coins, the frame invariant is
preserved with the same saved context `ctx`, time within a constant factor, space within a
constant factor above the saved context.

Proof: the constant is the maximum over the finite list `p.stmts` of the constants of
`sim_atomic`, `sim_cond`, `exists_callPreCode`, `exists_callPostCode`, and of
`Prog.exists_size_le_space`. Then induction on the fuel, following the equations of `exec`
(as in `exec_mono`): `seq`, `ite`, `while` compose by the rules of `Run`; for `call`, the callee
runs with context `(encFrame fr).reverse ++ ctx`, whose length `fr.size + 1 + |ctx|` is what
`exec` accounts for by `fr.size + o.space`.

Generalised (2026-11-27, hypothesis added): `ctx = [] ∨ ctx.head? = some Sym.endF` (the
hypothesis of `exists_callPostCode`; it holds for the callee context
`(encFrame fr).reverse ++ ctx`, and `sim_run` starts with `ctx = []`). The original statement
could not be proved from the (corrected) `exists_callPostCode`; can be undone only with it. -/
theorem sim_exec (hA : AKSMachineSpec A) (p : Prog) : ∃ C : ℕ, 0 < C ∧
    ∀ (ω : ℕ → Bool) (fuel : ℕ) (s : Stmt) (fr : Frame) (pos : ℕ) (o : Outcome),
      s ∈ p.stmts → exec p.procs ω fuel s fr pos = some o →
      ∀ (ctx : List (Sym A)) (c : MCfg A), (ctx = [] ∨ ctx.head? = some Sym.endF) →
        Rep A ctx fr c →
        ∃ c' t sp, Run (smProcs hA p) ω (compS hA p.procs.length s) c pos c' o.pos t sp ∧
          Rep A ctx o.fr c' ∧ t + 1 ≤ C * o.time ∧ sp ≤ ctx.length + C * o.space := by
  obtain ⟨C₀, hC₀⟩ := exists_stmtsOK hA p
  exact ⟨2 * C₀ + 5, by omega, fun ω fuel s fr pos o hs h ctx c hctx hc =>
    (sim_exec_aux hA p C₀ _ hC₀ le_rfl ω fuel s fr pos o hs h ctx c hctx hc).1⟩

theorem Prog.run_exec (p : Prog) (input : List ℤ) (ω : ℕ → Bool) (r : Result)
    (h : p.run input ω = some r) :
    ∃ (fuel : ℕ) (o : Outcome), exec p.procs ω fuel (p.procs.getD p.main .skip) ⟨input, []⟩ 0 =
      some o ∧ r = ⟨o.fr.getAr 0, o.time, o.space⟩ := by
  unfold Prog.run at h
  split_ifs at h with hH
  · unfold Prog.runFuel at h
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨_, o, ho, rfl⟩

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
  obtain ⟨Cs, hCs, hsim⟩ := sim_exec hA p
  obtain ⟨Ci, hi⟩ := (exists_initCode A).choose_spec
  obtain ⟨Co, ho⟩ := (exists_outCode A).choose_spec
  refine ⟨(Ci + Cs + 3 * Co + Co * Cs + 5) + (Ci + Cs + Co + 1), by omega, ?_⟩
  intro N ω r hr
  obtain ⟨fuel, o, hexec, rfl⟩ := Prog.run_exec p _ ω r hr
  have hb := getD_mem_stmts p p.main
  set fr₀ : Frame := ⟨[(N : ℤ)], []⟩ with hfr₀
  have hsz₀ : fr₀.size = Nat.size N + 2 := by
    simp [hfr₀, Frame.size, Frame.listSize, bitlen]
  -- the initial phase
  obtain ⟨c₁, t₁, s₁, hr₁, hq₁, ht₁, hs₁⟩ :=
    hi N ((smProgram hA p).initCfg N) rfl (smProcs hA p) ω 0
  -- the body of `main`
  obtain ⟨c₂, t₂, s₂, hr₂, hq₂, ht₂, hs₂⟩ :=
    hsim ω fuel _ fr₀ 0 o hb hexec [] c₁ (Or.inl rfl) hq₁
  obtain ⟨t₃, s₃, hr₃, ht₃, hs₃⟩ := callCode_run hA p p.main hr₂
  -- the output phase
  obtain ⟨c₄, t₄, s₄, hr₄, hq₄, ht₄, hs₄⟩ := ho o.fr c₂ hq₂ (smProcs hA p) ω o.pos
  refine ⟨c₄, o.pos, t₁ + (t₃ + t₄ + 1) + 1, max s₁ (max s₃ s₄), ?_, ?_, ?_, ?_⟩
  · show Run (smProcs hA p) ω ((smProcs hA p).getD p.procs.length (.op id)) _ _ _ _ _ _
    rw [smProcs_main]
    exact Run.seq hr₁ (Run.seq hr₃ hr₄)
  · simpa using hq₄
  · set sN := Nat.size N with hsN
    have hof := exec_fr_size_le_space hexec
    have hot := exec_time_pos hexec
    have hsz1 := (Run.size_le hr₂).1
    have hs1 := hq₁.size_eq
    have hs2 := hq₂.size_eq
    simp only [List.length_nil, Nat.zero_add] at hs1 hs2
    set W := o.time + sN + 1 with hW
    have hW1 : 1 ≤ W := by omega
    have hfs : o.fr.size + 1 ≤ (3 + Cs) * W := by
      have : Cs * o.time ≤ Cs * W := Nat.mul_le_mul_left _ (by omega)
      nlinarith only [this, hsz1, hs1, hs2, hsz₀, ht₂, hW]
    have e1 : Ci * (sN + 1) ≤ Ci * W := Nat.mul_le_mul_left _ (by omega)
    have e2 : Cs * o.time ≤ Cs * W := Nat.mul_le_mul_left _ (by omega)
    have e3 : Co * (o.fr.size + 1) ≤ Co * ((3 + Cs) * W) := Nat.mul_le_mul_left _ hfs
    have e4 : (Ci + Cs + 3 * Co + Co * Cs + 5) * W ≤
        ((Ci + Cs + 3 * Co + Co * Cs + 5) + (Ci + Cs + Co + 1)) * W :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    nlinarith only [ht₁, ht₂, ht₃, ht₄, e1, e2, e3, e4, hW1]
  · set sN := Nat.size N with hsN
    have hof := exec_fr_size_le_space hexec
    set W := o.space + sN + 1 with hW
    have hW1 : 1 ≤ W := by omega
    have e1 : Ci * (sN + 1) ≤ Ci * W := Nat.mul_le_mul_left _ (by omega)
    have e2 : Cs * o.space ≤ Cs * W := Nat.mul_le_mul_left _ (by omega)
    have e3 : Co * (o.fr.size + 1) ≤ Co * W := Nat.mul_le_mul_left _ (by omega)
    have e4 : (Ci + Cs + Co + 1) * W ≤
        ((Ci + Cs + 3 * Co + Co * Cs + 5) + (Ci + Cs + Co + 1)) * W :=
      Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    simp only [List.length_nil, Nat.zero_add] at hs₂
    refine max_le ?_ (max_le ?_ ?_)
    · nlinarith only [hs₁, e1, e4, hW1, Nat.zero_le Cs, Nat.zero_le Co]
    · nlinarith only [hs₃, hs₂, e2, e4, hW1, Nat.zero_le Ci, Nat.zero_le Co]
    · nlinarith only [hs₄, e3, e4, hW1, Nat.zero_le Ci, Nat.zero_le Cs]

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
  obtain ⟨A, hA⟩ := hA
  obtain ⟨C, hC, hrun⟩ := sim_run hA p
  refine ⟨(smProgram hA p).toLV, C, (smProgram hA p).coinTime, hC, ?_⟩
  intro N _ hhalt
  -- on every coin sequence, the compiled program simulates the run on the resampled coins
  have key : ∀ ω, ∃ (r : Result) (c' : MCfg A) (pos' T S : ℕ),
      p.run [(N : ℤ)] ((smProgram hA p).resample N ω) = some r ∧
      Run (smProgram hA p).procs ((smProgram hA p).resample N ω)
        ((smProgram hA p).body (smProgram hA p).main) ((smProgram hA p).initCfg N) 0 c' pos' T S ∧
      c'.stk .out = (encodeOut r.out).map Sym.o ∧
      T + 1 ≤ C * (r.time + Nat.size N + 1) ∧ S ≤ C * (r.space + Nat.size N + 1) := by
    intro ω
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (hhalt ((smProgram hA p).resample N ω))
    obtain ⟨c', pos', T, S, h1, h2, h3, h4⟩ := hrun N _ r hr
    exact ⟨r, c', pos', T, S, hr, h1, h2, h3, h4⟩
  have hfin : ∀ ω, (smProgram hA p).toLV.time N ω ≠ ⊤ := by
    intro ω
    obtain ⟨r, c', pos', T, S, -, h1, -⟩ := key ω
    rw [((smProgram hA p).toLV_sim N ω h1).1]
    exact ENat.coe_ne_top _
  refine ⟨(smProgram hA p).coinTime_selection N hfin, fun ω => ?_⟩
  obtain ⟨r, c', pos', T, S, hr, h1, h2, h3, h4⟩ := key ω
  obtain ⟨ht, hs, hst⟩ := (smProgram hA p).toLV_sim N ω h1
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · rw [ht]
    exact_mod_cast h3
  · refine hs.trans ?_
    exact_mod_cast h4
  · intro t hh
    have hs' := hst t hh
    have e : ((smProgram hA p).toLV.cfg N ω t).stk (some Stk.out) = c'.stk .out := hs' .out
    show (((smProgram hA p).toLV.cfg N ω t).stk (some Stk.out)).map
      (smProgram hA p).outDec = _
    rw [e, h2]
    simp [List.map_map, Function.comp_def, smProgram]

end IntegerFactorization.Model
