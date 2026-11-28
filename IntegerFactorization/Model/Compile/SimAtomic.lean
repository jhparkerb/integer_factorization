import IntegerFactorization.Model.Compile.SimDefs

/-!
# Simulation of the atomic statements and of conditions

Design note `docs/design/compile.md`, §6: `sim_atomic` (one case per atomic constructor, each a
composition of the `exists_…` specifications of `Layout.lean`) and `sim_cond`.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

theorem Frame.size_pos (fr : Frame) : 1 ≤ fr.size := by
  unfold Frame.size Frame.listSize
  omega

theorem Rep.size_eq {ctx : List (Sym A)} {fr : Frame} {c : MCfg A} (h : Rep A ctx fr c) :
    c.size = ctx.length + (fr.size + 1) := by
  have := RepE.size_eq h
  simp only [List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero] at this
  rw [this, length_encFrame]

theorem RepE.size_eq1 {ctx : List (Sym A)} {fr : Frame} {v : ℤ} {c : MCfg A}
    (h : RepE A ctx fr [v] c) : c.size = ctx.length + (fr.size + 1) + (bitlen v + 1) := by
  have := RepE.size_eq h
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, length_encInt] at this
  rw [this, length_encFrame]

/-- **Per-constructor lemma, in the form of an upper-bound predicate** (monotone in `C`). -/
def AtomSpec (hA : AKSMachineSpec A) (n : ℕ) (s : Stmt) (C : ℕ) : Prop :=
  ∀ (procs : List Stmt) (procs' : List (Code A)) (ω : ℕ → Bool) (fuel : ℕ) (fr : Frame)
    (pos : ℕ) (o : Outcome), exec procs ω fuel s fr pos = some o →
    ∀ (ctx : List (Sym A)) (c : MCfg A), Rep A ctx fr c →
      ∃ c' t sp, Run procs' ω (compS hA n s) c pos c' o.pos t sp ∧ Rep A ctx o.fr c' ∧
        t + 1 ≤ C * o.time ∧ sp ≤ ctx.length + C * o.space

theorem AtomSpec.mono {hA : AKSMachineSpec A} {n : ℕ} {s : Stmt} {C C' : ℕ}
    (h : AtomSpec hA n s C) (hC : C ≤ C') : AtomSpec hA n s C' := by
  intro procs procs' ω fuel fr pos o he ctx c hc
  obtain ⟨c', t, sp, hr, hq, ht, hs⟩ := h procs procs' ω fuel fr pos o he ctx c hc
  exact ⟨c', t, sp, hr, hq, ht.trans (Nat.mul_le_mul_right _ hC),
    hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hC) _)⟩

/-- `exec` of an atomic statement does not depend on the fuel (as long as it is positive). -/
theorem exec_fuel_pos {procs : List Stmt} {ω : ℕ → Bool} {fuel : ℕ} {s : Stmt} {fr : Frame}
    {pos : ℕ} {o : Outcome} (h : exec procs ω fuel s fr pos = some o) :
    ∃ f, fuel = f + 1 := by
  cases fuel with
  | zero => simp [exec] at h
  | succ f => exact ⟨f, rfl⟩

theorem atom_skip (hA : AKSMachineSpec A) (n : ℕ) : AtomSpec hA n .skip 2 := by
  intro procs procs' ω fuel fr pos o he ctx c hc
  obtain ⟨f, rfl⟩ := exec_fuel_pos he
  simp only [exec, Option.some.injEq] at he
  subst he
  have h1 := Frame.size_pos fr
  refine ⟨⟨id c.reg, c.stk⟩, 1, c.size, Run.op id c pos, hc, ?_, ?_⟩
  · simp only; omega
  · simp only; rw [hc.size_eq]; omega

/-- A single `Sp` piece of code whose charge is `C * (fr.size + 1)` and which leaves the frame
changed to `fr'`: the cases `pop`, `clear`. -/
theorem atom_single (hA : AKSMachineSpec A) (n : ℕ) (s : Stmt) (code : Code A)
    (hcode : compS hA n s = code) (C : ℕ) (fr' : Frame → Frame)
    (hsp : ∀ (ctx : List (Sym A)) (fr : Frame) (c : MCfg A), Rep A ctx fr c →
      Sp A code c (Rep A ctx (fr' fr)) (C * (fr.size + 1)) (ctx.length + C * (fr.size + 1)))
    (hex : ∀ (procs : List Stmt) (ω : ℕ → Bool) (fuel : ℕ) (fr : Frame) (pos : ℕ) (o : Outcome),
      exec procs ω fuel s fr pos = some o →
      o = ⟨fr' fr, pos, fr.size + 1, max fr.size (fr' fr).size⟩) :
    AtomSpec hA n s (2 * C + 1) := by
  intro procs procs' ω fuel fr pos o he ctx c hc
  have ho := hex procs ω fuel fr pos o he
  subst ho
  obtain ⟨c', t, sp, hr, hq, ht, hs⟩ := hsp ctx fr c hc procs' ω pos
  rw [← hcode] at hr
  have h1 := Frame.size_pos fr
  refine ⟨c', t, sp, hr, hq, ?_, ?_⟩
  · simp only
    nlinarith only [ht, h1]
  · simp only
    have : fr.size ≤ max fr.size (fr' fr).size := le_max_left _ _
    nlinarith only [hs, h1, this, Nat.zero_le C]

theorem atom_pop (hA : AKSMachineSpec A) (n arr : ℕ) : ∃ C, AtomSpec hA n (.pop arr) C := by
  obtain ⟨C, h⟩ := (exists_popArrCode A arr).choose_spec
  refine ⟨_, atom_single hA n _ _ rfl C (fun fr => fr.setAr arr (fr.getAr arr).dropLast) h ?_⟩
  intro procs ω fuel fr pos o he
  obtain ⟨f, rfl⟩ := exec_fuel_pos he
  simp only [exec, Option.some.injEq] at he
  exact he.symm

theorem atom_clear (hA : AKSMachineSpec A) (n arr : ℕ) : ∃ C, AtomSpec hA n (.clear arr) C := by
  obtain ⟨C, h⟩ := (exists_clearArrCode A arr).choose_spec
  refine ⟨_, atom_single hA n _ _ rfl C (fun fr => fr.setAr arr []) h ?_⟩
  intro procs ω fuel fr pos o he
  obtain ⟨f, rfl⟩ := exec_fuel_pos he
  simp only [exec, Option.some.injEq] at he
  exact he.symm

theorem atom_coin (hA : AKSMachineSpec A) (n x : ℕ) : ∃ C, AtomSpec hA n (.coin x) C := by
  obtain ⟨C, h⟩ := (exists_coinCode A x).choose_spec
  refine ⟨2 * C + 1, ?_⟩
  intro procs procs' ω fuel fr pos o he ctx c hc
  obtain ⟨f, rfl⟩ := exec_fuel_pos he
  simp only [exec, Option.some.injEq] at he
  subst he
  obtain ⟨c', t, sp, hr, hq, ht, hs⟩ := h procs' ω pos ctx fr c hc
  have h1 := Frame.size_pos fr
  refine ⟨c', t, sp, hr, hq, ?_, ?_⟩
  · simp only
    nlinarith only [ht, h1]
  · simp only
    have : fr.size ≤ max fr.size (fr.setSc x (if ω pos then 1 else 0)).size := le_max_left _ _
    nlinarith only [hs, h1, this, Nat.zero_le C]

/-- Statements of the form "evaluate `e`, then a single pass storing the value": `assign`,
`push`. -/
theorem atom_evalK (hA : AKSMachineSpec A) (n : ℕ) (s : Stmt) (e : Expr) (code2 : Code A)
    (hcode : compS hA n s = .seq (evalCode A e) code2) (fr' : Frame → ℤ → Frame) (Cs : ℕ)
    (hsp : ∀ (ctx : List (Sym A)) (fr : Frame) (v : ℤ) (c : MCfg A), RepE A ctx fr [v] c →
      Sp A code2 c (Rep A ctx (fr' fr v)) (Cs * (fr.size + bitlen v + 1))
        (ctx.length + Cs * (fr.size + bitlen v + 1)))
    (hex : ∀ (procs : List Stmt) (ω : ℕ → Bool) (fuel : ℕ) (fr : Frame) (pos : ℕ)
      (o : Outcome), exec procs ω fuel s fr pos = some o →
      o = ⟨fr' fr (evalE fr e), pos, fr.size + 1 + costE fr e,
        max fr.size (fr' fr (evalE fr e)).size⟩) :
    ∃ C, AtomSpec hA n s C := by
  obtain ⟨Ce, he⟩ := (exists_evalCode A e).choose_spec
  obtain ⟨k, hk⟩ := exists_bitlen_evalE_le e
  refine ⟨(Ce + Cs + 2) + 2 * (Ce + 1) + 2 * Cs * (k + 1), ?_⟩
  intro procs procs' ω fuel fr pos o hexec ctx c hc
  have hex' := hex procs ω fuel fr pos o hexec
  subst hex'
  have h1 := he ctx fr [] c hc
  have key : Sp A (.seq (evalCode A e) code2) c (Rep A ctx (fr' fr (evalE fr e)))
      (Ce * (fr.size + 1 + costE fr e) + Cs * (fr.size + bitlen (evalE fr e) + 1) + 1)
      (max (c.size + Ce * (fr.size + 1)) (ctx.length + Cs * (fr.size + bitlen (evalE fr e) + 1))) :=
    Sp.seq h1 (fun c₁ h₁ => hsp ctx fr _ c₁ h₁)
  obtain ⟨c', t, sp, hr, hq, ht, hsp'⟩ := key procs' ω pos
  rw [← hcode] at hr
  have hF := Frame.size_pos fr
  have hb := bitlen_evalE_le_costE fr e
  have hb2 := hk fr
  have hcs := hc.size_eq
  refine ⟨c', t, sp, hr, hq, ?_, ?_⟩
  · simp only
    have e1 : Cs * (fr.size + bitlen (evalE fr e) + 1) ≤ Cs * (fr.size + 1 + costE fr e) :=
      Nat.mul_le_mul_left _ (by omega)
    have e2 : (Ce + Cs + 2) * (fr.size + 1 + costE fr e) ≤
        ((Ce + Cs + 2) + 2 * (Ce + 1) + 2 * Cs * (k + 1)) * (fr.size + 1 + costE fr e) :=
      Nat.mul_le_mul_right _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    nlinarith only [ht, e1, e2, hF, Nat.zero_le (costE fr e), Nat.zero_le Ce, Nat.zero_le Cs]
  · simp only
    have s1 : (Ce + 1) * (fr.size + 1) ≤ 2 * (Ce + 1) * fr.size := by nlinarith only [hF]
    have s2 : Cs * (fr.size + bitlen (evalE fr e) + 1) ≤ 2 * Cs * (k + 1) * fr.size := by
      have : fr.size + bitlen (evalE fr e) + 1 ≤ 2 * (k + 1) * fr.size := by
        nlinarith only [hF, hb2, Nat.zero_le k]
      nlinarith only [Nat.mul_le_mul_left Cs this]
    have s3 : (2 * (Ce + 1) + 2 * Cs * (k + 1)) * fr.size ≤
        ((Ce + Cs + 2) + 2 * (Ce + 1) + 2 * Cs * (k + 1)) *
          (max fr.size (fr' fr (evalE fr e)).size) :=
      Nat.mul_le_mul (by omega) (le_max_left _ _)
    have : sp ≤ ctx.length + (2 * (Ce + 1) + 2 * Cs * (k + 1)) * fr.size := by
      rcases le_max_iff.1 (hsp'.trans_eq rfl) with h | h
      · nlinarith only [h, s1, hcs, Nat.zero_le (2 * Cs * (k + 1) * fr.size)]
      · nlinarith only [h, s2, Nat.zero_le (2 * (Ce + 1) * fr.size)]
    omega

theorem atom_assign (hA : AKSMachineSpec A) (n x : ℕ) (e : Expr) :
    ∃ C, AtomSpec hA n (.assign x e) C := by
  obtain ⟨Cs, hs⟩ := (exists_storeScCode A x).choose_spec
  refine atom_evalK hA n _ e (storeScCode A x) rfl (fun fr v => fr.setSc x v) Cs hs ?_
  intro procs ω fuel fr pos o he
  obtain ⟨f, rfl⟩ := exec_fuel_pos he
  simp only [exec, Option.some.injEq] at he
  exact he.symm

theorem atom_push (hA : AKSMachineSpec A) (n arr : ℕ) (e : Expr) :
    ∃ C, AtomSpec hA n (.push arr e) C := by
  obtain ⟨Cs, hs⟩ := (exists_pushArrCode A arr).choose_spec
  refine atom_evalK hA n _ e (pushArrCode A arr) rfl
    (fun fr v => fr.setAr arr (fr.getAr arr ++ [v])) Cs hs ?_
  intro procs ω fuel fr pos o he
  obtain ⟨f, rfl⟩ := exec_fuel_pos he
  simp only [exec, Option.some.injEq] at he
  exact he.symm

end Compile

end IntegerFactorization.Model
