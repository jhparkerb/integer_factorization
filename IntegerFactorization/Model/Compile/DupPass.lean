import IntegerFactorization.Model.Compile.OutPass

/-!
# Copying cells: `dupThrough`

Moves cells from `src` to two destinations at once (one cell stays on `src`'s side as a
copy), through the first cell satisfying `stop`. Used to copy a block of the frame onto the
evaluation stack while restoring it.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-- One cell moved from `src` to both `d1` and `d2`; the cell is left in `buf 0`. -/
def stepDup (src d1 d2 : Stk A) : Code A :=
  .seq (.pop src fun r y => r.setBuf 0 y)
    (.seq (.push d1 fun r => (r.buf 0).getD .b0) (.push d2 fun r => (r.buf 0).getD .b0))

theorem stepDup_sp (src d1 d2 : Stk A) (h1 : src ≠ d1) (h2 : src ≠ d2) (h3 : d1 ≠ d2)
    (c : MCfg A) (x : Sym A) (rest : List (Sym A)) (hs : c.stk src = x :: rest) :
    Sp A (stepDup src d1 d2) c
      (fun c' => c'.stk = Function.update (Function.update (Function.update c.stk src rest)
          d1 (x :: c.stk d1)) d2 (x :: c.stk d2) ∧
        c'.reg = c.reg.setBuf 0 (some x) ∧ c'.size = c.size + 1) (1 + (1 + 1 + 1) + 1)
      (c.size + 1) := by
  have hp := popBuf_sp src c x rest hs
  unfold stepDup
  refine Sp.seq (T₁ := 1) (T₂ := 1 + 1 + 1) (S₂ := c.size + 1) hp
    (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_) |>.mono (fun c' h => h) le_rfl (by simp)
  have hb : (c₁.reg.buf 0).getD .b0 = x := by simp [h1b]
  have hp1 : Sp A (.push d1 fun r => (r.buf 0).getD .b0) c₁
      (fun c₂ => c₂.stk = Function.update c₁.stk d1 (x :: c₁.stk d1) ∧ c₂.reg = c₁.reg ∧
        c₂.size = c₁.size + 1) 1 (c.size + 1) := by
    refine (Sp.push' d1 (fun r => (r.buf 0).getD .b0) c₁ (c.size + 1) (by omega)).mono
      (fun c₂ hc₂ => ?_) le_rfl le_rfl
    subst hc₂
    have := size_push c₁ c₁.reg d1 ((c₁.reg.buf 0).getD .b0)
    rw [hb] at this ⊢
    exact ⟨rfl, rfl, this⟩
  have hp2 : ∀ c₂ : MCfg A, (c₂.stk = Function.update c₁.stk d1 (x :: c₁.stk d1) ∧
      c₂.reg = c₁.reg ∧ c₂.size = c₁.size + 1) →
      Sp A (.push d2 fun r => (r.buf 0).getD .b0) c₂
        (fun c' => c'.stk = Function.update (Function.update (Function.update c.stk src rest)
          d1 (x :: c.stk d1)) d2 (x :: c.stk d2) ∧
        c'.reg = c.reg.setBuf 0 (some x) ∧ c'.size = c.size + 1) 1 (c.size + 1) := by
    rintro c₂ ⟨h2a, h2b, h2c⟩
    refine (Sp.push' d2 (fun r => (r.buf 0).getD .b0) c₂ (c.size + 1) (by omega)).mono
      (fun c' hc' => ?_) le_rfl le_rfl
    subst hc'
    have := size_push c₂ c₂.reg d2 ((c₂.reg.buf 0).getD .b0)
    have hb2 : (c₂.reg.buf 0).getD .b0 = x := by rw [h2b]; exact hb
    rw [hb2] at this ⊢
    refine ⟨?_, ?_, by omega⟩
    · simp only [h2a, h1a, Function.update_self]
      simp [Function.update_apply, h1, h2, h3, h1.symm, h2.symm, h3.symm]
    · simp [h2b, h1b]
  exact (Sp.seq (T₁ := 1) (T₂ := 1) (S₂ := c.size + 1) hp1 hp2).mono (fun c' h => h) le_rfl
    (by simp)

/-- The loop that copies cells from `src` to `d1` and `d2` through the first cell satisfying
`stop`. -/
def dupLoop (src d1 d2 : Stk A) (stop : Sym A → Bool) : Code A :=
  .while (fun r => r.flag 0)
    (.seq (stepDup src d1 d2)
      (.op fun r => r.setFlag 0 (match r.buf 0 with | some x => !stop x | none => false)))

theorem dupStepFlag_sp (src d1 d2 : Stk A) (h1 : src ≠ d1) (h2 : src ≠ d2) (h3 : d1 ≠ d2)
    (stop : Sym A → Bool) (c : MCfg A) (x : Sym A) (rest : List (Sym A))
    (hs : c.stk src = x :: rest) :
    Sp A (.seq (stepDup src d1 d2)
      (.op fun r => r.setFlag 0 (match r.buf 0 with | some x => !stop x | none => false))) c
      (fun c' => c'.stk = Function.update (Function.update (Function.update c.stk src rest)
          d1 (x :: c.stk d1)) d2 (x :: c.stk d2) ∧
        c'.reg.flag 0 = !stop x ∧ c'.size = c.size + 1) (5 + 1 + 1) (c.size + 1) :=
  Sp.seq (T₁ := 1 + (1 + 1 + 1) + 1) (T₂ := 1) (S₁ := c.size + 1) (S₂ := c.size + 1)
    (stepDup_sp src d1 d2 h1 h2 h3 c x rest hs) (fun c₁ ⟨h1a, h1b, h1c⟩ =>
    (Sp.op _ c₁).mono (fun c' hc' => by
      subst hc'
      refine ⟨h1a, ?_, h1c⟩
      change (c₁.reg.setFlag 0 _).flag 0 = _
      rw [h1b]; simp) le_rfl (by omega)) |>.mono (fun c' h => h) le_rfl (by simp)

theorem dupLoop_sp (src d1 d2 : Stk A) (h1 : src ≠ d1) (h2 : src ≠ d2) (h3 : d1 ≠ d2)
    (stop : Sym A → Bool) :
    ∀ (ys : List (Sym A)), (∀ x ∈ ys, stop x = false) → ∀ (s : Sym A), stop s = true →
    ∀ (rest : List (Sym A)) (c : MCfg A), c.stk src = ys ++ s :: rest → c.reg.flag 0 = true →
    Sp A (dupLoop src d1 d2 stop) c
      (fun c' => c'.stk = Function.update (Function.update (Function.update c.stk src rest)
          d1 ((ys ++ [s]).reverse ++ c.stk d1)) d2 ((ys ++ [s]).reverse ++ c.stk d2) ∧
        c'.size = c.size + (ys.length + 1)) (8 * ys.length + 9) (c.size + ys.length + 1) := by
  intro ys
  induction ys with
  | nil =>
    intro _ s hs rest c hc hf
    have hb := dupStepFlag_sp src d1 d2 h1 h2 h3 stop c s rest (by simpa using hc)
    have hl : ∀ c₁ : MCfg A, (c₁.stk = Function.update (Function.update
        (Function.update c.stk src rest) d1 (s :: c.stk d1)) d2 (s :: c.stk d2) ∧
        c₁.reg.flag 0 = !stop s ∧ c₁.size = c.size + 1) →
        Sp A (dupLoop src d1 d2 stop) c₁ (fun c' => c'.stk = Function.update (Function.update
          (Function.update c.stk src rest) d1 (s :: c.stk d1)) d2 (s :: c.stk d2) ∧
          c'.size = c.size + 1) 1 (c.size + 1) := by
      rintro c₁ ⟨h1a, h1b, h1c⟩
      refine (Sp.whileF (cnd := fun r => r.flag 0) (body := _) (c := c₁)
        (by simp [h1b, hs])).mono (fun c' hc' => ?_) le_rfl (by omega)
      subst hc'; exact ⟨h1a, h1c⟩
    refine (Sp.whileT (cnd := fun r => r.flag 0) hf hb hl).mono ?_ (by simp) (by simp)
    intro c' ⟨h1', h2'⟩
    exact ⟨by simpa using h1', by simpa using h2'⟩
  | cons y ys ih =>
    intro hys s hs rest c hc hf
    have hy : stop y = false := hys y (by simp)
    have hb := dupStepFlag_sp src d1 d2 h1 h2 h3 stop c y (ys ++ s :: rest) (by simpa using hc)
    have hl : ∀ c₁ : MCfg A, (c₁.stk = Function.update (Function.update
        (Function.update c.stk src (ys ++ s :: rest)) d1 (y :: c.stk d1)) d2 (y :: c.stk d2) ∧
        c₁.reg.flag 0 = !stop y ∧ c₁.size = c.size + 1) →
        Sp A (dupLoop src d1 d2 stop) c₁ (fun c' => c'.stk = Function.update (Function.update
          (Function.update c.stk src rest) d1 (((y :: ys) ++ [s]).reverse ++ c.stk d1)) d2
          (((y :: ys) ++ [s]).reverse ++ c.stk d2) ∧
          c'.size = c.size + ((y :: ys).length + 1)) (8 * ys.length + 9)
          (c.size + ys.length + 2) := by
      rintro c₁ ⟨h1a, h1b, h1c⟩
      have := ih (fun x hx => hys x (by simp [hx])) s hs rest c₁
        (by simp [h1a, Function.update_of_ne h1, Function.update_of_ne h1.symm,
          Function.update_of_ne h2]) (by simp [h1b, hy])
      refine this.mono (fun c' ⟨h2', h3'⟩ => ⟨?_, by simp only [List.length_cons]; omega⟩)
        le_rfl (by omega)
      rw [h2']
      funext k
      by_cases hk1 : k = src
      · subst hk1; simp [h1a, h1, h2]
      · by_cases hk2 : k = d1
        · subst hk2; simp [h1a, h1.symm, h3, h3.symm]
        · by_cases hk3 : k = d2
          · subst hk3; simp [h1a, h2.symm, h3, h3.symm, h3]
          · simp [h1a, hk1, hk2, hk3]
    refine (Sp.whileT (cnd := fun r => r.flag 0) hf hb hl).mono (fun c' h => h) ?_ ?_
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

/-- Copy cells from `src` to `d1` and `d2` through the first cell satisfying `stop`
(inclusive); `src` loses them. -/
def dupThrough (src d1 d2 : Stk A) (stop : Sym A → Bool) : Code A :=
  .seq (.op fun r => r.setFlag 0 true) (dupLoop src d1 d2 stop)

theorem dupThrough_sp (src d1 d2 : Stk A) (h1 : src ≠ d1) (h2 : src ≠ d2) (h3 : d1 ≠ d2)
    (stop : Sym A → Bool) (ys : List (Sym A)) (hys : ∀ x ∈ ys, stop x = false) (s : Sym A)
    (hs : stop s = true) (rest : List (Sym A)) (c : MCfg A) (hc : c.stk src = ys ++ s :: rest) :
    Sp A (dupThrough src d1 d2 stop) c
      (fun c' => c'.stk = Function.update (Function.update (Function.update c.stk src rest)
          d1 ((ys ++ [s]).reverse ++ c.stk d1)) d2 ((ys ++ [s]).reverse ++ c.stk d2) ∧
        c'.size = c.size + (ys.length + 1)) (8 * ys.length + 11) (c.size + ys.length + 1) := by
  have hf : (⟨(fun r : Reg A => r.setFlag 0 true) c.reg, c.stk⟩ : MCfg A).reg.flag 0 = true := by
    show (c.reg.setFlag 0 true).flag 0 = true
    simp
  have h := dupLoop_sp src d1 d2 h1 h2 h3 stop ys hys s hs rest
    (⟨(fun r : Reg A => r.setFlag 0 true) c.reg, c.stk⟩ : MCfg A) hc hf
  have hsz : (⟨(fun r : Reg A => r.setFlag 0 true) c.reg, c.stk⟩ : MCfg A).size = c.size := rfl
  rw [hsz] at h
  exact (Sp.op_seq _ (h.mono (fun c' h => h) le_rfl le_rfl) (by omega)).mono (fun c' h => h)
    (by omega) le_rfl

end Compile

end IntegerFactorization.Model
