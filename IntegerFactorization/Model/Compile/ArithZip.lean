import IntegerFactorization.Model.Compile.ArithKit

/-!
# The zip loop

One loop does every digit-serial pass of the arithmetic: pop one cell from each of `X`, `Y`
(`none` once a stack is empty), apply a register function `step`, push the (optional) outputs
onto `Z` and `T`. The loop runs while `flag 0` is set. `zipSem` is the list-level semantics.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-- A zip step: the register function and the two optional outputs read off the new register. -/
structure ZSpec (A : KTM) where
  step : Reg A → Reg A
  oz : Reg A → Option (Sym A)
  ot : Reg A → Option (Sym A)

/-- Push the optional output `f r` onto `k`. -/
def condPush (k : Stk A) (f : Reg A → Option (Sym A)) : Code A :=
  .ite (fun r => (f r).isSome) (.push k fun r => (f r).getD .b0) (.op id)

theorem condPush_sp (k : Stk A) (f : Reg A → Option (Sym A)) (c : MCfg A) :
    Sp A (condPush k f) c (fun c' => c'.reg = c.reg ∧
      c'.stk = Function.update c.stk k ((f c.reg).toList ++ c.stk k) ∧
      c'.size ≤ c.size + 1) 2 (c.size + 1) := by
  unfold condPush
  refine (Sp.ite (T := 1) (S := c.size + 1) ?_ ?_).mono (fun c' h => h) le_rfl le_rfl
  · intro h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
    refine (Sp.push k (fun r => (f r).getD .b0) c).mono (fun c' hc' => ?_) le_rfl le_rfl
    subst hc'
    refine ⟨rfl, ?_, ?_⟩
    · simp [hx]
    · rw [size_push]
  · intro h
    have hn : f c.reg = none := by simpa using h
    refine (Sp.op id c).mono (fun c' hc' => ?_) le_rfl (by omega)
    subst hc'
    refine ⟨rfl, ?_, Nat.le_succ _⟩
    simp [hn]

theorem popTo_sp (k : Stk A) (i : Fin 2) (c : MCfg A) :
    Sp A (.pop k fun r y => r.setBuf i y) c (fun c' => c'.reg = c.reg.setBuf i (c.stk k).head? ∧
      c'.stk = Function.update c.stk k (c.stk k).tail ∧ c'.size ≤ c.size) 1 c.size := by
  refine (Sp.pop k (fun r y => r.setBuf i y) c).mono (fun c' hc' => ?_) le_rfl le_rfl
  subst hc'
  refine ⟨rfl, rfl, ?_⟩
  have := size_update c (c.reg.setBuf i (c.stk k).head?) k (c.stk k).tail
  have h2 : (c.stk k).tail.length ≤ (c.stk k).length := by simp
  omega

/-- The register after one zip step. -/
def zipReg (st : ZSpec A) (r : Reg A) (xo yo : Option (Sym A)) : Reg A :=
  st.step ((r.setBuf 0 xo).setBuf 1 yo)

/-- One iteration of the loop. -/
def zipBody (X Y Z T : Stk A) (st : ZSpec A) : Code A :=
  .seq (.pop X fun r y => r.setBuf 0 y)
    (.seq (.pop Y fun r y => r.setBuf 1 y)
      (.seq (.op st.step) (.seq (condPush Z st.oz) (condPush T st.ot))))

theorem zipBody_sp (X Y Z T : Stk A) (hxy : X ≠ Y) (hxz : X ≠ Z) (hxt : X ≠ T) (hyz : Y ≠ Z)
    (hyt : Y ≠ T) (hzt : Z ≠ T) (st : ZSpec A) (c : MCfg A) :
    Sp A (zipBody X Y Z T st) c (fun c' =>
      c'.reg = zipReg st c.reg (c.stk X).head? (c.stk Y).head? ∧
      c'.stk X = (c.stk X).tail ∧ c'.stk Y = (c.stk Y).tail ∧
      c'.stk Z = (st.oz c'.reg).toList ++ c.stk Z ∧
      c'.stk T = (st.ot c'.reg).toList ++ c.stk T ∧
      (∀ k, k ≠ X → k ≠ Y → k ≠ Z → k ≠ T → c'.stk k = c.stk k) ∧ c'.size ≤ c.size + 2)
      11 (c.size + 2) := by
  unfold zipBody
  refine Sp.seq (T₁ := 1) (T₂ := 9) (S₂ := c.size + 2) (popTo_sp X 0 c)
    (fun c₁ ⟨h1r, h1s, h1z⟩ => ?_)
    |>.mono (fun c' h => h) (by omega) (by simp)
  refine Sp.seq (T₁ := 1) (T₂ := 7) (S₂ := c.size + 2) (popTo_sp Y 1 c₁)
    (fun c₂ ⟨h2r, h2s, h2z⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp; omega)
  have e3 : (⟨st.step c₂.reg, c₂.stk⟩ : MCfg A).size = c₂.size := rfl
  refine Sp.seq (T₁ := 1) (T₂ := 5) (S₂ := c.size + 2) (Sp.op st.step c₂)
    (fun c₃ h₃ => ?_) |>.mono (fun c' h => h) (by omega) (by simp; omega)
  subst h₃
  refine Sp.seq (T₁ := 2) (T₂ := 2) (S₂ := c.size + 2) (condPush_sp Z st.oz _)
    (fun c₄ ⟨h4r, h4s, h4z⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp; omega)
  refine (condPush_sp T st.ot c₄).mono (fun c₅ ⟨h5r, h5s, h5z⟩ => ?_) (by omega) (by omega)
  have hY : c₁.stk Y = c.stk Y := by rw [h1s]; exact Function.update_of_ne hxy.symm _ _
  have hr2 : c₂.reg = (c.reg.setBuf 0 (c.stk X).head?).setBuf 1 (c.stk Y).head? := by
    rw [h2r, h1r, hY]
  have hr4 : c₄.reg = zipReg st c.reg (c.stk X).head? (c.stk Y).head? := by
    rw [h4r]; show st.step c₂.reg = _; rw [hr2]; rfl
  have hr3 : st.step c₂.reg = zipReg st c.reg (c.stk X).head? (c.stk Y).head? := by
    rw [hr2]; rfl
  have hr5 : c₅.reg = c₄.reg := h5r
  rw [hr5] at h5r ⊢
  refine ⟨hr4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h5s, h4s, h2s, h1s, hxy, hxz, hxt, hxy.symm, hxz.symm, hxt.symm, hyz, hyt, hzt]
  · simp [h5s, h4s, h2s, h1s, hxy, hxz, hxt, hxy.symm, hxz.symm, hxt.symm, hyz, hyt, hzt,
      hyz.symm, hyt.symm, hzt.symm]
  · simp [h5s, h4s, h2s, h1s, hxy, hxz, hxt, hxy.symm, hxz.symm, hxt.symm, hyz, hyt, hzt,
      hyz.symm, hyt.symm, hzt.symm, hr4, hr3]
  · simp [h5s, h4s, h2s, h1s, hxy, hxz, hxt, hxy.symm, hxz.symm, hxt.symm, hyz, hyt, hzt,
      hyz.symm, hyt.symm, hzt.symm, hr4, hr3]
  · intro k hx hy hz ht
    simp [h5s, h4s, h2s, h1s, hx, hy, hz, ht]
  · omega

/-! ### The loop -/

/-- The result of a zip loop: remaining stacks, pushed cells (in order of pushing), register,
number of iterations. -/
structure ZRes (A : KTM) where
  xs : List (Sym A)
  ys : List (Sym A)
  zs : List (Sym A)
  ts : List (Sym A)
  r : Reg A
  iters : ℕ

/-- List-level semantics of the zip loop with fuel `n`, started with `flag 0` set. -/
def zipSem (st : ZSpec A) : ℕ → List (Sym A) → List (Sym A) → Reg A → Option (ZRes A)
  | 0, _, _, _ => none
  | n + 1, xs, ys, r =>
    let r1 := zipReg st r xs.head? ys.head?
    if r1.flag 0 then
      (zipSem st n xs.tail ys.tail r1).map fun s =>
        ⟨s.xs, s.ys, (st.oz r1).toList ++ s.zs, (st.ot r1).toList ++ s.ts, s.r, s.iters + 1⟩
    else some ⟨xs.tail, ys.tail, (st.oz r1).toList, (st.ot r1).toList, r1, 1⟩

/-- The loop (flag `0` is the loop condition). -/
def zipWhile (X Y Z T : Stk A) (st : ZSpec A) : Code A :=
  .while (fun r => r.flag 0) (zipBody X Y Z T st)

@[simp] theorem Option.toList_reverse' {α : Type} (o : Option α) : o.toList.reverse = o.toList := by
  cases o <;> rfl

theorem zipWhile_sp (X Y Z T : Stk A) (hxy : X ≠ Y) (hxz : X ≠ Z) (hxt : X ≠ T) (hyz : Y ≠ Z)
    (hyt : Y ≠ T) (hzt : Z ≠ T) (st : ZSpec A) :
    ∀ (n : ℕ) (c : MCfg A) (res : ZRes A), c.reg.flag 0 = true →
    zipSem st n (c.stk X) (c.stk Y) c.reg = some res →
    Sp A (zipWhile X Y Z T st) c (fun c' => c'.reg = res.r ∧ c'.stk X = res.xs ∧
      c'.stk Y = res.ys ∧ c'.stk Z = res.zs.reverse ++ c.stk Z ∧
      c'.stk T = res.ts.reverse ++ c.stk T ∧
      (∀ k, k ≠ X → k ≠ Y → k ≠ Z → k ≠ T → c'.stk k = c.stk k) ∧
      c'.size ≤ c.size + 2 * res.iters) (12 * res.iters + 1) (c.size + 2 * res.iters) := by
  intro n
  induction n with
  | zero => intro c res _ h; simp [zipSem] at h
  | succ n ih =>
    intro c res hf h
    have hb := zipBody_sp X Y Z T hxy hxz hxt hyz hyt hzt st c
    unfold zipSem at h
    by_cases hc : (zipReg st c.reg (c.stk X).head? (c.stk Y).head?).flag 0 = true
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
      have hl : ∀ c₁ : MCfg A, (c₁.reg = zipReg st c.reg (c.stk X).head? (c.stk Y).head? ∧
          c₁.stk X = (c.stk X).tail ∧ c₁.stk Y = (c.stk Y).tail ∧
          c₁.stk Z = (st.oz c₁.reg).toList ++ c.stk Z ∧
          c₁.stk T = (st.ot c₁.reg).toList ++ c.stk T ∧
          (∀ k, k ≠ X → k ≠ Y → k ≠ Z → k ≠ T → c₁.stk k = c.stk k) ∧ c₁.size ≤ c.size + 2) →
          Sp A (zipWhile X Y Z T st) c₁ (fun c' => c'.reg = s.r ∧ c'.stk X = s.xs ∧
            c'.stk Y = s.ys ∧
            c'.stk Z = ((st.oz (zipReg st c.reg (c.stk X).head? (c.stk Y).head?)).toList ++
              s.zs).reverse ++ c.stk Z ∧
            c'.stk T = ((st.ot (zipReg st c.reg (c.stk X).head? (c.stk Y).head?)).toList ++
              s.ts).reverse ++ c.stk T ∧
            (∀ k, k ≠ X → k ≠ Y → k ≠ Z → k ≠ T → c'.stk k = c.stk k) ∧
            c'.size ≤ c.size + 2 * (s.iters + 1)) (12 * s.iters + 1)
            (c.size + 2 * (s.iters + 1)) := by
        rintro c₁ ⟨h1r, h1x, h1y, h1z, h1t, h1k, h1s⟩
        have := ih c₁ s (by rw [h1r]; exact hc) (by rw [h1r, h1x, h1y]; exact hs)
        refine this.mono (fun c' ⟨q1, q2, q3, q4, q5, q6, q7⟩ => ⟨q1, q2, q3, ?_, ?_, ?_, ?_⟩)
          le_rfl (by omega)
        · rw [q4, h1z, List.reverse_append, ← h1r]; simp
        · rw [q5, h1t, List.reverse_append, ← h1r]; simp
        · intro k a b d e; rw [q6 k a b d e, h1k k a b d e]
        · omega
      have := Sp.whileT (cnd := fun r => r.flag 0) (by simpa using hf) hb hl
      refine this.mono (fun c' h => h) (by dsimp only; omega) (by simp only [max_le_iff]; omega)
    · have hc' : (zipReg st c.reg (c.stk X).head? (c.stk Y).head?).flag 0 = false := by
        simpa using hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte] at h
      cases h
      have hl : ∀ c₁ : MCfg A, (c₁.reg = zipReg st c.reg (c.stk X).head? (c.stk Y).head? ∧
          c₁.stk X = (c.stk X).tail ∧ c₁.stk Y = (c.stk Y).tail ∧
          c₁.stk Z = (st.oz c₁.reg).toList ++ c.stk Z ∧
          c₁.stk T = (st.ot c₁.reg).toList ++ c.stk T ∧
          (∀ k, k ≠ X → k ≠ Y → k ≠ Z → k ≠ T → c₁.stk k = c.stk k) ∧ c₁.size ≤ c.size + 2) →
          Sp A (zipWhile X Y Z T st) c₁ (fun c' =>
            c'.reg = zipReg st c.reg (c.stk X).head? (c.stk Y).head? ∧
            c'.stk X = (c.stk X).tail ∧
            c'.stk Y = (c.stk Y).tail ∧
            c'.stk Z = (st.oz (zipReg st c.reg (c.stk X).head? (c.stk Y).head?)).toList.reverse ++
              c.stk Z ∧
            c'.stk T = (st.ot (zipReg st c.reg (c.stk X).head? (c.stk Y).head?)).toList.reverse ++
              c.stk T ∧
            (∀ k, k ≠ X → k ≠ Y → k ≠ Z → k ≠ T → c'.stk k = c.stk k) ∧
            c'.size ≤ c.size + 2 * 1) 1 (c.size + 2) := by
        rintro c₁ ⟨h1r, h1x, h1y, h1z, h1t, h1k, h1s⟩
        refine (Sp.whileF (cnd := fun r => r.flag 0) (body := zipBody X Y Z T st) (c := c₁)
          (by rw [h1r]; simpa using hc)).mono (fun c' hc' => ?_) le_rfl (by omega)
        subst hc'
        refine ⟨h1r, h1x, h1y, ?_, ?_, h1k, by omega⟩
        · rw [h1z, ← h1r]; simp
        · rw [h1t, ← h1r]; simp
      have := Sp.whileT (cnd := fun r => r.flag 0) (by simpa using hf) hb hl
      refine this.mono (fun c' h => h) (by dsimp only; omega)
        (by dsimp only; simp only [max_le_iff]; omega)

end Compile

end IntegerFactorization.Model
