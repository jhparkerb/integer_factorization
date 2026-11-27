import IntegerFactorization.Model.Compile.PopPass

/-!
# The output phase

`outCode`: skip the scalars of the final frame, convert the entries of array `0` one by one
(most significant bit first, negatives give no bits, a separator after each) onto the work
stack `W 2`, and transfer them to the output stack with the symbol map `bit ↦ OutSym`.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-- Look at the top cell of `k` (leaving the stack unchanged) and set `flag 0` to `f` of it
(`false` on an empty stack). -/
def peekFlag (k : Stk A) (f : Sym A → Bool) : Code A :=
  .seq (.pop k fun r y => r.setBuf 0 y)
    (.seq (.push k fun r => (r.buf 0).getD .b0)
      (.op fun r => r.setFlag 0 (match r.buf 0 with | some x => f x | none => false)))

theorem peekFlag_sp (k : Stk A) (f : Sym A → Bool) (c : MCfg A) (x : Sym A)
    (rest : List (Sym A)) (hs : c.stk k = x :: rest) :
    Sp A (peekFlag k f) c
      (fun c' => c'.stk = c.stk ∧ c'.reg.flag 0 = f x ∧ c'.size = c.size) (1 + (1 + 1 + 1) + 1)
      c.size := by
  unfold peekFlag
  have h1 := popBuf_sp k c x rest hs
  refine Sp.seq (T₁ := 1) (T₂ := 1 + 1 + 1) (S₂ := c.size) h1
    (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_) |>.mono (fun c' h => h) le_rfl (by simp)
  have hp : Sp A (.push k fun r => (r.buf 0).getD .b0) c₁
      (fun c₂ => c₂.stk = c.stk ∧ c₂.reg.buf 0 = some x ∧ c₂.size = c.size) 1 c.size := by
    refine (Sp.push' k (fun r => (r.buf 0).getD .b0) c₁ c.size (by omega)).mono
      (fun c₂ hc₂ => ?_) le_rfl le_rfl
    subst hc₂
    have := size_push c₁ c₁.reg k ((c₁.reg.buf 0).getD .b0)
    refine ⟨?_, ?_, ?_⟩
    · simp [h1a, h1b, hs]
    · simp [h1b]
    · omega
  have hq : ∀ c₂ : MCfg A, (c₂.stk = c.stk ∧ c₂.reg.buf 0 = some x ∧ c₂.size = c.size) →
      Sp A (.op fun r => r.setFlag 0 (match r.buf 0 with | some x => f x | none => false)) c₂
        (fun c' => c'.stk = c.stk ∧ c'.reg.flag 0 = f x ∧ c'.size = c.size) 1 c.size := by
    rintro c₂ ⟨h2a, h2b, h2c⟩
    refine (Sp.op _ c₂).mono (fun c' hc' => ?_) le_rfl (by omega)
    subst hc'
    refine ⟨h2a, ?_, h2c⟩
    simp [Reg.setFlag, h2b]
  exact (Sp.seq (T₁ := 1) (T₂ := 1) (S₂ := c.size) hp hq).mono (fun c' h => h) le_rfl
    (by simp)

/-- Move all cells from `src` to `dst`, applying `g`. -/
def mapAllLoop (src dst : Stk A) (g : Sym A → Sym A) : Code A :=
  .while (fun r => r.flag 0)
    (.seq (.pop src fun r y => r.setBuf 0 y)
      (.ite (fun r => (r.buf 0).isSome)
        (.push dst fun r => g ((r.buf 0).getD .b0))
        (.op fun r => r.setFlag 0 false)))

theorem mapAllBody_go_sp (src dst : Stk A) (hne : src ≠ dst) (g : Sym A → Sym A) (c : MCfg A)
    (x : Sym A) (rest : List (Sym A)) (hs : c.stk src = x :: rest) :
    Sp A (.seq (.pop src fun r y => r.setBuf 0 y)
      (.ite (fun r => (r.buf 0).isSome)
        (.push dst fun r => g ((r.buf 0).getD .b0))
        (.op fun r => r.setFlag 0 false))) c
      (fun c' => c'.stk = Function.update (Function.update c.stk src rest) dst
          (g x :: c.stk dst) ∧
        c'.reg.flag 0 = c.reg.flag 0 ∧ c'.size = c.size)
      (1 + (1 + 1) + 1) (max c.size c.size) := by
  have e : (c.stk src).tail = rest := by rw [hs]; rfl
  have e2 : (c.stk src).head? = some x := by rw [hs]; rfl
  have h1 := size_pop c (c.reg.setBuf 0 (c.stk src).head?) src x rest hs
  refine Sp.seq (Sp.pop src (fun r y => r.setBuf 0 y) c) (fun c₁ hc₁ => ?_)
  have hreg : c₁.reg = c.reg.setBuf 0 (some x) := by rw [hc₁]; simp [e2]
  have hstk : c₁.stk = Function.update c.stk src rest := by rw [hc₁]; simp [e]
  have hsz : c₁.size + 1 = c.size := by subst hc₁; simp only [e] at h1 ⊢; omega
  refine (Sp.ite (T := 1) (S := c.size) ?_ ?_).mono (fun c' h => h) le_rfl (by omega)
  · intro _
    refine (Sp.push' dst (fun r => g ((r.buf 0).getD .b0)) c₁ c.size (by omega)).mono
      (fun c' hc' => ?_) le_rfl le_rfl
    subst hc'
    have h2 := size_push c₁ c₁.reg dst (g ((c₁.reg.buf 0).getD .b0))
    refine ⟨?_, ?_, ?_⟩
    · simp [hreg, hstk, Function.update_of_ne hne.symm]
    · simp [hreg]
    · omega
  · intro hf
    simp [hreg] at hf

theorem mapAllBody_end_sp (src dst : Stk A) (g : Sym A → Sym A) (c : MCfg A)
    (hs : c.stk src = []) :
    Sp A (.seq (.pop src fun r y => r.setBuf 0 y)
      (.ite (fun r => (r.buf 0).isSome)
        (.push dst fun r => g ((r.buf 0).getD .b0))
        (.op fun r => r.setFlag 0 false))) c
      (fun c' => c'.stk = c.stk ∧ c'.reg.flag 0 = false ∧ c'.size = c.size)
      (1 + (1 + 1) + 1) (max c.size c.size) := by
  have e : (c.stk src).tail = [] := by rw [hs]; rfl
  have e2 : (c.stk src).head? = none := by rw [hs]; rfl
  have hstk : Function.update c.stk src (c.stk src).tail = c.stk := by
    rw [e, ← hs]; exact Function.update_eq_self _ _
  refine Sp.seq (Sp.pop src (fun r y => r.setBuf 0 y) c) (fun c₁ hc₁ => ?_)
  have hreg : c₁.reg = c.reg.setBuf 0 none := by rw [hc₁]; simp [e2]
  have hstk' : c₁.stk = c.stk := by rw [hc₁]; exact hstk
  have hsz : c₁.size = c.size := by
    have : c₁ = ⟨c₁.reg, c.stk⟩ := by rw [← hstk']
    rw [this]; rfl
  refine (Sp.ite (T := 1) (S := c.size) ?_ ?_).mono (fun c' h => h) le_rfl (by omega)
  · intro hf
    simp [hreg] at hf
  · intro _
    refine (Sp.op _ c₁).mono (fun c' hc' => ?_) le_rfl (by omega)
    subst hc'
    exact ⟨hstk', by simp [Reg.setFlag], hsz⟩

theorem mapAllLoop_sp (src dst : Stk A) (hne : src ≠ dst) (g : Sym A → Sym A) :
    ∀ (ys : List (Sym A)) (c : MCfg A), c.stk src = ys → c.reg.flag 0 = true →
    Sp A (mapAllLoop src dst g) c
      (fun c' => c'.stk = Function.update (Function.update c.stk src []) dst
        ((ys.map g).reverse ++ c.stk dst) ∧ c'.size = c.size) (5 * ys.length + 6) c.size := by
  intro ys
  induction ys with
  | nil =>
    intro c hc hf
    have hb := mapAllBody_end_sp src dst g c hc
    have hl : ∀ c₁ : MCfg A, (c₁.stk = c.stk ∧ c₁.reg.flag 0 = false ∧ c₁.size = c.size) →
        Sp A (mapAllLoop src dst g) c₁ (fun c' => c'.stk = Function.update
          (Function.update c.stk src []) dst
          ((([] : List (Sym A)).map g).reverse ++ c.stk dst) ∧
          c'.size = c.size) 1 c.size := by
      rintro c₁ ⟨h1a, h1b, h1c⟩
      refine (Sp.whileF (cnd := fun r => r.flag 0) (body := _) (c := c₁)
        (by simp [h1b])).mono (fun c' hc' => ?_) le_rfl (by omega)
      subst hc'
      refine ⟨?_, h1c⟩
      have h3 : Function.update c.stk src [] = c.stk := by
        rw [← hc]; exact Function.update_eq_self _ _
      simp [h1a, h3]
    exact (Sp.whileT (cnd := fun r => r.flag 0) hf hb hl).mono (fun c' h => h)
      (by simp) (by simp)
  | cons y ys ih =>
    intro c hc hf
    have hb := mapAllBody_go_sp src dst hne g c y ys hc
    have hl : ∀ c₁ : MCfg A, (c₁.stk = Function.update (Function.update c.stk src ys) dst
        (g y :: c.stk dst) ∧ c₁.reg.flag 0 = c.reg.flag 0 ∧ c₁.size = c.size) →
        Sp A (mapAllLoop src dst g) c₁ (fun c' => c'.stk = Function.update
          (Function.update c.stk src []) dst (((y :: ys).map g).reverse ++ c.stk dst) ∧
          c'.size = c.size) (5 * ys.length + 6) c.size := by
      rintro c₁ ⟨h1a, h1b, h1c⟩
      have := ih c₁ (by simp [h1a, Function.update_of_ne hne]) (by simp [h1b, hf])
      refine this.mono (fun c' ⟨h2, h3⟩ => ⟨?_, by omega⟩) (by omega) (by omega)
      rw [h2, h1a, update_update_update _ hne]
      simp
    exact (Sp.whileT (cnd := fun r => r.flag 0) hf hb hl).mono (fun c' h => h)
      (by simp only [List.length_cons]; omega) (by simp)

/-- Move all cells from `src` to `dst`, applying `g`. -/
def mapAll (src dst : Stk A) (g : Sym A → Sym A) : Code A :=
  .seq (.op fun r => r.setFlag 0 true) (mapAllLoop src dst g)

theorem mapAll_sp (src dst : Stk A) (hne : src ≠ dst) (g : Sym A → Sym A) (ys : List (Sym A))
    (c : MCfg A) (hc : c.stk src = ys) :
    Sp A (mapAll src dst g) c
      (fun c' => c'.stk = Function.update (Function.update c.stk src []) dst
        ((ys.map g).reverse ++ c.stk dst) ∧ c'.size = c.size) (5 * ys.length + 8) c.size := by
  have hf : (⟨(fun r : Reg A => r.setFlag 0 true) c.reg, c.stk⟩ : MCfg A).reg.flag 0 = true := by
    show (c.reg.setFlag 0 true).flag 0 = true
    simp
  have h := mapAllLoop_sp src dst hne g ys
    (⟨(fun r : Reg A => r.setFlag 0 true) c.reg, c.stk⟩ : MCfg A) hc hf
  exact (Sp.op_seq _ (h.mono (fun c' h => h) le_rfl le_rfl) le_rfl).mono (fun c' h => h)
    (by omega) le_rfl

/-! ### One entry -/

/-- Does the register hold a negative sign? -/
def isNegB : Option (Sym A) → Bool
  | some .neg => true
  | _ => false

/-- The cells pushed on the staging stack for one entry (last pushed last): the bits, most
significant first, of a non-negative entry, then the separator. -/
def rawT (z : ℤ) : List (Sym A) :=
  (if z < 0 then [] else ((Nat.bits z.natAbs).map (bitSym A)).reverse) ++ [.pos]

/-- Convert one entry at the head of `R`: its bits go to `W 1`, then (unless it is negative) to
`W 2`, which receives the separator. A negative entry's bits go to `W 3`. -/
def outEntry : Code A :=
  .seq (moveUntil .R (.W 1) isTerm)
   (.seq (.pop .R fun r y => r.setBuf 0 y)
     (.seq (.ite (fun r => isNegB (r.buf 0)) (moveAll (.W 1) (.W 3)) (moveAll (.W 1) (.W 2)))
           (.push (.W 2) fun _ => .pos)))

theorem outEntry_sp (z : ℤ) (rest : List (Sym A)) (c : MCfg A)
    (hR : c.stk .R = encInt A z ++ rest) (hW1 : c.stk (.W 1) = []) :
    Sp A outEntry c
      (fun c' => c'.stk .R = rest ∧ c'.stk (.W 1) = [] ∧
        c'.stk (.W 2) = (rawT z).reverse ++ c.stk (.W 2) ∧ c'.stk .out = c.stk .out ∧
        c'.size = c.size) (10 * bitlen z + 40) c.size := by
  have hRW : (Stk.R : Stk A) ≠ .W 1 := by simp
  have h12 : (Stk.W 1 : Stk A) ≠ .W 2 := by simp
  have h13 : (Stk.W 1 : Stk A) ≠ .W 3 := by simp
  set bc := (Nat.bits z.natAbs).map (bitSym A) with hbc
  have hbl : bc.length = bitlen z := by simp [hbc, length_bits_natAbs]
  have hR' : c.stk .R = bc ++ signSym z :: rest := by rw [hR, encInt_eq]; simp [hbc]
  have hmu := moveUntil_sp (.R : Stk A) (.W 1) hRW isTerm bc
    (fun y hy => by obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy; simp) (signSym z) (by simp) rest
    c hR'
  unfold outEntry
  refine Sp.seq (T₁ := 5 * bitlen z + 10) (T₂ := (1 + (1 + (5 * bitlen z + 8) + 1)) + 1 + 1)
    (S₁ := c.size) (S₂ := c.size) (hmu.mono (fun c' h => h) (by omega) le_rfl)
    (fun c₁ ⟨h1a, h1b⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
  have hR1 : c₁.stk .R = signSym z :: rest := by rw [h1a]; simp
  have hW11 : c₁.stk (.W 1) = bc.reverse := by rw [h1a]; simp [hW1]
  have hp := popBuf_sp (.R : Stk A) c₁ (signSym z) rest hR1
  refine Sp.seq (T₁ := 1) (T₂ := (1 + (5 * bitlen z + 8) + 1) + 1) (S₁ := c₁.size)
    (S₂ := c.size) hp (fun c₂ ⟨h2a, h2b, h2c⟩ => ?_) |>.mono (fun c' h => h) (by omega)
    (by simp [h1b])
  have hW12 : c₂.stk (.W 1) = bc.reverse := by rw [h2a]; simpa using hW11
  have hbuf : isNegB (c₂.reg.buf 0) = decide (z < 0) := by
    rw [h2b]; unfold signSym; by_cases hz : z < 0 <;> simp [hz, isNegB]
  have hc2R : c₂.stk .R = rest := by rw [h2a]; simp
  have hc2out : c₂.stk .out = c.stk .out := by rw [h2a, h1a]; simp
  have hc2W2 : c₂.stk (.W 2) = c.stk (.W 2) := by rw [h2a, h1a]; simp
  have hc2W3 : c₂.stk (.W 3) = c.stk (.W 3) := by rw [h2a, h1a]; simp
  have hc2s : c₂.size + 1 = c.size := by omega
  have hite : Sp A (.ite (fun r => isNegB (r.buf 0)) (moveAll (.W 1) (.W 3))
      (moveAll (.W 1) (.W 2))) c₂
      (fun c₃ => c₃.stk .R = rest ∧ c₃.stk (.W 1) = [] ∧
        c₃.stk (.W 2) = (if z < 0 then [] else bc) ++ c.stk (.W 2) ∧
        c₃.stk .out = c.stk .out ∧ c₃.size = c₂.size) (5 * bitlen z + 8 + 1) c₂.size := by
    refine Sp.ite (T := 5 * bitlen z + 8) (S := c₂.size) ?_ ?_
    · intro hf
      have hz : z < 0 := by simpa [hbuf] using hf
      refine (moveAll_sp (.W 1 : Stk A) (.W 3) h13 _ c₂ hW12).mono (fun c₃ ⟨h3a, h3b⟩ => ?_)
        (by simp [hbl]) le_rfl
      refine ⟨?_, ?_, ?_, ?_, h3b⟩
      · rw [h3a]; simp [Function.update_apply, hc2R]
      · rw [h3a]; simp [Function.update_apply]
      · rw [h3a]; simp [Function.update_apply, hc2W2, hz]
      · rw [h3a]; simp [Function.update_apply, hc2out]
    · intro hf
      have hz : ¬ z < 0 := by simpa [hbuf] using hf
      refine (moveAll_sp (.W 1 : Stk A) (.W 2) h12 _ c₂ hW12).mono (fun c₃ ⟨h3a, h3b⟩ => ?_)
        (by simp [hbl]) le_rfl
      refine ⟨?_, ?_, ?_, ?_, h3b⟩
      · rw [h3a]; simp [Function.update_apply, hc2R]
      · rw [h3a]; simp [Function.update_apply]
      · rw [h3a]; simp [Function.update_apply, hc2W2, hz]
      · rw [h3a]; simp [Function.update_apply, hc2out]
  refine Sp.seq (T₁ := 5 * bitlen z + 8 + 1) (T₂ := 1) (S₁ := c₂.size) (S₂ := c.size) hite
    (fun c₃ ⟨h3a, h3b, h3c, h3d, h3e⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp; omega)
  refine (Sp.push' (.W 2) (fun _ => .pos) c₃ c.size (by omega)).mono (fun c' hc' => ?_)
    le_rfl le_rfl
  subst hc'
  have := size_push c₃ c₃.reg (.W 2) .pos
  refine ⟨?_, ?_, ?_, ?_, by omega⟩
  · simpa [Function.update_apply] using h3a
  · simpa [Function.update_apply] using h3b
  · simp only [Function.update_self, h3c, rawT]
    by_cases hz : z < 0 <;> simp [hz, hbc]
  · simpa [Function.update_apply] using h3d

/-! ### The loop over the entries -/

/-- The staging cells of a list of entries. -/
def rawAll (l : List ℤ) : List (Sym A) := (l.map rawT).flatten

/-- Convert entries until the list terminator. -/
def outLoop : Code A :=
  .while (fun r => r.flag 0)
    (.seq outEntry (peekFlag .R fun x => !(isEndL x || isEndF x)))

theorem outLoop_sp (M : Sym A) (hM : (isEndL M || isEndF M) = true) (tl : List (Sym A)) :
    ∀ (l : List ℤ) (c : MCfg A), c.stk .R = (l.map (encInt A)).flatten ++ M :: tl →
      c.stk (.W 1) = [] → c.reg.flag 0 = decide (l ≠ []) →
    Sp A outLoop c
      (fun c' => c'.stk .R = M :: tl ∧ c'.stk (.W 1) = [] ∧
        c'.stk (.W 2) = (rawAll l).reverse ++ c.stk (.W 2) ∧ c'.stk .out = c.stk .out ∧
        c'.size = c.size) (50 * ((l.map (encInt A)).flatten).length + 1) c.size := by
  intro l
  induction l with
  | nil =>
    intro c hR hW1 hf
    refine (Sp.whileF (cnd := fun r => r.flag 0) (body := _) (c := c)
      (by simpa using hf)).mono (fun c' hc' => ?_) (by simp) le_rfl
    subst hc'
    exact ⟨by simpa using hR, hW1, by simp [rawAll], rfl, rfl⟩
  | cons z l' ih =>
    intro c hR hW1 hf
    have hRz : c.stk .R = encInt A z ++ ((l'.map (encInt A)).flatten ++ M :: tl) := by
      rw [hR]; simp
    have he := outEntry_sp z _ c hRz hW1
    have hbody : Sp A (.seq outEntry (peekFlag .R fun x => !(isEndL x || isEndF x))) c
        (fun c₂ => c₂.stk .R = (l'.map (encInt A)).flatten ++ M :: tl ∧ c₂.stk (.W 1) = [] ∧
          c₂.stk (.W 2) = (rawT z).reverse ++ c.stk (.W 2) ∧ c₂.stk .out = c.stk .out ∧
          c₂.size = c.size ∧ c₂.reg.flag 0 = decide (l' ≠ []))
        (10 * bitlen z + 40 + 5 + 1) c.size := by
      refine Sp.seq (T₁ := 10 * bitlen z + 40) (T₂ := 5) (S₁ := c.size) (S₂ := c.size) he
        (fun c₁ ⟨h1a, h1b, h1c, h1d, h1e⟩ => ?_) |>.mono (fun c' h => h) le_rfl (by simp)
      rcases l' with _ | ⟨z', l''⟩
      · have hR1 : c₁.stk .R = M :: tl := by simpa using h1a
        refine (peekFlag_sp .R _ c₁ M tl hR1).mono (fun c₂ ⟨h2a, h2b, h2c⟩ => ?_) (by omega)
          (by omega)
        refine ⟨by simpa [h2a] using h1a, by rw [h2a]; exact h1b, by rw [h2a]; exact h1c,
          by rw [h2a]; exact h1d, by omega, ?_⟩
        simp [h2b, hM]
      · obtain ⟨x, xs, hx⟩ : ∃ x xs, encInt A z' = x :: xs :=
          List.exists_cons_of_ne_nil (scalarBlk.ne_nil z')
        have hR1 : c₁.stk .R = x :: (xs ++ ((l''.map (encInt A)).flatten ++ M :: tl)) := by
          rw [h1a]; simp [hx]
        refine (peekFlag_sp .R _ c₁ x _ hR1).mono (fun c₂ ⟨h2a, h2b, h2c⟩ => ?_) (by omega)
          (by omega)
        refine ⟨by rw [h2a]; exact h1a, by rw [h2a]; exact h1b, by rw [h2a]; exact h1c,
          by rw [h2a]; exact h1d, by omega, ?_⟩
        have := encInt_cell_not_endL (A := A) z' x (by simp [hx])
        simp [h2b, this.1, this.2]
    have hl : ∀ c₂ : MCfg A, (c₂.stk .R = (l'.map (encInt A)).flatten ++ M :: tl ∧
        c₂.stk (.W 1) = [] ∧ c₂.stk (.W 2) = (rawT z).reverse ++ c.stk (.W 2) ∧
        c₂.stk .out = c.stk .out ∧ c₂.size = c.size ∧ c₂.reg.flag 0 = decide (l' ≠ [])) →
        Sp A outLoop c₂
          (fun c' => c'.stk .R = M :: tl ∧ c'.stk (.W 1) = [] ∧
            c'.stk (.W 2) = (rawAll (z :: l')).reverse ++ c.stk (.W 2) ∧
            c'.stk .out = c.stk .out ∧ c'.size = c.size)
          (50 * ((l'.map (encInt A)).flatten).length + 1) c.size := by
      rintro c₂ ⟨h2a, h2b, h2c, h2d, h2e, h2f⟩
      refine (ih c₂ h2a h2b h2f).mono (fun c' ⟨h3a, h3b, h3c, h3d, h3e⟩ => ⟨h3a, h3b, ?_,
        by rw [h3d, h2d], by rw [h3e, h2e]⟩) le_rfl (by omega)
      rw [h3c, h2c]
      simp [rawAll, List.reverse_append]
    refine (Sp.whileT (cnd := fun r => r.flag 0) (by simpa using hf) hbody hl).mono
      (fun c' h => h) ?_ (by simp)
    have hlen : (((z :: l').map (encInt A)).flatten).length =
        (encInt A z).length + ((l'.map (encInt A)).flatten).length := by simp
    rw [hlen, length_encInt]
    omega

/-! ### The output phase -/

/-- The symbol map of the output: bits and separator to output symbols. -/
def outMap : Sym A → Sym A
  | .b1 => .o .one
  | .b0 => .o .zero
  | _ => .o .sep

/-- The output phase. -/
def outCode' : Code A :=
  .seq (dropThrough .R isEndL)
    (.seq (peekFlag .R fun x => !(isEndL x || isEndF x))
      (.seq outLoop (mapAll (.W 2) .out outMap)))

theorem rawAll_map (l : List ℤ) :
    (rawAll l).map (outMap (A := A)) = (encodeOut l).map Sym.o := by
  induction l with
  | nil => simp [rawAll, encodeOut]
  | cons z l ih =>
    have h1 : (rawT z).map (outMap (A := A)) = (encodeNat z.toNat ++ [OutSym.sep]).map Sym.o := by
      unfold rawT encodeNat
      by_cases hz : z < 0
      · have : z.toNat = 0 := by omega
        simp [hz, this, outMap]
      · have : z.natAbs = z.toNat := by omega
        simp only [hz, if_false, this, List.map_append, List.map_reverse, List.map_map,
          List.map_cons, List.map_nil]
        congr 1
        congr 1
        refine List.map_congr_left fun b _ => ?_
        cases b <;> simp [bitSym, outMap]
    have h2 : rawAll (A := A) (z :: l) = rawT z ++ rawAll l := by simp [rawAll]
    have h3 : encodeOut (z :: l) = (encodeNat z.toNat ++ [OutSym.sep]) ++ encodeOut l := by
      simp [encodeOut]
    rw [h2, h3, List.map_append, List.map_append, h1, ih]

theorem rest_form (fr : Frame) :
    ∃ (M : Sym A) (tl : List (Sym A)), (isEndL M || isEndF M) = true ∧
      (fr.ar.map (encList A)).flatten ++ [.endF] =
        ((fr.getAr 0).map (encInt A)).flatten ++ M :: tl := by
  rw [getAr_eq_headD]
  rcases hf : fr.ar with _ | ⟨a0, ar'⟩
  · exact ⟨.endF, [], by simp [isEndF], by simp⟩
  · exact ⟨.endL, ((ar'.map (encList A)).flatten ++ [.endF]), by simp [isEndL],
      by simp [encList]⟩

theorem length_rawAll_le (l : List ℤ) :
    (rawAll (A := A) l).length ≤ ((l.map (encInt A)).flatten).length := by
  induction l with
  | nil => simp [rawAll]
  | cons z l ih =>
    have : (rawAll (A := A) (z :: l)) = rawT z ++ rawAll l := by simp [rawAll]
    rw [this]
    have h2 : (rawT (A := A) z).length ≤ (encInt A z).length := by
      unfold rawT
      rw [length_encInt]
      by_cases hz : z < 0
      · simp [hz]
      · simp [hz, bitlen, Nat.size_eq_bits_len]
    simp only [List.length_append, List.map_cons, List.flatten_cons]
    omega

theorem outCode_sp (fr : Frame) (c : MCfg A) (h : Rep A [] fr c) :
    Sp A outCode' c (fun c' => c'.stk .out = (encodeOut (fr.getAr 0)).map Sym.o)
      (4 * ((fr.sc.map (encInt A)).flatten).length + 7 + (6 +
        (50 * (((fr.getAr 0).map (encInt A)).flatten).length + 1 +
          (5 * (((fr.getAr 0).map (encInt A)).flatten).length + 8) + 1) + 1) + 1) c.size := by
  have hR : c.stk .R = encFrame A fr := h.1
  have hW1 : c.stk (.W 1) = [] := h.2.2.2.1 1
  have hW2 : c.stk (.W 2) = [] := h.2.2.2.1 2
  have hout : c.stk .out = [] := h.2.2.2.2.2.1
  obtain ⟨M, tl, hM, hrest⟩ := rest_form (A := A) fr
  set l := fr.getAr 0 with hl
  set cs := ((fr.sc.map (encInt A)).flatten).length with hcs
  have hR0 : c.stk .R = (fr.sc.map (encInt A)).flatten ++ .endL ::
      ((fr.ar.map (encList A)).flatten ++ [.endF]) := by rw [hR, encFrame_eq]
  have hd := dropThrough_sp (.R : Stk A) isEndL (fr.sc.map (encInt A)).flatten
    (fun y hy => (flatten_cell_not_endL fr.sc y hy).1) .endL (by simp [isEndL]) _ c hR0
  unfold outCode'
  refine Sp.seq (T₁ := 4 * cs + 7) (S₁ := c.size) (T₂ := 6 + (50 *
      (((l).map (encInt A)).flatten).length + 1 + (5 * (((l).map (encInt A)).flatten).length + 8)
      + 1) + 1) (S₂ := c.size) (hd.mono (fun c' h => h) le_rfl le_rfl)
    (fun c₁ ⟨h1a, h1b⟩ => ?_) |>.mono (fun c' h => h) le_rfl (by simp)
  have hR1 : c₁.stk .R = ((l.map (encInt A)).flatten) ++ M :: tl := by
    rw [h1a]; simp [hrest]
  have hW11 : c₁.stk (.W 1) = [] := by rw [h1a]; simpa using hW1
  have hW21 : c₁.stk (.W 2) = [] := by rw [h1a]; simpa using hW2
  have hout1 : c₁.stk .out = [] := by rw [h1a]; simpa using hout
  -- peek
  have hpk : Sp A (peekFlag .R fun x => !(isEndL x || isEndF x)) c₁
      (fun c₂ => c₂.stk = c₁.stk ∧ c₂.reg.flag 0 = decide (l ≠ []) ∧ c₂.size = c₁.size) 6
      c₁.size := by
    rcases hl2 : l with _ | ⟨z', l''⟩
    · rw [hl2] at hR1
      have hR1' : c₁.stk .R = M :: tl := by simpa using hR1
      refine (peekFlag_sp .R _ c₁ M tl hR1').mono (fun c₂ ⟨a, b, d⟩ => ⟨a, ?_, d⟩) (by omega) le_rfl
      simp [b, hM]
    · obtain ⟨x, xs, hx⟩ : ∃ x xs, encInt A z' = x :: xs :=
        List.exists_cons_of_ne_nil (scalarBlk.ne_nil z')
      rw [hl2] at hR1
      have hR1' : c₁.stk .R = x :: (xs ++ ((l''.map (encInt A)).flatten ++ M :: tl)) := by
        rw [hR1]; simp [hx]
      have := encInt_cell_not_endL (A := A) z' x (by simp [hx])
      refine (peekFlag_sp .R _ c₁ x _ hR1').mono (fun c₂ ⟨a, b, d⟩ => ⟨a, ?_, d⟩) (by omega) le_rfl
      simp [b, this.1, this.2]
  refine Sp.seq (T₁ := 6) (S₁ := c₁.size) (T₂ := 50 * (((l).map (encInt A)).flatten).length + 1 +
      (5 * (((l).map (encInt A)).flatten).length + 8) + 1) (S₂ := c.size)
    (hpk.mono (fun c' h => h) le_rfl le_rfl) (fun c₂ ⟨h2a, h2b, h2c⟩ => ?_) |>.mono
    (fun c' h => h) le_rfl (by simp; omega)
  have hR2 : c₂.stk .R = ((l.map (encInt A)).flatten) ++ M :: tl := by rw [h2a]; exact hR1
  have hlp := outLoop_sp M hM tl l c₂ hR2 (by rw [h2a]; exact hW11) h2b
  refine Sp.seq (T₁ := 50 * (((l).map (encInt A)).flatten).length + 1) (S₁ := c₂.size)
    (T₂ := 5 * (((l).map (encInt A)).flatten).length + 8) (S₂ := c.size)
    (hlp.mono (fun c' h => h) le_rfl le_rfl) (fun c₃ ⟨h3a, h3b, h3c, h3d, h3e⟩ => ?_) |>.mono
    (fun c' h => h) le_rfl (by simp; omega)
  have hW23 : c₃.stk (.W 2) = (rawAll l).reverse := by
    rw [h3c, h2a]; simp [hW21]
  have hma := mapAll_sp (.W 2 : Stk A) .out (by simp) outMap _ c₃ hW23
  refine (hma.mono (fun c₄ ⟨h4a, h4b⟩ => ?_) ?_ (by omega))
  · rw [h4a]
    simp only [Function.update_self, List.map_reverse, List.reverse_reverse]
    have : c₃.stk .out = [] := by rw [h3d, h2a]; exact hout1
    rw [this, List.append_nil, rawAll_map]
  · have := length_rawAll_le (A := A) l
    simp only [List.length_reverse]
    omega

theorem exists_out_bound : ∃ (code : Code A) (C : ℕ),
    ∀ (fr : Frame) (c : MCfg A), Rep A [] fr c →
      Sp A code c (fun c' => c'.stk .out = (encodeOut (fr.getAr 0)).map Sym.o)
        (C * (fr.size + 1)) (C * (fr.size + 1)) := by
  refine ⟨outCode', 100, fun fr c h => ?_⟩
  have hc := h.size_eq
  have hcl := cells_getAr_le (A := A) fr 0
  have hcs : ((fr.sc.map (encInt A)).flatten).length ≤ fr.size := by
    have := length_encList A fr.sc
    simp only [encList, List.length_append, List.length_singleton] at this
    unfold Frame.size; omega
  have hlen := length_encFrame A fr
  refine (outCode_sp fr c h).mono (fun c' h => h) ?_ ?_
  · omega
  · simp only [List.map_nil, List.flatten_nil, List.length_nil] at hc
    omega

end Compile

end IntegerFactorization.Model
