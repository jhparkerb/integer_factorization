import IntegerFactorization.Model.Compile.CallPass

/-!
# The pass after a call

`callPostCode'`: for each returned value, copy it from the callee frame (on `R`), exchange the
callee frame with the caller frame (on top of `L`), store the value, and exchange back; finally
discard the callee frame and move the caller frame back to `R`.

The caller frame sits on `L` reversed, directly below it is the context `ctx`, which is empty
or starts with the `endF` of the next frame (`CtxOK`). The frame cells contain no `endF` but the
last one, which is on top of the reversed frame.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-! ### Moving up to a stop cell, or to the bottom -/

/-- One step of `untilLoopE`. -/
def untilBodyE (src dst : Stk A) (stop : Sym A → Bool) : Code A :=
  .seq (.pop src fun r y => r.setBuf 0 y)
    (.ite (fun r => match r.buf 0 with | some x => stop x | none => true)
      (.seq (.ite (fun r => match r.buf 0 with | none => true | some _ => false) (.op id)
          (.push src fun r => (r.buf 0).getD .b0))
        (.op fun r => r.setFlag 0 false))
      (.push dst fun r => (r.buf 0).getD .b0))

/-- Move cells from `src` to `dst` up to, but excluding, the first cell satisfying `stop`, or
until `src` is empty. -/
def untilLoopE (src dst : Stk A) (stop : Sym A → Bool) : Code A :=
  .while (fun r => r.flag 0) (untilBodyE src dst stop)

theorem untilBodyE_go (src dst : Stk A) (hne : src ≠ dst) (stop : Sym A → Bool)
    (c : MCfg A) (x : Sym A) (rest : List (Sym A)) (hs : c.stk src = x :: rest)
    (hx : stop x = false) :
    Sp A (untilBodyE src dst stop) c
      (fun c' => c'.stk = Function.update (Function.update c.stk src rest) dst (x :: c.stk dst) ∧
        c'.reg.flag 0 = c.reg.flag 0 ∧ c'.size = c.size)
      (1 + (1 + 1) + 1) (max c.size c.size) := by
  have e : (c.stk src).tail = rest := by rw [hs]; rfl
  have e2 : (c.stk src).head? = some x := by rw [hs]; rfl
  have h1 := size_pop c (c.reg.setBuf 0 (c.stk src).head?) src x rest hs
  refine Sp.seq (Sp.pop src (fun r y => r.setBuf 0 y) c) (fun c₁ hc₁ => ?_)
  have hreg : c₁.reg = c.reg.setBuf 0 (some x) := by rw [hc₁]; simp [e2]
  have hstk : c₁.stk = Function.update c.stk src rest := by rw [hc₁]; simp [e]
  have hsz : c₁.size + 1 = c.size := by subst hc₁; simp only [e] at h1 ⊢; omega
  refine (Sp.ite (T := 1) (S := c.size) ?_ ?_).mono (fun c' h => h) (by omega) (by omega)
  · intro hf
    simp [hreg, hx] at hf
  · intro _
    refine (Sp.push' dst (fun r => (r.buf 0).getD .b0) c₁ c.size (by omega)).mono
      (fun c' hc' => ?_) le_rfl le_rfl
    subst hc'
    have h2 := size_push c₁ c₁.reg dst ((c₁.reg.buf 0).getD .b0)
    refine ⟨?_, ?_, ?_⟩
    · simp [hreg, hstk, Function.update_of_ne hne.symm]
    · simp [hreg]
    · omega

theorem untilBodyE_stop (src dst : Stk A) (stop : Sym A → Bool)
    (c : MCfg A) (x : Sym A) (rest : List (Sym A)) (hs : c.stk src = x :: rest)
    (hx : stop x = true) :
    Sp A (untilBodyE src dst stop) c
      (fun c' => c'.stk = c.stk ∧ c'.reg.flag 0 = false ∧ c'.size = c.size)
      (1 + (1 + 1 + 1 + 1 + 1) + 1) (max c.size c.size) := by
  have e : (c.stk src).tail = rest := by rw [hs]; rfl
  have e2 : (c.stk src).head? = some x := by rw [hs]; rfl
  have h1 := size_pop c (c.reg.setBuf 0 (c.stk src).head?) src x rest hs
  refine Sp.seq (Sp.pop src (fun r y => r.setBuf 0 y) c) (fun c₁ hc₁ => ?_)
  have hreg : c₁.reg = c.reg.setBuf 0 (some x) := by rw [hc₁]; simp [e2]
  have hstk : c₁.stk = Function.update c.stk src rest := by rw [hc₁]; simp [e]
  have hsz : c₁.size + 1 = c.size := by subst hc₁; simp only [e] at h1 ⊢; omega
  refine (Sp.ite (T := 1 + 1 + 1 + 1) (S := c.size) ?_ ?_).mono (fun c' h => h) (by omega)
    (by omega)
  · intro _
    have hp : Sp A (.ite (fun r => match r.buf 0 with | none => true | some _ => false) (.op id)
        (.push src fun r => (r.buf 0).getD .b0)) c₁
        (fun c₂ => c₂.stk = c.stk ∧ c₂.size = c.size) (1 + 1) c.size := by
      refine (Sp.ite (T := 1) (S := c.size) ?_ ?_).mono (fun c' h => h) le_rfl le_rfl
      · intro hf
        simp [hreg] at hf
      · intro _
        refine (Sp.push' src (fun r => (r.buf 0).getD .b0) c₁ c.size (by omega)).mono
          (fun c₂ hc₂ => ?_) le_rfl le_rfl
        subst hc₂
        have h2 := size_push c₁ c₁.reg src ((c₁.reg.buf 0).getD .b0)
        refine ⟨?_, by omega⟩
        simp only [hreg, hstk, Reg.setBuf_buf_same, Option.getD_some]
        rw [Function.update_idem, Function.update_self, ← hs]
        exact Function.update_eq_self _ _
    refine (Sp.seq hp (fun c₂ ⟨h1, h2⟩ => (Sp.op _ c₂).mono (fun c' hc' => ?_) le_rfl
      (by omega) : ∀ c₂, _ → Sp A (.op fun r => r.setFlag 0 false) c₂
        (fun c' => c'.stk = c.stk ∧ c'.reg.flag 0 = false ∧ c'.size = c.size) 1 c.size)).mono
      (fun c' h => h) (by omega) (by omega)
    subst hc'
    exact ⟨h1, by simp [Reg.setFlag], h2⟩
  · intro hf
    simp [hreg, hx] at hf

theorem untilBodyE_nil (src dst : Stk A) (stop : Sym A → Bool)
    (c : MCfg A) (hs : c.stk src = []) :
    Sp A (untilBodyE src dst stop) c
      (fun c' => c'.stk = c.stk ∧ c'.reg.flag 0 = false ∧ c'.size = c.size)
      (1 + (1 + 1 + 1 + 1 + 1) + 1) (max c.size c.size) := by
  refine Sp.seq (popBuf_nil_sp src c hs) (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_)
  refine (Sp.ite (T := 1 + 1 + 1 + 1) (S := c.size) ?_ ?_).mono (fun c' h => h) (by omega)
    (by omega)
  · intro _
    have hp : Sp A (.ite (fun r => match r.buf 0 with | none => true | some _ => false) (.op id)
        (.push src fun r => (r.buf 0).getD .b0)) c₁
        (fun c₂ => c₂ = c₁) (1 + 1) c.size := by
      refine (Sp.ite (T := 1) (S := c.size) ?_ ?_).mono (fun c' h => h) le_rfl le_rfl
      · intro _
        exact (Sp.op id c₁).mono (fun c' hc' => by subst hc'; rfl) le_rfl (by omega)
      · intro hf
        simp [h1b, Reg.setBuf] at hf
    refine (Sp.seq hp (fun c₂ hc₂ => (Sp.op _ c₂).mono (fun c' hc' => ?_) le_rfl
      (by subst hc₂; omega) : ∀ c₂, _ → Sp A (.op fun r => r.setFlag 0 false) c₂
        (fun c' => c'.stk = c.stk ∧ c'.reg.flag 0 = false ∧ c'.size = c.size) 1 c.size)).mono
      (fun c' h => h) (by omega) (by omega)
    subst hc' hc₂
    exact ⟨h1a, by simp [Reg.setFlag], h1c⟩
  · intro hf
    simp [h1b, Reg.setBuf] at hf

theorem untilLoopE_sp (src dst : Stk A) (hne : src ≠ dst) (stop : Sym A → Bool) :
    ∀ (ys : List (Sym A)), (∀ x ∈ ys, stop x = false) → ∀ (tl : List (Sym A)),
    (∀ s rest, tl = s :: rest → stop s = true) →
    ∀ (c : MCfg A), c.stk src = ys ++ tl → c.reg.flag 0 = true →
    Sp A (untilLoopE src dst stop) c
      (fun c' => c'.stk = Function.update (Function.update c.stk src tl) dst
        (ys.reverse ++ c.stk dst) ∧ c'.size = c.size) (5 * ys.length + 10) c.size := by
  intro ys
  induction ys with
  | nil =>
    intro _ tl htl c hc hf
    have hl : ∀ c₁ : MCfg A, (c₁.stk = c.stk ∧ c₁.reg.flag 0 = false ∧ c₁.size = c.size) →
        Sp A (untilLoopE src dst stop) c₁ (fun c' => c'.stk = Function.update
          (Function.update c.stk src tl) dst
          (([] : List (Sym A)).reverse ++ c.stk dst) ∧ c'.size = c.size) 1 c.size := by
      rintro c₁ ⟨h1a, h1b, h1c⟩
      refine (Sp.whileF (cnd := fun r => r.flag 0) (body := _) (c := c₁)
        (by simp [h1b])).mono (fun c' hc' => ?_) le_rfl (by omega)
      subst hc'
      have hc2 : c.stk src = tl := by simpa using hc
      refine ⟨?_, h1c⟩
      have h3 : Function.update c.stk src tl = c.stk := by
        rw [← hc2]; exact Function.update_eq_self _ _
      simp [h1a, h3]
    cases tl with
    | nil =>
      have hb := untilBodyE_nil src dst stop c (by simpa using hc)
      exact (Sp.whileT (cnd := fun r => r.flag 0) hf hb hl).mono (fun c' h => h)
        (by simp) (by simp)
    | cons s rest =>
      have hb := untilBodyE_stop src dst stop c s rest (by simpa using hc) (htl s rest rfl)
      exact (Sp.whileT (cnd := fun r => r.flag 0) hf hb hl).mono (fun c' h => h)
        (by simp) (by simp)
  | cons y ys ih =>
    intro hys tl htl c hc hf
    have hy : stop y = false := hys y (by simp)
    have hb := untilBodyE_go src dst hne stop c y (ys ++ tl) (by simpa using hc) hy
    have hl : ∀ c₁ : MCfg A, (c₁.stk = Function.update (Function.update c.stk src
        (ys ++ tl)) dst (y :: c.stk dst) ∧ c₁.reg.flag 0 = c.reg.flag 0 ∧
        c₁.size = c.size) →
        Sp A (untilLoopE src dst stop) c₁ (fun c' => c'.stk = Function.update
          (Function.update c.stk src tl) dst
          ((y :: ys).reverse ++ c.stk dst) ∧ c'.size = c.size) (5 * ys.length + 10) c.size := by
      rintro c₁ ⟨h1a, h1b, h1c⟩
      have := ih (fun x hx => hys x (by simp [hx])) tl htl c₁
        (by simp [h1a, Function.update_of_ne hne]) (by simp [h1b, hf])
      refine this.mono (fun c' ⟨h2, h3⟩ => ⟨?_, by omega⟩) (by omega) (by omega)
      rw [h2, h1a, update_update_update _ hne]
      simp
    exact (Sp.whileT (cnd := fun r => r.flag 0) hf hb hl).mono (fun c' h => h)
      (by simp only [List.length_cons]; omega) (by simp)

/-- Move cells from `src` to `dst` up to, but excluding, the first cell satisfying `stop`, or
until `src` is empty. -/
def moveUntilE (src dst : Stk A) (stop : Sym A → Bool) : Code A :=
  .seq (.op fun r => r.setFlag 0 true) (untilLoopE src dst stop)

theorem moveUntilE_sp (src dst : Stk A) (hne : src ≠ dst) (stop : Sym A → Bool)
    (ys : List (Sym A)) (hys : ∀ x ∈ ys, stop x = false) (tl : List (Sym A))
    (htl : ∀ s rest, tl = s :: rest → stop s = true)
    (c : MCfg A) (hc : c.stk src = ys ++ tl) :
    Sp A (moveUntilE src dst stop) c
      (fun c' => c'.stk = Function.update (Function.update c.stk src tl) dst
        (ys.reverse ++ c.stk dst) ∧ c'.size = c.size)
      (5 * ys.length + 12) c.size := by
  have hf : (⟨(fun r : Reg A => r.setFlag 0 true) c.reg, c.stk⟩ : MCfg A).reg.flag 0 = true := by
    show (c.reg.setFlag 0 true).flag 0 = true
    simp
  have h := untilLoopE_sp src dst hne stop ys hys tl htl
    (⟨(fun r : Reg A => r.setFlag 0 true) c.reg, c.stk⟩ : MCfg A) hc hf
  exact (Sp.op_seq _ (h.mono (fun c' h => h) le_rfl le_rfl) le_rfl).mono (fun c' h => h)
    (by omega) le_rfl


/-! ### Moving a frame from `L` to `R` -/

/-- The context below a saved frame: empty, or the `endF` of the next frame. -/
def CtxOK (ctx : List (Sym A)) : Prop := ∀ s rest, ctx = s :: rest → isEndF s = true

theorem CtxOK.of_or {ctx : List (Sym A)} (h : ctx = [] ∨ ctx.head? = some .endF) : CtxOK ctx := by
  rintro s rest rfl
  rcases h with h | h
  · simp at h
  · simp at h; subst h; rfl

theorem cell_not_endF_encList (l : List ℤ) : ∀ y ∈ encList A l, isEndF y = false := by
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · exact (flatten_cell_not_endL l y hy).2
  · simp at hy; subst hy; rfl

theorem encFrame_split (g : Frame) : ∃ cells : List (Sym A),
    encFrame A g = cells ++ [.endF] ∧ ∀ y ∈ cells, isEndF y = false := by
  refine ⟨encList A g.sc ++ (g.ar.map (encList A)).flatten, by simp [encFrame], ?_⟩
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · exact cell_not_endF_encList g.sc y hy
  · obtain ⟨l', hl', hy'⟩ := List.mem_flatten.1 hy
    obtain ⟨l, _, rfl⟩ := List.mem_map.1 hl'
    exact cell_not_endF_encList l y hy'

/-- Move the frame on top of `L` (reversed) to `R`. -/
def frameBack : Code A := .seq (stepXfer .L .R) (moveUntilE .L .R isEndF)

theorem frameBack_sp (ctx : List (Sym A)) (hctx : CtxOK ctx) (g : Frame) (c : MCfg A)
    (hL : c.stk .L = (encFrame A g).reverse ++ ctx) :
    Sp A frameBack c (fun c' => c'.stk = Function.update (Function.update c.stk .L ctx) .R
        (encFrame A g ++ c.stk .R) ∧ c'.size = c.size)
      (5 * (encFrame A g).length + 20) c.size := by
  have hLR : (Stk.L : Stk A) ≠ .R := by simp
  obtain ⟨cells, hcells, hnf⟩ := encFrame_split (A := A) g
  have hL' : c.stk .L = Sym.endF :: (cells.reverse ++ ctx) := by
    rw [hL, hcells]; simp
  unfold frameBack
  have hlen := congrArg List.length hcells
  simp only [List.length_append, List.length_singleton] at hlen
  refine Sp.seq (T₁ := 3) (T₂ := 5 * cells.length + 12) (S₁ := c.size) (S₂ := c.size)
    (stepXfer_sp .L .R hLR c .endF _ hL') (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_) |>.mono
    (fun c' h => h) (by omega) (by simp)
  have hc1 : c₁.stk .L = cells.reverse ++ ctx := by simp [h1a]
  have := moveUntilE_sp .L .R hLR isEndF cells.reverse
    (fun x hx => hnf x (List.mem_reverse.1 hx)) ctx hctx c₁ hc1
  refine this.mono (fun c' ⟨h2, h3⟩ => ⟨?_, by omega⟩) (by simp) (by omega)
  rw [h2, h1a]
  funext k
  by_cases hk : k = .R
  · subst hk; simp [hcells]
  · by_cases hk2 : k = .L
    · subst hk2; simp
    · simp [Function.update_of_ne hk, Function.update_of_ne hk2]

/-- `RepE` with an arbitrary content `e` of the evaluation stack. -/
def RepX (ctx : List (Sym A)) (fr : Frame) (e : List (Sym A)) (c : MCfg A) : Prop :=
  c.stk .R = encFrame A fr ∧ c.stk .L = ctx ∧ c.stk .E = e ∧
  (∀ i, c.stk (.W i) = []) ∧ (∀ i, c.stk (.aL i) = [] ∧ c.stk (.aR i) = []) ∧
  c.stk .out = [] ∧ c.stk .inp = []

theorem RepX.of_all {ctx : List (Sym A)} {fr : Frame} {e : List (Sym A)} {c : MCfg A}
    (h : RepX ctx fr e c) {ctx' : List (Sym A)} {fr' : Frame} {e' : List (Sym A)}
    {c' : MCfg A} (hR : c'.stk .R = encFrame A fr') (hL : c'.stk .L = ctx')
    (hE : c'.stk .E = e')
    (hrest : ∀ k, k ≠ .R → k ≠ .L → k ≠ .E → c'.stk k = c.stk k) : RepX ctx' fr' e' c' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨hR, hL, hE, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hrest (.W i) (by simp) (by simp) (by simp), h4 i]
  · intro i
    rw [hrest (.aL i) (by simp) (by simp) (by simp), hrest (.aR i) (by simp) (by simp) (by simp)]
    exact h5 i
  · rw [hrest .out (by simp) (by simp) (by simp), h6]
  · rw [hrest .inp (by simp) (by simp) (by simp), h7]

theorem RepE.toX {ctx : List (Sym A)} {fr : Frame} {es : List ℤ} {c : MCfg A}
    (h : RepE A ctx fr es c) : RepX ctx fr ((es.map (encInt A)).flatten) c := h

theorem RepX.toE {ctx : List (Sym A)} {fr : Frame} {es : List ℤ} {c : MCfg A}
    (h : RepX ctx fr ((es.map (encInt A)).flatten) c) : RepE A ctx fr es c := h

/-- Exchange the frame on `R` with the frame on top of `L`. -/
def swapCode : Code A :=
  .seq (moveAll .R (.W 1)) (.seq frameBack (.seq (moveAll (.W 1) (.W 2)) (moveAll (.W 2) .L)))

theorem swap_sp (ctx : List (Sym A)) (hctx : CtxOK ctx) (f g : Frame) (e : List (Sym A))
    (c : MCfg A) (h : RepX ((encFrame A g).reverse ++ ctx) f e c) :
    Sp A swapCode c (RepX ((encFrame A f).reverse ++ ctx) g e)
      (15 * (encFrame A f).length + 5 * (encFrame A g).length + 50) c.size := by
  have hRW1 : (Stk.R : Stk A) ≠ .W 1 := by simp
  have hW12 : (Stk.W 1 : Stk A) ≠ .W 2 := by simp
  have hW2L : (Stk.W 2 : Stk A) ≠ .L := by simp
  have hR : c.stk .R = encFrame A f := h.1
  have hL : c.stk .L = (encFrame A g).reverse ++ ctx := h.2.1
  have hW1 : c.stk (.W 1) = [] := h.2.2.2.1 1
  have hW2 : c.stk (.W 2) = [] := h.2.2.2.1 2
  unfold swapCode
  refine Sp.seq' (T₁ := 5 * (encFrame A f).length + 8) (S₁ := c.size)
    (T₂ := 10 * (encFrame A f).length + 5 * (encFrame A g).length + 40) (S₂ := c.size)
    ((moveAll_sp .R (.W 1) hRW1 _ c hR).mono (fun c' h => h) le_rfl le_rfl)
    (fun c₁ ⟨h1a, h1c⟩ => ?_) (by omega) (by simp)
  have hL1 : c₁.stk .L = (encFrame A g).reverse ++ ctx := by simp [h1a, hL]
  refine Sp.seq' (T₁ := 5 * (encFrame A g).length + 20) (S₁ := c₁.size)
    (T₂ := 10 * (encFrame A f).length + 17) (S₂ := c.size)
    ((frameBack_sp ctx hctx g c₁ hL1).mono (fun c' h => h) le_rfl le_rfl)
    (fun c₂ ⟨h2a, h2c⟩ => ?_) (by omega) (by omega)
  have hW12' : c₂.stk (.W 1) = (encFrame A f).reverse := by simp [h2a, h1a, hW1]
  refine Sp.seq' (T₁ := 5 * (encFrame A f).length + 8) (S₁ := c₂.size)
    (T₂ := 5 * (encFrame A f).length + 8) (S₂ := c.size)
    ((moveAll_sp (.W 1) (.W 2) hW12 _ c₂ hW12').mono (fun c' h => h) (by simp) (by omega))
    (fun c₃ ⟨h3a, h3c⟩ => ?_) (by omega) (by omega)
  have hW23 : c₃.stk (.W 2) = encFrame A f := by simp [h3a, h2a, h1a, hW2]
  refine (moveAll_sp (.W 2) .L hW2L _ c₃ hW23).mono (fun c₄ ⟨h4a, h4c⟩ => ?_) le_rfl
    (by omega)
  refine h.of_all ?_ ?_ ?_ ?_
  · simp [h4a, h3a, h2a, h1a]
  · simp [h4a, h3a, h2a, h1a]
  · simp [h4a, h3a, h2a, h1a, h.2.2.1]
  · intro k hR' hL' hE'
    rw [h4a, h3a, h2a, h1a]
    by_cases hk1 : k = .W 1
    · subst hk1; simp [hW1]
    · by_cases hk2 : k = .W 2
      · subst hk2; simp [hW2]
      · simp [Function.update_of_ne hR', Function.update_of_ne hL', Function.update_of_ne hk1,
          Function.update_of_ne hk2]

/-! ### Replacing an array -/

theorem Tri.setE {c c₁ c₂ : MCfg A} {r w e : List (Sym A)} (h : Tri c c₁ r w e)
    {a : List (Sym A)} (hc : c₂.stk = Function.update c₁.stk .E a) : Tri c c₂ r w a := by
  refine ⟨by simp [hc, h.1], by simp [hc, h.2.1], by simp [hc], fun k h1 h2 h3 => ?_⟩
  rw [hc, Function.update_of_ne h3]; exact h.2.2.2 k h1 h2 h3

/-- `replace arr`: the encoded list `l'` is on `E`; replace array `arr` by it. -/
def replaceArrCode' (arr : ℕ) : Code A :=
  .seq (posAr arr) (.seq (dropUntil .R isEndL) (.seq (moveUntil .E (.W 0) isEndL)
    (.seq (dropThrough .E isEndL) (moveAll (.W 0) .R))))

theorem replaceArr_core (arr : ℕ) (ctx : List (Sym A)) (fr : Frame) (l' : List ℤ)
    (c c₀ : MCfg A) (h : Rep A ctx fr c₀) (hE : c.stk .E = encList A l')
    (hc : ∀ k, k ≠ .E → c.stk k = c₀.stk k) :
    Sp A (replaceArrCode' arr) c (Rep A ctx (fr.setAr arr l'))
      (40 * (((fr.sc.map (encInt A)).flatten).length +
        (((padtake fr.ar [] arr).map (encList A)).flatten).length +
        ((((fr.getAr arr).map (encInt A)).flatten).length) +
        ((l'.map (encInt A)).flatten).length) + 120)
      (c.size + arr + 1) := by
  have hRW : (Stk.R : Stk A) ≠ .W 0 := by simp
  have hEW : (Stk.E : Stk A) ≠ .W 0 := by simp
  have hWR : (Stk.W 0 : Stk A) ≠ .R := by simp
  have hR : c.stk .R = encFrame A fr := by rw [hc .R (by simp)]; exact h.1
  have hW : c.stk (.W 0) = [] := by rw [hc _ (by simp)]; exact h.2.2.2.1 0
  have hpos := posAr_sp arr fr c hR hW
  set l := fr.getAr arr with hl
  set tl := ((fr.ar.drop arr).tail.map (encList A)).flatten ++ [Sym.endF] with htl
  set ys := (l.map (encInt A)).flatten with hys
  set ysE := (l'.map (encInt A)).flatten with hysE
  set P := (padtake fr.ar [] arr).map (encList A) with hP
  set cs := ((fr.sc.map (encInt A)).flatten).length with hcs
  set L := (P.flatten).length with hL
  set cl := ys.length with hcl
  set cE := ysE.length with hcE
  have hlen_sc : (encList A fr.sc).length = cs + 1 := by simp [encList, hcs]
  have hEn : c.stk .E = ysE ++ [Sym.endL] := by rw [hE]; simp [encList, hysE]
  have key : Sp A (replaceArrCode' arr) c (Rep A ctx (fr.setAr arr l'))
      ((6 * cs + 18 * L + 18) + ((5 * cl + 10) + ((5 * cE + 10) + ((4 * 0 + 7) +
        (5 * (cE + (L + (cs + 1))) + 8) + 1) + 1) + 1) + 1)
      (max (c.size + arr + 1) (max (c.size + arr + 1) (max (c.size + arr + 1)
        (max (c.size + arr + 1) (c.size + arr + 1))))) := by
    refine Sp.seq (T₁ := 6 * cs + 18 * L + 18) (S₁ := c.size + arr + 1)
      (S₂ := max (c.size + arr + 1) (max (c.size + arr + 1) (max (c.size + arr + 1)
        (c.size + arr + 1)))) hpos (fun c₁ ⟨t1, h1b⟩ => ?_)
    have hR1 : c₁.stk .R = ys ++ Sym.endL :: tl := by
      have hl2 : l = (fr.ar.drop arr).headD [] := by rw [hl, getAr_eq_headD]
      rw [t1.1, ← hl2]
      simp [encList, htl, hys]
    have hdu := dropUntil_sp (.R : Stk A) isEndL ys
      (fun y hy => (flatten_cell_not_endL l y hy).1) .endL (by simp [isEndL]) tl c₁ hR1
    refine Sp.seq (T₁ := 5 * cl + 10) (S₁ := c₁.size)
      (T₂ := (5 * cE + 10) + ((4 * 0 + 7) + (5 * (cE + (L + (cs + 1))) + 8) + 1) + 1)
      (S₂ := max (c.size + arr + 1) (max (c.size + arr + 1) (c.size + arr + 1)))
      (hdu.mono (fun c' h => h) le_rfl le_rfl) (fun c₂ ⟨h2a, h2b⟩ => ?_) |>.mono
      (fun c' h => h) (by omega) (by omega)
    have t2 := t1.setR h2a
    have hE2 : c₂.stk .E = ysE ++ Sym.endL :: [] := by rw [t2.2.2.1, hEn]
    have hmu := moveUntil_sp (.E : Stk A) (.W 0) hEW isEndL ysE
      (fun y hy => (flatten_cell_not_endL l' y hy).1) .endL (by simp [isEndL]) [] c₂ hE2
    refine Sp.seq (T₁ := 5 * cE + 10) (S₁ := c₂.size)
      (T₂ := (4 * 0 + 7) + (5 * (cE + (L + (cs + 1))) + 8) + 1)
      (S₂ := max (c.size + arr + 1) (c.size + arr + 1))
      (hmu.mono (fun c' h => h) le_rfl le_rfl) (fun c₃ ⟨h3a, h3b⟩ => ?_) |>.mono
      (fun c' h => h) (by omega) (by omega)
    have t3 := t2.moveEW h3a
    have hE3 : c₃.stk .E = [] ++ Sym.endL :: [] := by rw [t3.2.2.1]; rfl
    have hdt := dropThrough_sp (.E : Stk A) isEndL [] (by simp) .endL (by simp [isEndL]) [] c₃
      hE3
    refine Sp.seq (T₁ := 4 * 0 + 7) (S₁ := c₃.size)
      (T₂ := 5 * (cE + (L + (cs + 1))) + 8) (S₂ := c.size + arr + 1)
      (hdt.mono (fun c' h => h) (by simp) le_rfl) (fun c₄ ⟨h4a, h4b⟩ => ?_) |>.mono
      (fun c' h => h) (by omega) (by omega)
    have t4 := t3.setE h4a
    have hW4 : c₄.stk (.W 0) = ysE.reverse ++ (P.flatten.reverse ++ (encList A fr.sc).reverse) := by
      rw [t4.2.1, t2.2.1]
    have hq5 := moveAll_sp (.W 0) (.R : Stk A) hWR (c₄.stk (.W 0)) c₄ rfl
    refine hq5.mono (fun c₅ ⟨h5a, h5b⟩ => ?_) ?_ ?_
    · have t5 := t4.moveWR h5a
      refine h.of_all ?_ ?_ ?_ ?_
      · rw [t5.1, hW4, t4.1]
        rw [encFrame_setAr]
        simp [encList, hysE, htl, List.tail_drop, hP]
      · rw [t5.2.2.2 .L (by simp) (by simp) (by simp), hc .L (by simp)]
        exact h.2.1
      · rw [t5.2.2.1]; simp
      · intro k hk1 hk2 hk3
        by_cases hk0 : k = .W 0
        · subst hk0; rw [t5.2.1, h.2.2.2.1 0]
        · rw [t5.2.2.2 k hk1 hk0 (by simpa using hk3), hc k (by simpa using hk3)]
    · rw [hW4]
      simp only [List.length_append, List.length_reverse]
      omega
    · omega
  refine key.mono (fun c' h => h) (by omega) (by simp only [max_le_iff]; omega)

end Compile

end IntegerFactorization.Model
