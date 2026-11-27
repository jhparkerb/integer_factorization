import IntegerFactorization.Model.Compile.Basic

/-!
# A small Hoare kit for `Sp` (specifications of coin-free `SM` code)

Rules for `Sp` (`Basic.lean`): primitives, `seq`, `ite`, an amortised `while`, and the stack
transfer loops used by the frame passes (`moveThrough`, `moveUntil`, `moveAll`,
`dropThrough`), with their list-level specifications.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-! ### Registers -/

/-- Set flag `i`. -/
def Reg.setFlag (r : Reg A) (i : Fin 8) (b : Bool) : Reg A :=
  { r with flag := Function.update r.flag i b }

/-- Set symbol buffer `i`. -/
def Reg.setBuf (r : Reg A) (i : Fin 2) (x : Option (Sym A)) : Reg A :=
  { r with buf := Function.update r.buf i x }

@[simp] theorem Reg.setFlag_flag_same (r : Reg A) (i : Fin 8) (b : Bool) :
    (r.setFlag i b).flag i = b := by simp [Reg.setFlag]

@[simp] theorem Reg.setBuf_buf_same (r : Reg A) (i : Fin 2) (x : Option (Sym A)) :
    (r.setBuf i x).buf i = x := by simp [Reg.setBuf]

@[simp] theorem Reg.setFlag_buf (r : Reg A) (i : Fin 8) (b : Bool) (j : Fin 2) :
    (r.setFlag i b).buf j = r.buf j := rfl

@[simp] theorem Reg.setBuf_flag (r : Reg A) (i : Fin 2) (x : Option (Sym A)) (j : Fin 8) :
    (r.setBuf i x).flag j = r.flag j := rfl

/-! ### Size of a configuration -/

theorem size_update (c : MCfg A) (r : Reg A) (k : Stk A) (l : List (Sym A)) :
    (⟨r, Function.update c.stk k l⟩ : MCfg A).size + (c.stk k).length = c.size + l.length := by
  unfold SM.Cfg.size
  have h1 := Finset.add_sum_erase Finset.univ (fun j => (c.stk j).length) (Finset.mem_univ k)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun j => ((Function.update c.stk k l) j).length) (Finset.mem_univ k)
  have h3 : ∑ j ∈ Finset.univ.erase k, ((Function.update c.stk k l) j).length =
      ∑ j ∈ Finset.univ.erase k, (c.stk j).length := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_self] at h2
  rw [h3] at h2
  dsimp only
  omega

/-! ### Rules for `Sp` -/

theorem Sp.mono {code : Code A} {c : MCfg A} {Q Q' : MCfg A → Prop} {T T' S S' : ℕ}
    (h : Sp A code c Q T S) (hQ : ∀ c', Q c' → Q' c') (hT : T ≤ T') (hS : S ≤ S') :
    Sp A code c Q' T' S' := by
  intro procs ω pos
  obtain ⟨c', t, s, hr, hq, ht, hs⟩ := h procs ω pos
  exact ⟨c', t, s, hr, hQ _ hq, le_trans ht hT, le_trans hs hS⟩

theorem Sp.op (f : Reg A → Reg A) (c : MCfg A) :
    Sp A (.op f) c (fun c' => c' = ⟨f c.reg, c.stk⟩) 1 c.size := fun _ _ _ =>
  ⟨_, _, _, Run.op f c _, rfl, le_rfl, le_rfl⟩

theorem Sp.push (k : Stk A) (f : Reg A → Sym A) (c : MCfg A) :
    Sp A (.push k f) c (fun c' => c' = ⟨c.reg, Function.update c.stk k (f c.reg :: c.stk k)⟩)
      1 (c.size + 1) := fun _ _ _ => ⟨_, _, _, Run.push k f c _, rfl, le_rfl, le_rfl⟩

theorem Sp.pop (k : Stk A) (f : Reg A → Option (Sym A) → Reg A) (c : MCfg A) :
    Sp A (.pop k f) c
      (fun c' => c' = ⟨f c.reg (c.stk k).head?, Function.update c.stk k (c.stk k).tail⟩)
      1 c.size := fun _ _ _ => ⟨_, _, _, Run.pop k f c _, rfl, le_rfl, le_rfl⟩

theorem Sp.seq {a b : Code A} {c : MCfg A} {Q₁ Q₂ : MCfg A → Prop} {T₁ T₂ S₁ S₂ : ℕ}
    (h₁ : Sp A a c Q₁ T₁ S₁) (h₂ : ∀ c', Q₁ c' → Sp A b c' Q₂ T₂ S₂) :
    Sp A (.seq a b) c Q₂ (T₁ + T₂ + 1) (max S₁ S₂) := by
  intro procs ω pos
  obtain ⟨c₁, t₁, s₁, hr₁, hq₁, ht₁, hs₁⟩ := h₁ procs ω pos
  obtain ⟨c₂, t₂, s₂, hr₂, hq₂, ht₂, hs₂⟩ := h₂ c₁ hq₁ procs ω pos
  exact ⟨c₂, t₁ + t₂ + 1, max s₁ s₂, Run.seq hr₁ hr₂, hq₂, by omega, max_le_max hs₁ hs₂⟩

theorem Sp.ite {cnd : Reg A → Bool} {a b : Code A} {c : MCfg A} {Q : MCfg A → Prop}
    {T S : ℕ} (ha : cnd c.reg = true → Sp A a c Q T S)
    (hb : cnd c.reg = false → Sp A b c Q T S) :
    Sp A (.ite cnd a b) c Q (T + 1) S := by
  intro procs ω pos
  cases hc : cnd c.reg with
  | true =>
    obtain ⟨c', t, s, hr, hq, ht, hs⟩ := ha hc procs ω pos
    exact ⟨c', t + 1, s, Run.iteT hc hr, hq, by omega, hs⟩
  | false =>
    obtain ⟨c', t, s, hr, hq, ht, hs⟩ := hb hc procs ω pos
    exact ⟨c', t + 1, s, Run.iteF hc hr, hq, by omega, hs⟩

/-- **Amortised `while`.** Invariant `I`, variant `V`, potential `Φ`; every iteration costs
`T` with `T + Φ c' ≤ Φ c + e`, so the whole loop costs at most `Φ c + V c * (e + 1) + 1`.
All stacks stay within the total size `S`. -/
theorem Sp.while (cnd : Reg A → Bool) (body : Code A) (I : MCfg A → Prop)
    (V Φ : MCfg A → ℕ) (e S : ℕ) (hsz : ∀ c, I c → c.size ≤ S)
    (hstep : ∀ c, I c → cnd c.reg = true → ∃ T, Sp A body c
      (fun c' => I c' ∧ V c' < V c ∧ T + Φ c' ≤ Φ c + e) T S) :
    ∀ (n : ℕ) (c : MCfg A), V c ≤ n → I c →
      Sp A (.while cnd body) c (fun c' => I c' ∧ cnd c'.reg = false)
        (Φ c + V c * (e + 1) + 1) S := by
  intro n
  induction n with
  | zero =>
    intro c hV hI procs ω pos
    cases hc : cnd c.reg with
    | true =>
      obtain ⟨T, hT⟩ := hstep c hI hc
      obtain ⟨c', t, s, hr, hq, ht, hs⟩ := hT procs ω pos
      omega
    | false => exact ⟨c, 1, c.size, Run.whileF hc, ⟨hI, hc⟩, by omega, hsz c hI⟩
  | succ n ih =>
    intro c hV hI procs ω pos
    cases hc : cnd c.reg with
    | false => exact ⟨c, 1, c.size, Run.whileF hc, ⟨hI, hc⟩, by omega, hsz c hI⟩
    | true =>
      obtain ⟨T, hT⟩ := hstep c hI hc
      obtain ⟨c₁, t₁, s₁, hr₁, ⟨hI₁, hV₁, hΦ₁⟩, ht₁, hs₁⟩ := hT procs ω pos
      obtain ⟨c₂, t₂, s₂, hr₂, hq₂, ht₂, hs₂⟩ := ih c₁ (by omega) hI₁ procs ω pos
      refine ⟨c₂, t₁ + t₂ + 1, max s₁ s₂, Run.whileT hc hr₁ hr₂, hq₂, ?_, max_le hs₁ hs₂⟩
      have : (V c) * (e + 1) = (V c - 1) * (e + 1) + (e + 1) := by
        rw [← Nat.succ_mul]; congr 1; omega
      have h4 : V c₁ * (e + 1) ≤ (V c - 1) * (e + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega


theorem Sp.whileT {cnd : Reg A → Bool} {body : Code A} {c : MCfg A} {Q₁ Q₂ : MCfg A → Prop}
    {T₁ T₂ S₁ S₂ : ℕ} (hc : cnd c.reg = true) (hb : Sp A body c Q₁ T₁ S₁)
    (hl : ∀ c₁, Q₁ c₁ → Sp A (.while cnd body) c₁ Q₂ T₂ S₂) :
    Sp A (.while cnd body) c Q₂ (T₁ + T₂ + 1) (max S₁ S₂) := by
  intro procs ω pos
  obtain ⟨c₁, t₁, s₁, hr₁, hq₁, ht₁, hs₁⟩ := hb procs ω pos
  obtain ⟨c₂, t₂, s₂, hr₂, hq₂, ht₂, hs₂⟩ := hl c₁ hq₁ procs ω pos
  exact ⟨c₂, t₁ + t₂ + 1, max s₁ s₂, Run.whileT hc hr₁ hr₂, hq₂, by omega, max_le_max hs₁ hs₂⟩

theorem Sp.whileF {cnd : Reg A → Bool} {body : Code A} {c : MCfg A} (hc : cnd c.reg = false) :
    Sp A (.while cnd body) c (fun c' => c' = c) 1 c.size := fun _ _ _ =>
  ⟨c, 1, c.size, Run.whileF hc, rfl, le_rfl, le_rfl⟩

theorem Sp.op_seq (f : Reg A → Reg A) {b : Code A} {c : MCfg A} {Q : MCfg A → Prop}
    {T S : ℕ} (h : Sp A b ⟨f c.reg, c.stk⟩ Q T S) (hS : c.size ≤ S) :
    Sp A (.seq (.op f) b) c Q (1 + T + 1) S :=
  (Sp.seq (Sp.op f c) (fun c₁ hc₁ => by subst hc₁; exact h)).mono (fun _ h => h) le_rfl
    (max_le hS le_rfl)

/-! ### Stack transfers -/

theorem size_pop (c : MCfg A) (r : Reg A) (k : Stk A) (x : Sym A) (rest : List (Sym A))
    (h : c.stk k = x :: rest) :
    (⟨r, Function.update c.stk k rest⟩ : MCfg A).size + 1 = c.size := by
  have := size_update c r k rest
  rw [h] at this
  simp only [List.length_cons] at this
  omega

theorem size_push (c : MCfg A) (r : Reg A) (k : Stk A) (x : Sym A) :
    (⟨r, Function.update c.stk k (x :: c.stk k)⟩ : MCfg A).size = c.size + 1 := by
  have := size_update c r k (x :: c.stk k)
  simp only [List.length_cons] at this
  omega

theorem update_update_update (f : Stk A → List (Sym A)) {src dst : Stk A} (hne : src ≠ dst)
    (a b r d : List (Sym A)) :
    Function.update (Function.update (Function.update (Function.update f src a) dst b) src r)
      dst d = Function.update (Function.update f src r) dst d := by
  funext k
  by_cases h1 : k = src
  · subst h1; simp [Function.update_of_ne hne]
  · by_cases h2 : k = dst
    · subst h2; simp
    · simp [h1, h2]

/-- One cell moved from `src` to `dst`; the cell is left in `buf 0`. -/
def stepXfer (src dst : Stk A) : Code A :=
  .seq (.pop src fun r y => r.setBuf 0 y) (.push dst fun r => (r.buf 0).getD .b0)

theorem Sp.push' (k : Stk A) (f : Reg A → Sym A) (c : MCfg A) (S : ℕ) (hS : c.size + 1 ≤ S) :
    Sp A (.push k f) c (fun c' => c' = ⟨c.reg, Function.update c.stk k (f c.reg :: c.stk k)⟩)
      1 S := (Sp.push k f c).mono (fun _ h => h) le_rfl hS

theorem stepXfer_sp (src dst : Stk A) (hne : src ≠ dst) (c : MCfg A) (x : Sym A)
    (rest : List (Sym A)) (hs : c.stk src = x :: rest) :
    Sp A (stepXfer src dst) c
      (fun c' => c'.stk = Function.update (Function.update c.stk src rest) dst (x :: c.stk dst) ∧
        c'.reg = c.reg.setBuf 0 (some x) ∧ c'.size = c.size) 3 c.size := by
  have e : (c.stk src).tail = rest := by rw [hs]; rfl
  have e2 : (c.stk src).head? = some x := by rw [hs]; rfl
  have key : Sp A (.seq (.pop src fun r y => r.setBuf 0 y)
      (.push dst fun r => (r.buf 0).getD .b0)) c
      (fun c' => c'.stk = Function.update (Function.update c.stk src rest) dst (x :: c.stk dst) ∧
        c'.reg = c.reg.setBuf 0 (some x) ∧ c'.size = c.size) (1 + 1 + 1) (max c.size c.size) :=
    Sp.seq (Sp.pop src (fun r y => r.setBuf 0 y) c) (fun c₁ hc₁ => by
      have h1 := size_pop c (c.reg.setBuf 0 (c.stk src).head?) src x rest hs
      refine (Sp.push' dst (fun r => (r.buf 0).getD .b0) c₁ c.size (by
        subst hc₁; rw [e]; omega)).mono (fun c' hc' => ?_) le_rfl le_rfl
      subst hc₁ hc'
      have h2 := size_push (⟨c.reg.setBuf 0 (c.stk src).head?, Function.update c.stk src rest⟩ :
        MCfg A) (c.reg.setBuf 0 (c.stk src).head?) dst
        (((c.reg.setBuf 0 (c.stk src).head?).buf 0).getD .b0)
      simp only [e, e2] at h1 h2 ⊢
      refine ⟨?_, ?_, ?_⟩
      · simp [Function.update_of_ne hne.symm]
      · simp
      · omega)
  exact key.mono (fun c' h => h) (by omega) (by simp)


/-- The loop that moves cells from `src` to `dst` through the first cell satisfying `stop`. -/
def moveLoop (src dst : Stk A) (stop : Sym A → Bool) : Code A :=
  .while (fun r => r.flag 0)
    (.seq (stepXfer src dst)
      (.op fun r => r.setFlag 0 (match r.buf 0 with | some x => !stop x | none => false)))

/-- The register after the body of a transfer loop: flag `0` says "keep going". -/
theorem stepFlag_sp (src dst : Stk A) (hne : src ≠ dst) (stop : Sym A → Bool) (c : MCfg A)
    (x : Sym A) (rest : List (Sym A)) (hs : c.stk src = x :: rest) :
    Sp A (.seq (stepXfer src dst)
      (.op fun r => r.setFlag 0 (match r.buf 0 with | some x => !stop x | none => false))) c
      (fun c' => c'.stk = Function.update (Function.update c.stk src rest) dst (x :: c.stk dst) ∧
        c'.reg.flag 0 = !stop x ∧ c'.size = c.size) (3 + 1 + 1) (max c.size c.size) :=
  Sp.seq (stepXfer_sp src dst hne c x rest hs) (fun c₁ ⟨h1a, h1b, h1c⟩ =>
    (Sp.op _ c₁).mono (fun c' hc' => by
      subst hc'
      refine ⟨h1a, ?_, h1c⟩
      change (c₁.reg.setFlag 0 _).flag 0 = _
      rw [h1b]; simp) le_rfl (by omega))

theorem moveLoop_sp (src dst : Stk A) (hne : src ≠ dst) (stop : Sym A → Bool) :
    ∀ (ys : List (Sym A)), (∀ x ∈ ys, stop x = false) → ∀ (s : Sym A), stop s = true →
    ∀ (rest : List (Sym A)) (c : MCfg A), c.stk src = ys ++ s :: rest → c.reg.flag 0 = true →
    Sp A (moveLoop src dst stop) c
      (fun c' => c'.stk = Function.update (Function.update c.stk src rest) dst
        ((ys ++ [s]).reverse ++ c.stk dst) ∧ c'.size = c.size)
      (6 * ys.length + 7) c.size := by
  intro ys
  induction ys with
  | nil =>
    intro _ s hs rest c hc hf
    have hb := stepFlag_sp src dst hne stop c s rest (by simpa using hc)
    have hl : ∀ c₁ : MCfg A, (c₁.stk = Function.update (Function.update c.stk src rest) dst
        (s :: c.stk dst) ∧ c₁.reg.flag 0 = !stop s ∧ c₁.size = c.size) →
        Sp A (moveLoop src dst stop) c₁ (fun c' => c'.stk = Function.update
          (Function.update c.stk src rest) dst (s :: c.stk dst) ∧ c'.size = c.size) 1 c.size := by
      rintro c₁ ⟨h1a, h1b, h1c⟩
      refine (Sp.whileF (cnd := fun r => r.flag 0) (body := _) (c := c₁)
        (by simp [h1b, hs])).mono (fun c' hc' => ?_) le_rfl (by omega)
      subst hc'; exact ⟨h1a, h1c⟩
    refine (Sp.whileT (cnd := fun r => r.flag 0) hf hb hl).mono ?_ (by simp) (by simp)
    intro c' ⟨h1, h2⟩
    exact ⟨by simpa using h1, h2⟩
  | cons y ys ih =>
    intro hys s hs rest c hc hf
    have hy : stop y = false := hys y (by simp)
    have hb := stepFlag_sp src dst hne stop c y (ys ++ s :: rest) (by simpa using hc)
    have hl : ∀ c₁ : MCfg A, (c₁.stk = Function.update (Function.update c.stk src
        (ys ++ s :: rest)) dst (y :: c.stk dst) ∧ c₁.reg.flag 0 = !stop y ∧
        c₁.size = c.size) →
        Sp A (moveLoop src dst stop) c₁ (fun c' => c'.stk = Function.update
          (Function.update c.stk src rest) dst (((y :: ys) ++ [s]).reverse ++ c.stk dst) ∧
          c'.size = c.size) (6 * ys.length + 7) c.size := by
      rintro c₁ ⟨h1a, h1b, h1c⟩
      have := ih (fun x hx => hys x (by simp [hx])) s hs rest c₁
        (by simp [h1a, Function.update_of_ne hne]) (by simp [h1b, hy])
      refine this.mono (fun c' ⟨h2, h3⟩ => ⟨?_, by omega⟩) (by omega) (by omega)
      rw [h2, h1a, update_update_update _ hne]
      simp
    refine (Sp.whileT (cnd := fun r => r.flag 0) hf hb hl).mono (fun c' h => h)
      (by simp only [List.length_cons]; omega) (by simp)


/-- Move cells from `src` to `dst` through the first cell satisfying `stop` (inclusive). -/
def moveThrough (src dst : Stk A) (stop : Sym A → Bool) : Code A :=
  .seq (.op fun r => r.setFlag 0 true) (moveLoop src dst stop)

theorem moveThrough_sp (src dst : Stk A) (hne : src ≠ dst) (stop : Sym A → Bool)
    (ys : List (Sym A)) (hys : ∀ x ∈ ys, stop x = false) (s : Sym A) (hs : stop s = true)
    (rest : List (Sym A)) (c : MCfg A) (hc : c.stk src = ys ++ s :: rest) :
    Sp A (moveThrough src dst stop) c
      (fun c' => c'.stk = Function.update (Function.update c.stk src rest) dst
        ((ys ++ [s]).reverse ++ c.stk dst) ∧ c'.size = c.size)
      (6 * ys.length + 9) c.size := by
  have hf : (⟨(fun r : Reg A => r.setFlag 0 true) c.reg, c.stk⟩ : MCfg A).reg.flag 0 = true := by
    show (c.reg.setFlag 0 true).flag 0 = true
    simp
  have h := moveLoop_sp src dst hne stop ys hys s hs rest
    (⟨(fun r : Reg A => r.setFlag 0 true) c.reg, c.stk⟩ : MCfg A) hc hf
  exact (Sp.op_seq _ (h.mono (fun c' h => h) le_rfl le_rfl) le_rfl).mono (fun c' h => h)
    (by omega) le_rfl

/-- Discard cells of `src` through the first cell satisfying `stop` (inclusive). -/
def dropLoop (src : Stk A) (stop : Sym A → Bool) : Code A :=
  .while (fun r => r.flag 0)
    (.seq (.pop src fun r y => r.setBuf 0 y)
      (.op fun r => r.setFlag 0 (match r.buf 0 with | some x => !stop x | none => false)))

theorem dropBody_sp (src : Stk A) (stop : Sym A → Bool) (c : MCfg A) (x : Sym A)
    (rest : List (Sym A)) (hs : c.stk src = x :: rest) :
    Sp A (.seq (.pop src fun r y => r.setBuf 0 y)
      (.op fun r => r.setFlag 0 (match r.buf 0 with | some x => !stop x | none => false))) c
      (fun c' => c'.stk = Function.update c.stk src rest ∧ c'.reg.flag 0 = !stop x ∧
        c'.size + 1 = c.size) (1 + 1 + 1) (max c.size c.size) := by
  have e : (c.stk src).tail = rest := by rw [hs]; rfl
  have e2 : (c.stk src).head? = some x := by rw [hs]; rfl
  have h1 := size_pop c (c.reg.setBuf 0 (c.stk src).head?) src x rest hs
  refine Sp.seq (Sp.pop src (fun r y => r.setBuf 0 y) c) (fun c₁ hc₁ =>
    (Sp.op _ c₁).mono (fun c' hc' => ?_) le_rfl (by subst hc₁; simp only [e] at h1 ⊢; omega))
  subst hc' hc₁
  simp only [e, e2] at h1 ⊢
  refine ⟨trivial, ?_, h1⟩
  simp

theorem dropLoop_sp (src : Stk A) (stop : Sym A → Bool) :
    ∀ (ys : List (Sym A)), (∀ x ∈ ys, stop x = false) → ∀ (s : Sym A), stop s = true →
    ∀ (rest : List (Sym A)) (c : MCfg A), c.stk src = ys ++ s :: rest → c.reg.flag 0 = true →
    Sp A (dropLoop src stop) c
      (fun c' => c'.stk = Function.update c.stk src rest ∧ c'.size + ys.length + 1 = c.size)
      (4 * ys.length + 5) c.size := by
  intro ys
  induction ys with
  | nil =>
    intro _ s hs rest c hc hf
    have hb := dropBody_sp src stop c s rest (by simpa using hc)
    have hl : ∀ c₁ : MCfg A, (c₁.stk = Function.update c.stk src rest ∧
        c₁.reg.flag 0 = !stop s ∧ c₁.size + 1 = c.size) →
        Sp A (dropLoop src stop) c₁ (fun c' => c'.stk = Function.update c.stk src rest ∧
          c'.size + ([] : List (Sym A)).length + 1 = c.size) 1 c.size := by
      rintro c₁ ⟨h1a, h1b, h1c⟩
      refine (Sp.whileF (cnd := fun r => r.flag 0) (body := _) (c := c₁)
        (by simp [h1b, hs])).mono (fun c' hc' => ?_) le_rfl (by omega)
      subst hc'; exact ⟨h1a, by simpa using h1c⟩
    exact (Sp.whileT (cnd := fun r => r.flag 0) hf hb hl).mono (fun c' h => h)
      (by simp) (by simp)
  | cons y ys ih =>
    intro hys s hs rest c hc hf
    have hy : stop y = false := hys y (by simp)
    have hb := dropBody_sp src stop c y (ys ++ s :: rest) (by simpa using hc)
    have hl : ∀ c₁ : MCfg A, (c₁.stk = Function.update c.stk src (ys ++ s :: rest) ∧
        c₁.reg.flag 0 = !stop y ∧ c₁.size + 1 = c.size) →
        Sp A (dropLoop src stop) c₁ (fun c' => c'.stk = Function.update c.stk src rest ∧
          c'.size + (y :: ys).length + 1 = c.size) (4 * ys.length + 5) c.size := by
      rintro c₁ ⟨h1a, h1b, h1c⟩
      have := ih (fun x hx => hys x (by simp [hx])) s hs rest c₁ (by simp [h1a]) (by simp [h1b, hy])
      refine this.mono (fun c' ⟨h2, h3⟩ => ⟨?_, by simp only [List.length_cons]; omega⟩)
        le_rfl (by omega)
      rw [h2, h1a]; simp
    exact (Sp.whileT (cnd := fun r => r.flag 0) hf hb hl).mono (fun c' h => h)
      (by simp only [List.length_cons]; omega) (by simp)


/-- Discard cells of `src` through the first cell satisfying `stop` (inclusive). -/
def dropThrough (src : Stk A) (stop : Sym A → Bool) : Code A :=
  .seq (.op fun r => r.setFlag 0 true) (dropLoop src stop)

theorem dropThrough_sp (src : Stk A) (stop : Sym A → Bool)
    (ys : List (Sym A)) (hys : ∀ x ∈ ys, stop x = false) (s : Sym A) (hs : stop s = true)
    (rest : List (Sym A)) (c : MCfg A) (hc : c.stk src = ys ++ s :: rest) :
    Sp A (dropThrough src stop) c
      (fun c' => c'.stk = Function.update c.stk src rest ∧ c'.size + ys.length + 1 = c.size)
      (4 * ys.length + 7) c.size := by
  have hf : (⟨(fun r : Reg A => r.setFlag 0 true) c.reg, c.stk⟩ : MCfg A).reg.flag 0 = true := by
    show (c.reg.setFlag 0 true).flag 0 = true
    simp
  have h := dropLoop_sp src stop ys hys s hs rest
    (⟨(fun r : Reg A => r.setFlag 0 true) c.reg, c.stk⟩ : MCfg A) hc hf
  exact (Sp.op_seq _ (h.mono (fun c' h => h) le_rfl le_rfl) le_rfl).mono (fun c' h => h)
    (by omega) le_rfl

/-- Move cells from `src` to `dst` up to, but excluding, the first cell satisfying `stop`. -/
def untilLoop (src dst : Stk A) (stop : Sym A → Bool) : Code A :=
  .while (fun r => r.flag 0)
    (.seq (.pop src fun r y => r.setBuf 0 y)
      (.ite (fun r => match r.buf 0 with | some x => stop x | none => true)
        (.seq (.push src fun r => (r.buf 0).getD .b0) (.op fun r => r.setFlag 0 false))
        (.push dst fun r => (r.buf 0).getD .b0)))

theorem untilBody_stop_sp (src dst : Stk A) (stop : Sym A → Bool)
    (c : MCfg A) (x : Sym A) (rest : List (Sym A)) (hs : c.stk src = x :: rest)
    (hx : stop x = true) :
    Sp A (.seq (.pop src fun r y => r.setBuf 0 y)
      (.ite (fun r => match r.buf 0 with | some x => stop x | none => true)
        (.seq (.push src fun r => (r.buf 0).getD .b0) (.op fun r => r.setFlag 0 false))
        (.push dst fun r => (r.buf 0).getD .b0))) c
      (fun c' => c'.stk = c.stk ∧ c'.reg.flag 0 = false ∧ c'.size = c.size)
      (1 + (1 + 1 + 1 + 1) + 1) (max c.size c.size) := by
  have e : (c.stk src).tail = rest := by rw [hs]; rfl
  have e2 : (c.stk src).head? = some x := by rw [hs]; rfl
  have h1 := size_pop c (c.reg.setBuf 0 (c.stk src).head?) src x rest hs
  refine Sp.seq (Sp.pop src (fun r y => r.setBuf 0 y) c) (fun c₁ hc₁ => ?_)
  have hreg : c₁.reg = c.reg.setBuf 0 (some x) := by rw [hc₁]; simp [e2]
  have hstk : c₁.stk = Function.update c.stk src rest := by rw [hc₁]; simp [e]
  have hsz : c₁.size + 1 = c.size := by subst hc₁; simp only [e] at h1 ⊢; omega
  refine (Sp.ite (T := 1 + 1 + 1) (S := c.size) ?_ ?_).mono (fun c' h => h) le_rfl (by omega)
  · intro _
    have hp : Sp A (.push src fun r => (r.buf 0).getD .b0) c₁
        (fun c₂ => c₂.stk = c.stk ∧ c₂.size = c.size) 1 c.size := by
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


theorem untilBody_go_sp (src dst : Stk A) (hne : src ≠ dst) (stop : Sym A → Bool)
    (c : MCfg A) (x : Sym A) (rest : List (Sym A)) (hs : c.stk src = x :: rest)
    (hx : stop x = false) :
    Sp A (.seq (.pop src fun r y => r.setBuf 0 y)
      (.ite (fun r => match r.buf 0 with | some x => stop x | none => true)
        (.seq (.push src fun r => (r.buf 0).getD .b0) (.op fun r => r.setFlag 0 false))
        (.push dst fun r => (r.buf 0).getD .b0))) c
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
  refine (Sp.ite (T := 1) (S := c.size) ?_ ?_).mono (fun c' h => h) le_rfl (by omega)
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

theorem untilLoop_sp (src dst : Stk A) (hne : src ≠ dst) (stop : Sym A → Bool) :
    ∀ (ys : List (Sym A)), (∀ x ∈ ys, stop x = false) → ∀ (s : Sym A), stop s = true →
    ∀ (rest : List (Sym A)) (c : MCfg A), c.stk src = ys ++ s :: rest → c.reg.flag 0 = true →
    Sp A (untilLoop src dst stop) c
      (fun c' => c'.stk = Function.update (Function.update c.stk src (s :: rest)) dst
        (ys.reverse ++ c.stk dst) ∧ c'.size = c.size) (5 * ys.length + 8) c.size := by
  intro ys
  induction ys with
  | nil =>
    intro _ s hs rest c hc hf
    have hb := untilBody_stop_sp src dst stop c s rest (by simpa using hc) hs
    have hl : ∀ c₁ : MCfg A, (c₁.stk = c.stk ∧ c₁.reg.flag 0 = false ∧ c₁.size = c.size) →
        Sp A (untilLoop src dst stop) c₁ (fun c' => c'.stk = Function.update
          (Function.update c.stk src (s :: rest)) dst
          (([] : List (Sym A)).reverse ++ c.stk dst) ∧ c'.size = c.size) 1 c.size := by
      rintro c₁ ⟨h1a, h1b, h1c⟩
      refine (Sp.whileF (cnd := fun r => r.flag 0) (body := _) (c := c₁)
        (by simp [h1b])).mono (fun c' hc' => ?_) le_rfl (by omega)
      subst hc'
      have hc2 : c.stk src = s :: rest := by simpa using hc
      refine ⟨?_, h1c⟩
      have h3 : Function.update c.stk src (s :: rest) = c.stk := by
        rw [← hc2]; exact Function.update_eq_self _ _
      simp [h1a, h3]
    exact (Sp.whileT (cnd := fun r => r.flag 0) hf hb hl).mono (fun c' h => h)
      (by simp) (by simp)
  | cons y ys ih =>
    intro hys s hs rest c hc hf
    have hy : stop y = false := hys y (by simp)
    have hb := untilBody_go_sp src dst hne stop c y (ys ++ s :: rest) (by simpa using hc) hy
    have hl : ∀ c₁ : MCfg A, (c₁.stk = Function.update (Function.update c.stk src
        (ys ++ s :: rest)) dst (y :: c.stk dst) ∧ c₁.reg.flag 0 = c.reg.flag 0 ∧
        c₁.size = c.size) →
        Sp A (untilLoop src dst stop) c₁ (fun c' => c'.stk = Function.update
          (Function.update c.stk src (s :: rest)) dst
          ((y :: ys).reverse ++ c.stk dst) ∧ c'.size = c.size) (5 * ys.length + 8) c.size := by
      rintro c₁ ⟨h1a, h1b, h1c⟩
      have := ih (fun x hx => hys x (by simp [hx])) s hs rest c₁
        (by simp [h1a, Function.update_of_ne hne]) (by simp [h1b, hf])
      refine this.mono (fun c' ⟨h2, h3⟩ => ⟨?_, by omega⟩) (by omega) (by omega)
      rw [h2, h1a, update_update_update _ hne]
      simp
    exact (Sp.whileT (cnd := fun r => r.flag 0) hf hb hl).mono (fun c' h => h)
      (by simp only [List.length_cons]; omega) (by simp)


/-- Move cells from `src` to `dst` up to, but excluding, the first cell satisfying `stop`. -/
def moveUntil (src dst : Stk A) (stop : Sym A → Bool) : Code A :=
  .seq (.op fun r => r.setFlag 0 true) (untilLoop src dst stop)

theorem moveUntil_sp (src dst : Stk A) (hne : src ≠ dst) (stop : Sym A → Bool)
    (ys : List (Sym A)) (hys : ∀ x ∈ ys, stop x = false) (s : Sym A) (hs : stop s = true)
    (rest : List (Sym A)) (c : MCfg A) (hc : c.stk src = ys ++ s :: rest) :
    Sp A (moveUntil src dst stop) c
      (fun c' => c'.stk = Function.update (Function.update c.stk src (s :: rest)) dst
        (ys.reverse ++ c.stk dst) ∧ c'.size = c.size)
      (5 * ys.length + 10) c.size := by
  have hf : (⟨(fun r : Reg A => r.setFlag 0 true) c.reg, c.stk⟩ : MCfg A).reg.flag 0 = true := by
    show (c.reg.setFlag 0 true).flag 0 = true
    simp
  have h := untilLoop_sp src dst hne stop ys hys s hs rest
    (⟨(fun r : Reg A => r.setFlag 0 true) c.reg, c.stk⟩ : MCfg A) hc hf
  exact (Sp.op_seq _ (h.mono (fun c' h => h) le_rfl le_rfl) le_rfl).mono (fun c' h => h)
    (by omega) le_rfl

/-- Move all cells from `src` to `dst`. -/
def allLoop (src dst : Stk A) : Code A :=
  .while (fun r => r.flag 0)
    (.seq (.pop src fun r y => r.setBuf 0 y)
      (.ite (fun r => (r.buf 0).isSome)
        (.push dst fun r => (r.buf 0).getD .b0)
        (.op fun r => r.setFlag 0 false)))

theorem allBody_go_sp (src dst : Stk A) (hne : src ≠ dst) (c : MCfg A) (x : Sym A)
    (rest : List (Sym A)) (hs : c.stk src = x :: rest) :
    Sp A (.seq (.pop src fun r y => r.setBuf 0 y)
      (.ite (fun r => (r.buf 0).isSome)
        (.push dst fun r => (r.buf 0).getD .b0)
        (.op fun r => r.setFlag 0 false))) c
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
  refine (Sp.ite (T := 1) (S := c.size) ?_ ?_).mono (fun c' h => h) le_rfl (by omega)
  · intro _
    refine (Sp.push' dst (fun r => (r.buf 0).getD .b0) c₁ c.size (by omega)).mono
      (fun c' hc' => ?_) le_rfl le_rfl
    subst hc'
    have h2 := size_push c₁ c₁.reg dst ((c₁.reg.buf 0).getD .b0)
    refine ⟨?_, ?_, ?_⟩
    · simp [hreg, hstk, Function.update_of_ne hne.symm]
    · simp [hreg]
    · omega
  · intro hf
    simp [hreg] at hf

theorem allBody_end_sp (src dst : Stk A) (c : MCfg A) (hs : c.stk src = []) :
    Sp A (.seq (.pop src fun r y => r.setBuf 0 y)
      (.ite (fun r => (r.buf 0).isSome)
        (.push dst fun r => (r.buf 0).getD .b0)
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


theorem allLoop_sp (src dst : Stk A) (hne : src ≠ dst) :
    ∀ (ys : List (Sym A)) (c : MCfg A), c.stk src = ys → c.reg.flag 0 = true →
    Sp A (allLoop src dst) c
      (fun c' => c'.stk = Function.update (Function.update c.stk src []) dst
        (ys.reverse ++ c.stk dst) ∧ c'.size = c.size) (5 * ys.length + 6) c.size := by
  intro ys
  induction ys with
  | nil =>
    intro c hc hf
    have hb := allBody_end_sp src dst c hc
    have hl : ∀ c₁ : MCfg A, (c₁.stk = c.stk ∧ c₁.reg.flag 0 = false ∧ c₁.size = c.size) →
        Sp A (allLoop src dst) c₁ (fun c' => c'.stk = Function.update
          (Function.update c.stk src []) dst (([] : List (Sym A)).reverse ++ c.stk dst) ∧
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
    have hb := allBody_go_sp src dst hne c y ys hc
    have hl : ∀ c₁ : MCfg A, (c₁.stk = Function.update (Function.update c.stk src ys) dst
        (y :: c.stk dst) ∧ c₁.reg.flag 0 = c.reg.flag 0 ∧ c₁.size = c.size) →
        Sp A (allLoop src dst) c₁ (fun c' => c'.stk = Function.update
          (Function.update c.stk src []) dst ((y :: ys).reverse ++ c.stk dst) ∧
          c'.size = c.size) (5 * ys.length + 6) c.size := by
      rintro c₁ ⟨h1a, h1b, h1c⟩
      have := ih c₁ (by simp [h1a, Function.update_of_ne hne]) (by simp [h1b, hf])
      refine this.mono (fun c' ⟨h2, h3⟩ => ⟨?_, by omega⟩) (by omega) (by omega)
      rw [h2, h1a, update_update_update _ hne]
      simp
    exact (Sp.whileT (cnd := fun r => r.flag 0) hf hb hl).mono (fun c' h => h)
      (by simp only [List.length_cons]; omega) (by simp)

/-- Move all cells from `src` to `dst` (`src` ends empty). -/
def moveAll (src dst : Stk A) : Code A :=
  .seq (.op fun r => r.setFlag 0 true) (allLoop src dst)

theorem moveAll_sp (src dst : Stk A) (hne : src ≠ dst) (ys : List (Sym A)) (c : MCfg A)
    (hc : c.stk src = ys) :
    Sp A (moveAll src dst) c
      (fun c' => c'.stk = Function.update (Function.update c.stk src []) dst
        (ys.reverse ++ c.stk dst) ∧ c'.size = c.size) (5 * ys.length + 8) c.size := by
  have hf : (⟨(fun r : Reg A => r.setFlag 0 true) c.reg, c.stk⟩ : MCfg A).reg.flag 0 = true := by
    show (c.reg.setFlag 0 true).flag 0 = true
    simp
  have h := allLoop_sp src dst hne ys
    (⟨(fun r : Reg A => r.setFlag 0 true) c.reg, c.stk⟩ : MCfg A) hc hf
  exact (Sp.op_seq _ (h.mono (fun c' h => h) le_rfl le_rfl) le_rfl).mono (fun c' h => h)
    (by omega) le_rfl


/-! ### Pushing a constant list -/

/-- Push the cells of `l` onto `k`, so that the first cell of `l` ends on top. -/
def pushList (k : Stk A) : List (Sym A) → Code A
  | [] => .op id
  | x :: l => .seq (pushList k l) (.push k fun _ => x)

theorem pushList_sp (k : Stk A) :
    ∀ (l : List (Sym A)) (c : MCfg A), Sp A (pushList k l) c
      (fun c' => c'.stk = Function.update c.stk k (l ++ c.stk k) ∧ c'.size = c.size + l.length)
      (2 * l.length + 1) (c.size + l.length) := by
  intro l
  induction l with
  | nil =>
    intro c
    refine (Sp.op id c).mono (fun c' h => ?_) le_rfl (by simp)
    subst h
    exact ⟨by simp, by simp⟩
  | cons x l ih =>
    intro c
    have h1 := ih c
    have h2 : Sp A (pushList k (x :: l)) c
        (fun c' => c'.stk = Function.update c.stk k ((x :: l) ++ c.stk k) ∧
          c'.size = c.size + (x :: l).length) (2 * l.length + 1 + 1 + 1)
        (max (c.size + l.length) (c.size + l.length + 1)) :=
      Sp.seq (T₁ := 2 * l.length + 1) (T₂ := 1) (S₂ := c.size + l.length + 1) h1
        (fun c₁ ⟨h1a, h1b⟩ =>
        (Sp.push' k (fun _ => x) c₁ (c.size + l.length + 1) (by omega)).mono
          (fun c' hc' => by
            subst hc'
            have := size_push c₁ c₁.reg k x
            refine ⟨?_, ?_⟩
            · simp [h1a]
            · simp only [List.length_cons]; omega) le_rfl le_rfl)
    exact h2.mono (fun c' h => h) (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega)


/-- Pop the top of `k` into `buf 0`. -/
theorem popBuf_sp (k : Stk A) (c : MCfg A) (x : Sym A) (rest : List (Sym A))
    (hs : c.stk k = x :: rest) :
    Sp A (.pop k fun r y => r.setBuf 0 y) c
      (fun c₁ => c₁.stk = Function.update c.stk k rest ∧ c₁.reg = c.reg.setBuf 0 (some x) ∧
        c₁.size + 1 = c.size) 1 c.size := by
  have e : (c.stk k).tail = rest := by rw [hs]; rfl
  have e2 : (c.stk k).head? = some x := by rw [hs]; rfl
  have h1 := size_pop c (c.reg.setBuf 0 (c.stk k).head?) k x rest hs
  refine (Sp.pop k (fun r y => r.setBuf 0 y) c).mono (fun c₁ hc₁ => ?_) le_rfl le_rfl
  subst hc₁
  simp only [e, e2] at h1 ⊢
  exact ⟨trivial, trivial, h1⟩

/-- Pop from an empty stack: the register gets `none`. -/
theorem popBuf_nil_sp (k : Stk A) (c : MCfg A) (hs : c.stk k = []) :
    Sp A (.pop k fun r y => r.setBuf 0 y) c
      (fun c₁ => c₁.stk = c.stk ∧ c₁.reg = c.reg.setBuf 0 none ∧ c₁.size = c.size) 1 c.size := by
  have e : (c.stk k).tail = [] := by rw [hs]; rfl
  have e2 : (c.stk k).head? = none := by rw [hs]; rfl
  have hstk : Function.update c.stk k (c.stk k).tail = c.stk := by
    rw [e, ← hs]; exact Function.update_eq_self _ _
  refine (Sp.pop k (fun r y => r.setBuf 0 y) c).mono (fun c₁ hc₁ => ?_) le_rfl le_rfl
  subst hc₁
  simp [e2, hstk]
  rfl

/-- Setting a flag does not move any stack. -/
theorem setFlag_sp (f : Fin 8) (b : Bool) (c : MCfg A) :
    Sp A (.op fun r => r.setFlag f b) c
      (fun c' => c'.stk = c.stk ∧ c'.reg = c.reg.setFlag f b ∧ c'.size = c.size) 1 c.size :=
  (Sp.op _ c).mono (fun c' h => by subst h; exact ⟨rfl, rfl, rfl⟩) le_rfl le_rfl

/-! ### The invariant `RepE` -/

theorem RepE.setE {ctx : List (Sym A)} {fr : Frame} {es : List ℤ} {c c' : MCfg A}
    (h : RepE A ctx fr es c) {l : List (Sym A)} (hc : c'.stk = Function.update c.stk .E l)
    {es' : List ℤ} (hl : l = (es'.map (encInt A)).flatten) : RepE A ctx fr es' c' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hc, h1]
  · simp [hc, h2]
  · simp [hc, hl]
  · intro i; simp [hc, h4 i]
  · intro i; simp [hc, h5 i]
  · simp [hc, h6]
  · simp [hc, h7]

theorem RepE.size_eq {ctx : List (Sym A)} {fr : Frame} {es : List ℤ} {c : MCfg A}
    (h : RepE A ctx fr es c) :
    c.size = ctx.length + (encFrame A fr).length + ((es.map (encInt A)).flatten).length := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  unfold SM.Cfg.size
  have hsub : ({Stk.L, Stk.R, Stk.E} : Finset (Stk A)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (f := fun k => (c.stk k).length) (by
    intro k _ hk
    cases k with
    | inp => simp [h7]
    | out => simp [h6]
    | L => simp at hk
    | R => simp at hk
    | E => simp at hk
    | W i => simp [h4 i]
    | aL i => simp [(h5 i).1]
    | aR i => simp [(h5 i).2])]
  simp [h1, h2, h3]
  omega

/-- `c'` agrees with `c` except on `R`, `W 0`, `E`, which hold `r`, `w`, `e`. -/
def Tri (c c' : MCfg A) (r w e : List (Sym A)) : Prop :=
  c'.stk .R = r ∧ c'.stk (.W 0) = w ∧ c'.stk .E = e ∧
    ∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .E → c'.stk k = c.stk k

theorem Tri.trans {c c₁ c₂ : MCfg A} {r w e r' w' e' : List (Sym A)} (h₁ : Tri c c₁ r w e)
    (h₂ : Tri c₁ c₂ r' w' e') : Tri c c₂ r' w' e' :=
  ⟨h₂.1, h₂.2.1, h₂.2.2.1, fun k a b d => by rw [h₂.2.2.2 k a b d, h₁.2.2.2 k a b d]⟩

theorem Tri.refl (c : MCfg A) : Tri c c (c.stk .R) (c.stk (.W 0)) (c.stk .E) :=
  ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩

theorem RepE.ofTri {ctx : List (Sym A)} {fr fr' : Frame} {es es' : List ℤ} {c c' : MCfg A}
    (h : RepE A ctx fr es c) {r w e : List (Sym A)} (ht : Tri c c' r w e)
    (hr : r = encFrame A fr') (hw : w = []) (he : e = (es'.map (encInt A)).flatten) :
    RepE A ctx fr' es' c' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨t1, t2, t3, t4⟩ := ht
  refine ⟨by rw [t1, hr], ?_, by rw [t3, he], ?_, ?_, ?_, ?_⟩
  · rw [t4 .L (by simp) (by simp) (by simp), h2]
  · intro i
    by_cases hi : i = 0
    · subst hi; rw [t2, hw]
    · rw [t4 (.W i) (by simp) (by simpa using hi) (by simp), h4 i]
  · intro i
    rw [t4 (.aL i) (by simp) (by simp) (by simp), t4 (.aR i) (by simp) (by simp) (by simp)]
    exact h5 i
  · rw [t4 .out (by simp) (by simp) (by simp), h6]
  · rw [t4 .inp (by simp) (by simp) (by simp), h7]

theorem tri_RW {c c₁ : MCfg A} {a b : List (Sym A)}
    (hc : c₁.stk = Function.update (Function.update c.stk .R a) (.W 0) b) :
    Tri c c₁ a b (c.stk .E) := by
  refine ⟨by simp [hc], by simp [hc], by simp [hc], fun k h1 h2 h3 => ?_⟩
  rw [hc]; simp [Function.update_of_ne h1, Function.update_of_ne h2]

theorem Tri.setR {c c₁ c₂ : MCfg A} {r w e : List (Sym A)} (h : Tri c c₁ r w e)
    {a : List (Sym A)} (hc : c₂.stk = Function.update c₁.stk .R a) : Tri c c₂ a w e := by
  refine ⟨by simp [hc], by simp [hc, h.2.1], by simp [hc, h.2.2.1], fun k h1 h2 h3 => ?_⟩
  rw [hc, Function.update_of_ne h1]; exact h.2.2.2 k h1 h2 h3

theorem Tri.moveEW {c c₁ c₂ : MCfg A} {r w e : List (Sym A)} (h : Tri c c₁ r w e)
    {e' w' : List (Sym A)}
    (hc : c₂.stk = Function.update (Function.update c₁.stk .E e') (.W 0) w') :
    Tri c c₂ r w' e' := by
  refine ⟨by simp [hc, h.1], by simp [hc], by simp [hc], fun k h1 h2 h3 => ?_⟩
  rw [hc, Function.update_of_ne h2, Function.update_of_ne h3]; exact h.2.2.2 k h1 h2 h3

theorem Tri.moveWR {c c₁ c₂ : MCfg A} {r w e : List (Sym A)} (h : Tri c c₁ r w e)
    {w' r' : List (Sym A)}
    (hc : c₂.stk = Function.update (Function.update c₁.stk (.W 0) w') .R r') :
    Tri c c₂ r' w' e := by
  refine ⟨by simp [hc], by simp [hc], by simp [hc, h.2.2.1], fun k h1 h2 h3 => ?_⟩
  rw [hc, Function.update_of_ne h1, Function.update_of_ne h2]; exact h.2.2.2 k h1 h2 h3

/-- Discard cells of `src` up to, but excluding, the first cell satisfying `stop`. -/
def dropUntilLoop (src : Stk A) (stop : Sym A → Bool) : Code A :=
  .while (fun r => r.flag 0)
    (.seq (.pop src fun r y => r.setBuf 0 y)
      (.ite (fun r => match r.buf 0 with | some x => stop x | none => true)
        (.seq (.push src fun r => (r.buf 0).getD .b0) (.op fun r => r.setFlag 0 false))
        (.op id)))

theorem dropUntilBody_stop_sp (src : Stk A) (stop : Sym A → Bool)
    (c : MCfg A) (x : Sym A) (rest : List (Sym A)) (hs : c.stk src = x :: rest)
    (hx : stop x = true) :
    Sp A (.seq (.pop src fun r y => r.setBuf 0 y)
      (.ite (fun r => match r.buf 0 with | some x => stop x | none => true)
        (.seq (.push src fun r => (r.buf 0).getD .b0) (.op fun r => r.setFlag 0 false))
        (.op id))) c
      (fun c' => c'.stk = c.stk ∧ c'.reg.flag 0 = false ∧ c'.size = c.size)
      (1 + (1 + 1 + 1 + 1) + 1) (max c.size c.size) := by
  have hp := popBuf_sp src c x rest hs
  refine Sp.seq (T₁ := 1) (T₂ := 1 + 1 + 1 + 1) (S₂ := c.size) hp (fun c₁ ⟨hq1, hq2, hq3⟩ => ?_)
  refine (Sp.ite (T := 1 + 1 + 1) (S := c.size) ?_ ?_).mono (fun c' h => h) (by omega) le_rfl
  · intro _
    have hpush : Sp A (.push src fun r => (r.buf 0).getD .b0) c₁
        (fun c₂ => c₂.stk = c.stk ∧ c₂.size = c.size) 1 c.size := by
      refine (Sp.push' src (fun r => (r.buf 0).getD .b0) c₁ c.size (by omega)).mono
        (fun c₂ hc₂ => ?_) le_rfl le_rfl
      subst hc₂
      have h2 := size_push c₁ c₁.reg src ((c₁.reg.buf 0).getD .b0)
      refine ⟨?_, by omega⟩
      simp only [hq2, hq1, Reg.setBuf_buf_same, Option.getD_some, Function.update_idem,
        Function.update_self]
      rw [← hs]; exact Function.update_eq_self _ _
    refine (Sp.seq (T₁ := 1) (T₂ := 1) (S₂ := c.size) hpush (fun c₂ ⟨h2a, h2b⟩ =>
      (setFlag_sp 0 false c₂).mono (fun c' ⟨h3a, h3b, h3c⟩ => ⟨?_, ?_, ?_⟩) le_rfl
        (by omega))).mono (fun c' h => h) (by omega) (by omega)
    · rw [h3a, h2a]
    · rw [h3b]; simp
    · omega
  · intro hf
    simp [hq2, hx] at hf

theorem dropUntilBody_go_sp (src : Stk A) (stop : Sym A → Bool)
    (c : MCfg A) (x : Sym A) (rest : List (Sym A)) (hs : c.stk src = x :: rest)
    (hx : stop x = false) :
    Sp A (.seq (.pop src fun r y => r.setBuf 0 y)
      (.ite (fun r => match r.buf 0 with | some x => stop x | none => true)
        (.seq (.push src fun r => (r.buf 0).getD .b0) (.op fun r => r.setFlag 0 false))
        (.op id))) c
      (fun c' => c'.stk = Function.update c.stk src rest ∧ c'.reg.flag 0 = c.reg.flag 0 ∧
        c'.size + 1 = c.size) (1 + (1 + 1) + 1) (max c.size c.size) := by
  have hp := popBuf_sp src c x rest hs
  refine Sp.seq (T₁ := 1) (T₂ := 1 + 1) (S₂ := c.size) hp (fun c₁ ⟨hq1, hq2, hq3⟩ => ?_)
  refine (Sp.ite (T := 1) (S := c.size) ?_ ?_).mono (fun c' h => h) le_rfl le_rfl
  · intro hf
    simp [hq2, hx] at hf
  · intro _
    refine (Sp.op id c₁).mono (fun c' hc' => ?_) le_rfl (by omega)
    subst hc'
    refine ⟨hq1, ?_, hq3⟩
    simp [hq2]

theorem dropUntilLoop_sp (src : Stk A) (stop : Sym A → Bool) :
    ∀ (ys : List (Sym A)), (∀ x ∈ ys, stop x = false) → ∀ (s : Sym A), stop s = true →
    ∀ (rest : List (Sym A)) (c : MCfg A), c.stk src = ys ++ s :: rest → c.reg.flag 0 = true →
    Sp A (dropUntilLoop src stop) c
      (fun c' => c'.stk = Function.update c.stk src (s :: rest) ∧
        c'.size + ys.length = c.size) (5 * ys.length + 8) c.size := by
  intro ys
  induction ys with
  | nil =>
    intro _ s hs rest c hc hf
    have hb := dropUntilBody_stop_sp src stop c s rest (by simpa using hc) hs
    have hl : ∀ c₁ : MCfg A, (c₁.stk = c.stk ∧ c₁.reg.flag 0 = false ∧ c₁.size = c.size) →
        Sp A (dropUntilLoop src stop) c₁ (fun c' => c'.stk = Function.update c.stk src
          (s :: rest) ∧ c'.size + ([] : List (Sym A)).length = c.size) 1 c.size := by
      rintro c₁ ⟨h1a, h1b, h1c⟩
      refine (Sp.whileF (cnd := fun r => r.flag 0) (body := _) (c := c₁)
        (by simp [h1b])).mono (fun c' hc' => ?_) le_rfl (by omega)
      subst hc'
      have hc2 : c.stk src = s :: rest := by simpa using hc
      have h3 : Function.update c.stk src (s :: rest) = c.stk := by
        rw [← hc2]; exact Function.update_eq_self _ _
      exact ⟨by rw [h1a, h3], by simpa using h1c⟩
    exact (Sp.whileT (cnd := fun r => r.flag 0) hf hb hl).mono (fun c' h => h)
      (by simp) (by simp)
  | cons y ys ih =>
    intro hys s hs rest c hc hf
    have hy : stop y = false := hys y (by simp)
    have hb := dropUntilBody_go_sp src stop c y (ys ++ s :: rest) (by simpa using hc) hy
    have hl : ∀ c₁ : MCfg A, (c₁.stk = Function.update c.stk src (ys ++ s :: rest) ∧
        c₁.reg.flag 0 = c.reg.flag 0 ∧ c₁.size + 1 = c.size) →
        Sp A (dropUntilLoop src stop) c₁ (fun c' => c'.stk = Function.update c.stk src
          (s :: rest) ∧ c'.size + (y :: ys).length = c.size) (5 * ys.length + 8) c.size := by
      rintro c₁ ⟨h1a, h1b, h1c⟩
      have := ih (fun x hx => hys x (by simp [hx])) s hs rest c₁ (by simp [h1a])
        (by simp [h1b, hf])
      refine this.mono (fun c' ⟨h2, h3⟩ => ⟨?_, by simp only [List.length_cons]; omega⟩)
        (by omega) (by omega)
      rw [h2, h1a]; simp
    exact (Sp.whileT (cnd := fun r => r.flag 0) hf hb hl).mono (fun c' h => h)
      (by simp only [List.length_cons]; omega) (by simp)

/-- Discard cells of `src` up to, but excluding, the first cell satisfying `stop`. -/
def dropUntil (src : Stk A) (stop : Sym A → Bool) : Code A :=
  .seq (.op fun r => r.setFlag 0 true) (dropUntilLoop src stop)

theorem dropUntil_sp (src : Stk A) (stop : Sym A → Bool)
    (ys : List (Sym A)) (hys : ∀ x ∈ ys, stop x = false) (s : Sym A) (hs : stop s = true)
    (rest : List (Sym A)) (c : MCfg A) (hc : c.stk src = ys ++ s :: rest) :
    Sp A (dropUntil src stop) c
      (fun c' => c'.stk = Function.update c.stk src (s :: rest) ∧
        c'.size + ys.length = c.size) (5 * ys.length + 10) c.size := by
  have hf : (⟨(fun r : Reg A => r.setFlag 0 true) c.reg, c.stk⟩ : MCfg A).reg.flag 0 = true := by
    show (c.reg.setFlag 0 true).flag 0 = true
    simp
  have h := dropUntilLoop_sp src stop ys hys s hs rest
    (⟨(fun r : Reg A => r.setFlag 0 true) c.reg, c.stk⟩ : MCfg A) hc hf
  exact (Sp.op_seq _ (h.mono (fun c' h => h) le_rfl le_rfl) le_rfl).mono (fun c' h => h)
    (by omega) le_rfl

theorem Tri.setRW {c c₁ c₂ : MCfg A} {r w e : List (Sym A)} (h : Tri c c₁ r w e)
    {a b : List (Sym A)}
    (hc : c₂.stk = Function.update (Function.update c₁.stk .R a) (.W 0) b) :
    Tri c c₂ a b e := by
  refine ⟨by simp [hc], by simp [hc], by simp [hc, h.2.2.1], fun k h1 h2 h3 => ?_⟩
  rw [hc, Function.update_of_ne h2, Function.update_of_ne h1]; exact h.2.2.2 k h1 h2 h3

theorem RepE.size_push {ctx : List (Sym A)} {fr : Frame} {es : List ℤ} {v : ℤ} {c c' : MCfg A}
    (h : RepE A ctx fr es c) (h' : RepE A ctx fr (v :: es) c') :
    c'.size = c.size + (bitlen v + 1) := by
  rw [h'.size_eq, h.size_eq]
  simp [length_encInt]
  omega

end Compile

end IntegerFactorization.Model
