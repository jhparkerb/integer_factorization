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

end Compile

end IntegerFactorization.Model
