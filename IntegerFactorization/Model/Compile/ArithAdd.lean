import IntegerFactorization.Model.Compile.ArithAsm

/-!
# Signed addition, subtraction and comparison of magnitudes held on work stacks

State: `E = rest`, `W 2 = |a|`, `W 1 = |b|` (least significant bit on top, no sign), signs in
flags `1` (`a`) and `2` (`b`). `addCore` leaves `a' + b'` on `E`, where `a'`, `b'` are the
signed magnitudes.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-- Sequential composition, bounds relative to the start configurations. -/
theorem Sp.seqB {a b : Code A} {c : MCfg A} {Q₁ Q₂ : MCfg A → Prop}
    {T₁ T₂ S₁ e₁ d e E : ℕ} (h₁ : Sp A a c Q₁ T₁ S₁) (hS : S₁ ≤ c.size + e₁)
    (hd : ∀ c', Q₁ c' → c'.size ≤ c.size + d)
    (h₂ : ∀ c', Q₁ c' → Sp A b c' Q₂ T₂ (c'.size + e)) (he₁ : e₁ ≤ E) (he₂ : d + e ≤ E) :
    Sp A (.seq a b) c Q₂ (T₁ + T₂ + 1) (c.size + E) :=
  (Sp.seqA h₁ hd h₂).mono (fun _ h => h) le_rfl (by omega)

/-- A register operation as a stage. -/
theorem opStage (f : Reg A → Reg A) (c : MCfg A) :
    Sp A (.op f) c (fun c' => c'.stk = c.stk ∧ c'.reg = f c.reg ∧ c'.size = c.size) 1 c.size :=
  (Sp.op f c).mono (fun c' h => by subst h; exact ⟨rfl, rfl, rfl⟩) le_rfl le_rfl

/-- The signed value with magnitude `X` and sign flag `f`. -/
def vsg (f : Bool) (X : ℕ) : ℤ := if f then -(X : ℤ) else X

/-- The state of the stacks before the core. -/
def CoreIn (rest : List (Sym A)) (X Y : ℕ) (fa fb : Bool) (c : MCfg A) : Prop :=
  c.stk .E = rest ∧ c.stk (.W 0) = [] ∧ c.stk (.W 1) = bitsL A Y ∧ c.stk (.W 2) = bitsL A X ∧
    c.stk (.W 3) = [] ∧ c.reg.flag 1 = fa ∧ c.reg.flag 2 = fb

/-- The state after the core: `z` on `E`, work stacks empty, size bounded. -/
def CoreOut (rest : List (Sym A)) (z : ℤ) (c0 c' : MCfg A) (d : ℕ) : Prop :=
  c'.stk .E = encInt A z ++ rest ∧ (∀ i, c'.stk (.W i) = []) ∧ Fr c0 c' ∧ c'.size ≤ c0.size + d

/-- Same signs: add the magnitudes. -/
def addSame : Code A :=
  .seq (.op fun r => r.setFlag 3 false)
    (.seq (zipRunCode (.W 2) (.W 1) (.W 0) (.W 3) addSpec)
      (.seq (.op fun r => r.setFlag 4 (r.flag 1)) finishCode))

theorem vsg_natAbs (f : Bool) (N : ℕ) : (vsg f N).natAbs = N := by
  cases f <;> simp [vsg]

theorem vsg_neg (f : Bool) (N : ℕ) (h : f = true → N ≠ 0) : decide (vsg f N < 0) = f := by
  cases f <;> simp [vsg]
  have := h rfl
  omega

theorem fin_stage (rest : List (Sym A)) (N m : ℕ) (f : Bool) (hf : f = true → N ≠ 0)
    (c c₃ : MCfg A) (hc : c₃.stk .E = rest ∧ c₃.stk (.W 0) = (bitsL A N).reverse ∧
      c₃.reg.flag 4 = f ∧ c₃.stk (.W 1) = [] ∧ c₃.stk (.W 2) = [] ∧ c₃.stk (.W 3) = [] ∧
      Fr c c₃ ∧ c₃.size ≤ c.size + 2 * m) :
    Sp A finishCode c₃ (fun c' => CoreOut rest (vsg f N) c c' (2 * m + 1))
      (5 * N.size + 10) (c₃.size + 1) := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have hbl : bitlen (vsg f N) = N.size := by
    unfold bitlen; rw [vsg_natAbs]
  have := finish_sp (vsg f N) c₃ rest q1 (by rw [vsg_natAbs]; exact q2)
    (by rw [q3]; exact vsg_neg f _ hf)
  rw [hbl] at this
  refine this.mono (fun c' ⟨p1, p2, p3, p4⟩ => ⟨p1, fun i => ?_, fun k hk => ?_, by omega⟩)
    le_rfl le_rfl
  · by_cases hi : i = 0
    · subst hi; exact p2
    · rw [p3 _ (by simp) (fun e => hi (by injection e))]
      fin_cases i <;> simp_all
  · rw [p3 k (fun e => by subst e; simp [Wk] at hk) (fun e => by subst e; simp [Wk] at hk)]
    exact q7 k hk

theorem op4_stage (rest : List (Sym A)) (N m : ℕ) (f : Bool) (hf : f = true → N ≠ 0)
    (c c₂ : MCfg A) (hc : c₂.stk .E = rest ∧ c₂.stk (.W 0) = (bitsL A N).reverse ∧
      c₂.reg.flag 1 = f ∧ c₂.stk (.W 1) = [] ∧ c₂.stk (.W 2) = [] ∧ c₂.stk (.W 3) = [] ∧
      Fr c c₂ ∧ c₂.size ≤ c.size + 2 * m) :
    Sp A (.seq (.op fun r => r.setFlag 4 (r.flag 1)) finishCode) c₂
      (fun c' => CoreOut rest (vsg f N) c c' (2 * m + 1))
      (1 + (5 * N.size + 10) + 1) (c₂.size + 1) := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  refine (Sp.seqB (T₁ := 1) (T₂ := 5 * N.size + 10) (e₁ := 0) (d := 0) (e := 1) (E := 1)
    (opStage _ c₂) (by omega) (fun c' ⟨a, b, d⟩ => by omega) (fun c₃ ⟨a, b, d⟩ => ?_)
    (by omega) (by omega)).mono (fun c' h => h) le_rfl le_rfl
  have hr : c₃.reg.flag 4 = f := by
    rw [b]; simp [Reg.setFlag, q3]
  exact fin_stage rest N m f hf c c₃ ⟨by rw [a]; exact q1, by rw [a]; exact q2, hr,
    by rw [a]; exact q4, by rw [a]; exact q5, by rw [a]; exact q6,
    fun k hk => by rw [a]; exact q7 k hk, by omega⟩

theorem addSame_tail (rest : List (Sym A)) (X Y : ℕ) (fa : Bool)
    (hfa : fa = true → X + Y ≠ 0) (c c₁ : MCfg A) (m : ℕ) (hm : max X.size Y.size + 2 = m)
    (hc₁ : CoreIn rest X Y fa fa c₁ ∧ c₁.reg.flag 3 = false ∧ Fr c c₁ ∧ c₁.size ≤ c.size) :
    Sp A (.seq (zipRunCode (.W 2) (.W 1) (.W 0) (.W 3) addSpec)
      (.seq (.op fun r => r.setFlag 4 (r.flag 1)) finishCode)) c₁
      (fun c' => CoreOut rest (vsg fa (X + Y)) c c' (2 * m + 1))
      (12 * m + 3 + (1 + (5 * (X + Y).size + 10) + 1) + 1) (c₁.size + 2 * m + 1) := by
  obtain ⟨⟨hE, hW0, hW1, hW2, hW3, hf1, hf2⟩, hf3, hfr, hsz⟩ := hc₁
  have h2 := addRun_sp X Y c₁ hW2 hW1 hf3
  rw [hm] at h2
  have h3 : ∀ c₂ : MCfg A, (c₂.stk (.W 2) = [] ∧ c₂.stk (.W 1) = [] ∧
      c₂.stk (.W 0) = (bitsL A (X + Y)).reverse ++ c₁.stk (.W 0) ∧
      c₂.stk (.W 3) = c₁.stk (.W 3) ∧
      (∀ k, k ≠ .W 2 → k ≠ .W 1 → k ≠ .W 0 → k ≠ .W 3 → c₂.stk k = c₁.stk k) ∧
      c₂.reg.flag 3 = false ∧ c₂.reg.flag 0 = false ∧
      RSame (fun i => i ≠ 0 ∧ i ≠ 3) (fun _ => False) c₁.reg c₂.reg ∧
      c₂.size ≤ c₁.size + 2 * m) →
      Sp A (.seq (.op fun r => r.setFlag 4 (r.flag 1)) finishCode) c₂
        (fun c' => CoreOut rest (vsg fa (X + Y)) c c' (2 * m + 1))
        (1 + (5 * (X + Y).size + 10) + 1) (c₂.size + 1) := by
    rintro c₂ ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩
    refine op4_stage rest (X + Y) m fa hfa c c₂ ⟨?_, ?_, ?_, p2, p1, ?_, ?_, ?_⟩
    · rw [p5 .E (by simp) (by simp) (by simp) (by simp), hE]
    · rw [p3, hW0]; simp
    · rw [p8.1 1 ⟨by decide, by decide⟩, hf1]
    · rw [p4, hW3]
    · intro k hk
      rw [p5 k (fun e => by subst e; simp [Wk] at hk) (fun e => by subst e; simp [Wk] at hk)
        (fun e => by subst e; simp [Wk] at hk) (fun e => by subst e; simp [Wk] at hk)]
      exact hfr k hk
    · omega
  have hh := Sp.seqB (T₂ := 1 + (5 * (X + Y).size + 10) + 1) (e₁ := 2 * m) (d := 2 * m) (e := 1)
    (E := 2 * m + 1) h2 (le_refl _) (fun c' h => h.2.2.2.2.2.2.2.2) h3 (by omega) (by omega)
  exact hh.mono (fun c' h => h) (by omega) (by omega)

theorem addSame_sp (rest : List (Sym A)) (X Y : ℕ) (fa : Bool) (hfa : fa = true → X + Y ≠ 0)
    (c : MCfg A) (h : CoreIn rest X Y fa fa c) :
    Sp A addSame c (fun c' => CoreOut rest (vsg fa X + vsg fa Y) c c'
      (2 * (max X.size Y.size + 2) + 1))
      (1 + (12 * (max X.size Y.size + 2) + 3 + (1 + (5 * (X + Y).size + 10) + 1) + 1) + 1)
      (c.size + 2 * (max X.size Y.size + 2) + 1) := by
  have hz : vsg fa X + vsg fa Y = vsg fa (X + Y) := by
    cases fa <;> simp [vsg] <;> ring
  rw [hz]
  unfold addSame
  obtain ⟨hE, hW0, hW1, hW2, hW3, hf1, hf2⟩ := h
  obtain ⟨m, hm⟩ : ∃ m, max X.size Y.size + 2 = m := ⟨_, rfl⟩
  rw [hm]
  have h3 : ∀ c₁ : MCfg A, (c₁.stk = c.stk ∧ c₁.reg = c.reg.setFlag 3 false ∧
      c₁.size = c.size) → Sp A (.seq (zipRunCode (.W 2) (.W 1) (.W 0) (.W 3) addSpec)
      (.seq (.op fun r => r.setFlag 4 (r.flag 1)) finishCode)) c₁
      (fun c' => CoreOut rest (vsg fa (X + Y)) c c' (2 * m + 1))
      (12 * m + 3 + (1 + (5 * (X + Y).size + 10) + 1) + 1) (c₁.size + (2 * m + 1)) := by
    rintro c₁ ⟨a, b, d⟩
    refine (addSame_tail rest X Y fa hfa c c₁ m hm ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, by omega⟩)
      |>.mono (fun c' h => h) le_rfl (by omega)
    · rw [a]; exact hE
    · rw [a]; exact hW0
    · rw [a]; exact hW1
    · rw [a]; exact hW2
    · rw [a]; exact hW3
    · rw [b]; simpa [Reg.setFlag] using hf1
    · rw [b]; simpa [Reg.setFlag] using hf2
    · rw [b]; simp [Reg.setFlag]
    · intro k _; rw [a]
  have hh := Sp.seqB (T₁ := 1) (T₂ := 12 * m + 3 + (1 + (5 * (X + Y).size + 10) + 1) + 1)
    (e₁ := 0) (d := 0) (e := 2 * m + 1) (E := 2 * m + 1)
    (opStage (fun r => r.setFlag 3 false) c) (by omega)
    (fun c' ⟨a, b, d⟩ => by omega) h3 (by omega) (by omega)
  exact hh.mono (fun c' h => h) (by omega) (by omega)

end Compile

end IntegerFactorization.Model
