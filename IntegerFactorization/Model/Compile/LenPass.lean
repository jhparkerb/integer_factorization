import IntegerFactorization.Model.Compile.CallPass

/-!
# `len`: counting the entries of an array with a binary counter

The counter lives on `W 2` (least significant bit on top). One increment pops the trailing ones
(replacing them by zeros on `W 3`), flips the next bit, and moves `W 3` back. The cost of an
increment is its number of trailing ones plus a constant; the number of ones is the potential.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-! ### Pure counter arithmetic -/

/-- Increment of a little-endian bit list. -/
def incr : List Bool → List Bool
  | [] => [true]
  | true :: bs => false :: incr bs
  | false :: bs => true :: bs

/-- The number of leading ones. -/
def lead : List Bool → ℕ
  | [] => 0
  | true :: bs => lead bs + 1
  | false :: _ => 0

/-- The modified prefix of an increment. -/
def incrPfx (bs : List Bool) : List Bool := List.replicate (lead bs) false ++ [true]

/-- The untouched suffix of an increment. -/
def incrRest (bs : List Bool) : List Bool := bs.drop (lead bs + 1)

theorem incr_eq (bs : List Bool) : incr bs = incrPfx bs ++ incrRest bs := by
  induction bs with
  | nil => simp [incr, incrPfx, incrRest, lead]
  | cons b bs ih =>
    cases b
    · simp [incr, incrPfx, incrRest, lead]
    · simp only [incr, ih, incrPfx, incrRest, lead] at *
      simp [List.replicate_succ, List.drop_succ_cons]

theorem count_incr (bs : List Bool) : (incr bs).count true + lead bs = bs.count true + 1 := by
  induction bs with
  | nil => simp [incr, lead]
  | cons b bs ih =>
    cases b
    · simp [incr, lead]
    · simp only [incr, lead, List.count_cons, ih.symm]
      simp
      omega

theorem lead_le (bs : List Bool) : lead bs ≤ bs.length := by
  induction bs with
  | nil => simp [lead]
  | cons b bs ih => cases b <;> simp [lead] <;> omega

theorem bits_succ (n : ℕ) : Nat.bits (n + 1) = incr (Nat.bits n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [Nat.one_bits, Nat.zero_bits, incr]
      · rw [Nat.bit0_bits m (by omega), incr, Nat.bit1_bits]
    · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, Nat.bit0_bits (m + 1) (by omega),
        Nat.bit1_bits, incr, ih m (by omega)]

/-! ### The increment on the stacks -/

/-- Is the buffer a one? -/
def isB1 : Option (Sym A) → Bool
  | some .b1 => true
  | _ => false

/-- One step of an increment: pop a counter bit; a one becomes a zero on `W 3` and the carry
continues, anything else becomes a one and ends the loop. -/
def incrBody : Code A :=
  .seq (.pop (.W 2) fun r y => r.setBuf 0 y)
    (.ite (fun r => isB1 (r.buf 0)) (.push (.W 3) fun _ => .b0)
      (.seq (.push (.W 3) fun _ => .b1) (.op fun r => r.setFlag 1 false)))

/-- The carry loop. -/
def incrLoop : Code A := .while (fun r => r.flag 1) incrBody

theorem incrBody_one (c : MCfg A) (rest : List (Sym A)) (hs : c.stk (.W 2) = .b1 :: rest) :
    Sp A incrBody c
      (fun c' => c'.stk = Function.update (Function.update c.stk (.W 2) rest) (.W 3)
          (.b0 :: c.stk (.W 3)) ∧ c'.reg.flag 1 = c.reg.flag 1 ∧ c'.size = c.size)
      (1 + (1 + 1) + 1) c.size := by
  have h1 := popBuf_sp (.W 2 : Stk A) c .b1 rest hs
  unfold incrBody
  refine Sp.seq' (T₁ := 1) (T₂ := 1 + 1) (S₁ := c.size) (S₂ := c.size)
    (h1.mono (fun c' h => h) le_rfl le_rfl) (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_) le_rfl (by simp)
  refine (Sp.ite (T := 1) (S := c.size) ?_ ?_).mono (fun c' h => h) le_rfl le_rfl
  · intro _
    refine (Sp.push' (.W 3) (fun _ => .b0) c₁ c.size (by omega)).mono (fun c' hc' => ?_)
      le_rfl le_rfl
    subst hc'
    have := size_push c₁ c₁.reg (.W 3) .b0
    refine ⟨?_, ?_, by omega⟩
    · simp [h1a, Function.update_apply]
    · simp [h1b, Reg.setBuf]
  · intro hf
    simp [h1b, isB1, Reg.setBuf] at hf

theorem pushFlag_sp (c₁ : MCfg A) :
    Sp A (.seq (.push (.W 3) fun _ => .b1) (.op fun r => r.setFlag 1 false)) c₁
      (fun c' => c'.stk = Function.update c₁.stk (.W 3) (.b1 :: c₁.stk (.W 3)) ∧
        c'.reg.flag 1 = false ∧ c'.size = c₁.size + 1) (1 + 1 + 1) (c₁.size + 1) := by
  refine Sp.seq' (T₁ := 1) (S₁ := c₁.size + 1) (T₂ := 1) (S₂ := c₁.size + 1)
    (Sp.push' (.W 3) (fun _ => .b1) c₁ (c₁.size + 1) le_rfl) (fun c₂ hc₂ => ?_) le_rfl
    (by simp)
  subst hc₂
  have := size_push c₁ c₁.reg (.W 3) .b1
  refine (Sp.op _ _).mono (fun c' hc' => ?_) le_rfl (by omega)
  subst hc'
  exact ⟨rfl, by simp [Reg.setFlag], this⟩

theorem incrBody_zero (c : MCfg A) (rest : List (Sym A)) (hs : c.stk (.W 2) = .b0 :: rest) :
    Sp A incrBody c
      (fun c' => c'.stk = Function.update (Function.update c.stk (.W 2) rest) (.W 3)
          (.b1 :: c.stk (.W 3)) ∧ c'.reg.flag 1 = false ∧ c'.size = c.size)
      (1 + (1 + (1 + 1 + 1)) + 1) c.size := by
  have h1 := popBuf_sp (.W 2 : Stk A) c .b0 rest hs
  unfold incrBody
  refine Sp.seq' (T₁ := 1) (T₂ := 1 + (1 + 1 + 1)) (S₁ := c.size) (S₂ := c.size)
    (h1.mono (fun c' h => h) le_rfl le_rfl) (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_) le_rfl (by simp)
  refine (Sp.ite (T := 1 + 1 + 1) (S := c.size) ?_ ?_).mono (fun c' h => h) le_rfl le_rfl
  · intro hf
    simp [h1b, isB1, Reg.setBuf] at hf
  · intro _
    refine (pushFlag_sp c₁).mono (fun c' ⟨ha, hb, hc⟩ => ⟨?_, hb, by omega⟩) le_rfl (by omega)
    simp [ha, h1a, Function.update_apply]

theorem incrBody_none (c : MCfg A) (hs : c.stk (.W 2) = []) :
    Sp A incrBody c
      (fun c' => c'.stk = Function.update c.stk (.W 3) (.b1 :: c.stk (.W 3)) ∧
        c'.reg.flag 1 = false ∧ c'.size = c.size + 1)
      (1 + (1 + (1 + 1 + 1)) + 1) (c.size + 1) := by
  have h1 := popBuf_nil_sp (.W 2 : Stk A) c hs
  unfold incrBody
  refine Sp.seq' (T₁ := 1) (T₂ := 1 + (1 + 1 + 1)) (S₁ := c.size) (S₂ := c.size + 1)
    (h1.mono (fun c' h => h) le_rfl (by omega)) (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_) le_rfl
    (by simp)
  refine (Sp.ite (T := 1 + 1 + 1) (S := c₁.size + 1) ?_ ?_).mono (fun c' h => h) le_rfl
    (by omega)
  · intro hf
    simp [h1b, isB1, Reg.setBuf] at hf
  · intro _
    refine (pushFlag_sp c₁).mono (fun c' ⟨ha, hb, hc⟩ => ⟨?_, hb, by omega⟩) le_rfl le_rfl
    simp [ha, h1a]

theorem incrLoop_sp : ∀ (bs : List Bool) (acc : List (Sym A)) (c : MCfg A),
    c.stk (.W 2) = bs.map (bitSym A) → c.stk (.W 3) = acc → c.reg.flag 1 = true →
    Sp A incrLoop c
      (fun c' => c'.stk (.W 2) = (incrRest bs).map (bitSym A) ∧
        c'.stk (.W 3) = ((incrPfx bs).reverse.map (bitSym A)) ++ acc ∧
        (∀ k, k ≠ .W 2 → k ≠ .W 3 → c'.stk k = c.stk k) ∧
        c'.size = c.size + (if lead bs = bs.length then 1 else 0))
      (10 * lead bs + 12) (c.size + 1) := by
  intro bs
  induction bs with
  | nil =>
    intro acc c h2 h3 hf
    have hb := incrBody_none c (by simpa using h2)
    have hl : ∀ c₁ : MCfg A, (c₁.stk = Function.update c.stk (.W 3) (.b1 :: c.stk (.W 3)) ∧
        c₁.reg.flag 1 = false ∧ c₁.size = c.size + 1) →
        Sp A incrLoop c₁ (fun c' => c'.stk (.W 2) = (incrRest []).map (bitSym A) ∧
          c'.stk (.W 3) = ((incrPfx []).reverse.map (bitSym A)) ++ acc ∧
          (∀ k, k ≠ .W 2 → k ≠ .W 3 → c'.stk k = c.stk k) ∧
          c'.size = c.size + (if lead [] = ([] : List Bool).length then 1 else 0)) 1
          (c.size + 1) := by
      rintro c₁ ⟨h1a, h1b, h1c⟩
      refine (Sp.whileF (cnd := fun r => r.flag 1) (body := _) (c := c₁)
        (by simp [h1b])).mono (fun c' hc' => ?_) le_rfl (by omega)
      subst hc'
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [h1a, incrRest, h2]
      · simp [h1a, incrPfx, lead, h3, bitSym]
      · intro k a1 a2; simp [h1a, Function.update_apply, a2]
      · simp [lead, h1c]
    exact (Sp.whileT (cnd := fun r => r.flag 1) hf hb hl).mono (fun c' h => h)
      (by simp [lead]) (by simp)
  | cons b bs ih =>
    intro acc c h2 h3 hf
    cases b
    · -- a zero: the loop ends
      have h2' : c.stk (.W 2) = .b0 :: bs.map (bitSym A) := by simpa [bitSym] using h2
      have hb := incrBody_zero c _ h2'
      have hl : ∀ c₁ : MCfg A, (c₁.stk = Function.update (Function.update c.stk (.W 2)
          (bs.map (bitSym A))) (.W 3) (.b1 :: c.stk (.W 3)) ∧ c₁.reg.flag 1 = false ∧
          c₁.size = c.size) →
          Sp A incrLoop c₁ (fun c' => c'.stk (.W 2) = (incrRest (false :: bs)).map (bitSym A) ∧
            c'.stk (.W 3) = ((incrPfx (false :: bs)).reverse.map (bitSym A)) ++ acc ∧
            (∀ k, k ≠ .W 2 → k ≠ .W 3 → c'.stk k = c.stk k) ∧
            c'.size = c.size + (if lead (false :: bs) = (false :: bs).length then 1 else 0))
            1 (c.size + 1) := by
        rintro c₁ ⟨h1a, h1b, h1c⟩
        refine (Sp.whileF (cnd := fun r => r.flag 1) (body := _) (c := c₁)
          (by simp [h1b])).mono (fun c' hc' => ?_) le_rfl (by omega)
        subst hc'
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [h1a, incrRest, lead]
        · simp [h1a, incrPfx, lead, h3, bitSym]
        · intro k a1 a2; simp [h1a, Function.update_apply, a1, a2]
        · simp [lead, h1c]
      exact (Sp.whileT (cnd := fun r => r.flag 1) hf hb hl).mono (fun c' h => h)
        (by simp [lead]) (by simp)
    · -- a one: carry
      have h2' : c.stk (.W 2) = .b1 :: bs.map (bitSym A) := by simpa [bitSym] using h2
      have hb := incrBody_one c _ h2'
      have hl : ∀ c₁ : MCfg A, (c₁.stk = Function.update (Function.update c.stk (.W 2)
          (bs.map (bitSym A))) (.W 3) (.b0 :: c.stk (.W 3)) ∧ c₁.reg.flag 1 = c.reg.flag 1 ∧
          c₁.size = c.size) →
          Sp A incrLoop c₁ (fun c' => c'.stk (.W 2) = (incrRest (true :: bs)).map (bitSym A) ∧
            c'.stk (.W 3) = ((incrPfx (true :: bs)).reverse.map (bitSym A)) ++ acc ∧
            (∀ k, k ≠ .W 2 → k ≠ .W 3 → c'.stk k = c.stk k) ∧
            c'.size = c.size + (if lead (true :: bs) = (true :: bs).length then 1 else 0))
            (10 * lead bs + 12) (c.size + 1) := by
        rintro c₁ ⟨h1a, h1b, h1c⟩
        have := ih (.b0 :: acc) c₁ (by simp [h1a]) (by simp [h1a, h3]) (by rw [h1b]; exact hf)
        refine this.mono (fun c' ⟨ha, hb', hc', hd⟩ => ⟨?_, ?_, ?_, ?_⟩) (by omega) (by omega)
        · simpa [incrRest, lead] using ha
        · rw [hb']
          have hrep : ∀ (n : ℕ) (acc : List (Sym A)), List.replicate n Sym.b0 ++ Sym.b0 :: acc =
              Sym.b0 :: (List.replicate n Sym.b0 ++ acc) := by
            intro n acc
            induction n with
            | zero => simp
            | succ n ih => simp [List.replicate_succ, ih]
          simp [incrPfx, lead, List.replicate_succ', bitSym, hrep]
        · intro k a1 a2
          rw [hc' k a1 a2, h1a]; simp [Function.update_apply, a1, a2]
        · rw [hd, h1c]; simp [lead]
      exact (Sp.whileT (cnd := fun r => r.flag 1) hf hb hl).mono (fun c' h => h)
        (by simp [lead]; omega) (by simp)

theorem length_incr (bs : List Bool) :
    (incr bs).length = bs.length + (if lead bs = bs.length then 1 else 0) := by
  induction bs with
  | nil => simp [incr, lead]
  | cons b bs ih =>
    cases b
    · simp [incr, lead]
    · simp only [incr, lead, List.length_cons, ih]
      by_cases h : lead bs = bs.length <;> simp [h]

/-- Increment the counter on `W 2` (`W 3` is empty before and after). -/
def incrCode : Code A :=
  .seq (.op fun r => r.setFlag 1 true) (.seq incrLoop (moveAll (.W 3) (.W 2)))

theorem incrCode_sp (bs : List Bool) (c : MCfg A) (h2 : c.stk (.W 2) = bs.map (bitSym A))
    (h3 : c.stk (.W 3) = []) :
    Sp A incrCode c
      (fun c' => c'.stk (.W 2) = (incr bs).map (bitSym A) ∧ c'.stk (.W 3) = [] ∧
        (∀ k, k ≠ .W 2 → k ≠ .W 3 → c'.stk k = c.stk k) ∧
        c'.size = c.size + (if lead bs = bs.length then 1 else 0))
      (15 * lead bs + 40) (c.size + 1) := by
  have hne : (Stk.W 3 : Stk A) ≠ .W 2 := by simp
  unfold incrCode
  have hc₁ : (⟨(fun r : Reg A => r.setFlag 1 true) c.reg, c.stk⟩ : MCfg A).reg.flag 1 = true := by
    show (c.reg.setFlag 1 true).flag 1 = true
    simp
  have hl := incrLoop_sp bs [] (⟨(fun r : Reg A => r.setFlag 1 true) c.reg, c.stk⟩ : MCfg A)
    h2 h3 hc₁
  have hsz : (⟨(fun r : Reg A => r.setFlag 1 true) c.reg, c.stk⟩ : MCfg A).size = c.size := rfl
  rw [hsz] at hl
  refine Sp.seq' (T₁ := 1) (S₁ := c.size) (T₂ := 10 * lead bs + 12 + (5 * (lead bs + 1) + 8) + 1)
    (S₂ := c.size + 1) (Sp.op _ c |>.mono (fun c' h => h) le_rfl le_rfl) (fun c₁ hc₁' => ?_)
    (by omega) (by simp)
  subst hc₁'
  refine Sp.seq' (T₁ := 10 * lead bs + 12) (S₁ := c.size + 1) (T₂ := 5 * (lead bs + 1) + 8)
    (S₂ := c.size + 1) hl (fun c₂ ⟨h2a, h2b, h2c, h2d⟩ => ?_) (by omega) (by simp)
  have hm := moveAll_sp (.W 3 : Stk A) (.W 2) hne _ c₂ rfl
  have hlen : (c₂.stk (.W 3)).length = lead bs + 1 := by rw [h2b]; simp [incrPfx]
  have hsz2 : c₂.size ≤ c.size + 1 := by split_ifs at h2d <;> omega
  refine hm.mono (fun c₃ ⟨h3a, h3b⟩ => ⟨?_, ?_, ?_, ?_⟩) (by omega) (by omega)
  · rw [h3a, incr_eq]; simp [h2a, h2b]
  · rw [h3a]; simp
  · intro k a1 a2
    rw [h3a, Function.update_of_ne a1, Function.update_of_ne a2, h2c k a1 a2]
  · omega

/-! ### The loop over the entries -/

/-- Move one entry to `W 0` and count it. -/
def lenBody : Code A :=
  .seq (moveThrough .R (.W 0) isTerm)
    (.seq incrCode (peekFlag .R fun x => !isEndL x))

/-- Count the entries of the list at the head of `R`. -/
def lenLoop : Code A := .while (fun r => r.flag 0) lenBody

theorem lenLoop_sp (tail : List (Sym A)) :
    ∀ (l : List ℤ) (bs : List Bool) (c : MCfg A) (w0 : List (Sym A)),
    c.stk .R = (l.map (encInt A)).flatten ++ .endL :: tail → c.stk (.W 0) = w0 →
    c.stk (.W 2) = bs.map (bitSym A) → c.stk (.W 3) = [] → c.reg.flag 0 = decide (l ≠ []) →
    Sp A lenLoop c
      (fun c' => c'.stk .R = .endL :: tail ∧
        c'.stk (.W 0) = ((l.map (encInt A)).flatten).reverse ++ w0 ∧
        c'.stk (.W 2) = (incr^[l.length] bs).map (bitSym A) ∧ c'.stk (.W 3) = [] ∧
        (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 2 → k ≠ .W 3 → c'.stk k = c.stk k) ∧
        c'.size + bs.length = c.size + (incr^[l.length] bs).length)
      (6 * ((l.map (encInt A)).flatten).length + 80 * l.length + 15 * bs.count true + 1)
      (c.size + (incr^[l.length] bs).length + l.length + 1) := by
  intro l
  induction l with
  | nil =>
    intro bs c w0 hR hW0 hW2 hW3 hf
    refine (Sp.whileF (cnd := fun r => r.flag 0) (body := _) (c := c)
      (by simpa using hf)).mono (fun c' hc' => ?_) (by simp) (by simp <;> omega)
    subst hc'
    exact ⟨by simpa using hR, by simpa using hW0, by simpa using hW2, hW3,
      fun k _ _ _ _ => rfl, by simp⟩
  | cons z l' ih =>
    intro bs c w0 hR hW0 hW2 hW3 hf
    have hRW : (Stk.R : Stk A) ≠ .W 0 := by simp
    obtain ⟨ys, s, hys, hys1, hs1⟩ := scalarBlk.blk (A := A) z
    have hRz : c.stk .R = ys ++ s :: ((l'.map (encInt A)).flatten ++ .endL :: tail) := by
      rw [hR]; simp [hys]
    have hmt := moveThrough_sp (.R : Stk A) (.W 0) hRW isTerm ys hys1 s hs1 _ c hRz
    have hlz : (encInt A z).length = ys.length + 1 := by rw [hys]; simp
    have hcnt := count_incr bs
    have hlen := length_incr bs
    have hbody : Sp A lenBody c
        (fun c₃ => c₃.stk .R = (l'.map (encInt A)).flatten ++ .endL :: tail ∧
          c₃.stk (.W 0) = (encInt A z).reverse ++ w0 ∧
          c₃.stk (.W 2) = (incr bs).map (bitSym A) ∧ c₃.stk (.W 3) = [] ∧
          (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 2 → k ≠ .W 3 → c₃.stk k = c.stk k) ∧
          c₃.size + bs.length = c.size + (incr bs).length ∧
          c₃.reg.flag 0 = decide (l' ≠ []))
        (6 * ys.length + 9 + (15 * lead bs + 40 + 6 + 1) + 1) (c.size + 1) := by
      unfold lenBody
      refine Sp.seq' (T₁ := 6 * ys.length + 9) (S₁ := c.size) (T₂ := 15 * lead bs + 40 + 6 + 1)
        (S₂ := c.size + 1) (hmt.mono (fun c' h => h) le_rfl le_rfl)
        (fun c₁ ⟨h1a, h1b⟩ => ?_) le_rfl (by simp)
      have hW2' : c₁.stk (.W 2) = bs.map (bitSym A) := by rw [h1a]; simpa using hW2
      have hW3' : c₁.stk (.W 3) = [] := by rw [h1a]; simpa using hW3
      have hinc := incrCode_sp bs c₁ hW2' hW3'
      refine Sp.seq' (T₁ := 15 * lead bs + 40) (S₁ := c.size + 1) (T₂ := 6)
        (S₂ := c.size + 1) (hinc.mono (fun c' h => h) le_rfl (by omega))
        (fun c₂ ⟨h2a, h2b, h2c, h2d⟩ => ?_) (by omega) (by simp)
      have hR2 : c₂.stk .R = (l'.map (encInt A)).flatten ++ .endL :: tail := by
        rw [h2c .R (by simp) (by simp), h1a]; simp
      have hsz2 : c₂.size + bs.length = c.size + (incr bs).length := by
        rw [hlen]; split_ifs at h2d ⊢ <;> omega
      have hoth : ∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 2 → k ≠ .W 3 → c₂.stk k = c.stk k := by
        intro k a1 a2 a3 a4
        rw [h2c k a3 a4, h1a]; simp [Function.update_apply, a1, a2]
      have hs3 : c₂.size ≤ c.size + 1 := by split_ifs at h2d <;> omega
      have hW02 : c₂.stk (.W 0) = (encInt A z).reverse ++ w0 := by
        rw [h2c (.W 0) (by simp) (by simp), h1a]; simp [hW0, hys]
      rcases hl' : l' with _ | ⟨z', l''⟩
      · rw [hl'] at hR2
        have hR2' : c₂.stk .R = .endL :: tail := by simpa using hR2
        refine (peekFlag_sp .R _ c₂ .endL tail hR2').mono (fun c₃ ⟨h3a, h3b, h3c⟩ => ?_)
          (by omega) (by omega)
        refine ⟨by rw [h3a]; simpa using hR2, ?_, by rw [h3a]; exact h2a, by rw [h3a]; exact h2b,
          fun k a1 a2 a3 a4 => by rw [h3a]; exact hoth k a1 a2 a3 a4, by omega, ?_⟩
        · rw [h3a]; exact hW02
        · simp [h3b, isEndL]
      · obtain ⟨x', xs, hx⟩ : ∃ x' xs, encInt A z' = x' :: xs :=
          List.exists_cons_of_ne_nil (scalarBlk.ne_nil z')
        rw [hl'] at hR2
        have hR2' : c₂.stk .R = x' :: (xs ++ ((l''.map (encInt A)).flatten ++ .endL :: tail)) := by
          rw [hR2]; simp [hx]
        have hxn := encInt_cell_not_endL (A := A) z' x' (by simp [hx])
        refine (peekFlag_sp .R _ c₂ x' _ hR2').mono (fun c₃ ⟨h3a, h3b, h3c⟩ => ?_)
          (by omega) (by omega)
        refine ⟨by rw [h3a]; exact hR2, ?_, by rw [h3a]; exact h2a, by rw [h3a]; exact h2b,
          fun k a1 a2 a3 a4 => by rw [h3a]; exact hoth k a1 a2 a3 a4, by omega, ?_⟩
        · rw [h3a]; exact hW02
        · simp [h3b, hxn.1, hxn.2]
    have hl : ∀ c₃ : MCfg A, (c₃.stk .R = (l'.map (encInt A)).flatten ++ .endL :: tail ∧
        c₃.stk (.W 0) = (encInt A z).reverse ++ w0 ∧
        c₃.stk (.W 2) = (incr bs).map (bitSym A) ∧ c₃.stk (.W 3) = [] ∧
        (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 2 → k ≠ .W 3 → c₃.stk k = c.stk k) ∧
        c₃.size + bs.length = c.size + (incr bs).length ∧
        c₃.reg.flag 0 = decide (l' ≠ [])) →
        Sp A lenLoop c₃
          (fun c' => c'.stk .R = .endL :: tail ∧
            c'.stk (.W 0) = (((z :: l').map (encInt A)).flatten).reverse ++ w0 ∧
            c'.stk (.W 2) = (incr^[(z :: l').length] bs).map (bitSym A) ∧ c'.stk (.W 3) = [] ∧
            (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 2 → k ≠ .W 3 → c'.stk k = c.stk k) ∧
            c'.size + bs.length = c.size + (incr^[(z :: l').length] bs).length)
          (6 * ((l'.map (encInt A)).flatten).length + 80 * l'.length +
            15 * (incr bs).count true + 1)
          (c.size + (incr^[(z :: l').length] bs).length + (z :: l').length + 1) := by
      rintro c₃ ⟨h3R, h3W0, h3W2, h3W3, h3o, h3s, h3f⟩
      have hih := ih (incr bs) c₃ _ h3R h3W0 h3W2 h3W3 h3f
      refine hih.mono (fun c' ⟨ha, hb, hc, hd, he, hf'⟩ => ⟨ha, ?_, ?_, hd, ?_, ?_⟩) le_rfl ?_
      · rw [hb]; simp [List.reverse_append]
      · rw [hc, List.length_cons, Function.iterate_succ_apply]
      · intro k a1 a2 a3 a4; rw [he k a1 a2 a3 a4, h3o k a1 a2 a3 a4]
      · rw [List.length_cons, Function.iterate_succ_apply]; omega
      · rw [List.length_cons, Function.iterate_succ_apply]
        have : (incr bs).length ≤ bs.length + 1 := by rw [hlen]; split_ifs <;> omega
        omega
    have hfl : ((z :: l').map (encInt A)).flatten.length =
        ys.length + 1 + ((l'.map (encInt A)).flatten).length := by
      simp [hlz]
    refine (Sp.whileT (cnd := fun r => r.flag 0) (by simpa using hf) hbody hl).mono
      (fun c' h => h) ?_ ?_
    · rw [hfl]
      simp only [List.length_cons]
      omega
    · simp only [max_le_iff, List.length_cons]
      omega

end Compile

end IntegerFactorization.Model
