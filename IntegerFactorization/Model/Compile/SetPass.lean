import IntegerFactorization.Model.Compile.AtBlock

/-!
# `set`: amortised binary counter decrement

The index `i` is copied onto `W 2` as a little-endian bit list without leading zeros. One
decrement pops the leading zeros (turning them into ones on `W 3`), clears the next one, and
moves `W 3` back; if that one was the most significant bit it is dropped, so the counter stays
normalized and `W 2` is empty exactly when the counter is zero. The cost of a decrement is its
number of leading zeros plus a constant; the number of zeros is the potential.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-! ### Pure counter arithmetic -/

/-- Decrement of a nonzero normalized little-endian bit list. -/
def decr : List Bool → List Bool
  | [] => []
  | false :: bs => true :: decr bs
  | true :: bs => if bs = [] then [] else false :: bs

/-- The number of leading zeros. -/
def dlead : List Bool → ℕ
  | [] => 0
  | false :: bs => dlead bs + 1
  | true :: _ => 0

/-- The modified prefix of a decrement. -/
def decrPfx (bs : List Bool) : List Bool :=
  List.replicate (dlead bs) true ++ (if bs.drop (dlead bs + 1) = [] then [] else [false])

/-- The untouched suffix of a decrement. -/
def decrRest (bs : List Bool) : List Bool := bs.drop (dlead bs + 1)

theorem decrRest_cons_false (bs : List Bool) : decrRest (false :: bs) = decrRest bs := by
  simp [decrRest, dlead]

theorem decrPfx_cons_false (bs : List Bool) : decrPfx (false :: bs) = true :: decrPfx bs := by
  simp [decrPfx, dlead, List.replicate_succ]

theorem decrRest_cons_true (bs : List Bool) : decrRest (true :: bs) = bs := by
  simp [decrRest, dlead]

theorem decrPfx_cons_true (bs : List Bool) :
    decrPfx (true :: bs) = if bs = [] then [] else [false] := by
  simp [decrPfx, dlead]

theorem decr_eq (bs : List Bool) : decr bs = decrPfx bs ++ decrRest bs := by
  induction bs with
  | nil => simp [decr, decrPfx, decrRest, dlead]
  | cons b bs ih =>
    cases b
    · simp only [decr, ih, decrPfx, decrRest, dlead] at *
      simp [List.replicate_succ, List.drop_succ_cons]
    · cases bs <;> simp [decr, decrPfx, decrRest, dlead]

theorem count_decr (bs : List Bool) :
    (decr bs).count false + dlead bs ≤ bs.count false + 1 := by
  induction bs with
  | nil => simp [decr, dlead]
  | cons b bs ih =>
    cases b
    · simp only [decr, dlead, List.count_cons] at *
      simp
      omega
    · cases bs <;> simp [decr, dlead]

theorem bits_pred (n : ℕ) (hn : 0 < n) : Nat.bits (n - 1) = decr (Nat.bits n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm : 0 < m := by omega
      rw [Nat.bit0_bits m (by omega), decr, show 2 * m - 1 = 2 * (m - 1) + 1 by omega,
        Nat.bit1_bits, ih m (by omega) hm]
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [Nat.zero_bits, Nat.one_bits, decr]
      · have hne : Nat.bits m ≠ [] := by
          intro h
          have : 0 < (Nat.bits m).length := by
            rw [Nat.size_eq_bits_len]; exact Nat.size_pos.2 hm
          rw [h] at this; simp at this
        rw [Nat.bit1_bits, decr, if_neg hne, show 2 * m + 1 - 1 = 2 * m by omega,
          Nat.bit0_bits m (by omega)]

/-! ### The decrement on the stacks -/

/-- Set `flag 2` to whether the stack `k` is nonempty (the stack is unchanged). -/
def peekNE (k : Stk A) : Code A :=
  .seq (.pop k fun r y => r.setBuf 0 y)
    (.seq (.ite (fun r => (r.buf 0).isSome) (.push k fun r => (r.buf 0).getD .b0) (.op id))
      (.op fun r => r.setFlag 2 (r.buf 0).isSome))

theorem peekNE_sp (k : Stk A) (c : MCfg A) :
    Sp A (peekNE k) c (fun c' => c'.stk = c.stk ∧ c'.reg.flag 2 = decide (c.stk k ≠ []) ∧
      c'.size = c.size ∧ (∀ j : Fin 8, j ≠ 2 → c'.reg.flag j = c.reg.flag j)) 6 c.size := by
  unfold peekNE
  by_cases hne : c.stk k = []
  · have h1 := popBuf_nil_sp k c hne
    refine Sp.seq' (T₁ := 1) (S₁ := c.size) (T₂ := 1 + 1 + 1 + 1) (S₂ := c.size)
      (h1.mono (fun c' h => h) le_rfl le_rfl) (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_) (by omega)
      (by simp)
    have hi : Sp A (.ite (fun r => (r.buf 0).isSome) (.push k fun r => (r.buf 0).getD .b0)
        (.op id)) c₁ (fun c₂ => c₂ = c₁) (1 + 1) c.size := by
      refine (Sp.ite (T := 1) (S := c.size) (fun hf => ?_) (fun _ => ?_)).mono
        (fun c' h => h) le_rfl le_rfl
      · simp [h1b, Reg.setBuf] at hf
      · exact (Sp.op id c₁).mono (fun c' hc' => by subst hc'; rfl) le_rfl (by omega)
    refine Sp.seq' (T₁ := 1 + 1) (S₁ := c.size) (T₂ := 1) (S₂ := c.size) hi
      (fun c₂ hc₂ => ?_) (by omega) (by simp)
    subst hc₂
    refine (Sp.op _ c₂).mono (fun c' hc' => ?_) le_rfl (by omega)
    subst hc'
    refine ⟨h1a, ?_, h1c, ?_⟩
    · simp [Reg.setFlag, h1b, Reg.setBuf, hne]
    · intro j hj
      simp [Reg.setFlag, Function.update_of_ne hj, h1b, Reg.setBuf]
  · obtain ⟨x, rest, hs⟩ : ∃ x rest, c.stk k = x :: rest := by
      cases h' : c.stk k with
      | nil => exact absurd h' hne
      | cons x rest => exact ⟨x, rest, rfl⟩
    have h1 := popBuf_sp k c x rest hs
    refine Sp.seq' (T₁ := 1) (S₁ := c.size) (T₂ := 1 + 1 + 1 + 1) (S₂ := c.size)
      (h1.mono (fun c' h => h) le_rfl le_rfl) (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_) (by omega)
      (by simp)
    have hi : Sp A (.ite (fun r => (r.buf 0).isSome) (.push k fun r => (r.buf 0).getD .b0)
        (.op id)) c₁ (fun c₂ => c₂.stk = c.stk ∧ c₂.reg = c₁.reg ∧ c₂.size = c.size)
        (1 + 1) c.size := by
      refine (Sp.ite (T := 1) (S := c.size) (fun _ => ?_) (fun hf => ?_)).mono
        (fun c' h => h) le_rfl le_rfl
      · refine (Sp.push' k (fun r => (r.buf 0).getD .b0) c₁ c.size (by omega)).mono
          (fun c' hc' => ?_) le_rfl le_rfl
        subst hc'
        have := size_push c₁ c₁.reg k ((c₁.reg.buf 0).getD .b0)
        refine ⟨?_, rfl, by omega⟩
        simp [h1a, h1b, hs, Reg.setBuf]
      · simp [h1b, Reg.setBuf] at hf
    refine Sp.seq' (T₁ := 1 + 1) (S₁ := c.size) (T₂ := 1) (S₂ := c.size) hi
      (fun c₂ ⟨h2a, h2b, h2c⟩ => ?_) (by omega) (by simp)
    refine (Sp.op _ c₂).mono (fun c' hc' => ?_) le_rfl (by omega)
    subst hc'
    refine ⟨h2a, ?_, h2c, ?_⟩
    · simp [Reg.setFlag, h2b, h1b, Reg.setBuf, hne]
    · intro j hj
      simp [Reg.setFlag, Function.update_of_ne hj, h2b, h1b, Reg.setBuf]

/-- One step of a decrement: pop a counter bit; a zero becomes a one on `W 3` and the borrow
continues; a one ends the loop and becomes a zero unless it was the last bit. -/
def decrBody : Code A :=
  .seq (.pop (.W 2) fun r y => r.setBuf 0 y)
    (.ite (fun r => isB1 (r.buf 0))
      (.seq (.op fun r => r.setFlag 1 false)
        (.seq (peekNE (.W 2))
          (.ite (fun r => r.flag 2) (.push (.W 3) fun _ => .b0) (.op id))))
      (.push (.W 3) fun _ => .b1))

/-- The borrow loop. -/
def decrLoop : Code A := .while (fun r => r.flag 1) decrBody

theorem decrBody_zero (c : MCfg A) (rest : List (Sym A)) (hs : c.stk (.W 2) = .b0 :: rest) :
    Sp A decrBody c
      (fun c' => c'.stk = Function.update (Function.update c.stk (.W 2) rest) (.W 3)
          (.b1 :: c.stk (.W 3)) ∧ c'.reg.flag 1 = c.reg.flag 1 ∧ c'.size = c.size)
      4 c.size := by
  have h1 := popBuf_sp (.W 2 : Stk A) c .b0 rest hs
  unfold decrBody
  refine Sp.seq' (T₁ := 1) (T₂ := 1 + 1) (S₁ := c.size) (S₂ := c.size)
    (h1.mono (fun c' h => h) le_rfl le_rfl) (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_) (by omega)
    (by simp)
  refine (Sp.ite (T := 1) (S := c.size) (fun hf => ?_) (fun _ => ?_)).mono (fun c' h => h)
    le_rfl le_rfl
  · simp [h1b, isB1, Reg.setBuf] at hf
  · refine (Sp.push' (.W 3) (fun _ => .b1) c₁ c.size (by omega)).mono (fun c' hc' => ?_)
      le_rfl le_rfl
    subst hc'
    have := size_push c₁ c₁.reg (.W 3) .b1
    refine ⟨?_, ?_, by omega⟩
    · simp [h1a, Function.update_apply]
    · simp [h1b, Reg.setBuf]

theorem decrBody_one (c : MCfg A) (rest : List (Sym A)) (hs : c.stk (.W 2) = .b1 :: rest) :
    Sp A decrBody c
      (fun c' => c'.stk = Function.update (Function.update c.stk (.W 2) rest) (.W 3)
          (if rest = [] then c.stk (.W 3) else .b0 :: c.stk (.W 3)) ∧
        c'.reg.flag 1 = false ∧ c'.size + (if rest = [] then 1 else 0) = c.size)
      16 c.size := by
  have h1 := popBuf_sp (.W 2 : Stk A) c .b1 rest hs
  unfold decrBody
  refine Sp.seq' (T₁ := 1) (T₂ := 14) (S₁ := c.size) (S₂ := c.size)
    (h1.mono (fun c' h => h) le_rfl le_rfl) (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_) (by omega)
    (by simp)
  refine (Sp.ite (T := 13) (S := c.size) (fun _ => ?_) (fun hf => ?_)).mono (fun c' h => h)
    le_rfl le_rfl
  · -- the borrow ends here
    refine Sp.seq' (T₁ := 1) (T₂ := 11) (S₁ := c.size) (S₂ := c.size)
      ((Sp.op _ c₁).mono (fun c' hc' => hc') le_rfl (by omega)) (fun c₂ hc₂ => ?_) (by omega)
      (by simp)
    subst hc₂
    have hsz : (⟨(fun r : Reg A => r.setFlag 1 false) c₁.reg, c₁.stk⟩ : MCfg A).size = c₁.size :=
      rfl
    refine Sp.seq' (T₁ := 6) (T₂ := 4) (S₁ := c.size) (S₂ := c.size)
      ((peekNE_sp (.W 2) _).mono (fun c' h => h) le_rfl (by rw [hsz]; omega))
      (fun c₃ ⟨h3a, h3b, h3c, h3d⟩ => ?_) (by omega) (by simp)
    have hc₃stk : c₃.stk = Function.update c.stk (.W 2) rest := by rw [h3a]; exact h1a
    have hf1 : c₃.reg.flag 1 = false := by
      rw [h3d 1 (by decide)]; simp [Reg.setFlag]
    have hs3 : c₃.size + 1 = c.size := by
      rw [h3c]; exact h1c
    have hfl : c₃.reg.flag 2 = decide (rest ≠ []) := by rw [h3b]; simp [h1a]
    by_cases hr : rest = []
    · refine (Sp.ite (T := 1) (S := c.size) (fun hf => ?_) (fun _ => ?_)).mono (fun c' h => h)
        (by omega) le_rfl
      · exfalso
        have hf' : c₃.reg.flag 2 = true := hf
        rw [hfl] at hf'
        simp [hr] at hf'
      · refine (Sp.op id c₃).mono (fun c' hc' => ?_) le_rfl (by omega)
        subst hc'
        refine ⟨?_, hf1, by simp only [hr, if_true]; change c₃.size + 1 = c.size; omega⟩
        simp only [hc₃stk, hr, if_true]
        exact (Function.update_eq_self_iff.2 (by simp [Function.update_apply])).symm
    · refine (Sp.ite (T := 1) (S := c.size) (fun _ => ?_) (fun hf => ?_)).mono (fun c' h => h)
        (by omega) le_rfl
      · refine (Sp.push' (.W 3) (fun _ => .b0) c₃ c.size (by omega)).mono (fun c' hc' => ?_)
          le_rfl le_rfl
        subst hc'
        have := size_push c₃ c₃.reg (.W 3) .b0
        refine ⟨?_, hf1, by simp [hr]; omega⟩
        simp [hc₃stk, hr, Function.update_apply]
      · exfalso
        have hf' : c₃.reg.flag 2 = false := by simpa using hf
        rw [hfl] at hf'
        simp [hr] at hf'
  · simp [h1b, isB1, Reg.setBuf] at hf

theorem decrLoop_sp : ∀ (bs : List Bool), (∃ pre, bs = pre ++ [true]) →
    ∀ (acc : List (Sym A)) (c : MCfg A),
    c.stk (.W 2) = bs.map (bitSym A) → c.stk (.W 3) = acc → c.reg.flag 1 = true →
    Sp A decrLoop c
      (fun c' => c'.stk (.W 2) = (decrRest bs).map (bitSym A) ∧
        c'.stk (.W 3) = ((decrPfx bs).reverse.map (bitSym A)) ++ acc ∧
        (∀ k, k ≠ .W 2 → k ≠ .W 3 → c'.stk k = c.stk k) ∧
        c'.size + (if decrRest bs = [] then 1 else 0) = c.size)
      (20 * dlead bs + 24) c.size := by
  intro bs
  induction bs with
  | nil =>
    rintro ⟨pre, hpre⟩
    simp at hpre
  | cons b bs ih =>
    intro hn acc c h2 h3 hf
    cases b
    · -- a zero: borrow
      have hn' : ∃ pre, bs = pre ++ [true] := by
        obtain ⟨pre, hpre⟩ := hn
        rcases pre with _ | ⟨p, pre⟩
        · simp at hpre
        · exact ⟨pre, (by simpa using hpre : p = false ∧ bs = pre ++ [true]).2⟩
      have h2' : c.stk (.W 2) = .b0 :: bs.map (bitSym A) := by simpa [bitSym] using h2
      have hb := decrBody_zero c _ h2'
      have hl : ∀ c₁ : MCfg A, (c₁.stk = Function.update (Function.update c.stk (.W 2)
          (bs.map (bitSym A))) (.W 3) (.b1 :: c.stk (.W 3)) ∧ c₁.reg.flag 1 = c.reg.flag 1 ∧
          c₁.size = c.size) →
          Sp A decrLoop c₁ (fun c' => c'.stk (.W 2) = (decrRest (false :: bs)).map (bitSym A) ∧
            c'.stk (.W 3) = ((decrPfx (false :: bs)).reverse.map (bitSym A)) ++ acc ∧
            (∀ k, k ≠ .W 2 → k ≠ .W 3 → c'.stk k = c.stk k) ∧
            c'.size + (if decrRest (false :: bs) = [] then 1 else 0) = c.size)
            (20 * dlead bs + 24) c.size := by
        rintro c₁ ⟨h1a, h1b, h1c⟩
        have := ih hn' (.b1 :: acc) c₁ (by simp [h1a]) (by simp [h1a, h3])
          (by rw [h1b]; exact hf)
        refine this.mono (fun c' ⟨ha, hb', hc', hd⟩ => ⟨?_, ?_, ?_, ?_⟩) (by omega) (by omega)
        · rw [decrRest_cons_false]; exact ha
        · rw [hb', decrPfx_cons_false]; simp [bitSym]
        · intro k a1 a2
          rw [hc' k a1 a2, h1a]; simp [Function.update_apply, a1, a2]
        · rw [decrRest_cons_false]; split_ifs at hd ⊢ <;> omega
      exact (Sp.whileT (cnd := fun r => r.flag 1) hf hb hl).mono (fun c' h => h)
        (by simp [dlead]; omega) (by simp)
    · -- a one: the borrow ends
      have h2' : c.stk (.W 2) = .b1 :: bs.map (bitSym A) := by simpa [bitSym] using h2
      have hb := decrBody_one c _ h2'
      have hl : ∀ c₁ : MCfg A, (c₁.stk = Function.update (Function.update c.stk (.W 2)
          (bs.map (bitSym A))) (.W 3) (if bs.map (bitSym A) = [] then c.stk (.W 3)
            else .b0 :: c.stk (.W 3)) ∧ c₁.reg.flag 1 = false ∧
          c₁.size + (if bs.map (bitSym A) = [] then 1 else 0) = c.size) →
          Sp A decrLoop c₁ (fun c' => c'.stk (.W 2) = (decrRest (true :: bs)).map (bitSym A) ∧
            c'.stk (.W 3) = ((decrPfx (true :: bs)).reverse.map (bitSym A)) ++ acc ∧
            (∀ k, k ≠ .W 2 → k ≠ .W 3 → c'.stk k = c.stk k) ∧
            c'.size + (if decrRest (true :: bs) = [] then 1 else 0) = c.size) 1 c.size := by
        rintro c₁ ⟨h1a, h1b, h1c⟩
        refine (Sp.whileF (cnd := fun r => r.flag 1) (body := _) (c := c₁)
          (by simp [h1b])).mono (fun c' hc' => ?_) le_rfl (by omega)
        subst hc'
        have hmap : bs.map (bitSym A) = [] ↔ bs = [] := by simp
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [decrRest_cons_true, h1a]; simp
        · rw [decrPfx_cons_true, h1a]
          by_cases hbs : bs = []
          · simp [hbs, h3]
          · simp [hbs, h3, bitSym]
        · intro k a1 a2; simp [h1a, Function.update_apply, a1, a2]
        · rw [decrRest_cons_true]
          simp only [hmap] at h1c
          exact h1c
      exact (Sp.whileT (cnd := fun r => r.flag 1) hf hb hl).mono (fun c' h => h)
        (by simp [dlead]) (by simp)

/-- Decrement the counter on `W 2` (`W 3` is empty before and after). -/
def decrCode : Code A :=
  .seq (.op fun r => r.setFlag 1 true) (.seq decrLoop (moveAll (.W 3) (.W 2)))

theorem decrCode_sp (bs : List Bool) (hn : ∃ pre, bs = pre ++ [true]) (c : MCfg A)
    (h2 : c.stk (.W 2) = bs.map (bitSym A)) (h3 : c.stk (.W 3) = []) :
    Sp A decrCode c
      (fun c' => c'.stk (.W 2) = (decr bs).map (bitSym A) ∧ c'.stk (.W 3) = [] ∧
        (∀ k, k ≠ .W 2 → k ≠ .W 3 → c'.stk k = c.stk k) ∧
        c'.size + (if decrRest bs = [] then 1 else 0) = c.size)
      (25 * dlead bs + 50) c.size := by
  have hne : (Stk.W 3 : Stk A) ≠ .W 2 := by simp
  unfold decrCode
  have hc₁ : (⟨(fun r : Reg A => r.setFlag 1 true) c.reg, c.stk⟩ : MCfg A).reg.flag 1 = true := by
    show (c.reg.setFlag 1 true).flag 1 = true
    simp
  have hl := decrLoop_sp bs hn [] (⟨(fun r : Reg A => r.setFlag 1 true) c.reg, c.stk⟩ : MCfg A)
    h2 h3 hc₁
  have hsz : (⟨(fun r : Reg A => r.setFlag 1 true) c.reg, c.stk⟩ : MCfg A).size = c.size := rfl
  rw [hsz] at hl
  refine Sp.seq' (T₁ := 1) (S₁ := c.size) (T₂ := 20 * dlead bs + 24 + (5 * (dlead bs + 1) + 8) + 1)
    (S₂ := c.size) (Sp.op _ c |>.mono (fun c' h => h) le_rfl le_rfl) (fun c₁ hc₁' => ?_)
    (by omega) (by simp)
  subst hc₁'
  refine Sp.seq' (T₁ := 20 * dlead bs + 24) (S₁ := c.size) (T₂ := 5 * (dlead bs + 1) + 8)
    (S₂ := c.size) hl (fun c₂ ⟨h2a, h2b, h2c, h2d⟩ => ?_) (by omega) (by simp)
  have hm := moveAll_sp (.W 3 : Stk A) (.W 2) hne _ c₂ rfl
  have hlen : (c₂.stk (.W 3)).length ≤ dlead bs + 1 := by
    rw [h2b]; simp [decrPfx]; split_ifs <;> simp <;> omega
  refine hm.mono (fun c₃ ⟨h3a, h3b⟩ => ⟨?_, ?_, ?_, ?_⟩) (by omega) (by omega)
  · rw [h3a, decr_eq]; simp [h2a, h2b]
  · rw [h3a]; simp
  · intro k a1 a2
    rw [h3a, Function.update_of_ne a1, Function.update_of_ne a2, h2c k a1 a2]
  · omega

theorem bits_norm (n : ℕ) (hn : 0 < n) : ∃ pre, Nat.bits n = pre ++ [true] := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm : 0 < m := by omega
      obtain ⟨pre, hpre⟩ := ih m (by omega) hm
      exact ⟨false :: pre, by rw [Nat.bit0_bits m (by omega), hpre]; rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨[], by simp [Nat.one_bits]⟩
      · obtain ⟨pre, hpre⟩ := ih m (by omega) hm
        exact ⟨true :: pre, by rw [Nat.bit1_bits, hpre]; rfl⟩

theorem padtake_cons {α : Type} (bl : List α) (d : α) (m : ℕ) :
    padtake bl d (m + 1) = bl.headD d :: padtake bl.tail d m := by
  cases bl with
  | nil => simp [padtake, List.replicate_succ]
  | cons a bl => simp [padtake]

/-- One round of the position loop: decrement the counter, move one entry. -/
def advBody : Code A :=
  .seq decrCode (.seq (posRound isTerm isEndL .pos) (peekNE (.W 2)))

/-- Move `n` entries (padding) while the counter on `W 2` is nonzero. -/
def advLoop : Code A := .while (fun r => r.flag 2) advBody

theorem length_decr (bs : List Bool) (hn : ∃ pre, bs = pre ++ [true]) :
    (decr bs).length + (if decrRest bs = [] then 1 else 0) = bs.length := by
  have hlt : dlead bs < bs.length := by
    obtain ⟨pre, rfl⟩ := hn
    induction pre with
    | nil => simp [dlead]
    | cons b pre ih =>
      cases b
      · simp only [List.cons_append, dlead, List.length_cons]
        have := ih; omega
      · simp [dlead]
  rw [decr_eq]
  by_cases h : bs.length ≤ dlead bs + 1
  · have hr : decrRest bs = [] := List.drop_eq_nil_of_le h
    simp [decrPfx, hr, h]
    omega
  · have hr : decrRest bs ≠ [] := fun h0 => h (List.drop_eq_nil_iff.1 h0)
    have hl : (decrRest bs).length = bs.length - (dlead bs + 1) := by simp [decrRest]
    have hpl : (decrPfx bs).length = dlead bs + 1 := by
      simp [decrPfx, h]
    simp [hr, hpl, hl]
    omega

theorem advLoop_sp (tail : List (Sym A)) : ∀ (n : ℕ) (bl : List ℤ) (c : MCfg A)
    (w0 : List (Sym A)), c.stk .R = (bl.map (encInt A)).flatten ++ .endL :: tail →
    c.stk (.W 0) = w0 → c.stk (.W 2) = (Nat.bits n).map (bitSym A) → c.stk (.W 3) = [] →
    c.reg.flag 2 = decide (n ≠ 0) →
    Sp A advLoop c
      (fun c' => c'.stk .R = ((bl.drop n).map (encInt A)).flatten ++ .endL :: tail ∧
        c'.stk (.W 0) = (((padtake bl 0 n).map (encInt A)).flatten).reverse ++ w0 ∧
        c'.stk (.W 2) = [] ∧ c'.stk (.W 3) = [] ∧
        (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 2 → k ≠ .W 3 → c'.stk k = c.stk k) ∧
        c'.size + (Nat.bits n).length = c.size + (n - bl.length))
      (25 * (Nat.bits n).count false + 6 * (((padtake bl 0 n).map (encInt A)).flatten).length +
        100 * n + 1) (c.size + n) := by
  intro n
  induction n with
  | zero =>
    intro bl c w0 hR hW0 hW2 hW3 hf
    refine (Sp.whileF (cnd := fun r => r.flag 2) (body := _) (c := c)
      (by simpa using hf)).mono (fun c' hc' => ?_) (by simp [padtake]) (by simp)
    subst hc'
    refine ⟨by simpa using hR, by simpa [padtake] using hW0, by simpa [Nat.zero_bits] using hW2,
      hW3, fun k _ _ _ _ => rfl, by simp [Nat.zero_bits]⟩
  | succ m ih =>
    intro bl c w0 hR hW0 hW2 hW3 hf
    have hRW : (Stk.R : Stk A) ≠ .W 0 := by simp
    have hbn := bits_norm (m + 1) (by omega)
    have hcnt := count_decr (Nat.bits (m + 1))
    have hdc : decr (Nat.bits (m + 1)) = Nat.bits m := by
      have := bits_pred (m + 1) (by omega)
      simpa using this.symm
    have hlen := length_decr (Nat.bits (m + 1)) hbn
    rw [hdc] at hcnt hlen
    have hdec := decrCode_sp (Nat.bits (m + 1)) hbn c hW2 hW3
    have hbody : Sp A advBody c
        (fun c₃ => c₃.stk .R = (bl.tail.map (encInt A)).flatten ++ .endL :: tail ∧
          c₃.stk (.W 0) = (encInt A (bl.headD 0)).reverse ++ w0 ∧
          c₃.stk (.W 2) = (Nat.bits m).map (bitSym A) ∧ c₃.stk (.W 3) = [] ∧
          (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 2 → k ≠ .W 3 → c₃.stk k = c.stk k) ∧
          c₃.size + (Nat.bits (m + 1)).length = c.size + (Nat.bits m).length +
            (if bl = [] then 1 else 0) ∧
          c₃.reg.flag 2 = decide (m ≠ 0))
        (25 * dlead (Nat.bits (m + 1)) + 50 + (6 * (encInt A (bl.headD 0)).length + 10 + 6 + 1) + 1)
        (c.size + (m + 1)) := by
      unfold advBody
      refine Sp.seq' (T₁ := 25 * dlead (Nat.bits (m + 1)) + 50) (S₁ := c.size)
        (T₂ := 6 * (encInt A (bl.headD 0)).length + 10 + 6 + 1) (S₂ := c.size + (m + 1))
        (hdec.mono (fun c' h => h) le_rfl le_rfl) (fun c₁ ⟨h1a, h1b, h1c, h1d⟩ => ?_)
        le_rfl (by simp only [max_le_iff]; omega)
      have hR1 : c₁.stk .R = (bl.map (encInt A)).flatten ++ .endL :: tail := by
        rw [h1c .R (by simp) (by simp)]; exact hR
      have hpr := posRound_sp scalarBlk bl (.endL : Sym A) (by simp [isEndL]) tail c₁ hR1
      refine Sp.seq' (T₁ := 6 * (encInt A (bl.headD 0)).length + 10) (S₁ := c₁.size +
        (if bl = [] then 1 else 0)) (T₂ := 6) (S₂ := c.size + (m + 1))
        (hpr.mono (fun c' h => h) le_rfl le_rfl) (fun c₂ ⟨h2a, h2b⟩ => ?_) le_rfl
        (by simp only [max_le_iff]; split_ifs <;> omega)
      refine (peekNE_sp (.W 2) c₂).mono (fun c₃ ⟨h3a, h3b, h3c, h3d⟩ => ?_) le_rfl
        (by split_ifs at h2b <;> omega)
      have hW0c : c₁.stk (.W 0) = w0 := by rw [h1c (.W 0) (by simp) (by simp)]; exact hW0
      have hc2W2 : c₂.stk (.W 2) = (Nat.bits m).map (bitSym A) := by
        rw [h2a]; simp [h1a, hdc]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h3a, h2a]; simp
      · rw [h3a, h2a]; simp [hW0c]
      · rw [h3a]; exact hc2W2
      · rw [h3a, h2a]; simp [h1b]
      · intro k a1 a2 a3 a4
        rw [h3a, h2a]
        simp [Function.update_apply, a1, a2, h1c k a3 a4]
      · rw [h3c]; split_ifs at h1d hlen h2b ⊢ <;> omega
      · rw [h3b, hc2W2]
        have : (Nat.bits m).map (bitSym A) = [] ↔ m = 0 := by
          simp only [List.map_eq_nil_iff]
          constructor
          · intro h
            by_contra hm
            have : 0 < (Nat.bits m).length := by
              rw [Nat.size_eq_bits_len]; exact Nat.size_pos.2 (by omega)
            rw [h] at this; simp at this
          · rintro rfl; simp [Nat.zero_bits]
        simp [this]
    have hdt : bl.tail.drop m = bl.drop (m + 1) := by cases bl <;> simp
    have hl : ∀ c₃ : MCfg A, (c₃.stk .R = (bl.tail.map (encInt A)).flatten ++ .endL :: tail ∧
        c₃.stk (.W 0) = (encInt A (bl.headD 0)).reverse ++ w0 ∧
        c₃.stk (.W 2) = (Nat.bits m).map (bitSym A) ∧ c₃.stk (.W 3) = [] ∧
        (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 2 → k ≠ .W 3 → c₃.stk k = c.stk k) ∧
        c₃.size + (Nat.bits (m + 1)).length = c.size + (Nat.bits m).length +
          (if bl = [] then 1 else 0) ∧ c₃.reg.flag 2 = decide (m ≠ 0)) →
        Sp A advLoop c₃
          (fun c' => c'.stk .R = ((bl.drop (m + 1)).map (encInt A)).flatten ++ .endL :: tail ∧
            c'.stk (.W 0) = (((padtake bl 0 (m + 1)).map (encInt A)).flatten).reverse ++ w0 ∧
            c'.stk (.W 2) = [] ∧ c'.stk (.W 3) = [] ∧
            (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 2 → k ≠ .W 3 → c'.stk k = c.stk k) ∧
            c'.size + (Nat.bits (m + 1)).length = c.size + (m + 1 - bl.length))
          (25 * (Nat.bits m).count false +
            6 * (((padtake bl.tail 0 m).map (encInt A)).flatten).length + 100 * m + 1)
          (c.size + (m + 1)) := by
      rintro c₃ ⟨h3R, h3W0, h3W2, h3W3, h3o, h3s, h3f⟩
      have hih := ih bl.tail c₃ ((encInt A (bl.headD 0)).reverse ++ w0) h3R h3W0 h3W2 h3W3 h3f
      refine hih.mono (fun c' ⟨ha, hb, hc, hd, he, hf'⟩ => ⟨?_, ?_, hc, hd, ?_, ?_⟩)
        le_rfl (by split_ifs at h3s hlen <;> omega)
      · rw [← hdt]; exact ha
      · rw [hb, padtake_cons]; simp [List.reverse_append]
      · intro k a1 a2 a3 a4; rw [he k a1 a2 a3 a4, h3o k a1 a2 a3 a4]
      · rcases hbl : bl with _ | ⟨x, bl'⟩
        · rw [hbl] at h3s hf'; simp at h3s hf' ⊢; omega
        · rw [hbl] at h3s hf'; simp at h3s hf' ⊢; omega
    have hpt : (((padtake bl 0 (m + 1)).map (encInt A)).flatten).length =
        (encInt A (bl.headD 0)).length +
          (((padtake bl.tail 0 m).map (encInt A)).flatten).length := by
      rw [padtake_cons]; simp
    refine (Sp.whileT (cnd := fun r => r.flag 2) (by simpa using hf) hbody hl).mono
      (fun c' h => h) ?_ ?_
    · rw [hpt]; omega
    · simp only [max_le_iff]
      exact ⟨le_rfl, by omega⟩

/-! ### Preparing `set`: the value on `W 3`, the index as a counter on `W 2` -/

/-- The value `v` goes to `W 3` (reversed); the bits of `i` become the counter on `W 2` (empty
if `i` is negative); `W 1` is used with a sentinel. -/
def setPrep : Code A :=
  .seq (moveThrough .E .inp isTerm)
    (.seq (pushList (.W 1) [.endF])
      (.seq (moveUntil .E (.W 1) isTerm)
        (.seq (.pop .E fun r y => r.setBuf 0 y)
          (.seq (.ite (fun r => isNegB (r.buf 0)) (dropUntil (.W 1) isEndF)
              (moveUntil (.W 1) (.W 2) isEndF))
            (.pop (.W 1) fun r _ => r)))))

theorem setPrep_sp (ctx : List (Sym A)) (fr : Frame) (v i : ℤ) (c : MCfg A)
    (h : RepE A ctx fr [v, i] c) :
    Sp A setPrep c
      (fun c' => c'.stk .R = encFrame A fr ∧ c'.stk (.W 0) = [] ∧ c'.stk (.W 1) = [] ∧
        c'.stk (.W 2) = (Nat.bits i.toNat).map (bitSym A) ∧
        c'.stk .inp = (encInt A v).reverse ∧ c'.stk .E = [] ∧
        (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 1 → k ≠ .W 2 → k ≠ .inp → k ≠ .E →
          c'.stk k = c.stk k) ∧
        c'.size + (encInt A i).length = c.size + (Nat.bits i.toNat).length)
      (6 * bitlen v + 10 * bitlen i + 70) (c.size + 2) := by
  have hEInp : (Stk.E : Stk A) ≠ .inp := by simp
  have hEW1 : (Stk.E : Stk A) ≠ .W 1 := by simp
  have hW1W2 : (Stk.W 1 : Stk A) ≠ .W 2 := by simp
  have hE : c.stk .E = encInt A v ++ encInt A i := by simpa using h.2.2.1
  have hW1 : c.stk (.W 1) = [] := h.2.2.2.1 1
  have hW2 : c.stk (.W 2) = [] := h.2.2.2.1 2
  have hInp : c.stk .inp = [] := h.2.2.2.2.2.2
  obtain ⟨ysv, sv, hysv, hysv1, hsv1⟩ := scalarBlk.blk (A := A) v
  set bsi := (Nat.bits i.natAbs).map (bitSym A) with hbsi
  have hbl : ysv.length = bitlen v := by
    have := congrArg List.length hysv; simp [length_encInt] at this; omega
  have hbi : bsi.length = bitlen i := by simp [hbsi, length_bits_natAbs]
  have hEi : encInt A i = bsi ++ [signSym i] := by rw [encInt_eq]
  have hcE : c.stk .E = ysv ++ sv :: encInt A i := by rw [hE, hysv]; simp
  have hm1 := moveThrough_sp (.E : Stk A) .inp hEInp isTerm ysv hysv1 sv hsv1 _ c hcE
  unfold setPrep
  refine Sp.seq' (T₁ := 6 * ysv.length + 9) (S₁ := c.size)
    (T₂ := 3 + (5 * bsi.length + 10 + (1 + (5 * bsi.length + 11 + 1 + 1) + 1) + 1) + 1)
    (S₂ := c.size + 2) (hm1.mono (fun c' h => h) le_rfl le_rfl) (fun c₁ ⟨h1a, h1b⟩ => ?_)
    (by omega) (by simp only [max_le_iff]; omega)
  have hE1 : c₁.stk .E = bsi ++ [signSym i] := by rw [h1a]; simp [hEi]
  have hInp1 : c₁.stk .inp = (encInt A v).reverse := by rw [h1a]; simp [hInp, hysv]
  have hW11 : c₁.stk (.W 1) = [] := by rw [h1a]; simpa using hW1
  have ho1 : ∀ k, k ≠ .E → k ≠ .inp → c₁.stk k = c.stk k := by
    intro k a1 a2; rw [h1a]; simp [Function.update_apply, a1, a2]
  refine Sp.seq' (T₁ := 2 * [(Sym.endF : Sym A)].length + 1) (S₁ := c₁.size + 1)
    (T₂ := 5 * bsi.length + 10 + (1 + (5 * bsi.length + 11 + 1 + 1) + 1) + 1)
    (S₂ := c.size + 2) (pushList_sp (.W 1 : Stk A) [.endF] c₁) (fun c₂ ⟨h2a, h2b⟩ => ?_)
    (by simp) (by simp only [max_le_iff, List.length_singleton]; omega)
  have h2b' : c₂.size = c₁.size + 1 := by simpa using h2b
  have hE2 : c₂.stk .E = bsi ++ [signSym i] := by rw [h2a]; simpa using hE1
  have hW12 : c₂.stk (.W 1) = [.endF] := by rw [h2a]; simp [hW11]
  have hm3 := moveUntil_sp (.E : Stk A) (.W 1) hEW1 isTerm bsi
    (fun y hy => by obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy; simp) (signSym i) (by simp) [] c₂
    (by rw [hE2])
  refine Sp.seq' (T₁ := 5 * bsi.length + 10) (S₁ := c₂.size)
    (T₂ := 1 + (5 * bsi.length + 11 + 1 + 1) + 1) (S₂ := c.size + 2)
    (hm3.mono (fun c' h => h) le_rfl le_rfl) (fun c₃ ⟨h3a, h3b⟩ => ?_) (by omega)
    (by simp only [max_le_iff]; omega)
  have hE3 : c₃.stk .E = [signSym i] := by rw [h3a]; simp
  have hW13 : c₃.stk (.W 1) = bsi.reverse ++ [.endF] := by rw [h3a]; simp [hW12]
  have hW23 : c₃.stk (.W 2) = [] := by
    rw [h3a, h2a]; simp [Function.update_apply, ho1 (.W 2) (by simp) (by simp), hW2]
  have ho3 : ∀ k, k ≠ .E → k ≠ .W 1 → k ≠ .inp → c₃.stk k = c.stk k := by
    intro k a1 a2 a3
    rw [h3a, h2a]; simp [Function.update_apply, a1, a2, ho1 k a1 a3]
  have hInp3 : c₃.stk .inp = (encInt A v).reverse := by
    rw [h3a, h2a]; simp [Function.update_apply, hInp1]
  have hs3 : c₃.size = c.size + 1 := by omega
  have hp4 := popBuf_sp (.E : Stk A) c₃ (signSym i) [] hE3
  refine Sp.seq' (T₁ := 1) (S₁ := c₃.size) (T₂ := 5 * bsi.length + 11 + 1 + 1)
    (S₂ := c.size + 2) (hp4.mono (fun c' h => h) le_rfl le_rfl) (fun c₄ ⟨h4a, h4b, h4c⟩ => ?_)
    (by omega) (by simp only [max_le_iff]; omega)
  have hW14 : c₄.stk (.W 1) = bsi.reverse ++ [.endF] := by rw [h4a]; simpa using hW13
  have hE4 : c₄.stk .E = [] := by rw [h4a]; simp
  have hW24 : c₄.stk (.W 2) = [] := by rw [h4a]; simpa using hW23
  have hInp4 : c₄.stk .inp = (encInt A v).reverse := by rw [h4a]; simpa using hInp3
  have ho4 : ∀ k, k ≠ .E → k ≠ .W 1 → k ≠ .inp → c₄.stk k = c.stk k := by
    intro k a1 a2 a3; rw [h4a, Function.update_of_ne a1, ho3 k a1 a2 a3]
  have hbuf : isNegB (c₄.reg.buf 0) = decide (i < 0) := by
    rw [h4b]; unfold signSym; by_cases hz : i < 0 <;> simp [hz, isNegB, Reg.setBuf]
  have hbs : ∀ y ∈ bsi.reverse, isEndF y = false := by
    intro y hy
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy)
    cases b <;> simp [bitSym, isEndF]
  have hs4 : c₄.size = c.size := by omega
  have hite : Sp A (.ite (fun r => isNegB (r.buf 0)) (dropUntil (.W 1) isEndF)
      (moveUntil (.W 1) (.W 2) isEndF)) c₄
      (fun c₅ => c₅.stk (.W 1) = [.endF] ∧ c₅.stk (.W 2) = (Nat.bits i.toNat).map (bitSym A) ∧
        c₅.stk .E = [] ∧ c₅.stk .inp = (encInt A v).reverse ∧
        (∀ k, k ≠ .E → k ≠ .W 1 → k ≠ .W 2 → k ≠ .inp → c₅.stk k = c.stk k) ∧
        c₅.size + (if i < 0 then bsi.length else 0) = c.size) (5 * bsi.length + 10 + 1)
      (c.size + 2) := by
    refine Sp.ite (T := 5 * bsi.length + 10) (S := c.size + 2) (fun hf => ?_) (fun hf => ?_)
    · have hneg : i < 0 := by simpa [hbuf] using hf
      have hd := dropUntil_sp (.W 1 : Stk A) isEndF bsi.reverse hbs .endF (by simp [isEndF]) []
        c₄ (by rw [hW14])
      refine hd.mono (fun c₅ ⟨h5a, h5b⟩ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩) (by simp) (by omega)
      · rw [h5a]; simp
      · rw [h5a]; simp [Function.update_apply, hW24, show i.toNat = 0 by omega, Nat.zero_bits]
      · rw [h5a]; simp [hE4]
      · rw [h5a]; simp [Function.update_apply, hInp4]
      · intro k a1 a2 a3 a4; rw [h5a]; simp [Function.update_apply, a1, a2, ho4 k a1 a2 a4]
      · simp [hneg] at h5b ⊢; omega
    · have hpos : ¬ i < 0 := by simpa [hbuf] using hf
      have hm := moveUntil_sp (.W 1 : Stk A) (.W 2) hW1W2 isEndF bsi.reverse hbs .endF
        (by simp [isEndF]) [] c₄ (by rw [hW14])
      refine hm.mono (fun c₅ ⟨h5a, h5b⟩ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩) (by simp) (by omega)
      · rw [h5a]; simp
      · rw [h5a]; simp [Function.update_apply, hW24, hbsi, show i.toNat = i.natAbs by omega]
      · rw [h5a]; simp [hE4]
      · rw [h5a]; simp [Function.update_apply, hInp4]
      · intro k a1 a2 a3 a4; rw [h5a]; simp [Function.update_apply, a1, a2, a3, ho4 k a1 a2 a4]
      · simp [hpos]; omega
  refine Sp.seq' (T₁ := 5 * bsi.length + 11) (S₁ := c.size + 2) (T₂ := 1) (S₂ := c.size + 2)
    hite (fun c₅ ⟨h5a, h5b, h5c, h5d, h5e, h5f⟩ => ?_) (by omega)
    (by simp only [max_le_iff]; omega)
  have hp6 := Sp.pop (.W 1 : Stk A) (fun r _ => r) c₅
  have e6 : (c₅.stk (.W 1)).tail = [] := by rw [h5a]; rfl
  refine hp6.mono (fun c₆ hc₆ => ?_) le_rfl (by split_ifs at h5f <;> omega)
  have h6a : c₆.stk = Function.update c₅.stk (.W 1) [] := by rw [hc₆]; simp [e6]
  have h6c : c₆.size + 1 = c₅.size := by
    have := size_pop c₅ c₅.reg (.W 1) .endF [] h5a
    rw [hc₆]; simpa [e6] using this
  have hlenI : (encInt A i).length = bsi.length + 1 := by rw [hEi]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h6a]; simp [Function.update_apply, h5e .R (by simp) (by simp) (by simp) (by simp),
      ho1 .R (by simp) (by simp)]
    exact h.1
  · rw [h6a]; simp [Function.update_apply, h5e (.W 0) (by simp) (by simp) (by simp) (by simp),
      ho1 (.W 0) (by simp) (by simp)]
    exact h.2.2.2.1 0
  · rw [h6a]; simp
  · rw [h6a]; simp [Function.update_apply, h5b]
  · rw [h6a]; simp [Function.update_apply, h5d]
  · rw [h6a]; simp [Function.update_apply, h5c]
  · intro k a1 a2 a3 a4 a5 a6
    rw [h6a]; simp [Function.update_apply, a3, a4, a5, a6, h5e k a6 a3 a4 a5]
  · by_cases hneg : i < 0
    · simp [hneg] at h5f h6c
      have : Nat.bits i.toNat = [] := by rw [show i.toNat = 0 by omega]; simp [Nat.zero_bits]
      rw [this]; simp; omega
    · simp [hneg] at h5f h6c
      have : (Nat.bits i.toNat).length = bsi.length := by
        rw [show i.toNat = i.natAbs by omega]; simp [hbsi]
      omega

/-! ### `set`: position, replace, restore -/

/-- Position at array `arr` and entry `n` (counter on `W 2`, padding), replace the entry by the
value on `inp`, and restore the frame. -/
def setMainCode (arr : ℕ) : Code A :=
  .seq (posAr arr)
    (.seq (peekNE (.W 2))
      (.seq advLoop
        (.seq (dropRound isTerm isEndL .pos)
          (.seq (moveAll .inp .R) (moveAll (.W 0) .R)))))

theorem tail_drop_eq {α : Type} (l : List α) (n : ℕ) : (l.drop n).tail = l.drop (n + 1) := by
  rw [← List.drop_one, List.drop_drop, Nat.add_comm]

/-- The result of `setMainCode`. -/
def SetPost (arr : ℕ) (fr : Frame) (v : ℤ) (n : ℕ) (c c' : MCfg A) : Prop :=
  c'.stk .R = encFrame A (fr.setAr arr (setPad (fr.getAr arr) n v 0)) ∧
    c'.stk (.W 0) = [] ∧ c'.stk (.W 2) = [] ∧ c'.stk .inp = [] ∧
    (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 2 → k ≠ .inp → c'.stk k = c.stk k)

/-- The time bound of `setMainCode`. -/
def setMainT (arr : ℕ) (fr : Frame) (v : ℤ) (n : ℕ) : ℕ :=
  6 * ((fr.sc.map (encInt A)).flatten).length +
        18 * (((padtake fr.ar [] arr).map (encList A)).flatten).length + 18 + 6 +
        (25 * (Nat.bits n).count false +
          6 * (((padtake (fr.getAr arr) 0 n).map (encInt A)).flatten).length + 100 * n + 1) +
        (4 * (encInt A (((fr.getAr arr).drop n).headD 0)).length + 14) +
        (5 * (encInt A v).length + 8) +
        (5 * ((((padtake (fr.getAr arr) 0 n).map (encInt A)).flatten).length +
          (((padtake fr.ar [] arr).map (encList A)).flatten).length +
          ((fr.sc.map (encInt A)).flatten).length + 1) + 8) + 20

theorem setMain_sp (arr : ℕ) (fr : Frame) (v : ℤ) (n : ℕ) (c : MCfg A)
    (hR : c.stk .R = encFrame A fr) (hW0 : c.stk (.W 0) = []) (hW2 : c.stk (.W 2) =
      (Nat.bits n).map (bitSym A)) (hW3 : c.stk (.W 3) = [])
    (hI : c.stk .inp = (encInt A v).reverse) :
    Sp A (setMainCode arr) c (SetPost arr fr v n c)
      (6 * ((fr.sc.map (encInt A)).flatten).length +
        18 * (((padtake fr.ar [] arr).map (encList A)).flatten).length + 18 + 6 +
        (25 * (Nat.bits n).count false +
          6 * (((padtake (fr.getAr arr) 0 n).map (encInt A)).flatten).length + 100 * n + 1) +
        (4 * (encInt A (((fr.getAr arr).drop n).headD 0)).length + 14) +
        (5 * (encInt A v).length + 8) +
        (5 * ((((padtake (fr.getAr arr) 0 n).map (encInt A)).flatten).length +
          (((padtake fr.ar [] arr).map (encList A)).flatten).length +
          ((fr.sc.map (encInt A)).flatten).length + 1) + 8) + 20)
      (c.size + arr + 1 + n + 1) := by
  have hWR : (Stk.W 0 : Stk A) ≠ .R := by simp
  have hIR : (Stk.inp : Stk A) ≠ .R := by simp
  have hpos := posAr_sp arr fr c hR hW0
  set l := fr.getAr arr with hl
  have hl2 : l = (fr.ar.drop arr).headD [] := by rw [hl, getAr_eq_headD]
  set tailR : List (Sym A) := ((fr.ar.drop arr).tail.map (encList A)).flatten ++ [.endF]
    with htl
  set PL := (((padtake l 0 n).map (encInt A)).flatten) with hPL
  have hfinal : encFrame A (fr.setAr arr (setPad l n v 0)) =
      ((((padtake fr.ar [] arr).map (encList A)).flatten).reverse ++
          (encList A fr.sc).reverse).reverse ++ (PL ++ (encInt A v ++
        (((l.drop (n + 1)).map (encInt A)).flatten ++ .endL :: tailR))) := by
    rw [encFrame_setAr, setPad_eq_padtake]
    simp [encList, hPL, htl, List.tail_drop, hl]
  set w0 : List (Sym A) := (((padtake fr.ar [] arr).map (encList A)).flatten).reverse ++
    (encList A fr.sc).reverse with hw0
  set R4 : List (Sym A) := (((l.drop (n + 1)).map (encInt A)).flatten ++ .endL :: tailR)
    with hR4
  unfold setMainCode
  set cs := ((fr.sc.map (encInt A)).flatten).length with hcs
  set LP := (((padtake fr.ar [] arr).map (encList A)).flatten).length with hLP
  have hw0l : w0.length = LP + (cs + 1) := by
    simp [hw0, hLP, hcs, encList]
  have hdt : (l.drop n).tail = l.drop (n + 1) := tail_drop_eq l n
  -- stage 6
  have hS6 : ∀ c₅ : MCfg A, c₅.stk .R = encInt A v ++ (((l.drop n).tail.map (encInt A)).flatten ++
      .endL :: tailR) → c₅.stk (.W 0) = PL.reverse ++ w0 → c₅.stk (.W 2) = [] →
      c₅.stk .inp = [] → (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 2 → k ≠ .inp →
        c₅.stk k = c.stk k) →
      Sp A (moveAll (.W 0) .R) c₅ (SetPost arr fr v n c)
        (5 * (PL.length + LP + cs + 1) + 8) c₅.size := by
    intro c₅ h1 h2 h3 h4 h5
    have hm := moveAll_sp (.W 0 : Stk A) .R hWR _ c₅ h2
    refine hm.mono (fun c₆ ⟨h6a, h6b⟩ => ?_) (by simp [hw0l]; omega) le_rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h6a, h1, hdt, hfinal]; simp [hR4]
    · rw [h6a]; simp
    · rw [h6a]; simpa [Function.update_apply] using h3
    · rw [h6a]; simpa [Function.update_apply] using h4
    · intro k a1 a2 a3 a4
      rw [h6a]; simp [Function.update_apply, a1, a2, h5 k a1 a2 a3 a4]
  -- stage 5
  have hS5 : ∀ c₄ : MCfg A, c₄.stk .R = ((l.drop n).tail.map (encInt A)).flatten ++
      .endL :: tailR → c₄.stk (.W 0) = PL.reverse ++ w0 → c₄.stk (.W 2) = [] →
      c₄.stk .inp = (encInt A v).reverse → (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 2 → k ≠ .inp →
        c₄.stk k = c.stk k) →
      Sp A (.seq (moveAll .inp .R) (moveAll (.W 0) .R)) c₄ (SetPost arr fr v n c)
        ((5 * (encInt A v).length + 8) + (5 * (PL.length + LP + cs + 1) + 8) + 1) c₄.size := by
    intro c₄ h1 h2 h3 h4 h5
    have hm := moveAll_sp (.inp : Stk A) .R hIR _ c₄ h4
    refine Sp.seq' (T₁ := 5 * (encInt A v).length + 8) (S₁ := c₄.size)
      (T₂ := 5 * (PL.length + LP + cs + 1) + 8) (S₂ := c₄.size)
      (hm.mono (fun c' h => h) (by simp) le_rfl) (fun c₅ ⟨h5a, h5b⟩ => ?_) le_rfl
      (by simp)
    refine (hS6 c₅ ?_ ?_ ?_ ?_ ?_).mono (fun c' h => h) le_rfl (by omega)
    · rw [h5a, h1]; simp
    · rw [h5a]; simpa [Function.update_apply] using h2
    · rw [h5a]; simpa [Function.update_apply] using h3
    · rw [h5a]; simp
    · intro k a1 a2 a3 a4
      rw [h5a]; simp [Function.update_apply, a1, a4, h5 k a1 a2 a3 a4]
  -- stage 4
  have hS4 : ∀ c₃ : MCfg A, c₃.stk .R = ((l.drop n).map (encInt A)).flatten ++ .endL :: tailR →
      c₃.stk (.W 0) = PL.reverse ++ w0 → c₃.stk (.W 2) = [] →
      c₃.stk .inp = (encInt A v).reverse → (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 2 → k ≠ .inp →
        c₃.stk k = c.stk k) →
      Sp A (.seq (dropRound isTerm isEndL .pos)
          (.seq (moveAll .inp .R) (moveAll (.W 0) .R))) c₃ (SetPost arr fr v n c)
        ((4 * (encInt A (((l.drop n)).headD 0)).length + 14) +
          ((5 * (encInt A v).length + 8) + (5 * (PL.length + LP + cs + 1) + 8) + 1) + 1)
        (c₃.size + 1) := by
    intro c₃ h1 h2 h3 h4 h5
    have hd := dropRound_sp (scalarBlk (A := A)) (l.drop n) (.endL : Sym A)
      (by simp [isEndL]) tailR c₃ h1
    refine Sp.seq' (T₁ := 4 * (encInt A (((l.drop n)).headD 0)).length + 14)
      (S₁ := c₃.size + (if l.drop n = [] then 1 else 0))
      (T₂ := (5 * (encInt A v).length + 8) + (5 * (PL.length + LP + cs + 1) + 8) + 1)
      (S₂ := c₃.size + 1) (hd.mono (fun c' h => h) le_rfl le_rfl) (fun c₄ ⟨h4a, h4b⟩ => ?_)
      le_rfl (by simp only [max_le_iff]; split_ifs <;> omega)
    refine (hS5 c₄ ?_ ?_ ?_ ?_ ?_).mono (fun c' h => h) le_rfl (by split_ifs at h4b <;> omega)
    · rw [h4a]; simp
    · rw [h4a]; simpa using h2
    · rw [h4a]; simpa using h3
    · rw [h4a]; simpa using h4
    · intro k a1 a2 a3 a4
      rw [h4a, Function.update_of_ne a1, h5 k a1 a2 a3 a4]
  -- stage 3
  have hS3 : ∀ c₂ : MCfg A, c₂.stk .R = (l.map (encInt A)).flatten ++ .endL :: tailR →
      c₂.stk (.W 0) = w0 → c₂.stk (.W 2) = (Nat.bits n).map (bitSym A) →
      c₂.stk .inp = (encInt A v).reverse → c₂.reg.flag 2 = decide (n ≠ 0) →
      (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 2 → k ≠ .inp → c₂.stk k = c.stk k) →
      c₂.size ≤ c.size + arr + 1 →
      Sp A (.seq advLoop (.seq (dropRound isTerm isEndL .pos)
          (.seq (moveAll .inp .R) (moveAll (.W 0) .R)))) c₂ (SetPost arr fr v n c)
        ((25 * (Nat.bits n).count false + 6 * PL.length + 100 * n + 1) +
          ((4 * (encInt A (((l.drop n)).headD 0)).length + 14) +
          ((5 * (encInt A v).length + 8) + (5 * (PL.length + LP + cs + 1) + 8) + 1) + 1) + 1)
        (c.size + arr + 1 + n + 1) := by
    intro c₂ h1 h2 h3 h4 hf h5 hsz
    have hW32 : c₂.stk (.W 3) = [] := by
      rw [h5 (.W 3) (by simp) (by simp) (by simp) (by simp)]; exact hW3
    have ha := advLoop_sp tailR n l c₂ w0 h1 h2 h3 hW32 hf
    refine Sp.seq' (T₁ := 25 * (Nat.bits n).count false + 6 * PL.length + 100 * n + 1)
      (S₁ := c₂.size + n)
      (T₂ := (4 * (encInt A (((l.drop n)).headD 0)).length + 14) +
        ((5 * (encInt A v).length + 8) + (5 * (PL.length + LP + cs + 1) + 8) + 1) + 1)
      (S₂ := c.size + arr + 1 + n + 1) (ha.mono (fun c' h => h) le_rfl le_rfl)
      (fun c₃ ⟨h3a, h3b, h3c, h3d, h3e, h3f⟩ => ?_) le_rfl
      (by simp only [max_le_iff]; omega)
    refine (hS4 c₃ h3a h3b h3c ?_ ?_).mono (fun c' h => h) le_rfl (by omega)
    · rw [h3e .inp (by simp) (by simp) (by simp) (by simp)]; exact h4
    · intro k a1 a2 a3 a4
      by_cases hk3 : k = .W 3
      · subst hk3; rw [h3d, hW3]
      · rw [h3e k a1 a2 a3 hk3, h5 k a1 a2 a3 a4]
  -- stage 2
  have hS2 : ∀ c₁ : MCfg A, Tri c c₁ (encList A ((fr.ar.drop arr).headD []) ++ tailR) w0
      (c.stk .E) → c₁.size = c.size + (arr + 1 - fr.ar.length) →
      Sp A (.seq (peekNE (.W 2)) (.seq advLoop (.seq (dropRound isTerm isEndL .pos)
          (.seq (moveAll .inp .R) (moveAll (.W 0) .R))))) c₁ (SetPost arr fr v n c)
        (6 + ((25 * (Nat.bits n).count false + 6 * PL.length + 100 * n + 1) +
          ((4 * (encInt A (((l.drop n)).headD 0)).length + 14) +
          ((5 * (encInt A v).length + 8) + (5 * (PL.length + LP + cs + 1) + 8) + 1) + 1) + 1) + 1)
        (c.size + arr + 1 + n + 1) := by
    intro c₁ ht hsz
    obtain ⟨t1, t2, t3, t4⟩ := ht
    have hW21 : c₁.stk (.W 2) = (Nat.bits n).map (bitSym A) := by
      rw [t4 (.W 2) (by simp) (by simp) (by simp)]; exact hW2
    have hpk := peekNE_sp (.W 2 : Stk A) c₁
    refine Sp.seq' (T₁ := 6) (S₁ := c₁.size) (T₂ := (25 * (Nat.bits n).count false +
        6 * PL.length + 100 * n + 1) + ((4 * (encInt A (((l.drop n)).headD 0)).length + 14) +
        ((5 * (encInt A v).length + 8) + (5 * (PL.length + LP + cs + 1) + 8) + 1) + 1) + 1)
      (S₂ := c.size + arr + 1 + n + 1) (hpk.mono (fun c' h => h) le_rfl le_rfl)
      (fun c₂ ⟨h2a, h2b, h2c, h2d⟩ => ?_) le_rfl
      (by simp only [max_le_iff]; omega)
    refine (hS3 c₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_).mono (fun c' h => h) le_rfl le_rfl
    · rw [h2a, t1, hl2]; simp [encList]
    · rw [h2a, t2]
    · rw [h2a]; exact hW21
    · rw [h2a, t4 .inp (by simp) (by simp) (by simp)]; exact hI
    · rw [h2b, hW21]
      have : (Nat.bits n).map (bitSym A) = [] ↔ n = 0 := by
        simp only [List.map_eq_nil_iff]
        constructor
        · intro h
          by_contra hn
          have : 0 < (Nat.bits n).length := by
            rw [Nat.size_eq_bits_len]; exact Nat.size_pos.2 (by omega)
          rw [h] at this; simp at this
        · rintro rfl; simp [Nat.zero_bits]
      simp [this]
    · intro k a1 a2 a3 a4
      rw [h2a]
      by_cases hkE : k = .E
      · subst hkE; rw [t3]
      · exact t4 k a1 a2 hkE
    · omega
  -- stage 1
  refine Sp.seq' (T₁ := 6 * cs + 18 * LP + 18) (S₁ := c.size + arr + 1)
    (T₂ := 6 + ((25 * (Nat.bits n).count false + 6 * PL.length + 100 * n + 1) +
          ((4 * (encInt A (((l.drop n)).headD 0)).length + 14) +
          ((5 * (encInt A v).length + 8) + (5 * (PL.length + LP + cs + 1) + 8) + 1) + 1) + 1)
      + 1)
    (S₂ := c.size + arr + 1 + n + 1) (hpos.mono (fun c' h => h) le_rfl le_rfl)
    (fun c₁ ⟨ht, hsz⟩ => hS2 c₁ ht hsz) ?_ ?_
  · omega
  · simp only [max_le_iff]; omega

/-- `set arr i v`. -/
def setCode' (arr : ℕ) : Code A := .seq setPrep (setMainCode arr)

theorem setCode_sp (arr : ℕ) (ctx : List (Sym A)) (fr : Frame) (v i : ℤ) (c : MCfg A)
    (h : RepE A ctx fr [v, i] c) :
    Sp A (setCode' arr) c
      (Rep A ctx (fr.setAr arr (setPad (fr.getAr arr) i.toNat v 0)))
      (6 * bitlen v + 10 * bitlen i + 70 + setMainT (A := A) arr fr v i.toNat + 1)
      (c.size + arr + 1 + 2 * i.toNat + 2) := by
  unfold setCode'
  have hprep := setPrep_sp ctx fr v i c h
  refine Sp.seq' (T₂ := setMainT (A := A) arr fr v i.toNat)
    (S₂ := c.size + arr + 1 + 2 * i.toNat + 2)
    hprep ?cont ?hT ?hS
  case cont =>
    intro c₆ ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩
    have hW3 : c₆.stk (.W 3) = [] := by
      rw [q7 (.W 3) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
      exact h.2.2.2.1 3
    have hm := setMain_sp arr fr v i.toNat c₆ q1 q2 q4 hW3 q5
    have hbn : (Nat.bits i.toNat).length ≤ i.toNat := length_bits_le i.toNat
    refine hm.mono (fun c' ⟨r1, r2, r3, r4, r5⟩ => ?_) (le_of_eq rfl) (by omega)
    refine h.of_stk (es' := []) r1 ?_ ?_
    · rw [r5 .E (by simp) (by simp) (by simp) (by simp)]; simpa using q6
    · intro k hkR hkE
      by_cases hk0 : k = .W 0
      · subst hk0; rw [r2]; exact (h.2.2.2.1 0).symm
      · by_cases hk2 : k = .W 2
        · subst hk2; rw [r3]; exact (h.2.2.2.1 2).symm
        · by_cases hki : k = .inp
          · subst hki; rw [r4]; exact h.2.2.2.2.2.2.symm
          · rw [r5 k hkR hk0 hk2 hki]
            by_cases hk1 : k = .W 1
            · subst hk1; rw [q3]; exact (h.2.2.2.1 1).symm
            · exact q7 k hkR hk0 hk1 hk2 hki hkE
  · omega
  · simp only [max_le_iff]; omega

theorem exists_setArr_bound (arr : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (v i : ℤ) (c : MCfg A), RepE A ctx fr [v, i] c →
      Sp A code c (Rep A ctx (fr.setAr arr (setPad (fr.getAr arr) i.toNat v 0)))
        (C * (fr.size + bitlen i + bitlen v + (i.toNat + 1 - (fr.getAr arr).length) + 1))
        (ctx.length +
          C * (fr.size + bitlen i + bitlen v + (i.toNat + 1 - (fr.getAr arr).length) + 1)) := by
  refine ⟨setCode' arr, 400 + 40 * arr, fun ctx fr v i c h => ?_⟩
  have hc := h.size_eq
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append, length_encInt] at hc
  have hlen := length_encFrame A fr
  set n := i.toNat with hn
  set l := fr.getAr arr with hl
  set P := n + 1 - l.length with hP
  set X := fr.size + bitlen i + bitlen v + P + 1 with hX
  have hcs : ((fr.sc.map (encInt A)).flatten).length ≤ fr.size := by
    have := length_encList A fr.sc
    simp only [encList, List.length_append, List.length_singleton] at this
    unfold Frame.size; omega
  have hLP : (((padtake fr.ar [] arr).map (encList A)).flatten).length ≤ fr.size + arr := by
    have h1 := cells_padtake_ar_le (A := A) fr.ar arr
    have hF2 : (fr.ar.map Frame.listSize).sum ≤ fr.size := by unfold Frame.size; omega
    omega
  have hPL : (((padtake l 0 n).map (encInt A)).flatten).length ≤ fr.size + n := by
    have h1 := cells_padtake_le (A := A) l n
    have h2 : Frame.listSize l ≤ fr.size := Frame.listSize_getAr_le fr arr
    omega
  have hhead : (encInt A ((l.drop n).headD 0)).length ≤ fr.size + 1 := by
    rw [length_encInt, headD_drop_eq]
    have h1 : bitlen (l.getD n 0) ≤ Frame.listSize l := Frame.bitlen_getAr_getD_le fr arr n
    have h2 : Frame.listSize l ≤ fr.size := Frame.listSize_getAr_le fr arr
    omega
  have hlF : l.length ≤ fr.size := Frame.length_getAr_le fr arr
  have hnP : n ≤ fr.size + P := by omega
  have hcf : (Nat.bits n).count false ≤ n := by
    calc (Nat.bits n).count false ≤ (Nat.bits n).length := List.count_le_length
      _ ≤ n := length_bits_le n
  have hv : (encInt A v).length = bitlen v + 1 := length_encInt A v
  have hX1 : 1 ≤ X := by omega
  have hmul : (400 + 40 * arr) * X = 400 * X + 40 * (arr * X) := by ring
  have harr : arr ≤ arr * X := Nat.le_mul_of_pos_right _ (by omega)
  refine (setCode_sp arr ctx fr v i c h).mono (fun c' h => h) ?_ ?_
  · unfold setMainT
    simp only [← hl, ← hn]
    rw [hmul]
    omega
  · have hbn : (Nat.bits n).length ≤ n := length_bits_le n
    rw [hmul]
    omega

end Compile

end IntegerFactorization.Model
