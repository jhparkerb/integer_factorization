import IntegerFactorization.Model.Compile.AtBlock
import IntegerFactorization.Model.Compile.SetPass
import IntegerFactorization.Model.Compile.CallPost2

/-!
# `get`: reading an entry of an array

The index is copied from the top of `E` to a counter on `W 2`; inside `atBlock` the counter is
counted down while the entries of the array are moved to `W 0` (a loop that stops at the end of
the array); then the entry reached, or a zero, is copied onto `E`; finally the index is removed
from `E`.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-! ### Looking at the head of a list -/

/-- `flag 0` says whether the list at the head of `R` is nonempty. -/
theorem peek_notEndL_sp (bl : List ℤ) (tail : List (Sym A)) (c : MCfg A)
    (hR : c.stk .R = (bl.map (encInt A)).flatten ++ .endL :: tail) :
    Sp A (peekFlag .R fun x => !isEndL x) c
      (fun c' => c'.stk = c.stk ∧ c'.reg.flag 0 = decide (bl ≠ []) ∧ c'.size = c.size) 6
      c.size := by
  rcases hl : bl with _ | ⟨z', l''⟩
  · rw [hl] at hR
    have hR1' : c.stk .R = .endL :: tail := by simpa using hR
    refine (peekFlag_sp .R _ c .endL tail hR1').mono (fun c' ⟨a, b, d⟩ => ⟨a, ?_, d⟩)
      (by omega) le_rfl
    simp [b, isEndL]
  · obtain ⟨x, xs, hx⟩ : ∃ x xs, encInt A z' = x :: xs :=
      List.exists_cons_of_ne_nil (scalarBlk.ne_nil z')
    rw [hl] at hR
    have hR1' : c.stk .R = x :: (xs ++ ((l''.map (encInt A)).flatten ++ .endL :: tail)) := by
      rw [hR]; simp [hx]
    have := encInt_cell_not_endL (A := A) z' x (by simp [hx])
    refine (peekFlag_sp .R _ c x _ hR1').mono (fun c' ⟨a, b, d⟩ => ⟨a, ?_, d⟩)
      (by omega) le_rfl
    simp [b, this.1]

/-- Set `flag 0` to "the list at the head of `R` is nonempty and the counter is nonzero". -/
def chkCode : Code A :=
  .seq (peekFlag .R fun x => !isEndL x)
    (.seq (peekNE (.W 2)) (.op fun r => r.setFlag 0 (r.flag 0 && r.flag 2)))

theorem chkCode_sp (bl : List ℤ) (tail : List (Sym A)) (c : MCfg A)
    (hR : c.stk .R = (bl.map (encInt A)).flatten ++ .endL :: tail) :
    Sp A chkCode c
      (fun c' => c'.stk = c.stk ∧
        c'.reg.flag 0 = (decide (bl ≠ []) && decide (c.stk (.W 2) ≠ [])) ∧ c'.size = c.size)
      15 c.size := by
  unfold chkCode
  refine Sp.seq' (T₁ := 6) (S₁ := c.size) (T₂ := 6 + 1 + 1) (S₂ := c.size)
    (peek_notEndL_sp bl tail c hR) (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_) (by omega) (by simp)
  refine Sp.seq' (T₁ := 6) (S₁ := c₁.size) (T₂ := 1) (S₂ := c.size)
    ((peekNE_sp (.W 2) c₁).mono (fun c' h => h) le_rfl le_rfl)
    (fun c₂ ⟨h2a, h2b, h2c, h2d⟩ => ?_) (by omega) (by simp only [max_le_iff]; omega)
  refine (Sp.op _ c₂).mono (fun c' hc' => ?_) le_rfl (by omega)
  subst hc'
  refine ⟨by show c₂.stk = c.stk; rw [h2a, h1a], ?_, by show c₂.size = c.size; omega⟩
  show (c₂.reg.setFlag 0 _).flag 0 = _
  simp only [Reg.setFlag, Function.update_self]
  rw [h2d 0 (by decide), h2b, h1b, h1a]

/-! ### The loop over the entries -/

/-- Count the counter down by one and move one entry to `W 0`. -/
def getBody : Code A := .seq decrCode (.seq (moveThrough .R (.W 0) isTerm) chkCode)

/-- Move entries to `W 0` while the counter is nonzero and the list is not exhausted. -/
def getLoop : Code A := .while (fun r => r.flag 0) getBody

theorem bits_map_eq_nil (m : ℕ) : (Nat.bits m).map (bitSym A) = [] ↔ m = 0 := by
  simp only [List.map_eq_nil_iff]
  constructor
  · intro h
    by_contra hm
    have : 0 < (Nat.bits m).length := by
      rw [Nat.size_eq_bits_len]; exact Nat.size_pos.2 (by omega)
    rw [h] at this; simp at this
  · rintro rfl; simp [Nat.zero_bits]

theorem bits_eq_nil_iff (m : ℕ) : Nat.bits m = [] ↔ m = 0 := by
  constructor
  · intro h
    by_contra hm
    have : 0 < (Nat.bits m).length := by
      rw [Nat.size_eq_bits_len]; exact Nat.size_pos.2 (by omega)
    rw [h] at this; simp at this
  · rintro rfl; simp [Nat.zero_bits]

theorem getBody_sp (tail : List (Sym A)) (z : ℤ) (bl' : List ℤ) (m : ℕ) (c : MCfg A)
    (w0 : List (Sym A)) (hR : c.stk .R = ((z :: bl').map (encInt A)).flatten ++ .endL :: tail)
    (hW0 : c.stk (.W 0) = w0) (hW2 : c.stk (.W 2) = (Nat.bits (m + 1)).map (bitSym A))
    (hW3 : c.stk (.W 3) = []) :
    ∃ ys : List (Sym A), ys.length + 1 = (encInt A z).length ∧
    (Nat.bits m).count false + dlead (Nat.bits (m + 1)) ≤
      (Nat.bits (m + 1)).count false + 1 ∧
    Sp A getBody c
      (fun c₃ => c₃.stk .R = (bl'.map (encInt A)).flatten ++ .endL :: tail ∧
        c₃.stk (.W 0) = (encInt A z).reverse ++ w0 ∧
        c₃.stk (.W 2) = (Nat.bits m).map (bitSym A) ∧ c₃.stk (.W 3) = [] ∧
        (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 2 → k ≠ .W 3 → c₃.stk k = c.stk k) ∧
        c₃.size + (Nat.bits (m + 1)).length = c.size + (Nat.bits m).length ∧
        c₃.reg.flag 0 = decide (m ≠ 0 ∧ bl' ≠ []))
      (25 * dlead (Nat.bits (m + 1)) + 50 + (6 * ys.length + 9 + 15 + 1) + 1) c.size := by
  have hRW : (Stk.R : Stk A) ≠ .W 0 := by simp
  have hbn := bits_norm (m + 1) (by omega)
  have hcnt := count_decr (Nat.bits (m + 1))
  have hdc : decr (Nat.bits (m + 1)) = Nat.bits m := by
    have := bits_pred (m + 1) (by omega)
    simpa using this.symm
  have hlen := length_decr (Nat.bits (m + 1)) hbn
  rw [hdc] at hcnt hlen
  have hdec := decrCode_sp (Nat.bits (m + 1)) hbn c hW2 hW3
  obtain ⟨ys, s, hys, hys1, hs1⟩ := scalarBlk.blk (A := A) z
  have hRz : c.stk .R = ys ++ s :: ((bl'.map (encInt A)).flatten ++ .endL :: tail) := by
    rw [hR]; simp [hys]
  have hlz : (encInt A z).length = ys.length + 1 := by rw [hys]; simp
  refine ⟨ys, hlz.symm, hcnt, ?_⟩
  unfold getBody
  refine Sp.seq' (T₁ := 25 * dlead (Nat.bits (m + 1)) + 50) (S₁ := c.size)
    (T₂ := 6 * ys.length + 9 + 15 + 1) (S₂ := c.size)
    (hdec.mono (fun c' h => h) le_rfl le_rfl) (fun c₁ ⟨h1a, h1b, h1c, h1d⟩ => ?_)
    le_rfl (by simp)
  have hR1 : c₁.stk .R = ys ++ s :: ((bl'.map (encInt A)).flatten ++ .endL :: tail) := by
    rw [h1c .R (by simp) (by simp)]; exact hRz
  have hmt := moveThrough_sp (.R : Stk A) (.W 0) hRW isTerm ys hys1 s hs1 _ c₁ hR1
  refine Sp.seq' (T₁ := 6 * ys.length + 9) (S₁ := c₁.size) (T₂ := 15) (S₂ := c.size)
    (hmt.mono (fun c' h => h) le_rfl le_rfl) (fun c₂ ⟨h2a, h2b⟩ => ?_) (by omega)
    (by simp only [max_le_iff]; split_ifs at h1d <;> omega)
  have hR2 : c₂.stk .R = (bl'.map (encInt A)).flatten ++ .endL :: tail := by
    rw [h2a]; simp
  have hW02 : c₂.stk (.W 0) = (encInt A z).reverse ++ w0 := by
    rw [h2a]; simp [h1c (.W 0) (by simp) (by simp), hW0, hys]
  have hW22 : c₂.stk (.W 2) = (Nat.bits m).map (bitSym A) := by
    rw [h2a]; simp [h1a, hdc]
  have hW32 : c₂.stk (.W 3) = [] := by rw [h2a]; simp [h1b]
  refine (chkCode_sp bl' tail c₂ hR2).mono (fun c₃ ⟨h3a, h3b, h3c⟩ => ?_) le_rfl
    (by split_ifs at h1d <;> omega)
  refine ⟨by rw [h3a]; exact hR2, by rw [h3a]; exact hW02, by rw [h3a]; exact hW22,
    by rw [h3a]; exact hW32, ?_, ?_, ?_⟩
  · intro k a1 a2 a3 a4
    rw [h3a, h2a]
    simp [Function.update_apply, a1, a2, h1c k a3 a4]
  · rw [h3c, h2b]; split_ifs at h1d hlen <;> omega
  · rw [h3b, hW22]
    simp [bits_eq_nil_iff, Bool.and_comm]

theorem getLoop_sp (tail : List (Sym A)) : ∀ (bl : List ℤ) (n : ℕ) (c : MCfg A)
    (w0 : List (Sym A)), c.stk .R = (bl.map (encInt A)).flatten ++ .endL :: tail →
    c.stk (.W 0) = w0 → c.stk (.W 2) = (Nat.bits n).map (bitSym A) → c.stk (.W 3) = [] →
    c.reg.flag 0 = decide (n ≠ 0 ∧ bl ≠ []) →
    Sp A getLoop c
      (fun c' => c'.stk .R = ((bl.drop n).map (encInt A)).flatten ++ .endL :: tail ∧
        c'.stk (.W 0) = (((bl.take n).map (encInt A)).flatten).reverse ++ w0 ∧
        c'.stk (.W 2) = (Nat.bits (n - bl.length)).map (bitSym A) ∧ c'.stk (.W 3) = [] ∧
        (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 2 → k ≠ .W 3 → c'.stk k = c.stk k) ∧
        c'.size + (Nat.bits n).length = c.size + (Nat.bits (n - bl.length)).length)
      (25 * (Nat.bits n).count false + 6 * (((bl.take n).map (encInt A)).flatten).length +
        110 * min n bl.length + 1) c.size := by
  intro bl
  induction bl with
  | nil =>
    intro n c w0 hR hW0 hW2 hW3 hf
    refine (Sp.whileF (cnd := fun r => r.flag 0) (body := _) (c := c)
      (by simpa using hf)).mono (fun c' hc' => ?_) (by simp) le_rfl
    subst hc'
    exact ⟨by simpa using hR, by simpa using hW0, by simpa using hW2, hW3,
      fun k _ _ _ _ => rfl, by simp⟩
  | cons z bl' ih =>
    intro n c w0 hR hW0 hW2 hW3 hf
    cases n with
    | zero =>
      refine (Sp.whileF (cnd := fun r => r.flag 0) (body := _) (c := c)
        (by simpa using hf)).mono (fun c' hc' => ?_) (by simp) le_rfl
      subst hc'
      exact ⟨by simpa using hR, by simpa using hW0, by simpa [Nat.zero_bits] using hW2, hW3,
        fun k _ _ _ _ => rfl, by simp⟩
    | succ m =>
      have hRW : (Stk.R : Stk A) ≠ .W 0 := by simp
      obtain ⟨ys, hlz, hcnt, hbody⟩ := getBody_sp tail z bl' m c w0 hR hW0 hW2 hW3
      have hlz' : (encInt A z).length = ys.length + 1 := hlz.symm
      have hl : ∀ c₃ : MCfg A, (c₃.stk .R = (bl'.map (encInt A)).flatten ++ .endL :: tail ∧
          c₃.stk (.W 0) = (encInt A z).reverse ++ w0 ∧
          c₃.stk (.W 2) = (Nat.bits m).map (bitSym A) ∧ c₃.stk (.W 3) = [] ∧
          (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 2 → k ≠ .W 3 → c₃.stk k = c.stk k) ∧
          c₃.size + (Nat.bits (m + 1)).length = c.size + (Nat.bits m).length ∧
          c₃.reg.flag 0 = decide (m ≠ 0 ∧ bl' ≠ [])) →
          Sp A getLoop c₃
            (fun c' => c'.stk .R = (((z :: bl').drop (m + 1)).map (encInt A)).flatten ++
                .endL :: tail ∧
              c'.stk (.W 0) = ((((z :: bl').take (m + 1)).map (encInt A)).flatten).reverse ++
                w0 ∧
              c'.stk (.W 2) = (Nat.bits (m + 1 - (z :: bl').length)).map (bitSym A) ∧
              c'.stk (.W 3) = [] ∧
              (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 2 → k ≠ .W 3 → c'.stk k = c.stk k) ∧
              c'.size + (Nat.bits (m + 1)).length =
                c.size + (Nat.bits (m + 1 - (z :: bl').length)).length)
            (25 * (Nat.bits m).count false +
              6 * (((bl'.take m).map (encInt A)).flatten).length + 110 * min m bl'.length + 1)
            c.size := by
        rintro c₃ ⟨h3R, h3W0, h3W2, h3W3, h3o, h3s, h3f⟩
        have hih := ih m c₃ ((encInt A z).reverse ++ w0) h3R h3W0 h3W2 h3W3 h3f
        have e1 : m + 1 - (z :: bl').length = m - bl'.length := by rw [List.length_cons]; omega
        have hmono : (Nat.bits m).length ≤ (Nat.bits (m + 1)).length := by
          have a1 := Nat.size_eq_bits_len m
          have a2 := Nat.size_eq_bits_len (m + 1)
          have a3 := Nat.size_le_size (show m ≤ m + 1 by omega)
          omega
        refine hih.mono (fun c' h' => ?_) le_rfl (by omega)
        obtain ⟨ha, hb, hc, hd, he, hf'⟩ := h'
        rw [e1]
        refine ⟨by rw [List.drop_succ_cons]; exact ha, ?_, hc, hd, ?_, by omega⟩
        · rw [hb]; simp [List.reverse_append]
        · intro k a1 a2 a3 a4; rw [he k a1 a2 a3 a4, h3o k a1 a2 a3 a4]
      refine (Sp.whileT (cnd := fun r => r.flag 0) (by simpa using hf) hbody hl).mono
        (fun c' h => h) ?_ ?_
      · have hts : ((z :: bl').take (m + 1)).map (encInt A) =
            encInt A z :: (bl'.take m).map (encInt A) := by simp
        rw [hts]
        simp only [List.flatten_cons, List.length_append, hlz', List.length_cons]
        have e2 : min (m + 1) (bl'.length + 1) = min m bl'.length + 1 := by omega
        rw [e2]
        omega
      · simp only [max_le_iff, le_refl, and_self]

end Compile

end IntegerFactorization.Model
