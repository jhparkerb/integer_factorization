import IntegerFactorization.Model.Compile.SpKit

/-!
# Encoding-level helpers for the frame passes

Terminator predicates and the cell structure of encoded integers, lists and frames, and the
codes `flagCode`-style code snippets built from the transfer loops of `SpKit.lean`.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-- The terminator of an encoded integer. -/
def isTerm : Sym A → Bool
  | .pos => true
  | .neg => true
  | _ => false

/-- The terminator of an encoded list. -/
def isEndL : Sym A → Bool
  | .endL => true
  | _ => false

/-- The terminator of an encoded frame. -/
def isEndF : Sym A → Bool
  | .endF => true
  | _ => false

/-- The sign cell of `z`. -/
def signSym (z : ℤ) : Sym A := if z < 0 then .neg else .pos

@[simp] theorem isTerm_bitSym (b : Bool) : isTerm (bitSym A b) = false := by
  cases b <;> simp [bitSym, isTerm]

@[simp] theorem isTerm_signSym (z : ℤ) : isTerm (signSym (A := A) z) = true := by
  unfold signSym; split_ifs <;> simp [isTerm]

theorem encInt_eq (z : ℤ) :
    encInt A z = (Nat.bits z.natAbs).map (bitSym A) ++ [signSym z] := rfl

theorem length_bits_natAbs (z : ℤ) : (Nat.bits z.natAbs).length = bitlen z := by
  simp [bitlen, Nat.size_eq_bits_len]

theorem encInt_zero : encInt A 0 = [.pos] := by simp [encInt]

/-- A nonzero integer starts with a bit. -/
theorem encInt_of_ne (z : ℤ) (hz : z ≠ 0) :
    ∃ (b : Bool) (bs : List Bool), encInt A z = bitSym A b :: (bs.map (bitSym A) ++
      [signSym z]) ∧ bs.length + 1 = bitlen z := by
  have hl := length_bits_natAbs z
  have hpos : 0 < (Nat.bits z.natAbs).length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_pos.2 (by omega)
  cases hb : Nat.bits z.natAbs with
  | nil => rw [hb] at hpos; simp at hpos
  | cons b bs =>
    refine ⟨b, bs, ?_, ?_⟩
    · rw [encInt_eq, hb]; simp
    · rw [hb] at hl; simpa using hl


/-- Pop the integer on top of `E` and set `flag 0` to whether it is nonzero. -/
def popFlag : Code A :=
  .seq (.pop .E fun r x => r.setBuf 0 x)
    (.ite (fun r => match r.buf 0 with | some x => isTerm x | none => true)
      (.op fun r => r.setFlag 0 false)
      (.seq (dropThrough .E isTerm) (.op fun r => r.setFlag 0 true)))

theorem popFlag_sp (c : MCfg A) (v : ℤ) (hE : c.stk .E = encInt A v) :
    Sp A popFlag c (fun c' => c'.stk = Function.update c.stk .E [] ∧
      c'.reg.flag 0 = decide (v ≠ 0)) (4 * bitlen v + 14) c.size := by
  by_cases hv : v = 0
  · subst hv
    have hE' : c.stk .E = [.pos] := by rw [hE, encInt_zero]
    refine Sp.seq (T₁ := 1) (T₂ := 4 * bitlen 0 + 11) (S₂ := c.size)
      (popBuf_sp .E c .pos [] hE') (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_) |>.mono (fun c' h => h)
      (by omega) (by omega)
    refine (Sp.ite (T := 1) (S := c.size) ?_ ?_).mono (fun c' h => h) (by omega) le_rfl
    · intro _
      refine (setFlag_sp 0 false c₁).mono (fun c' ⟨h2a, h2b, h2c⟩ => ⟨?_, ?_⟩) le_rfl (by omega)
      · rw [h2a, h1a]
      · rw [h2b]; simp
    · intro hf
      simp [h1b, isTerm] at hf
  · obtain ⟨b, bs, henc, hlen⟩ := encInt_of_ne (A := A) v hv
    rw [henc] at hE
    refine Sp.seq (T₁ := 1) (T₂ := 4 * bitlen v + 11) (S₂ := c.size)
      (popBuf_sp .E c _ _ hE) (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_) |>.mono (fun c' h => h)
      (by omega) (by omega)
    refine (Sp.ite (T := 4 * bitlen v + 10) (S := c.size) ?_ ?_).mono (fun c' h => h)
      (by omega) le_rfl
    · intro hf
      simp [h1b] at hf
    · intro _
      have hd := dropThrough_sp (A := A) .E isTerm (bs.map (bitSym A))
        (by intro x hx; obtain ⟨b', _, rfl⟩ := List.mem_map.1 hx; simp) (signSym v)
        (by simp) [] c₁ (by rw [h1a]; simp)
      have key : Sp A (.seq (dropThrough .E isTerm) (.op fun r => r.setFlag 0 true)) c₁
          (fun c' => c'.stk = Function.update c.stk .E [] ∧ c'.reg.flag 0 = decide (v ≠ 0))
          (4 * (bs.map (bitSym A)).length + 7 + 1 + 1) (max c₁.size c₁.size) :=
        Sp.seq (T₁ := 4 * (bs.map (bitSym A)).length + 7) (T₂ := 1) (S₂ := c₁.size) hd
          (fun c₂ h2 => by
          obtain ⟨h2a, h2b⟩ := h2
          refine (setFlag_sp 0 true c₂).mono (fun c' ⟨h3a, h3b, h3c⟩ => ⟨?_, ?_⟩) le_rfl (by omega)
          · rw [h3a, h2a, h1a, Function.update_idem]
          · rw [h3b]; simp [hv])
      exact key.mono (fun c' h => h) (by simp only [List.length_map]; omega) (by omega)


/-! ### Ensuring a block at the head of a stack -/

/-- If the top cell of `k` satisfies `cond`, push `ins` above it. The stack is not otherwise
changed. -/
def ensureTop (k : Stk A) (cond : Sym A → Bool) (ins : Sym A) : Code A :=
  .seq (.pop k fun r y => r.setBuf 0 y)
    (.seq (.push k fun r => (r.buf 0).getD .b0)
      (.ite (fun r => match r.buf 0 with | some x => cond x | none => false)
        (.push k fun _ => ins) (.op id)))

theorem ensureTop_sp (k : Stk A) (cond : Sym A → Bool) (ins : Sym A) (c : MCfg A)
    (x : Sym A) (rest : List (Sym A)) (hs : c.stk k = x :: rest) :
    Sp A (ensureTop k cond ins) c
      (fun c' => c'.stk = Function.update c.stk k
          (if cond x then ins :: x :: rest else x :: rest) ∧
        c'.size = c.size + (if cond x then 1 else 0)) 6 (c.size + (if cond x then 1 else 0)) := by
  have h1 := popBuf_sp k c x rest hs
  have hC : ∀ c₂ : MCfg A, (c₂.stk = c.stk ∧ c₂.reg.buf 0 = some x ∧ c₂.size = c.size) →
      Sp A (.ite (fun r => match r.buf 0 with | some x => cond x | none => false)
        (.push k fun _ => ins) (.op id)) c₂
        (fun c' => c'.stk = Function.update c.stk k
            (if cond x then ins :: x :: rest else x :: rest) ∧
          c'.size = c.size + (if cond x then 1 else 0)) (1 + 1)
        (c.size + (if cond x then 1 else 0)) := by
    rintro c₂ ⟨h2a, h2b, h2c⟩
    refine (Sp.ite (T := 1) (S := c.size + (if cond x then 1 else 0)) ?_ ?_).mono
      (fun c' h => h) le_rfl le_rfl
    · intro hf
      have hx : cond x = true := by simpa [h2b] using hf
      refine (Sp.push' k (fun _ => ins) c₂ (c.size + (if cond x then 1 else 0)) (by
        simp only [hx, ite_true]; omega)).mono (fun c' hc' => ?_)
        le_rfl le_rfl
      subst hc'
      have := size_push c₂ c₂.reg k ins
      refine ⟨?_, ?_⟩
      · simp [h2a, hx, hs]
      · simp only [hx, ite_true]; omega
    · intro hf
      have hx : cond x = false := by simpa [h2b] using hf
      refine (Sp.op id c₂).mono (fun c' hc' => ?_) le_rfl (by omega)
      subst hc'
      refine ⟨?_, ?_⟩
      · simp only [hx, Bool.false_eq_true, ite_false]
        rw [← hs]; simp [h2a]
      · simp only [hx, Bool.false_eq_true, ite_false]; show c₂.size = c.size + 0; omega
  have hB : ∀ c₁ : MCfg A, (c₁.stk = Function.update c.stk k rest ∧
      c₁.reg = c.reg.setBuf 0 (some x) ∧ c₁.size + 1 = c.size) →
      Sp A (.seq (.push k fun r => (r.buf 0).getD .b0)
        (.ite (fun r => match r.buf 0 with | some x => cond x | none => false)
          (.push k fun _ => ins) (.op id))) c₁
        (fun c' => c'.stk = Function.update c.stk k
            (if cond x then ins :: x :: rest else x :: rest) ∧
          c'.size = c.size + (if cond x then 1 else 0)) (1 + (1 + 1) + 1)
        (c.size + (if cond x then 1 else 0)) := by
    rintro c₁ ⟨h1a, h1b, h1c⟩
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
    exact (Sp.seq (T₁ := 1) (T₂ := 1 + 1) (S₂ := c.size + (if cond x then 1 else 0)) hp hC).mono
      (fun c' h => h) le_rfl (by split_ifs <;> omega)
  have key := Sp.seq (T₁ := 1) (T₂ := 1 + (1 + 1) + 1) (S₂ := c.size + (if cond x then 1 else 0))
    h1 hB
  exact key.mono (fun c' h => h) (by omega) (by split_ifs <;> omega)


/-! ### Positioning inside a sequence of blocks -/

section Pos

variable {α : Type} {enc : α → List (Sym A)} {stop mark : Sym A → Bool} {d : α} {ins : Sym A}

/-- A block encoding `enc`: every block is `ys ++ [s]`, `s` is the only `stop` cell, no cell
is a `mark`, and the default block is the single cell `ins`. -/
structure BlkSpec (enc : α → List (Sym A)) (stop mark : Sym A → Bool) (d : α)
    (ins : Sym A) : Prop where
  blk : ∀ a, ∃ ys s, enc a = ys ++ [s] ∧ (∀ y ∈ ys, stop y = false) ∧ stop s = true
  nomark : ∀ a, ∀ y ∈ enc a, mark y = false
  hins : enc d = [ins]

theorem BlkSpec.ne_nil (h : BlkSpec enc stop mark d ins) (a : α) : enc a ≠ [] := by
  obtain ⟨ys, s, he, _⟩ := h.blk a
  rw [he]; simp

/-- One round: ensure a block exists at the head of `R`, move it to `W0`. -/
def posRound (stop mark : Sym A → Bool) (ins : Sym A) : Code A :=
  .seq (ensureTop .R mark ins) (moveThrough .R (.W 0) stop)

theorem posRound_sp (h : BlkSpec enc stop mark d ins) (bl : List α) (M : Sym A)
    (hM : mark M = true) (tail : List (Sym A)) (c : MCfg A)
    (hR : c.stk .R = (bl.map enc).flatten ++ M :: tail) :
    Sp A (posRound stop mark ins) c
      (fun c' => c'.stk = Function.update (Function.update c.stk .R
          ((bl.tail.map enc).flatten ++ M :: tail)) (.W 0)
          ((enc (bl.headD d)).reverse ++ c.stk (.W 0)) ∧
        c'.size = c.size + (if bl = [] then 1 else 0))
      (6 * (enc (bl.headD d)).length + 10) (c.size + (if bl = [] then 1 else 0)) := by
  have hRW : (Stk.R : Stk A) ≠ .W 0 := by simp
  cases bl with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, List.nil_append] at hR
    have he := ensureTop_sp .R mark ins c M tail hR
    simp only [hM, ite_true] at he
    obtain ⟨ys, s, hys, hys1, hs1⟩ := h.blk d
    rw [h.hins] at hys
    have hl := congrArg List.length hys
    simp only [List.length_singleton, List.length_append] at hl
    have hy0 : ys = [] := List.length_eq_zero_iff.1 (by omega)
    subst hy0
    have hsi : s = ins := by simpa using hys.symm
    subst hsi
    have key : Sp A (posRound stop mark s) c
        (fun c' => c'.stk = Function.update (Function.update c.stk .R (M :: tail)) (.W 0)
          (s :: c.stk (.W 0)) ∧ c'.size = c.size + 1)
        (6 + (6 * 0 + 9) + 1) (max (c.size + 1) (c.size + 1)) :=
      Sp.seq (T₁ := 6) (T₂ := 6 * 0 + 9) (S₂ := c.size + 1) he (fun c₁ ⟨h1a, h1b⟩ =>
        (moveThrough_sp .R (.W 0) hRW stop [] (by simp) s hs1 (M :: tail) c₁
          (by rw [h1a]; simp)).mono (fun c' ⟨h2a, h2b⟩ => ⟨by
            rw [h2a, h1a]; simp, by omega⟩) le_rfl (by omega))
    refine key.mono (fun c' ⟨h1, h2⟩ => ⟨?_, ?_⟩) (by simp [h.hins]) (by simp)
    · rw [h1]; simp [h.hins]
    · simpa using h2
  | cons a bl' =>
    obtain ⟨ys, s, hys, hys1, hs1⟩ := h.blk a
    obtain ⟨x, xs, hx⟩ : ∃ x xs, enc a = x :: xs := List.exists_cons_of_ne_nil (h.ne_nil a)
    have hxmark : mark x = false := h.nomark a x (by simp [hx])
    have hR' : c.stk .R = x :: (xs ++ ((bl'.map enc).flatten ++ M :: tail)) := by
      rw [hR]; simp [hx]
    have he := ensureTop_sp .R mark ins c x _ hR'
    simp only [hxmark, Bool.false_eq_true, ite_false, Nat.add_zero] at he
    have hR2 : c.stk .R = ys ++ s :: ((bl'.map enc).flatten ++ M :: tail) := by
      rw [hR]; simp [hys]
    have hupd : Function.update c.stk .R (x :: (xs ++ ((bl'.map enc).flatten ++ M :: tail))) =
        c.stk := by rw [← hR']; exact Function.update_eq_self _ _
    rw [hupd] at he
    have key : Sp A (posRound stop mark ins) c
        (fun c' => c'.stk = Function.update (Function.update c.stk .R
          ((bl'.map enc).flatten ++ M :: tail)) (.W 0) ((ys ++ [s]).reverse ++ c.stk (.W 0)) ∧
          c'.size = c.size) (6 + (6 * ys.length + 9) + 1) (max c.size c.size) :=
      Sp.seq (T₁ := 6) (T₂ := 6 * ys.length + 9) (S₂ := c.size) he (fun c₁ hc₁ => by
        obtain ⟨h1a, h1b⟩ := hc₁
        have hm := moveThrough_sp (.R : Stk A) (.W 0) hRW stop ys hys1 s hs1 _ c₁
          (by rw [h1a]; exact hR2)
        refine hm.mono (fun c' hc' => ?_) le_rfl (by omega)
        obtain ⟨h2a, h2b⟩ := hc'
        refine ⟨?_, by omega⟩
        rw [h2a, h1a])
    refine key.mono (fun c' ⟨h1, h2⟩ => ⟨?_, ?_⟩) ?_ (by simp)
    · rw [h1]; simp [hys]
    · simpa using h2
    · simp [hys]; omega



/-- The first `n` blocks of `bl`, padded with `d` up to `n` blocks. -/
def padtake (bl : List α) (d : α) (n : ℕ) : List α := bl.take n ++ List.replicate (n - bl.length) d

theorem padtake_succ (bl : List α) (d : α) (n : ℕ) :
    padtake bl d (n + 1) = padtake bl d n ++ [(bl.drop n).headD d] := by
  unfold padtake
  rcases Nat.lt_or_ge n bl.length with hn | hn
  · have h1 : n + 1 - bl.length = 0 := by omega
    have h2 : n - bl.length = 0 := by omega
    rw [h1, h2, List.take_add_one]
    have : (bl.drop n).headD d = bl[n] := by
      rw [List.drop_eq_getElem_cons hn]; rfl
    rw [this, List.getElem?_eq_getElem hn]
    simp
  · have h1 : bl.drop n = [] := List.drop_eq_nil_of_le hn
    have h2 : n + 1 - bl.length = (n - bl.length) + 1 := by omega
    rw [h1, h2, List.replicate_succ', List.take_of_length_le hn,
      List.take_of_length_le (by omega)]
    simp

theorem length_padtake_flatten_succ (bl : List α) (d : α) (n : ℕ) :
    (((padtake bl d (n + 1)).map enc).flatten).length =
      (((padtake bl d n).map enc).flatten).length + (enc ((bl.drop n).headD d)).length := by
  rw [padtake_succ]; simp

/-- `n` rounds of `posRound`. -/
def posIter (stop mark : Sym A → Bool) (ins : Sym A) : ℕ → Code A
  | 0 => .op id
  | n + 1 => .seq (posIter stop mark ins n) (posRound stop mark ins)


theorem posIter_sp (h : BlkSpec enc stop mark d ins) (bl : List α) (M : Sym A)
    (hM : mark M = true) (tail : List (Sym A)) (c : MCfg A)
    (hR : c.stk .R = (bl.map enc).flatten ++ M :: tail) :
    ∀ n : ℕ, Sp A (posIter stop mark ins n) c
      (fun c' => c'.stk = Function.update (Function.update c.stk .R
          (((bl.drop n).map enc).flatten ++ M :: tail)) (.W 0)
          ((((padtake bl d n).map enc).flatten).reverse ++ c.stk (.W 0)) ∧
        c'.size = c.size + (n - bl.length))
      (18 * (((padtake bl d n).map enc).flatten).length + 1) (c.size + (n - bl.length)) := by
  have hRW : (Stk.R : Stk A) ≠ .W 0 := by simp
  intro n
  induction n with
  | zero =>
    refine (Sp.op id c).mono (fun c' hc' => ?_) (by simp [padtake]) (by simp)
    subst hc'
    refine ⟨?_, by simp⟩
    simp [padtake]
    rw [← hR, Function.update_eq_self, Function.update_eq_self]
  | succ n ih =>
    have hq : Sp A (posIter stop mark ins (n + 1)) c
        (fun c' => c'.stk = Function.update (Function.update c.stk .R
          (((bl.drop (n + 1)).map enc).flatten ++ M :: tail)) (.W 0)
          ((((padtake bl d (n + 1)).map enc).flatten).reverse ++ c.stk (.W 0)) ∧
        c'.size = c.size + (n + 1 - bl.length))
        (18 * (((padtake bl d n).map enc).flatten).length + 1 +
          (6 * (enc ((bl.drop n).headD d)).length + 10) + 1)
        (max (c.size + (n - bl.length)) (c.size + (n + 1 - bl.length))) :=
      Sp.seq (T₁ := 18 * (((padtake bl d n).map enc).flatten).length + 1)
        (T₂ := 6 * (enc ((bl.drop n).headD d)).length + 10)
        (S₂ := c.size + (n + 1 - bl.length)) ih (fun c₁ ⟨h1a, h1b⟩ => by
          have hR1 : c₁.stk .R = ((bl.drop n).map enc).flatten ++ M :: tail := by
            rw [h1a]; simp
          have hr := posRound_sp h (bl.drop n) M hM tail c₁ hR1
          refine hr.mono (fun c' ⟨h2a, h2b⟩ => ⟨?_, ?_⟩) le_rfl ?_
          · rw [h2a, h1a, update_update_update _ hRW, padtake_succ]
            simp [List.tail_drop]
          · rw [h2b, h1b]
            by_cases hn : bl.length ≤ n
            · have : bl.drop n = [] := List.drop_eq_nil_of_le hn
              simp only [this, ite_true]; omega
            · have : bl.drop n ≠ [] := fun h0 => hn (List.drop_eq_nil_iff.1 h0)
              simp only [this, ite_false]; omega
          · by_cases hn : bl.length ≤ n
            · have : bl.drop n = [] := List.drop_eq_nil_of_le hn
              simp only [this, ite_true]; omega
            · have : bl.drop n ≠ [] := fun h0 => hn (List.drop_eq_nil_iff.1 h0)
              simp only [this, ite_false]; omega)
    have hl : 0 < (enc ((bl.drop n).headD d)).length :=
      List.length_pos_iff.2 (h.ne_nil _)
    refine hq.mono (fun c' h => h) ?_ (by omega)
    rw [length_padtake_flatten_succ]
    omega


/-- Ensure a block at the head of `R` and discard it. -/
def dropRound (stop mark : Sym A → Bool) (ins : Sym A) : Code A :=
  .seq (ensureTop .R mark ins) (dropThrough .R stop)

theorem dropRound_sp (h : BlkSpec enc stop mark d ins) (bl : List α) (M : Sym A)
    (hM : mark M = true) (tail : List (Sym A)) (c : MCfg A)
    (hR : c.stk .R = (bl.map enc).flatten ++ M :: tail) :
    Sp A (dropRound stop mark ins) c
      (fun c' => c'.stk = Function.update c.stk .R ((bl.tail.map enc).flatten ++ M :: tail) ∧
        c'.size + (enc (bl.headD d)).length = c.size + (if bl = [] then 1 else 0))
      (4 * (enc (bl.headD d)).length + 14) (c.size + (if bl = [] then 1 else 0)) := by
  cases bl with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, List.nil_append] at hR
    have he := ensureTop_sp .R mark ins c M tail hR
    simp only [hM, ite_true] at he
    obtain ⟨ys, s, hys, hys1, hs1⟩ := h.blk d
    rw [h.hins] at hys
    have hl := congrArg List.length hys
    simp only [List.length_singleton, List.length_append] at hl
    have hy0 : ys = [] := List.length_eq_zero_iff.1 (by omega)
    subst hy0
    have hsi : s = ins := by simpa using hys.symm
    subst hsi
    have key : Sp A (dropRound stop mark s) c
        (fun c' => c'.stk = Function.update c.stk .R (M :: tail) ∧ c'.size + 1 = c.size + 1)
        (6 + (4 * 0 + 7) + 1) (max (c.size + 1) (c.size + 1)) :=
      Sp.seq (T₁ := 6) (T₂ := 4 * 0 + 7) (S₂ := c.size + 1) he (fun c₁ ⟨h1a, h1b⟩ =>
        (dropThrough_sp .R stop [] (by simp) s hs1 (M :: tail) c₁
          (by rw [h1a]; simp)).mono (fun c' ⟨h2a, h2b⟩ => ⟨by
            rw [h2a, h1a]; simp, by simp at h2b; omega⟩) le_rfl (by omega))
    refine key.mono (fun c' ⟨h1, h2⟩ => ⟨?_, ?_⟩) (by simp [h.hins]) (by simp)
    · rw [h1]; simp
    · simpa [h.hins] using h2
  | cons a bl' =>
    obtain ⟨ys, s, hys, hys1, hs1⟩ := h.blk a
    obtain ⟨x, xs, hx⟩ : ∃ x xs, enc a = x :: xs := List.exists_cons_of_ne_nil (h.ne_nil a)
    have hxmark : mark x = false := h.nomark a x (by simp [hx])
    have hR' : c.stk .R = x :: (xs ++ ((bl'.map enc).flatten ++ M :: tail)) := by
      rw [hR]; simp [hx]
    have he := ensureTop_sp .R mark ins c x _ hR'
    simp only [hxmark, Bool.false_eq_true, ite_false, Nat.add_zero] at he
    have hR2 : c.stk .R = ys ++ s :: ((bl'.map enc).flatten ++ M :: tail) := by
      rw [hR]; simp [hys]
    have hupd : Function.update c.stk .R (x :: (xs ++ ((bl'.map enc).flatten ++ M :: tail))) =
        c.stk := by rw [← hR']; exact Function.update_eq_self _ _
    rw [hupd] at he
    have key : Sp A (dropRound stop mark ins) c
        (fun c' => c'.stk = Function.update c.stk .R ((bl'.map enc).flatten ++ M :: tail) ∧
          c'.size + ys.length + 1 = c.size) (6 + (4 * ys.length + 7) + 1)
        (max c.size c.size) :=
      Sp.seq (T₁ := 6) (T₂ := 4 * ys.length + 7) (S₂ := c.size) he (fun c₁ hc₁ => by
        obtain ⟨h1a, h1b⟩ := hc₁
        have hm := dropThrough_sp (.R : Stk A) stop ys hys1 s hs1 _ c₁
          (by rw [h1a]; exact hR2)
        refine hm.mono (fun c' hc' => ?_) le_rfl (by omega)
        obtain ⟨h2a, h2b⟩ := hc'
        refine ⟨?_, by omega⟩
        rw [h2a, h1a])
    refine key.mono (fun c' ⟨h1, h2⟩ => ⟨?_, ?_⟩) ?_ (by simp)
    · simpa using h1
    · simp [hys]; omega
    · simp [hys]; omega

theorem ensureBlk_sp (h : BlkSpec enc stop mark d ins) (bl : List α) (M : Sym A)
    (hM : mark M = true) (tail : List (Sym A)) (c : MCfg A)
    (hR : c.stk .R = (bl.map enc).flatten ++ M :: tail) :
    Sp A (ensureTop .R mark ins) c
      (fun c' => c'.stk = Function.update c.stk .R
          (enc (bl.headD d) ++ ((bl.tail.map enc).flatten ++ M :: tail)) ∧
        c'.size = c.size + (if bl = [] then 1 else 0)) 6 (c.size + (if bl = [] then 1 else 0)) := by
  cases bl with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, List.nil_append] at hR
    have he := ensureTop_sp .R mark ins c M tail hR
    simp only [hM, ite_true] at he
    refine he.mono (fun c' ⟨h1, h2⟩ => ⟨?_, ?_⟩) le_rfl (by simp)
    · rw [h1]; simp [h.hins]
    · simpa using h2
  | cons a bl' =>
    obtain ⟨x, xs, hx⟩ : ∃ x xs, enc a = x :: xs := List.exists_cons_of_ne_nil (h.ne_nil a)
    have hxmark : mark x = false := h.nomark a x (by simp [hx])
    have hR' : c.stk .R = x :: (xs ++ ((bl'.map enc).flatten ++ M :: tail)) := by
      rw [hR]; simp [hx]
    have he := ensureTop_sp .R mark ins c x _ hR'
    simp only [hxmark, Bool.false_eq_true, ite_false, Nat.add_zero] at he
    refine he.mono (fun c' ⟨h1, h2⟩ => ⟨?_, by simpa using h2⟩) le_rfl (by simp)
    rw [h1]
    simp only [List.headD_cons, List.tail_cons, hx, List.cons_append]

end Pos

end Compile

end IntegerFactorization.Model
