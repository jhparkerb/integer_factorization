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

end Compile

end IntegerFactorization.Model
