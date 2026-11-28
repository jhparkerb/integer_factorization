import IntegerFactorization.Model.Compile.DivModLoop

/-!
# Long division: the loop of rounds
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-- The rounds that remain after a round has been done: shift in the next bit, round again. -/
def loopF (Y R : ℕ) : List Bool → ℕ × List Bool
  | [] => (R, [])
  | a :: as => divRounds Y (2 * R + a.toNat) as

theorem divRounds_eq (Y R : ℕ) (as : List Bool) :
    divRounds Y R as = ((loopF Y (divStep Y R).1 as).1,
      (divStep Y R).2 :: (loopF Y (divStep Y R).1 as).2) := by
  cases as <;> rfl

theorem size_le_size_of_lt {R Y : ℕ} (h : R < Y) : R.size ≤ Y.size := Nat.size_le_size h.le

theorem size_le_of_lt_two_mul {R Y : ℕ} (h : R < 2 * Y) : R.size ≤ Y.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self Y
  omega

/-- The `while` loop of the rounds (induction on the remaining dividend bits). -/
theorem whileLoop_sp (rest : List (Sym A)) (base : ℕ) (fa fb : Bool) (Y : ℕ) :
    ∀ (as : List Bool) (qs : List Bool) (R : ℕ) (c : MCfg A), R < Y →
    LS rest base fa fb Y R qs as c → c.reg.flag 0 = decide (as ≠ []) →
    Sp A (.while (fun r => r.flag 0) loopBody) c
      (fun c' => LS rest base fa fb Y (loopF Y R as).1 (qs ++ (loopF Y R as).2) [] c' ∧
        Fr c c')
      (200 * (as.length * (Y.size + 3)) + 1)
      (base + (qs.length + as.length) + 6 * (Y.size + 4)) := by
  intro as
  induction as with
  | nil =>
    intro qs R c hR h hf
    have hsz := h.2.2.2.2.2.2.2
    have := size_le_size_of_lt hR
    refine (Sp.whileF (cnd := fun r => r.flag 0) (body := loopBody) (c := c)
      (by simpa using hf)).mono (fun c' hc' => ?_) (by omega) (by simp at hsz ⊢; omega)
    rw [hc']
    exact ⟨by simpa [loopF] using h, Fr.refl c⟩
  | cons a as ih =>
    intro qs R c hR h hf
    have hsz := h.2.2.2.2.2.2.2
    have hlenR := size_le_size_of_lt hR
    have hR2 : 2 * R + a.toNat < 2 * Y := by cases a <;> simp <;> omega
    have hlenR2 := size_le_of_lt_two_mul hR2
    have hlt3 := divStep_lt Y (2 * R + a.toNat) hR2
    have hl3 := size_le_size_of_lt hlt3
    have hla : (a :: as).length = as.length + 1 := rfl
    obtain ⟨b, hb⟩ : ∃ b, b = (divStep Y (2 * R + a.toNat)).2 := ⟨_, rfl⟩
    obtain ⟨R3, hR3⟩ : ∃ R3, R3 = (divStep Y (2 * R + a.toNat)).1 := ⟨_, rfl⟩
    rw [← hR3] at hlt3 hl3
    have hbody : Sp A loopBody c (fun c₄ => LS rest base fa fb Y R3 (qs ++ [b]) as c₄ ∧
        Fr c c₄ ∧ c₄.reg.flag 0 = decide (as ≠ []))
        (150 * (Y.size + 3) + 24)
        (base + (qs.length + (a :: as).length) + 6 * (Y.size + 4)) := by
      unfold loopBody
      refine Sp.seq (T₁ := 12) (T₂ := 150 * (Y.size + 3) + 11)
        (S₂ := base + (qs.length + (a :: as).length) + 6 * (Y.size + 4))
        (shift_sp rest base fa fb Y R qs a as c h) (fun c₂ ⟨h₂, hf₂⟩ => ?_) |>.mono
        (fun c' h => h) (by omega) (by omega)
      have hsz2 := h₂.2.2.2.2.2.2.2
      have hm : max (2 * R + a.toNat).size Y.size ≤ Y.size + 1 := max_le hlenR2 (by omega)
      have hrd := round_sp rest base fa fb Y (2 * R + a.toNat) qs as c₂ h₂
      rw [← hR3, ← hb] at hrd
      refine Sp.seq (T₁ := 150 * (Y.size + 3)) (T₂ := 10)
        (S₂ := base + (qs.length + (a :: as).length) + 6 * (Y.size + 4))
        (hrd.mono (fun c' h => h) (T' := 150 * (Y.size + 3))
          (S' := base + (qs.length + (a :: as).length) + 6 * (Y.size + 4)) (by omega) (by omega))
        (fun c₃ ⟨h₃, hf₃⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
      have hsz3 := h₃.2.2.2.2.2.2.2
      refine (peekNZ_sp (.W 3) 0 c₃).mono (fun c₄ ⟨p1, p2, p3, p4⟩ => ?_) (by omega)
        (by simp only [List.length_append, List.length_singleton] at hsz3; omega)
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hf₂.trans (hf₃.trans ?_), ?_⟩
      · rw [p1]; exact h₃.1
      · rw [p1]; exact h₃.2.1
      · rw [p1]; exact h₃.2.2.1
      · rw [p1]; exact h₃.2.2.2.1
      · rw [p1]; exact h₃.2.2.2.2.1
      · rw [p3 1 (by decide)]; exact h₃.2.2.2.2.2.1
      · rw [p3 2 (by decide)]; exact h₃.2.2.2.2.2.2.1
      · rw [p4]; exact h₃.2.2.2.2.2.2.2
      · intro k _; rw [p1]
      · rw [p2, h₃.2.2.2.2.1]; cases as <;> simp
    have e : (as.length + 1) * (Y.size + 3) = as.length * (Y.size + 3) + (Y.size + 3) := by ring
    refine Sp.whileT (cnd := fun r => r.flag 0) (T₁ := 150 * (Y.size + 3) + 24)
      (T₂ := 200 * (as.length * (Y.size + 3)) + 1)
      (S₁ := base + (qs.length + (a :: as).length) + 6 * (Y.size + 4))
      (S₂ := base + ((qs ++ [b]).length + as.length) + 6 * (Y.size + 4))
      (by simpa using hf) hbody (fun c₄ ⟨hl, hfr, hfl0⟩ => ?_) |>.mono (fun c' h => h)
      (by rw [List.length_cons, e]; omega)
      (by simp only [max_le_iff, List.length_append, List.length_singleton]; omega)
    have := ih (qs ++ [b]) R3 c₄ hlt3 hl hfl0
    refine this.mono (fun c₅ ⟨q1, q2⟩ => ⟨?_, hfr.trans q2⟩) le_rfl le_rfl
    have e2 : loopF Y R (a :: as) = ((loopF Y R3 as).1, b :: (loopF Y R3 as).2) := by
      subst hb hR3; exact divRounds_eq Y (2 * R + a.toNat) as
    rw [e2]
    simpa using q1

/-- All rounds (induction on the remaining dividend bits). -/
theorem loop_sp (rest : List (Sym A)) (base : ℕ) (fa fb : Bool) (Y : ℕ) (qs : List Bool)
    (as : List Bool) (R : ℕ) (c : MCfg A) (hR : R < 2 * Y)
    (h : LS rest base fa fb Y R qs as c) :
    Sp A loopCode c (fun c' => LS rest base fa fb Y (divRounds Y R as).1
        (qs ++ (divRounds Y R as).2) [] c' ∧ Fr c c')
      (200 * ((as.length + 1) * (Y.size + 3)) + 20) (c.size + 6 * (Y.size + 4)) := by
  have hsz := h.2.2.2.2.2.2.2
  have hY : 0 < Y := by omega
  have hYs : 0 < Y.size := Nat.size_pos.2 hY
  have hlenR := size_le_of_lt_two_mul hR
  have hlt := divStep_lt Y R hR
  have hl1 := size_le_size_of_lt hlt
  obtain ⟨b, hb⟩ : ∃ b, b = (divStep Y R).2 := ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ R1, R1 = (divStep Y R).1 := ⟨_, rfl⟩
  rw [← hR1] at hlt hl1
  have hrd := round_sp rest base fa fb Y R qs as c h
  rw [← hR1, ← hb] at hrd
  have e : (as.length + 1) * (Y.size + 3) = as.length * (Y.size + 3) + (Y.size + 3) := by ring
  have hm : max R.size Y.size ≤ Y.size + 1 := max_le hlenR (by omega)
  unfold loopCode
  refine Sp.seq (T₁ := 150 * (Y.size + 3)) (T₂ := 10 + (200 * (as.length * (Y.size + 3)) + 1) + 1)
    (S₂ := c.size + 6 * (Y.size + 4))
    (hrd.mono (fun c' h => h) (T' := 150 * (Y.size + 3)) (S' := c.size + 6 * (Y.size + 4))
      (by omega) (by omega)) (fun c₁ ⟨h₁, hf₁⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
  have hsz1 := h₁.2.2.2.2.2.2.2
  simp only [List.length_append, List.length_singleton] at hsz1
  refine Sp.seq (T₁ := 10) (T₂ := 200 * (as.length * (Y.size + 3)) + 1)
    (S₂ := c.size + 6 * (Y.size + 4))
    ((peekNZ_sp (.W 3) 0 c₁).mono (fun c' h => h) (T' := 10) (S' := c.size + 6 * (Y.size + 4))
      le_rfl (by omega))
    (fun c₂ ⟨p1, p2, p3, p4⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
  have hl2 : LS rest base fa fb Y R1 (qs ++ [b]) as c₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [p1]; exact h₁.1
    · rw [p1]; exact h₁.2.1
    · rw [p1]; exact h₁.2.2.1
    · rw [p1]; exact h₁.2.2.2.1
    · rw [p1]; exact h₁.2.2.2.2.1
    · rw [p3 1 (by decide)]; exact h₁.2.2.2.2.2.1
    · rw [p3 2 (by decide)]; exact h₁.2.2.2.2.2.2.1
    · rw [p4]; exact h₁.2.2.2.2.2.2.2
  have hf0 : c₂.reg.flag 0 = decide (as ≠ []) := by
    rw [p2, h₁.2.2.2.2.1]; cases as <;> simp
  have hf12 : Fr c₁ c₂ := fun k _ => by rw [p1]
  have hwh := whileLoop_sp rest base fa fb Y as (qs ++ [b]) R1 c₂ hlt hl2 hf0
  refine hwh.mono (fun c₅ ⟨q1, q2⟩ => ⟨?_, hf₁.trans (hf12.trans q2)⟩)
    le_rfl (by simp only [List.length_append, List.length_singleton]; omega)
  have e2 : divRounds Y R as = ((loopF Y R1 as).1, b :: (loopF Y R1 as).2) := by
    subst hb hR1; exact divRounds_eq Y R as
  rw [e2]
  simpa using q1

end Compile

end IntegerFactorization.Model
