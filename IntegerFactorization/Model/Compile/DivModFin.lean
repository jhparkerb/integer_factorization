import IntegerFactorization.Model.Compile.DivModIter

/-!
# Long division: the fix-ups (signs of `Int.ediv`/`Int.emod`) and the case `b = 0`
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

theorem CoreOut.of_fr {rest : List (Sym A)} {z : ℤ} {c c₂ c₃ : MCfg A} {d : ℕ}
    (h : CoreOut rest z c₂ c₃ d) (hfr : Fr c c₂) (hsz : c₂.size ≤ c.size) :
    CoreOut rest z c c₃ d :=
  ⟨h.1, h.2.1, hfr.trans h.2.2.1, by have := h.2.2.2; omega⟩

theorem Fr.of_stk {c c' : MCfg A} (h : c'.stk = c.stk) : Fr c c' := fun k _ => by rw [h]

theorem Fr.of_upd {c c' : MCfg A} {a : Stk A} {l : List (Sym A)} (ha : Wk a = true)
    (h : c'.stk = Function.update c.stk a l) : Fr c c' := fun k hk => by
  rw [h, Function.update_of_ne]
  rintro rfl; simp [ha] at hk

theorem length_bitsL (n : ℕ) : (bitsL A n).length = n.size := by
  simp [bitsL, Nat.size_eq_bits_len]

theorem pres_dropThrough {fl bf} (hf : ¬ fl 0) (hb : ¬ bf 0) (src : Stk A)
    (stop : Sym A → Bool) : Pres fl bf (dropThrough src stop) :=
  ⟨fun r => rsame_setFlag hf r _, fun r x => rsame_setBuf hb r x, fun r => rsame_setFlag hf r _⟩

theorem vsg_mod (fa fb : Bool) (Y R : ℕ) (qs : List Bool) (hR : R < Y) :
    vsg (fa && decide (R ≠ 0)) R + vsg false (if (fa && decide (R ≠ 0)) = true then Y else 0) =
      fixZ .mod fa fb Y (bval qs) R := by
  by_cases h0 : R = 0
  · simp [vsg, fixZ, h0]
  · cases fa <;> simp [vsg, fixZ, h0]
    omega

/-- The fix-up for `mod`. -/
theorem modFinal_sp (rest : List (Sym A)) (base : ℕ) (fa fb : Bool) (Y R : ℕ) (qs : List Bool)
    (hR : R < Y) (c : MCfg A) (h : LS rest base fa fb Y R qs [] c) :
    Sp A modFinal c (fun c' => CoreOut rest (fixZ .mod fa fb Y (bval qs) R) c c'
      (4 * Y.size + 5)) (300 * (qs.length + Y.size + 3))
      (c.size + 6 * (qs.length + Y.size + 3)) := by
  obtain ⟨hE, hW0, hW1, hW2, hW3, hf1, hf2, hsz⟩ := h
  have hW3' : c.stk (.W 3) = [] := by simpa using hW3
  have hys : ∀ x ∈ qs.reverse.map (bitSym A), isEndL x = false := by
    intro x hx; obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx; cases b <;> simp [bitSym, isEndL]
  have hd := dropThrough_sp (.E) isEndL _ hys .endL rfl rest c hE
  have hdp := hd.pres (fl := fun i => i ≠ 0) (bf := fun j => j ≠ 0)
    (pres_dropThrough (by simp) (by simp) _ _)
  have hlR := size_le_of_lt hR
  have hlY := length_bitsL (A := A) Y
  have hlq : (qs.reverse.map (bitSym A)).length = qs.length := by simp
  unfold modFinal
  obtain ⟨fa', hfa'⟩ : ∃ fa', fa' = (fa && decide (R ≠ 0)) := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = if fa' = true then Y else 0 := ⟨_, rfl⟩
  have hlY' : Y'.size ≤ Y.size := by rw [hY']; split_ifs <;> simp
  have hz : vsg fa' R + vsg false Y' = fixZ .mod fa fb Y (bval qs) R := by
    rw [hY', hfa']; exact vsg_mod fa fb Y R qs hR
  refine Sp.seq (T₁ := 4 * (qs.reverse.map (bitSym A)).length + 7)
    (T₂ := 10 + (1 + (4 * Y.size + 9 + (100 * (Y.size + 2) + 1) + 1) + 1) + 1)
    (S₂ := c.size + 4 * Y.size + 6)
    (hdp.mono (fun c' h => h) (T' := 4 * (qs.reverse.map (bitSym A)).length + 7)
      (S' := c.size + 4 * Y.size + 6) le_rfl (by omega))
    (fun c₁ ⟨⟨q1, q2⟩, q3⟩ => ?_) |>.mono (fun c' h => h) (by omega)
    (by simp only [max_le_iff]; omega)
  have hk1 : ∀ k : Stk A, k ≠ .E → c₁.stk k = c.stk k := fun k hk => by
    rw [q1, Function.update_of_ne hk]
  have hc1f1 : c₁.reg.flag 1 = fa := by rw [q3.1 1 (by decide)]; exact hf1
  have hc1f2 : c₁.reg.flag 2 = fb := by rw [q3.1 2 (by decide)]; exact hf2
  have hc1E : c₁.stk .E = rest := by rw [q1]; simp
  have hc1sz : c₁.size + qs.length + 1 = c.size := by
    have := q2; simp only [List.length_map, List.length_reverse] at this; exact this
  refine Sp.seq (T₁ := 10) (T₂ := 1 + (4 * Y.size + 9 + (100 * (Y.size + 2) + 1) + 1) + 1)
    (S₂ := c.size + 4 * Y.size + 6) ((peekNZ_sp (.W 2) 7 c₁).mono (fun c' h => h) (T' := 10)
      (S' := c.size + 4 * Y.size + 6) le_rfl (by omega))
    (fun c₂ ⟨p1, p2, p3, p4⟩ => ?_) |>.mono (fun c' h => h)
    (by omega) (by simp)
  have hf7 : c₂.reg.flag 7 = decide (R ≠ 0) := by
    rw [p2, hk1 _ (by simp), hW2, isSome_head_bitsL]
  have hc2 : ∀ k : Stk A, c₂.stk k = c₁.stk k := fun k => by rw [p1]
  have hc2f1 : c₂.reg.flag 1 = fa := by rw [p3 1 (by decide)]; exact hc1f1
  have hc2f2 : c₂.reg.flag 2 = fb := by rw [p3 2 (by decide)]; exact hc1f2
  have hc2sz : c₂.size = c₁.size := p4
  refine Sp.seq (T₁ := 1) (T₂ := 4 * Y.size + 9 + (100 * (Y.size + 2) + 1) + 1)
    (S₂ := c.size + 4 * Y.size + 6)
    ((Sp.op (fun r : Reg A => (r.setFlag 1 (r.flag 1 && r.flag 7)).setFlag 2 false) c₂).mono
      (fun c' h => h) (T' := 1) (S' := c.size + 4 * Y.size + 6) le_rfl (by omega))
    (fun c₃ hc₃ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
  have hs3 : c₃.stk = c₂.stk := by rw [hc₃]
  have hr3f1 : c₃.reg.flag 1 = fa' := by
    rw [hc₃]; simp [Reg.setFlag, hc2f1, hf7, hfa']
  have hr3f2 : c₃.reg.flag 2 = false := by rw [hc₃]; simp [Reg.setFlag]
  have hsz3 : c₃.size = c₁.size := by rw [size_eq_of_stk hs3, hc2sz]
  have hc3 : ∀ k : Stk A, k ≠ .E → k ≠ .W 1 → c₃.stk k = c.stk k := fun k h1 h2 => by
    rw [hs3, hc2, hk1 k h1]
  have hc3E : c₃.stk .E = rest := by rw [hs3, hc2, hc1E]
  have hc3W1 : c₃.stk (.W 1) = bitsL A Y := by rw [hs3, hc2, hk1 _ (by simp), hW1]
  have hQ4 : Sp A (.ite (fun r => r.flag 1) (.op id) (dropAll (.W 1))) c₃
      (fun c₄ => CoreIn rest R Y' fa' false c₄ ∧ Fr c c₄ ∧ c₄.size ≤ c.size)
      (4 * Y.size + 9) (c.size + 4 * Y.size + 6) := by
    refine (Sp.ite (T := 4 * Y.size + 8) (S := c.size + 4 * Y.size + 6) (fun ht => ?_)
      (fun hf => ?_)).mono (fun c' h => h) le_rfl le_rfl
    · have hfa : fa' = true := by rw [← hr3f1]; exact ht
      have hY'Y : Y' = Y := by rw [hY', ite_eq_left hfa]
      refine (Sp.op id c₃).mono (fun c₄ hc₄ => ?_) (by omega) (by omega)
      rw [hc₄]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · exact hc3E
      · rw [hc3 _ (by simp) (by simp)]; exact hW0
      · show c₃.stk (.W 1) = _; rw [hc3W1, hY'Y]
      · show c₃.stk (.W 2) = _; rw [hc3 _ (by simp) (by simp)]; exact hW2
      · show c₃.stk (.W 3) = _; rw [hc3 _ (by simp) (by simp)]; exact hW3'
      · exact hr3f1
      · exact hr3f2
      · intro k hk; show c₃.stk k = _
        rw [hc3 k (fun e => by subst e; simp [Wk] at hk) (fun e => by subst e; simp [Wk] at hk)]
      · show c₃.size ≤ _; omega
    · have hfa : fa' = false := by rw [← hr3f1]; simpa using hf
      have hY'Y : Y' = 0 := by rw [hY', ite_eq_right (by simp [hfa])]
      have hdr := dropAll_sp (.W 1) (bitsL A Y) c₃ hc3W1
      refine (hdr.pres (fl := fun i => i ≠ 0) (bf := fun j => j ≠ 0)
        (pres_dropAll (by simp) (by simp) _)).mono (fun c₄ ⟨⟨u1, u2⟩, u3⟩ => ?_)
        (by omega) (by omega)
      have hk4 : ∀ k : Stk A, k ≠ .W 1 → c₄.stk k = c₃.stk k := fun k hk => by
        rw [u1, Function.update_of_ne hk]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [hk4 _ (by simp)]; exact hc3E
      · rw [hk4 _ (by simp), hc3 _ (by simp) (by simp)]; exact hW0
      · rw [u1, Function.update_self, hY'Y, bitsL_zero]
      · rw [hk4 _ (by simp), hc3 _ (by simp) (by simp)]; exact hW2
      · rw [hk4 _ (by simp), hc3 _ (by simp) (by simp)]; exact hW3'
      · rw [u3.1 1 (by decide)]; exact hr3f1
      · rw [u3.1 2 (by decide)]; exact hr3f2
      · intro k hk
        rw [hk4 k (fun e => by subst e; simp [Wk] at hk),
          hc3 k (fun e => by subst e; simp [Wk] at hk) (fun e => by subst e; simp [Wk] at hk)]
      · have := length_bitsL (A := A) Y
        omega
  refine Sp.seq (T₁ := 4 * Y.size + 9) (T₂ := 100 * (Y.size + 2) + 1)
    (S₂ := c.size + 4 * Y.size + 6) hQ4 (fun c₄ ⟨hI4, hfr4, hs4⟩ => ?_) |>.mono
    (fun c' h => h) (by omega) (by simp)
  have hX : fa' = true → R ≠ 0 := by rw [hfa']; simp
  have hmax : max R.size Y'.size ≤ Y.size := max_le hlR hlY'
  refine (addCore_sp rest R Y' fa' false hX c₄ hI4).mono (fun c₅ ho => ?_)
    (by omega) (by omega)
  rw [hz] at ho
  exact (ho.of_fr hfr4 hs4).mono (by omega)

/-- The case `b = 0`. -/
theorem zero_sp (op : BinOp) (hop : op = .div ∨ op = .mod) (rest : List (Sym A)) (fa : Bool)
    (X : ℕ) (hX : fa = true → X ≠ 0) (c : MCfg A) (hI : CoreIn rest X 0 fa false c) :
    Sp A (zeroCode op) c (fun c' => CoreOut rest (zeroZ op fa X) c c' (4 * X.size + 5))
      (200 * (X.size + 2)) (c.size + 4 * X.size + 6) := by
  rcases hop with rfl | rfl
  · unfold zeroCode
    obtain ⟨hE, hW0, hW1, hW2, hW3, hf1, hf2⟩ := hI
    have hd := dropAll_sp (.W 2) (bitsL A X) c hW2
    have hl := length_bitsL (A := A) X
    refine Sp.seq (T₁ := 4 * X.size + 8) (T₂ := 1 + (100 * 2 + 1) + 1) (S₂ := c.size + 6)
      (hd.mono (fun c' h => h) (by omega) le_rfl) (fun c₁ ⟨q1, q2⟩ => ?_) |>.mono
      (fun c' h => h) (by omega) (by simp)
    have hk : ∀ k : Stk A, k ≠ .W 2 → c₁.stk k = c.stk k := fun k hk => by
      rw [q1, Function.update_of_ne hk]
    refine Sp.seqB (T₁ := 1) (T₂ := 100 * 2 + 1) (e₁ := 0) (d := 0) (e := 6) (E := 6)
      (opStage (fun r => (r.setFlag 1 false).setFlag 2 false) c₁) (by omega)
      (fun c' ⟨a, b, d⟩ => by omega) (fun c₂ ⟨a, b, d⟩ => ?_) (by omega) (by omega)
      |>.mono (fun c' h => h) (by omega) (by omega)
    have := addCore_sp rest 0 0 false false (by simp) c₂ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine this.mono (fun c₃ ho => ?_) (by simp [Nat.size_zero]) (by simp [Nat.size_zero])
      have ho' := CoreOut.of_fr (c := c) ho (Fr.of_upd (a := .W 2) (by simp [Wk]) q1 |>.trans
        (Fr.of_stk a)) (by omega)
      have hz : vsg false 0 + vsg false 0 = zeroZ .div fa X := by simp [vsg, zeroZ]
      rw [hz] at ho'
      exact ho'.mono (by simp)
    · rw [a, hk _ (by simp)]; exact hE
    · rw [a, hk _ (by simp)]; exact hW0
    · rw [a, hk _ (by simp)]; exact hW1
    · rw [a, q1]; simp [bitsL_zero]
    · rw [a, hk _ (by simp)]; exact hW3
    · rw [b]; simp [Reg.setFlag]
    · rw [b]; simp [Reg.setFlag]
  · unfold zeroCode
    have := addCore_sp rest X 0 fa false hX c hI
    refine this.mono (fun c' ho => ?_) (by simp [Nat.size_zero])
      (by simp [Nat.size_zero])
    have hz : vsg fa X + vsg false 0 = zeroZ .mod fa X := by simp [vsg, zeroZ]
    rw [hz] at ho
    exact ho.mono (by simp)

end Compile

end IntegerFactorization.Model
