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

theorem bitsL_one : bitsL A 1 = [bitSym A true] := by
  rw [bitsL_cons 1 (by norm_num)]; simp [bitsL_zero]

theorem pres_moveUntil {fl bf} (hf : ¬ fl 0) (hb : ¬ bf 0) (src dst : Stk A)
    (stop : Sym A → Bool) : Pres fl bf (moveUntil src dst stop) :=
  ⟨fun r => rsame_setFlag hf r _, fun r x => rsame_setBuf hb r x, ⟨trivial, fun r =>
    rsame_setFlag hf r _⟩, trivial⟩

/-- `addCore` on two magnitudes of the same sign. -/
theorem addCore_same_sp (rest : List (Sym A)) (X Y : ℕ) (fa : Bool)
    (hfa : fa = true → X + Y ≠ 0) (c : MCfg A) (hI : CoreIn rest X Y fa fa c) :
    Sp A addCore c (fun c' => CoreOut rest (vsg fa X + vsg fa Y) c c'
      (2 * (max X.size Y.size + 2) + 1))
      (1 + (1 + (12 * (max X.size Y.size + 2) + 3 + (1 + (5 * (X + Y).size + 10) + 1) + 1) + 1))
      (c.size + 2 * (max X.size Y.size + 2) + 1) := by
  unfold addCore
  exact (Sp.ite (fun _ => addSame_sp rest X Y fa hfa c hI) (fun hf => by
    exfalso; have := hI.2.2.2.2.2.1; have h2 := hI.2.2.2.2.2.2; simp [this, h2] at hf)).mono
    (fun c' h => h) (by omega) le_rfl

theorem CoreOut.of_fr' {rest : List (Sym A)} {z : ℤ} {c c₂ c₃ : MCfg A} {d m : ℕ}
    (h : CoreOut rest z c₂ c₃ d) (hfr : Fr c c₂) (hsz : c₂.size ≤ c.size + m) :
    CoreOut rest z c c₃ (d + m) :=
  ⟨h.1, h.2.1, hfr.trans h.2.2.1, by have := h.2.2.2; omega⟩

theorem vsg_div (fa fb : Bool) (Y q r : ℕ) :
    vsg (xor fa fb && (decide (q ≠ 0) || (fa && decide (r ≠ 0)))) q +
      vsg (xor fa fb && (decide (q ≠ 0) || (fa && decide (r ≠ 0))))
        (if (fa && decide (r ≠ 0)) = true then 1 else 0) = fixZ .div fa fb Y q r := by
  cases fa <;> cases fb <;> by_cases hq : q = 0 <;> by_cases hr : r = 0 <;>
    simp [vsg, fixZ, hq, hr]; omega

/-- The state before `divTail`: the quotient on `W 0` (most significant bit on top), the rest
empty, flag `6` = quotient nonzero, flag `7` = remainder nonzero. -/
def DP (rest : List (Sym A)) (fa fb : Bool) (q R : ℕ) (c : MCfg A) : Prop :=
  c.stk .E = rest ∧ c.stk (.W 0) = (bitsL A q).reverse ∧ c.stk (.W 1) = [] ∧
    c.stk (.W 2) = [] ∧ c.stk (.W 3) = [] ∧ c.reg.flag 1 = fa ∧ c.reg.flag 2 = fb ∧
    c.reg.flag 6 = decide (q ≠ 0) ∧ c.reg.flag 7 = decide (R ≠ 0)

/-- The last part of the fix-up for `div`. -/
theorem divTail_sp (rest : List (Sym A)) (fa fb : Bool) (Y q R : ℕ) (c : MCfg A)
    (h : DP rest fa fb q R c) :
    Sp A divTail c (fun c' => CoreOut rest (fixZ .div fa fb Y q R) c c' (2 * q.size + 8))
      (60 * (q.size + 3)) (c.size + 2 * q.size + 8) := by
  obtain ⟨hE, hW0, hW1, hW2, hW3, hf1, hf2, hf6, hf7⟩ := h
  obtain ⟨fa', hfa'⟩ : ∃ fa', fa' = (fa && decide (R ≠ 0)) := ⟨_, rfl⟩
  obtain ⟨inc, hinc⟩ : ∃ inc : ℕ, inc = if fa' = true then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨fl, hfl⟩ : ∃ fl, fl = (xor fa fb && (decide (q ≠ 0) || fa')) := ⟨_, rfl⟩
  have hincs : inc.size ≤ 1 := by
    rw [Nat.size_le, hinc]; split_ifs <;> simp
  have hqs := length_bitsL (A := A) q
  have hincl : (bitsL A inc).length = inc.size := length_bitsL inc
  have hsum := size_add_le q inc
  have hz : vsg fl q + vsg fl inc = fixZ .div fa fb Y q R := by
    rw [← vsg_div fa fb Y q R, hfl, hinc, hfa']
  unfold divTail
  -- the `ite`
  have hite : Sp A (.ite (fun r => r.flag 1 && r.flag 7) (.push (.W 1) fun _ => bitSym A true)
      (.op id)) c (fun c₈ => c₈.stk .E = rest ∧ c₈.stk (.W 0) = (bitsL A q).reverse ∧
        c₈.stk (.W 1) = bitsL A inc ∧ c₈.stk (.W 2) = [] ∧ c₈.stk (.W 3) = [] ∧
        c₈.reg = c.reg ∧ c₈.size ≤ c.size + 1 ∧ Fr c c₈) 2 (c.size + 1) := by
    refine (Sp.ite (T := 1) (S := c.size + 1) (fun ht => ?_) (fun hf => ?_)).mono
      (fun c' h => h) le_rfl le_rfl
    · have hfa : fa' = true := by
        rw [hfa']; simpa [hf1, hf7] using ht
      have hi : inc = 1 := by rw [hinc, ite_eq_left hfa]
      refine (Sp.push (.W 1) (fun _ => bitSym A true) c).mono (fun c₈ hc₈ => ?_) le_rfl le_rfl
      rw [hc₈]
      refine ⟨hE, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
      · simp [hW0]
      · simp [hW1, hi, bitsL_one]
      · simp [hW2]
      · simp [hW3]
      · have := size_push c c.reg (.W 1) (bitSym A true); omega
      · exact Fr.of_upd (a := .W 1) (by simp [Wk]) rfl
    · have hfa : fa' = false := by
        rw [hfa']; simpa [hf1, hf7] using hf
      have hi : inc = 0 := by rw [hinc, ite_eq_right (by simp [hfa])]
      refine (Sp.op id c).mono (fun c₈ hc₈ => ?_) le_rfl (by omega)
      rw [hc₈]
      refine ⟨hE, hW0, ?_, hW2, hW3, rfl, ?_, Fr.refl c⟩
      · show c.stk (.W 1) = _; rw [hW1, hi, bitsL_zero]
      · show c.size ≤ c.size + 1; omega
  have hmax : max q.size inc.size ≤ q.size + 1 := max_le (by omega) (by omega)
  refine Sp.seq (T₁ := 2) (T₂ := 5 * q.size + 8 + (1 + (17 * q.size + 65) + 1) + 1)
    (S₂ := c.size + 2 * q.size + 8)
    (hite.mono (fun c' h => h) (T' := 2) (S' := c.size + 2 * q.size + 8) le_rfl (by omega))
    (fun c₈ ⟨e1, e2, e3, e4, e5, e6, e7, hfr8⟩ => ?_) |>.mono (fun c' h => h) (by omega)
    (by simp)
  have hne : (Stk.W 0 : Stk A) ≠ .W 2 := by simp
  have hm := moveAll_sp (.W 0) (.W 2) hne ((bitsL A q).reverse) c₈ e2
  have hm' := hm.pres (fl := fun i => i ≠ 0) (bf := fun j => j ≠ 0)
    (pres_moveAll (by simp) (by simp) _ _)
  simp only [List.length_reverse, hqs] at hm'
  refine Sp.seq (T₁ := 5 * q.size + 8) (T₂ := 1 + (17 * q.size + 65) + 1)
    (S₂ := c.size + 2 * q.size + 8)
    (hm'.mono (fun c' h => h) (T' := 5 * q.size + 8) (S' := c.size + 2 * q.size + 8) le_rfl
      (by omega))
    (fun c₉ ⟨⟨r1, r2⟩, r3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
  obtain ⟨t1, t2, t3⟩ := pt_of_upd2 hne r1
  have hfr9 : Fr c c₉ := hfr8.trans (fr_of_update r1 (by simp [Wk]) (by simp [Wk]))
  have hc9f : ∀ i : Fin 8, i ≠ 0 → c₉.reg.flag i = c.reg.flag i := fun i hi => by
    rw [r3.1 i hi, e6]
  refine Sp.seqB (T₁ := 1) (T₂ := 17 * q.size + 65) (e₁ := 0) (d := 0)
    (e := 2 * q.size + 7) (E := 2 * q.size + 7)
    (opStage (fun r : Reg A => (r.setFlag 1 (xor (r.flag 1) (r.flag 2) &&
          (r.flag 6 || (r.flag 1 && r.flag 7)))).setFlag 2
          (xor (r.flag 1) (r.flag 2) && (r.flag 6 || (r.flag 1 && r.flag 7)))) c₉)
    (by omega) (fun c' ⟨a, b, d⟩ => by omega) (fun c₁₀ ⟨a, b, d⟩ => ?_) (by omega) (by omega)
    |>.mono (fun c' h => h) (by omega) (by omega)
  have hfl' : fl = true → q + inc ≠ 0 := by
    intro h
    have h2 : (decide (q ≠ 0) || fa') = true := by
      rw [hfl] at h; exact (Bool.and_eq_true_iff.1 h).2
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
    rcases h2 with h2 | h2
    · omega
    · have : inc = 1 := by rw [hinc, ite_eq_left h2]
      omega
  have hf10 : c₁₀.reg.flag 1 = fl ∧ c₁₀.reg.flag 2 = fl := by
    rw [b]
    simp only [Reg.setFlag, Function.update_self]
    rw [Function.update_of_ne (by decide), Function.update_self]
    rw [hc9f 1 (by decide), hc9f 2 (by decide), hc9f 6 (by decide), hc9f 7 (by decide), hf1,
      hf2, hf6, hf7, hfl, hfa']
    exact ⟨rfl, rfl⟩
  have hI10 : CoreIn rest q inc fl fl c₁₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hf10.1, hf10.2⟩
    · rw [a, t3 _ (by simp) (by simp)]; exact e1
    · rw [a, t1]
    · rw [a, t3 _ (by simp) (by simp), e3]
    · rw [a, t2]; simp [e4]
    · rw [a, t3 _ (by simp) (by simp)]; exact e5
  have hfr10 : Fr c c₁₀ := hfr9.trans (Fr.of_stk a)
  refine (addCore_same_sp rest q inc fl hfl' c₁₀ hI10).mono (fun c' ho => ?_)
    (by omega) (by omega)
  rw [hz] at ho
  have := ho.of_fr' (m := 1) hfr10 (by omega)
  exact this.mono (by omega)

theorem head_rev_isSome (q : ℕ) : (bitsL A q).reverse.head?.isSome = decide (q ≠ 0) := by
  by_cases h : q = 0
  · simp [h, bitsL_zero]
  · have : (bitsL A q).reverse ≠ [] := by
      rw [Ne, List.reverse_eq_nil_iff, bitsL_cons _ h]; simp
    cases hh : (bitsL A q).reverse with
    | nil => exact absurd hh this
    | cons x l => simp [h]

/-- The fix-up for `div`. -/
theorem divFinal_sp (rest : List (Sym A)) (base : ℕ) (fa fb : Bool) (Y R : ℕ) (qs : List Bool)
    (hR : R < Y) (c : MCfg A) (h : LS rest base fa fb Y R qs [] c) :
    Sp A divFinal c (fun c' => CoreOut rest (fixZ .div fa fb Y (bval qs) R) c c'
      (2 * qs.length + 8)) (300 * (qs.length + Y.size + 3))
      (c.size + 6 * (qs.length + Y.size + 3)) := by
  obtain ⟨hE, hW0, hW1, hW2, hW3, hf1, hf2, hsz⟩ := h
  have hW3' : c.stk (.W 3) = [] := by simpa using hW3
  have hys : ∀ x ∈ qs.reverse.map (bitSym A), isEndL x = false := by
    intro x hx; obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx; cases b <;> simp [bitSym, isEndL]
  have hq0 : (bval qs).size ≤ qs.length := by
    rw [Nat.size_le]; exact bval_lt qs
  have hlR := size_le_of_lt hR
  have hlY := length_bitsL (A := A) Y
  have hlR' := length_bitsL (A := A) R
  have hmv := moveUntil_sp (.E) (.W 0) (by simp) isEndL _ hys .endL rfl rest c hE
  have hmvp := hmv.pres (fl := fun i => i ≠ 0) (bf := fun j => j ≠ 0)
    (pres_moveUntil (by simp) (by simp) _ _ _)
  simp only [List.length_map, List.length_reverse] at hmvp
  unfold divFinal
  refine Sp.seq (T₁ := 5 * qs.length + 10) (T₂ := 1 + (5 * qs.length + 12 + (1 + (10 +
    (4 * R.size + 8 + (4 * Y.size + 8 + 60 * ((bval qs).size + 3) + 1) + 1) + 1) + 1) + 1) + 1)
    (S₂ := c.size + 6 * (qs.length + Y.size + 3))
    (hmvp.mono (fun c' h => h) (T' := 5 * qs.length + 10)
      (S' := c.size + 6 * (qs.length + Y.size + 3)) le_rfl (by omega))
    (fun c₁ ⟨⟨q1, q2⟩, q3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
  have c1E : c₁.stk .E = .endL :: rest := by
    rw [q1, Function.update_of_ne (by simp), Function.update_self]
  have c1W0 : c₁.stk (.W 0) = qs.map (bitSym A) := by
    rw [q1, Function.update_self, hW0]; simp [List.map_reverse]
  have c1k : ∀ k : Stk A, k ≠ .E → k ≠ .W 0 → c₁.stk k = c.stk k := fun k h1 h2 => by
    rw [q1, Function.update_of_ne h2, Function.update_of_ne h1]
  have c1f : ∀ i : Fin 8, i ≠ 0 → c₁.reg.flag i = c.reg.flag i := fun i hi => q3.1 i hi
  have hfr1 : Fr c c₁ := fr_of_update q1 (by simp [Wk]) (by simp [Wk])
  refine Sp.seq (T₁ := 1) (T₂ := 5 * qs.length + 12 + (1 + (10 +
    (4 * R.size + 8 + (4 * Y.size + 8 + 60 * ((bval qs).size + 3) + 1) + 1) + 1) + 1) + 1)
    (S₂ := c.size + 6 * (qs.length + Y.size + 3))
    ((Sp.pop .E (fun r _ => r) c₁).mono (fun c' h => h) (T' := 1)
      (S' := c.size + 6 * (qs.length + Y.size + 3)) le_rfl (by omega))
    (fun c₂ hc₂ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
  have c2s : c₂.stk = Function.update c₁.stk .E rest := by rw [hc₂]; simp [c1E]
  have c2r : c₂.reg = c₁.reg := by rw [hc₂]
  have c2sz : c₂.size + 1 = c₁.size := by
    have := size_pop c₁ c₁.reg .E .endL rest c1E
    rw [hc₂]; simpa [c1E] using this
  have c2W0 : c₂.stk (.W 0) = List.replicate ((qs.length - (bval qs).size)) .b0 ++
      (bitsL A (bval qs)).reverse := by
    rw [c2s, Function.update_of_ne (by simp), c1W0]; exact map_bitSym_eq qs
  have hst := stripCode_sp (.W 0) 7 (by decide) (bitsL A (bval qs)).reverse
    (isB0_rev _) _ c₂ c2W0
  refine Sp.seq (T₁ := 5 * qs.length + 12) (T₂ := 1 + (10 +
    (4 * R.size + 8 + (4 * Y.size + 8 + 60 * ((bval qs).size + 3) + 1) + 1) + 1) + 1)
    (S₂ := c.size + 6 * (qs.length + Y.size + 3))
    (hst.mono (fun c' h => h) (T' := 5 * qs.length + 12)
      (S' := c.size + 6 * (qs.length + Y.size + 3)) (by omega) (by omega))
    (fun c₃ ⟨u1, u2, u3, u4⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
  have c3W0 : c₃.stk (.W 0) = (bitsL A (bval qs)).reverse := by rw [u1, Function.update_self]
  have c3k : ∀ k : Stk A, k ≠ .W 0 → c₃.stk k = c₂.stk k := fun k hk => by
    rw [u1, Function.update_of_ne hk]
  have c3f7 : c₃.reg.flag 7 = decide (bval qs ≠ 0) := by rw [u2, head_rev_isSome]
  have c3f : ∀ i : Fin 8, i ≠ 0 → i ≠ 7 → c₃.reg.flag i = c₁.reg.flag i := fun i h0 h7 => by
    rw [u3.1 i ⟨h0, h7⟩, c2r]
  have hfr3 : Fr c c₃ := hfr1.trans ((Fr.of_upd (a := .E) (by simp [Wk]) c2s).trans
    (Fr.of_upd (a := .W 0) (by simp [Wk]) u1))
  refine Sp.seq (T₁ := 1) (T₂ := 10 +
    (4 * R.size + 8 + (4 * Y.size + 8 + 60 * ((bval qs).size + 3) + 1) + 1) + 1)
    (S₂ := c.size + 6 * (qs.length + Y.size + 3))
    ((opStage (fun r : Reg A => r.setFlag 6 (r.flag 7)) c₃).mono (fun c' h => h) (T' := 1)
      (S' := c.size + 6 * (qs.length + Y.size + 3)) le_rfl (by omega))
    (fun c₄ ⟨a4, b4, d4⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
  have c4f6 : c₄.reg.flag 6 = decide (bval qs ≠ 0) := by
    rw [b4]; simp [Reg.setFlag, c3f7]
  have c4f : ∀ i : Fin 8, i ≠ 0 → i ≠ 6 → i ≠ 7 → c₄.reg.flag i = c₁.reg.flag i :=
    fun i h0 h6 h7 => by
      rw [b4]; simp [Reg.setFlag, Function.update_of_ne h6]; exact c3f i h0 h7
  have c4k : ∀ k : Stk A, c₄.stk k = c₃.stk k := fun k => by rw [a4]
  have c4W2 : c₄.stk (.W 2) = bitsL A R := by
    rw [c4k, c3k _ (by simp), c2s, Function.update_of_ne (by simp), c1k _ (by simp) (by simp)]
    exact hW2
  refine Sp.seq (T₁ := 10) (T₂ := 4 * R.size + 8 + (4 * Y.size + 8 +
    60 * ((bval qs).size + 3) + 1) + 1) (S₂ := c.size + 6 * (qs.length + Y.size + 3))
    ((peekNZ_sp (.W 2) 7 c₄).mono (fun c' h => h) (T' := 10)
      (S' := c.size + 6 * (qs.length + Y.size + 3)) le_rfl (by omega))
    (fun c₅ ⟨p1, p2, p3, p4⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
  have c5f7 : c₅.reg.flag 7 = decide (R ≠ 0) := by
    rw [p2, c4W2, isSome_head_bitsL]
  have c5f : ∀ i : Fin 8, i ≠ 0 → i ≠ 6 → i ≠ 7 → c₅.reg.flag i = c₁.reg.flag i :=
    fun i h0 h6 h7 => by rw [p3 i h7]; exact c4f i h0 h6 h7
  have c5f6 : c₅.reg.flag 6 = decide (bval qs ≠ 0) := by rw [p3 6 (by decide)]; exact c4f6
  have c5k : ∀ k : Stk A, c₅.stk k = c₃.stk k := fun k => by rw [p1, c4k]
  have hd6 := dropAll_sp (.W 2) (bitsL A R) c₅ (by rw [c5k, c3k _ (by simp), c2s,
    Function.update_of_ne (by simp), c1k _ (by simp) (by simp)]; exact hW2)
  have hd6p := hd6.pres (fl := fun i => i ≠ 0) (bf := fun j => j ≠ 0)
    (pres_dropAll (by simp) (by simp) _)
  refine Sp.seq (T₁ := 4 * R.size + 8) (T₂ := 4 * Y.size + 8 +
    60 * ((bval qs).size + 3) + 1) (S₂ := c.size + 6 * (qs.length + Y.size + 3))
    (hd6p.mono (fun c' h => h) (T' := 4 * R.size + 8)
      (S' := c.size + 6 * (qs.length + Y.size + 3)) (by omega) (by omega))
    (fun c₆ ⟨⟨v1, v2⟩, v3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
  have c6k : ∀ k : Stk A, k ≠ .W 2 → c₆.stk k = c₅.stk k := fun k hk => by
    rw [v1, Function.update_of_ne hk]
  have hd7 := dropAll_sp (.W 1) (bitsL A Y) c₆ (by
    rw [c6k _ (by simp), c5k, c3k _ (by simp), c2s, Function.update_of_ne (by simp),
      c1k _ (by simp) (by simp)]; exact hW1)
  have hd7p := hd7.pres (fl := fun i => i ≠ 0) (bf := fun j => j ≠ 0)
    (pres_dropAll (by simp) (by simp) _)
  refine Sp.seq (T₁ := 4 * Y.size + 8) (T₂ := 60 * ((bval qs).size + 3))
    (S₂ := c.size + 6 * (qs.length + Y.size + 3))
    (hd7p.mono (fun c' h => h) (T' := 4 * Y.size + 8)
      (S' := c.size + 6 * (qs.length + Y.size + 3)) (by omega) (by omega))
    (fun c₇ ⟨⟨w1, w2⟩, w3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
  have c7k : ∀ k : Stk A, k ≠ .W 1 → c₇.stk k = c₆.stk k := fun k hk => by
    rw [w1, Function.update_of_ne hk]
  have hfr7 : Fr c c₇ := hfr3.trans ((Fr.of_stk a4).trans ((Fr.of_stk p1).trans
    ((Fr.of_upd (a := .W 2) (by simp [Wk]) v1).trans
      (Fr.of_upd (a := .W 1) (by simp [Wk]) w1))))
  have hsz7 : c₇.size ≤ c.size := by
    have := length_bitsL (A := A) Y
    omega
  have c7E : c₇.stk .E = rest := by
    rw [c7k _ (by simp), c6k _ (by simp), c5k, c3k _ (by simp), c2s, Function.update_self]
  have c7W0 : c₇.stk (.W 0) = (bitsL A (bval qs)).reverse := by
    rw [c7k _ (by simp), c6k _ (by simp), c5k, c3W0]
  have c7W1 : c₇.stk (.W 1) = [] := by rw [w1, Function.update_self]
  have c7W2 : c₇.stk (.W 2) = [] := by
    rw [c7k _ (by simp), v1, Function.update_self]
  have c7W3 : c₇.stk (.W 3) = [] := by
    rw [c7k _ (by simp), c6k _ (by simp), c5k, c3k _ (by simp), c2s,
      Function.update_of_ne (by simp), c1k _ (by simp) (by simp)]
    exact hW3'
  have c7f : ∀ i : Fin 8, i ≠ 0 → c₇.reg.flag i = c₅.reg.flag i := fun i hi => by
    rw [w3.1 i hi, v3.1 i hi]
  have hDP : DP rest fa fb (bval qs) R c₇ := by
    refine ⟨c7E, c7W0, c7W1, c7W2, c7W3, ?_, ?_, ?_, ?_⟩
    · rw [c7f 1 (by decide), c5f 1 (by decide) (by decide) (by decide), c1f 1 (by decide)]
      exact hf1
    · rw [c7f 2 (by decide), c5f 2 (by decide) (by decide) (by decide), c1f 2 (by decide)]
      exact hf2
    · rw [c7f 6 (by decide)]; exact c5f6
    · rw [c7f 7 (by decide)]; exact c5f7
  refine (divTail_sp rest fa fb Y (bval qs) R c₇ hDP).mono (fun c' ho => ?_) (by omega)
    (by omega)
  exact (ho.of_fr hfr7 hsz7).mono (by omega)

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
