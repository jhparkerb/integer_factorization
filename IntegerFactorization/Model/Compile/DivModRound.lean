import IntegerFactorization.Model.Compile.DivModEcho

/-!
# Long division: one round

After the subtraction pass (`subEcho` over the sentinel on `W 3`) the state is `RS1`; the
`ite` on the borrow either keeps the difference (`acceptBr`) or adds the divisor back
(`rejectBr`).
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-- The state after the subtraction pass: the difference (stripped) over the sentinel on
`W 3`, the divisor echoed on `W 0`, the borrow in flag `3`. -/
def RS1 (rest : List (Sym A)) (base : ℕ) (fa fb : Bool) (Y R : ℕ) (qs as : List Bool)
    (c : MCfg A) : Prop :=
  c.stk .E = qs.reverse.map (bitSym A) ++ .endL :: rest ∧
    c.stk (.W 0) = (bitsL A Y).reverse ∧ c.stk (.W 1) = [] ∧ c.stk (.W 2) = [] ∧
    c.stk (.W 3) = (bitsL A (subVal (max R.size Y.size) R Y 0)).reverse ++ .endL ::
      as.map (bitSym A) ∧
    c.reg.flag 1 = fa ∧ c.reg.flag 2 = fb ∧ c.reg.flag 3 = decide (R < Y) ∧
    c.size = base + qs.length + Y.size + (subVal (max R.size Y.size) R Y 0).size + 1 +
      as.length

theorem isEndL_rev (l : List Bool) : ∀ x ∈ (l.map (bitSym A)).reverse, isEndL x = false := by
  intro x hx
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
  cases b <;> simp [bitSym, isEndL]

theorem isEndL_bitsL (n : ℕ) : ∀ x ∈ (bitsL A n).reverse, isEndL x = false := by
  intro x hx
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
  cases b <;> simp [bitSym, isEndL]

/-- Move down to the sentinel and discard it. -/
theorem moveS_sp (src dst : Stk A) (hne : src ≠ dst) (ys : List (Sym A))
    (hys : ∀ x ∈ ys, isEndL x = false) (rest : List (Sym A)) (c : MCfg A)
    (hc : c.stk src = ys ++ .endL :: rest) :
    Sp A (moveS src dst) c (fun c' =>
      c'.stk = Function.update (Function.update c.stk src rest) dst (ys.reverse ++ c.stk dst) ∧
      c'.size + 1 = c.size ∧ RSame (fun i => i ≠ 0) (fun j => j ≠ 0) c.reg c'.reg)
      (5 * ys.length + 12) c.size := by
  have hmu := moveUntil_sp src dst hne isEndL ys hys .endL rfl rest c hc
  have hmup := hmu.pres (fl := fun i => i ≠ 0) (bf := fun j => j ≠ 0)
    (pres_moveUntil (by simp) (by simp) _ _ _)
  unfold moveS
  refine Sp.seq (T₁ := 5 * ys.length + 10) (T₂ := 1) (S₂ := c.size)
    (hmup.mono (fun c' h => h) le_rfl le_rfl) (fun c₁ ⟨⟨q1, q2⟩, q3⟩ => ?_) |>.mono
    (fun c' h => h) (by omega) (by simp)
  have hs : c₁.stk src = .endL :: rest := by
    rw [q1, Function.update_of_ne hne, Function.update_self]
  refine (Sp.pop src (fun r _ => r) c₁).mono (fun c₂ hc₂ => ?_) le_rfl (by omega)
  have hst : c₂.stk = Function.update c₁.stk src rest := by rw [hc₂]; simp [hs]
  have hsz := size_pop c₁ c₁.reg src .endL rest hs
  refine ⟨?_, ?_, ?_⟩
  · rw [hst, q1, Function.update_comm hne.symm, Function.update_idem]
  · rw [hc₂]; simp only [hs, List.tail_cons] at hsz ⊢; omega
  · rw [hc₂]; exact q3

/-- Moving the echoed divisor back and pushing the quotient bit. -/
theorem quotBit_sp (rest : List (Sym A)) (base : ℕ) (fa fb : Bool) (Y R' : ℕ) (qs as : List Bool)
    (b : Bool) (c₂ : MCfg A) (hE : c₂.stk .E = qs.reverse.map (bitSym A) ++ .endL :: rest)
    (hW0 : c₂.stk (.W 0) = (bitsL A Y).reverse) (hW1 : c₂.stk (.W 1) = [])
    (hW2 : c₂.stk (.W 2) = bitsL A R') (hW3 : c₂.stk (.W 3) = as.map (bitSym A))
    (hf1 : c₂.reg.flag 1 = fa) (hf2 : c₂.reg.flag 2 = fb)
    (hsz : c₂.size = base + qs.length + Y.size + R'.size + as.length) :
    Sp A (.seq (moveAll (.W 0) (.W 1)) (.push .E fun _ => bitSym A b)) c₂
      (fun c' => LS rest base fa fb Y R' (qs ++ [b]) as c' ∧ Fr c₂ c')
      (5 * Y.size + 8 + 1 + 1) (c₂.size + 1) := by
  have hne : (Stk.W 0 : Stk A) ≠ .W 1 := by simp
  have hm := moveAll_sp (.W 0) (.W 1) hne _ c₂ hW0
  have hmp := hm.pres (fl := fun i => i ≠ 0) (bf := fun j => j ≠ 0)
    (pres_moveAll (by simp) (by simp) _ _)
  have hlY := length_bitsL (A := A) Y
  simp only [List.length_reverse, length_bitsL] at hmp
  refine Sp.seq (T₁ := 5 * Y.size + 8) (T₂ := 1) (S₂ := c₂.size + 1)
    (hmp.mono (fun c' h => h) (T' := 5 * Y.size + 8) (S' := c₂.size + 1) le_rfl (by omega))
    (fun c₃ ⟨⟨m1, m2⟩, m3⟩ => ?_) |>.mono
    (fun c' h => h) (by omega) (by simp)
  obtain ⟨t1, t2, t3⟩ := pt_of_upd2 hne m1
  refine (Sp.push .E (fun _ => bitSym A b) c₃).mono (fun c₄ hc₄ => ?_) le_rfl
    (by have := size_push c₃ c₃.reg .E (bitSym A b); omega)
  have c4s : c₄.stk = Function.update c₃.stk .E (bitSym A b :: c₃.stk .E) := by rw [hc₄]
  have c4r : c₄.reg = c₃.reg := by rw [hc₄]
  have hfr : Fr c₂ c₄ := (fr_of_update m1 (by simp [Wk]) (by simp [Wk])).trans
    (Fr.of_upd (a := .E) (by simp [Wk]) c4s)
  have c4k : ∀ k : Stk A, k ≠ .E → c₄.stk k = c₃.stk k := fun k hk => by
    rw [c4s, Function.update_of_ne hk]
  have c3E : c₃.stk .E = qs.reverse.map (bitSym A) ++ .endL :: rest := by
    rw [t3 _ (by simp) (by simp), hE]
  have e4E : c₄.stk .E = ((qs ++ [b]).reverse).map (bitSym A) ++ .endL :: rest := by
    rw [c4s, Function.update_self, c3E]; simp
  have e4W0 : c₄.stk (.W 0) = [] := by rw [c4k _ (by simp), t1]
  have e4W1 : c₄.stk (.W 1) = bitsL A Y := by
    rw [c4k _ (by simp), t2, List.reverse_reverse, hW1]; simp
  have e4W2 : c₄.stk (.W 2) = bitsL A R' := by
    rw [c4k _ (by simp), t3 _ (by simp) (by simp)]; exact hW2
  have e4W3 : c₄.stk (.W 3) = as.map (bitSym A) := by
    rw [c4k _ (by simp), t3 _ (by simp) (by simp)]; exact hW3
  have hsf := size_of_fr hfr
  rw [hE, hW0, hW1, hW2, hW3, e4E, e4W0, e4W1, e4W2, e4W3] at hsf
  simp only [List.length_append, List.length_map, List.length_reverse, List.length_cons,
    List.length_nil, length_bitsL] at hsf
  refine ⟨⟨e4E, e4W0, e4W1, e4W2, e4W3, ?_, ?_, ?_⟩, hfr⟩
  · rw [c4r, m3.1 1 (by decide)]; exact hf1
  · rw [c4r, m3.1 2 (by decide)]; exact hf2
  · simp only [List.length_append, List.length_singleton]
    omega

/-- No borrow: the quotient bit is `1`. -/
theorem accept_sp (rest : List (Sym A)) (base : ℕ) (fa fb : Bool) (Y R : ℕ) (qs as : List Bool)
    (hle : Y ≤ R) (c : MCfg A) (h : RS1 rest base fa fb Y R qs as c) :
    Sp A acceptBr c (fun c' => LS rest base fa fb Y (R - Y) (qs ++ [true]) as c' ∧ Fr c c')
      (5 * (R - Y).size + 5 * Y.size + 25) (c.size + 1) := by
  obtain ⟨hE, hW0, hW1, hW2, hW3, hf1, hf2, hf3, hsz⟩ := h
  have hd : subVal (max R.size Y.size) R Y 0 = R - Y := by simp [subVal, hle]
  rw [hd] at hW3 hsz
  have hlD := length_bitsL (A := A) (R - Y)
  have hms := moveS_sp (.W 3) (.W 2) (by simp) _ (isEndL_bitsL (R - Y)) _ c hW3
  unfold acceptBr
  refine Sp.seq (T₁ := 5 * (R - Y).size + 12) (T₂ := 5 * Y.size + 8 + 1 + 1)
    (S₂ := c.size + 1) (hms.mono (fun c' h => h) (T' := 5 * (R - Y).size + 12)
      (S' := c.size + 1) (by simp [hlD]) (by omega)) (fun c₂ ⟨q1, q2, q3⟩ => ?_) |>.mono
    (fun c' h => h) (by omega) (by simp)
  have hne : (Stk.W 3 : Stk A) ≠ .W 2 := by simp
  obtain ⟨t1, t2, t3⟩ := pt_of_upd2 hne q1
  have c2k : ∀ k : Stk A, k ≠ .W 3 → k ≠ .W 2 → c₂.stk k = c.stk k := t3
  have hfr2 : Fr c c₂ := fr_of_update q1 (by simp [Wk]) (by simp [Wk])
  refine (quotBit_sp rest base fa fb Y (R - Y) qs as true c₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).mono
    (fun c₄ ⟨h4, hfr4⟩ => ⟨h4, hfr2.trans hfr4⟩) (by omega) (by omega)
  · rw [c2k _ (by simp) (by simp), hE]
  · rw [c2k _ (by simp) (by simp), hW0]
  · rw [c2k _ (by simp) (by simp), hW1]
  · rw [t2, List.reverse_reverse, hW2]; simp
  · exact t1
  · rw [q3.1 1 (by decide)]; exact hf1
  · rw [q3.1 2 (by decide)]; exact hf2
  · omega

theorem isB0_rev_append (D : ℕ) (t : List (Sym A)) :
    isB0 ((bitsL A D).reverse ++ .endL :: t).head? = false := by
  by_cases hD : D = 0
  · simp [hD, bitsL_zero, isB0]
  · have hne : (bitsL A D).reverse ≠ [] := by
      rw [Ne, List.reverse_eq_nil_iff, bitsL_cons _ hD]; simp
    rw [List.head?_append_of_ne_nil _ hne]
    exact isB0_rev D

/-- Borrow: add the divisor back; the quotient bit is `0`. -/
theorem reject_sp (rest : List (Sym A)) (base : ℕ) (fa fb : Bool) (Y R : ℕ) (qs as : List Bool)
    (hlt : R < Y) (c : MCfg A) (h : RS1 rest base fa fb Y R qs as c) :
    Sp A rejectBr c (fun c' => LS rest base fa fb Y R (qs ++ [false]) as c' ∧ Fr c c')
      (40 * (Y.size + 3)) (c.size + 3 * (Y.size + 3)) := by
  obtain ⟨hE, hW0, hW1, hW2, hW3, hf1, hf2, hf3, hsz⟩ := h
  have hM : max R.size Y.size = Y.size := max_eq_right (size_le_size_of_lt hlt)
  have hYlt : Y < 2 ^ Y.size := Nat.lt_size_self Y
  have hRlt : R < 2 ^ Y.size := by omega
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ Y.size + R - Y := ⟨_, rfl⟩
  have hd : subVal (max R.size Y.size) R Y 0 = D := by
    rw [hM, hD]; simp [subVal, not_le.2 hlt]
  rw [hd] at hW3 hsz
  have hDY : D + Y = 2 ^ Y.size + R := by omega
  have hDlt : D < 2 ^ Y.size := by omega
  have hDs : D.size ≤ Y.size := Nat.size_le.2 hDlt
  have hRs := size_le_size_of_lt hlt
  have hms := moveS_sp (.W 3) (.W 2) (by simp) _ (isEndL_bitsL D) _ c hW3
  have hlD := length_bitsL (A := A) D
  unfold rejectBr
  obtain ⟨K, hK⟩ : ∃ K, K = c.size + 3 * (Y.size + 3) := ⟨_, rfl⟩
  obtain ⟨S9, hS9⟩ : ∃ T, T = 5 * Y.size + 8 + 1 + 1 := ⟨_, rfl⟩
  obtain ⟨S8, hS8⟩ : ∃ T, T = 5 * R.size + 12 + S9 + 1 := ⟨_, rfl⟩
  obtain ⟨S7, hS7⟩ : ∃ T, T = (1 + (5 * (Y.size - R.size) + 10) + 1) + S8 + 1 := ⟨_, rfl⟩
  obtain ⟨S6, hS6⟩ : ∃ T, T = 1 + S7 + 1 := ⟨_, rfl⟩
  obtain ⟨S5, hS5⟩ : ∃ T, T = (12 * (Y.size + 2) + 3) + S6 + 1 := ⟨_, rfl⟩
  obtain ⟨S4, hS4⟩ : ∃ T, T = 1 + S5 + 1 := ⟨_, rfl⟩
  obtain ⟨S3, hS3⟩ : ∃ T, T = 1 + S4 + 1 := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ T, T = (5 * Y.size + 8) + S3 + 1 := ⟨_, rfl⟩
  -- R1: move the difference down
  refine Sp.seq (T₁ := 5 * Y.size + 12) (T₂ := S2) (S₂ := K)
    (hms.mono (fun c' h => h) (T' := 5 * Y.size + 12) (S' := K) (by simp [hlD]; omega)
      (by omega)) (fun c₂ ⟨q1, q2, q3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by omega)
  have hne32 : (Stk.W 3 : Stk A) ≠ .W 2 := by simp
  obtain ⟨u1, u2, u3⟩ := pt_of_upd2 hne32 q1
  have hfr2 : Fr c c₂ := fr_of_update q1 (by simp [Wk]) (by simp [Wk])
  have c2E : c₂.stk .E = c.stk .E := u3 _ (by simp) (by simp)
  have c2W0 : c₂.stk (.W 0) = (bitsL A Y).reverse := by rw [u3 _ (by simp) (by simp)]; exact hW0
  have c2W1 : c₂.stk (.W 1) = [] := by rw [u3 _ (by simp) (by simp)]; exact hW1
  have c2W2 : c₂.stk (.W 2) = bitsL A D := by rw [u2, List.reverse_reverse, hW2]; simp
  have c2W3 : c₂.stk (.W 3) = as.map (bitSym A) := u1
  have c2f1 : c₂.reg.flag 1 = fa := by rw [q3.1 1 (by decide)]; exact hf1
  have c2f2 : c₂.reg.flag 2 = fb := by rw [q3.1 2 (by decide)]; exact hf2
  -- R2: the divisor back
  have hne01 : (Stk.W 0 : Stk A) ≠ .W 1 := by simp
  have hm2 := moveAll_sp (.W 0) (.W 1) hne01 _ c₂ c2W0
  have hm2p := hm2.pres (fl := fun i => i ≠ 0) (bf := fun j => j ≠ 0)
    (pres_moveAll (by simp) (by simp) _ _)
  simp only [List.length_reverse, length_bitsL] at hm2p
  refine Sp.seq (T₁ := 5 * Y.size + 8) (T₂ := S3) (S₂ := K)
    (hm2p.mono (fun c' h => h) (T' := 5 * Y.size + 8) (S' := K) le_rfl (by omega))
    (fun c₃ ⟨⟨m1, m2⟩, m3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by omega)
  obtain ⟨v1, v2, v3⟩ := pt_of_upd2 hne01 m1
  have hfr3 : Fr c₂ c₃ := fr_of_update m1 (by simp [Wk]) (by simp [Wk])
  have c3E : c₃.stk .E = c.stk .E := by rw [v3 _ (by simp) (by simp), c2E]
  have c3W0 : c₃.stk (.W 0) = [] := v1
  have c3W1 : c₃.stk (.W 1) = bitsL A Y := by rw [v2, List.reverse_reverse, c2W1]; simp
  have c3W2 : c₃.stk (.W 2) = bitsL A D := by rw [v3 _ (by simp) (by simp), c2W2]
  have c3W3 : c₃.stk (.W 3) = as.map (bitSym A) := by rw [v3 _ (by simp) (by simp), c2W3]
  have c3f1 : c₃.reg.flag 1 = fa := by rw [m3.1 1 (by decide), c2f1]
  have c3f2 : c₃.reg.flag 2 = fb := by rw [m3.1 2 (by decide), c2f2]
  -- R3: clear the borrow
  refine Sp.seq (T₁ := 1) (T₂ := S4) (S₂ := K)
    ((opStage (fun r : Reg A => r.setFlag 3 false) c₃).mono (fun c' h => h) (T' := 1)
      (S' := K) le_rfl (by omega)) (fun c₄ ⟨a4, b4, d4⟩ => ?_) |>.mono (fun c' h => h)
    (by omega) (by omega)
  have c4f1 : c₄.reg.flag 1 = fa := by rw [b4]; simp [Reg.setFlag, c3f1]
  have c4f2 : c₄.reg.flag 2 = fb := by rw [b4]; simp [Reg.setFlag, c3f2]
  have c4f3 : c₄.reg.flag 3 = false := by rw [b4]; simp [Reg.setFlag]
  -- R4: a fresh sentinel
  refine Sp.seq (T₁ := 1) (T₂ := S5) (S₂ := K)
    ((Sp.push (.W 3) (fun _ => Sym.endL) c₄).mono (fun c' h => h) (T' := 1) (S' := K) le_rfl
      (by have := size_push c₄ c₄.reg (.W 3) .endL; omega))
    (fun c₅ hc₅ => ?_) |>.mono (fun c' h => h) (by omega) (by omega)
  have c5s : c₅.stk = Function.update c₄.stk (.W 3) (.endL :: c₄.stk (.W 3)) := by rw [hc₅]
  have c5r : c₅.reg = c₄.reg := by rw [hc₅]
  have c5sz : c₅.size = c₄.size + 1 := by rw [hc₅]; exact size_push c₄ c₄.reg (.W 3) .endL
  have c5k : ∀ k : Stk A, k ≠ .W 3 → c₅.stk k = c₃.stk k := fun k hk => by
    rw [c5s, Function.update_of_ne hk, a4]
  have c5W3 : c₅.stk (.W 3) = .endL :: as.map (bitSym A) := by
    rw [c5s, Function.update_self, a4, c3W3]
  have hfr5 : Fr c₃ c₅ := (Fr.of_stk a4).trans (Fr.of_upd (a := .W 3) (by simp [Wk]) c5s)
  -- R5: add the divisor back, echoing it
  have hz := addEchoRun_sp D Y c₅ (by rw [c5k _ (by simp), c3W2]) (by rw [c5k _ (by simp),
    c3W1]) (by rw [c5r]; exact c4f3)
  have hmaxDY : max D.size Y.size ≤ Y.size := max_le hDs le_rfl
  refine Sp.seq (T₁ := 12 * (Y.size + 2) + 3) (T₂ := S6) (S₂ := K)
    (hz.mono (fun c' h => h) (T' := 12 * (Y.size + 2) + 3) (S' := K) (by omega) (by omega))
    (fun c₆ ⟨z1, z2, z3, z4, z5, z6, z7⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by omega)
  have hDYb : (bitsL A (D + Y)).reverse = bitSym A true :: (digsL A Y.size R).reverse := by
    rw [hDY]; exact bitsL_pow_add Y.size R hRlt
  have c5W0 : c₅.stk (.W 0) = [] := by rw [c5k _ (by simp), c3W0]
  have c6W3 : c₆.stk (.W 3) = bitSym A true :: ((digsL A Y.size R).reverse ++ .endL ::
      as.map (bitSym A)) := by
    rw [z3, hDYb, c5W3]; simp
  have c6W0 : c₆.stk (.W 0) = (bitsL A Y).reverse := by rw [z4, c5W0]; simp
  have c6E : c₆.stk .E = c.stk .E := by
    rw [z5 _ (by simp) (by simp) (by simp) (by simp), c5k _ (by simp), c3E]
  have c6f1 : c₆.reg.flag 1 = fa := by rw [z6.1 1 ⟨by decide, by decide⟩, c5r, c4f1]
  have c6f2 : c₆.reg.flag 2 = fb := by rw [z6.1 2 ⟨by decide, by decide⟩, c5r, c4f2]
  have hfr6 : Fr c₅ c₆ := fun k hk => by
    refine z5 k ?_ ?_ ?_ ?_ <;> (rintro rfl; simp [Wk] at hk)
  -- R6: drop the carry
  refine Sp.seq (T₁ := 1) (T₂ := S7) (S₂ := K)
    ((Sp.pop (.W 3) (fun r _ => r) c₆).mono (fun c' h => h) (T' := 1) (S' := K) le_rfl
      (by omega)) (fun c₇ hc₇ => ?_) |>.mono (fun c' h => h) (by omega) (by omega)
  have c7s : c₇.stk = Function.update c₆.stk (.W 3) ((digsL A Y.size R).reverse ++ .endL ::
      as.map (bitSym A)) := by rw [hc₇]; simp [c6W3]
  have c7r : c₇.reg = c₆.reg := by rw [hc₇]
  have c7sz : c₇.size + 1 = c₆.size := by
    have := size_pop c₆ c₆.reg (.W 3) (bitSym A true) ((digsL A Y.size R).reverse ++ .endL ::
      as.map (bitSym A)) c6W3
    rw [hc₇]; simpa [c6W3] using this
  have c7W3 : c₇.stk (.W 3) = List.replicate (Y.size - R.size) .b0 ++
      ((bitsL A R).reverse ++ .endL :: as.map (bitSym A)) := by
    rw [c7s, Function.update_self, digsL_rev Y.size R hRlt]; simp
  have hfr7 : Fr c₆ c₇ := Fr.of_upd (a := .W 3) (by simp [Wk]) c7s
  have c7k : ∀ k : Stk A, k ≠ .W 3 → c₇.stk k = c₆.stk k := fun k hk => by
    rw [c7s, Function.update_of_ne hk]
  -- R7: strip the leading zeros
  have hst := stripCode_sp (.W 3) 7 (by decide) ((bitsL A R).reverse ++ .endL ::
    as.map (bitSym A)) (isB0_rev_append R _) (Y.size - R.size) c₇ c7W3
  refine Sp.seq (T₁ := 1 + (5 * (Y.size - R.size) + 10) + 1) (T₂ := S8) (S₂ := K)
    (hst.mono (fun c' h => h) (T' := 1 + (5 * (Y.size - R.size) + 10) + 1) (S' := K)
      le_rfl (by omega)) (fun c₈ ⟨w1, w2, w3, w4⟩ => ?_) |>.mono (fun c' h => h)
    (by omega) (by omega)
  have c8k : ∀ k : Stk A, k ≠ .W 3 → c₈.stk k = c₇.stk k := fun k hk => by
    rw [w1, Function.update_of_ne hk]
  have c8W3 : c₈.stk (.W 3) = (bitsL A R).reverse ++ .endL :: as.map (bitSym A) := by
    rw [w1, Function.update_self]
  have hfr8 : Fr c₇ c₈ := Fr.of_upd (a := .W 3) (by simp [Wk]) w1
  have c8f1 : c₈.reg.flag 1 = fa := by rw [w3.1 1 ⟨by decide, by decide⟩, c7r, c6f1]
  have c8f2 : c₈.reg.flag 2 = fb := by rw [w3.1 2 ⟨by decide, by decide⟩, c7r, c6f2]
  have c8E : c₈.stk .E = c.stk .E := by rw [c8k _ (by simp), c7k _ (by simp), c6E]
  have c8W0 : c₈.stk (.W 0) = (bitsL A Y).reverse := by
    rw [c8k _ (by simp), c7k _ (by simp), c6W0]
  have c8W1 : c₈.stk (.W 1) = [] := by rw [c8k _ (by simp), c7k _ (by simp), z2]
  have c8W2 : c₈.stk (.W 2) = [] := by rw [c8k _ (by simp), c7k _ (by simp), z1]
  have hms2 := moveS_sp (.W 3) (.W 2) (by simp) _ (isEndL_bitsL R) _ c₈ c8W3
  -- R8: the remainder down
  refine Sp.seq (T₁ := 5 * R.size + 12) (T₂ := S9) (S₂ := K)
    (hms2.mono (fun c' h => h) (T' := 5 * R.size + 12) (S' := K) (by simp [length_bitsL])
      (by omega)) (fun c₉ ⟨y1, y2, y3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by omega)
  obtain ⟨t1, t2, t3⟩ := pt_of_upd2 hne32 y1
  have hfr9 : Fr c c₉ := hfr2.trans (hfr3.trans (hfr5.trans (hfr6.trans (hfr7.trans
    (hfr8.trans (fr_of_update y1 (by simp [Wk]) (by simp [Wk])))))))
  have c9E : c₉.stk .E = qs.reverse.map (bitSym A) ++ .endL :: rest := by
    rw [t3 _ (by simp) (by simp), c8E, hE]
  have c9W0 : c₉.stk (.W 0) = (bitsL A Y).reverse := by
    rw [t3 _ (by simp) (by simp), c8W0]
  have c9W1 : c₉.stk (.W 1) = [] := by rw [t3 _ (by simp) (by simp), c8W1]
  have c9W2 : c₉.stk (.W 2) = bitsL A R := by rw [t2, List.reverse_reverse, c8W2]; simp
  have c9W3 : c₉.stk (.W 3) = as.map (bitSym A) := t1
  have hsf := size_of_fr hfr9
  rw [hE, hW0, hW1, hW2, hW3, c9E, c9W0, c9W1, c9W2, c9W3] at hsf
  simp only [List.length_append, List.length_map, List.length_reverse, List.length_cons,
    List.length_nil, length_bitsL] at hsf
  have hsz9 : c₉.size = base + qs.length + Y.size + R.size + as.length := by omega
  refine (quotBit_sp rest base fa fb Y R qs as false c₉ c9E c9W0 c9W1 c9W2 c9W3
    (by rw [y3.1 1 (by decide), c8f1]) (by rw [y3.1 2 (by decide), c8f2]) hsz9).mono
    (fun c₁₀ ⟨h10, hfr10⟩ => ⟨h10, hfr9.trans hfr10⟩) (by omega) (by omega)

theorem subVal_lt (R Y : ℕ) : subVal (max R.size Y.size) R Y 0 < 2 ^ max R.size Y.size := by
  have hX : R < 2 ^ max R.size Y.size :=
    lt_of_lt_of_le (Nat.lt_size_self R) (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hY : Y < 2 ^ max R.size Y.size :=
    lt_of_lt_of_le (Nat.lt_size_self Y) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  unfold subVal
  split_ifs <;> omega

/-- One round: the divisor is subtracted from the remainder when possible (`divStep`). -/
theorem round_sp (rest : List (Sym A)) (base : ℕ) (fa fb : Bool) (Y R : ℕ) (qs as : List Bool)
    (c : MCfg A) (h : LS rest base fa fb Y R qs as c) :
    Sp A roundCode c (fun c' => LS rest base fa fb Y (divStep Y R).1
        (qs ++ [(divStep Y R).2]) as c' ∧ Fr c c')
      (150 * (max R.size Y.size + 2)) (c.size + 4 * (max R.size Y.size + 3)) := by
  obtain ⟨hE, hW0, hW1, hW2, hW3, hf1, hf2, hsz⟩ := h
  obtain ⟨M, hM⟩ : ∃ M, M = max R.size Y.size := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = subVal M R Y 0 := ⟨_, rfl⟩
  have hDlt : D < 2 ^ M := by rw [hD, hM]; exact subVal_lt R Y
  have hRs : R.size ≤ M := by rw [hM]; exact le_max_left _ _
  have hYs : Y.size ≤ M := by rw [hM]; exact le_max_right _ _
  have hDs : D.size ≤ M := Nat.size_le.2 hDlt
  obtain ⟨K, hK⟩ : ∃ K, K = c.size + 4 * (M + 3) := ⟨_, rfl⟩
  rw [← hM] at ⊢
  unfold roundCode
  have hlY := length_bitsL (A := A) Y
  obtain ⟨S4, hS4⟩ : ∃ T, T = (1 + (5 * (M - D.size) + 10) + 1) + (40 * (M + 3) + 1) + 1 :=
    ⟨_, rfl⟩
  obtain ⟨S3, hS3⟩ : ∃ T, T = (12 * (M + 1) + 3) + S4 + 1 := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ T, T = 1 + S3 + 1 := ⟨_, rfl⟩
  -- A: clear the borrow
  refine Sp.seq (T₁ := 1) (T₂ := S2) (S₂ := K)
    ((opStage (fun r : Reg A => r.setFlag 3 false) c).mono (fun c' h => h) (T' := 1) (S' := K)
      le_rfl (by omega)) (fun c₁ ⟨a1, b1, d1⟩ => ?_) |>.mono (fun c' h => h) (by omega)
    (by omega)
  have c1f1 : c₁.reg.flag 1 = fa := by rw [b1]; simp [Reg.setFlag, hf1]
  have c1f2 : c₁.reg.flag 2 = fb := by rw [b1]; simp [Reg.setFlag, hf2]
  have c1f3 : c₁.reg.flag 3 = false := by rw [b1]; simp [Reg.setFlag]
  -- B: the sentinel
  refine Sp.seq (T₁ := 1) (T₂ := S3) (S₂ := K)
    ((Sp.push (.W 3) (fun _ => Sym.endL) c₁).mono (fun c' h => h) (T' := 1) (S' := K) le_rfl
      (by have := size_push c₁ c₁.reg (.W 3) .endL; omega))
    (fun c₂ hc₂ => ?_) |>.mono (fun c' h => h) (by omega) (by omega)
  have c2s : c₂.stk = Function.update c₁.stk (.W 3) (.endL :: c₁.stk (.W 3)) := by rw [hc₂]
  have c2r : c₂.reg = c₁.reg := by rw [hc₂]
  have c2sz : c₂.size = c₁.size + 1 := by rw [hc₂]; exact size_push c₁ c₁.reg (.W 3) .endL
  have c2k : ∀ k : Stk A, k ≠ .W 3 → c₂.stk k = c.stk k := fun k hk => by
    rw [c2s, Function.update_of_ne hk, a1]
  have c2W3 : c₂.stk (.W 3) = .endL :: as.map (bitSym A) := by
    rw [c2s, Function.update_self, a1, hW3]
  have hfr2 : Fr c c₂ := (Fr.of_stk a1).trans (Fr.of_upd (a := .W 3) (by simp [Wk]) c2s)
  -- C: subtract, echoing the divisor
  have hz := subEchoRun_sp R Y c₂ (by rw [c2k _ (by simp), hW2]) (by rw [c2k _ (by simp), hW1])
    (by rw [c2r]; exact c1f3)
  rw [← hM] at hz
  refine Sp.seq (T₁ := 12 * (M + 1) + 3) (T₂ := S4) (S₂ := K)
    (hz.mono (fun c' h => h) (T' := 12 * (M + 1) + 3) (S' := K) le_rfl (by omega))
    (fun c₃ ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ => ?_) |>.mono (fun c' h => h) (by omega)
    (by omega)
  have c3W3 : c₃.stk (.W 3) = List.replicate (M - D.size) .b0 ++
      ((bitsL A D).reverse ++ .endL :: as.map (bitSym A)) := by
    rw [z3, ← hD, digsL_rev M D hDlt, c2W3]; simp
  have hst := stripCode_sp (.W 3) 7 (by decide) ((bitsL A D).reverse ++ .endL ::
    as.map (bitSym A)) (isB0_rev_append D _) (M - D.size) c₃ c3W3
  refine Sp.seq (T₁ := 1 + (5 * (M - D.size) + 10) + 1) (T₂ := 40 * (M + 3) + 1) (S₂ := K)
    (hst.mono (fun c' h => h) (T' := 1 + (5 * (M - D.size) + 10) + 1) (S' := K) le_rfl
      (by omega)) (fun c₄ ⟨w1, w2, w3, w4⟩ => ?_) |>.mono (fun c' h => h) (by omega)
    (by omega)
  have hfr3 : Fr c₂ c₃ := fun k hk => by
    refine z5 k ?_ ?_ ?_ ?_ <;> (rintro rfl; simp [Wk] at hk)
  have hfr4 : Fr c c₄ := hfr2.trans (hfr3.trans (Fr.of_upd (a := .W 3) (by simp [Wk]) w1))
  have c4k : ∀ k : Stk A, k ≠ .W 3 → c₄.stk k = c₃.stk k := fun k hk => by
    rw [w1, Function.update_of_ne hk]
  have c4E : c₄.stk .E = qs.reverse.map (bitSym A) ++ .endL :: rest := by
    rw [c4k _ (by simp), z5 _ (by simp) (by simp) (by simp) (by simp), c2k _ (by simp), hE]
  have c4W0 : c₄.stk (.W 0) = (bitsL A Y).reverse := by
    rw [c4k _ (by simp), z4, c2k _ (by simp), hW0]; simp
  have c4W1 : c₄.stk (.W 1) = [] := by rw [c4k _ (by simp), z2]
  have c4W2 : c₄.stk (.W 2) = [] := by rw [c4k _ (by simp), z1]
  have c4W3 : c₄.stk (.W 3) = (bitsL A D).reverse ++ .endL :: as.map (bitSym A) := by
    rw [w1, Function.update_self]
  have c4f1 : c₄.reg.flag 1 = fa := by
    rw [w3.1 1 ⟨by decide, by decide⟩, z7.1 1 ⟨by decide, by decide⟩, c2r, c1f1]
  have c4f2 : c₄.reg.flag 2 = fb := by
    rw [w3.1 2 ⟨by decide, by decide⟩, z7.1 2 ⟨by decide, by decide⟩, c2r, c1f2]
  have c4f3 : c₄.reg.flag 3 = decide (R < Y) := by
    rw [w3.1 3 ⟨by decide, by decide⟩, z6]
  have hsf := size_of_fr hfr4
  rw [hE, hW0, hW1, hW2, hW3, c4E, c4W0, c4W1, c4W2, c4W3] at hsf
  simp only [List.length_append, List.length_map, List.length_reverse, List.length_cons,
    List.length_nil, length_bitsL] at hsf
  have hRY : (R - Y).size ≤ R.size := Nat.size_le_size (Nat.sub_le _ _)
  have hRS : RS1 rest base fa fb Y R qs as c₄ := by
    unfold RS1
    rw [← hM, ← hD]
    exact ⟨c4E, c4W0, c4W1, c4W2, c4W3, c4f1, c4f2, c4f3, by omega⟩
  refine (Sp.ite (Q := fun c' => LS rest base fa fb Y (divStep Y R).1
      (qs ++ [(divStep Y R).2]) as c' ∧ Fr c c') (T := 40 * (M + 3)) (S := K)
    (fun ht => ?_) (fun hf => ?_)).mono (fun c' h => h) (by omega) le_rfl
  · have hlt : R < Y := by simpa [c4f3] using ht
    have hdiv : divStep Y R = (R, false) := by simp [divStep, not_le.2 hlt]
    rw [hdiv]
    refine ((reject_sp rest base fa fb Y R qs as hlt c₄ hRS).mono
      (fun c' ⟨h1, h2⟩ => ⟨h1, hfr4.trans h2⟩) (by omega) (by omega))
  · have hge : Y ≤ R := by
      have : ¬ R < Y := by simpa [c4f3] using hf
      omega
    have hdiv : divStep Y R = (R - Y, true) := by simp [divStep, hge]
    rw [hdiv]
    refine ((accept_sp rest base fa fb Y R qs as hge c₄ hRS).mono
      (fun c' ⟨h1, h2⟩ => ⟨h1, hfr4.trans h2⟩) (by omega) (by omega))

end Compile

end IntegerFactorization.Model
