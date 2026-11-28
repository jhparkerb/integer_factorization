import IntegerFactorization.Model.Compile.DivModLoop

/-!
# Long division: subtraction and addition with the second operand echoed
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-- Adding an echo output of the second input to a zip specification whose second output is
unused. -/
theorem zipSem_echo (st st' : ZSpec A) (hs : st'.step = st.step) (ho : st'.oz = st.oz)
    (hb1 : ∀ (r : Reg A) xo yo, (st.step ((r.setBuf 0 xo).setBuf 1 yo)).buf 1 = yo)
    (hot : ∀ r, st'.ot r = r.buf 1) :
    ∀ (n : ℕ) (xs ys : List (Sym A)) (r : Reg A) (s : ZRes A), zipSem st n xs ys r = some s →
    zipSem st' n xs ys r = some { s with ts := ys.take s.iters } := by
  intro n
  induction n with
  | zero => intro xs ys r s h; simp [zipSem] at h
  | succ n ih =>
    intro xs ys r s h
    have hz : zipReg st' r xs.head? ys.head? = zipReg st r xs.head? ys.head? := by
      simp [zipReg, hs]
    have hb : (zipReg st r xs.head? ys.head?).buf 1 = ys.head? := hb1 r _ _
    unfold zipSem at h ⊢
    rw [hz]
    by_cases hc : (zipReg st r xs.head? ys.head?).flag 0 = true
    · simp only [hc, ↓reduceIte] at h ⊢
      obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.1 h
      have := ih _ _ _ s' hs'
      rw [this]
      simp only [Option.map_some, Option.some.injEq, ZRes.mk.injEq, ho, hot, hb, true_and]
      cases ys <;> simp [List.take_succ_cons]
    · have hc' : (zipReg st r xs.head? ys.head?).flag 0 = false := by simpa using hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h
      simp only [ho, hot, hb, ZRes.mk.injEq]
      cases ys <;> simp

theorem subStep_buf1 (r : Reg A) (xo yo : Option (Sym A)) :
    (subSpec.step ((r.setBuf 0 xo).setBuf 1 yo)).buf 1 = yo := by
  simp [subSpec, subStep, Reg.setBuf, Reg.setFlag]

theorem addStep_buf1 (r : Reg A) (xo yo : Option (Sym A)) :
    (addSpec.step ((r.setBuf 0 xo).setBuf 1 yo)).buf 1 = yo := by
  simp [addSpec, addStep, Reg.setBuf, Reg.setFlag]

theorem subEcho_sem (n : ℕ) (xs ys : List (Sym A)) (r : Reg A) (s : ZRes A)
    (h : zipSem subSpec n xs ys r = some s) :
    zipSem subEcho n xs ys r = some { s with ts := ys.take s.iters } :=
  zipSem_echo subSpec subEcho rfl rfl subStep_buf1 (fun _ => rfl) n xs ys r s h

theorem addEcho_sem (n : ℕ) (xs ys : List (Sym A)) (r : Reg A) (s : ZRes A)
    (h : zipSem addSpec n xs ys r = some s) :
    zipSem addEcho n xs ys r = some { s with ts := ys.take s.iters } :=
  zipSem_echo addSpec addEcho rfl rfl addStep_buf1 (fun _ => rfl) n xs ys r s h

theorem digs_add_pow (M : ℕ) :
    ∀ R : ℕ, R < 2 ^ M → digs (M + 1) (2 ^ M + R) = digs M R ++ [true] := by
  induction M with
  | zero => intro R hR; simp at hR; subst hR; simp [digs]
  | succ M ih =>
    intro R hR
    have hP : 2 ^ (M + 1) = 2 * 2 ^ M := by ring
    have h1 : (2 ^ (M + 1) + R) % 2 = R % 2 := by omega
    have h2 : (2 ^ (M + 1) + R) / 2 = 2 ^ M + R / 2 := by omega
    have h3 : R / 2 < 2 ^ M := by omega
    rw [digs, h1, h2, ih _ h3]
    simp [digs]

theorem size_add_pow (M R : ℕ) (hR : R < 2 ^ M) : (2 ^ M + R).size = M + 1 := by
  apply le_antisymm
  · rw [Nat.size_le, pow_succ]; omega
  · have : M < (2 ^ M + R).size := Nat.lt_size.2 (by omega)
    omega

theorem bitsL_pow_add (M R : ℕ) (hR : R < 2 ^ M) :
    (bitsL A (2 ^ M + R)).reverse = bitSym A true :: (digsL A M R).reverse := by
  rw [bitsL_eq_digsL, size_add_pow M R hR]
  unfold digsL
  rw [digs_add_pow M R hR]
  simp

/-- The echo run is the subtraction run with the second operand copied onto `W 0`. -/
theorem subEchoRun_sp (R Y : ℕ) (c : MCfg A) (h2 : c.stk (.W 2) = bitsL A R)
    (h1 : c.stk (.W 1) = bitsL A Y) (hc : c.reg.flag 3 = false) :
    Sp A (zipRunCode (.W 2) (.W 1) (.W 3) (.W 0) subEcho) c (fun c' =>
      c'.stk (.W 2) = [] ∧ c'.stk (.W 1) = [] ∧
      c'.stk (.W 3) = (digsL A (max R.size Y.size)
        (subVal (max R.size Y.size) R Y 0)).reverse ++ c.stk (.W 3) ∧
      c'.stk (.W 0) = (bitsL A Y).reverse ++ c.stk (.W 0) ∧
      (∀ k, k ≠ .W 2 → k ≠ .W 1 → k ≠ .W 3 → k ≠ .W 0 → c'.stk k = c.stk k) ∧
      c'.reg.flag 3 = decide (R < Y) ∧
      RSame (fun i => i ≠ 0 ∧ i ≠ 3) (fun _ => False) c.reg c'.reg ∧
      c'.size ≤ c.size + 2 * (max R.size Y.size + 1))
      (12 * (max R.size Y.size + 1) + 3) (c.size + 2 * (max R.size Y.size + 1)) := by
  obtain ⟨res, hres, r1, r2, r3, r4, r5, r6, r7, r8⟩ := sub_sem (A := A) R Y
    (c.reg.setFlag 0 true)
  rw [setFlag0_flag3, hc] at r4 r5
  simp only [Bool.toNat_false] at r4 r5
  have hd := zipSem_drop subSpec res.iters (bitsL A R) (bitsL A Y) (c.reg.setFlag 0 true) res
    (hres _ le_rfl)
  have hty : (bitsL A Y).take res.iters = bitsL A Y := by
    apply List.take_of_length_le
    have : (bitsL A Y).length ≤ res.iters := by
      by_contra hlt
      have := hd.2
      rw [r2] at this
      have h3 : 0 < ((bitsL A Y).drop res.iters).length := by
        rw [List.length_drop]; omega
      rw [← this] at h3; simp at h3
    exact this
  have hz := zipRun_sp (.W 2) (.W 1) (.W 3) (.W 0) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) subEcho c res.iters { res with ts := (bitsL A Y).take res.iters }
    (by rw [h2, h1]; exact subEcho_sem _ _ _ _ _ (hres _ le_rfl))
  simp only [hty] at hz
  refine hz.mono (fun c' ⟨q1, q2, q3, q4, q5, q6, q7⟩ => ?_) (by omega) (by omega)
  have hrs : RSame (fun i : Fin 8 => i ≠ 0 ∧ i ≠ 3) (fun _ => False) c.reg c'.reg := by
    rw [q1]
    refine RSame.trans (r₂ := c.reg.setFlag 0 true) ⟨fun i hi => ?_, fun _ h => h.elim, rfl, rfl⟩
      r7
    simp [Reg.setFlag, Function.update_of_ne hi.1]
  refine ⟨by rw [q2, r1], by rw [q3, r2], by rw [q4, r4], q5, q6, ?_, hrs,
    by omega⟩
  rw [q1, r5]; simp

/-- The echo run for the addition. -/
theorem addEchoRun_sp (X Y : ℕ) (c : MCfg A) (h2 : c.stk (.W 2) = bitsL A X)
    (h1 : c.stk (.W 1) = bitsL A Y) (hc : c.reg.flag 3 = false) :
    Sp A (zipRunCode (.W 2) (.W 1) (.W 3) (.W 0) addEcho) c (fun c' =>
      c'.stk (.W 2) = [] ∧ c'.stk (.W 1) = [] ∧
      c'.stk (.W 3) = (bitsL A (X + Y)).reverse ++ c.stk (.W 3) ∧
      c'.stk (.W 0) = (bitsL A Y).reverse ++ c.stk (.W 0) ∧
      (∀ k, k ≠ .W 2 → k ≠ .W 1 → k ≠ .W 3 → k ≠ .W 0 → c'.stk k = c.stk k) ∧
      RSame (fun i => i ≠ 0 ∧ i ≠ 3) (fun _ => False) c.reg c'.reg ∧
      c'.size ≤ c.size + 2 * (max X.size Y.size + 2))
      (12 * (max X.size Y.size + 2) + 3) (c.size + 2 * (max X.size Y.size + 2)) := by
  obtain ⟨res, hres, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ :=
    add_sem_aux (A := A) (X + Y + ((c.reg.setFlag 0 true).flag 3).toNat) X Y
      (c.reg.setFlag 0 true) rfl
  have hf3 : (c.reg.setFlag 0 true).flag 3 = false := by rw [setFlag0_flag3]; exact hc
  rw [hf3] at r4
  simp only [Bool.toNat_false, Nat.add_zero] at r4
  have hd := zipSem_drop addSpec res.iters (bitsL A X) (bitsL A Y) (c.reg.setFlag 0 true) res
    (hres _ le_rfl)
  have hty : (bitsL A Y).take res.iters = bitsL A Y := by
    apply List.take_of_length_le
    by_contra hlt
    have := hd.2
    rw [r2] at this
    have h3 : 0 < ((bitsL A Y).drop res.iters).length := by
      rw [List.length_drop]; omega
    rw [← this] at h3; simp at h3
  have hz := zipRun_sp (.W 2) (.W 1) (.W 3) (.W 0) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) addEcho c res.iters { res with ts := (bitsL A Y).take res.iters }
    (by rw [h2, h1]; exact addEcho_sem _ _ _ _ _ (hres _ le_rfl))
  simp only [hty] at hz
  refine hz.mono (fun c' ⟨q1, q2, q3, q4, q5, q6, q7⟩ => ?_) (by omega) (by omega)
  have hrs : RSame (fun i : Fin 8 => i ≠ 0 ∧ i ≠ 3) (fun _ => False) c.reg c'.reg := by
    rw [q1]
    refine RSame.trans (r₂ := c.reg.setFlag 0 true) ⟨fun i hi => ?_, fun _ h => h.elim, rfl, rfl⟩
      r7
    simp [Reg.setFlag, Function.update_of_ne hi.1]
  exact ⟨by rw [q2, r1], by rw [q3, r2], by rw [q4, r4], q5, q6, hrs, by omega⟩

end Compile

end IntegerFactorization.Model
