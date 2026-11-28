import IntegerFactorization.Model.Compile.DivModStage

/-!
# Long division: peeking, shifting, and the loop of rounds
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

theorem Fr.of_stk {c c' : MCfg A} (h : c'.stk = c.stk) : Fr c c' := fun k _ => by rw [h]

theorem Fr.of_upd {c c' : MCfg A} {a : Stk A} {l : List (Sym A)} (ha : Wk a = true)
    (h : c'.stk = Function.update c.stk a l) : Fr c c' := fun k hk => by
  rw [h, Function.update_of_ne]
  rintro rfl; simp [ha] at hk

theorem pres_moveUntil {fl bf} (hf : ¬ fl 0) (hb : ¬ bf 0) (src dst : Stk A)
    (stop : Sym A → Bool) : Pres fl bf (moveUntil src dst stop) :=
  ⟨fun r => rsame_setFlag hf r _, fun r x => rsame_setBuf hb r x, ⟨trivial, fun r =>
    rsame_setFlag hf r _⟩, trivial⟩

theorem size_le_size_of_lt {R Y : ℕ} (h : R < Y) : R.size ≤ Y.size := Nat.size_le_size h.le

theorem size_le_of_lt_two_mul {R Y : ℕ} (h : R < 2 * Y) : R.size ≤ Y.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self Y
  omega

theorem size_eq_of_stk {c c' : MCfg A} (h : c'.stk = c.stk) : c'.size = c.size := by
  unfold SM.Cfg.size; rw [h]

/-- The cells outside `E` and the work stacks. -/
theorem size_split (c : MCfg A) :
    c.size = (∑ k, if Wk k then 0 else (c.stk k).length) + (c.stk .E).length +
      (c.stk (.W 0)).length + (c.stk (.W 1)).length + (c.stk (.W 2)).length +
      (c.stk (.W 3)).length := by
  unfold SM.Cfg.size
  have h1 : ∀ k : Stk A, (c.stk k).length = (if Wk k then 0 else (c.stk k).length) +
      (if Wk k then (c.stk k).length else 0) := by
    intro k; cases h : Wk k <;> simp
  have hsub : ({Stk.E, Stk.W 0, Stk.W 1, Stk.W 2, Stk.W 3} : Finset (Stk A)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hT : (∑ k : Stk A, if Wk k then (c.stk k).length else 0) = (c.stk .E).length +
      (c.stk (.W 0)).length + (c.stk (.W 1)).length + (c.stk (.W 2)).length +
      (c.stk (.W 3)).length := by
    rw [← Finset.sum_subset hsub (f := fun k => if Wk k then (c.stk k).length else 0) (by
      intro k _ hk
      cases k with
      | inp => simp [Wk]
      | out => simp [Wk]
      | L => simp [Wk]
      | R => simp [Wk]
      | E => simp at hk
      | W i => fin_cases i <;> simp at hk
      | aL i => simp [Wk]
      | aR i => simp [Wk])]
    simp [Wk]
    omega
  rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_add_distrib, hT]
  omega

theorem size_of_fr {c c' : MCfg A} (h : Fr c c') :
    c'.size + ((c.stk .E).length + (c.stk (.W 0)).length + (c.stk (.W 1)).length +
      (c.stk (.W 2)).length + (c.stk (.W 3)).length) = c.size + ((c'.stk .E).length +
      (c'.stk (.W 0)).length + (c'.stk (.W 1)).length + (c'.stk (.W 2)).length +
      (c'.stk (.W 3)).length) := by
  rw [size_split c', size_split c]
  have : (∑ k, if Wk k then 0 else (c'.stk k).length) =
      ∑ k, if Wk k then 0 else (c.stk k).length := by
    refine Finset.sum_congr rfl fun k _ => ?_
    cases hk : Wk k
    · simp [h k hk]
    · simp
  rw [this]
  omega

/-- A loop state after a change confined to `E` and the work stacks. -/
theorem LS.of_fr {rest : List (Sym A)} {base : ℕ} {fa fb : Bool} {Y R R' : ℕ}
    {qs qs' as as' : List Bool} {c c' : MCfg A} (h : LS rest base fa fb Y R qs as c)
    (hfr : Fr c c') (hE : c'.stk .E = qs'.reverse.map (bitSym A) ++ .endL :: rest)
    (hW0 : c'.stk (.W 0) = []) (hW1 : c'.stk (.W 1) = bitsL A Y)
    (hW2 : c'.stk (.W 2) = bitsL A R') (hW3 : c'.stk (.W 3) = as'.map (bitSym A))
    (hf1 : c'.reg.flag 1 = fa) (hf2 : c'.reg.flag 2 = fb) :
    LS rest base fa fb Y R' qs' as' c' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨hE, hW0, hW1, hW2, hW3, hf1, hf2, ?_⟩
  have := size_of_fr hfr
  have l1 : (bitsL A Y).length = Y.size := by simp [bitsL, Nat.size_eq_bits_len]
  have l2 : (bitsL A R).length = R.size := by simp [bitsL, Nat.size_eq_bits_len]
  have l3 : (bitsL A R').length = R'.size := by simp [bitsL, Nat.size_eq_bits_len]
  rw [h1, h2, h3, h4, h5, hE, hW0, hW1, hW2, hW3] at this
  simp only [List.length_append, List.length_map, List.length_reverse, List.length_cons,
    List.length_nil, l1, l2, l3] at this
  omega

/-- Strip the leading zeros on top of `Z`. -/
theorem stripCode_sp (Z : Stk A) (fnz : Fin 8) (hfnz : fnz ≠ 0) (rest : List (Sym A))
    (hrest : isB0 rest.head? = false) (k : ℕ) (c : MCfg A)
    (h : c.stk Z = List.replicate k .b0 ++ rest) :
    Sp A (stripCode Z fnz) c (fun c' => c'.stk = Function.update c.stk Z rest ∧
      c'.reg.flag fnz = rest.head?.isSome ∧
      RSame (fun i => i ≠ 0 ∧ i ≠ fnz) (fun j => j ≠ 0) c.reg c'.reg ∧ c'.size ≤ c.size)
      (1 + (5 * k + 10) + 1) (c.size + 1) := by
  have h1 := stripLoop_sp Z fnz hfnz rest hrest k
    (⟨c.reg.setFlag 0 true, c.stk⟩ : MCfg A) h (by simp [Reg.setFlag])
  have e : (⟨c.reg.setFlag 0 true, c.stk⟩ : MCfg A).size = c.size := rfl
  have h2 := Sp.op_seq (fun r : Reg A => r.setFlag 0 true) h1 (by omega)
  unfold stripCode
  refine (h2.pres (fl := fun i => i ≠ 0 ∧ i ≠ fnz) (bf := fun j => j ≠ 0)
    ⟨fun r => rsame_setFlag (by simp) r _, pres_stripLoop _ _ (by simp) (by simp) _ _
      (by simp)⟩).mono ?_ le_rfl le_rfl
  rintro c' ⟨⟨q1, q2, q3, q4⟩, q5⟩
  exact ⟨q1, q3, q5, q4⟩

/-- A loop state after changing only `W 3` and `W 2`. -/
theorem LS.of_upd32 {rest : List (Sym A)} {base : ℕ} {fa fb : Bool} {Y R R' : ℕ}
    {qs : List Bool} {as as' : List Bool} {c c' : MCfg A}
    (h : LS rest base fa fb Y R qs as c)
    (hst : c'.stk = Function.update (Function.update c.stk (.W 3) (as'.map (bitSym A)))
      (.W 2) (bitsL A R')) (hf1 : c'.reg.flag 1 = fa) (hf2 : c'.reg.flag 2 = fb) :
    LS rest base fa fb Y R' qs as' c' ∧ Fr c c' := by
  have hfr : Fr c c' := fr_of_update hst (by simp [Wk]) (by simp [Wk])
  have hne : ∀ k : Stk A, k ≠ .W 2 → k ≠ .W 3 → c'.stk k = c.stk k := by
    intro k h2 h3; rw [hst, Function.update_of_ne h2, Function.update_of_ne h3]
  refine ⟨h.of_fr hfr ?_ ?_ ?_ ?_ ?_ hf1 hf2, hfr⟩
  · rw [hne _ (by simp) (by simp)]; exact h.1
  · rw [hne _ (by simp) (by simp)]; exact h.2.1
  · rw [hne _ (by simp) (by simp)]; exact h.2.2.1
  · rw [hst]; simp
  · rw [hst, Function.update_of_ne (by simp)]; simp

theorem bitsL_shift (R : ℕ) (a : Bool) (h : ¬ (R = 0 ∧ a = false)) :
    bitsL A (2 * R + a.toNat) = bitSym A a :: bitsL A R := by
  have hn : 2 * R + a.toNat ≠ 0 := by
    cases a <;> simp at h ⊢ ; omega
  rw [bitsL_cons _ hn, (digit_mk R a).1, (digit_mk R a).2]

theorem peekNZ_sp (k : Stk A) (f : Fin 8) (c : MCfg A) :
    Sp A (peekNZ k f) c (fun c' => c'.stk = c.stk ∧ c'.reg.flag f = (c.stk k).head?.isSome ∧
      (∀ i, i ≠ f → c'.reg.flag i = c.reg.flag i) ∧ c'.size = c.size) 10 (c.size + 1) := by
  unfold peekNZ
  have fin : ∀ (c₂ : MCfg A) (b : Option (Sym A)), c₂.reg.buf 0 = b → c₂.stk = c.stk →
      (∀ i, c₂.reg.flag i = c.reg.flag i) → ∀ c₃ : MCfg A,
      c₃ = ⟨(fun r : Reg A => r.setFlag f (r.buf 0).isSome) c₂.reg, c₂.stk⟩ →
      b.isSome = (c.stk k).head?.isSome →
      (c₃.stk = c.stk ∧ c₃.reg.flag f = (c.stk k).head?.isSome ∧
        (∀ i, i ≠ f → c₃.reg.flag i = c.reg.flag i) ∧ c₃.size = c.size) := by
    intro c₂ b hb hst hfl c₃ hc₃ hbs
    subst hc₃
    refine ⟨hst, ?_, fun i hi => ?_, size_eq_of_stk hst⟩
    · simp only [Reg.setFlag_flag_same, hb]; exact hbs
    · simp [Reg.setFlag, Function.update_of_ne hi, hfl i]
  cases hs : c.stk k with
  | nil =>
    refine Sp.seq (T₁ := 1) (T₂ := 4) (S₂ := c.size + 1) (popBuf_nil_sp k c hs)
      (fun c₁ ⟨q1, q2, q3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
    refine Sp.seq (T₁ := 2) (T₂ := 1) (S₂ := c.size + 1) (condPush_sp k (fun r => r.buf 0) c₁)
      (fun c₂ ⟨r1, r2, r3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp; omega)
    refine (Sp.op _ c₂).mono (fun c₃ hc₃ => ?_) le_rfl (by omega)
    have hb : c₂.reg.buf 0 = none := by rw [r1, q2]; simp
    have hb1 : c₁.reg.buf 0 = none := by rw [q2]; simp
    have key := fin c₂ none hb (by rw [r2, hb1]; simp [q1]) (by intro i; rw [r1, q2]; simp)
      c₃ hc₃ (by simp [hs])
    simpa only [hs] using key
  | cons x rest =>
    refine Sp.seq (T₁ := 1) (T₂ := 4) (S₂ := c.size + 1) (popBuf_sp k c x rest hs)
      (fun c₁ ⟨q1, q2, q3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
    refine Sp.seq (T₁ := 2) (T₂ := 1) (S₂ := c.size + 1) (condPush_sp k (fun r => r.buf 0) c₁)
      (fun c₂ ⟨r1, r2, r3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp; omega)
    refine (Sp.op _ c₂).mono (fun c₃ hc₃ => ?_) le_rfl (by omega)
    have hb : c₂.reg.buf 0 = some x := by rw [r1, q2]; simp
    have hb1 : c₁.reg.buf 0 = some x := by rw [q2]; simp
    have key := fin c₂ (some x) hb (by
        rw [r2, hb1, q1, Function.update_idem]
        simp only [Option.toList_some, List.singleton_append, Function.update_self]
        rw [← hs]; exact Function.update_eq_self _ _)
      (by intro i; rw [r1, q2]; simp) c₃ hc₃ (by simp [hs])
    simpa only [hs] using key

/-- Shift the next bit of the dividend into the remainder. -/
theorem shift_sp (rest : List (Sym A)) (base : ℕ) (fa fb : Bool) (Y R : ℕ) (qs : List Bool)
    (a : Bool) (as : List Bool) (c : MCfg A) (h : LS rest base fa fb Y R qs (a :: as) c) :
    Sp A shiftCode c (fun c' => LS rest base fa fb Y (2 * R + a.toNat) qs as c' ∧ Fr c c')
      12 (c.size + 1) := by
  have h' := h
  obtain ⟨hE, hW0, hW1, hW2, hW3, hf1, hf2, hsz⟩ := h'
  unfold shiftCode
  have hW3' : c.stk (.W 3) = bitSym A a :: as.map (bitSym A) := by rw [hW3]; rfl
  refine Sp.seq (T₁ := 1) (T₂ := 7) (S₂ := c.size + 1) (popBuf_sp (.W 3) c _ _ hW3')
    (fun c₁ ⟨q1, q2, q3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
  have hc1W2 : c₁.stk (.W 2) = bitsL A R := by
    rw [q1, Function.update_of_ne (by simp)]; exact hW2
  refine Sp.seq (T₁ := 1) (T₂ := 5) (S₂ := c.size + 1) (popTo_sp (.W 2) 1 c₁)
    (fun c₂ ⟨r1, r2, r3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp; omega)
  refine Sp.seq (T₁ := 2) (T₂ := 2) (S₂ := c.size + 1)
    (condPush_sp (.W 2) (fun r => r.buf 1) c₂) (fun c₃ ⟨s1, s2, s3⟩ => ?_) |>.mono
    (fun c' h => h) (by omega) (by simp; omega)
  have hb1 : c₂.reg.buf 1 = (bitsL A R).head? := by rw [r1, hc1W2]; simp
  have hb0 : c₃.reg.buf 0 = some (bitSym A a) := by
    rw [s1, r1, q2]; simp [Reg.setBuf]
  have hb1' : c₃.reg.buf 1 = (bitsL A R).head? := by rw [s1]; exact hb1
  have hst3 : c₃.stk = Function.update c.stk (.W 3) (as.map (bitSym A)) := by
    have e : (c₂.reg.buf 1).toList ++ (c₁.stk (.W 2)).tail = c₁.stk (.W 2) := by
      rw [hb1, hc1W2]; cases bitsL A R <;> simp
    rw [s2, r2, Function.update_idem]
    simp only [Function.update_self]
    rw [e, Function.update_eq_self, q1]
  have hfl : ∀ i, c₃.reg.flag i = c.reg.flag i := by
    intro i; rw [s1, r1, q2]; simp [Reg.setBuf]
  have hcond : (isB0 (c₃.reg.buf 0) && (c₃.reg.buf 1).isNone) = true ↔ (a = false ∧ R = 0) := by
    rw [hb0, hb1']
    have hn : (bitsL A R).head?.isNone = decide (R = 0) := by
      have h1 := isSome_head_bitsL (A := A) R
      rcases hh : (bitsL A R).head? with _ | x
      · rw [hh] at h1; simp at h1; simp [h1]
      · rw [hh] at h1; simp at h1; simp [h1]
    rw [hn]
    cases a <;> simp [isB0, bitSym]
  have hc3W2 : c₃.stk (.W 2) = bitsL A R := by
    rw [hst3, Function.update_of_ne (by simp)]; exact hW2
  refine (Sp.ite (Q := fun c' => LS rest base fa fb Y (2 * R + a.toNat) qs as c' ∧ Fr c c')
    (T := 1) (S := c.size + 1) (fun ht => ?_) (fun hf => ?_)).mono (fun c' h => h)
    (by omega) le_rfl
  · obtain ⟨ha, hR⟩ := hcond.1 ht
    subst ha hR
    refine (Sp.op id c₃).mono (fun c₄ hc₄ => ?_) le_rfl (by omega)
    subst hc₄
    refine LS.of_upd32 h ?_ ?_ ?_
    · show c₃.stk = _
      rw [hst3]
      simp only [Nat.mul_zero, Bool.toNat_false, Nat.add_zero, bitsL_zero]
      symm
      rw [Function.update_eq_self_iff, Function.update_of_ne (by simp)]
      rw [hW2, bitsL_zero]
    · show c₃.reg.flag 1 = fa
      rw [hfl]; exact hf1
    · show c₃.reg.flag 2 = fb
      rw [hfl]; exact hf2
  · have hnot : ¬ (a = false ∧ R = 0) := fun hh => by
      have := hcond.2 hh
      rw [this] at hf; simp at hf
    refine (Sp.push' (.W 2) (fun r => (r.buf 0).getD .b0) c₃ (c.size + 1) (by omega)).mono
      (fun c₄ hc₄ => ?_) le_rfl le_rfl
    subst hc₄
    refine LS.of_upd32 h ?_ ?_ ?_
    · show Function.update c₃.stk (.W 2) (((c₃.reg.buf 0).getD .b0) :: c₃.stk (.W 2)) = _
      rw [hb0, hc3W2, hst3, bitsL_shift R a (fun hh => hnot ⟨hh.2, hh.1⟩)]
      rfl
    · show c₃.reg.flag 1 = fa
      rw [hfl]; exact hf1
    · show c₃.reg.flag 2 = fb
      rw [hfl]; exact hf2

end Compile

end IntegerFactorization.Model
