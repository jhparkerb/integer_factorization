import IntegerFactorization.Model.Compile.GetPass

/-!
# `get`: the counter, and the inner codes of `atBlock`
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-! ### Emptying a stack -/

theorem dropBodyNil_sp (src : Stk A) (stop : Sym A → Bool) (c : MCfg A) (hc : c.stk src = []) :
    Sp A (.seq (.pop src fun r y => r.setBuf 0 y)
      (.op fun r => r.setFlag 0 (match r.buf 0 with | some x => !stop x | none => false))) c
      (fun c₁ => c₁.stk = c.stk ∧ c₁.reg.flag 0 = false ∧ c₁.size = c.size) (1 + 1 + 1)
      (max c.size c.size) := by
  refine Sp.seq (popBuf_nil_sp src c hc) (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_)
  refine (Sp.op _ c₁).mono (fun c' hc' => ?_) le_rfl (by omega)
  subst hc'
  refine ⟨h1a, ?_, h1c⟩
  simp [Reg.setFlag, h1b, Reg.setBuf]

/-- No cell stops. -/
def noStop : Sym A → Bool := fun _ => false

theorem dropAllLoop_sp (src : Stk A) : ∀ (ys : List (Sym A)) (c : MCfg A), c.stk src = ys →
    c.reg.flag 0 = true →
    Sp A (dropLoop src noStop) c
      (fun c' => c'.stk = Function.update c.stk src [] ∧ c'.size + ys.length = c.size)
      (4 * ys.length + 5) c.size := by
  intro ys
  induction ys with
  | nil =>
    intro c hc hf
    have hb := dropBodyNil_sp src noStop c hc
    have hl : ∀ c₁ : MCfg A, (c₁.stk = c.stk ∧ c₁.reg.flag 0 = false ∧ c₁.size = c.size) →
        Sp A (dropLoop src noStop) c₁ (fun c' => c'.stk = Function.update c.stk src [] ∧
          c'.size + ([] : List (Sym A)).length = c.size) 1 c.size := by
      rintro c₁ ⟨h1a, h1b, h1c⟩
      refine (Sp.whileF (cnd := fun r => r.flag 0) (body := _) (c := c₁)
        (by simp [h1b])).mono (fun c' hc' => ?_) le_rfl (by omega)
      subst hc'
      refine ⟨?_, by simpa using h1c⟩
      have h3 : Function.update c.stk src [] = c.stk := by
        rw [← hc]; exact Function.update_eq_self _ _
      rw [h3]; exact h1a
    exact (Sp.whileT (cnd := fun r => r.flag 0) hf hb hl).mono (fun c' h => h)
      (by simp) (by simp)
  | cons y ys ih =>
    intro c hc hf
    have hb := dropBody_sp src noStop c y ys hc
    have hl : ∀ c₁ : MCfg A, (c₁.stk = Function.update c.stk src ys ∧
        c₁.reg.flag 0 = !noStop y ∧ c₁.size + 1 = c.size) →
        Sp A (dropLoop src noStop) c₁ (fun c' => c'.stk = Function.update c.stk src [] ∧
          c'.size + (y :: ys).length = c.size) (4 * ys.length + 5) c.size := by
      rintro c₁ ⟨h1a, h1b, h1c⟩
      have := ih c₁ (by simp [h1a]) (by simpa [noStop] using h1b)
      refine this.mono (fun c' ⟨h2, h3⟩ => ⟨?_, by simp only [List.length_cons]; omega⟩)
        le_rfl (by omega)
      rw [h2, h1a]; simp
    exact (Sp.whileT (cnd := fun r => r.flag 0) hf hb hl).mono (fun c' h => h)
      (by simp only [List.length_cons]; omega) (by simp)

/-- Empty the stack `src`. -/
def dropAll (src : Stk A) : Code A :=
  .seq (.op fun r => r.setFlag 0 true) (dropLoop src noStop)

theorem dropAll_sp (src : Stk A) (ys : List (Sym A)) (c : MCfg A) (hc : c.stk src = ys) :
    Sp A (dropAll src) c
      (fun c' => c'.stk = Function.update c.stk src [] ∧ c'.size + ys.length = c.size)
      (4 * ys.length + 8) c.size := by
  have hf : (⟨(fun r : Reg A => r.setFlag 0 true) c.reg, c.stk⟩ : MCfg A).reg.flag 0 = true := by
    show (c.reg.setFlag 0 true).flag 0 = true
    simp
  have h := dropAllLoop_sp src ys
    (⟨(fun r : Reg A => r.setFlag 0 true) c.reg, c.stk⟩ : MCfg A) hc hf
  exact (Sp.op_seq _ (h.mono (fun c' h => h) le_rfl le_rfl) le_rfl).mono (fun c' h => h)
    (by omega) le_rfl

/-! ### The counter from the index on `E` (the index stays) -/

/-- Copy the index on top of `E` to a counter on `W 2` (empty if the index is negative). -/
def idxPrep : Code A :=
  .seq (dupThrough .E (.W 1) (.W 3) isTerm)
    (.seq (moveAll (.W 1) .E)
      (.seq (.pop (.W 3) fun r y => r.setBuf 0 y)
        (.ite (fun r => isNegB (r.buf 0)) (dropAll (.W 3)) (moveAll (.W 3) (.W 2)))))

theorem idxPrep_sp (i : ℤ) (rest : List (Sym A)) (c : MCfg A)
    (hE : c.stk .E = encInt A i ++ rest) (hW1 : c.stk (.W 1) = [])
    (hW2 : c.stk (.W 2) = []) (hW3 : c.stk (.W 3) = []) :
    Sp A idxPrep c
      (fun c' => c'.stk .E = encInt A i ++ rest ∧ c'.stk (.W 1) = [] ∧
        c'.stk (.W 2) = (Nat.bits i.toNat).map (bitSym A) ∧ c'.stk (.W 3) = [] ∧
        (∀ k, k ≠ .E → k ≠ .W 1 → k ≠ .W 2 → k ≠ .W 3 → c'.stk k = c.stk k) ∧
        c'.size = c.size + (Nat.bits i.toNat).length)
      (40 * bitlen i + 80) (c.size + bitlen i + 1) := by
  have hEW1 : (Stk.E : Stk A) ≠ .W 1 := by simp
  have hEW3 : (Stk.E : Stk A) ≠ .W 3 := by simp
  have hW13 : (Stk.W 1 : Stk A) ≠ .W 3 := by simp
  have hW1E : (Stk.W 1 : Stk A) ≠ .E := by simp
  have hW32 : (Stk.W 3 : Stk A) ≠ .W 2 := by simp
  set bsi := (Nat.bits i.natAbs).map (bitSym A) with hbsi
  have hbi : bsi.length = bitlen i := by simp [hbsi, length_bits_natAbs]
  have hEi : encInt A i = bsi ++ [signSym i] := by rw [encInt_eq]
  have hbs : ∀ y ∈ bsi, isTerm y = false := by
    intro y hy
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy
    cases b <;> simp [bitSym, isTerm]
  have hsg : isTerm (signSym (A := A) i) = true := by
    unfold signSym; split_ifs <;> simp [isTerm]
  have hcE : c.stk .E = bsi ++ signSym i :: rest := by rw [hE, hEi]; simp
  have hd := dupThrough_sp (.E : Stk A) (.W 1) (.W 3) hEW1 hEW3 hW13 isTerm bsi hbs (signSym i)
    hsg rest c hcE
  unfold idxPrep
  refine Sp.seq' (T₁ := 8 * bsi.length + 11) (S₁ := c.size + bsi.length + 1)
    (T₂ := 26 * bsi.length + 60) (S₂ := c.size + bsi.length + 1)
    (hd.mono (fun c' h => h) le_rfl le_rfl) (fun c₁ ⟨h1a, h1b⟩ => ?_) (by omega)
    (by simp only [max_self]; omega)
  have hW11 : c₁.stk (.W 1) = (bsi ++ [signSym i]).reverse := by rw [h1a]; simp [hW1]
  have hm := moveAll_sp (.W 1 : Stk A) .E hW1E _ c₁ hW11
  refine Sp.seq' (T₁ := 5 * (bsi.length + 1) + 8) (S₁ := c₁.size)
    (T₂ := 20 * bsi.length + 40) (S₂ := c.size + bsi.length + 1)
    (hm.mono (fun c' h => h) (by simp) le_rfl) (fun c₂ ⟨h2a, h2b⟩ => ?_) (by omega)
    (by simp only [max_le_iff]; omega)
  have hW32' : c₂.stk (.W 3) = signSym i :: bsi.reverse := by
    rw [h2a, h1a]; simp [hW3]
  have hp := popBuf_sp (.W 3 : Stk A) c₂ (signSym i) bsi.reverse hW32'
  refine Sp.seq' (T₁ := 1) (S₁ := c₂.size) (T₂ := 20 * bsi.length + 38)
    (S₂ := c.size + bsi.length + 1) (hp.mono (fun c' h => h) le_rfl le_rfl)
    (fun c₃ ⟨h3a, h3b, h3c⟩ => ?_) (by omega) (by simp only [max_le_iff]; omega)
  have hbuf : isNegB (c₃.reg.buf 0) = decide (i < 0) := by
    rw [h3b]; unfold signSym; by_cases hz : i < 0 <;> simp [hz, isNegB, Reg.setBuf]
  have hE3 : c₃.stk .E = encInt A i ++ rest := by
    rw [h3a, h2a, h1a]; simp [hEi]
  have hW13' : c₃.stk (.W 1) = [] := by rw [h3a, h2a]; simp
  have hW33 : c₃.stk (.W 3) = bsi.reverse := by rw [h3a]; simp
  have hW23 : c₃.stk (.W 2) = [] := by
    rw [h3a, h2a, h1a]; simp [Function.update_apply, hW2]
  have ho3 : ∀ k, k ≠ .E → k ≠ .W 1 → k ≠ .W 3 → c₃.stk k = c.stk k := by
    intro k a1 a2 a3
    rw [h3a, h2a, h1a]; simp [Function.update_apply, a1, a2, a3]
  have hs3 : c₃.size + 1 = c.size + bsi.length + 1 := by omega
  refine (Sp.ite (T := 20 * bsi.length + 37) (S := c.size + bsi.length + 1) (fun hf => ?_)
    (fun hf => ?_)).mono (fun c' h => h) (by omega) le_rfl
  · have hneg : i < 0 := by simpa [hbuf] using hf
    have hdr := dropAll_sp (.W 3 : Stk A) bsi.reverse c₃ hW33
    refine hdr.mono (fun c₄ ⟨h4a, h4b⟩ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩) (by simp; omega) (by omega)
    · rw [h4a]; simp [hE3]
    · rw [h4a]; simp [hW13']
    · rw [h4a]; simp [Function.update_apply, hW23, show i.toNat = 0 by omega, Nat.zero_bits]
    · rw [h4a]; simp
    · intro k a1 a2 a3 a4
      rw [h4a]; simp [Function.update_apply, a1, a2, a3, a4, ho3 k a1 a2 a4]
    · simp only [List.length_reverse] at h4b
      simp only [show i.toNat = 0 by omega, Nat.zero_bits, List.length_nil]; omega
  · have hpos : ¬ i < 0 := by simpa [hbuf] using hf
    have hmv := moveAll_sp (.W 3 : Stk A) (.W 2) hW32 bsi.reverse c₃ hW33
    refine hmv.mono (fun c₄ ⟨h4a, h4b⟩ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩) (by simp; omega) (by omega)
    · rw [h4a]; simp [hE3]
    · rw [h4a]; simp [hW13']
    · rw [h4a]; simp [Function.update_apply, hW23, hbsi, show i.toNat = i.natAbs by omega]
    · rw [h4a]; simp
    · intro k a1 a2 a3 a4
      rw [h4a]; simp [Function.update_apply, a1, a2, a3, a4, ho3 k a1 a2 a4]
    · have hl2 : bsi.length = (Nat.bits i.natAbs).length := by simp [hbsi]
      rw [h4b, show i.toNat = i.natAbs by omega]; omega

/-! ### Copying the entry reached (or a zero) onto `E` -/

/-- If the list at the head of `R` is exhausted push a zero on `E`, else copy its first entry
to `E`, moving it to `W 0`. -/
def tailCopy : Code A :=
  .seq (peekFlag .R isEndL)
    (.ite (fun r => r.flag 0) (pushList .E [.pos])
      (.seq (dupThrough .R (.W 0) (.W 1) isTerm) (moveAll (.W 1) .E)))

theorem tailCopy_sp (bl : List ℤ) (tail : List (Sym A)) (c : MCfg A)
    (hR : c.stk .R = (bl.map (encInt A)).flatten ++ .endL :: tail) (hW1 : c.stk (.W 1) = []) :
    Sp A tailCopy c
      (fun c' => c'.stk = Function.update (Function.update (Function.update c.stk .R
          (((bl.drop 1).map (encInt A)).flatten ++ .endL :: tail)) (.W 0)
          ((((bl.take 1).map (encInt A)).flatten).reverse ++ c.stk (.W 0))) .E
          (encInt A (bl.headD 0) ++ c.stk .E) ∧
        c'.size = c.size + (encInt A (bl.headD 0)).length)
      (14 * (encInt A (bl.headD 0)).length + 50) (c.size + (encInt A (bl.headD 0)).length) := by
  have hRW : (Stk.R : Stk A) ≠ .W 0 := by simp
  have hRW1 : (Stk.R : Stk A) ≠ .W 1 := by simp
  have hW01 : (Stk.W 0 : Stk A) ≠ .W 1 := by simp
  have hW1E : (Stk.W 1 : Stk A) ≠ .E := by simp
  unfold tailCopy
  cases bl with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, List.nil_append] at hR
    have hp := peekFlag_sp .R isEndL c .endL tail hR
    refine Sp.seq' (T₁ := 6) (S₁ := c.size) (T₂ := 4) (S₂ := c.size + 1)
      (hp.mono (fun c' h => h) (by omega) le_rfl) (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_)
      (by simp [encInt_zero]) (by simp [encInt_zero])
    refine (Sp.ite (T := 3) (S := c.size + 1) (fun _ => ?_) (fun hf => ?_)).mono
      (fun c' h => h) le_rfl le_rfl
    · have := pushList_sp (.E : Stk A) [.pos] c₁
      refine this.mono (fun c' ⟨h2a, h2b⟩ => ⟨?_, ?_⟩) (by simp) (by simp [h1c])
      · rw [h2a, h1a]
        simp only [List.drop_nil, List.map_nil, List.flatten_nil, List.nil_append, List.take_nil,
          List.reverse_nil, List.headD_nil, encInt_zero]
        rw [← hR, Function.update_eq_self, Function.update_eq_self]
      · simp [h2b, h1c, encInt_zero]
    · simp [h1b, isEndL] at hf
  | cons z bl' =>
    obtain ⟨ys, s, hys, hys1, hs1⟩ := scalarBlk.blk (A := A) z
    obtain ⟨x, xs, hx⟩ : ∃ x xs, encInt A z = x :: xs :=
      List.exists_cons_of_ne_nil (scalarBlk.ne_nil z)
    have hxn := encInt_cell_not_endL (A := A) z x (by simp [hx])
    have hR' : c.stk .R = x :: (xs ++ ((bl'.map (encInt A)).flatten ++ .endL :: tail)) := by
      rw [hR]; simp [hx]
    have hp := peekFlag_sp .R isEndL c x _ hR'
    have hlz : (encInt A z).length = ys.length + 1 := by rw [hys]; simp
    refine Sp.seq' (T₁ := 6) (S₁ := c.size) (T₂ := 14 * (ys.length + 1) + 43)
      (S₂ := c.size + (encInt A z).length)
      (hp.mono (fun c' h => h) (by omega) le_rfl) (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_)
      (by simp only [List.headD_cons, hlz]; omega) (by simp)
    refine (Sp.ite (T := 14 * (ys.length + 1) + 42) (S := c.size + (encInt A z).length)
      (fun hf => ?_) (fun _ => ?_)).mono (fun c' h => h) le_rfl le_rfl
    · simp [h1b, hxn.1] at hf
    · have hR1 : c₁.stk .R = ys ++ s :: ((bl'.map (encInt A)).flatten ++ .endL :: tail) := by
        rw [h1a, hR]; simp [hys]
      have hd := dupThrough_sp (.R : Stk A) (.W 0) (.W 1) hRW hRW1 hW01 isTerm ys hys1 s hs1 _ c₁
        hR1
      refine Sp.seq' (T₁ := 8 * ys.length + 11) (S₁ := c₁.size + ys.length + 1)
        (T₂ := 5 * (ys.length + 1) + 8) (S₂ := c.size + (encInt A z).length)
        (hd.mono (fun c' h => h) le_rfl (by omega)) (fun c₂ ⟨h2a, h2b⟩ => ?_) (by omega)
        (by simp only [max_le_iff]; omega)
      have hW12 : c₂.stk (.W 1) = (ys ++ [s]).reverse := by
        rw [h2a, h1a]; simp [hW1]
      have hm := moveAll_sp (.W 1 : Stk A) .E hW1E _ c₂ hW12
      refine hm.mono (fun c₃ ⟨h3a, h3b⟩ => ⟨?_, ?_⟩) (by simp) (by omega)
      · rw [h3a, h2a, h1a]
        simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
          List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.headD_cons, hys]
        funext k
        by_cases hk0 : k = .E
        · subst hk0; simp
        · by_cases hk1 : k = .W 1
          · subst hk1; simp [hW1]
          · by_cases hk2 : k = .W 0
            · subst hk2; simp
            · by_cases hk3 : k = .R
              · subst hk3; simp
              · simp [Function.update_apply, hk0, hk1, hk2, hk3]
      · simp only [List.headD_cons]; omega

/-! ### The inner code for an array that exists -/

/-- At the array (head of `R`): count the index down along the entries, copy the entry reached
(or a zero) onto `E`. -/
def getCp : Code A :=
  .seq idxPrep (.seq chkCode (.seq getLoop (.seq (dropAll (.W 2)) tailCopy)))

theorem bitlen_getD_le (l : List ℤ) (i : ℕ) : bitlen (l.getD i 0) ≤ Frame.listSize l := by
  have := Frame.bitlen_getAr_getD_le (⟨[], [l]⟩ : Frame) 0 i
  simpa [Frame.getAr] using this

theorem length_bits_toNat_le (i : ℤ) : (Nat.bits i.toNat).length ≤ bitlen i := by
  by_cases h : i < 0
  · simp [show i.toNat = 0 by omega, Nat.zero_bits]
  · rw [show i.toNat = i.natAbs by omega]
    simp [bitlen, Nat.size_eq_bits_len]

theorem length_bits_mono (m n : ℕ) (h : m ≤ n) : (Nat.bits m).length ≤ (Nat.bits n).length := by
  have a1 := Nat.size_eq_bits_len m
  have a2 := Nat.size_eq_bits_len n
  have a3 := Nat.size_le_size h
  omega

theorem getCp_sp (i : ℤ) (rest : List (Sym A)) (a : List ℤ) (R' : List (Sym A)) (c₂ : MCfg A)
    (hR : c₂.stk .R = encList A a ++ R') (hE : c₂.stk .E = encInt A i ++ rest)
    (hW1 : c₂.stk (.W 1) = []) (hW2 : c₂.stk (.W 2) = []) (hW3 : c₂.stk (.W 3) = []) :
    Sp A getCp c₂ (InnerPost c₂ (encInt A (a.getD i.toNat 0) ++ c₂.stk .E)
        ((a.map (encInt A)).flatten).length)
      (100 * bitlen i + 6 * ((a.map (encInt A)).flatten).length + 110 * a.length +
        14 * (encInt A (a.getD i.toNat 0)).length + 200)
      (c₂.size + bitlen i + (encInt A (a.getD i.toNat 0)).length + 1) := by
  have hRa : c₂.stk .R = (a.map (encInt A)).flatten ++ .endL :: R' := by rw [hR]; simp [encList]
  have hb := length_bits_toNat_le i
  have hcf : (Nat.bits i.toNat).count false ≤ (Nat.bits i.toNat).length := List.count_le_length
  have hv := headD_drop_eq a i.toNat
  have hflat := flatten_take_drop (encInt A) a i.toNat
  have hflat1 := flatten_take_drop (encInt A) (a.drop i.toNat) 1
  have hlt : ((a.take i.toNat).map (encInt A)).flatten.length +
      ((a.drop i.toNat).map (encInt A)).flatten.length = ((a.map (encInt A)).flatten).length := by
    rw [← List.length_append, hflat]
  have hlt1 : (((a.drop i.toNat).take 1).map (encInt A)).flatten.length +
      (((a.drop i.toNat).drop 1).map (encInt A)).flatten.length =
      ((a.drop i.toNat).map (encInt A)).flatten.length := by
    rw [← List.length_append, hflat1]
  have hmin : min i.toNat a.length ≤ a.length := min_le_right _ _
  unfold getCp
  have h1 := idxPrep_sp i rest c₂ hE hW1 hW2 hW3
  refine Sp.seq' (T₁ := 40 * bitlen i + 80) (S₁ := c₂.size + bitlen i + 1)
    (T₂ := 15 + (25 * bitlen i + 6 * ((a.map (encInt A)).flatten).length + 110 * a.length + 1) +
      (4 * bitlen i + 8) + (14 * (encInt A (a.getD i.toNat 0)).length + 50) + 3)
    (S₂ := c₂.size + bitlen i + (encInt A (a.getD i.toNat 0)).length + 1)
    h1 (fun c₁ ⟨h1E, h1W1, h1W2, h1W3, h1o, h1s⟩ => ?_) (by omega)
    (by simp only [max_le_iff]; omega)
  have hR1 : c₁.stk .R = (a.map (encInt A)).flatten ++ .endL :: R' := by
    rw [h1o .R (by simp) (by simp) (by simp) (by simp)]; exact hRa
  have hW01 : c₁.stk (.W 0) = c₂.stk (.W 0) := h1o (.W 0) (by simp) (by simp) (by simp) (by simp)
  refine Sp.seq' (T₁ := 15) (S₁ := c₁.size)
    (T₂ := (25 * bitlen i + 6 * ((a.map (encInt A)).flatten).length + 110 * a.length + 1) +
      (4 * bitlen i + 8) + (14 * (encInt A (a.getD i.toNat 0)).length + 50) + 2)
    (S₂ := c₂.size + bitlen i + (encInt A (a.getD i.toNat 0)).length + 1)
    ((chkCode_sp a R' c₁ hR1).mono (fun c' h => h) le_rfl le_rfl)
    (fun c₁' ⟨h2a, h2b, h2c⟩ => ?_) (by omega)
    (by simp only [max_le_iff]; omega)
  have hfl : c₁'.reg.flag 0 = decide (i.toNat ≠ 0 ∧ a ≠ []) := by
    rw [h2b, h1W2]
    simp [bits_eq_nil_iff, Bool.and_comm]
  have hl := getLoop_sp R' a i.toNat c₁' (c₂.stk (.W 0)) (by rw [h2a]; exact hR1)
    (by rw [h2a]; exact hW01) (by rw [h2a]; exact h1W2) (by rw [h2a]; exact h1W3) hfl
  set e := (encInt A (a.getD i.toNat 0)).length with he
  refine Sp.seq' (T₁ := 25 * bitlen i + 6 * ((a.map (encInt A)).flatten).length +
      110 * a.length + 1) (S₁ := c₁.size)
    (T₂ := (4 * bitlen i + 8) + (14 * e + 50) + 1)
    (S₂ := c₂.size + bitlen i + e + 1)
    (hl.mono (fun c' h => h) (by omega) (by omega))
    (fun c₃ ⟨h3R, h3W0, h3W2, h3W3, h3o, h3s⟩ => ?_) (by omega)
    (by simp only [max_le_iff]; omega)
  have hlen2 : (Nat.bits (i.toNat - a.length)).length ≤ bitlen i := by
    have := length_bits_mono (i.toNat - a.length) i.toNat (by omega)
    omega
  refine Sp.seq' (T₁ := 4 * bitlen i + 8) (S₁ := c₃.size) (T₂ := 14 * e + 50)
    (S₂ := c₂.size + bitlen i + e + 1)
    ((dropAll_sp (.W 2 : Stk A) _ c₃ h3W2).mono (fun c' h => h)
      (by simp only [List.length_map]; omega) le_rfl)
    (fun c₄ ⟨h4a, h4b⟩ => ?_) (by omega) (by simp only [max_le_iff]; omega)
  have hR4 : c₄.stk .R = ((a.drop i.toNat).map (encInt A)).flatten ++ .endL :: R' := by
    rw [h4a]; simpa using h3R
  have hW14 : c₄.stk (.W 1) = [] := by
    rw [h4a, Function.update_of_ne (by simp), h3o (.W 1) (by simp) (by simp) (by simp) (by simp),
      h2a]
    exact h1W1
  have ht := tailCopy_sp (a.drop i.toNat) R' c₄ hR4 hW14
  rw [hv] at ht
  refine (ht.mono (fun c₅ ⟨h5a, h5b⟩ => ?_) (by omega) (by omega))
  have hE3 : c₃.stk .E = c₂.stk .E := by
    rw [h3o .E (by simp) (by simp) (by simp) (by simp), h2a, h1E, hE]
  have hE4 : c₄.stk .E = c₂.stk .E := by
    rw [h4a, Function.update_of_ne (by simp)]; exact hE3
  have hW04 : c₄.stk (.W 0) = (((a.take i.toNat).map (encInt A)).flatten).reverse ++
      c₂.stk (.W 0) := by
    rw [h4a, Function.update_of_ne (by simp)]; exact h3W0
  have hs4 : c₄.size = c₂.size := by
    simp only [List.length_map] at h4b
    omega
  have hc5 := h5a
  rw [hE4, hW04] at hc5
  have hW05 : c₅.stk (.W 0) = (((((a.drop i.toNat).take 1)).map (encInt A)).flatten).reverse ++
      ((((a.take i.toNat).map (encInt A)).flatten).reverse ++ c₂.stk (.W 0)) := by
    rw [hc5]; simp only [Function.update_apply]; simp
  have hR5 : c₅.stk .R = (((a.drop i.toNat).drop 1).map (encInt A)).flatten ++ .endL :: R' := by
    rw [hc5]; simp only [Function.update_apply]; simp
  have hE5 : c₅.stk .E = encInt A (a.getD i.toNat 0) ++ c₂.stk .E := by
    rw [hc5]; simp
  refine ⟨?_, hE5, ?_, ?_, ?_⟩
  · rw [hW05, hR5, hRa]
    simp only [List.reverse_append, List.reverse_reverse, List.append_assoc]
    rw [← List.append_assoc ((List.map (encInt A) ((a.drop i.toNat).take 1)).flatten), hflat1,
      ← List.append_assoc ((List.map (encInt A) (a.take i.toNat)).flatten), hflat]
  · intro k a1 a2 a3
    rw [hc5, Function.update_of_ne a3, Function.update_of_ne a2, Function.update_of_ne a1]
    by_cases hk1 : k = .W 1
    · subst hk1; rw [h4a, Function.update_of_ne (by simp), h3o _ (by simp) (by simp) (by simp)
        (by simp), h2a, h1W1, hW1]
    · by_cases hk2 : k = .W 2
      · subst hk2; rw [h4a]; simp [hW2]
      · by_cases hk3 : k = .W 3
        · subst hk3; rw [h4a, Function.update_of_ne (by simp), h3W3, hW3]
        · rw [h4a, Function.update_of_ne hk2, h3o k a1 a2 hk2 hk3, h2a, h1o k a3 hk1 hk2 hk3]
  · simp only [List.length_append]; omega
  · rw [hW05]
    simp only [List.length_append, List.length_reverse]
    omega

end Compile

end IntegerFactorization.Model
