import IntegerFactorization.Model.Compile.LenPass

/-!
# Acting at a block

`atBlockCode`: skip `n` blocks of the block sequence on `R` (without padding), run one code if
the block is missing and another if it is there, and restore the frame. The inner codes only
have to preserve the concatenation `W 0` reversed ++ `R`, and may change the other stacks as
described.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-- Skip `n` blocks, run `Cm` (block missing) or `Cp` (block there), restore. -/
def atBlockCode (stop mark : Sym A → Bool) (n : ℕ) (Cm Cp : Code A) : Code A :=
  .seq (skipIter stop mark n)
    (.seq (peekFlag .R mark) (.seq (.ite (fun r => r.flag 0) Cm Cp) (moveAll (.W 0) .R)))

/-- The postcondition of an inner code started in `c₂`: it keeps the concatenation of `W 0`
(reversed) and `R`, replaces `E` by `E'`, changes no other stack, and grows `W 0` by at most
`wx`. -/
def InnerPost (c₂ : MCfg A) (E' : List (Sym A)) (wx : ℕ) (c₃ : MCfg A) : Prop :=
  (c₃.stk (.W 0)).reverse ++ c₃.stk .R = (c₂.stk (.W 0)).reverse ++ c₂.stk .R ∧
  c₃.stk .E = E' ∧ (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .E → c₃.stk k = c₂.stk k) ∧
  c₃.size + (c₂.stk .E).length = c₂.size + E'.length ∧
  (c₃.stk (.W 0)).length ≤ (c₂.stk (.W 0)).length + wx

section AtBlock

variable {α : Type} {enc : α → List (Sym A)} {stop mark : Sym A → Bool} {d : α} {ins : Sym A}

theorem atBlock_sp (h : BlkSpec enc stop mark d ins) (bl : List α) (M : Sym A)
    (hM : mark M = true) (tail w0 e : List (Sym A)) (n : ℕ) (c : MCfg A)
    (hR : c.stk .R = (bl.map enc).flatten ++ M :: tail) (hW0 : c.stk (.W 0) = w0)
    (hE : c.stk .E = e) (Cm Cp : Code A) (cm : List (Sym A)) (cp : α → List (Sym A))
    (Tm Sm wm : ℕ) (Tp Sp' wp : α → ℕ) (hSm : c.size + cm.length ≤ Sm)
    (hSp : ∀ a, c.size + (cp a).length ≤ Sp' a)
    (hCm : bl.drop n = [] → ∀ c₂ : MCfg A, c₂.stk .R = M :: tail →
      (∀ k, k ≠ .R → k ≠ .W 0 → c₂.stk k = c.stk k) → c₂.size = c.size →
      Sp A Cm c₂ (InnerPost c₂ (cm ++ e) wm) Tm Sm)
    (hCp : ∀ a bl', bl.drop n = a :: bl' → ∀ c₂ : MCfg A,
      c₂.stk .R = enc a ++ ((bl'.map enc).flatten ++ M :: tail) →
      (∀ k, k ≠ .R → k ≠ .W 0 → c₂.stk k = c.stk k) → c₂.size = c.size →
      Sp A Cp c₂ (InnerPost c₂ (cp a ++ e) (wp a)) (Tp a) (Sp' a)) :
    Sp A (atBlockCode stop mark n Cm Cp) c
      (fun c' => c'.stk .R = w0.reverse ++ ((bl.map enc).flatten ++ M :: tail) ∧
        c'.stk (.W 0) = [] ∧
        (bl.drop n = [] → c'.stk .E = cm ++ e) ∧
        (∀ a bl', bl.drop n = a :: bl' → c'.stk .E = cp a ++ e) ∧
        (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .E → c'.stk k = c.stk k) ∧
        c'.size + e.length = c.size + (c'.stk .E).length)
      (11 * (((bl.take n).map enc).flatten).length + 18 * n + 5 * w0.length + 80 +
        Tm + 5 * wm + (Tp ((bl.drop n).headD d) + 5 * wp ((bl.drop n).headD d)))
      (max c.size (max Sm (Sp' ((bl.drop n).headD d)))) := by
  have hRW : (Stk.R : Stk A) ≠ .W 0 := by simp
  have hWR : (Stk.W 0 : Stk A) ≠ .R := by simp
  have hsk := skipIter_sp h bl M hM tail c hR n
  set TK := ((bl.take n).map enc).flatten with hTK
  have hfull : ((bl.take n).map enc).flatten ++ ((bl.drop n).map enc).flatten =
      (bl.map enc).flatten := flatten_take_drop enc bl n
  have hfin : ∀ (c₂ c₃ : MCfg A) (E' : List (Sym A)) (wx : ℕ),
      c₂.stk (.W 0) = TK.reverse ++ w0 → c₂.stk .R = ((bl.drop n).map enc).flatten ++ M :: tail →
      c₂.size = c.size → (∀ k, k ≠ .R → k ≠ .W 0 → c₂.stk k = c.stk k) →
      InnerPost c₂ E' wx c₃ →
      Sp A (moveAll (.W 0) .R) c₃
        (fun c₅ => c₅.stk .R = w0.reverse ++ ((bl.map enc).flatten ++ M :: tail) ∧
          c₅.stk (.W 0) = [] ∧ c₅.stk .E = E' ∧
          (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .E → c₅.stk k = c.stk k) ∧
          c₅.size + e.length = c.size + E'.length)
        (5 * (TK.length + w0.length + wx) + 8) c₃.size := by
    intro c₂ c₃ E' wx h2W h2R h2s h2o ⟨p1, p2, p3, p4, p5⟩
    have hm := moveAll_sp (.W 0 : Stk A) .R hWR _ c₃ rfl
    refine hm.mono (fun c₅ ⟨h5a, h5b⟩ => ⟨?_, ?_, ?_, ?_, ?_⟩) ?_ le_rfl
    · rw [h5a]
      simp only [Function.update_self]
      rw [p1, h2W, h2R, ← hfull]
      simp [hTK, List.map_take]
    · rw [h5a]; simp
    · rw [h5a]; simpa [Function.update_apply] using p2
    · intro k a1 a2 a3
      rw [h5a, Function.update_of_ne a1, Function.update_of_ne a2, p3 k a1 a2 a3, h2o k a1 a2]
    · have hE2 : (c₂.stk .E).length = e.length := by rw [h2o .E (by simp) (by simp), hE]
      rw [p2] at *
      omega
    · simp only [h2W, List.length_append, List.length_reverse] at p5
      omega
  unfold atBlockCode
  set Tm' := Tm + 5 * wm with hTm'
  set Tp' := Tp ((bl.drop n).headD d) + 5 * wp ((bl.drop n).headD d) with hTp'
  refine Sp.seq' (T₁ := 6 * TK.length + 18 * n + 1) (S₁ := c.size)
    (T₂ := 6 + (Tm' + Tp' + 1 + (5 * (TK.length + w0.length) + 8) + 1) + 1 + 0)
    (S₂ := max c.size (max Sm (Sp' ((bl.drop n).headD d))))
    (hsk.mono (fun c' h => h) le_rfl le_rfl) (fun c₁ ⟨h1a, h1b⟩ => ?_) ?_ ?_
  rotate_left
  · omega
  · simp only [max_le_iff, le_max_left, le_refl, and_self]
  have hR1 : c₁.stk .R = ((bl.drop n).map enc).flatten ++ M :: tail := by
    rw [h1a]; simp
  have hW01 : c₁.stk (.W 0) = TK.reverse ++ w0 := by rw [h1a]; simp [hW0, hTK]
  have hoth : ∀ k, k ≠ .R → k ≠ .W 0 → c₁.stk k = c.stk k := by
    intro k a b; rw [h1a]; simp [Function.update_apply, a, b]
  have hSmax : c.size ≤ max c.size (max Sm (Sp' ((bl.drop n).headD d))) := le_max_left _ _
  by_cases hd0 : bl.drop n = []
  · -- missing
    rw [hd0] at hR1
    simp only [List.map_nil, List.flatten_nil, List.nil_append] at hR1
    have hpk := peekFlag_sp .R mark c₁ M tail hR1
    refine Sp.seq' (T₁ := 6) (S₁ := c₁.size) (T₂ := Tm + 1 + (5 * (TK.length + w0.length +
        wm) + 8) + 1) (S₂ := max c.size (max Sm (Sp' ((bl.drop n).headD d))))
      (hpk.mono (fun c' h => h) (by omega) (by omega)) (fun c₂ ⟨h2a, h2b, h2c⟩ => ?_)
      (by omega) (by simp only [max_le_iff]; omega)
    have hR2 : c₂.stk .R = M :: tail := by rw [h2a]; exact hR1
    have hW2 : c₂.stk (.W 0) = TK.reverse ++ w0 := by rw [h2a]; exact hW01
    have ho2 : ∀ k, k ≠ .R → k ≠ .W 0 → c₂.stk k = c.stk k := by
      intro k a1 a2; rw [h2a]; exact hoth k a1 a2
    have hs2 : c₂.size = c.size := by omega
    have hite : Sp A (.ite (fun r => r.flag 0) Cm Cp) c₂ (InnerPost c₂ (cm ++ e) wm)
        (Tm + 1) Sm := by
      refine Sp.ite (T := Tm) (S := Sm) (fun _ => hCm hd0 c₂ hR2 ho2 hs2) (fun hf => ?_)
      simp [h2b, hM] at hf
    refine Sp.seq' (T₁ := Tm + 1) (S₁ := Sm) (T₂ := 5 * (TK.length + w0.length + wm) + 8)
      (S₂ := max c.size (max Sm (Sp' ((bl.drop n).headD d)))) hite (fun c₃ hP => ?_)
      (by omega) (by simp only [max_le_iff]; omega)
    refine ((hfin c₂ c₃ (cm ++ e) wm hW2 (by rw [hR2, hd0]; simp) hs2 ho2 hP).mono ?_ le_rfl ?_)
    · rintro c₅ ⟨q1, q2, q3, q4, q5⟩
      exact ⟨q1, q2, fun _ => q3, fun a bl' h' => by rw [hd0] at h'; simp at h', q4,
        by rw [q3]; exact q5⟩
    · have := hP.2.2.2.1
      have hE2 : (c₂.stk .E).length = e.length := by rw [ho2 .E (by simp) (by simp), hE]
      simp only [List.length_append] at this
      omega
  · -- present
    obtain ⟨a, bl', hd⟩ : ∃ a bl', bl.drop n = a :: bl' := by
      cases h' : bl.drop n with
      | nil => exact absurd h' hd0
      | cons a bl' => exact ⟨a, bl', rfl⟩
    obtain ⟨x', xs, hx⟩ : ∃ x' xs, enc a = x' :: xs := List.exists_cons_of_ne_nil (h.ne_nil a)
    have hga : (bl.drop n).headD d = a := by rw [hd]; rfl
    have e1 : Tp ((bl.drop n).headD d) = Tp a := by rw [hga]
    have e2 : wp ((bl.drop n).headD d) = wp a := by rw [hga]
    have e3 : Sp' ((bl.drop n).headD d) = Sp' a := by rw [hga]
    rw [hd] at hR1
    have hR1' : c₁.stk .R = x' :: (xs ++ ((bl'.map enc).flatten ++ M :: tail)) := by
      rw [hR1]; simp [hx]
    have hpk := peekFlag_sp .R mark c₁ x' _ hR1'
    have hxn := h.nomark a x' (by simp [hx])
    refine Sp.seq' (T₁ := 6) (S₁ := c₁.size) (T₂ := Tp a + 1 + (5 * (TK.length + w0.length +
        wp a) + 8) + 1) (S₂ := max c.size (max Sm (Sp' ((bl.drop n).headD d))))
      (hpk.mono (fun c' h => h) (by omega) (by omega)) (fun c₂ ⟨h2a, h2b, h2c⟩ => ?_)
      (by omega) (by simp only [max_le_iff]; omega)
    have hR2 : c₂.stk .R = enc a ++ ((bl'.map enc).flatten ++ M :: tail) := by
      rw [h2a, hR1]; simp
    have hW2 : c₂.stk (.W 0) = TK.reverse ++ w0 := by rw [h2a]; exact hW01
    have ho2 : ∀ k, k ≠ .R → k ≠ .W 0 → c₂.stk k = c.stk k := by
      intro k a1 a2; rw [h2a]; exact hoth k a1 a2
    have hs2 : c₂.size = c.size := by omega
    have hite : Sp A (.ite (fun r => r.flag 0) Cm Cp) c₂ (InnerPost c₂ (cp a ++ e) (wp a))
        (Tp a + 1) (Sp' a) := by
      refine Sp.ite (T := Tp a) (S := Sp' a) (fun hf => ?_) (fun _ => hCp a bl' hd c₂ hR2 ho2 hs2)
      simp [h2b, hxn] at hf
    refine Sp.seq' (T₁ := Tp a + 1) (S₁ := Sp' a) (T₂ := 5 * (TK.length + w0.length + wp a) + 8)
      (S₂ := max c.size (max Sm (Sp' ((bl.drop n).headD d)))) hite (fun c₃ hP => ?_)
      (by omega) (by simp only [max_le_iff]; omega)
    have hR2' : c₂.stk .R = ((bl.drop n).map enc).flatten ++ M :: tail := by
      rw [hR2, hd]; simp
    refine ((hfin c₂ c₃ (cp a ++ e) (wp a) hW2 hR2' hs2 ho2 hP).mono ?_ le_rfl ?_)
    · rintro c₅ ⟨q1, q2, q3, q4, q5⟩
      refine ⟨q1, q2, fun h0 => by rw [hd] at h0; simp at h0, fun a' bl'' h' => ?_, q4,
        by rw [q3]; exact q5⟩
      rw [hd] at h'
      obtain ⟨rfl, rfl⟩ := List.cons.inj h'
      exact q3
    · have := hP.2.2.2.1
      have := hSp a
      have hE2 : (c₂.stk .E).length = e.length := by rw [ho2 .E (by simp) (by simp), hE]
      simp only [List.length_append] at *
      omega

end AtBlock

/-! ### The array length -/

theorem iterate_incr (n : ℕ) : incr^[n] [] = Nat.bits n := by
  induction n with
  | zero => simp [Nat.zero_bits]
  | succ n ih => rw [Function.iterate_succ_apply', ih, bits_succ]

theorem length_bits_le (n : ℕ) : (Nat.bits n).length ≤ n := by
  calc (Nat.bits n).length = Nat.size n := Nat.size_eq_bits_len n
    _ ≤ n := Nat.size_le.2 (Nat.lt_two_pow_self (n := n))

theorem length_le_flatten (l : List ℤ) :
    l.length ≤ ((l.map (encInt A)).flatten).length := by
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.length_append,
      length_encInt]
    omega

/-- Count the entries of the list at the head of `R` and push the length on `E`. -/
def lenPres : Code A :=
  .seq (peekFlag .R fun x => !isEndL x)
    (.seq lenLoop (.seq (moveAll (.W 2) (.W 3)) (.seq (pushList .E [.pos]) (moveAll (.W 3) .E))))

theorem lenPres_sp (a : List ℤ) (R' : List (Sym A)) (c₂ : MCfg A)
    (hR : c₂.stk .R = encList A a ++ R') (hW2 : c₂.stk (.W 2) = []) (hW3 : c₂.stk (.W 3) = []) :
    Sp A lenPres c₂
      (InnerPost c₂ (encInt A (a.length : ℤ) ++ c₂.stk .E) ((a.map (encInt A)).flatten).length)
      (6 * ((a.map (encInt A)).flatten).length + 90 * a.length + 40)
      (c₂.size + 2 * a.length + 3) := by
  have hne32 : (Stk.W 2 : Stk A) ≠ .W 3 := by simp
  have hne3E : (Stk.W 3 : Stk A) ≠ .E := by simp
  have hRa : c₂.stk .R = (a.map (encInt A)).flatten ++ .endL :: R' := by
    rw [hR]; simp [encList]
  have hlenb : (Nat.bits a.length).length ≤ a.length := length_bits_le a.length
  have hfa : a.length ≤ ((a.map (encInt A)).flatten).length := length_le_flatten a
  unfold lenPres
  have hpk : Sp A (peekFlag .R fun x => !isEndL x) c₂
      (fun c' => c'.stk = c₂.stk ∧ c'.reg.flag 0 = decide (a ≠ []) ∧ c'.size = c₂.size) 6
      c₂.size := by
    rcases hl : a with _ | ⟨z', l''⟩
    · rw [hl] at hRa
      have hR1' : c₂.stk .R = .endL :: R' := by simpa using hRa
      refine (peekFlag_sp .R _ c₂ .endL R' hR1').mono (fun c' ⟨a, b, d⟩ => ⟨a, ?_, d⟩)
        (by omega) le_rfl
      simp [b, isEndL]
    · obtain ⟨x, xs, hx⟩ : ∃ x xs, encInt A z' = x :: xs :=
        List.exists_cons_of_ne_nil (scalarBlk.ne_nil z')
      rw [hl] at hRa
      have hR1' : c₂.stk .R = x :: (xs ++ ((l''.map (encInt A)).flatten ++ .endL :: R')) := by
        rw [hRa]; simp [hx]
      have := encInt_cell_not_endL (A := A) z' x (by simp [hx])
      refine (peekFlag_sp .R _ c₂ x _ hR1').mono (fun c' ⟨a, b, d⟩ => ⟨a, ?_, d⟩)
        (by omega) le_rfl
      simp [b, this.1]
  refine Sp.seq' (T₁ := 6) (S₁ := c₂.size) (T₂ := 6 * ((a.map (encInt A)).flatten).length +
      90 * a.length + 32) (S₂ := c₂.size + 2 * a.length + 3) hpk (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_)
    (by omega) (by simp only [max_le_iff]; omega)
  have hlp := lenLoop_sp R' a [] c₁ (c₁.stk (.W 0)) (by rw [h1a]; exact hRa) rfl
    (by rw [h1a]; simpa using hW2) (by rw [h1a]; exact hW3) h1b
  rw [iterate_incr] at hlp
  simp only [List.count_nil, List.length_nil] at hlp
  have hstage : ∀ c₃ : MCfg A, (c₃.stk .R = .endL :: R' ∧
      c₃.stk (.W 0) = ((a.map (encInt A)).flatten).reverse ++ c₁.stk (.W 0) ∧
      c₃.stk (.W 2) = (Nat.bits a.length).map (bitSym A) ∧ c₃.stk (.W 3) = [] ∧
      (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 2 → k ≠ .W 3 → c₃.stk k = c₁.stk k) ∧
      c₃.size + 0 = c₁.size + (Nat.bits a.length).length) →
      Sp A (.seq (moveAll (.W 2) (.W 3)) (.seq (pushList .E [.pos]) (moveAll (.W 3) .E))) c₃
        (InnerPost c₂ (encInt A (a.length : ℤ) ++ c₂.stk .E) ((a.map (encInt A)).flatten).length)
        ((5 * (Nat.bits a.length).length + 8) + (3 + (5 * (Nat.bits a.length).length + 8) + 1) + 1)
        (c₂.size + 2 * a.length + 3) := by
    rintro c₃ ⟨h3R, h3W0, h3W2, h3W3, h3o, h3s⟩
    have hm1 := moveAll_sp (.W 2 : Stk A) (.W 3) hne32 _ c₃ h3W2
    set L := (Nat.bits a.length).length with hL
    refine Sp.seq' (T₁ := 5 * L + 8) (S₁ := c₃.size) (T₂ := 3 + (5 * L + 8) + 1)
      (S₂ := c₂.size + 2 * a.length + 3)
      (hm1.mono (fun c' h => h) (by simp [hL]) (by omega))
      (fun c₄ ⟨h4a, h4b⟩ => ?_) le_rfl (by simp only [max_le_iff]; omega)
    have hpush := pushList_sp (.E : Stk A) [.pos] c₄
    refine Sp.seq' (T₁ := 3) (S₁ := c₄.size + 1) (T₂ := 5 * L + 8)
      (S₂ := c₂.size + 2 * a.length + 3) (hpush.mono (fun c' h => h) le_rfl le_rfl)
      (fun c₅ ⟨h5a, h5b⟩ => ?_) le_rfl (by simp only [max_le_iff]; omega)
    have hW35 : c₅.stk (.W 3) = ((Nat.bits a.length).map (bitSym A)).reverse := by
      rw [h5a, h4a]; simp [h3W3]
    have hm3 := moveAll_sp (.W 3 : Stk A) .E hne3E _ c₅ hW35
    have h5b' : c₅.size = c₄.size + 1 := by simpa using h5b
    have hsz5 : c₅.size ≤ c₂.size + 2 * a.length + 3 := by omega
    refine hm3.mono (fun c₆ ⟨h6a, h6b⟩ => ?_) (by simp [hL]) hsz5
    have hE2 : c₃.stk .E = c₂.stk .E := by
      rw [h3o .E (by simp) (by simp) (by simp) (by simp), h1a]
    have hW02 : c₃.stk (.W 0) = ((a.map (encInt A)).flatten).reverse ++ c₂.stk (.W 0) := by
      rw [h3W0, h1a]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h6a, h5a, h4a]
      simp [Function.update_apply, h3R, hW02, hRa, List.reverse_append]
    · rw [h6a, h5a, h4a]
      simp [Function.update_apply, hE2, encInt_eq, signSym]
    · intro k a1 a2 a3
      rw [h6a, h5a, h4a]
      by_cases hk2 : k = .W 2
      · subst hk2; simp [Function.update_apply, hW2]
      · by_cases hk3 : k = .W 3
        · subst hk3; simp [Function.update_apply, hW3]
        · simp [Function.update_apply, a1, a2, a3, hk2, hk3, h3o k a1 a2 hk2 hk3, h1a]
    · have hlenE : (encInt A (a.length : ℤ)).length = L + 1 := by simp [encInt_eq, hL]
      rw [List.length_append, hlenE]
      omega
    · rw [h6a, h5a, h4a]
      simp [Function.update_apply, hW02] <;> omega
  refine Sp.seq' (T₁ := 6 * ((a.map (encInt A)).flatten).length + 80 * a.length + 1)
    (S₁ := c₁.size + (Nat.bits a.length).length + a.length + 1)
    (T₂ := (5 * (Nat.bits a.length).length + 8) + (3 + (5 * (Nat.bits a.length).length + 8) + 1)
      + 1) (S₂ := c₂.size + 2 * a.length + 3) (hlp.mono (fun c' h => h) le_rfl le_rfl) hstage
    (by omega) (by simp only [max_le_iff]; omega)

/-- Push the length of array `arr`. -/
def lenCode' (arr : ℕ) : Code A :=
  .seq (moveThrough .R (.W 0) isEndL)
    (atBlockCode isEndL isEndF arr (pushList .E [.pos]) lenPres)

theorem pushPos_inner (c₂ : MCfg A) (e : List (Sym A)) (hE : c₂.stk .E = e) :
    Sp A (pushList .E [.pos]) c₂ (InnerPost c₂ ([.pos] ++ e) 0) 3 (c₂.size + 1) := by
  refine (pushList_sp .E [(.pos : Sym A)] c₂).mono (fun c' ⟨h1, h2⟩ => ?_) le_rfl le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; simp
  · rw [h1]; simp [hE]
  · intro k a1 a2 a3; rw [h1]; simp [Function.update_apply, a3]
  · rw [h2, hE]; simp only [List.length_append, List.length_singleton]; omega
  · rw [h1]; simp

theorem lenCode_sp (arr : ℕ) (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (c : MCfg A)
    (h : RepE A ctx fr es c) :
    Sp A (lenCode' arr) c (RepE A ctx fr (((fr.getAr arr).length : ℤ) :: es))
      (6 * ((fr.sc.map (encInt A)).flatten).length + 9 + 1 +
        (11 * (((fr.ar.take arr).map (encList A)).flatten).length + 18 * arr +
          5 * (encList A fr.sc).length + 80 + 3 +
          (6 * (((fr.getAr arr).map (encInt A)).flatten).length + 90 * (fr.getAr arr).length + 40 +
            5 * (((fr.getAr arr).map (encInt A)).flatten).length)) + 1)
      (c.size + 2 * (fr.getAr arr).length + 3) := by
  have hRW : (Stk.R : Stk A) ≠ .W 0 := by simp
  have hR : c.stk .R = encFrame A fr := h.1
  have hW0 : c.stk (.W 0) = [] := h.2.2.2.1 0
  have hW2 : c.stk (.W 2) = [] := h.2.2.2.1 2
  have hW3 : c.stk (.W 3) = [] := h.2.2.2.1 3
  have hR0 : c.stk .R = (fr.sc.map (encInt A)).flatten ++ .endL ::
      ((fr.ar.map (encList A)).flatten ++ [.endF]) := by rw [hR, encFrame_eq]
  have hmu := moveThrough_sp (.R : Stk A) (.W 0) hRW isEndL (fr.sc.map (encInt A)).flatten
    (fun y hy => (flatten_cell_not_endL fr.sc y hy).1) .endL (by simp [isEndL]) _ c hR0
  have hga : fr.getAr arr = (fr.ar.drop arr).headD [] := getAr_eq_headD fr arr
  unfold lenCode'
  rw [hga]
  set cs := ((fr.sc.map (encInt A)).flatten).length with hcs
  set TK := (((fr.ar.take arr).map (encList A)).flatten).length with hTK
  set a₀ := (fr.ar.drop arr).headD [] with ha₀
  refine Sp.seq' (T₁ := 6 * cs + 9) (S₁ := c.size)
    (T₂ := 11 * TK + 18 * arr + 5 * (encList A fr.sc).length + 80 + 3 +
      (6 * ((a₀.map (encInt A)).flatten).length + 90 * a₀.length + 40 +
        5 * ((a₀.map (encInt A)).flatten).length))
    (S₂ := c.size + 2 * a₀.length + 3) (hmu.mono (fun c' h => h) le_rfl le_rfl)
    (fun c₁ ⟨h1a, h1b⟩ => ?_) (by omega) (by simp only [max_le_iff]; omega)
  have hR1 : c₁.stk .R = (fr.ar.map (encList A)).flatten ++ Sym.endF :: [] := by
    rw [h1a]; simp
  have hW01 : c₁.stk (.W 0) = (encList A fr.sc).reverse := by
    rw [h1a]; simp [hW0, encList]
  have hE1 : c₁.stk .E = (es.map (encInt A)).flatten := by
    rw [h1a]; simpa using h.2.2.1
  have hW21 : c₁.stk (.W 2) = [] := by rw [h1a]; simpa using hW2
  have hW31 : c₁.stk (.W 3) = [] := by rw [h1a]; simpa using hW3
  have hCm : fr.ar.drop arr = [] → ∀ c₂ : MCfg A, c₂.stk .R = Sym.endF :: [] →
      (∀ k, k ≠ .R → k ≠ .W 0 → c₂.stk k = c₁.stk k) → c₂.size = c₁.size →
      Sp A (pushList .E [.pos]) c₂ (InnerPost c₂ ([.pos] ++ (es.map (encInt A)).flatten) 0) 3
        (c₁.size + 1) := fun _ c₂ _ ho2 hs2 =>
    (pushPos_inner c₂ _ (by rw [ho2 .E (by simp) (by simp)]; exact hE1)).mono
      (fun _ h => h) le_rfl (by omega)
  have hCp : ∀ (a : List ℤ) (bl' : List (List ℤ)), fr.ar.drop arr = a :: bl' →
      ∀ c₂ : MCfg A, c₂.stk .R = encList A a ++ ((bl'.map (encList A)).flatten ++
        Sym.endF :: []) → (∀ k, k ≠ .R → k ≠ .W 0 → c₂.stk k = c₁.stk k) →
      c₂.size = c₁.size →
      Sp A lenPres c₂ (InnerPost c₂ (encInt A (a.length : ℤ) ++ (es.map (encInt A)).flatten)
        ((a.map (encInt A)).flatten).length)
        (6 * ((a.map (encInt A)).flatten).length + 90 * a.length + 40)
        (c₁.size + 2 * a.length + 3) := by
    intro a bl' _ c₂ hR2 ho2 hs2
    have hE2 : c₂.stk .E = (es.map (encInt A)).flatten := by
      rw [ho2 .E (by simp) (by simp)]; exact hE1
    have := lenPres_sp a _ c₂ hR2 (by rw [ho2 (.W 2) (by simp) (by simp)]; exact hW21)
      (by rw [ho2 (.W 3) (by simp) (by simp)]; exact hW31)
    rw [hE2] at this
    exact this.mono (fun _ h => h) le_rfl (by omega)
  have hat := atBlock_sp (listBlk (A := A)) fr.ar (.endF : Sym A) (by simp [isEndF]) []
    (encList A fr.sc).reverse (es.map (encInt A)).flatten arr c₁ hR1 hW01 hE1
    (pushList .E [.pos]) lenPres [.pos] (fun a => encInt A (a.length : ℤ)) 3 (c₁.size + 1) 0
    (fun a => 6 * ((a.map (encInt A)).flatten).length + 90 * a.length + 40)
    (fun a => c₁.size + 2 * a.length + 3) (fun a => ((a.map (encInt A)).flatten).length)
    (by simp) (fun a => by
      have := length_bits_le a.length
      simp [encInt_eq]; omega)
    hCm hCp
  simp only [← ha₀, List.length_reverse] at hat
  refine hat.mono (fun c' ⟨q1, q2, q3, q4, q5, q6⟩ => ?_) (by omega)
    (by simp only [max_le_iff]; omega)
  refine h.of_stk ?_ ?_ ?_
  · rw [q1, encFrame_eq]; simp [encList]
  · by_cases hd0 : fr.ar.drop arr = []
    · have := q3 hd0
      simp [ha₀, hd0, encInt_zero, this]
    · obtain ⟨a, bl', hd⟩ : ∃ a bl', fr.ar.drop arr = a :: bl' := by
        cases h' : fr.ar.drop arr with
        | nil => exact absurd h' hd0
        | cons a bl' => exact ⟨a, bl', rfl⟩
      have := q4 a bl' hd
      simp [ha₀, hd, this]
  · intro k hkR hkE
    by_cases hk0 : k = .W 0
    · subst hk0; rw [q2, hW0]
    · rw [q5 k hkR hk0 hkE, h1a]; simp [Function.update_apply, hkR, hk0]

theorem exists_len_bound (arr : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (c : MCfg A), RepE A ctx fr es c →
      Sp A code c (RepE A ctx fr (((fr.getAr arr).length : ℤ) :: es))
        (C * (fr.size + 1)) (c.size + C * (fr.size + 1)) := by
  refine ⟨lenCode' arr, 18 * arr + 300, fun ctx fr es c h => ?_⟩
  have hcs : ((fr.sc.map (encInt A)).flatten).length ≤ fr.size := by
    have := length_encList A fr.sc
    simp only [encList, List.length_append, List.length_singleton] at this
    unfold Frame.size; omega
  have hsc : (encList A fr.sc).length ≤ fr.size := by
    rw [length_encList]; unfold Frame.size; omega
  have hLa := cells_getAr_le (A := A) fr arr
  have hlen := Frame.length_getAr_le fr arr
  have hTK : (((fr.ar.take arr).map (encList A)).flatten).length ≤ fr.size := by
    rw [length_flatten_map_encList]
    have := List.take_append_drop arr fr.ar
    have h2 : ((fr.ar.take arr).map Frame.listSize).sum ≤ (fr.ar.map Frame.listSize).sum := by
      calc ((fr.ar.take arr).map Frame.listSize).sum
          ≤ ((fr.ar.take arr).map Frame.listSize).sum +
            ((fr.ar.drop arr).map Frame.listSize).sum := Nat.le_add_right _ _
        _ = (fr.ar.map Frame.listSize).sum := by
          conv_rhs => rw [← this]
          simp
    unfold Frame.size; omega
  refine (lenCode_sp arr ctx fr es c h).mono (fun c' h => h) ?_ ?_
  · nlinarith [Nat.zero_le (arr * fr.size)]
  · nlinarith [Nat.zero_le (arr * fr.size)]

end Compile

end IntegerFactorization.Model
