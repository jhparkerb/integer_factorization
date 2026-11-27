import IntegerFactorization.Model.Compile.DupPass

/-!
# Positioning without padding

`skipIter stop mark n`: move up to `n` blocks from `R` to `W 0`; when the mark is reached, stop
(nothing is inserted, so the frame is not changed).
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

section Skip

variable {α : Type} {enc : α → List (Sym A)} {stop mark : Sym A → Bool} {d : α} {ins : Sym A}

/-- One round: if the head of `R` is the mark, do nothing; else move one block to `W 0`. -/
def skipRound (stop mark : Sym A → Bool) : Code A :=
  .seq (peekFlag .R mark) (.ite (fun r => r.flag 0) (.op id) (moveThrough .R (.W 0) stop))

theorem skipRound_sp (h : BlkSpec enc stop mark d ins) (bl : List α) (M : Sym A)
    (hM : mark M = true) (tail : List (Sym A)) (c : MCfg A)
    (hR : c.stk .R = (bl.map enc).flatten ++ M :: tail) :
    Sp A (skipRound stop mark) c
      (fun c' => c'.stk = Function.update (Function.update c.stk .R
          (((bl.drop 1).map enc).flatten ++ M :: tail)) (.W 0)
          ((((bl.take 1).map enc).flatten).reverse ++ c.stk (.W 0)) ∧ c'.size = c.size)
      (6 * (((bl.take 1).map enc).flatten).length + 17) c.size := by
  have hRW : (Stk.R : Stk A) ≠ .W 0 := by simp
  unfold skipRound
  cases bl with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, List.nil_append] at hR
    have hp := peekFlag_sp .R mark c M tail hR
    refine Sp.seq (T₁ := 6) (T₂ := 1 + 1) (S₁ := c.size) (S₂ := c.size)
      (hp.mono (fun c' h => h) (by omega) le_rfl)
      (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_) |>.mono (fun c' h => h) (by simp) (by simp)
    refine (Sp.ite (T := 1) (S := c.size) ?_ ?_).mono (fun c' h => h) le_rfl le_rfl
    · intro _
      refine (Sp.op id c₁).mono (fun c' hc' => ?_) le_rfl (by omega)
      subst hc'
      refine ⟨?_, by simpa using h1c⟩
      have e : Function.update (Function.update c.stk .R (M :: tail)) (.W 0) (c.stk (.W 0)) =
          c.stk := by rw [← hR, Function.update_eq_self, Function.update_eq_self]
      show c₁.stk = _
      simp only [List.drop_nil, List.map_nil, List.flatten_nil, List.nil_append,
        List.take_nil, List.reverse_nil, h1a]
      exact e.symm
    · intro hf
      simp [h1b, hM] at hf
  | cons a bl' =>
    obtain ⟨ys, s, hys, hys1, hs1⟩ := h.blk a
    obtain ⟨x, xs, hx⟩ : ∃ x xs, enc a = x :: xs := List.exists_cons_of_ne_nil (h.ne_nil a)
    have hxmark : mark x = false := h.nomark a x (by simp [hx])
    have hR' : c.stk .R = x :: (xs ++ ((bl'.map enc).flatten ++ M :: tail)) := by
      rw [hR]; simp [hx]
    have hp := peekFlag_sp .R mark c x _ hR'
    have hR2 : c.stk .R = ys ++ s :: ((bl'.map enc).flatten ++ M :: tail) := by
      rw [hR]; simp [hys]
    refine Sp.seq (T₁ := 6) (T₂ := 6 * ys.length + 10) (S₁ := c.size) (S₂ := c.size)
      (hp.mono (fun c' h => h) (by omega) le_rfl)
      (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_) |>.mono (fun c' h => h) ?_ (by simp)
    · refine (Sp.ite (T := 6 * ys.length + 9) (S := c.size) ?_ ?_).mono (fun c' h => h)
        (by omega) le_rfl
      · intro hf
        simp [h1b, hxmark] at hf
      · intro _
        have hm := moveThrough_sp (.R : Stk A) (.W 0) hRW stop ys hys1 s hs1 _ c₁
          (by rw [h1a]; exact hR2)
        refine hm.mono (fun c' ⟨h2a, h2b⟩ => ⟨?_, by omega⟩) le_rfl (by omega)
        rw [h2a, h1a]
        simp [hys]
    · simp [hys]; omega

/-- `n` rounds of `skipRound`. -/
def skipIter (stop mark : Sym A → Bool) : ℕ → Code A
  | 0 => .op id
  | n + 1 => .seq (skipIter stop mark n) (skipRound stop mark)

theorem skipIter_sp (h : BlkSpec enc stop mark d ins) (bl : List α) (M : Sym A)
    (hM : mark M = true) (tail : List (Sym A)) (c : MCfg A)
    (hR : c.stk .R = (bl.map enc).flatten ++ M :: tail) :
    ∀ n : ℕ, Sp A (skipIter stop mark n) c
      (fun c' => c'.stk = Function.update (Function.update c.stk .R
          (((bl.drop n).map enc).flatten ++ M :: tail)) (.W 0)
          ((((bl.take n).map enc).flatten).reverse ++ c.stk (.W 0)) ∧ c'.size = c.size)
      (6 * (((bl.take n).map enc).flatten).length + 18 * n + 1) c.size := by
  have hRW : (Stk.R : Stk A) ≠ .W 0 := by simp
  intro n
  induction n with
  | zero =>
    refine (Sp.op id c).mono (fun c' hc' => ?_) (by simp) le_rfl
    subst hc'
    refine ⟨?_, rfl⟩
    simp only [List.drop_zero, List.take_zero, List.map_nil, List.flatten_nil, List.reverse_nil,
      List.nil_append]
    rw [← hR, Function.update_eq_self, Function.update_eq_self]
  | succ n ih =>
    have hq : Sp A (skipIter stop mark (n + 1)) c
        (fun c' => c'.stk = Function.update (Function.update c.stk .R
          (((bl.drop (n + 1)).map enc).flatten ++ M :: tail)) (.W 0)
          ((((bl.take (n + 1)).map enc).flatten).reverse ++ c.stk (.W 0)) ∧ c'.size = c.size)
        (6 * (((bl.take n).map enc).flatten).length + 18 * n + 1 +
          (6 * ((((bl.drop n).take 1).map enc).flatten).length + 17) + 1)
        (max c.size c.size) :=
      Sp.seq (T₁ := 6 * (((bl.take n).map enc).flatten).length + 18 * n + 1)
        (T₂ := 6 * ((((bl.drop n).take 1).map enc).flatten).length + 17)
        (S₂ := c.size) ih (fun c₁ ⟨h1a, h1b⟩ => by
          have hR1 : c₁.stk .R = (((bl.drop n).map enc).flatten) ++ M :: tail := by
            rw [h1a]; simp
          have hr := skipRound_sp h (bl.drop n) M hM tail c₁ hR1
          refine hr.mono (fun c' ⟨h2a, h2b⟩ => ⟨?_, by omega⟩) le_rfl (by omega)
          rw [h2a, h1a, update_update_update _ hRW]
          simp only [List.drop_drop, List.take_add, List.map_append, List.flatten_append,
            List.reverse_append, List.append_assoc, Function.update_self]
          )
    refine hq.mono (fun c' h => h) ?_ (by simp)
    have : (bl.take (n + 1)) = bl.take n ++ (bl.drop n).take 1 := by
      rw [← List.take_add]
    rw [this]
    simp only [List.map_append, List.flatten_append, List.length_append]
    omega

end Skip

theorem RepE.of_stk {ctx : List (Sym A)} {fr : Frame} {es : List ℤ} {c : MCfg A}
    (h : RepE A ctx fr es c) {fr' : Frame} {es' : List ℤ} {c' : MCfg A}
    (hR : c'.stk .R = encFrame A fr') (hE : c'.stk .E = (es'.map (encInt A)).flatten)
    (hrest : ∀ k, k ≠ .R → k ≠ .E → c'.stk k = c.stk k) : RepE A ctx fr' es' c' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨hR, ?_, hE, ?_, ?_, ?_, ?_⟩
  · rw [hrest .L (by simp) (by simp), h2]
  · intro i; rw [hrest (.W i) (by simp) (by simp), h4 i]
  · intro i
    rw [hrest (.aL i) (by simp) (by simp), hrest (.aR i) (by simp) (by simp)]
    exact h5 i
  · rw [hrest .out (by simp) (by simp), h6]
  · rw [hrest .inp (by simp) (by simp), h7]

theorem flatten_take_drop {α : Type} (enc : α → List (Sym A)) (l : List α) (x : ℕ) :
    ((l.take x).map enc).flatten ++ ((l.drop x).map enc).flatten = (l.map enc).flatten := by
  rw [← List.flatten_append, ← List.map_append, List.take_append_drop]

section Copy

variable {α : Type} {enc : α → List (Sym A)} {stop mark : Sym A → Bool} {d : α} {ins : Sym A}

/-- Copy block number `n` of a block sequence on `R` onto `E` without changing `R` (the
default block if there are fewer blocks). The content of `W 0` below is moved back onto `R`. -/
def copyCode (stop mark : Sym A → Bool) (ins : Sym A) (n : ℕ) : Code A :=
  .seq (skipIter stop mark n)
    (.seq (peekFlag .R mark)
      (.seq (.ite (fun r => r.flag 0) (pushList .E [ins])
          (.seq (dupThrough .R (.W 0) (.W 1) stop) (moveAll (.W 1) .E)))
        (moveAll (.W 0) .R)))

theorem copyCode_sp (h : BlkSpec enc stop mark d ins) (bl : List α) (M : Sym A)
    (hM : mark M = true) (tail w0 e : List (Sym A)) (n : ℕ) (c : MCfg A)
    (hR : c.stk .R = (bl.map enc).flatten ++ M :: tail) (hW0 : c.stk (.W 0) = w0)
    (hW1 : c.stk (.W 1) = []) (hE : c.stk .E = e) :
    Sp A (copyCode stop mark ins n) c
      (fun c' => c'.stk .R = w0.reverse ++ ((bl.map enc).flatten ++ M :: tail) ∧
        c'.stk (.W 0) = [] ∧ c'.stk (.W 1) = [] ∧
        c'.stk .E = enc ((bl.drop n).headD d) ++ e ∧
        (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 1 → k ≠ .E → c'.stk k = c.stk k) ∧
        c'.size = c.size + (enc ((bl.drop n).headD d)).length)
      (11 * (((bl.take n).map enc).flatten).length +
        18 * (enc ((bl.drop n).headD d)).length + 18 * n + 5 * w0.length + 60)
      (c.size + (enc ((bl.drop n).headD d)).length) := by
  have hRW : (Stk.R : Stk A) ≠ .W 0 := by simp
  have hWR : (Stk.W 0 : Stk A) ≠ .R := by simp
  have hRW1 : (Stk.R : Stk A) ≠ .W 1 := by simp
  have hW0W1 : (Stk.W 0 : Stk A) ≠ .W 1 := by simp
  have hW1E : (Stk.W 1 : Stk A) ≠ .E := by simp
  have hsk := skipIter_sp h bl M hM tail c hR n
  set TK := ((bl.take n).map enc).flatten with hTK
  have hfull : ((bl.take n).map enc).flatten ++ ((bl.drop n).map enc).flatten =
      (bl.map enc).flatten := flatten_take_drop enc bl n
  set La := (enc ((bl.drop n).headD d)).length with hLa
  unfold copyCode
  refine Sp.seq (T₁ := 6 * TK.length + 18 * n + 1) (S₁ := c.size) (S₂ := c.size + La)
    (T₂ := 5 * TK.length + 18 * La + 5 * w0.length + 50)
    (hsk.mono (fun c' h => h) le_rfl le_rfl) (fun c₁ ⟨h1a, h1b⟩ => ?_) |>.mono
    (fun c' h => h) (by omega) (by simp)
  have hR1 : c₁.stk .R = ((bl.drop n).map enc).flatten ++ M :: tail := by
    rw [h1a]; simp
  have hW01 : c₁.stk (.W 0) = TK.reverse ++ w0 := by rw [h1a]; simp [hW0, hTK]
  have hW11 : c₁.stk (.W 1) = [] := by rw [h1a]; simpa using hW1
  have hoth : ∀ k, k ≠ .R → k ≠ .W 0 → c₁.stk k = c.stk k := by
    intro k a b; rw [h1a]; simp [Function.update_apply, a, b]
  have hE1 : c₁.stk .E = e := by rw [hoth .E (by simp) (by simp)]; exact hE
  rcases hd : bl.drop n with _ | ⟨a, bl'⟩
  · -- the block does not exist
    have hg : (bl.drop n).headD d = d := by rw [hd]; rfl
    have hLa1 : La = 1 := by rw [hLa, hg, h.hins]; rfl
    rw [hd] at hR1
    simp only [List.map_nil, List.flatten_nil, List.nil_append] at hR1
    have hpk := peekFlag_sp .R mark c₁ M tail hR1
    refine Sp.seq (T₁ := 6) (S₁ := c₁.size) (S₂ := c.size + La)
      (T₂ := 5 * TK.length + 18 * La + 5 * w0.length + 43)
      (hpk.mono (fun c' h => h) (by omega) (by omega)) (fun c₂ ⟨h2a, h2b, h2c⟩ => ?_) |>.mono
      (fun c' h => h) (by omega) (by simp only [max_le_iff]; omega)
    have hite : Sp A (.ite (fun r => r.flag 0) (pushList .E [ins])
        (.seq (dupThrough .R (.W 0) (.W 1) stop) (moveAll (.W 1) .E))) c₂
        (fun c₃ => c₃.stk = Function.update c₂.stk .E ([ins] ++ c₂.stk .E) ∧
          c₃.size = c₂.size + 1) (3 + 1) (c₂.size + 1) := by
      refine Sp.ite (T := 3) (S := c₂.size + 1) ?_ ?_
      · intro _
        exact (pushList_sp .E [ins] c₂).mono (fun c' ⟨a, b⟩ => ⟨a, by simpa using b⟩)
          (by simp) (by simp)
      · intro hf
        simp [h2b, hM] at hf
    refine Sp.seq (T₁ := 3 + 1) (S₁ := c₂.size + 1) (T₂ := 5 * TK.length + 5 * w0.length + 8)
      (S₂ := c.size + La)
      (hite.mono (fun c' h => h) le_rfl le_rfl) (fun c₃ ⟨h3a, h3b⟩ => ?_) |>.mono
      (fun c' h => h) (by omega) (by simp only [max_le_iff]; omega)
    have hW03 : c₃.stk (.W 0) = TK.reverse ++ w0 := by rw [h3a]; simp [h2a, hW01]
    have hR3 : c₃.stk .R = M :: tail := by rw [h3a]; simp [h2a, hR1]
    refine (moveAll_sp (.W 0 : Stk A) .R hWR _ c₃ rfl).mono (fun c₄ ⟨h4a, h4b⟩ => ?_)
      (by rw [hW03]; simp; omega) (by omega)
    have hdd : enc d = [ins] := h.hins
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h4a, hW03, hR3]
      simp only [Function.update_self, List.reverse_append, List.reverse_reverse]
      rw [← hfull, hd]
      simp [hTK, List.map_take]
    · rw [h4a]; simp
    · rw [h4a]; simp [Function.update_apply, h3a, h2a, hW11]
    · rw [h4a]
      simp [Function.update_apply, h3a, h2a, hE1, hdd]
    · intro k hkR hk0 hk1 hkE
      rw [h4a, Function.update_of_ne hkR, Function.update_of_ne hk0, h3a,
        Function.update_of_ne hkE, h2a, hoth k hkR hk0]
    · omega
  · -- the block exists
    obtain ⟨ys, s, hys, hys1, hs1⟩ := h.blk a
    obtain ⟨x', xs, hx⟩ : ∃ x' xs, enc a = x' :: xs :=
      List.exists_cons_of_ne_nil (h.ne_nil a)
    have hga : (bl.drop n).headD d = a := by rw [hd]; rfl
    have hla : (enc a).length = ys.length + 1 := by rw [hys]; simp
    rw [hga] at hLa
    rw [hd] at hR1
    have hRa : c₁.stk .R = ys ++ s :: (((bl'.map enc).flatten) ++ M :: tail) := by
      rw [hR1]; simp [hys]
    have hR1' : c₁.stk .R = x' :: (xs ++ (((bl'.map enc).flatten) ++ M :: tail)) := by
      rw [hR1]; simp [hx]
    have hpk := peekFlag_sp .R mark c₁ x' _ hR1'
    have hxn := h.nomark a x' (by simp [hx])
    refine Sp.seq (T₁ := 6) (S₁ := c₁.size) (S₂ := c.size + La)
      (T₂ := 5 * TK.length + 18 * La + 5 * w0.length + 43)
      (hpk.mono (fun c' h => h) (by omega) (by omega)) (fun c₂ ⟨h2a, h2b, h2c⟩ => ?_) |>.mono
      (fun c' h => h) (by omega) (by simp only [max_le_iff]; omega)
    have hc2R : c₂.stk .R = ys ++ s :: (((bl'.map enc).flatten) ++ M :: tail) := by
      rw [h2a]; exact hRa
    have hdup := dupThrough_sp (.R : Stk A) (.W 0) (.W 1) hRW hRW1 hW0W1 stop ys hys1 s hs1 _ c₂
      hc2R
    have hite : Sp A (.ite (fun r => r.flag 0) (pushList .E [ins])
        (.seq (dupThrough .R (.W 0) (.W 1) stop) (moveAll (.W 1) .E))) c₂
        (fun c₄ => c₄.stk .R = ((bl'.map enc).flatten) ++ M :: tail ∧
          c₄.stk (.W 0) = (enc a).reverse ++ (TK.reverse ++ w0) ∧ c₄.stk (.W 1) = [] ∧
          c₄.stk .E = enc a ++ e ∧
          (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 1 → k ≠ .E → c₄.stk k = c.stk k) ∧
          c₄.size = c.size + La) (13 * La + 25 + 1) (c.size + La) := by
      refine Sp.ite (T := 13 * La + 25) (S := c.size + La) ?_ ?_
      · intro hf
        simp [h2b, hxn] at hf
      · intro _
        refine Sp.seq (T₁ := 8 * ys.length + 11) (S₁ := c₂.size + ys.length + 1)
          (T₂ := 5 * (ys.length + 1) + 8) (S₂ := c.size + La)
          (hdup.mono (fun c' h => h) le_rfl le_rfl) (fun c₃ ⟨h3a, h3b⟩ => ?_) |>.mono
          (fun c' h => h) (by omega) (by simp only [max_le_iff]; omega)
        have hW13 : c₃.stk (.W 1) = (ys ++ [s]).reverse := by
          rw [h3a]; simp [h2a, hW11]
        have hm := moveAll_sp (.W 1 : Stk A) .E hW1E _ c₃ hW13
        refine hm.mono (fun c₄ ⟨h4a, h4b⟩ => ?_) (by simp) (by omega)
        refine ⟨?_, ?_, ?_, ?_, ?_, by omega⟩
        · rw [h4a, h3a]; simp [h2a, hR1]
        · rw [h4a, h3a]; simp [Function.update_apply, h2a, hW01, hys]
        · rw [h4a]; simp
        · rw [h4a, h3a]
          simp [Function.update_apply, h2a, hE1, hys]
        · intro k a1 a2 a3 a4
          rw [h4a, h3a]
          simp [Function.update_apply, a1, a2, a3, a4, h2a, hoth k a1 a2]
    refine Sp.seq (T₁ := 13 * La + 25 + 1) (S₁ := c.size + La)
      (T₂ := 5 * TK.length + 5 * La + 5 * w0.length + 8) (S₂ := c.size + La)
      (hite.mono (fun c' h => h) le_rfl le_rfl)
      (fun c₄ ⟨h4a, h4b, h4c, h4d, h4e, h4f⟩ => ?_) |>.mono (fun c' h => h) (by omega)
      (by simp)
    have hm := moveAll_sp (.W 0 : Stk A) .R hWR _ c₄ rfl
    refine hm.mono (fun c₅ ⟨h5a, h5b⟩ => ?_) (by rw [h4b]; simp; omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, by omega⟩
    · rw [h5a, h4b, h4a]
      simp only [Function.update_self, List.reverse_append, List.reverse_reverse]
      rw [← hfull, hd]
      simp [hTK, List.map_take]
    · rw [h5a]; simp
    · rw [h5a]; simp [Function.update_apply, h4c]
    · rw [h5a]; simp [Function.update_apply, h4d]
    · intro k hkR hk0 hk1 hkE
      rw [h5a, Function.update_of_ne hkR, Function.update_of_ne hk0]
      exact h4e k hkR hk0 hk1 hkE

end Copy

/-- Push scalar `x` without changing the frame. -/
def varCode' (x : ℕ) : Code A := copyCode isTerm isEndL .pos x

theorem varCode_sp (x : ℕ) (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (c : MCfg A)
    (h : RepE A ctx fr es c) :
    Sp A (varCode' x) c (RepE A ctx fr (fr.getSc x :: es))
      (11 * (((fr.sc.take x).map (encInt A)).flatten).length +
        18 * (encInt A (fr.getSc x)).length + 18 * x + 60)
      (c.size + (encInt A (fr.getSc x)).length) := by
  have hR0 : c.stk .R = (fr.sc.map (encInt A)).flatten ++ .endL ::
      ((fr.ar.map (encList A)).flatten ++ [.endF]) := by rw [h.1, encFrame_eq]
  have hcp := copyCode_sp scalarBlk fr.sc (.endL : Sym A) (by simp [isEndL]) _ [] _ x c hR0
    (h.2.2.2.1 0) (h.2.2.2.1 1) rfl
  have hfs : fr.getSc x = (fr.sc.drop x).headD 0 := by rw [Frame.getSc, headD_drop_eq]
  rw [← hfs] at hcp
  refine hcp.mono (fun c' ⟨h1, h2, h3, h4, h5, h6⟩ => ?_) (by simp) le_rfl
  refine h.of_stk ?_ ?_ ?_
  · rw [h1, encFrame_eq]; simp
  · rw [h4, h.2.2.1]; simp
  · intro k hkR hkE
    by_cases hk0 : k = .W 0
    · subst hk0; rw [h2, h.2.2.2.1 0]
    · by_cases hk1 : k = .W 1
      · subst hk1; rw [h3, h.2.2.2.1 1]
      · exact h5 k hkR hk0 hk1 hkE

theorem exists_var_bound (x : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (c : MCfg A), RepE A ctx fr es c →
      Sp A code c (RepE A ctx fr (fr.getSc x :: es))
        (C * (fr.size + 1)) (c.size + C * (fr.size + 1)) := by
  refine ⟨varCode' x, 18 * x + 100, fun ctx fr es c h => ?_⟩
  have hb := Frame.bitlen_getSc_le fr x
  have hcs : (((fr.sc.take x).map (encInt A)).flatten).length ≤ fr.size := by
    have h1 := length_flatten_map_encInt (A := A) (fr.sc.take x)
    have h2 : Frame.listSize (fr.sc.take x) ≤ Frame.listSize fr.sc := by
      unfold Frame.listSize
      have := List.take_append_drop x fr.sc
      calc ((fr.sc.take x).map fun z => bitlen z + 1).sum + 1
          ≤ ((fr.sc.take x).map fun z => bitlen z + 1).sum +
            ((fr.sc.drop x).map fun z => bitlen z + 1).sum + 1 := by omega
        _ = (fr.sc.map fun z => bitlen z + 1).sum + 1 := by
          conv_rhs => rw [← this]
          simp
    have h3 : Frame.listSize fr.sc ≤ fr.size := by unfold Frame.size; omega
    unfold Frame.listSize at h2 h3
    omega
  have hlen := length_encInt A (fr.getSc x)
  refine (varCode_sp x ctx fr es c h).mono (fun c' h => h) ?_ ?_
  · nlinarith [Nat.zero_le (x * fr.size)]
  · nlinarith [Nat.zero_le (x * fr.size)]

end Compile

end IntegerFactorization.Model
