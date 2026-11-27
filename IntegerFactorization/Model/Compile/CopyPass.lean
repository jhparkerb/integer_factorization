import IntegerFactorization.Model.Compile.SkipPass

/-!
# Copying scalars and arrays onto the evaluation stack

The general (arbitrary `E` content) forms of `varCode'` and of the corresponding code for an
array, and the sequential application of such codes along a list of indices. These build the
callee frame in `exists_callPreCode`.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-- The frame is on `R`, `W 0`/`W 1` are empty, `E` holds `e`. -/
def FrE (fr : Frame) (e : List (Sym A)) (c : MCfg A) : Prop :=
  c.stk .R = encFrame A fr ∧ c.stk (.W 0) = [] ∧ c.stk (.W 1) = [] ∧ c.stk .E = e

/-- Result of a copy: `cells` were pushed on `E`, the other stacks (but `R`, `W 0`, `W 1`, `E`)
are unchanged. -/
def CopyPost (fr : Frame) (cells : List (Sym A)) (c c' : MCfg A) : Prop :=
  FrE fr (cells ++ c.stk .E) c' ∧
    (∀ k, k ≠ .R → k ≠ .W 0 → k ≠ .W 1 → k ≠ .E → c'.stk k = c.stk k) ∧
    c'.size = c.size + cells.length

theorem varCode_gen (x : ℕ) (fr : Frame) (c : MCfg A) (e : List (Sym A))
    (h : FrE fr e c) :
    Sp A (varCode' x) c (CopyPost fr (encInt A (fr.getSc x)) c)
      (11 * (((fr.sc.take x).map (encInt A)).flatten).length +
        18 * (encInt A (fr.getSc x)).length + 18 * x + 60)
      (c.size + (encInt A (fr.getSc x)).length) := by
  obtain ⟨hR, hW0, hW1, hE⟩ := h
  have hR0 : c.stk .R = (fr.sc.map (encInt A)).flatten ++ .endL ::
      ((fr.ar.map (encList A)).flatten ++ [.endF]) := by rw [hR, encFrame_eq]
  have hcp := copyCode_sp scalarBlk fr.sc (.endL : Sym A) (by simp [isEndL]) _ [] e x c hR0
    hW0 hW1 hE
  have hfs : fr.getSc x = (fr.sc.drop x).headD 0 := by rw [Frame.getSc, headD_drop_eq]
  rw [← hfs] at hcp
  refine hcp.mono (fun c' ⟨h1, h2, h3, h4, h5, h6⟩ => ?_) (by simp) le_rfl
  refine ⟨⟨?_, h2, h3, ?_⟩, h5, h6⟩
  · rw [h1, encFrame_eq]; simp
  · rw [h4, hE]

/-- Push array `arr` (as an encoded list) without changing the frame. -/
def arrCode' (arr : ℕ) : Code A :=
  .seq (moveThrough .R (.W 0) isEndL) (copyCode isEndL isEndF .endL arr)

theorem arrCode_gen (arr : ℕ) (fr : Frame) (c : MCfg A) (e : List (Sym A))
    (h : FrE fr e c) :
    Sp A (arrCode' arr) c (CopyPost fr (encList A (fr.getAr arr)) c)
      (6 * ((fr.sc.map (encInt A)).flatten).length + 9 + 1 +
        (11 * (((fr.ar.take arr).map (encList A)).flatten).length +
        18 * (encList A (fr.getAr arr)).length + 18 * arr +
        5 * (encList A fr.sc).length + 60) + 1)
      (c.size + (encList A (fr.getAr arr)).length) := by
  have hRW : (Stk.R : Stk A) ≠ .W 0 := by simp
  obtain ⟨hR, hW0, hW1, hE⟩ := h
  have hR0 : c.stk .R = (fr.sc.map (encInt A)).flatten ++ .endL ::
      ((fr.ar.map (encList A)).flatten ++ [.endF]) := by rw [hR, encFrame_eq]
  have hmu := moveThrough_sp (.R : Stk A) (.W 0) hRW isEndL (fr.sc.map (encInt A)).flatten
    (fun y hy => (flatten_cell_not_endL fr.sc y hy).1) .endL (by simp [isEndL]) _ c hR0
  have hga : fr.getAr arr = (fr.ar.drop arr).headD [] := getAr_eq_headD fr arr
  unfold arrCode'
  refine Sp.seq (T₁ := 6 * ((fr.sc.map (encInt A)).flatten).length + 9) (S₁ := c.size)
    (S₂ := c.size + (encList A (fr.getAr arr)).length)
    (T₂ := 11 * (((fr.ar.take arr).map (encList A)).flatten).length +
        18 * (encList A (fr.getAr arr)).length + 18 * arr +
        5 * (encList A fr.sc).length + 60)
    (hmu.mono (fun c' h => h) le_rfl le_rfl) (fun c₁ ⟨h1a, h1b⟩ => ?_) |>.mono
    (fun c' h => h) (by omega) (by simp)
  have hR1 : c₁.stk .R = (fr.ar.map (encList A)).flatten ++ Sym.endF :: [] := by
    rw [h1a]; simp
  have hW01 : c₁.stk (.W 0) = (encList A fr.sc).reverse := by
    rw [h1a]; simp [hW0, encList]
  have hW11 : c₁.stk (.W 1) = [] := by rw [h1a]; simpa using hW1
  have hE1 : c₁.stk .E = e := by rw [h1a]; simpa using hE
  have hcp := copyCode_sp listBlk fr.ar (.endF : Sym A) (by simp [isEndF]) [] _ e arr c₁
    (by simpa using hR1) hW01 hW11 hE1
  rw [← hga] at hcp
  refine (hcp.mono (fun c' ⟨h1, h2, h3, h4, h5, h6⟩ => ?_) (by simp) (by omega))
  refine ⟨⟨?_, h2, h3, ?_⟩, ?_, by omega⟩
  · rw [h1, encFrame]
    simp [encList]
  · rw [h4, hE]
  · intro k a1 a2 a3 a4
    rw [h5 k a1 a2 a3 a4, h1a]
    simp [Function.update_apply, a1, a2]

/-- Run the codes `ci x` for the indices of `xs` in order. -/
def seqList (ci : ℕ → Code A) : List ℕ → Code A
  | [] => .op id
  | x :: xs => .seq (ci x) (seqList ci xs)

theorem seqList_sp (fr : Frame) (ci : ℕ → Code A) (cells : ℕ → List (Sym A)) (T : ℕ → ℕ)
    (hc : ∀ (x : ℕ) (c : MCfg A) (e : List (Sym A)), FrE fr e c →
      Sp A (ci x) c (CopyPost fr (cells x) c) (T x) (c.size + (cells x).length)) :
    ∀ (xs : List ℕ) (c : MCfg A) (e : List (Sym A)), FrE fr e c →
      Sp A (seqList ci xs) c
        (CopyPost fr ((xs.reverse.map cells).flatten) c)
        ((xs.map T).sum + xs.length + 1)
        (c.size + ((xs.reverse.map cells).flatten).length) := by
  intro xs
  induction xs with
  | nil =>
    intro c e h
    refine (Sp.op id c).mono (fun c' hc' => ?_) (by simp) (by simp)
    subst hc'
    exact ⟨⟨h.1, h.2.1, h.2.2.1, by simp⟩, fun k _ _ _ _ => rfl, by simp [Cfg.size]⟩
  | cons x xs ih =>
    intro c e h
    have h1 := hc x c e h
    unfold seqList
    have hfinal : ((x :: xs).reverse.map cells).flatten =
        ((xs.reverse.map cells).flatten) ++ cells x := by simp
    rw [hfinal]
    refine Sp.seq (T₁ := T x) (T₂ := (xs.map T).sum + xs.length + 1)
      (S₁ := c.size + (cells x).length)
      (S₂ := c.size + (((xs.reverse.map cells).flatten) ++ cells x).length)
      (h1.mono (fun c' h => h) le_rfl (by simp)) (fun c₁ ⟨hf, ho, hs⟩ => ?_) |>.mono
      (fun c' h => h) (by simp; omega) (by simp only [max_le_iff]; simp)
    obtain ⟨hf1, hf2, hf3, hf4⟩ := hf
    have h2 := ih c₁ _ ⟨hf1, hf2, hf3, hf4⟩
    refine h2.mono (fun c₂ ⟨⟨h2a, h2b, h2c, h2d⟩, h2e, h2f⟩ => ?_) le_rfl (by simp; omega)
    refine ⟨⟨h2a, h2b, h2c, ?_⟩, ?_, ?_⟩
    · rw [h2d, hf4]; simp
    · intro k a1 a2 a3 a4; rw [h2e k a1 a2 a3 a4, ho k a1 a2 a3 a4]
    · simp only [List.length_append] at h2f ⊢; omega

end Compile

end IntegerFactorization.Model
