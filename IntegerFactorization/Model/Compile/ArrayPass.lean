import IntegerFactorization.Model.Compile.FramePass

/-!
# Frame passes: arrays

Positioning at array `arr` of the frame on `R`: the scalars list is moved to `W 0`, then
`arr` array lists are skipped (missing ones are created empty), and the target list is
ensured. The operations `push`, `pop`, `clear` then act on the entries of the list, and
`W 0` is moved back.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

theorem encInt_cell_not_endL (z : ℤ) : ∀ y ∈ encInt A z, isEndL y = false ∧ isEndF y = false := by
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy
    cases b <;> simp [bitSym, isEndL, isEndF]
  · simp [signSym] at hy; subst hy; split_ifs <;> simp [isEndL, isEndF]

theorem flatten_cell_not_endL (l : List ℤ) :
    ∀ y ∈ (l.map (encInt A)).flatten, isEndL y = false ∧ isEndF y = false := by
  intro y hy
  obtain ⟨l', hl', hy'⟩ := List.mem_flatten.1 hy
  obtain ⟨z, _, rfl⟩ := List.mem_map.1 hl'
  exact encInt_cell_not_endL z y hy'

theorem listBlk : BlkSpec (encList A) isEndL isEndF ([] : List ℤ) (.endL : Sym A) where
  blk l := ⟨(l.map (encInt A)).flatten, .endL, rfl,
    fun y hy => (flatten_cell_not_endL l y hy).1, by simp [isEndL]⟩
  nomark l y hy := by
    rcases List.mem_append.1 hy with hy | hy
    · exact (flatten_cell_not_endL l y hy).2
    · simp at hy; subst hy; simp [isEndF]
  hins := by simp [encList]

/-- Position at array `arr`: the scalars and the first `arr` lists go to `W 0`, missing
lists are created, and the target list is ensured. -/
def posAr (arr : ℕ) : Code A :=
  .seq (moveThrough .R (.W 0) isEndL)
    (.seq (posIter isEndL isEndF .endL arr) (ensureTop .R isEndF .endL))

theorem posAr_sp (arr : ℕ) (fr : Frame) (c : MCfg A) (hR : c.stk .R = encFrame A fr)
    (hW : c.stk (.W 0) = []) :
    Sp A (posAr arr) c
      (fun c' => Tri c c'
        (encList A ((fr.ar.drop arr).headD []) ++
          (((fr.ar.drop arr).tail.map (encList A)).flatten ++ [.endF]))
        ((((padtake fr.ar [] arr).map (encList A)).flatten).reverse ++
          (encList A fr.sc).reverse) (c.stk .E) ∧
        c'.size = c.size + (arr + 1 - fr.ar.length))
      (6 * ((fr.sc.map (encInt A)).flatten).length +
        18 * (((padtake fr.ar [] arr).map (encList A)).flatten).length + 18)
      (c.size + arr + 1) := by
  have hRW : (Stk.R : Stk A) ≠ .W 0 := by simp
  have hR0 : c.stk .R = (fr.sc.map (encInt A)).flatten ++ .endL ::
      ((fr.ar.map (encList A)).flatten ++ [.endF]) := by rw [hR, encFrame_eq]
  have hm := moveThrough_sp (.R : Stk A) (.W 0) hRW isEndL (fr.sc.map (encInt A)).flatten
    (fun y hy => (flatten_cell_not_endL fr.sc y hy).1) .endL (by simp [isEndL]) _ c hR0
  have hlenAr : (fr.ar.drop arr = []) ↔ fr.ar.length ≤ arr := by
    constructor
    · intro h0; exact List.drop_eq_nil_iff.1 h0
    · intro h0; exact List.drop_eq_nil_of_le h0
  refine Sp.seq (T₁ := 6 * ((fr.sc.map (encInt A)).flatten).length + 9)
    (T₂ := 18 * (((padtake fr.ar [] arr).map (encList A)).flatten).length + 1 + 6 + 1)
    (S₁ := c.size) (S₂ := c.size + arr + 1) hm (fun c₁ ⟨h1a, h1b⟩ => ?_) |>.mono
    (fun c' h => h) (by omega) (by omega)
  have t1 := tri_RW (c := c) h1a
  have hR1 : c₁.stk .R = (fr.ar.map (encList A)).flatten ++ Sym.endF :: [] := by
    rw [t1.1]
  have hp := posIter_sp listBlk fr.ar (.endF : Sym A) (by simp [isEndF]) [] c₁ hR1 arr
  refine Sp.seq (T₁ := 18 * (((padtake fr.ar [] arr).map (encList A)).flatten).length + 1)
    (T₂ := 6) (S₁ := c₁.size + (arr - fr.ar.length)) (S₂ := c.size + arr + 1) hp
    (fun c₂ ⟨h2a, h2b⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by omega)
  have t2 := t1.setRW h2a
  have hR2 : c₂.stk .R = (((fr.ar.drop arr).map (encList A)).flatten) ++ Sym.endF :: [] := by
    rw [t2.1]
  have he := ensureBlk_sp listBlk (fr.ar.drop arr) (.endF : Sym A) (by simp [isEndF]) [] c₂ hR2
  refine he.mono (fun c₃ ⟨h3a, h3b⟩ => ⟨?_, ?_⟩) le_rfl ?_
  · have t3 := t2.setR h3a
    refine ⟨t3.1, ?_, t3.2.2.1, t3.2.2.2⟩
    rw [t3.2.1, t1.2.1, hW]
    simp [encList]
  · rw [h3b, h2b, h1b]
    by_cases hh : fr.ar.length ≤ arr
    · have := hlenAr.2 hh; simp only [this, if_true]; omega
    · have : ¬ fr.ar.drop arr = [] := fun h0 => hh (hlenAr.1 h0)
      simp only [this, if_false]; omega
  · rw [h2b, h1b]
    split_ifs <;> omega

end Compile

end IntegerFactorization.Model
