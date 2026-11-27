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

theorem encFrame_setAr (fr : Frame) (arr : ℕ) (l' : List ℤ) :
    encFrame A (fr.setAr arr l') = encList A fr.sc ++
      (((padtake fr.ar [] arr).map (encList A)).flatten ++
        (encList A l' ++ (((fr.ar.drop (arr + 1)).map (encList A)).flatten ++ [.endF]))) := by
  simp [encFrame, Frame.setAr, setPad_eq_padtake]

theorem getAr_eq_headD (fr : Frame) (arr : ℕ) : fr.getAr arr = (fr.ar.drop arr).headD [] := by
  unfold Frame.getAr
  by_cases h : arr < fr.ar.length
  · rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem _ _ h]; rfl
  · rw [List.drop_eq_nil_of_le (by omega), List.getD_eq_default _ _ (by omega)]; rfl

/-- The code of `push arr`: pop `v` from `E` and append it to array `arr`. -/
def pushArrCode' (arr : ℕ) : Code A :=
  .seq (posAr arr)
    (.seq (moveUntil .R (.W 0) isEndL)
      (.seq (moveThrough .E (.W 0) isTerm) (moveAll (.W 0) .R)))

theorem pushArr_core (arr : ℕ) (ctx : List (Sym A)) (fr : Frame) (v : ℤ) (c : MCfg A)
    (h : RepE A ctx fr [v] c) :
    Sp A (pushArrCode' arr) c (Rep A ctx (fr.setAr arr (fr.getAr arr ++ [v])))
      (40 * (((fr.sc.map (encInt A)).flatten).length +
        (((padtake fr.ar [] arr).map (encList A)).flatten).length +
        ((((fr.getAr arr).map (encInt A)).flatten).length) + (encInt A v).length) + 100)
      (c.size + arr + 1) := by
  have hRW : (Stk.R : Stk A) ≠ .W 0 := by simp
  have hEW : (Stk.E : Stk A) ≠ .W 0 := by simp
  have hWR : (Stk.W 0 : Stk A) ≠ .R := by simp
  have hR : c.stk .R = encFrame A fr := h.1
  have hE : c.stk .E = encInt A v := by simpa using h.2.2.1
  have hW : c.stk (.W 0) = [] := h.2.2.2.1 0
  obtain ⟨ysv, sv, hysv, hysv1, hsv1⟩ := scalarBlk.blk (A := A) v
  have hysl : ysv.length + 1 = (encInt A v).length := by
    have := congrArg List.length hysv; simpa using this.symm
  set l := fr.getAr arr with hl
  set tl := ((fr.ar.drop arr).tail.map (encList A)).flatten ++ [Sym.endF] with htl
  set ys := (l.map (encInt A)).flatten with hys
  have hpos := posAr_sp arr fr c hR hW
  set P := (padtake fr.ar [] arr).map (encList A) with hP
  set cs := ((fr.sc.map (encInt A)).flatten).length with hcs
  set L := (P.flatten).length with hL
  set cl := ys.length with hcl
  set lv := (encInt A v).length with hlv
  have hlen_sc : (encList A fr.sc).length = cs + 1 := by simp [encList, hcs]
  have key : Sp A (pushArrCode' arr) c (Rep A ctx (fr.setAr arr (l ++ [v])))
      ((6 * cs + 18 * L + 18) + ((5 * cl + 10) + ((6 * ysv.length + 9) +
        (5 * (lv + (cl + (L + (cs + 1)))) + 8) + 1) + 1) + 1)
      (max (c.size + arr + 1) (max (c.size + arr + 1) (max (c.size + arr + 1)
        (c.size + arr + 1)))) := by
    refine Sp.seq (T₁ := 6 * cs + 18 * L + 18) (S₁ := c.size + arr + 1)
      (S₂ := max (c.size + arr + 1) (max (c.size + arr + 1) (c.size + arr + 1))) hpos
      (fun c₁ ⟨t1, h1b⟩ => ?_)
    have hR1 : c₁.stk .R = (l.map (encInt A)).flatten ++ Sym.endL :: tl := by
      have hl2 : l = (fr.ar.drop arr).headD [] := by rw [hl, getAr_eq_headD]
      rw [t1.1, ← hl2]
      simp [encList, htl]
    have hmu := moveUntil_sp (.R : Stk A) (.W 0) hRW isEndL ys
      (fun y hy => (flatten_cell_not_endL l y hy).1) .endL (by simp [isEndL]) tl c₁ hR1
    refine Sp.seq (T₁ := 5 * cl + 10) (S₁ := c₁.size)
      (T₂ := (6 * ysv.length + 9) + (5 * (lv + (cl + (L + (cs + 1)))) + 8) + 1)
      (S₂ := max (c.size + arr + 1) (max (c.size + arr + 1) (c.size + arr + 1)))
      (hmu.mono (fun c' h => h) le_rfl le_rfl) (fun c₂ ⟨h2a, h2b⟩ => ?_) |>.mono
      (fun c' h => h) (by omega) (by omega)
    have t2 := t1.setRW h2a
    have hE2 : c₂.stk .E = ysv ++ [sv] := by rw [t2.2.2.1, hE]; exact hysv
    have hm3 := moveThrough_sp (.E : Stk A) (.W 0) hEW isTerm ysv hysv1 sv hsv1 [] c₂
      (by simpa using hE2)
    refine Sp.seq (T₁ := 6 * ysv.length + 9) (S₁ := c₂.size)
      (T₂ := 5 * (lv + (cl + (L + (cs + 1)))) + 8)
      (S₂ := c.size + arr + 1) (hm3.mono (fun c' h => h) le_rfl le_rfl)
      (fun c₃ ⟨h3a, h3b⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by omega)
    have t3 := t2.moveEW h3a
    have hW3 : c₃.stk (.W 0) = (ysv ++ [sv]).reverse ++ (ys.reverse ++
        (P.flatten.reverse ++ (encList A fr.sc).reverse)) := by
      rw [t3.2.1, t2.2.1, t1.2.1]
    have hq4 := moveAll_sp (.W 0) (.R : Stk A) hWR (c₃.stk (.W 0)) c₃ rfl
    refine hq4.mono (fun c₄ ⟨h4a, h4b⟩ => ?_) ?_ ?_
    · have t4 := t3.moveWR h4a
      refine h.ofTri t4 ?_ ?_ ?_
      · rw [encFrame_setAr, hW3, t3.1]
        have hl2 : l = (fr.ar.drop arr).headD [] := by rw [hl, getAr_eq_headD]
        simp [encList, hysv, htl, hys, List.tail_drop]
        rfl
      · simp
      · simp
    · rw [hW3]
      simp only [List.length_append, List.length_reverse, List.length_singleton]
      omega
    · omega
  exact key.mono (fun c' h => h) (by omega) (by omega)

theorem length_flatten_map_encList (L : List (List ℤ)) :
    ((L.map (encList A)).flatten).length = (L.map Frame.listSize).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [length_encList, ih]

theorem cells_padtake_ar_le (L : List (List ℤ)) (x : ℕ) :
    (((padtake L [] x).map (encList A)).flatten).length ≤ (L.map Frame.listSize).sum + x := by
  rw [length_flatten_map_encList]
  unfold padtake
  simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
    smul_eq_mul]
  have h1 : (((L.take x).map Frame.listSize).sum) ≤ (L.map Frame.listSize).sum := by
    calc ((L.take x).map Frame.listSize).sum
        ≤ ((L.take x).map Frame.listSize).sum + ((L.drop x).map Frame.listSize).sum :=
          Nat.le_add_right _ _
      _ = (L.map Frame.listSize).sum := by
        conv_rhs => rw [← List.take_append_drop x L]
        simp
  have h2 : (x - L.length) * Frame.listSize [] ≤ x := by
    have : Frame.listSize [] = 1 := by simp [Frame.listSize]
    rw [this]; omega
  omega

theorem cells_getAr_le (fr : Frame) (arr : ℕ) :
    ((((fr.getAr arr).map (encInt A)).flatten)).length ≤ fr.size := by
  rw [length_flatten_map_encInt]
  have h2 := Frame.listSize_getAr_le fr arr
  unfold Frame.listSize at h2
  omega

theorem exists_pushArr_bound (arr : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (v : ℤ) (c : MCfg A), RepE A ctx fr [v] c →
      Sp A code c (Rep A ctx (fr.setAr arr (fr.getAr arr ++ [v])))
        (C * (fr.size + bitlen v + 1)) (ctx.length + C * (fr.size + bitlen v + 1)) := by
  refine ⟨pushArrCode' arr, 40 * arr + 140, fun ctx fr v c h => ?_⟩
  have hc := h.size_eq
  have hL := cells_padtake_ar_le (A := A) fr.ar arr
  have hF : (fr.ar.map Frame.listSize).sum ≤ fr.size := by unfold Frame.size; omega
  have hcs : ((fr.sc.map (encInt A)).flatten).length ≤ fr.size := by
    have := length_encList A fr.sc
    simp only [encList, List.length_append, List.length_singleton] at this
    unfold Frame.size; omega
  have hcl := cells_getAr_le (A := A) fr arr
  have hlv : (encInt A v).length = bitlen v + 1 := length_encInt A v
  have hlen := length_encFrame A fr
  refine (pushArr_core arr ctx fr v c h).mono (fun c' h => h) ?_ ?_
  · rw [hlv]
    nlinarith [Nat.zero_le (arr * fr.size), Nat.zero_le (arr * bitlen v)]
  · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, hlv] at hc
    nlinarith [Nat.zero_le (arr * fr.size), Nat.zero_le (arr * bitlen v)]

/-- The code of `clear arr`: empty array `arr`. -/
def clearArrCode' (arr : ℕ) : Code A :=
  .seq (posAr arr) (.seq (dropUntil .R isEndL) (moveAll (.W 0) .R))

theorem clearArr_core (arr : ℕ) (ctx : List (Sym A)) (fr : Frame) (c : MCfg A)
    (h : Rep A ctx fr c) :
    Sp A (clearArrCode' arr) c (Rep A ctx (fr.setAr arr []))
      (40 * (((fr.sc.map (encInt A)).flatten).length +
        (((padtake fr.ar [] arr).map (encList A)).flatten).length +
        ((((fr.getAr arr).map (encInt A)).flatten).length)) + 100)
      (c.size + arr + 1) := by
  have hRW : (Stk.R : Stk A) ≠ .W 0 := by simp
  have hWR : (Stk.W 0 : Stk A) ≠ .R := by simp
  have hR : c.stk .R = encFrame A fr := h.1
  have hW : c.stk (.W 0) = [] := h.2.2.2.1 0
  have hE : c.stk .E = [] := by simpa using h.2.2.1
  have hpos := posAr_sp arr fr c hR hW
  set l := fr.getAr arr with hl
  set tl := ((fr.ar.drop arr).tail.map (encList A)).flatten ++ [Sym.endF] with htl
  set ys := (l.map (encInt A)).flatten with hys
  set P := (padtake fr.ar [] arr).map (encList A) with hP
  set cs := ((fr.sc.map (encInt A)).flatten).length with hcs
  set L := (P.flatten).length with hL
  set cl := ys.length with hcl
  have hlen_sc : (encList A fr.sc).length = cs + 1 := by simp [encList, hcs]
  have key : Sp A (clearArrCode' arr) c (Rep A ctx (fr.setAr arr []))
      ((6 * cs + 18 * L + 18) + ((5 * cl + 10) + (5 * (L + (cs + 1)) + 8) + 1) + 1)
      (max (c.size + arr + 1) (max (c.size + arr + 1) (c.size + arr + 1))) := by
    refine Sp.seq (T₁ := 6 * cs + 18 * L + 18) (S₁ := c.size + arr + 1)
      (S₂ := max (c.size + arr + 1) (c.size + arr + 1)) hpos
      (fun c₁ ⟨t1, h1b⟩ => ?_)
    have hR1 : c₁.stk .R = (l.map (encInt A)).flatten ++ Sym.endL :: tl := by
      have hl2 : l = (fr.ar.drop arr).headD [] := by rw [hl, getAr_eq_headD]
      rw [t1.1, ← hl2]
      simp [encList, htl]
    have hdu := dropUntil_sp (.R : Stk A) isEndL ys
      (fun y hy => (flatten_cell_not_endL l y hy).1) .endL (by simp [isEndL]) tl c₁ hR1
    refine Sp.seq (T₁ := 5 * cl + 10) (S₁ := c₁.size)
      (T₂ := 5 * (L + (cs + 1)) + 8)
      (S₂ := c.size + arr + 1)
      (hdu.mono (fun c' h => h) le_rfl le_rfl) (fun c₂ ⟨h2a, h2b⟩ => ?_) |>.mono
      (fun c' h => h) (by omega) (by omega)
    have t2 := t1.setR h2a
    have hq4 := moveAll_sp (.W 0) (.R : Stk A) hWR (c₂.stk (.W 0)) c₂ rfl
    refine hq4.mono (fun c₄ ⟨h4a, h4b⟩ => ?_) ?_ ?_
    · have t4 := t2.moveWR h4a
      refine h.ofTri t4 ?_ ?_ ?_
      · rw [encFrame_setAr, t2.2.1, t2.1]
        simp [encList, htl, List.tail_drop, hP]
      · simp
      · simp [t2.2.2.1, hE]
    · rw [t2.2.1]
      simp only [List.length_append, List.length_reverse]
      omega
    · omega
  exact key.mono (fun c' h => h) (by omega) (by omega)

theorem exists_clearArr_bound (arr : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (c : MCfg A), Rep A ctx fr c →
      Sp A code c (Rep A ctx (fr.setAr arr []))
        (C * (fr.size + 1)) (ctx.length + C * (fr.size + 1)) := by
  refine ⟨clearArrCode' arr, 40 * arr + 140, fun ctx fr c h => ?_⟩
  have hc := h.size_eq
  have hL := cells_padtake_ar_le (A := A) fr.ar arr
  have hF : (fr.ar.map Frame.listSize).sum ≤ fr.size := by unfold Frame.size; omega
  have hcs : ((fr.sc.map (encInt A)).flatten).length ≤ fr.size := by
    have := length_encList A fr.sc
    simp only [encList, List.length_append, List.length_singleton] at this
    unfold Frame.size; omega
  have hcl := cells_getAr_le (A := A) fr arr
  have hlen := length_encFrame A fr
  refine (clearArr_core arr ctx fr c h).mono (fun c' h => h) ?_ ?_
  · nlinarith [Nat.zero_le (arr * fr.size)]
  · simp only [List.map_nil, List.flatten_nil, List.length_nil] at hc
    nlinarith [Nat.zero_le (arr * fr.size)]

end Compile

end IntegerFactorization.Model
