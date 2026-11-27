import IntegerFactorization.Model.Compile.ArrayPass

/-!
# Frame passes: `pop`

`popArrCode' arr`: position at array `arr`, move its entries onto `W 0` (the last entry ends on
top, sign cell first), discard the last entry, and move everything back.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

theorem Tri.setW {c c₁ c₂ : MCfg A} {r w e : List (Sym A)} (h : Tri c c₁ r w e)
    {w' : List (Sym A)} (hc : c₂.stk = Function.update c₁.stk (.W 0) w') :
    Tri c c₂ r w' e := by
  refine ⟨by simp [hc, h.1], by simp [hc], by simp [hc, h.2.2.1], fun k h1 h2 h3 => ?_⟩
  rw [hc, Function.update_of_ne h2]; exact h.2.2.2 k h1 h2 h3

/-- A terminator of an integer or of a list. -/
def stopTE : Sym A → Bool := fun x => isTerm x || isEndL x

theorem flatten_encList_end (P : List (List ℤ)) :
    (P.map (encList A)).flatten = [] ∨ ∃ r, (P.map (encList A)).flatten = r ++ [.endL] := by
  induction P with
  | nil => left; simp
  | cons a P ih =>
    right
    rcases ih with h | ⟨r, hr⟩
    · exact ⟨(a.map (encInt A)).flatten, by simp [h, encList]⟩
    · exact ⟨(a.map (encInt A)).flatten ++ .endL :: r, by simp [hr, encList]⟩

/-- The cells below the entries of an array list start with a list terminator. -/
theorem below_head (P : List (List ℤ)) (sc : List ℤ) :
    ∃ rest, ((P.map (encList A)).flatten).reverse ++ (encList A sc).reverse =
      .endL :: rest := by
  rcases flatten_encList_end (A := A) P with h | ⟨r, hr⟩
  · rw [h]
    exact ⟨((sc.map (encInt A)).flatten).reverse, by simp [encList]⟩
  · exact ⟨r.reverse ++ (encList A sc).reverse, by rw [hr]; simp⟩

/-- After the entries of a list have been moved to `W 0` (last entry on top), drop the last
entry. -/
def popFix : Code A :=
  .seq (.pop (.W 0) fun r y => r.setBuf 0 y)
    (.ite (fun r => match r.buf 0 with | some x => isEndL x | none => true)
      (.push (.W 0) fun r => (r.buf 0).getD .b0)
      (dropUntil (.W 0) stopTE))

theorem stopTE_bit (b : Bool) : stopTE (bitSym A b) = false := by
  cases b <;> simp [stopTE, bitSym, isTerm, isEndL]

/-- The cells after the last entry of `l'` start with a stop cell. -/
theorem stop_head (l' : List ℤ) (below : List (Sym A)) (hb : ∃ rest, below = .endL :: rest) :
    ∃ s rest, ((l'.map (encInt A)).flatten).reverse ++ below = s :: rest ∧ stopTE s = true := by
  obtain ⟨rest, hbr⟩ := hb
  rcases List.eq_nil_or_concat l' with rfl | ⟨l'', z', rfl⟩
  · exact ⟨.endL, rest, by simp [hbr], by simp [stopTE, isEndL]⟩
  simp only [List.concat_eq_append]
  · refine ⟨signSym z', ((Nat.bits z'.natAbs).map (bitSym A)).reverse ++
      (((l''.map (encInt A)).flatten).reverse ++ below), ?_, by simp [stopTE]⟩
    simp [encInt_eq]

theorem popFix_sp (l : List ℤ) (below : List (Sym A)) (hb : ∃ rest, below = .endL :: rest)
    (c : MCfg A) (hW : c.stk (.W 0) = ((l.map (encInt A)).flatten).reverse ++ below) :
    Sp A popFix c (fun c' => c'.stk = Function.update c.stk (.W 0)
        ((((l.dropLast).map (encInt A)).flatten).reverse ++ below) ∧
      c'.size + (((l.map (encInt A)).flatten).length -
        (((l.dropLast).map (encInt A)).flatten).length) = c.size)
      (5 * ((l.map (encInt A)).flatten).length + 20) c.size := by
  obtain ⟨rest, hbr⟩ := hb
  rcases List.eq_nil_or_concat l with rfl | ⟨l', z, rfl⟩
  · -- empty list
    simp only [List.map_nil, List.flatten_nil, List.reverse_nil, List.nil_append,
      List.dropLast_nil] at hW ⊢
    have hW' : c.stk (.W 0) = .endL :: rest := by rw [hW, hbr]
    have h1 := popBuf_sp (.W 0) c .endL rest hW'
    refine Sp.seq (T₁ := 1) (T₂ := 1 + 1) (S₂ := c.size) h1 (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_)
      |>.mono (fun c' h => h) (by simp) (by simp)
    refine (Sp.ite (T := 1) (S := c.size) ?_ ?_).mono (fun c' h => h) le_rfl le_rfl
    · intro _
      refine (Sp.push' (.W 0) (fun r => (r.buf 0).getD .b0) c₁ c.size (by omega)).mono
        (fun c' hc' => ?_) le_rfl le_rfl
      subst hc'
      have := size_push c₁ c₁.reg (.W 0) ((c₁.reg.buf 0).getD .b0)
      refine ⟨?_, by simp; omega⟩
      simp only [h1b, Reg.setBuf_buf_same, Option.getD_some, h1a, Function.update_idem,
        Function.update_self, hbr]
    · intro hf
      simp [h1b, isEndL] at hf
  · -- last entry `z`
    simp only [List.concat_eq_append] at hW ⊢
    obtain ⟨s, rest', hsr, hs⟩ := stop_head (A := A) l' below ⟨rest, hbr⟩
    set X := ((l'.map (encInt A)).flatten).reverse with hX
    set bs := (Nat.bits z.natAbs).map (bitSym A) with hbs
    have hW2 : c.stk (.W 0) = signSym z :: (bs.reverse ++ (X ++ below)) := by
      rw [hW]; simp [encInt_eq, hX, hbs]
    have h1 := popBuf_sp (.W 0) c (signSym z) _ hW2
    have hlen : (((l' ++ [z]).map (encInt A)).flatten).length =
        ((l'.map (encInt A)).flatten).length + bs.length + 1 := by
      simp [encInt_eq, hbs]; omega
    have hlen2 : (((l' ++ [z]).dropLast.map (encInt A)).flatten).length =
        ((l'.map (encInt A)).flatten).length := by simp
    refine Sp.seq (T₁ := 1) (T₂ := 5 * bs.length + 10 + 1) (S₂ := c.size) h1
      (fun c₁ ⟨h1a, h1b, h1c⟩ => ?_) |>.mono (fun c' h => h) (by rw [hlen]; omega) (by simp)
    refine (Sp.ite (T := 5 * bs.length + 10) (S := c.size) ?_ ?_).mono (fun c' h => h)
      le_rfl le_rfl
    · intro hf
      simp [h1b, isEndL, signSym] at hf
      split_ifs at hf <;> simp at hf
    · intro _
      have hc1 : c₁.stk (.W 0) = bs.reverse ++ s :: rest' := by
        rw [h1a]; simp [← hsr]
      have hd := dropUntil_sp (.W 0) stopTE bs.reverse
        (fun x hx => by
          obtain ⟨b, _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
          exact stopTE_bit b) s hs rest' c₁ hc1
      refine hd.mono (fun c' ⟨h2a, h2b⟩ => ⟨?_, ?_⟩) (by simp) (by omega)
      · rw [h2a, h1a, Function.update_idem, List.dropLast_concat, ← hsr]
      · rw [hlen, hlen2]; simp at h2b; omega

theorem len_dropLast_le (l : List ℤ) :
    (((l.dropLast).map (encInt A)).flatten).length ≤ ((l.map (encInt A)).flatten).length := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', z, rfl⟩
  · simp
  · simp

/-- The code of `pop arr`: drop the last entry of array `arr`. -/
def popArrCode' (arr : ℕ) : Code A :=
  .seq (posAr arr)
    (.seq (moveUntil .R (.W 0) isEndL) (.seq popFix (moveAll (.W 0) .R)))

theorem popArr_core (arr : ℕ) (ctx : List (Sym A)) (fr : Frame) (c : MCfg A)
    (h : Rep A ctx fr c) :
    Sp A (popArrCode' arr) c (Rep A ctx (fr.setAr arr (fr.getAr arr).dropLast))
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
  have hbelow := below_head (A := A) (padtake fr.ar [] arr) fr.sc
  have key : Sp A (popArrCode' arr) c (Rep A ctx (fr.setAr arr l.dropLast))
      ((6 * cs + 18 * L + 18) + ((5 * cl + 10) + ((5 * cl + 20) +
        (5 * (L + (cs + 1) + cl) + 8) + 1) + 1) + 1)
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
      (T₂ := (5 * cl + 20) + (5 * (L + (cs + 1) + cl) + 8) + 1)
      (S₂ := max (c.size + arr + 1) (max (c.size + arr + 1) (c.size + arr + 1)))
      (hmu.mono (fun c' h => h) le_rfl le_rfl) (fun c₂ ⟨h2a, h2b⟩ => ?_) |>.mono
      (fun c' h => h) (by omega) (by omega)
    have t2 := t1.setRW h2a
    have hW2 : c₂.stk (.W 0) = ys.reverse ++ (P.flatten.reverse ++ (encList A fr.sc).reverse) := by
      rw [t2.2.1, t1.2.1]
    have hpf := popFix_sp (A := A) l _ hbelow c₂ (by rw [hW2])
    refine Sp.seq (T₁ := 5 * cl + 20) (S₁ := c₂.size)
      (T₂ := 5 * (L + (cs + 1) + cl) + 8)
      (S₂ := c.size + arr + 1)
      (hpf.mono (fun c' h => h) le_rfl le_rfl) (fun c₃ ⟨h3a, h3b⟩ => ?_) |>.mono
      (fun c' h => h) (by omega) (by omega)
    have t3 := t2.setW h3a
    have hq4 := moveAll_sp (.W 0) (.R : Stk A) hWR (c₃.stk (.W 0)) c₃ rfl
    refine hq4.mono (fun c₄ ⟨h4a, h4b⟩ => ?_) ?_ ?_
    · have t4 := t3.moveWR h4a
      refine h.ofTri t4 ?_ ?_ ?_
      · rw [encFrame_setAr, t3.2.1, t3.1]
        simp [encList, htl, List.tail_drop]
      · simp
      · simp [t3.2.2.1, t2.2.2.1, t1.2.2.1, hE]
    · rw [t3.2.1]
      simp only [List.length_append, List.length_reverse]
      have := len_dropLast_le (A := A) l
      have e1 : (List.map (encList A) (padtake fr.ar [] arr)).flatten.length = L := rfl
      have e2 : (List.map (encInt A) l).flatten.length = cl := rfl
      omega
    · omega
  exact key.mono (fun c' h => h) (by omega) (by omega)

theorem exists_popArr_bound (arr : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (c : MCfg A), Rep A ctx fr c →
      Sp A code c (Rep A ctx (fr.setAr arr (fr.getAr arr).dropLast))
        (C * (fr.size + 1)) (ctx.length + C * (fr.size + 1)) := by
  refine ⟨popArrCode' arr, 40 * arr + 140, fun ctx fr c h => ?_⟩
  have hc := h.size_eq
  have hL := cells_padtake_ar_le (A := A) fr.ar arr
  have hF : (fr.ar.map Frame.listSize).sum ≤ fr.size := by unfold Frame.size; omega
  have hcs : ((fr.sc.map (encInt A)).flatten).length ≤ fr.size := by
    have := length_encList A fr.sc
    simp only [encList, List.length_append, List.length_singleton] at this
    unfold Frame.size; omega
  have hcl := cells_getAr_le (A := A) fr arr
  have hlen := length_encFrame A fr
  refine (popArr_core arr ctx fr c h).mono (fun c' h => h) ?_ ?_
  · nlinarith [Nat.zero_le (arr * fr.size)]
  · simp only [List.map_nil, List.flatten_nil, List.length_nil] at hc
    nlinarith [Nat.zero_le (arr * fr.size)]

end Compile

end IntegerFactorization.Model
