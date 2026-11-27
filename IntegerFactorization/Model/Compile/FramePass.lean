import IntegerFactorization.Model.Compile.PassKit

/-!
# Frame passes: scalars

`storeScCode x`: pop the value from `E` and store it in scalar `x`. The frame on `R` is
walked with `posIter` (the first `x` entries go to `W 0`, missing entries are created as
zeros), the entry `x` is discarded, the value is written onto `W 0`, and `W 0` is moved back.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

theorem scalarBlk : BlkSpec (encInt A) isTerm isEndL (0 : ℤ) (.pos : Sym A) where
  blk a := ⟨(Nat.bits a.natAbs).map (bitSym A), signSym a, rfl, by
    intro y hy
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy
    simp, by simp⟩
  nomark a y hy := by
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy
      cases b <;> simp [bitSym, isEndL]
    · simp [signSym] at hy; subst hy; split_ifs <;> simp [isEndL]
  hins := encInt_zero

theorem setPad_eq_padtake {α : Type} (l : List α) (x : ℕ) (v d : α) :
    setPad l x v d = padtake l d x ++ v :: l.drop (x + 1) := by
  unfold setPad padtake
  split_ifs with hx
  · have h1 : x - l.length = 0 := by omega
    rw [h1, List.set_eq_take_append_cons_drop]
    simp [hx]
  · have h1 : l.length ≤ x := by omega
    rw [List.take_of_length_le h1, List.drop_eq_nil_of_le (by omega)]

theorem encFrame_eq (fr : Frame) :
    encFrame A fr = (fr.sc.map (encInt A)).flatten ++ .endL ::
      ((fr.ar.map (encList A)).flatten ++ [.endF]) := by
  simp [encFrame, encList]

/-- The code of `storeSc x`. -/
def storeScCode' (x : ℕ) : Code A :=
  .seq (posIter isTerm isEndL .pos x)
    (.seq (dropRound isTerm isEndL .pos)
      (.seq (moveThrough .E (.W 0) isTerm) (moveAll (.W 0) .R)))


theorem storeSc_core (x : ℕ) (ctx : List (Sym A)) (fr : Frame) (v : ℤ) (c : MCfg A)
    (h : RepE A ctx fr [v] c) :
    Sp A (storeScCode' x) c (Rep A ctx (fr.setSc x v))
      (40 * ((((padtake fr.sc 0 x).map (encInt A)).flatten).length +
        (encInt A ((fr.sc.drop x).headD 0)).length + (encInt A v).length) + 60)
      (c.size + x + 1) := by
  have hRW : (Stk.R : Stk A) ≠ .W 0 := by simp
  have hEW : (Stk.E : Stk A) ≠ .W 0 := by simp
  have hER : (Stk.E : Stk A) ≠ .R := by simp
  have hRE : (Stk.R : Stk A) ≠ .E := by simp
  have hWR : (Stk.W 0 : Stk A) ≠ .R := by simp
  have hWE : (Stk.W 0 : Stk A) ≠ .E := by simp
  set tail : List (Sym A) := (fr.ar.map (encList A)).flatten ++ [.endF] with htail
  have hR : c.stk .R = (fr.sc.map (encInt A)).flatten ++ .endL :: tail := by
    rw [h.1, encFrame_eq]
  have hE : c.stk .E = encInt A v := by simpa using h.2.2.1
  have hW : c.stk (.W 0) = [] := h.2.2.2.1 0
  have hp := posIter_sp scalarBlk fr.sc (.endL : Sym A) (by simp [isEndL]) tail c hR x
  -- abbreviations
  set bl := fr.sc with hbl
  set P := (padtake bl 0 x).map (encInt A) with hP
  set L := (P.flatten).length with hL
  set ℓ := (encInt A (((bl.drop x).headD 0))).length with hℓ
  set lv := (encInt A v).length with hlv
  obtain ⟨ys, s, hys, hys1, hs1⟩ := scalarBlk.blk (A := A) v
  have hysl : ys.length + 1 = lv := by
    have := congrArg List.length hys; simpa using this.symm
  -- the final write: moveAll
  have key : Sp A (storeScCode' x) c (Rep A ctx (fr.setSc x v))
      (18 * L + 1 + (4 * ℓ + 14 + (6 * ys.length + 9 + (5 * (lv + L) + 8) + 1) + 1) + 1)
      (max (c.size + (x - bl.length)) (max (c.size + x + 1) (max (c.size + x + 1)
        (c.size + x + 1)))) := by
    refine Sp.seq (T₁ := 18 * L + 1) (T₂ := 4 * ℓ + 14 + (6 * ys.length + 9 + (5 * (lv + L) + 8)
      + 1) + 1) (S₂ := max (c.size + x + 1) (max (c.size + x + 1) (c.size + x + 1))) hp
      (fun c₁ ⟨h1a, h1b⟩ => ?_)
    have t1 := tri_RW (c := c) h1a
    have hb1 : (bl.map (encInt A)).flatten ++ .endL :: tail = c.stk .R := hR.symm
    refine Sp.seq (T₁ := 4 * ℓ + 14) (T₂ := 6 * ys.length + 9 + (5 * (lv + L) + 8) + 1)
      (S₂ := max (c.size + x + 1) (c.size + x + 1))
      ((dropRound_sp scalarBlk (bl.drop x) (.endL : Sym A) (by simp [isEndL]) tail c₁
        t1.1).mono (fun c' h => h) le_rfl (by split_ifs <;> omega)) (fun c₂ ⟨h2a, h2b⟩ => ?_)
    have t2 := t1.setR h2a
    have hE2 : c₂.stk .E = ys ++ [s] ∧ c₂.stk .E = encInt A v := by
      rw [t2.2.2.1, hE]; exact ⟨hys, rfl⟩
    have hq3 := moveThrough_sp (.E : Stk A) (.W 0) hEW isTerm ys hys1 s hs1 [] c₂
      (by simpa using hE2.1)
    refine Sp.seq (T₁ := 6 * ys.length + 9) (T₂ := 5 * (lv + L) + 8)
      (S₂ := c.size + x + 1) (hq3.mono (fun c' h => h) le_rfl (by split_ifs at h2b <;> omega))
      (fun c₃ ⟨h3a, h3b⟩ => ?_)
    have t3 := t2.moveEW h3a
    have hW3 : c₃.stk (.W 0) = (ys ++ [s]).reverse ++ (P.flatten.reverse ++ c.stk (.W 0)) := by
      rw [t3.2.1]; simp [t2.2.1, t1.2.1]
    have hq4 := moveAll_sp (.W 0) (.R : Stk A) hWR (c₃.stk (.W 0)) c₃ rfl
    refine (hq4.mono (fun c₄ ⟨h4a, h4b⟩ => ?_) ?_ ?_)
    · have t4 := t3.moveWR h4a
      refine h.ofTri t4 ?_ ?_ ?_
      · have hR3 : c₃.stk .R = (((bl.drop x).tail).map (encInt A)).flatten ++ .endL :: tail := by
          rw [t3.1]
        rw [encFrame_eq, hW3, hR3, hW]
        simp [Frame.setSc, setPad_eq_padtake, List.tail_drop, hP, hys]
        rfl
      · simp
      · simp [t3.2.2.1]
    · rw [hW3, hW]
      simp only [List.length_append, List.length_reverse, List.length_nil,
        List.length_singleton]
      omega
    · split_ifs at h2b <;> omega
  exact key.mono (fun c' h => h) (by omega) (by omega)

theorem length_flatten_map_encInt (l : List ℤ) :
    ((l.map (encInt A)).flatten).length = (l.map fun z => bitlen z + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [length_encInt, ih]

theorem cells_padtake_le (l : List ℤ) (x : ℕ) :
    (((padtake l 0 x).map (encInt A)).flatten).length ≤ Frame.listSize l + x := by
  rw [length_flatten_map_encInt]
  unfold padtake
  simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
    smul_eq_mul]
  have h1 : (((l.take x).map fun z => bitlen z + 1).sum) ≤ Frame.listSize l := by
    unfold Frame.listSize
    have := List.take_append_drop x l
    calc ((l.take x).map fun z => bitlen z + 1).sum
        ≤ ((l.take x).map fun z => bitlen z + 1).sum +
          ((l.drop x).map fun z => bitlen z + 1).sum := Nat.le_add_right _ _
      _ = (l.map fun z => bitlen z + 1).sum := by
        conv_rhs => rw [← this]
        simp
      _ ≤ _ := Nat.le_succ _
  have h2 : (x - l.length) * (bitlen 0 + 1) ≤ x := by
    have : bitlen 0 = 0 := by simp [bitlen]
    rw [this]; omega
  omega

theorem headD_drop_eq (l : List ℤ) (x : ℕ) : (l.drop x).headD 0 = l.getD x 0 := by
  by_cases h : x < l.length
  · rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem _ _ h]; rfl
  · rw [List.drop_eq_nil_of_le (by omega), List.getD_eq_default _ _ (by omega)]; rfl

theorem exists_storeSc_bound (x : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (v : ℤ) (c : MCfg A), RepE A ctx fr [v] c →
      Sp A code c (Rep A ctx (fr.setSc x v))
        (C * (fr.size + bitlen v + 1)) (ctx.length + C * (fr.size + bitlen v + 1)) := by
  refine ⟨storeScCode' x, 40 * x + 140, fun ctx fr v c h => ?_⟩
  have hc := h.size_eq
  have hL := cells_padtake_le (A := A) fr.sc x
  have hF : Frame.listSize fr.sc ≤ fr.size := by unfold Frame.size; omega
  have hℓ : (encInt A ((fr.sc.drop x).headD 0)).length ≤ fr.size + 1 := by
    rw [length_encInt, headD_drop_eq]
    have := Frame.bitlen_getSc_le fr x
    simp only [Frame.getSc] at this
    omega
  have hlv : (encInt A v).length = bitlen v + 1 := length_encInt A v
  have hlen := length_encFrame A fr
  refine (storeSc_core x ctx fr v c h).mono (fun c' h => h) ?_ ?_
  · nlinarith [Nat.zero_le (x * fr.size), Nat.zero_le (x * bitlen v)]
  · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, hlv] at hc
    nlinarith [Nat.zero_le (x * fr.size), Nat.zero_le (x * bitlen v)]

end Compile

end IntegerFactorization.Model
