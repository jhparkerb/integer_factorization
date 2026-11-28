import IntegerFactorization.Sec6.Machine
import IntegerFactorization.Sec6.ProgLawDet

/-!
# `sortGroup` (13): selection sort with grouping

`sortGroupS`: `clear 0; while 0 < |O| do (m := min O; e := #m in O; rest := O \ m; out += [m, e];
O := rest)`. Each round is a deterministic body (`sgGf`); the loop runs until `O` is empty.
-/

namespace IntegerFactorization

open Model
open scoped ENNReal

/-- The group-sort word of a multiset of integers: `[p₁, e₁, …, p_k, e_k]`, `p₁ < ⋯ < p_k` the
distinct entries, `eᵢ` their multiplicities. -/
noncomputable def groupWord (L : List ℤ) : List ℤ :=
  (L.toFinset.sort (· ≤ ·)).flatMap fun p => [p, (L.count p : ℤ)]

/-! ### The minimum -/

/-- Entry `j` of `O` (default `0`). -/
def gd (O : List ℤ) (j : ℕ) : ℤ := O.getD j 0

@[simp] theorem getElem?_getD_eq_gd (O : List ℤ) (j : ℕ) : O[j]?.getD 0 = gd O j := by
  simp [gd, List.getD_eq_getElem?_getD]

theorem gd_eq {O : List ℤ} {j : ℕ} (hj : j < O.length) : gd O j = O[j] := by
  simp [gd, hj]

theorem take_succ' (O : List ℤ) (j : ℕ) (hj : j < O.length) :
    O.take (j + 1) = O.take j ++ [gd O j] := by
  rw [List.take_succ_eq_append_getElem hj, gd_eq hj]

def sgMin (O : List ℤ) : ℤ := O.foldl min (gd O 0)

theorem foldl_min_le_init (l : List ℤ) : ∀ m0, l.foldl min m0 ≤ m0 := by
  induction l with
  | nil => intro m0; exact le_rfl
  | cons a l ih => intro m0; exact (ih _).trans (min_le_left _ _)

theorem foldl_min_le_mem (l : List ℤ) : ∀ m0, ∀ x ∈ l, l.foldl min m0 ≤ x := by
  induction l with
  | nil => intro m0 x hx; simp at hx
  | cons a l ih =>
    intro m0 x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (foldl_min_le_init l _).trans (min_le_right _ _)
    · exact ih _ x hx

theorem foldl_min_mem (l : List ℤ) : ∀ m0, l.foldl min m0 = m0 ∨ l.foldl min m0 ∈ l := by
  induction l with
  | nil => intro m0; left; rfl
  | cons a l ih =>
    intro m0
    rcases ih (min m0 a) with h | h
    · simp only [List.foldl_cons, h]
      rcases min_choice m0 a with h' | h'
      · left; exact h'
      · right; rw [h']; exact List.mem_cons_self
    · right; simp only [List.foldl_cons]; exact List.mem_cons_of_mem _ h

theorem sgMin_mem {O : List ℤ} (h : O ≠ []) : sgMin O ∈ O := by
  rcases foldl_min_mem O (gd O 0) with h' | h'
  · unfold sgMin; rw [h']
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h
    simp [gd]
  · exact h'

theorem sgMin_le {O : List ℤ} : ∀ x ∈ O, sgMin O ≤ x := fun x hx =>
  foldl_min_le_mem O _ x hx

/-- Selection step on the word. -/
theorem groupWord_step {O : List ℤ} (h : O ≠ []) :
    groupWord O = [sgMin O, (O.count (sgMin O) : ℤ)] ++
      groupWord (O.filter fun y => decide (y ≠ sgMin O)) := by
  set m := sgMin O with hm
  have hmO : m ∈ O := sgMin_mem h
  set O' := O.filter fun y => decide (y ≠ m) with hO'
  have hfs : O.toFinset = insert m O'.toFinset := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_insert, hO', List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hx
      by_cases hxm : x = m
      · exact Or.inl hxm
      · exact Or.inr ⟨hx, hxm⟩
    · rintro (rfl | ⟨hx, -⟩)
      · exact hmO
      · exact hx
  have hnot : m ∉ O'.toFinset := by simp [hO']
  unfold groupWord
  rw [hfs, Finset.sort_insert (· ≤ ·) (fun b hb => sgMin_le b (by
    have := List.mem_toFinset.1 hb
    exact (List.mem_filter.1 this).1)) hnot]
  simp only [List.flatMap_cons, List.cons_append, List.nil_append]
  congr 1
  congr 1
  refine List.flatMap_congr fun p hp => ?_
  have hpm : p ≠ m := by
    intro e; subst e
    exact hnot (by simpa using (Finset.mem_sort _).1 hp)
  rw [hO', List.count_filter]
  simp [hpm]

/-! ### Loop 1: the minimum -/

def sgMinBody : Stmt := FP.when (.lt (FP.ix 1 (FP.V 2)) (FP.V 0)) (.assign 0 (FP.ix 1 (FP.V 2)))

theorem foldl_min_take_succ (m0 : ℤ) (O : List ℤ) (j : ℕ) (hj : j < O.length) :
    (O.take (j + 1)).foldl min m0 = min ((O.take j).foldl min m0) (gd O j) := by
  rw [take_succ' O j hj]
  simp [List.foldl_append]

theorem lawEx_sgMinLoop (procs : List Stmt) (f0 : Frame) (m0 e : ℤ) (tl out O : List ℤ)
    (rtl : List (List ℤ))
    (h0 : f0.setSc 2 0 = ⟨m0 :: e :: 0 :: tl, out :: O :: rtl⟩) :
    LawEx procs (forS 2 (FP.C 0) (.len 1) sgMinBody) f0 (fun o => o.fr)
      (Dist.pure ⟨O.foldl min m0 :: e :: (O.length : ℤ) :: tl, out :: O :: rtl⟩) := by
  have key := lawEx_forS_nat (procs := procs) 2 (.len 1) sgMinBody f0
    (fun j => (⟨(O.take j).foldl min m0 :: e :: (j : ℤ) :: tl, out :: O :: rtl⟩ : Frame))
    (fun j => ⟨(O.take (j + 1)).foldl min m0 :: e :: (j : ℤ) :: tl, out :: O :: rtl⟩) O.length
    (by simpa using h0) ?_ ?_ ?_ ?_
  · simpa using key
  · intro j hj
    unfold sgMinBody FP.when
    refine lawEx_ite frameProj_fr ?_
    rw [foldl_min_take_succ m0 O j hj]
    by_cases hc : gd O j < (O.take j).foldl min m0
    · have hc' : evalE ⟨(O.take j).foldl min m0 :: e :: (j : ℤ) :: tl, out :: O :: rtl⟩
          (.lt (FP.ix 1 (FP.V 2)) (FP.V 0)) ≠ 0 := by
        simp [evalE, FP.ix, Frame.getSc, Frame.getAr, hc]
      rw [ite_eq_left hc']
      have := lawEx_assign procs 0 (FP.ix 1 (FP.V 2))
        (⟨(O.take j).foldl min m0 :: e :: (j : ℤ) :: tl, out :: O :: rtl⟩ : Frame)
      convert this using 2
      simp [evalE, FP.ix, Frame.getSc, Frame.getAr, Frame.setSc, setPad, min_eq_right hc.le]
    · have hc' : ¬ evalE ⟨(O.take j).foldl min m0 :: e :: (j : ℤ) :: tl, out :: O :: rtl⟩
          (.lt (FP.ix 1 (FP.V 2)) (FP.V 0)) ≠ 0 := by
        simp [evalE, FP.ix, Frame.getSc, Frame.getAr, hc]
      rw [ite_eq_right hc']
      have := lawEx_skip procs
        (⟨(O.take j).foldl min m0 :: e :: (j : ℤ) :: tl, out :: O :: rtl⟩ : Frame)
      rw [min_eq_left (not_lt.1 hc)]
      exact this
  · intro j hj
    rw [foldl_min_take_succ m0 O j hj]
    simp [Frame.getSc, Frame.setSc, setPad]
  · intro j hj
    simp [evalE, Frame.getSc, Frame.getAr, hj]
  · simp [evalE, Frame.getSc, Frame.getAr]

/-! ### Loop 2: count and partition -/

def sgCntBody : Stmt := FP.seqs [.assign 3 (FP.ix 1 (FP.V 2)),
  .ite (.eq (FP.V 3) (FP.V 0)) (.assign 1 (.add (FP.V 1) (FP.C 1))) (.push 2 (FP.V 3))]

/-- The tail of the scalars in the count loop at counter `j`. -/
def sgXl (tl O : List ℤ) (j : ℕ) : List ℤ := if j = 0 then tl else [gd O (j - 1)]

/-- Partition: the entries `≠ m`. -/
def sgFilt (m : ℤ) (O : List ℤ) : List ℤ := O.filter fun y => decide (y ≠ m)

theorem setPad3 (m c j a : ℤ) (tl : List ℤ) (h : tl.length ≤ 1) :
    setPad (m :: c :: j :: tl) 3 a 0 = [m, c, j, a] := by
  rcases tl with _ | ⟨y, _ | ⟨z, tl⟩⟩
  · simp [setPad]
  · simp [setPad]
  · simp at h

theorem count_take_succ (m : ℤ) (O : List ℤ) (j : ℕ) (hj : j < O.length) :
    (O.take (j + 1)).count m = (O.take j).count m + if gd O j = m then 1 else 0 := by
  rw [take_succ' O j hj, List.count_append]
  by_cases h : gd O j = m <;> simp [h, List.count_singleton, eq_comm]

theorem filt_take_succ (m : ℤ) (O : List ℤ) (j : ℕ) (hj : j < O.length) :
    sgFilt m (O.take (j + 1)) = sgFilt m (O.take j) ++ if gd O j = m then [] else [gd O j] := by
  unfold sgFilt
  rw [take_succ' O j hj, List.filter_append]
  by_cases h : gd O j = m <;> simp [h]

theorem lawEx_sgCntLoop (procs : List Stmt) (f0 : Frame) (m : ℤ) (tl out O : List ℤ)
    (htl : tl.length ≤ 1) (hO : O ≠ [])
    (h0 : f0.setSc 2 0 = ⟨m :: 0 :: 0 :: tl, [out, O, []]⟩) :
    LawEx procs (forS 2 (FP.C 0) (.len 1) sgCntBody) f0 (fun o => o.fr)
      (Dist.pure ⟨[m, (O.count m : ℤ), (O.length : ℤ), gd O (O.length - 1)],
        [out, O, sgFilt m O]⟩) := by
  have hxl : ∀ j, (sgXl tl O j).length ≤ 1 := fun j => by
    unfold sgXl; split_ifs <;> simp [htl]
  have key := lawEx_forS_nat (procs := procs) 2 (.len 1) sgCntBody f0
    (fun j => (⟨m :: ((O.take j).count m : ℤ) :: (j : ℤ) :: sgXl tl O j,
      [out, O, sgFilt m (O.take j)]⟩ : Frame))
    (fun j => ⟨m :: ((O.take (j + 1)).count m : ℤ) :: (j : ℤ) :: [gd O j],
      [out, O, sgFilt m (O.take (j + 1))]⟩) O.length
    (by simpa [sgXl, sgFilt] using h0) ?_ ?_ ?_ ?_
  · have hn : O.length ≠ 0 := fun h => hO (List.length_eq_zero_iff.1 h)
    simpa [sgXl, hn] using key
  · intro j hj
    unfold sgCntBody
    simp only [FP.seqs]
    have h1 : (⟨m :: ((O.take j).count m : ℤ) :: (j : ℤ) :: sgXl tl O j,
        [out, O, sgFilt m (O.take j)]⟩ : Frame).setSc 3
        (evalE ⟨m :: ((O.take j).count m : ℤ) :: (j : ℤ) :: sgXl tl O j,
          [out, O, sgFilt m (O.take j)]⟩ (FP.ix 1 (FP.V 2))) =
        ⟨[m, ((O.take j).count m : ℤ), (j : ℤ), gd O j], [out, O, sgFilt m (O.take j)]⟩ := by
      simp [evalE, Frame.getSc, Frame.getAr, Frame.setSc, setPad3 _ _ _ _ _ (hxl j)]
    refine lawEx_assign_seq frameProj_fr h1 ?_
    refine lawEx_ite frameProj_fr ?_
    rw [count_take_succ m O j hj, filt_take_succ m O j hj]
    by_cases hc : gd O j = m
    · have hc' : evalE ⟨[m, ((O.take j).count m : ℤ), (j : ℤ), gd O j],
          [out, O, sgFilt m (O.take j)]⟩ (.eq (FP.V 3) (FP.V 0)) ≠ 0 := by
        simp [evalE, Frame.getSc, hc]
      rw [ite_eq_left hc']
      have := lawEx_assign procs 1 (.add (FP.V 1) (FP.C 1))
        (⟨[m, ((O.take j).count m : ℤ), (j : ℤ), gd O j], [out, O, sgFilt m (O.take j)]⟩ : Frame)
      convert this using 2
      simp [evalE, Frame.getSc, Frame.setSc, setPad, hc]
    · have hc' : ¬ evalE ⟨[m, ((O.take j).count m : ℤ), (j : ℤ), gd O j],
          [out, O, sgFilt m (O.take j)]⟩ (.eq (FP.V 3) (FP.V 0)) ≠ 0 := by
        simp [evalE, Frame.getSc, hc]
      rw [ite_eq_right hc']
      have := lawEx_push procs 2 (FP.V 3)
        (⟨[m, ((O.take j).count m : ℤ), (j : ℤ), gd O j], [out, O, sgFilt m (O.take j)]⟩ : Frame)
      convert this using 2
      simp [evalE, Frame.getSc, Frame.setAr, Frame.getAr, setPad, hc]
  · intro j hj
    simp [Frame.getSc, Frame.setSc, setPad, sgXl]
  · intro j hj
    simp [evalE, Frame.getSc, Frame.getAr, hj]
  · simp [evalE, Frame.getSc, Frame.getAr]

/-! ### Loop 3: copy `rest` back to `O` -/

theorem lawEx_sgCopy (procs : List Stmt) (f : Frame) (m e i : ℤ) (tl out O R : List ℤ)
    (hf : f = ⟨m :: e :: i :: tl, [out, O, R]⟩) :
    LawEx procs (FP.copyA 1 2 2) f (fun o => o.fr)
      (Dist.pure ⟨m :: e :: (R.length : ℤ) :: tl, [out, R, R]⟩) := by
  subst hf
  unfold FP.copyA FP.appendA FP.appendRange
  refine lawEx_clear_seq frameProj_fr rfl ?_
  have key := lawEx_forS_nat (procs := procs) 2 (.len 2) (.push 1 (FP.ix 2 (FP.V 2)))
    ((⟨m :: e :: i :: tl, [out, O, R]⟩ : Frame).setAr 1 [])
    (fun j => (⟨m :: e :: (j : ℤ) :: tl, [out, R.take j, R]⟩ : Frame))
    (fun j => ⟨m :: e :: (j : ℤ) :: tl, [out, R.take j ++ [gd R j], R]⟩) R.length
    (by simp [Frame.setSc, Frame.setAr, setPad]) ?_ ?_ ?_ ?_
  · simpa using key
  · intro j hj
    have := lawEx_push procs 1 (FP.ix 2 (FP.V 2))
      (⟨m :: e :: (j : ℤ) :: tl, [out, R.take j, R]⟩ : Frame)
    convert this using 2
    simp [evalE, Frame.getSc, Frame.getAr, Frame.setAr, setPad]
  · intro j hj
    rw [← take_succ' R j hj]
    simp [Frame.getSc, Frame.setSc, setPad]
  · intro j hj
    simp [evalE, Frame.getSc, Frame.getAr, hj]
  · simp [evalE, Frame.getSc, Frame.getAr]

/-! ### The body of one round -/

/-- The frame after one round, from the arrays `out`, `O`. -/
def sgGf (out O : List ℤ) : Frame :=
  ⟨[sgMin O, (O.count (sgMin O) : ℤ), ((sgFilt (sgMin O) O).length : ℤ), gd O (O.length - 1)],
    [out ++ [sgMin O, (O.count (sgMin O) : ℤ)], sgFilt (sgMin O) O, sgFilt (sgMin O) O]⟩

def sgTail : Stmt := FP.seqs [.assign 1 (FP.C 0), .clear 2,
  forS 2 (FP.C 0) (.len 1) sgCntBody, .push 0 (FP.V 0), .push 0 (FP.V 1), FP.copyA 1 2 2]

theorem lawEx_sgTail (procs : List Stmt) (e : ℤ) (tl out O : List ℤ) (rtl : List (List ℤ))
    (htl : tl.length ≤ 1) (hrtl : rtl.length ≤ 1) (hO : O ≠ []) :
    LawEx procs sgTail ⟨sgMin O :: e :: (O.length : ℤ) :: tl, out :: O :: rtl⟩
      (fun o => o.fr) (Dist.pure (sgGf out O)) := by
  unfold sgTail
  simp only [FP.seqs]
  have hrt : setPad (out :: O :: rtl) 2 [] [] = [out, O, []] := by
    rcases rtl with _ | ⟨r, _ | ⟨r', rtl⟩⟩
    · simp [setPad]
    · simp [setPad]
    · simp at hrtl
  refine lawEx_assign_seq frameProj_fr (fr' := ⟨sgMin O :: 0 :: (O.length : ℤ) :: tl,
    out :: O :: rtl⟩) (by simp [evalE, Frame.setSc, setPad]) ?_
  refine lawEx_clear_seq frameProj_fr (fr' := ⟨sgMin O :: 0 :: (O.length : ℤ) :: tl,
    [out, O, []]⟩) (by simp [Frame.setAr, hrt]) ?_
  refine lawEx_seq_dl frameProj_fr (lawEx_sgCntLoop procs _ (sgMin O) tl out O htl hO
    (by simp [Frame.setSc, setPad])) ?_
  have hlen : O.length - 1 < O.length := by
    have := List.length_pos_iff.2 hO; omega
  refine lawEx_push_seq frameProj_fr (fr' := ⟨[sgMin O, (O.count (sgMin O) : ℤ),
    (O.length : ℤ), gd O (O.length - 1)], [out ++ [sgMin O], O, sgFilt (sgMin O) O]⟩)
    (by simp [evalE, Frame.getSc, Frame.getAr, Frame.setAr, setPad]) ?_
  refine lawEx_push_seq frameProj_fr (fr' := ⟨[sgMin O, (O.count (sgMin O) : ℤ),
    (O.length : ℤ), gd O (O.length - 1)], [out ++ [sgMin O, (O.count (sgMin O) : ℤ)], O,
    sgFilt (sgMin O) O]⟩)
    (by simp [evalE, Frame.getSc, Frame.getAr, Frame.setAr, setPad]) ?_
  exact lawEx_sgCopy procs _ _ _ _ _ _ _ _ rfl

def sgBody : Stmt :=
  .seq (.assign 0 (FP.ix 1 (FP.C 0))) (.seq (forS 2 (FP.C 0) (.len 1) sgMinBody) sgTail)

theorem lawEx_sgBody (procs : List Stmt) (f : Frame) (out O : List ℤ) (hO : O ≠ [])
    (hsh : (f.sc = [] ∧ f.ar = [out, O]) ∨
      (∃ a b c d r, f.sc = [a, b, c, d] ∧ f.ar = [out, O, r])) :
    LawEx procs sgBody f (fun o => o.fr) (Dist.pure (sgGf out O)) := by
  obtain ⟨sc, ar⟩ := f
  unfold sgBody
  rcases hsh with ⟨hsc, har⟩ | ⟨a, b, c, d, r, hsc, har⟩
  · simp only at hsc har
    subst hsc har
    refine lawEx_assign_seq frameProj_fr (fr' := ⟨[gd O 0], [out, O]⟩)
      (by simp [evalE, Frame.setSc, setPad, Frame.getAr]) ?_
    refine lawEx_seq_dl frameProj_fr (lawEx_sgMinLoop procs _ (gd O 0) 0 [] out O []
      (by simp [Frame.setSc, setPad])) ?_
    exact lawEx_sgTail procs 0 [] out O [] (by simp) (by simp) hO
  · simp only at hsc har
    subst hsc har
    refine lawEx_assign_seq frameProj_fr (fr' := ⟨[gd O 0, b, c, d], [out, O, r]⟩)
      (by simp [evalE, Frame.setSc, setPad, Frame.getAr]) ?_
    refine lawEx_seq_dl frameProj_fr (lawEx_sgMinLoop procs _ (gd O 0) b [d] out O [r]
      (by simp [Frame.setSc, setPad])) ?_
    exact lawEx_sgTail procs b [d] out O [r] (by simp) (by simp) hO

/-! ### The outer loop -/

/-- The loop-head frame after `j` rounds. -/
def sgSt (O0 : List ℤ) : ℕ → Frame
  | 0 => ⟨[], [[], O0]⟩
  | j + 1 => sgGf ((sgSt O0 j).getAr 0) ((sgSt O0 j).getAr 1)

theorem sgSt_shape (O0 : List ℤ) (j : ℕ) :
    ((sgSt O0 j).sc = [] ∧ (sgSt O0 j).ar = [(sgSt O0 j).getAr 0, (sgSt O0 j).getAr 1]) ∨
    (∃ a b c d r, (sgSt O0 j).sc = [a, b, c, d] ∧
      (sgSt O0 j).ar = [(sgSt O0 j).getAr 0, (sgSt O0 j).getAr 1, r]) := by
  cases j with
  | zero => left; simp [sgSt, Frame.getAr]
  | succ j =>
    right
    show ∃ a b c d r, (sgGf ((sgSt O0 j).getAr 0) ((sgSt O0 j).getAr 1)).sc = [a, b, c, d] ∧
      (sgGf ((sgSt O0 j).getAr 0) ((sgSt O0 j).getAr 1)).ar =
        [(sgGf ((sgSt O0 j).getAr 0) ((sgSt O0 j).getAr 1)).getAr 0,
          (sgGf ((sgSt O0 j).getAr 0) ((sgSt O0 j).getAr 1)).getAr 1, r]
    generalize (sgSt O0 j).getAr 0 = out
    generalize (sgSt O0 j).getAr 1 = O
    exact ⟨_, _, _, _, sgFilt (sgMin O) O, rfl, rfl⟩

theorem sgSt_inv (O0 : List ℤ) (j : ℕ) :
    (∀ i < j, (sgSt O0 i).getAr 1 ≠ []) →
      (sgSt O0 j).getAr 0 ++ groupWord ((sgSt O0 j).getAr 1) = groupWord O0 := by
  induction j with
  | zero => intro _; simp [sgSt, Frame.getAr]
  | succ j ih =>
    intro h
    have hO := h j (Nat.lt_succ_self j)
    have := ih fun i hi => h i (by omega)
    rw [← this, groupWord_step hO]
    simp [sgSt, sgGf, Frame.getAr, sgFilt]

theorem sgSt_len (O0 : List ℤ) (j : ℕ) :
    ((sgSt O0 j).getAr 1).length + j ≤ O0.length ∨ ((sgSt O0 j).getAr 1).length = 0 := by
  induction j with
  | zero => left; simp [sgSt, Frame.getAr]
  | succ j ih =>
    have hnext : (sgSt O0 (j + 1)).getAr 1 =
        sgFilt (sgMin ((sgSt O0 j).getAr 1)) ((sgSt O0 j).getAr 1) := rfl
    rw [hnext]
    generalize (sgSt O0 j).getAr 1 = O at ih ⊢
    by_cases h0 : O.length = 0
    · right
      have : O = [] := List.length_eq_zero_iff.1 h0
      subst this
      simp [sgFilt]
    · left
      have hO : O ≠ [] := fun h => h0 (by simp [h])
      have hlt : (sgFilt (sgMin O) O).length < O.length := by
        unfold sgFilt
        rw [List.length_filter_lt_length_iff_exists]
        exact ⟨_, sgMin_mem hO, by simp⟩
      rcases ih with ih | ih
      · omega
      · exact absurd ih h0

theorem lawEx_sgLoop (procs : List Stmt) (O0 : List ℤ) :
    ∃ F : Frame, LawEx procs (.while (.lt (FP.C 0) (.len 1)) sgBody) ⟨[], [[], O0]⟩
      (fun o => o.fr) (Dist.pure F) ∧ F.getAr 0 = groupWord O0 := by
  have hex : ∃ n, ((sgSt O0 n).getAr 1).length = 0 := by
    refine ⟨O0.length, ?_⟩
    rcases sgSt_len O0 O0.length with h | h
    · omega
    · exact h
  classical
  set n := Nat.find hex with hn
  have hspec : ((sgSt O0 n).getAr 1).length = 0 := Nat.find_spec hex
  have hlt : ∀ j < n, ((sgSt O0 j).getAr 1).length ≠ 0 := fun j hj => Nat.find_min hex hj
  refine ⟨sgSt O0 n, ?_, ?_⟩
  · have := lawEx_while_nat (procs := procs) (c := .lt (FP.C 0) (.len 1)) (body := sgBody)
      (sgSt O0) n ?_ ?_ ?_
    · exact this
    · intro j hj
      have hO : (sgSt O0 j).getAr 1 ≠ [] := fun h => hlt j hj (by simp [h])
      exact lawEx_sgBody procs (sgSt O0 j) _ _ hO (sgSt_shape O0 j)
    · intro j hj
      have hp : (0 : ℤ) < (((sgSt O0 j).getAr 1).length : ℤ) := by
        exact_mod_cast Nat.pos_of_ne_zero (hlt j hj)
      show (if (0 : ℤ) < (((sgSt O0 j).getAr 1).length : ℤ) then (1 : ℤ) else 0) ≠ 0
      rw [ite_eq_left hp]
      exact one_ne_zero
    · show (if (0 : ℤ) < (((sgSt O0 n).getAr 1).length : ℤ) then (1 : ℤ) else 0) = 0
      simp [hspec]
  · have := sgSt_inv O0 n fun i hi h => hlt i hi (by simp [h])
    have h1 : (sgSt O0 n).getAr 1 = [] := List.length_eq_zero_iff.1 hspec
    rw [h1] at this
    simpa [groupWord] using this

theorem lawEx_sortGroupMain (procs : List Stmt) (a O0 : List ℤ) :
    LawEx procs FP.sortGroupS ⟨[], [a, O0]⟩ (fun o => o.fr.getAr 0)
      (Dist.pure (groupWord O0)) := by
  have hdef : FP.sortGroupS = .seq (.clear 0) (.while (.lt (FP.C 0) (.len 1)) sgBody) := rfl
  rw [hdef]
  obtain ⟨F, hF, hF0⟩ := lawEx_sgLoop procs O0
  refine lawEx_clear_seq (fun o o' h => by simp [h]) (fr' := ⟨[], [[], O0]⟩)
    (by simp [Frame.setAr, setPad]) ?_
  have := hF.map (fun f => f.getAr 0)
  rw [Dist.map_pure, hF0] at this
  exact this

end IntegerFactorization
