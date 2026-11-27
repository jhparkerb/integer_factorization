import IntegerFactorization.Sec6.DescentLawCall
import IntegerFactorization.Sec6.FactorProgram

/-!
# Leaf calls on the linked table (program-semantics work, step (1))

`FP.linkLibs` embeds each library `q` as the closed block `q.close` at an offset; this file proves

* `linkLibs_getD_block`: the table content of the `i`-th block, and `linkLibs_snd_getD`: its entry;
* `lawSpec_call_leafDet` / `lawSpec_call_leafProb`: a call of a leaf, specified by `Prog.DetFr`
  resp. by its output law (`probFr`), realizes the point mass resp. the output law, on the linked
  table (`lawSpec_block` + `Prog.runFr_close` + `lawSpec_call_out`).
-/

namespace IntegerFactorization

open Model
open scoped ENNReal

namespace FP

/-- The offset of the `i`-th block of `linkLibs k qs`. -/
def blockOff (k : ℕ) (qs : List Prog) (i : ℕ) : ℕ :=
  k + ((qs.take i).map fun q => q.close.procs.length).sum

theorem linkLibs_length_fst (k : ℕ) (qs : List Prog) :
    (linkLibs k qs).1.length = (qs.map fun q => q.close.procs.length).sum := by
  induction qs generalizing k with
  | nil => rfl
  | cons q qs ih => simp [linkLibs, ih]

/-- The table content of the `i`-th block. -/
theorem linkLibs_getD_block (pre : List Stmt) (k : ℕ) (hk : pre.length = k) (qs : List Prog) :
    ∀ (i : ℕ) (hi : i < qs.length) (p : ℕ), p < (qs[i]'hi).close.procs.length →
      (pre ++ (linkLibs k qs).1).getD (blockOff k qs i + p) .skip =
        ((qs[i]'hi).close.procs.getD p .skip).shiftCalls (blockOff k qs i) := by
  induction qs generalizing pre k with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons q qs ih =>
    intro i hi p hp
    cases i with
    | zero =>
      simp only [blockOff, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      simp only [List.getElem_cons_zero] at hp ⊢
      have h1 : (pre ++ (linkLibs k (q :: qs)).1).getD (k + p) .skip =
          (q.close.procs.map (Stmt.shiftCalls k)).getD p .skip := by
        simp only [linkLibs]
        rw [← List.append_assoc, List.getD_append _ _ _ _ (by simp [hk]; omega),
          List.getD_append_right _ _ _ _ (by omega)]
        simp [hk]
      rw [h1]
      exact List.getD_map (f := Stmt.shiftCalls k) (l := q.close.procs) (n := p) (d := Stmt.skip)
    | succ i =>
      have hi' : i < qs.length := Nat.lt_of_succ_lt_succ hi
      have hoff : blockOff k (q :: qs) (i + 1) = blockOff (k + q.close.procs.length) qs i := by
        simp only [blockOff, List.take_succ_cons, List.map_cons, List.sum_cons]
        omega
      simp only [List.getElem_cons_succ] at hp ⊢
      rw [hoff]
      have := ih (pre ++ q.close.procs.map (Stmt.shiftCalls k)) (k + q.close.procs.length)
        (by simp [hk]) i hi' p hp
      simpa [linkLibs, List.append_assoc] using this

/-- The entry of the `i`-th library. -/
theorem linkLibs_snd_getD (k : ℕ) (qs : List Prog) (i : ℕ) (hi : i < qs.length) :
    (linkLibs k qs).2.getD i 0 = blockOff k qs i + (qs[i]'hi).close.main := by
  induction qs generalizing k i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons q qs ih =>
    cases i with
    | zero => simp [linkLibs, blockOff]
    | succ i =>
      have hi' : i < qs.length := Nat.lt_of_succ_lt_succ hi
      have hoff : blockOff k (q :: qs) (i + 1) = blockOff (k + q.close.procs.length) qs i := by
        simp only [blockOff, List.take_succ_cons, List.map_cons, List.sum_cons]
        omega
      simp only [linkLibs, List.getD_cons_succ, List.getElem_cons_succ, hoff]
      exact ih _ i hi'

end FP

/-! ### Leaf calls on a table containing the block of `q.close` -/

theorem Prog.timeFr_close (q : Prog) (fr : Frame) (ω : ℕ → Bool) :
    q.close.timeFr fr ω = q.timeFr fr ω := by
  simp only [Prog.timeFr, Prog.runFr_close]

theorem Prog.spaceFr_close (q : Prog) (fr : Frame) (ω : ℕ → Bool) :
    q.close.spaceFr fr ω = q.spaceFr fr ω := by
  simp only [Prog.spaceFr, Prog.runFr_close]

theorem Prog.expTimeFr_close (q : Prog) (fr : Frame) : q.close.expTimeFr fr = q.expTimeFr fr := by
  simp only [Prog.expTimeFr, Prog.timeFr_close]

theorem Prog.worstSpaceFr_close (q : Prog) (fr : Frame) :
    q.close.worstSpaceFr fr = q.worstSpaceFr fr := by
  simp only [Prog.worstSpaceFr, Prog.spaceFr_close]

theorem Prog.probFr_close (q : Prog) (fr : Frame) (A : Set (List ℤ)) :
    q.close.probFr fr A = q.probFr fr A := by
  simp only [Prog.probFr, Prog.runFr_close]

/-- The return frame of a call that copies back only the callee's output array into array `o`. -/
theorem retFrame_out (fr c : Frame) (o : ℕ) :
    retFrame fr c [] [o] = fr.setAr o (c.getAr 0) := by
  simp [retFrame]

/-- **A deterministic leaf, called on the linked table.** `q.close` sits at offset `k` of the
table `T`; if `q` run from the callee frame of the call halts with output `out` on every coin
sequence (`Prog.DetFr`), the call realizes the point mass at the caller frame with array `o` set
to `out`. -/
theorem lawSpec_call_leafDet {α : Type} {T : List Stmt} {q : Prog} {k : ℕ}
    (hT : ∀ p < q.close.procs.length,
      T.getD (k + p) .skip = (q.close.procs.getD p .skip).shiftCalls k)
    {args arrArgs : List ℕ} {o : ℕ} {fr : Frame} {out : List ℤ} {T0 S0 : ℝ}
    (hdet : q.DetFr (calleeFrame fr args arrArgs) out T0 S0) (proj : Frame → α) :
    ∃ Tm Sm : ℝ≥0∞, LawSpec T (.call (k + q.close.main) args arrArgs [] [o]) fr
      (fun o' => proj o'.fr) (Dist.pure (proj (fr.setAr o out))) Tm Sm := by
  classical
  have hmain : q.close.main < q.close.procs.length := by
    simp only [Prog.close, List.length_append, List.length_map, List.length_singleton]
    split_ifs <;> omega
  have h1 : LawSpec q.close.procs (q.close.procs.getD q.close.main .skip)
      (calleeFrame fr args arrArgs) (fun o => o.fr.getAr 0) (Dist.pure out)
      (ENNReal.ofReal T0) (ENNReal.ofReal S0) := by
    refine lawSpec_of_runFr_det q.close _ out fun ω => ?_
    obtain ⟨r, hr, ho, ht, hs⟩ := hdet ω
    refine ⟨r, by rw [Prog.runFr_close]; exact hr, ho, ?_, ?_⟩
    · rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal ht
    · rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hs
  have h2 := lawSpec_block (T := T) (k := k) hT (Prog.close_callsBelow q)
    (Prog.close_callsBelow q _ hmain) h1
  rw [← hT _ hmain] at h2
  have h3 := lawSpec_call_out (procs := T) (p := k + q.close.main) (args := args)
    (arrArgs := arrArgs) (rets := []) (arrRets := [o]) (fr := fr) (g := fun f => f.getAr 0)
    (ρ := fun l => fr.setAr o l) (fun c => retFrame_out fr c o) (proj := proj)
    (dg := Dist.pure out) (Fo := ⌈S0⌉₊) (Fr := (fr.setAr o out).size) h2
    ((ENNReal.ofReal_le_ofReal (Nat.le_ceil S0)).trans_eq (ENNReal.ofReal_natCast _))
    (Dist.all_pure le_rfl)
  exact ⟨_, _, by simpa only [Dist.map_pure] using h3⟩


theorem Dist.exists_all_le {α : Type} (d : Dist α) (f : α → ℕ) : ∃ B, d.All fun a => f a ≤ B :=
  ⟨(d.atoms.map fun x => f x.2).sum, fun x hx =>
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨x, hx, rfl⟩)⟩

/-- **A sampler leaf, called on the linked table.** As `lawSpec_call_leafDet`, for a leaf that
halts on every coin sequence and whose output has the law `d` (`probFr`), with expected time
`≤ Tq` and finite worst-case space `≤ Sq`: the call realizes the image of `d`. -/
theorem lawSpec_call_leafProb {α : Type} {T : List Stmt} {q : Prog} {k : ℕ}
    (hT : ∀ p < q.close.procs.length,
      T.getD (k + p) .skip = (q.close.procs.getD p .skip).shiftCalls k)
    {args arrArgs : List ℕ} {o : ℕ} {fr : Frame} {d : Dist (List ℤ)} {Tq Sq : ℝ≥0∞}
    (hSq : Sq ≠ ⊤) (hv : d.Valid) (hh : ∀ ω, q.HaltsFr (calleeFrame fr args arrArgs) ω)
    (hp : ∀ A : Set (List ℤ), q.probFr (calleeFrame fr args arrArgs) A =
      ENNReal.ofReal (d.prob (· ∈ A)))
    (ht : q.expTimeFr (calleeFrame fr args arrArgs) ≤ Tq)
    (hs : (q.worstSpaceFr (calleeFrame fr args arrArgs) : ℝ≥0∞) ≤ Sq) (proj : Frame → α) :
    ∃ Tm Sm : ℝ≥0∞, LawSpec T (.call (k + q.close.main) args arrArgs [] [o]) fr
      (fun o' => proj o'.fr) (d.map fun l => proj (fr.setAr o l)) Tm Sm := by
  classical
  have hmain : q.close.main < q.close.procs.length := by
    simp only [Prog.close, List.length_append, List.length_map, List.length_singleton]
    split_ifs <;> omega
  have h1 : LawSpec q.close.procs (q.close.procs.getD q.close.main .skip)
      (calleeFrame fr args arrArgs) (fun o => o.fr.getAr 0) d Tq Sq :=
    lawSpec_of_probFr q.close _ hv (fun ω => (Prog.haltsFr_close q _ ω).2 (hh ω))
      (fun A => (Prog.probFr_close q _ A).trans (hp A))
      ((Prog.expTimeFr_close q _).le.trans ht)
      (by rw [Prog.worstSpaceFr_close]; exact hs)
  have h2 := lawSpec_block (T := T) (k := k) hT (Prog.close_callsBelow q)
    (Prog.close_callsBelow q _ hmain) h1
  rw [← hT _ hmain] at h2
  obtain ⟨Fo, hFo⟩ := ENNReal.exists_nat_gt hSq
  obtain ⟨Fr, hFr⟩ := Dist.exists_all_le d fun l => (fr.setAr o l).size
  exact ⟨_, _, lawSpec_call_out (procs := T) (p := k + q.close.main) (args := args)
    (arrArgs := arrArgs) (rets := []) (arrRets := [o]) (fr := fr) (g := fun f => f.getAr 0)
    (ρ := fun l => fr.setAr o l) (fun c => retFrame_out fr c o) (proj := proj)
    (dg := d) (Fo := Fo) (Fr := Fr) h2 hFo.le hFr⟩

end IntegerFactorization
