import IntegerFactorization.Sec6.Machine
import IntegerFactorization.Sec6.DescentLawWhile
import IntegerFactorization.Sec6.DescentLawUtil
import IntegerFactorization.Sec6.DescentLawUnifDist
import IntegerFactorization.Sec6.ProgLawTd
import IntegerFactorization.Sec6.ProgLawSort

/-!
# Deterministic helper procedures of `Factor` and `SingleSplit` (program-semantics work, Sec. 6)

The procedures `trialDiv` (7), `tdFactor` (8) and `sortGroup` (13) of the table
(Sec6/FactorProgramBase.lean) are deterministic loops with data-dependent iteration counts. Each
is specified as a point-mass `LawEx` (some finite time and space) of the *call statement*, on any
caller frame, in the same shape as `bernP_lawSpec` (Sec6/DescentLawProg.lean).
-/

namespace IntegerFactorization

open Model
open scoped ENNReal

/-- The output of `trialDiv(n, lo, hi, step)`: the least `t = lo + k·step ≤ hi` (`k ∈ ℕ`) with
`t ∣ n`, as a one-element word, or `[]` if there is none. -/
noncomputable def trialDivOut (n lo hi step : ℤ) : List ℤ :=
  open Classical in
  if h : ∃ k : ℕ, lo + k * step ≤ hi ∧ (lo + k * step) ∣ n then [lo + (Nat.find h : ℤ) * step]
  else []

theorem procs_trialDiv (pp : ParamProgs) :
    (factorProgram pp).prog.procs.getD FP.Idx.trialDiv .skip = FP.trialDivS := by
  show (FP.table pp (FP.stdLib pp)).getD 7 .skip = _
  rw [FP.table_getD_main pp _ (by decide)]
  rfl

theorem procs_tdFactor (pp : ParamProgs) :
    (factorProgram pp).prog.procs.getD FP.Idx.tdFactor .skip = FP.tdFactorS := by
  show (FP.table pp (FP.stdLib pp)).getD 8 .skip = _
  rw [FP.table_getD_main pp _ (by decide)]
  rfl

theorem procs_sortGroup (pp : ParamProgs) :
    (factorProgram pp).prog.procs.getD FP.Idx.sortGroup .skip = FP.sortGroupS := by
  show (FP.table pp (FP.stdLib pp)).getD 13 .skip = _
  rw [FP.table_getD_main pp _ (by decide)]
  rfl

/-! ### `trialDiv` -/

/-- Frame of `trialDiv`: scalars `n, lo, hi, step, t, found`. -/
def tdFr (n lo hi step t f : ℤ) : Frame := ⟨[n, lo, hi, step, t, f], []⟩

def tdGuard : Expr := FP.andE (.eq (.var 5) (.const 0)) (FP.le (.var 4) (.var 2))

def tdBody : Stmt :=
  .ite (.eq (.mod (.var 0) (.var 4)) (.const 0)) (.assign 5 (.const 1))
    (.assign 4 (.add (.var 4) (.var 3)))

theorem tdGuard_ne (n lo hi step : ℤ) (a : ℤ × ℤ) :
    evalE (tdFr n lo hi step a.1 a.2) tdGuard ≠ 0 ↔ a.2 = 0 ∧ a.1 ≤ hi := by
  simp only [tdGuard, FP.andE, FP.le, evalE, tdFr, Frame.getSc]
  simp
  tauto

noncomputable def tdStep (n step : ℤ) (a : ℤ × ℤ) : Dist (ℤ × ℤ) :=
  Dist.pure (if n % a.1 = 0 then (a.1, 1) else (a.1 + step, a.2))

theorem lawEx_tdBody (procs : List Stmt) (n lo hi step : ℤ) (a : ℤ × ℤ) :
    LawEx procs tdBody (tdFr n lo hi step a.1 a.2) (fun o => o.fr)
      ((tdStep n step a).map (fun b => tdFr n lo hi step b.1 b.2)) := by
  unfold tdBody
  refine lawEx_ite frameProj_fr ?_
  by_cases h : n % a.1 = 0
  · have hc : evalE (tdFr n lo hi step a.1 a.2) (.eq (.mod (.var 0) (.var 4)) (.const 0)) ≠ 0 := by
      simp [evalE, tdFr, Frame.getSc, h]
    rw [ite_eq_left hc]
    have := lawEx_assign procs 5 (.const 1) (tdFr n lo hi step a.1 a.2)
    simp only [tdStep, ite_eq_left h, Dist.map_pure]
    convert this using 2
    simp [evalE, tdFr, Frame.getSc, Frame.setSc, setPad]
  · have hc : ¬ evalE (tdFr n lo hi step a.1 a.2)
        (.eq (.mod (.var 0) (.var 4)) (.const 0)) ≠ 0 := by
      simp [evalE, tdFr, Frame.getSc, h]
    rw [ite_eq_right hc]
    have := lawEx_assign procs 4 (.add (.var 4) (.var 3)) (tdFr n lo hi step a.1 a.2)
    simp only [tdStep, ite_eq_right h, Dist.map_pure]
    convert this using 2
    simp [evalE, tdFr, Frame.getSc, Frame.setSc, setPad]


def tdFin (n hi step : ℤ) : ℕ → ℤ → ℤ × ℤ
  | 0, t => (t, 0)
  | k + 1, t => if t ≤ hi then (if n % t = 0 then (t, 1) else tdFin n hi step k (t + step))
      else (t, 0)

theorem iter_tdStep (n lo hi step : ℤ) :
    ∀ (k : ℕ) (t : ℤ),
      Dist.iter (tdStep n step)
        (fun a => evalE (tdFr n lo hi step a.1 a.2) tdGuard ≠ 0) k (t, 0) =
        Dist.pure (tdFin n hi step k t) := by
  intro k
  induction k with
  | zero => intro t; simp [Dist.iter, tdFin]
  | succ k ih =>
    intro t
    by_cases ht : t ≤ hi
    · have hc : evalE (tdFr n lo hi step (t, 0).1 (t, 0).2) tdGuard ≠ 0 :=
        (tdGuard_ne n lo hi step (t, 0)).2 ⟨rfl, ht⟩
      rw [Dist.iter_succ_of_cont (step := tdStep n step) (a := (t, 0))
        (cont := fun a => evalE (tdFr n lo hi step a.1 a.2) tdGuard ≠ 0) hc, tdStep,
        Dist.pure_bind_eq]
      by_cases h : n % t = 0
      · simp only [ite_eq_left h, tdFin, ite_eq_left ht]
        rw [Dist.iter_of_not_cont]
        intro hh
        have := ((tdGuard_ne n lo hi step (t, 1)).1 hh).1
        simp at this
      · simp only [ite_eq_right h, tdFin, ite_eq_left ht]
        exact ih _
    · rw [Dist.iter_of_not_cont]
      · simp [tdFin, ht]
      · intro hh
        exact ht ((tdGuard_ne n lo hi step (t, 0)).1 hh).2


theorem shift_eq (t step : ℤ) (k : ℕ) : t + ((k + 1 : ℕ) : ℤ) * step = t + step + k * step := by
  push_cast; ring

open Classical in
theorem trialDivOut_shift {n t hi step : ℤ} (ht : ¬ t ∣ n) :
    trialDivOut n t hi step = trialDivOut n (t + step) hi step := by
  have hP : (∃ k : ℕ, t + k * step ≤ hi ∧ (t + k * step) ∣ n) ↔
      (∃ k : ℕ, t + step + k * step ≤ hi ∧ (t + step + k * step) ∣ n) := by
    constructor
    · rintro ⟨k, hk, hd⟩
      cases k with
      | zero => simp at hd; exact absurd hd ht
      | succ k =>
        rw [shift_eq] at hk hd
        exact ⟨k, hk, hd⟩
    · rintro ⟨k, hk, hd⟩
      refine ⟨k + 1, ?_, ?_⟩ <;> rw [shift_eq] <;> assumption
  unfold trialDivOut
  by_cases h2 : ∃ k : ℕ, t + step + k * step ≤ hi ∧ (t + step + k * step) ∣ n
  · have h1 := hP.2 h2
    rw [dite_eq_left h1, dite_eq_left h2]
    have : Nat.find h1 = Nat.find h2 + 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨?_, fun m hm => ?_⟩
      · rw [shift_eq]
        exact Nat.find_spec h2
      · cases m with
        | zero => simp [ht]
        | succ m =>
          have hm' : m < Nat.find h2 := by omega
          have := Nat.find_min h2 hm'
          rw [shift_eq]
          exact this
    rw [this, shift_eq]
  · have h1 : ¬ ∃ k : ℕ, t + k * step ≤ hi ∧ (t + k * step) ∣ n := fun h => h2 (hP.1 h)
    rw [dite_eq_right h1, dite_eq_right h2]


open Classical in
theorem trialDivOut_nil {n t hi step : ℤ} (hstep : 1 ≤ step) (ht : hi < t) :
    trialDivOut n t hi step = [] := by
  unfold trialDivOut
  rw [dite_eq_right]
  rintro ⟨k, hk, -⟩
  have : 0 ≤ (k : ℤ) * step := Int.mul_nonneg (Int.natCast_nonneg k) (by omega)
  omega

open Classical in
theorem trialDivOut_zero {n t hi step : ℤ} (hle : t ≤ hi) (hd : t ∣ n) :
    trialDivOut n t hi step = [t] := by
  unfold trialDivOut
  have h : ∃ k : ℕ, t + k * step ≤ hi ∧ (t + k * step) ∣ n := ⟨0, by simpa using ⟨hle, hd⟩⟩
  rw [dite_eq_left h]
  have : Nat.find h = 0 := (Nat.find_eq_zero h).2 (by simpa using ⟨hle, hd⟩)
  simp [this]

theorem tdFin_spec {n hi step : ℤ} (hstep : 1 ≤ step) :
    ∀ (k : ℕ) (t : ℤ), hi < t + k * step →
      ((tdFin n hi step k t).2 = 1 ∧ trialDivOut n t hi step = [(tdFin n hi step k t).1]) ∨
      ((tdFin n hi step k t).2 = 0 ∧ trialDivOut n t hi step = []) := by
  intro k
  induction k with
  | zero =>
    intro t h
    right
    simp only [tdFin, Nat.cast_zero, zero_mul, add_zero] at h ⊢
    exact ⟨trivial, trialDivOut_nil hstep h⟩
  | succ k ih =>
    intro t h
    by_cases ht : t ≤ hi
    · by_cases hd : n % t = 0
      · left
        simp only [tdFin, ite_eq_left ht, ite_eq_left hd]
        exact ⟨trivial, trialDivOut_zero ht (Int.dvd_of_emod_eq_zero hd)⟩
      · have hnd : ¬ t ∣ n := fun h' => hd (Int.emod_eq_zero_of_dvd h')
        simp only [tdFin, ite_eq_left ht, ite_eq_right hd]
        rw [trialDivOut_shift hnd]
        exact ih (t + step) (by rw [shift_eq] at h; linarith)
    · right
      simp only [tdFin, ite_eq_right ht]
      exact ⟨trivial, trialDivOut_nil hstep (by omega)⟩


def tdI (lo hi step : ℤ) (k : ℕ) (a : ℤ × ℤ) : Prop :=
  lo ≤ a.1 ∧ a.1 ≤ max lo (hi + step) ∧ (a.2 = 0 ∨ a.2 = 1) ∧ (a.2 = 0 → hi < a.1 + k * step)

theorem lawEx_tdLoop (procs : List Stmt) (n lo hi step : ℤ) (hstep : 1 ≤ step) :
    ∀ (k : ℕ) (a : ℤ × ℤ), tdI lo hi step k a →
      LawEx procs (.while tdGuard tdBody) (tdFr n lo hi step a.1 a.2) (fun o => o.fr)
        ((Dist.iter (tdStep n step)
          (fun a => evalE (tdFr n lo hi step a.1 a.2) tdGuard ≠ 0) k a).map
          (fun b => tdFr n lo hi step b.1 b.2)) := by
  refine lawEx_while_fin (fun a : ℤ × ℤ => tdFr n lo hi step a.1 a.2) (tdStep n step)
    (tdI lo hi step) ?_ ?_ ?_ ?_
  · refine ((Set.finite_Icc lo (max lo (hi + step))).prod (Set.finite_Icc (0 : ℤ) 1)).subset ?_
    rintro a ⟨k, h1, h2, h3, -⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rcases h3 with h | h <;> simp [h]
  · intro a h
    by_contra hne
    obtain ⟨hf, hle⟩ := (tdGuard_ne n lo hi step a).1 hne
    have := h.2.2.2 hf
    simp at this
    omega
  · intro a _ _
    exact lawEx_tdBody procs n lo hi step a
  · intro k a h hc
    obtain ⟨hlo, hmax, hf, hdec⟩ := h
    obtain ⟨hf0, hle⟩ := (tdGuard_ne n lo hi step a).1 hc
    unfold tdStep
    refine Dist.all_pure ?_
    by_cases hm : n % a.1 = 0
    · simp only [ite_eq_left hm]
      refine ⟨hlo, hmax, Or.inr rfl, fun h => by simp at h⟩
    · simp only [ite_eq_right hm]
      refine ⟨by omega, ?_, hf, fun h0 => ?_⟩
      · exact le_max_of_le_right (by omega)
      · have := hdec hf0
        rw [shift_eq] at this
        linarith


/-- The tail `clear 0; when found (push 0 t)` of `trialDiv`. -/
theorem lawEx_tdTail (procs : List Stmt) (n lo hi step t f : ℤ) (hf : f = 0 ∨ f = 1) :
    LawEx procs (.seq (.clear 0) (FP.when (.var 5) (.push 0 (.var 4)))) (tdFr n lo hi step t f)
      (fun o => o.fr.getAr 0) (Dist.pure (if f = 1 then [t] else [])) := by
  refine lawEx_seq_dl (fun o o' h => by simp [h]) (lawEx_clear procs 0 _) ?_
  unfold FP.when
  refine lawEx_ite (fun o o' h => by simp [h]) ?_
  rcases hf with rfl | rfl
  · have hc : ¬ evalE ((tdFr n lo hi step t 0).setAr 0 []) (.var 5) ≠ 0 := by
      simp [evalE, tdFr, Frame.getSc, Frame.setAr, setPad]
    rw [ite_eq_right hc]
    have := (lawEx_skip procs ((tdFr n lo hi step t 0).setAr 0 [])).map (fun f => f.getAr 0)
    simpa [Frame.setAr, setPad, tdFr, Frame.getAr] using this
  · have hc : evalE ((tdFr n lo hi step t 1).setAr 0 []) (.var 5) ≠ 0 := by
      simp [evalE, tdFr, Frame.getSc, Frame.setAr, setPad]
    rw [ite_eq_left hc]
    have := (lawEx_push procs 0 (.var 4) ((tdFr n lo hi step t 1).setAr 0 [])).map
      (fun f => f.getAr 0)
    simpa [Frame.setAr, setPad, tdFr, Frame.getAr, Frame.getSc, evalE] using this

theorem lawEx_trialDivMain (procs : List Stmt) (n lo hi step : ℤ) (hstep : 1 ≤ step) :
    LawEx procs FP.trialDivS ⟨[n, lo, hi, step], []⟩ (fun o => o.fr.getAr 0)
      (Dist.pure (trialDivOut n lo hi step)) := by
  have hfr1 : (⟨[n, lo, hi, step], []⟩ : Frame).setSc 4 (evalE ⟨[n, lo, hi, step], []⟩ (.var 1)) =
      ⟨[n, lo, hi, step, lo], []⟩ := by
    simp [evalE, Frame.getSc, Frame.setSc, setPad]
  have hfr2 : (⟨[n, lo, hi, step, lo], []⟩ : Frame).setSc 5
      (evalE ⟨[n, lo, hi, step, lo], []⟩ (.const 0)) = tdFr n lo hi step lo 0 := by
    simp [evalE, Frame.getSc, Frame.setSc, setPad, tdFr]
  have hproj : FrameProj (fun o : Outcome => o.fr.getAr 0) := fun o o' h => by simp [h]
  set k0 : ℕ := (hi - lo).toNat + 1 with hk0
  have hI : tdI lo hi step k0 (lo, 0) := by
    refine ⟨le_rfl, le_max_left _ _, Or.inl rfl, fun _ => ?_⟩
    have h1 : (hi - lo) + 1 ≤ (k0 : ℤ) := by
      rw [hk0]; push_cast; omega
    have h2 : (k0 : ℤ) ≤ k0 * step := by nlinarith
    simp only
    linarith
  have key := lawEx_tdLoop procs n lo hi step hstep k0 (lo, 0) hI
  rw [iter_tdStep, Dist.map_pure] at key
  have hlt : hi < lo + k0 * step := hI.2.2.2 rfl
  simp only [FP.trialDivS, FP.seqs]
  refine lawEx_assign_seq hproj hfr1 (lawEx_assign_seq hproj hfr2 (lawEx_seq_dl hproj key ?_))
  rcases tdFin_spec (n := n) hstep k0 lo hlt with ⟨hf, hout⟩ | ⟨hf, hout⟩
  · rw [hout]
    have := lawEx_tdTail procs n lo hi step (tdFin n hi step k0 lo).1 (tdFin n hi step k0 lo).2
      (Or.inr hf)
    simpa [hf] using this
  · rw [hout]
    have := lawEx_tdTail procs n lo hi step (tdFin n hi step k0 lo).1 (tdFin n hi step k0 lo).2
      (Or.inl hf)
    simpa [hf] using this

/-- **Procedure `trialDiv` (7).** From any caller frame with `step ≥ 1` (so the loop ends), the
call `callA trialDiv [n, lo, hi, step] o` realizes the point mass at the caller frame with array
`o` set to `trialDivOut n lo hi step`. -/
theorem lawEx_trialDivP (pp : ParamProgs) (fr : Frame) (a b c d o : ℕ)
    (hstep : 1 ≤ fr.getSc d) :
    LawEx (factorProgram pp).prog.procs (FP.callA FP.Idx.trialDiv [a, b, c, d] o) fr
      (fun o' => o'.fr)
      (Dist.pure (fr.setAr o (trialDivOut (fr.getSc a) (fr.getSc b) (fr.getSc c)
        (fr.getSc d)))) := by
  have hcf : calleeFrame fr [a, b, c, d] [] =
      ⟨[fr.getSc a, fr.getSc b, fr.getSc c, fr.getSc d], []⟩ := by simp [calleeFrame]
  have h := lawEx_call_out (procs := (factorProgram pp).prog.procs) (p := FP.Idx.trialDiv)
    (args := [a, b, c, d]) (arrArgs := []) (rets := []) (arrRets := [o]) (fr := fr)
    (g := fun f => f.getAr 0) (ρ := fun l => fr.setAr o l) (fun c => retFrame_out fr c o)
    (proj := fun f => f)
    (dg := Dist.pure (trialDivOut (fr.getSc a) (fr.getSc b) (fr.getSc c) (fr.getSc d)))
    (by rw [procs_trialDiv, hcf]
        exact lawEx_trialDivMain _ _ _ _ _ hstep)
  unfold FP.callA
  simpa only [Dist.map_pure] using h

/-- **Procedure `tdFactor` (8).** From any caller frame with `n ≥ 1`, `callA tdFactor [n] o`
realizes the point mass at the caller frame with array `o` set to the prime factors of `n` with
multiplicity, increasing (`Nat.primeFactorsList`). -/
theorem lawEx_tdFactorP (pp : ParamProgs) (fr : Frame) (a o : ℕ) (hn : 1 ≤ fr.getSc a) :
    LawEx (factorProgram pp).prog.procs (FP.callA FP.Idx.tdFactor [a] o) fr (fun o' => o'.fr)
      (Dist.pure (fr.setAr o
        ((Nat.primeFactorsList (fr.getSc a).toNat).map fun p => (p : ℤ)))) := by
  have hcf : calleeFrame fr [a] [] = ⟨[((fr.getSc a).toNat : ℤ)], []⟩ := by
    simp [calleeFrame, Int.toNat_of_nonneg (by omega : 0 ≤ fr.getSc a)]
  have h := lawEx_call_out (procs := (factorProgram pp).prog.procs) (p := FP.Idx.tdFactor)
    (args := [a]) (arrArgs := []) (rets := []) (arrRets := [o]) (fr := fr)
    (g := fun f => f.getAr 0) (ρ := fun l => fr.setAr o l) (fun c => retFrame_out fr c o)
    (proj := fun f => f)
    (dg := Dist.pure (pfZ (fr.getSc a).toNat))
    (by rw [procs_tdFactor, hcf]
        exact lawEx_tdFactorMain _ _ (by omega))
  unfold FP.callA
  rw [pfZ_eq]
  simpa only [Dist.map_pure] using h

/-- **Procedure `sortGroup` (13).** The call `.call sortGroup [] [0, O] [] [0]` replaces array `0`
by the group-sort word of array `O`. -/
theorem lawEx_sortGroupP (pp : ParamProgs) (fr : Frame) (O : ℕ) :
    LawEx (factorProgram pp).prog.procs (.call FP.Idx.sortGroup [] [0, O] [] [0]) fr
      (fun o' => o'.fr) (Dist.pure (fr.setAr 0 (groupWord (fr.getAr O)))) := by
  have hcf : calleeFrame fr [] [0, O] = ⟨[], [fr.getAr 0, fr.getAr O]⟩ := by
    simp [calleeFrame]
  have h := lawEx_call_out (procs := (factorProgram pp).prog.procs) (p := FP.Idx.sortGroup)
    (args := []) (arrArgs := [0, O]) (rets := []) (arrRets := [0]) (fr := fr)
    (g := fun f => f.getAr 0) (ρ := fun l => fr.setAr 0 l) (fun c => retFrame_out fr c 0)
    (proj := fun f => f)
    (dg := Dist.pure (groupWord (fr.getAr O)))
    (by rw [procs_sortGroup, hcf]
        exact lawEx_sortGroupMain _ _ _)
  simpa only [Dist.map_pure] using h

end IntegerFactorization
