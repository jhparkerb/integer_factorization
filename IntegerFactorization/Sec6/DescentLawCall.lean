import IntegerFactorization.Model.ProbHoare
import IntegerFactorization.Model.Compile.ExecFacts

/-!
# The call rule for callees specified by their output only

`lawSpec_call` (Model/ProbHoare.lean) needs the law of the callee's *whole* final frame. A leaf
subroutine of the factoring program is specified only by its output array (`Prog.runFr`), the
other registers of its final frame being unspecified (and possibly coin-dependent). For a call
that copies back only the callee's output array, the caller's new frame depends on the callee's
final frame through that array alone, which is what `lawSpec_call_out` uses: the callee is
specified by the law of `g o.fr` (here `g = (·.getAr 0)`), and the copy-back factors through `g`.
-/

namespace IntegerFactorization.Model

open MeasureTheory
open scoped ENNReal

/-- **`call` through a projection of the callee's final frame.** If the copy-back
`retFrame fr c rets arrRets` is a function `ρ (g c)` of `g c`, and the callee realizes the law
`dg` of `g o.fr` (with expected time `≤ Tc` and space `≤ Sc ≤ Fo`), then the call realizes the
image of `dg` under `ρ`. The callee's final frame is at most as large as its space, so the
copy-back charge is `Fo`. -/
theorem lawSpec_call_out {α β : Type} {procs : List Stmt} {p : ℕ}
    {args arrArgs rets arrRets : List ℕ} {fr : Frame} {g : Frame → β} {ρ : β → Frame}
    (hρ : ∀ c : Frame, retFrame fr c rets arrRets = ρ (g c)) {proj : Frame → α}
    {dg : Dist β} {Tc Sc : ℝ≥0∞} {Fo Fr : ℕ}
    (hcallee : LawSpec procs (procs.getD p .skip) (calleeFrame fr args arrArgs)
      (fun o => g o.fr) dg Tc Sc)
    (hSo : Sc ≤ Fo) (hFr : dg.All fun b => (ρ b).size ≤ Fr) :
    LawSpec procs (.call p args arrArgs rets arrRets) fr
      (fun o => proj o.fr) (dg.map fun b => proj (ρ b))
      (fr.size + 1 + (calleeFrame fr args arrArgs).size + Fo + Tc)
      (max (fr.size + Sc) Fr) := by
  classical
  have hrun : ∀ ω, execRun procs ω (.call p args arrArgs rets arrRets) fr 0 =
      (execRun procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0).map
        fun o => ⟨retFrame fr o.fr rets arrRets, o.pos,
          fr.size + 1 + (calleeFrame fr args arrArgs).size + o.fr.size + o.time,
          max (fr.size + o.space) (retFrame fr o.fr rets arrRets).size⟩ :=
    fun ω => execRun_map_of_fuel 0 _ fun f => by
      simp only [exec, Nat.add_zero]
      rcases hh : exec procs ω f (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 with
        _ | o <;> simp only [calleeFrame, retFrame] at hh ⊢ <;> rw [hh] <;> rfl
  have hT : ∀ ω, outTime procs ω (.call p args arrArgs rets arrRets) fr 0 = ⊤ ↔
      outTime procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 = ⊤ := fun ω => by
    simp only [outTime, hrun ω]
    cases execRun procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 <;> simp
  -- on every halting run the callee's final frame is at most `Fo`
  have hsz : ∀ ω o, execRun procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 =
      some o → o.fr.size ≤ Fo ∧ (o.space : ℝ≥0∞) ≤ Sc := by
    intro ω o hh
    have h1 : (o.space : ℝ≥0∞) ≤ Sc := by
      have := (le_iSup (fun ω => (outSpace procs ω (procs.getD p .skip)
        (calleeFrame fr args arrArgs) 0 : ℝ≥0∞)) ω).trans hcallee.space_le
      simpa only [outSpace, hh, ENat.toENNReal_coe] using this
    refine ⟨?_, h1⟩
    obtain ⟨f, hf⟩ := exists_exec_of_execRun hh
    have h2 : o.fr.size ≤ o.space := exec_fr_size_le_space hf
    exact_mod_cast ((Nat.cast_le (α := ℝ≥0∞)).2 h2).trans (h1.trans hSo)
  refine ⟨Dist.valid_map _ hcallee.valid, fun P => ?_, ?_, ?_, ?_⟩
  · have := hcallee.prob_eq fun b => P (proj (ρ b))
    rw [show (dg.map fun b => proj (ρ b)).prob P = dg.prob fun b => P (proj (ρ b)) by
        simp [Dist.prob, Function.comp_def], ← this]
    congr 1
    ext ω
    simp only [hrun ω, Set.mem_ofPred_eq, hρ]
    cases execRun procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 <;> simp
  · have := hcallee.halts_ae
    convert this using 2
    ext ω
    exact hT ω
  · have hpt : ∀ ω, (outTime procs ω (.call p args arrArgs rets arrRets) fr 0 : ℝ≥0∞) ≤
          ((fr.size + 1 + (calleeFrame fr args arrArgs).size + Fo : ℕ) : ℝ≥0∞) +
            (outTime procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 :
              ℝ≥0∞) := by
      intro ω
      simp only [outTime, hrun ω]
      cases hh : execRun procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 with
      | none => simp
      | some o =>
        have hs := (hsz ω o hh).1
        simp only [Option.map_some, ENat.toENNReal_coe]
        rw [← Nat.cast_add]
        exact_mod_cast (by omega : fr.size + 1 + (calleeFrame fr args arrArgs).size + o.fr.size +
          o.time ≤ fr.size + 1 + (calleeFrame fr args arrArgs).size + Fo + o.time)
    calc ∫⁻ ω, (outTime procs ω (.call p args arrArgs rets arrRets) fr 0 : ℝ≥0∞)
          ∂coinMeasure
        ≤ ∫⁻ ω, (((fr.size + 1 + (calleeFrame fr args arrArgs).size + Fo : ℕ) :
            ℝ≥0∞) + (outTime procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 :
              ℝ≥0∞)) ∂coinMeasure := lintegral_mono hpt
      _ = ((fr.size + 1 + (calleeFrame fr args arrArgs).size + Fo : ℕ) : ℝ≥0∞) +
          ∫⁻ ω, (outTime procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 :
            ℝ≥0∞) ∂coinMeasure := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by
        push_cast
        calc _ ≤ ((fr.size : ℝ≥0∞) + 1 + (calleeFrame fr args arrArgs).size + Fo) + Tc :=
              add_le_add le_rfl hcallee.time_le
          _ = _ := rfl
  · refine iSup_le fun ω => ?_
    simp only [outSpace, hrun ω]
    cases hh : execRun procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 with
    | none =>
      have h1 : (outSpace procs ω (procs.getD p .skip) (calleeFrame fr args arrArgs) 0 :
          ℝ≥0∞) ≤ Sc := (le_iSup (fun ω => (outSpace procs ω (procs.getD p .skip)
            (calleeFrame fr args arrArgs) 0 : ℝ≥0∞)) ω).trans hcallee.space_le
      simp only [outSpace, hh] at h1
      simp only [Option.map_none, ENat.toENNReal_top]
      have : Sc = ⊤ := top_le_iff.1 (by simpa using h1)
      rw [this]; simp
    | some o =>
      have h1 := (hsz ω o hh).2
      have h2 : (retFrame fr o.fr rets arrRets).size ≤ Fr := by
        obtain ⟨w, hw⟩ := hcallee.supp_of_run hh
        rw [hρ]
        exact hFr _ hw
      simp only [Option.map_some, ENat.toENNReal_coe]
      rw [natCast_max]
      refine max_le_max ?_ (Nat.cast_le.2 h2)
      push_cast
      exact add_le_add le_rfl h1

/-- A program that outputs `out` on every coin sequence, within time `T` and space `S`
(the form `Prog.DetFr` of the leaf specifications), realizes the point mass at `out`. -/
theorem lawSpec_of_runFr_det (q : Prog) (fr : Frame) (out : List ℤ) {T S : ℝ≥0∞}
    (h : ∀ ω, ∃ r, q.runFr fr ω = some r ∧ r.out = out ∧ (r.time : ℝ≥0∞) ≤ T ∧
      (r.space : ℝ≥0∞) ≤ S) :
    LawSpec q.procs (q.procs.getD q.main .skip) fr (fun o => o.fr.getAr 0) (Dist.pure out)
      T S := by
  classical
  generalize hm : q.procs.getD q.main .skip = m
  have key : ∀ ω, ∃ o, execRun q.procs ω m fr 0 = some o ∧
      o.fr.getAr 0 = out ∧ (o.time : ℝ≥0∞) ≤ T ∧ (o.space : ℝ≥0∞) ≤ S := by
    intro ω
    obtain ⟨r, hr, ho, ht, hs⟩ := h ω
    rw [runFr_eq_map_execRun, hm] at hr
    cases hx : execRun q.procs ω m fr 0 with
    | none => rw [hx] at hr; simp at hr
    | some o =>
      rw [hx] at hr
      simp only [Option.map_some, Option.some.injEq] at hr
      subst hr
      exact ⟨o, rfl, ho, ht, hs⟩
  refine ⟨Dist.valid_pure _, fun P => ?_, ?_, ?_, ?_⟩
  · by_cases hP : P out
    · have : {ω : ℕ → Bool | ∃ o, execRun q.procs ω m fr 0 = some o ∧
          P (o.fr.getAr 0)} = Set.univ := by
        ext ω
        obtain ⟨o, ho, h1, -⟩ := key ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨o, ho, h1 ▸ hP⟩
      rw [this, measure_univ]
      simp [Dist.prob, Dist.expect, Dist.pure, hP]
    · have : {ω : ℕ → Bool | ∃ o, execRun q.procs ω m fr 0 = some o ∧
          P (o.fr.getAr 0)} = ∅ := by
        ext ω
        obtain ⟨o, ho, h1, -⟩ := key ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨o', ho', hP'⟩
        rw [ho] at ho'
        obtain rfl := Option.some.inj ho'
        exact hP (h1 ▸ hP')
      rw [this, measure_empty]
      simp [Dist.prob, Dist.expect, Dist.pure, hP]
  · have : {ω : ℕ → Bool | outTime q.procs ω m fr 0 = ⊤} = ∅ := by
      ext ω
      obtain ⟨o, ho, -⟩ := key ω
      simp only [outTime, ho, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact ENat.natCast_ne_top _
    rw [this, measure_empty]
  · calc ∫⁻ ω, (outTime q.procs ω m fr 0 : ℝ≥0∞) ∂coinMeasure
        ≤ ∫⁻ _, T ∂coinMeasure := by
          refine lintegral_mono fun ω => ?_
          obtain ⟨o, ho, -, ht, -⟩ := key ω
          simp only [outTime, ho, ENat.toENNReal_coe]
          exact ht
      _ = T := by rw [lintegral_const, measure_univ, mul_one]
  · refine iSup_le fun ω => ?_
    obtain ⟨o, ho, -, -, hs⟩ := key ω
    simp only [outSpace, ho, ENat.toENNReal_coe]
    exact hs

/-- The converse of `probFr_eq_of_lawSpec`, `expTimeFr_le_of_lawSpec`,
`worstSpaceFr_le_of_lawSpec`: a program that halts on every coin sequence, whose output
probabilities are those of a valid `Dist` `d` and whose expected time and worst-case space are
bounded, realizes `d` (the form in which the sampler leaves are specified). -/
theorem lawSpec_of_probFr (q : Prog) (fr : Frame) {d : Dist (List ℤ)} {T S : ℝ≥0∞}
    (hv : d.Valid) (hh : ∀ ω, q.HaltsFr fr ω)
    (hp : ∀ A : Set (List ℤ), q.probFr fr A = ENNReal.ofReal (d.prob (· ∈ A)))
    (ht : q.expTimeFr fr ≤ T) (hs : (q.worstSpaceFr fr : ℝ≥0∞) ≤ S) :
    LawSpec q.procs (q.procs.getD q.main .skip) fr (fun o => o.fr.getAr 0) d T S := by
  classical
  generalize hm : q.procs.getD q.main .skip = m
  have hr : ∀ ω, q.runFr fr ω = (execRun q.procs ω m fr 0).map
      fun o => ⟨o.fr.getAr 0, o.time, o.space⟩ := fun ω => by
    rw [runFr_eq_map_execRun, hm]
  have hsome : ∀ ω, ∃ o, execRun q.procs ω m fr 0 = some o := fun ω => by
    have h1 : (q.runFr fr ω).isSome := by
      unfold Prog.runFr
      rw [dite_eq_left (hh ω)]
      exact Nat.find_spec (hh ω)
    rw [hr ω] at h1
    cases hx : execRun q.procs ω m fr 0 with
    | none => rw [hx] at h1; simp at h1
    | some o => exact ⟨o, rfl⟩
  refine ⟨hv, fun P => ?_, ?_, ?_, ?_⟩
  · have := hp {a | P a}
    unfold Prog.probFr at this
    have hset : {ω | ∃ r, q.runFr fr ω = some r ∧ r.out ∈ {a | P a}} =
        {ω | ∃ o, execRun q.procs ω m fr 0 = some o ∧ P (o.fr.getAr 0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hr ω]
      cases execRun q.procs ω m fr 0 <;> simp
    rw [hset] at this
    exact this
  · have : {ω : ℕ → Bool | outTime q.procs ω m fr 0 = ⊤} = ∅ := by
      ext ω
      obtain ⟨o, ho⟩ := hsome ω
      simp only [outTime, ho, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact ENat.natCast_ne_top _
    rw [this, measure_empty]
  · refine le_trans (le_of_eq ?_) ht
    unfold Prog.expTimeFr
    congr 1
    funext ω
    simp only [Prog.timeFr, hr ω, outTime]
    cases execRun q.procs ω m fr 0 <;> simp
  · refine le_trans (iSup_le fun ω => ?_) hs
    unfold Prog.worstSpaceFr
    rw [ENat.toENNReal_iSup]
    refine le_iSup_of_le ω ?_
    simp only [Prog.spaceFr, hr ω, outSpace]
    cases execRun q.procs ω m fr 0 <;> simp

end IntegerFactorization.Model
