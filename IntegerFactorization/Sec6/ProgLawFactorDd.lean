import IntegerFactorization.Sec6.ProgLawPost
import IntegerFactorization.Sec6.ProgLawSingle
import IntegerFactorization.Sec6.ProgLawArith
import IntegerFactorization.Sec6.DescentLawLeafCall

/-!
# The divisor search of one worklist step of `Factor(N)` (program-semantics work, Sec. 6)

For an odd composite `m` (`n₂` of the step): trial division if `m ≤ N_alg`, otherwise `params`,
trial division up to `min(B, m − 2)`, then `SingleSplit(m)` (verified, with trial-division
fallback). On every outcome `dd` is a proper divisor of `m`.
-/

namespace IntegerFactorization

open Model IntegerFactorization.Phase
open scoped ENNReal

attribute [local simp] FP.RF.N FP.RF.n1 FP.RF.n2 FP.RF.k2 FP.RF.isP FP.RF.dd FP.RF.B FP.RF.hi
  FP.RF.i FP.RF.lo FP.RF.step FP.RF.q2 FP.RF.W FP.RF.O FP.RF.tmp FP.RF.prm

/-- Hypotheses on the frame entering the divisor search (`dd = 0`, `lo = 3`, `step = 2`). -/
structure DdPre (N m k : ℕ) (Wr On : List ℕ) (g : Frame) : Prop where
  h0 : g.getSc 0 = (N : ℤ)
  h1 : g.getAr 1 = Wr.map (Nat.cast : ℕ → ℤ)
  h2 : g.getAr 2 = On.map (Nat.cast : ℕ → ℤ)
  n2 : g.getSc 2 = (m : ℤ)
  k2 : g.getSc 3 = (k : ℤ)
  lo : g.getSc 14 = 3
  step : g.getSc 15 = 2

/-- After the search: `dd` is a proper divisor of `m`, the rest of the state is unchanged. -/
def DdPost (N m k : ℕ) (Wr On : List ℕ) (f : Frame) : Prop :=
  f.getSc 0 = (N : ℤ) ∧ f.getAr 1 = Wr.map (Nat.cast : ℕ → ℤ) ∧
    f.getAr 2 = On.map (Nat.cast : ℕ → ℤ) ∧ f.getSc 2 = (m : ℤ) ∧ f.getSc 3 = (k : ℤ) ∧
    ∃ d : ℕ, f.getSc 5 = (d : ℤ) ∧ Proper m d

theorem ddTmp_cons {procs : List Stmt} {f : Frame} {t : ℤ} {r : List ℤ}
    (h : f.getAr FP.RF.tmp = t :: r) :
    LawP procs (FP.when (.lt (FP.C 0) (.len FP.RF.tmp))
      (.assign FP.RF.dd (FP.ix FP.RF.tmp (FP.C 0)))) f (fun b => b = f.setSc FP.RF.dd t) := by
  unfold FP.when
  refine lawP_when_pos (by simp [evalE, h]) (lawP_assign ?_)
  simp [evalE, h]

theorem ddTmp_nil {procs : List Stmt} {f : Frame} (h : f.getAr FP.RF.tmp = []) :
    LawP procs (FP.when (.lt (FP.C 0) (.len FP.RF.tmp))
      (.assign FP.RF.dd (FP.ix FP.RF.tmp (FP.C 0)))) f (fun b => b = f) := by
  unfold FP.when
  exact lawP_when_neg (by simp [evalE, h]) rfl

section dd
variable (pp : ParamProgs)

/-- `m ≤ N_alg`: trial division up to `m`. -/
theorem dd_small (N m k : ℕ) (Wr On : List ℕ) (hodd : Odd m) (hnp : ¬ m.Prime) (hm2 : 2 ≤ m)
    (g : Frame) (hg : DdPre N m k Wr On g) :
    LawP (factorProgram pp).prog.procs
      (FP.seqs [.assign FP.RF.hi (FP.V FP.RF.n2),
        FP.callA FP.Idx.trialDiv [FP.RF.n2, FP.RF.lo, FP.RF.hi, FP.RF.step] FP.RF.tmp,
        FP.when (.lt (FP.C 0) (.len FP.RF.tmp))
          (.assign FP.RF.dd (FP.ix FP.RF.tmp (FP.C 0)))]) g
      (DdPost N m k Wr On) := by
  obtain ⟨h0, h1, h2, hn2, hk2, hlo, hstep⟩ := hg
  simp only [FP.seqs]
  refine lawP_assign_seq ?_
  refine lawP_seq (lawP_of_pure (P := fun a => a = _)
    (lawEx_trialDivP pp _ FP.RF.n2 FP.RF.lo FP.RF.hi FP.RF.step FP.RF.tmp
      (by simp [hstep])) rfl) ?_
  rintro _ rfl
  obtain ⟨t, ht1, ht2⟩ := (td_proper m hodd hnp hm2 (m : ℤ)).2 (by omega)
  refine (ddTmp_cons (t := (t : ℤ)) (r := []) (by simp [evalE, hn2, hlo, hstep, ht1])).mono ?_
  rintro _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, t, ?_, ht2⟩ <;> simp [h0, h1, h2, hn2, hk2]

/-- The fallback after a failed `SingleSplit`: trial division up to `m`. -/
theorem dd_fallback (N m k : ℕ) (Wr On : List ℕ) (hodd : Odd m) (hnp : ¬ m.Prime) (hm2 : 2 ≤ m)
    (g : Frame) (hg : DdPre N m k Wr On g) :
    LawP (factorProgram pp).prog.procs
      (FP.seqs [.assign FP.RF.hi (FP.V FP.RF.n2),
        FP.callA FP.Idx.trialDiv [FP.RF.n2, FP.RF.lo, FP.RF.hi, FP.RF.step] FP.RF.tmp,
        .assign FP.RF.dd (FP.ix FP.RF.tmp (FP.C 0))]) g
      (DdPost N m k Wr On) := by
  obtain ⟨h0, h1, h2, hn2, hk2, hlo, hstep⟩ := hg
  simp only [FP.seqs]
  refine lawP_assign_seq ?_
  refine lawP_seq (lawP_of_pure (P := fun a => a = _)
    (lawEx_trialDivP pp _ FP.RF.n2 FP.RF.lo FP.RF.hi FP.RF.step FP.RF.tmp
      (by simp [hstep])) rfl) ?_
  rintro _ rfl
  obtain ⟨t, ht1, ht2⟩ := (td_proper m hodd hnp hm2 (m : ℤ)).2 (by omega)
  refine lawP_assign ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, t, ?_, ht2⟩ <;>
    simp [evalE, hn2, hlo, hstep, ht1, h0, h1, h2, hk2]

/-- The `SingleSplit` call (`dd = 0` on entry), verified, with trial-division fallback. -/
theorem dd_ss (N m k : ℕ) (Wr On : List ℕ) (hodd : Odd m) (hnp : ¬ m.Prime) (hm2 : 2 ≤ m)
    (hSS : SingleSplitAt pp m) (g : Frame) (hg : DdPre N m k Wr On g) (hdd : g.getSc 5 = 0) :
    LawP (factorProgram pp).prog.procs
      (FP.seqs [FP.callA FP.Idx.singleSplit [FP.RF.n2] FP.RF.tmp,
        FP.when (.lt (FP.C 0) (.len FP.RF.tmp))
          (.assign FP.RF.dd (FP.ix FP.RF.tmp (FP.C 0))),
        FP.when (FP.notE (FP.andE (FP.btw (FP.C 1) (FP.V FP.RF.dd) (FP.V FP.RF.n2))
            (.eq (.mod (FP.V FP.RF.n2) (FP.V FP.RF.dd)) (FP.C 0))))
          (FP.seqs [.assign FP.RF.hi (FP.V FP.RF.n2),
            FP.callA FP.Idx.trialDiv [FP.RF.n2, FP.RF.lo, FP.RF.hi, FP.RF.step] FP.RF.tmp,
            .assign FP.RF.dd (FP.ix FP.RF.tmp (FP.C 0))])]) g
      (DdPost N m k Wr On) := by
  have hg0 := hg
  obtain ⟨h0, h1, h2, hn2, hk2, hlo, hstep⟩ := hg
  obtain ⟨dl, T, S, hS, hlaw, -⟩ := hSS
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hS.ne
  have hcf : calleeFrame g [FP.RF.n2] [] = ⟨[(m : ℤ)], []⟩ := by
    simp only [calleeFrame, List.map_cons, List.map_nil, FP.RF.n2, hn2]
  have hLE : LawEx (factorProgram pp).prog.procs
      (((factorProgram pp).prog.procs).getD FP.Idx.singleSplit .skip)
      (calleeFrame g [FP.RF.n2] []) (fun o => o.fr.getAr 0) dl := by
    rw [hcf]
    exact ⟨T, n, hlaw.mono le_rfl hn.le⟩
  simp only [FP.seqs]
  refine lawP_seq (lawP_call_ret (o := FP.RF.tmp) hLE) ?_
  rintro f' ⟨l, hl, rfl⟩
  have hg' : DdPre N m k Wr On (g.setAr FP.RF.tmp l) := ⟨by simpa using h0, by simpa using h1,
    by simpa using h2, by simpa using hn2, by simpa using hk2, by simpa using hlo,
    by simpa using hstep⟩
  cases l with
  | nil =>
    refine lawP_seq (ddTmp_nil (by simp)) ?_
    rintro _ rfl
    unfold FP.when
    refine lawP_when_pos (by simp [evalE, FP.notE, FP.andE, FP.btw, hdd]) ?_
    exact dd_fallback pp N m k Wr On hodd hnp hm2 _ hg'
  | cons g0 rest =>
    refine lawP_seq (ddTmp_cons (t := g0) (r := rest) (by simp)) ?_
    rintro _ rfl
    unfold FP.when
    by_cases hch : 1 < g0 ∧ g0 < (m : ℤ) ∧ (m : ℤ) % g0 = 0
    · obtain ⟨d, hd, hP⟩ := ss_check (N := m) hch
      obtain ⟨c1, c2, c3⟩ := hch
      refine lawP_when_neg (by simp [evalE, FP.notE, FP.andE, FP.btw, hn2, c1, c2, c3]) ?_
      refine ⟨?_, ?_, ?_, ?_, ?_, d, ?_, hP⟩ <;> simp [h0, h1, h2, hn2, hk2, hd]
    · refine lawP_when_pos ?_ (dd_fallback pp N m k Wr On hodd hnp hm2 _ ?_)
      · simp [evalE, FP.notE, FP.andE, FP.btw, hn2]
        intro hd hlt
        by_contra h
        exact hch ⟨by omega, hlt, Int.emod_eq_zero_of_dvd hd⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h0, h1, h2, hn2, hk2, hlo, hstep]

/-- `m > N_alg`: `params`, trial division up to `min(B, m − 2)`, then `SingleSplit`. -/
theorem dd_large (K : ℝ) (hpp : pp.Good K) (N m k : ℕ) (Wr On : List ℕ) (hodd : Odd m)
    (hnp : ¬ m.Prime) (hm2 : 2 ≤ m) (hmN : Nalg < m) (hSS : SingleSplitAt pp m)
    (g : Frame) (hg : DdPre N m k Wr On g) (hdd : g.getSc 5 = 0) :
    LawP (factorProgram pp).prog.procs
      (FP.seqs [FP.callA (FP.entries pp (FP.stdLib pp)).params [FP.RF.n2] FP.RF.prm,
        .assign FP.RF.B (FP.ix FP.RF.prm (FP.C FP.PW.B)),
        .assign FP.RF.hi (.sub (FP.V FP.RF.n2) (FP.C 2)),
        FP.when (.lt (FP.V FP.RF.B) (FP.V FP.RF.hi)) (.assign FP.RF.hi (FP.V FP.RF.B)),
        FP.callA FP.Idx.trialDiv [FP.RF.n2, FP.RF.lo, FP.RF.hi, FP.RF.step] FP.RF.tmp,
        FP.when (.lt (FP.C 0) (.len FP.RF.tmp))
          (.assign FP.RF.dd (FP.ix FP.RF.tmp (FP.C 0))),
        FP.when (.eq (FP.V FP.RF.dd) (FP.C 0)) (FP.seqs [
          FP.callA FP.Idx.singleSplit [FP.RF.n2] FP.RF.tmp,
          FP.when (.lt (FP.C 0) (.len FP.RF.tmp))
            (.assign FP.RF.dd (FP.ix FP.RF.tmp (FP.C 0))),
          FP.when (FP.notE (FP.andE (FP.btw (FP.C 1) (FP.V FP.RF.dd) (FP.V FP.RF.n2))
              (.eq (.mod (FP.V FP.RF.n2) (FP.V FP.RF.dd)) (FP.C 0))))
            (FP.seqs [.assign FP.RF.hi (FP.V FP.RF.n2),
              FP.callA FP.Idx.trialDiv [FP.RF.n2, FP.RF.lo, FP.RF.hi, FP.RF.step] FP.RF.tmp,
              .assign FP.RF.dd (FP.ix FP.RF.tmp (FP.C 0))])])]) g
      (DdPost N m k Wr On) := by
  classical
  have hg0 := hg
  obtain ⟨h0, h1, h2, hn2, hk2, hlo, hstep⟩ := hg
  obtain ⟨hh, hspec⟩ := Classical.choose_spec (params_spec pp)
  obtain ⟨K', hK'⟩ := hspec K hpp
  have hcf : calleeFrame g [FP.RF.n2] [] = ⟨[(m : ℤ)], []⟩ := by
    simp only [calleeFrame, List.map_cons, List.map_nil, FP.RF.n2, hn2]
  simp only [FP.seqs]
  refine lawP_seq (lawP_of_pure (P := fun a => a = _)
    (lawEx_leafDet pp 1 (by simp [FP.FactorLib.progs]) (args := [FP.RF.n2]) (arrArgs := [])
      (o := FP.RF.prm) (out := FP.paramWord (pp.toParams m)) (T0 := Real.logb 2 m ^ K')
      (S0 := Real.logb 2 m ^ K') (by rw [hcf]; exact hK' m hmN)) rfl) ?_
  rintro _ rfl
  refine lawP_assign_seq ?_
  obtain ⟨Bv, hBv⟩ : ∃ Bv : ℤ, evalE (g.setAr FP.RF.prm (FP.paramWord (pp.toParams m)))
      (FP.ix FP.RF.prm (FP.C FP.PW.B)) = Bv := ⟨_, rfl⟩
  rw [hBv]
  refine lawP_assign_seq ?_
  refine lawP_seq (P1 := fun b => DdPre N m k Wr On b ∧ b.getSc 5 = 0) ?_ ?_
  · unfold FP.when
    by_cases hB : Bv < (m : ℤ) - 2
    · refine lawP_when_pos (by simp [evalE, hn2, hB]) (lawP_assign ?_)
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [h0, h1, h2, hn2, hk2, hlo, hstep, hdd]
    · refine lawP_when_neg (by simp [evalE, hn2, hB]) ?_
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [h0, h1, h2, hn2, hk2, hlo, hstep, hdd]
  · rintro G ⟨hG, hG5⟩
    have hG' := hG
    obtain ⟨g0, g1, g2, gn2, gk2, glo, gstep⟩ := hG
    refine lawP_seq (lawP_of_pure (P := fun a => a = _)
      (lawEx_trialDivP pp G FP.RF.n2 FP.RF.lo FP.RF.hi FP.RF.step FP.RF.tmp
        (by simp [gstep])) rfl) ?_
    rintro _ rfl
    rcases (td_proper m hodd hnp hm2 (G.getSc 7)).1 with hnil | ⟨t, ht, hP⟩
    · refine lawP_seq (ddTmp_nil (by simp [gn2, glo, gstep, hnil])) ?_
      rintro _ rfl
      unfold FP.when
      refine lawP_when_pos (by simp [evalE, hG5]) ?_
      refine dd_ss pp N m k Wr On hodd hnp hm2 hSS _ ?_ (by simp [hG5])
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [g0, g1, g2, gn2, gk2, glo, gstep]
    · refine lawP_seq (ddTmp_cons (t := (t : ℤ)) (r := []) (by simp [gn2, glo, gstep, ht])) ?_
      rintro _ rfl
      unfold FP.when
      refine lawP_when_neg (by simp [evalE]; have := hP.1; omega) ?_
      refine ⟨?_, ?_, ?_, ?_, ?_, t, ?_, hP⟩ <;> simp [g0, g1, g2, gn2, gk2]

/-- The whole divisor search (the `ite` on `m ≤ N_alg` of `factorStepS`). -/
theorem dd_search (K : ℝ) (hpp : pp.Good K) (N m k : ℕ) (Wr On : List ℕ) (hodd : Odd m)
    (hnp : ¬ m.Prime) (hm2 : 2 ≤ m) (hSS : Nalg < m → SingleSplitAt pp m)
    (g : Frame) (hg : DdPre N m k Wr On g) (hdd : g.getSc 5 = 0) :
    LawP (factorProgram pp).prog.procs
      (.ite (FP.le (FP.V FP.RF.n2) (FP.C (Nalg : ℤ)))
        (FP.seqs [.assign FP.RF.hi (FP.V FP.RF.n2),
          FP.callA FP.Idx.trialDiv [FP.RF.n2, FP.RF.lo, FP.RF.hi, FP.RF.step] FP.RF.tmp,
          FP.when (.lt (FP.C 0) (.len FP.RF.tmp))
            (.assign FP.RF.dd (FP.ix FP.RF.tmp (FP.C 0)))])
        (FP.seqs [FP.callA (FP.entries pp (FP.stdLib pp)).params [FP.RF.n2] FP.RF.prm,
          .assign FP.RF.B (FP.ix FP.RF.prm (FP.C FP.PW.B)),
          .assign FP.RF.hi (.sub (FP.V FP.RF.n2) (FP.C 2)),
          FP.when (.lt (FP.V FP.RF.B) (FP.V FP.RF.hi)) (.assign FP.RF.hi (FP.V FP.RF.B)),
          FP.callA FP.Idx.trialDiv [FP.RF.n2, FP.RF.lo, FP.RF.hi, FP.RF.step] FP.RF.tmp,
          FP.when (.lt (FP.C 0) (.len FP.RF.tmp))
            (.assign FP.RF.dd (FP.ix FP.RF.tmp (FP.C 0))),
          FP.when (.eq (FP.V FP.RF.dd) (FP.C 0)) (FP.seqs [
            FP.callA FP.Idx.singleSplit [FP.RF.n2] FP.RF.tmp,
            FP.when (.lt (FP.C 0) (.len FP.RF.tmp))
              (.assign FP.RF.dd (FP.ix FP.RF.tmp (FP.C 0))),
            FP.when (FP.notE (FP.andE (FP.btw (FP.C 1) (FP.V FP.RF.dd) (FP.V FP.RF.n2))
                (.eq (.mod (FP.V FP.RF.n2) (FP.V FP.RF.dd)) (FP.C 0))))
              (FP.seqs [.assign FP.RF.hi (FP.V FP.RF.n2),
                FP.callA FP.Idx.trialDiv [FP.RF.n2, FP.RF.lo, FP.RF.hi, FP.RF.step] FP.RF.tmp,
                .assign FP.RF.dd (FP.ix FP.RF.tmp (FP.C 0))])])])) g
      (DdPost N m k Wr On) := by
  have hn2 := hg.n2
  refine lawP_ite ?_
  by_cases hle : m ≤ Nalg
  · have hc : evalE g (FP.le (FP.V FP.RF.n2) (FP.C (Nalg : ℤ))) ≠ 0 := by
      have : ¬ ((Nalg : ℤ) < (m : ℤ)) := by omega
      simp only [evalE, FP.le, FP.V, FP.C, FP.RF.n2, hn2]
      rw [ite_eq_right this]
      simp
    rw [ite_eq_left hc]
    exact dd_small pp N m k Wr On hodd hnp hm2 g hg
  · have hc : ¬ evalE g (FP.le (FP.V FP.RF.n2) (FP.C (Nalg : ℤ))) ≠ 0 := by
      have : (Nalg : ℤ) < (m : ℤ) := by omega
      simp only [evalE, FP.le, FP.V, FP.C, FP.RF.n2, hn2]
      rw [ite_eq_left this]
      simp
    rw [ite_eq_right hc]
    exact dd_large pp K hpp N m k Wr On hodd hnp hm2 (by omega) (hSS (by omega)) g hg hdd

end dd

end IntegerFactorization
