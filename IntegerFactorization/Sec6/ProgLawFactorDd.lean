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

end dd

end IntegerFactorization
