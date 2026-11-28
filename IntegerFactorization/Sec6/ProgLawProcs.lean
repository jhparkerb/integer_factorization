import IntegerFactorization.Sec6.Machine
import IntegerFactorization.Sec6.DescentLawWhile
import IntegerFactorization.Sec6.DescentLawUtil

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

/-- The group-sort word of a multiset of integers: `[p₁, e₁, …, p_k, e_k]`, `p₁ < ⋯ < p_k` the
distinct entries, `eᵢ` their multiplicities. -/
noncomputable def groupWord (L : List ℤ) : List ℤ :=
  (L.toFinset.sort (· ≤ ·)).flatMap fun p => [p, (L.count p : ℤ)]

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

/-- **Procedure `trialDiv` (7).** From any caller frame with `lo ≥ 1`, `step ≥ 1` (so every trial
`t` is positive and the loop ends), the call `callA trialDiv [n, lo, hi, step] o` realizes the point
mass at the caller frame with array `o` set to `trialDivOut n lo hi step`. -/
theorem lawEx_trialDivP (pp : ParamProgs) (fr : Frame) (a b c d o : ℕ)
    (hlo : 1 ≤ fr.getSc b) (hstep : 1 ≤ fr.getSc d) :
    LawEx (factorProgram pp).prog.procs (FP.callA FP.Idx.trialDiv [a, b, c, d] o) fr
      (fun o' => o'.fr)
      (Dist.pure (fr.setAr o (trialDivOut (fr.getSc a) (fr.getSc b) (fr.getSc c)
        (fr.getSc d)))) := by
  sorry

/-- **Procedure `tdFactor` (8).** From any caller frame with `n ≥ 1`, `callA tdFactor [n] o`
realizes the point mass at the caller frame with array `o` set to the prime factors of `n` with
multiplicity, increasing (`Nat.primeFactorsList`). -/
theorem lawEx_tdFactorP (pp : ParamProgs) (fr : Frame) (a o : ℕ) (hn : 1 ≤ fr.getSc a) :
    LawEx (factorProgram pp).prog.procs (FP.callA FP.Idx.tdFactor [a] o) fr (fun o' => o'.fr)
      (Dist.pure (fr.setAr o
        ((Nat.primeFactorsList (fr.getSc a).toNat).map fun p => (p : ℤ)))) := by
  sorry

/-- **Procedure `sortGroup` (13).** The call `.call sortGroup [] [0, O] [] [0]` replaces array `0`
by the group-sort word of array `O`. -/
theorem lawEx_sortGroupP (pp : ParamProgs) (fr : Frame) (O : ℕ) :
    LawEx (factorProgram pp).prog.procs (.call FP.Idx.sortGroup [] [0, O] [] [0]) fr
      (fun o' => o'.fr) (Dist.pure (fr.setAr 0 (groupWord (fr.getAr O)))) := by
  sorry

end IntegerFactorization
