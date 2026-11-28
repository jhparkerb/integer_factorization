import IntegerFactorization.Sec6.ProgLawSingle
import IntegerFactorization.Sec6.ProgLawFinal
import IntegerFactorization.Sec6.ProgLawFactorLoop

/-!
# The `Factor` program law by strong induction on `N`

`Factor(N)` (`factorS`, Sec6/FactorProgramProcs.lean) never calls `Factor`:
it calls `SingleSplit(n)`
on odd composite `n ≤ N`, `n > N_alg`, and `SingleSplit(n)` needs the law of `Factor` only below `n`
(through the descent). So `factorP_lawSpec` is a strong induction on `N`:
`factorP_of_singleSplit` (the program reasoning on `factorS`, with the `SingleSplit` law at every
`n ≤ N` as a hypothesis) plus `singleSplitP_lawSpec_of`.
-/

namespace IntegerFactorization

open Model
open scoped ENNReal

/-- **`Factor(N)`, `2 ≤ N ≤ N_alg`.** `tdFactor` (complete trial division) fills `O` with the prime
factors in increasing order, `sortGroup` groups them into the factorization word, the check
`∏ pᵢ^{eᵢ} = N` and `primeTest` of each `pᵢ` pass, and the output is `facWord N`, deterministically.
(`lawEx_tdFactorP`, `lawEx_sortGroupP`, the check loop; `groupWord (primeFactorsList N) =
facWord N`.) -/
theorem factorP_small (pp : ParamProgs) (N : ℕ) (h2 : 2 ≤ N) (hN : N ≤ Nalg) :
    FactorLawAt pp N := by
  have hproj : FrameProj (fun o : Outcome => o.fr.getAr 0) := fun o o' h => by simp [h]
  refine factorLawAt_of_lawEx pp N _ (encodeOut_facWord N) ?_
  unfold FP.factorS
  simp only [FP.seqs]
  refine lawEx_clear_seq hproj (fr' := ⟨[(N : ℤ)], [[]]⟩) (by simp [Frame.setAr, setPad]) ?_
  refine lawEx_clear_seq hproj (fr' := ⟨[(N : ℤ)], [[], []]⟩)
    (by simp [Frame.setAr, setPad]) ?_
  refine lawEx_clear_seq hproj (fr' := ⟨[(N : ℤ)], [[], [], []]⟩)
    (by simp [Frame.setAr, setPad]) ?_
  have hle : evalE (⟨[(N : ℤ)], [[], [], []]⟩ : Frame)
      (FP.le (FP.V 0) (FP.C (Nalg : ℤ))) ≠ 0 := by
    have hlt : ¬ ((Nalg : ℤ) < (N : ℤ)) := Int.not_lt.2 (by exact_mod_cast hN)
    show (if (if (Nalg : ℤ) < (N : ℤ) then (1 : ℤ) else 0) = 0 then (1 : ℤ) else 0) ≠ 0
    rw [ite_eq_right hlt]
    simp
  have hT := lawEx_tdFactorP pp (⟨[(N : ℤ)], [[], [], []]⟩ : Frame) 0 2
    (by simp [Frame.getSc]; omega)
  simp only [Frame.getSc, List.getD_cons_zero, Int.toNat_natCast] at hT
  rw [pfZ_eq] at hT
  refine lawEx_seq_dl hproj
    (fr₁ := (⟨[(N : ℤ)], [[], [], []]⟩ : Frame).setAr 2 (pfZ N)) ?_ ?_
  · refine lawEx_ite frameProj_fr ?_
    rw [ite_eq_left hle]
    exact hT
  · exact lawEx_chkTail pp _ N h2 (by simp [Frame.getSc, Frame.setAr])
      (by simp [Frame.getAr, Frame.setAr, setPad])

/-- **`Factor(N)`, `N > N_alg`.** Strip `2^{v₂(N)}` into `O`; the worklist loop `factorStepS`
maintains (with `W`, `O` the arrays) `∏ W · ∏ O = N`, every `w ∈ W` odd, `w ≥ 2` and `w ∣ N`, `O`
consisting of primes; each step pops `n₁ = n₂^{k₂}` (`perfPow_spec`), moves a prime `n₂` to `O`
(`primeTest`), and otherwise finds `d* ∣ n₂`, `1 < d* < n₂`, by trial division (`n₂ ≤ N_alg`:
`lawEx_trialDivP`), or by trial division up to `min(B, n₂ − 2)` and then `SingleSplit(n₂)`
(hypothesis `hSS`, `n₂ ≤ N` odd composite `> N_alg`; the output is verified, with trial-division
fallback), pushing `k₂` copies of `d*` and `n₂/d*`. The variant `Σ_{w ∈ W} 3^{Ω(w)}` decreases
strictly, the reachable frames are finite, so `lawEx_while_fin` applies; the result frame is
determined up to the `SingleSplit` outputs, whose effect is only through `d*`, so the final multiset
`O` is `primeFactorsList N` on every outcome, and `sortGroup` yields `facWord N`. Space is finite
(`S < ⊤`) since the loop is a finite-state iteration of `LawEx` bodies. -/
theorem factorP_large (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) (N : ℕ) (hN : Nalg < N)
    (hSS : ∀ n, Nalg < n → n ≤ N → Odd n → ¬ n.Prime → SingleSplitAt pp n) :
    FactorLawAt pp N := by
  have hproj : FrameProj (fun o : Outcome => o.fr.getAr 0) := fun o o' h => by simp [h]
  have hN2 : 2 ≤ N := by
    have : 1 ≤ Nalg := Nat.one_le_two_pow
    omega
  refine factorLawAt_of_lawEx pp N _ (encodeOut_facWord N) ?_
  unfold FP.factorS
  simp only [FP.seqs]
  refine lawEx_clear_seq hproj (fr' := ⟨[(N : ℤ)], [[]]⟩) (by simp [Frame.setAr, setPad]) ?_
  refine lawEx_clear_seq hproj (fr' := ⟨[(N : ℤ)], [[], []]⟩)
    (by simp [Frame.setAr, setPad]) ?_
  refine lawEx_clear_seq hproj (fr' := ⟨[(N : ℤ)], [[], [], []]⟩)
    (by simp [Frame.setAr, setPad]) ?_
  have hle : ¬ evalE (⟨[(N : ℤ)], [[], [], []]⟩ : Frame)
      (FP.le (FP.V 0) (FP.C (Nalg : ℤ))) ≠ 0 := by
    have hlt : (Nalg : ℤ) < (N : ℤ) := by exact_mod_cast hN
    show ¬ (if (if (Nalg : ℤ) < (N : ℤ) then (1 : ℤ) else 0) = 0 then (1 : ℤ) else 0) ≠ 0
    rw [ite_eq_left hlt]
    simp
  refine lawEx_of_lawP_seq hproj
    (P := fun f => f.getSc 0 = (N : ℤ) ∧ (f.getAr 2).Perm (pfZ N)) ?_ ?_
  · refine lawP_ite ?_
    rw [ite_eq_right hle]
    refine wl_prefix pp N hN2 _ fun f hf => ?_
    exact (wl_loop pp K hpp N hN hSS f hf).mono fun b hb => wl_exit (by omega) hb.1 hb.2
  · intro a ha
    exact lawEx_chkTail pp a N hN2 ha.1 ha.2

/-- **`Factor(N)` from the `SingleSplit` law on `[N_alg + 1, N]`.** -/
theorem factorP_of_singleSplit (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) (N : ℕ) (h2 : 2 ≤ N)
    (hSS : ∀ n, Nalg < n → n ≤ N → Odd n → ¬ n.Prime → SingleSplitAt pp n) :
    FactorLawAt pp N := by
  by_cases hN : N ≤ Nalg
  · exact factorP_small pp N h2 hN
  · exact factorP_large pp K hpp N (not_le.1 hN) hSS

/-- **`Factor` program law**, by strong induction on `N`. -/
theorem factorP_lawSpec_aux (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∀ N : ℕ, 2 ≤ N → FactorLawAt pp N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro h2
    exact factorP_of_singleSplit pp K hpp N h2 fun n hn hnN hodd hnp =>
      singleSplitP_lawSpec_of pp K hpp n hn hodd hnp fun m hm hmn =>
        ih m (lt_of_lt_of_le hmn hnN) hm

end IntegerFactorization
