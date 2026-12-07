module

public import IntegerFactorization.Sec6.NodeTimeoutC

@[expose] public section

/-!
# The timeout of the capped root step (Lemma 4.6(2), PDF p. 40)

The proof of Lemma 4.6(2) (PDF p. 40): "Exhausting `T_try(q)` trials or hitting any internal
proposal/coin cap has probability at most `e^{−4(ln N)²}`", at the root (Definition 4.5(1),
PDF p. 38, `T_try,0 = T_try(q₀, 2.75)`).

`rootOutC_fail_le`: on a locally good root with `μ_root ≥ L_N(1/3, 2.80)`, the capped
trial loop of the root step returns `FAIL` with probability `≤ e^{−4(ln N)²}`, as for a node
(`Sec6/NodeTimeoutC.lean`): the exhausted trials take `e^{−4(ln N)²}/2` (`timeout_half`,
with the exact trial's skip bound `rootTrial_prob_skip_le` and `Pr_C[skip] ≤ Pr[skip]`), the caps
the other `e^{−4(ln N)²}/2` (`capTerm_le`).
-/

namespace IntegerFactorization

open Real MeasureTheory
open scoped ENNReal

/-- **Timeout of the capped root step** (PDF p. 40; see the module docstring). -/
theorem rootOutC_fail_le : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁, ∀ c ∈ C.Bt, ∀ c' ∈ C.Bt,
      (DescCtx.mk C c c').LocGoodRoot q₀ → L13 P.N 2.80 ≤ C.μroot q₀ →
      ∀ (prim : Primitives) [StatedStepCosts prim.C]
        (fac : ℕ → Comp (List (ℕ × ℕ))), FacSpec fac P.N →
        (∀ m, (fac m).Ok) →
        ((DescCtx.mk C c c').rootOutC prim fac q₀).outProb (· = .fail) ≤
          ENNReal.ofReal (exp (-4 * log P.N ^ 2)) := by
  classical
  have hLN : EvParams fun P => LargeN P.N := Params.evLargeN
  obtain ⟨C362, h362⟩ := lemma_3_6_2.1
  refine (((rootTrial_prob_skip_le).and hLN).and h362).mono fun P hP ⟨⟨hsk, hL⟩, h36⟩ => ?_
  intro C hCP hC q₀ hq c hc c' hc' hLG hμ prim _ fac hfac hfacOk
  obtain ⟨hne, hKpos, -, hs⟩ := hsk C hCP hC q₀ hq c hc c' hc' hLG hμ
  subst hCP
  set X := DescCtx.mk C c c' with hX
  obtain ⟨hqr, hrg⟩ := Finset.mem_filter.1 hq
  obtain ⟨hqI, hqp, hqd⟩ := Finset.mem_filter.1 hqr
  have hqI' := Finset.mem_Ioc.1 hqI
  have hq1 : C.P.Q0 < 2 * q₀ := by omega
  have hq2 : q₀ ≤ C.P.Q0 := hqI'.2
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hq1 hq2
  have hg1 : ¬ q₀ ∣ X.C.g₁ := fun h => hqd (Dvd.dvd.mul_left h _)
  have hns : C.P.NonSkewed q₀ (Params.rrat C.g₀ C.g₁ q₀) := hrg.1
  have hy4 : (10 : ℝ) ^ 4 ≤ log (C.P.N : ℝ) := hL.logN
  have hT : 1 ≤ C.P.Tel := Params.one_le_Tel hP (by linarith)
  have hN : 1 < C.P.N := by
    by_contra h
    have h1 : (C.P.N : ℝ) ≤ 1 := by exact_mod_cast not_lt.1 h
    have : log (C.P.N : ℝ) ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) h1
    linarith
  have hsN : (C.P.sqrtHalf : ℤ) < C.N := by
    have : C.P.sqrtHalf < C.P.N :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sqrt_lt_self hN)
    exact_mod_cast this
  have hb := (lemma_3_6_2.2.1 q₀ (Params.rrat C.g₀ C.g₁ q₀) hqp.pos).1
  have htr := X.rootTrialC_trialLE (prim := prim) hP hL hfac hfacOk hT hsN hqp hg1 hb hne
  haveI : NeZero q₀ := ⟨hqp.ne_zero⟩
  have hrlt : Params.rrat C.g₀ C.g₁ q₀ < q₀ := by
    unfold Params.rrat; exact ZMod.val_lt _
  have hacc := (h36 q₀ _ hqp hBq hq2 hrlt hns).2.2.2 X prim rfl _ _ hb
  have hbox := X.boxDrawC_none_le prim hT _ _ hacc
  have hcap := capTerm_le hP hL hBq hq2 (κ := 2.75) (Or.inr rfl)
  have hTv := X.valid_rootTrial q₀
  have hsd0 := Dist.prob_nonneg hTv.1 (fun o => o = TrialStep.skip)
  have hhalf := timeout_half hP hL q₀ hBq hq2 (κ' := 2.75) (Or.inr rfl) (by norm_num)
    (by norm_num) (by norm_num) hKpos hsd0 hs
  unfold DescCtx.rootOutC
  refine (TrialLE.trialLoopC_fail_le htr.meas htr.fail_le _).trans ?_
  have e : ENNReal.ofReal (exp (-4 * log (C.P.N : ℝ) ^ 2)) =
      ENNReal.ofReal (exp (-4 * log (C.P.N : ℝ) ^ 2) / 2) +
        ENNReal.ofReal (exp (-4 * log (C.P.N : ℝ) ^ 2) / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  rw [e]
  refine add_le_add ((mul_le_mul' le_rfl (add_le_add hbox le_rfl)).trans hcap) ?_
  calc _ ≤ ENNReal.ofReal ((X.rootTrial q₀).prob
          (fun o => o = TrialStep.skip)) ^ C.P.Ttry q₀ 2.75 :=
        pow_le_pow_left₀ zero_le htr.skip_le _
    _ = ENNReal.ofReal ((X.rootTrial q₀).prob
          (fun o => o = TrialStep.skip) ^ C.P.Ttry q₀ 2.75) := (ENNReal.ofReal_pow hsd0 _).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hhalf

end IntegerFactorization
