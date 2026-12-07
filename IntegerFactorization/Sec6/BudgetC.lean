module

public import IntegerFactorization.Sec6.FactorC
public import IntegerFactorization.Sec6.PhaseCostC
public import IntegerFactorization.Sec6.SpaceFinC
public import IntegerFactorization.Sec6.FactorCostC
public import IntegerFactorization.Sec6.WaldC
public import IntegerFactorization.Asymptotics
public import IntegerFactorization.Sec6.LapSamplerCost
public import IntegerFactorization.Sec6.CharCostL
public import IntegerFactorization.Asymp.LNotation

@[expose] public section

/-!
# Steps 2 and 4 of the proof of Theorem 1.1 over `Comp` (PDF pp. 46–49)

* `factorC_expTime_leL13`: "Strong-induction expected runtime bound
  `E_ω[T_M(N; ω)] ≤ L_N[1/3, 105]`" (PDF pp. 48–49);
* `factorC_worstSpace_leL13`: "Deterministic workspace bound `S_M(N) ≤ L_N[1/3, 40]`"
  (PDF pp. 46–47).

Step 4 follows the paper's argument (PDF pp. 48–49):
* `factorC_expTime_le_singleSplitC` (Step 4 ¶2, worklist):
  `L(19) + 2 log₂N · (C₀ + max E[T_SingleSplit(N₂)])`;
* `singleSplitC_expTime_le` (Step 4 ¶3, "× 2", Wald, Step 3): `L(1) + 6 · E[T_phase(N)]`;
* `phaseC_expTime_le` (Step 4 bullets): `L(55.1) + L(21.2) S₁ + L(23.3) S₂`,

with `S₁` a bound on `E[T(M)]` for `2 ≤ M ≤ √N/2` (the `2 M_cap ≤ L(21.15)` calls of Step 3(b))
and `S₂` for `2 ≤ M ≤ N^{1/10}` (the `2 r₀ M_cap · e^{(ln ln N)²} · T_try · (r + 3) ≤ L(23.3)`
calls in the descent trees). The non-recursive part `L(55.1)` is Steps 1–2 `L(37)`, Gaussian
elimination `L(55)`, Lemma 5.2 `L(38)`, `Y, Z, gcd` `L(19)`. The recurrence closes:
`55.3 < 105`, `21.4 + 105·2^{-1/3} < 105`, `23.5 + 105·10^{-1/3} < 105`.

All of these are proved (no `sorry`); `phaseC_expTime_le` and the space of one phase come from
`phaseC_tb` and `phaseC_sb` (Sec6/PhaseCostC.lean).
-/

namespace IntegerFactorization

open MeasureTheory Real Filter
open scoped ENNReal _root_.IntegerFactorization.Comp

variable {α : Type}

/-! ### Analytic helpers -/

theorem L13_le_L13 {x y c : ℝ} (hx1 : 1 ≤ x) (hx : exp 1 ≤ log x) (hxy : x ≤ y) (hc : 0 ≤ c) :
    L13 x c ≤ L13 y c := by
  have hy : exp 1 ≤ log y := le_trans hx (log_le_log (by linarith) hxy)
  unfold L13
  rw [← Lam_eq_Lambda13 hx, ← Lam_eq_Lambda13 hy]
  exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (Lam_mono hx1 hxy) hc)


/-! ### Closing the induction -/

/-- A finite-valued (for `N ≥ 2`) cost function satisfying a recurrence of the form
`strong_induction_closure_two_scales` is `L_N[1/3, c]`. -/
theorem LeL13_of_rec (T : ℕ → ℝ≥0∞) (hfin : ∀ N, 2 ≤ N → T N < ⊤) (c c₀ c₁ c₂ : ℝ)
    (hc₁ : 0 ≤ c₁) (h₀ : c₀ < c)
    (h₁ : c₁ + (2 : ℝ) ^ (-(1 : ℝ) / 3) * c < c)
    (h₂ : c₂ + (10 : ℝ) ^ (-(1 : ℝ) / 3) * c < c) (N₀ : ℕ)
    (hrec : ∀ N : ℕ, N₀ < N → ∀ S₁ S₂ : ℝ, 0 ≤ S₁ → 0 ≤ S₂ →
      (∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ sqrt N / 2 → T M ≤ ENNReal.ofReal S₁) →
      (∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) → T M ≤ ENNReal.ofReal S₂) →
      T N ≤ ENNReal.ofReal (exp (c₀ * Lam N) + exp (c₁ * Lam N) * S₁ + exp (c₂ * Lam N) * S₂)) :
    LeL13 T c := by
  have hofr : ∀ M, 2 ≤ M → T M = ENNReal.ofReal (T M).toReal := fun M hM =>
    (ENNReal.ofReal_toReal (hfin M hM).ne).symm
  obtain ⟨C, hC⟩ := strong_induction_closure_two_scales (fun N => (T N).toReal)
      (fun _ => ENNReal.toReal_nonneg)
    c c₀ c₁ c₂ hc₁ h₀ h₁ h₂ (max N₀ 1) (by
      intro N hN S₁ S₂ hS₁ hS₂ hb₁ hb₂
      have hN2 : 2 ≤ N := by omega
      have := hrec N (lt_of_le_of_lt (le_max_left _ _) hN) S₁ S₂ hS₁ hS₂
        (fun M hM hMs => (hofr M hM).trans_le (ENNReal.ofReal_le_ofReal (hb₁ M hM hMs)))
        (fun M hM hMs => (hofr M hM).trans_le (ENNReal.ofReal_le_ofReal (hb₂ M hM hMs)))
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) this)
  intro ε hε
  filter_upwards [polylog_le_L13 C 0 hε, eventually_exp_one_le_log,
    eventually_ge_atTop 2] with N hCN he hN2
  simp only [pow_zero, mul_one] at hCN
  rw [hofr N hN2]
  apply ENNReal.ofReal_le_ofReal
  calc (T N).toReal ≤ C * Fc c N := hC N (by omega)
    _ = C * exp (c * Lambda13 N) := by rw [Fc, Lam_eq_Lambda13 he]
    _ ≤ exp (ε * Lambda13 N) * exp (c * Lambda13 N) :=
        mul_le_mul_of_nonneg_right hCN (exp_pos _).le
    _ = exp ((c + ε) * Lambda13 N) := by rw [← exp_add]; ring_nf


/-! ### The inputs of `SingleSplit` -/

/-! ### Step 4 -/

/-- **Step 4 (one outer phase)** (PDF pp. 48–49): "Uniformly over all tuples
`(g₀, g₁, f₁, f₂)`, one outer phase of `SingleSplit(N)` has expected cost: Steps 1 and 2 …
`≤ L_N(1/3, 37)`; Step 3 (smooth-ratio calls): At most `M_cap ≤ L_N(1/3, 21.15)` iterations,
each calling `Factor` on at most two integers in `[2, ⌊½√N⌋]` …; Step 3 (descent trees): At most
`2 r₀ M_cap` calls to `DescentTree`, each visiting at most `exp((ln ln N)²)` nodes
(Lemma 4.6(1)), running at most `T_try ≤ L_N(1/3, 2.05)` trials per node, and calling `Factor`
on at most `r + 3 ≤ ln ln N` integers in `[2, N^{1/10}]` per trial …; Steps 4 and 5: Gaussian
elimination takes `O(R_tot³) ≤ L_N(1/3, 55)`, at most 14 invocations of Lemma 5.2 take
`≤ L_N(1/3, 38)`, and evaluating `Y, Z, gcd(Z − Y, N)` takes `≤ L_N(1/3, 19)`." -/
theorem phaseC_expTime_le (hC : ClassicalInputs) (prim : Primitives) [StatedStepCosts prim.C] :
    ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → SSIn N →
      ∀ fac : ℕ → Comp (List (ℕ × ℕ)), (∀ m, (fac m).Ok) →
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ sqrt N / 2 → (fac m).AllOut (· = facList m)) →
        ∀ S₁ S₂ : ℝ, 0 ≤ S₁ → 0 ≤ S₂ →
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ sqrt N / 2 → (fac m).expTime ≤ ENNReal.ofReal S₁) →
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) →
          (fac m).expTime ≤ ENNReal.ofReal S₂) →
        (PhaseC.phaseC prim (Params.ofN N) fac).expTime ≤
          ENNReal.ofReal (L13 N 55.1 + L13 N 21.2 * S₁ + L13 N 23.3 * S₂) := by
  obtain ⟨N₁, h⟩ := phaseC_tb hC prim
  refine ⟨N₁, fun N hN hSS fac hok hout S₁ S₂ hS₁ hS₂ h₁ h₂ => ?_⟩
  have hB := (h N hN hSS fac (ENNReal.ofReal S₁) (ENNReal.ofReal S₂) ⊤
    ⟨hok, hout, h₁, h₂, fun _ _ _ => le_top⟩).expTime_le
  refine hB.trans (le_of_eq ?_)
  have h1 : 0 ≤ L13 N 55.1 := (exp_pos _).le
  have h2 : 0 ≤ L13 N 21.2 := (exp_pos _).le
  have h3 : 0 ≤ L13 N 23.3 := (exp_pos _).le
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add h1 (by positivity),
    ENNReal.ofReal_mul h2, ENNReal.ofReal_mul h3]

/-- **Step 4 (`SingleSplit`)** (PDF p. 49): "Multiplying by 2 for step-for-step interleaving
with background trial division and by at most 3 expected outer phases (Wald's identity)"; the
parameters and `ParamsValid(N)` cost `(ln N)^{O(1)} ≤ L_N(1/3, 1)` (Lemma 2.8). -/
theorem singleSplitC_expTime_le (hC : ClassicalInputs) (prim : Primitives)
    [StatedStepCosts prim.C] :
    ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → SSIn N → ∀ M, N ≤ M →
      (prim.singleSplitC (prim.facBelow M) N).expTime ≤ ENNReal.ofReal (L13 N 1) +
        6 * (PhaseC.phaseC prim (Params.ofN N) (prim.facBelow M)).expTime := by
  obtain ⟨N₃, h3⟩ := phaseC_facBelow_one_third hC prim
  obtain ⟨N₄, hV⟩ := valid_and_Kch_add_one_le
  have hpl := polylog_le_L13 (2 ^ 69 * (prim.C : ℝ) * 2 ^ 8) 8 (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨N₅, h5⟩ := eventually_atTop.1 hpl
  refine ⟨max (max N₃ N₄) (max N₅ (Nalg + 1)), fun N hN hSS M hM => ?_⟩
  obtain ⟨hNalg, hodd, hnp, hpp, hB⟩ := hSS
  have hspec := Params.ofN_spec N hNalg
  have hvalid : (Params.ofN N).Valid := (hV (Params.ofN N) hspec (by
    show N₄ ≤ N; omega)).1
  set ph := PhaseC.phaseC prim (Params.ofN N) (prim.facBelow M)
  have hph : ph.Ok := PhaseC.ok_phaseC prim _ _ (prim.ok_facBelow M)
  -- the phase fails with probability `≤ 2/3`
  have hsucc := h3 N (by omega) hodd hnp hpp hB M hM
  have hF : ∫⁻ ω, phF ph ω ∂coinMeasure ≤ 1 - 1 / 3 := by
    classical
    set A := {ω | ∃ d, ph.out ω = some (some d)}
    have hA : MeasurableSet A :=
      (show CMeas ph from hph.1).measurableSet fun v => ∃ d, v.map (·.1) = some (some d)
    have hphF : phF ph = Aᶜ.indicator 1 := by
      funext ω
      by_cases h : ∃ d, ph.out ω = some (some d)
      · have hm : ω ∈ A := h
        simp only [phF, if_pos h, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hm)]
      · have hm : ω ∈ Aᶜ := h
        simp only [phF, if_neg h, Set.indicator_of_mem hm, Pi.one_apply]
    rw [hphF, lintegral_indicator_one hA.compl, prob_compl_eq_one_sub hA]
    have hle : ph.outProb (fun o => ∃ d, o = some d ∧ Phase.Proper N d) ≤ coinMeasure A := by
      refine measure_mono fun ω hω => ?_
      obtain ⟨v, hv, d, hd, -⟩ := hω
      exact ⟨d, hd ▸ hv⟩
    have : (1 / 3 : ℝ≥0∞) < coinMeasure A := lt_of_lt_of_le hsucc hle
    exact tsub_le_tsub_left this.le 1
  have hrace := expTime_race_le (raceAdmissible_race ph (prim.bgC N)) hph.1 hF
    (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by norm_num))
  have h13 : (1 - (1 - 1 / 3 : ℝ≥0∞))⁻¹ = 3 := by
    rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top (by
      rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num), one_div, inv_inv]
  rw [h13] at hrace
  -- the parameters and the test
  have hpoly : ((2 ^ 69 * (prim.C * lg N ^ 8) : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (L13 N 1) := by
    have hlg := lg_le_log N (by omega)
    have hl2 : (1 / 2 : ℝ) < log 2 := by have := Real.log_two_gt_d9; linarith
    have hl2' : log 2 < (1 : ℝ) := by have := Real.log_two_lt_d9; linarith
    have hlN : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hlg2 : (lg N : ℝ) ≤ 2 * (log N + 1) := by
      refine hlg.trans ?_
      have h2 : (0 : ℝ) < log 2 := by linarith
      have e : log (N : ℝ) / log 2 + 1 = (log N + log 2) / log 2 := by
        field_simp
      rw [e, div_le_iff₀ h2]
      nlinarith only [mul_nonneg hlN (by linarith : (0 : ℝ) ≤ 2 * log 2 - 1), h2]
    have hreal : ((2 ^ 69 * (prim.C * lg N ^ 8) : ℕ) : ℝ) ≤ L13 N 1 := by
      have hc : ((2 ^ 69 * (prim.C * lg N ^ 8) : ℕ) : ℝ) =
          2 ^ 69 * ((prim.C : ℝ) * (lg N : ℝ) ^ 8) := by
        push_cast; ring
      rw [hc]
      calc 2 ^ 69 * ((prim.C : ℝ) * (lg N : ℝ) ^ 8)
          ≤ 2 ^ 69 * (prim.C * (2 * (log N + 1)) ^ 8) := by gcongr
        _ = 2 ^ 69 * prim.C * 2 ^ 8 * (log N + 1) ^ 8 := by rw [mul_pow]; ring
        _ ≤ exp (1 * Lambda13 N) := h5 N (by omega)
        _ = L13 N 1 := rfl
    exact le_trans (le_of_eq (ENNReal.ofReal_natCast _).symm) (ENNReal.ofReal_le_ofReal hreal)
  classical
  have hdet := prim.detB_paramsCoreC (N := N) (E := lg N)
    ⟨hNalg, one_le_lg N, LapCost.lt_two_pow_lg N⟩
  unfold Primitives.singleSplitC Primitives.paramsC
  refine (Comp.expTime_bind_le (prim.ok_paramsCoreC N).1 (fun v => ?_)
    (A := ENNReal.ofReal (L13 N 1)) (B := 2 * (ph.expTime * 3)) ?_ fun ω v hv => ?_).trans ?_
  · split
    · exact meas_race (PhaseC.ok_phaseC prim _ _ (prim.ok_facBelow M)).1 (prim.ok_bgC N).1
    · exact (prim.ok_minDivC N).1
  · refine (Comp.expTime_le_of_time_le (t := ((2 ^ 69 * (prim.C * lg N ^ 8) : ℕ) : ℕ∞))
      fun ω => hdet.time ω).trans ?_
    rw [ENat.toENNReal_coe]; exact hpoly
  · have : v = (Params.ofN N, true) := by
      rw [prim.out_paramsCoreC hNalg ω] at hv
      rw [← Option.some.inj hv]; simp [hvalid]
    subst this
    exact hrace
  · rw [show 2 * (ph.expTime * 3) = 6 * ph.expTime by ring]

/-- The absorption inequalities behind `factorC_expTime_rec`. -/
theorem eventually_expTime_rec_absorb (C₀ : ℝ) (hC₀ : 0 ≤ C₀) : ∀ᶠ N : ℕ in atTop,
    L13 N 19 + 2 * logb 2 N * (C₀ + L13 N 1 + 6 * L13 N 55.1) ≤ exp (55.3 * Lam N) ∧
    2 * logb 2 N * (6 * L13 N 21.2) ≤ exp (21.4 * Lam N) ∧
    2 * logb 2 N * (6 * L13 N 23.3) ≤ exp (23.5 * Lam N) := by
  filter_upwards [polylog_le_L13 (60 * (1 + C₀)) 1 (show (0 : ℝ) < 0.1 by norm_num),
    eventually_exp_one_le_log, eventually_ge_atTop 2] with N h1 he hN2
  refine ⟨?_, ?_, ?_⟩ <;> rw [Lam_eq_Lambda13 he] <;> unfold L13 <;>
    set Λ := Lambda13 (N : ℝ) with hΛdef <;> set a := 2 * logb 2 (N : ℝ) with ha_def
  all_goals
    have hΛ : 0 ≤ Λ :=
      Lambda13_nonneg_of_one_le_log (le_trans (by linarith [add_one_le_exp (1 : ℝ)]) he)
    have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hlb : 1 ≤ logb 2 (N : ℝ) := by
      rw [le_logb_iff_rpow_le one_lt_two (by linarith)]; simpa using hN2'
    have hl2 := Real.log_two_gt_d9
    have hlN0 : 0 ≤ log (N : ℝ) := log_nonneg (by linarith)
    have ha2 : 2 ≤ a := by rw [ha_def]; linarith
    have ha : 20 * a * (1 + C₀) ≤ exp (0.1 * Λ) := by
      have hab : a ≤ 3 * log (N : ℝ) := by
        rw [ha_def, logb, mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
      simp only [pow_one] at h1
      nlinarith
  · have hX1 : 1 ≤ exp (55.1 * Λ) := one_le_exp (by positivity)
    have t1 : exp (19 * Λ) ≤ exp (55.1 * Λ) := exp_le_exp.2 (by nlinarith)
    have t2 : exp (1 * Λ) ≤ exp (55.1 * Λ) := exp_le_exp.2 (by nlinarith)
    have hsum : exp (19 * Λ) + a * (C₀ + exp (1 * Λ) + 6 * exp (55.1 * Λ)) ≤
        20 * a * (1 + C₀) * exp (55.1 * Λ) := by
      have hc : C₀ ≤ C₀ * exp (55.1 * Λ) := le_mul_of_one_le_right hC₀ hX1
      have : C₀ + exp (1 * Λ) + 6 * exp (55.1 * Λ) ≤ (7 + C₀) * exp (55.1 * Λ) := by nlinarith
      have h' := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ a)
      nlinarith
    calc _ ≤ 20 * a * (1 + C₀) * exp (55.1 * Λ) := hsum
      _ ≤ exp (0.1 * Λ) * exp (55.1 * Λ) := by gcongr
      _ = exp (55.2 * Λ) := by rw [← exp_add]; ring_nf
      _ ≤ _ := exp_le_exp.2 (by nlinarith)
  · calc a * (6 * exp (21.2 * Λ)) = 6 * a * exp (21.2 * Λ) := by ring
      _ ≤ exp (0.1 * Λ) * exp (21.2 * Λ) := by gcongr; nlinarith
      _ = exp (21.3 * Λ) := by rw [← exp_add]; ring_nf
      _ ≤ _ := exp_le_exp.2 (by nlinarith)
  · calc a * (6 * exp (23.3 * Λ)) = 6 * a * exp (23.3 * Λ) := by ring
      _ ≤ exp (0.1 * Λ) * exp (23.3 * Λ) := by gcongr; nlinarith
      _ = exp (23.4 * Λ) := by rw [← exp_add]; ring_nf
      _ ≤ _ := exp_le_exp.2 (by nlinarith)

/-- **Step 4 recurrence** (PDF p. 49): for large `N`,
`E[T(N)] ≤ e^{55.3Λ} + e^{21.4Λ} S₁ + e^{23.5Λ} S₂` with `S₁`, `S₂` bounds on `E[T(M)]` for
`M ≤ √N/2`, resp. `M ≤ N^{1/10}`. -/
theorem factorC_expTime_rec (hC : ClassicalInputs) (prim : Primitives) [StatedStepCosts prim.C] :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N → ∀ S₁ S₂ : ℝ, 0 ≤ S₁ → 0 ≤ S₂ →
      (∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ sqrt N / 2 → (prim.factorC M).expTime ≤ ENNReal.ofReal S₁) →
      (∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) →
        (prim.factorC M).expTime ≤ ENNReal.ofReal S₂) →
      (prim.factorC N).expTime ≤
        ENNReal.ofReal (exp (55.3 * Lam N) + exp (21.4 * Lam N) * S₁ +
          exp (23.5 * Lam N) * S₂) := by
  obtain ⟨N₁, hf⟩ := factorC_expTime_le_singleSplitC prim
  obtain ⟨N₂, hs⟩ := singleSplitC_expTime_le hC prim
  obtain ⟨N₃, hph⟩ := phaseC_expTime_le hC prim
  obtain ⟨N₅, he⟩ := eventually_atTop.1 eventually_exp_one_le_log
  set N₀ := max (max N₂ N₃) (max N₅ (Nalg + 1)) with hN₀
  obtain ⟨C₀, hC₀⟩ := hf N₀
  set C₀' := max C₀ 0
  obtain ⟨N₆, h6⟩ := eventually_atTop.1 (eventually_expTime_rec_absorb C₀' (le_max_right _ _))
  refine ⟨max (max N₀ N₁) N₆, fun N hN S₁ S₂ hS₁ hS₂ hb₁ hb₂ => ?_⟩
  have hNN₀ : N₀ < N := by omega
  obtain ⟨hA, hB, hCc⟩ := h6 N (by omega)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  set R : ℝ := L13 N 1 + 6 * (L13 N 55.1 + L13 N 21.2 * S₁ + L13 N 23.3 * S₂) with hR
  have key : (⨆ (N₂ : ℕ) (_ : N₀ < N₂ ∧ N₂ ≤ N ∧ SSIn N₂),
      (prim.singleSplitC (prim.facBelow N₂) N₂).expTime) ≤ ENNReal.ofReal R := by
    refine iSup₂_le fun N₂ ⟨hlt, hle, hSS⟩ => ?_
    have hN₂e : exp 1 ≤ log (N₂ : ℝ) := he N₂ (by omega)
    have hN₂1 : (1 : ℝ) ≤ N₂ := by exact_mod_cast (show 1 ≤ N₂ by omega)
    have hN₂N : (N₂ : ℝ) ≤ N := by exact_mod_cast hle
    have hsq : sqrt (N₂ : ℝ) / 2 < N₂ := by
      have : sqrt (N₂ : ℝ) ≤ N₂ := by
        rw [sqrt_le_left (by positivity)]; nlinarith
      linarith [sqrt_nonneg (N₂ : ℝ)]
    have hrt : (N₂ : ℝ) ^ ((1 : ℝ) / 10) < N₂ := by
      have h1 : (1 : ℝ) < N₂ := by
        have : (2 : ℝ) ≤ N₂ := by exact_mod_cast (show 2 ≤ N₂ by omega)
        linarith
      calc (N₂ : ℝ) ^ ((1 : ℝ) / 10) < (N₂ : ℝ) ^ (1 : ℝ) :=
            rpow_lt_rpow_of_exponent_lt h1 (by norm_num)
        _ = N₂ := rpow_one _
    have hfb : ∀ m : ℕ, (m : ℝ) < N₂ → prim.facBelow N₂ m = prim.factorC m := by
      intro m hm
      have : m < N₂ := by exact_mod_cast hm
      simp [Primitives.facBelow, this]
    have hphN₂ := hph N₂ (by omega) hSS (prim.facBelow N₂) (prim.ok_facBelow N₂)
      (fun (m : ℕ) hm2 hm => by
        rw [hfb m (lt_of_le_of_lt hm hsq)]
        exact prim.allOut_factorC (by omega)) S₁ S₂ hS₁ hS₂
      (fun (m : ℕ) hm2 hm => by
        rw [hfb m (lt_of_le_of_lt hm hsq)]
        exact hb₁ m hm2 (hm.trans (by gcongr)))
      (fun (m : ℕ) hm2 hm => by
        rw [hfb m (lt_of_le_of_lt hm hrt)]
        exact hb₂ m hm2 (hm.trans (rpow_le_rpow (by positivity) hN₂N (by norm_num))))
    calc (prim.singleSplitC (prim.facBelow N₂) N₂).expTime
        ≤ ENNReal.ofReal (L13 N₂ 1) +
            6 * (PhaseC.phaseC prim (Params.ofN N₂) (prim.facBelow N₂)).expTime :=
          hs N₂ (by omega) hSS N₂ le_rfl
      _ ≤ ENNReal.ofReal (L13 N₂ 1) +
            6 * ENNReal.ofReal (L13 N₂ 55.1 + L13 N₂ 21.2 * S₁ + L13 N₂ 23.3 * S₂) := by
          gcongr
      _ ≤ ENNReal.ofReal (L13 N 1) +
            6 * ENNReal.ofReal (L13 N 55.1 + L13 N 21.2 * S₁ + L13 N 23.3 * S₂) := by
          gcongr <;> exact L13_le_L13 hN₂1 hN₂e hN₂N (by norm_num)
      _ = ENNReal.ofReal R := by
          have h1 : 0 ≤ L13 N 1 := (exp_pos _).le
          have h2 : 0 ≤ L13 N 55.1 + L13 N 21.2 * S₁ + L13 N 23.3 * S₂ := by
            unfold L13; positivity
          rw [hR, show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add h1 (by positivity)]
  have hR0 : 0 ≤ R := by rw [hR]; unfold L13; positivity
  have ha0 : 0 ≤ 2 * logb 2 (N : ℝ) := by
    have : 0 ≤ logb 2 (N : ℝ) := logb_nonneg one_lt_two (by linarith)
    linarith
  calc (prim.factorC N).expTime
      ≤ ENNReal.ofReal (L13 N 19) + ENNReal.ofReal (2 * logb 2 N) * (ENNReal.ofReal C₀ +
          ⨆ (N₂ : ℕ) (_ : N₀ < N₂ ∧ N₂ ≤ N ∧ SSIn N₂),
            (prim.singleSplitC (prim.facBelow N₂) N₂).expTime) := hC₀ N (by omega)
    _ ≤ ENNReal.ofReal (L13 N 19) + ENNReal.ofReal (2 * logb 2 N) *
          (ENNReal.ofReal C₀' + ENNReal.ofReal R) := by
        gcongr; exact le_max_left _ _
    _ = ENNReal.ofReal (L13 N 19 + 2 * logb 2 N * (C₀' + R)) := by
        have h1 : 0 ≤ L13 N 19 := (exp_pos _).le
        have h2 : 0 ≤ C₀' := le_max_right _ _
        rw [← ENNReal.ofReal_add h2 hR0, ← ENNReal.ofReal_mul ha0,
          ← ENNReal.ofReal_add h1 (by positivity)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hB' := mul_le_mul_of_nonneg_right hB hS₁
        have hC' := mul_le_mul_of_nonneg_right hCc hS₂
        have : L13 N 19 + 2 * logb 2 N * (C₀' + R) =
            (L13 N 19 + 2 * logb 2 N * (C₀' + L13 N 1 + 6 * L13 N 55.1)) +
            2 * logb 2 N * (6 * L13 N 21.2) * S₁ + 2 * logb 2 N * (6 * L13 N 23.3) * S₂ := by
          rw [hR]; ring
        rw [this]
        linarith

/-- **Proof of Theorem 1.1, Step 4** (PDF pp. 48–49): the expected time of `Factor(N)` is
`≤ L_N[1/3, 105]`. "We prove `E_ω[T_M(N; ω)] ≤ C_time (log₂ N) F₁₀₄(N)` by strong induction on
`N`"; here the strong induction is `LeL13_of_rec` with the recurrence `factorC_expTime_rec`. -/
theorem factorC_expTime_leL13 (hC : ClassicalInputs) (prim : Primitives) [StatedStepCosts prim.C] :
    LeL13 (fun N => (prim.factorC N).expTime) 105 := by
  obtain ⟨N₀, hrec⟩ := factorC_expTime_rec hC prim
  have hfin : ∀ N, 2 ≤ N → (prim.factorC N).expTime < ⊤ := by
    intro N _
    obtain ⟨T, hT⟩ := prim.timeBdd_factorC N
    exact lt_of_le_of_lt (Comp.expTime_le_of_time_le hT) (by simp)
  have h2 := two_rpow_neg_third_lt
  have h10 := ten_rpow_neg_third_lt
  exact LeL13_of_rec _ hfin 105 55.3 21.4 23.5 (by norm_num) (by norm_num)
    (by nlinarith) (by nlinarith) N₀ hrec

/-! ### Step 2 -/

/-- Worst-case space as a real-valued bound target. -/
noncomputable abbrev wsp (c : Comp α) : ℝ≥0∞ := (c.worstSpace : ℝ≥0∞)

/-- **Step 2 (finiteness)** (PDF p. 47: "`C_sp := max(1, max_{2≤M≤N₀} S_M(M))` (finite and
effective by Step 1)"): the worst-case workspace of `Factor(N)` is finite for every `N ≥ 2`. -/
theorem factorC_wsp_lt_top (prim : Primitives) [StatedStepCosts prim.C] :
    ∀ N, 2 ≤ N → wsp (prim.factorC N) < ⊤ := fun N _ => by
  have := prim.worstSpace_factorC_lt_top N
  exact ENat.toENNReal_lt_top.2 this

/-- **Step 2 (one outer phase)** (PDF p. 47): "Step 1 uses `(ln N)^{O(1)}` space; Step 2 uses
`O(dB ln N) + L_N(1/3, 4) ≤ L_N(1/3, 19)` space (Lemma 5.1(3)). Step 3 stores at most
`R_tot ≤ 4dB ≤ L_N(1/3, 18.1)` accepted relations … totaling `O(R_tot² ln N) ≤ L_N(1/3, 37)` bits.
Each `DescentTree` call uses stack depth `≤ ⌈J/2⌉` with `O(ln N)` bits per frame, overwritten
between calls. Step 4 performs Gaussian elimination in `O(R_tot²) ≤ L_N(1/3, 37)` space and calls
Lemma 5.2 … in space `≤ L_N(1/3, 19)`. … every recursive call `Factor(M)` satisfies
`2 ≤ M ≤ ⌊½√N⌋` and reuses a single recursive tape segment"; the `Factor` calls of the descent
trees are on `M ≤ N^{1/10}`. -/
theorem phaseC_wsp_le (hC : ClassicalInputs) (prim : Primitives) [StatedStepCosts prim.C] :
    ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → SSIn N →
      ∀ fac : ℕ → Comp (List (ℕ × ℕ)), (∀ m, (fac m).Ok) →
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ sqrt N / 2 → (fac m).AllOut (· = facList m)) →
        ∀ S₁ S₂ : ℝ, 0 ≤ S₁ → 0 ≤ S₂ →
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ sqrt N / 2 → wsp (fac m) ≤ ENNReal.ofReal S₁) →
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) → wsp (fac m) ≤ ENNReal.ofReal S₂) →
        wsp (PhaseC.phaseC prim (Params.ofN N) fac) ≤
          ENNReal.ofReal (L13 N 37.4 + 2) + (ENNReal.ofReal S₁ + ENNReal.ofReal S₂) := by
  obtain ⟨N₁, h⟩ := phaseC_sb hC prim
  refine ⟨N₁, fun N hN hSS fac hok hout S₁ S₂ hS₁ hS₂ h₁ _ => ?_⟩
  have hT : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ sqrt N / 2 → (fac m).worstSpace ≤ (⌈S₁⌉₊ : ℕ∞) := by
    intro m hm2 hm
    have h1 := h₁ m hm2 hm
    have h2 : ENNReal.ofReal S₁ ≤ ((⌈S₁⌉₊ : ℕ∞) : ℝ≥0∞) := by
      rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
    exact_mod_cast h1.trans h2
  have hB := (h N hN hSS fac ⊤ ⊤ (⌈S₁⌉₊ : ℕ∞)
    ⟨hok, hout, fun _ _ _ => le_top, fun _ _ _ => le_top, hT⟩).worstSpace_le
  have hc : ((⌈L13 N 37.4⌉₊ + ⌈S₁⌉₊ : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal (L13 N 37.4 + 2) + ENNReal.ofReal S₁ := by
    have h0 : 0 ≤ L13 N 37.4 := (exp_pos _).le
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (by positivity) hS₁]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    have := Nat.ceil_lt_add_one h0
    have := Nat.ceil_lt_add_one hS₁
    linarith
  calc wsp (PhaseC.phaseC prim (Params.ofN N) fac)
      ≤ (((⌈L13 N 37.4⌉₊ : ℕ∞) + (⌈S₁⌉₊ : ℕ∞) : ℕ∞) : ℝ≥0∞) := by exact_mod_cast hB
    _ = ((⌈L13 N 37.4⌉₊ + ⌈S₁⌉₊ : ℕ) : ℝ≥0∞) := by push_cast; rfl
    _ ≤ ENNReal.ofReal (L13 N 37.4 + 2) + ENNReal.ofReal S₁ := hc
    _ ≤ _ := add_le_add le_rfl le_self_add

/-- Space of one trial division `t ∣ n` with `t ≤ n`: the `divmod` and the held remainder. -/
theorem space_tdPass_le (prim : Primitives) {n t : ℕ} (ht : t ≤ n) (s : Option ℕ)
    (ω : ℕ → Bool) : (prim.tdPass n t s).space ω ≤ ((prim.C + 4) * (n.size + 1) : ℕ) := by
  cases s with
  | some d => simp [Primitives.tdPass, Comp.space, Comp.pure]
  | none =>
    show (prim.dvdC t n >>=ᶜ fun b => Comp.pure (if b then some t else none)).space ω ≤ _
    have hlg : ilg (n : ℤ) ≤ n.size + 1 := by
      rw [ilg_natCast]; exact max_le (by omega) (by omega)
    have hlgt : ilg (t : ℤ) ≤ n.size + 1 := by
      rw [ilg_natCast]; exact max_le (by omega) (by have := Nat.size_le_size ht; omega)
    refine Comp.space_bind_le (fun ω => ?_) (fun ω b _ ω' => ?_) ω
    · unfold Primitives.dvdC
      refine Comp.space_bind_le (fun ω => ?_) (fun ω qr hqr ω' => ?_) ω
      · unfold Primitives.divC
        split
        · simp [Comp.space, Comp.pure]
        · refine (DetCost.space_run _ ω).trans ?_
          have : prim.C * max (ilg (n : ℤ)) (ilg (t : ℤ)) ≤ (prim.C + 4) * (n.size + 1) :=
            le_trans (Nat.mul_le_mul_left _ (max_le hlg hlgt)) (Nat.mul_le_mul_right _ (by omega))
          exact_mod_cast this
      · rw [prim.out_divC] at hqr
        cases hqr
        have h1 : Sized.bits ((n : ℤ) / t) ≤ n.size + 1 := by
          refine LapCost.bits_int_le (lt_of_le_of_lt ?_ (Nat.lt_size_self n))
          rw [← Int.natCast_div, Int.natAbs_natCast]; exact Nat.div_le_self _ _
        have h2 : Sized.bits ((n : ℤ) % t) ≤ n.size + 1 := by
          refine LapCost.bits_int_le (lt_of_le_of_lt ?_ (Nat.lt_size_self n))
          rw [← Int.natCast_mod, Int.natAbs_natCast]; exact Nat.mod_le _ _
        simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
        show ((Sized.bits ((n : ℤ) / t) + Sized.bits ((n : ℤ) % t) : ℕ) : ℕ∞) ≤ _
        exact_mod_cast (by nlinarith : Sized.bits ((n : ℤ) / t) + Sized.bits ((n : ℤ) % t) ≤
          (prim.C + 4) * (n.size + 1))
    · simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
      show ((1 : ℕ) : ℕ∞) ≤ _
      exact_mod_cast (by nlinarith : 1 ≤ (prim.C + 4) * (n.size + 1))

/-- **Space of the overwrite loop** over candidates satisfying `P`, with an invariant `I`. -/
theorem Comp.space_iterate_le_mem {γ σ : Type} [Sized σ] (step : γ → σ → Comp σ)
    (P : γ → Prop) (I : σ → Prop) (S : ℕ∞)
    (hI : ∀ x s, P x → I s → ∀ ω s', (step x s).out ω = some s' → I s')
    (hS : ∀ x s, P x → I s → ∀ ω, Sized.bits s + (step x s).space ω ≤ S) :
    ∀ (xs : List γ) (s : σ), (∀ x ∈ xs, P x) → I s → ∀ ω, (Comp.iterate step xs s).space ω ≤ S
  | [], s, _, _, ω => by simp [Comp.iterate_nil, Comp.space, Comp.pure]
  | x :: xs, s, hx, hs, ω => by
    rw [Comp.space_iterate_cons]
    have hPx := hx x (List.mem_cons_self ..)
    have h1 := hS x s hPx hs (evens ω)
    rcases hp : step x s (evens ω) with _ | ⟨s', k⟩
    · simp only [Comp.space, hp, Option.elim_none, add_top] at h1
      simp [top_le_iff.1 h1]
    · simp only [Comp.space, hp, Option.elim_some] at h1
      simp only [Option.elim_some]
      exact max_le h1 (Comp.space_iterate_le_mem step P I S hI hS xs s'
        (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        (hI x s hPx hs (evens ω) s' (by simp [Comp.out, hp])) (odds ω))

/-- Space of trial division of `n` by candidates `≤ n`: the state (a candidate) plus one pass. -/
theorem space_trialDivC_le (prim : Primitives) {n : ℕ} {ts : List ℕ} (hts : ∀ t ∈ ts, t ≤ n)
    (ω : ℕ → Bool) : (prim.trialDivC n ts).space ω ≤ ((prim.C + 6) * (n.size + 2) : ℕ) := by
  refine Comp.space_iterate_le_mem _ (· ≤ n) (fun s => ∀ d, s = some d → d ≤ n) _ ?_ ?_ ts none
    hts (by simp) ω
  · intro t s ht hs ω s' hs'
    rw [prim.out_tdPass] at hs'
    cases hs'
    cases s with
    | some d => exact hs
    | none =>
      intro d hd
      simp only [tdVal] at hd
      split_ifs at hd <;> simp_all
  · intro t s ht hs ω
    have hb : Sized.bits s ≤ n.size + 2 := by
      cases s with
      | none => show 1 + 0 ≤ _; omega
      | some d =>
        show 1 + (d.size + 1) ≤ _
        have := Nat.size_le_size (hs d rfl); omega
    have hp := space_tdPass_le prim ht s ω
    calc (Sized.bits s : ℕ∞) + (prim.tdPass n t s).space ω
        ≤ ((n.size + 2 : ℕ) : ℕ∞) + ((prim.C + 4) * (n.size + 1) : ℕ) := by
          gcongr
      _ ≤ _ := by
          have : n.size + 2 + (prim.C + 4) * (n.size + 1) ≤ (prim.C + 6) * (n.size + 2) := by
            nlinarith
          exact_mod_cast this

/-- Space of the background thread: `≤ (C + 6)(size N + 2)`. -/
theorem space_bgC_le (prim : Primitives) (N : ℕ) (ω : ℕ → Bool) :
    (prim.bgC N).space ω ≤ ((prim.C + 6) * (N.size + 2) : ℕ) := by
  unfold Primitives.bgC
  refine Comp.space_bind_le (fun ω => space_trialDivC_le prim (fun t ht => ?_) ω)
    (fun ω o ho ω' => ?_) ω
  · have := mem_oddList ht; omega
  · rw [prim.out_trialDivC] at ho
    cases ho
    simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
    have hb : Sized.bits (List.find? (fun t => decide (t ∣ N)) (oddList (N - 2))) ≤
        N.size + 2 := by
      rcases h : List.find? (fun t => decide (t ∣ N)) (oddList (N - 2)) with _ | d
      · show 1 + 0 ≤ _; omega
      · show 1 + (d.size + 1) ≤ _
        have := mem_oddList (List.mem_of_find?_eq_some h)
        have := Nat.size_le_size (show d ≤ N by omega); omega
    have : N.size + 2 ≤ (prim.C + 6) * (N.size + 2) := by nlinarith
    exact_mod_cast hb.trans this

/-! ### The parameter record is stored in `(ln N)^{O(1)}` bits -/

/-- The numerator and denominator of a `2^{−k}`-dyadic rational `q ≥ 0` are at most `N` when
`q 2^k ≤ N` and `2^k ≤ N`. -/
theorem dyadic_num_den_le {k N : ℕ} {q : ℚ} (hd : IsDyadic k q) (h0 : 0 ≤ q)
    (h : (q : ℝ) * 2 ^ k ≤ N) (hk : 2 ^ k ≤ N) : q.num.natAbs ≤ N ∧ q.den ≤ N := by
  set a : ℤ := (q * 2 ^ k).num with ha
  have hqa : ((a : ℚ)) = q * 2 ^ k := Rat.coe_int_num_of_den_eq_one hd
  have ha0 : 0 ≤ a := by
    have : (0 : ℚ) ≤ a := by rw [hqa]; positivity
    exact_mod_cast this
  have hb0 : ((2 : ℤ) ^ k) ≠ 0 := by positivity
  have hq : q = Rat.divInt a (2 ^ k) := by
    rw [Rat.divInt_eq_div]; push_cast; rw [hqa]; field_simp
  have haN : a.natAbs ≤ N := by
    have h1 : (a : ℝ) ≤ N := by
      have : ((a : ℚ) : ℝ) = (q : ℝ) * 2 ^ k := by rw [hqa]; push_cast; ring
      push_cast at this; rw [this]; exact h
    have h2 : a ≤ (N : ℤ) := by exact_mod_cast h1
    omega
  constructor
  · by_cases hz : a = 0
    · rw [hq, hz, Rat.zero_divInt]; simp
    · have hd := Rat.num_dvd a hb0
      rw [← hq] at hd
      exact (Nat.le_of_dvd (Int.natAbs_pos.2 hz) (Int.natAbs_dvd_natAbs.2 hd)).trans haN
  · have hd := Rat.den_dvd a (2 ^ k)
    rw [← hq] at hd
    have h1 : (q.den : ℤ) ≤ 2 ^ k := Int.le_of_dvd (by positivity) hd
    have h2 : ((2 : ℤ) ^ k) ≤ N := by exact_mod_cast hk
    omega

/-- `⌈x⌉₊ ≤ y + 1` for `x ≤ y`, `0 ≤ y` (rational `x`). -/
theorem ceil_rat_le {x : ℚ} {y : ℝ} (hxy : (x : ℝ) ≤ y) (hy : 0 ≤ y) : (⌈x⌉₊ : ℝ) ≤ y + 1 := by
  by_cases hx : 0 ≤ x
  · have h := Nat.ceil_lt_add_one hx
    have h' : ((⌈x⌉₊ : ℚ) : ℝ) < ((x + 1 : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at h'; linarith
  · rw [Nat.ceil_eq_zero.2 (le_of_lt (not_le.1 hx))]; push_cast; linarith

/-- `⌈x⌉₊ ≤ y + 1` for `x ≤ y`, `0 ≤ y` (real `x`). -/
theorem ceil_real_le {x y : ℝ} (hxy : x ≤ y) (hy : 0 ≤ y) : (⌈x⌉₊ : ℝ) ≤ y + 1 := by
  by_cases hx : 0 ≤ x
  · linarith [Nat.ceil_lt_add_one hx]
  · rw [Nat.ceil_eq_zero.2 (le_of_lt (not_le.1 hx))]; push_cast; linarith

/-- `(ln N + 1)^{1/4} + 5 ≤ ln N` for `ln N ≥ 10⁴`. -/
theorem rpow_quarter_add_le {ℓ : ℝ} (hℓ : 10 ^ 4 ≤ ℓ) : (ℓ + 1) ^ ((1 : ℝ) / 4) + 5 ≤ ℓ := by
  set t := (ℓ + 1) ^ ((1 : ℝ) / 4) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht4 : t ^ 4 = ℓ + 1 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  by_contra hc
  push Not at hc
  have h1 : (9995 : ℝ) ≤ t := by linarith
  have h2 : (9995 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  have h3 : t ^ 4 = t * t ^ 3 := by ring
  nlinarith

/-- **The stored bits of a parameter record are polylogarithmic**: for `P` with `P.Spec`,
`LargeN P.N`, `10¹⁰ (ln N + 1)³ ≤ N` and the seven dyadic approximations of numerator and
denominator at most `N`, `Params.storedBits P ≤ 200 (ln N + 1)²`. Every stored number is at most
`N`, and there are at most `J + 50 ≤ lg N + 50` of them. -/
theorem Params.storedBits_le_poly {P : Params} (hP : P.Spec) (hL : LargeN P.N)
    (hK : 10 ^ 10 * (log (P.N : ℝ) + 1) ^ 3 ≤ P.N)
    (hr : ∀ q ∈ [P.L1h, P.L2h, P.Λ13h, P.Λ23h, P.Υh, P.L1qh, P.κ0h],
      q.num.natAbs ≤ P.N ∧ q.den ≤ P.N) :
    (P.storedBits : ℝ) ≤ 200 * (log (P.N : ℝ) + 1) ^ 2 := by
  set ℓ := log (P.N : ℝ) with hℓdef
  have hℓ : 10 ^ 4 ≤ ℓ := hL.logN
  have hN0 : (0 : ℝ) < P.N := by
    have : (1 : ℝ) < P.N := by
      by_contra h; push Not at h
      have := log_nonpos (by positivity) h; linarith
    linarith
  have hℓ1 : 1 ≤ (ℓ + 1) ^ 3 := one_le_pow₀ (by linarith)
  have hN2 : 2 ≤ P.N := by
    have : (2 : ℝ) ≤ P.N := by linarith
    exact_mod_cast this
  have small : ∀ v : ℕ, (v : ℝ) ≤ 10 ^ 10 * (ℓ + 1) ^ 3 → v ≤ P.N := fun v hv => by
    have : (v : ℝ) ≤ P.N := hv.trans hK
    exact_mod_cast this
  have hℓ2 : (ℓ + 1) ≤ (ℓ + 1) ^ 3 := by
    calc ℓ + 1 = (ℓ + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hℓ3 : (ℓ + 1) ^ 2 ≤ (ℓ + 1) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hΛ0 : 0 ≤ Lambda13 (P.N : ℝ) := Lambda13_nonneg_of_one_le_log (by linarith)
  have hΛℓ : Lambda13 (P.N : ℝ) ≤ ℓ := Lambda13_le_log (by linarith)
  -- the scales
  obtain ⟨hm8, he2, he1, -⟩ := Params.m_facts hP hL
  have hU := hL.U
  have hUℓ : Ups (P.N : ℝ) ≤ ℓ := Ups_le_log hL.e_le_log
  have hΛ23 := DescCtx.Params.Lambda23_le_log hP hL
  have hΛ13_23 : Lambda13 (P.N : ℝ) ≤ Lambda23 (P.N : ℝ) := by rw [he2]; nlinarith
  have hΛ13h := abs_le.1 hP.Λ13h_near
  have hΛ23h := abs_le.1 hP.Λ23h_near
  have hΥh := abs_le.1 hP.Υh_near
  have hL1h := abs_le.1 hP.L1h_near
  have hll := hL.lamloglog
  have hll0 := hL.loglog
  have hlg : (lg P.N : ℝ) ≤ 2 * (ℓ + 1) := lg_le_two_log (by omega)
  have hsz : (P.N.size : ℝ) ≤ 2 * (ℓ + 1) :=
    le_trans (by exact_mod_cast le_max_right 1 P.N.size) hlg
  obtain ⟨hJd1, hJd2⟩ := DescCtx.Params.num_J_d hP hL
  obtain ⟨hQ, hBQ, -, hGN, hMN⟩ := DescCtx.Params.num_sizes hP hL
  have hlgN : ∀ v : ℕ, v ≤ lg P.N → v ≤ P.N := fun v hv => small v (by
    have : (v : ℝ) ≤ lg P.N := by exact_mod_cast hv
    nlinarith)
  have hexpN : ∀ (v : ℕ) (x : ℝ), (v : ℝ) ≤ 3 * exp x + 1 → x ≤ ℓ - 2 → v ≤ P.N :=
    fun v x hv hx => nat_le_of_le_exp hN2 hv hx
  -- polynomial bounds in `ℓ`
  have hq2 : (ℓ + 2) ^ 2 ≤ 4 * (ℓ + 1) ^ 2 := by nlinarith only [hℓ]
  have hq3 : (ℓ + 2) ^ 3 ≤ 8 * (ℓ + 1) ^ 3 := by nlinarith only [hℓ, hq2]
  have hq12 : (ℓ + 1) * (ℓ + 2) ^ 2 ≤ 4 * (ℓ + 1) ^ 3 := by nlinarith only [hℓ, hq2]
  have hqq : ℓ * (ℓ + 1) ≤ (ℓ + 1) ^ 2 := by nlinarith only [hℓ]
  have hlsq : log (log (P.N : ℝ)) ^ 2 ≤ (log (log (P.N : ℝ)) + 1) ^ 2 := by
    nlinarith only [hll0]
  -- the rounded exponentials
  have hf : ∀ x ∈ [P.B, P.G, P.Mpre, P.Kξ, P.Wcut, P.Sskew, P.Mbins, P.Mwed, P.H0, P.K0,
      P.Egcd, P.Kch, P.Mcf, P.Tout], x ≤ P.N := by
    have hWM : P.W ≤ P.M := Nat.div_le_self _ _
    have hWc := (Params.Wcut_bounds hP hL).2
    have hSk : P.Sskew ≤ P.B := by
      have h := Sskew_sq_le_B hP hL
      have h' : P.Sskew ^ 2 ≤ P.B := by exact_mod_cast h
      exact (Nat.le_self_pow two_ne_zero _).trans h'
    have hH0 := Params.H0_lt_B hP hL
    have hL2 := (Params.L2h_sq_bounds hP hL).2
    have hΛs : Lambda13 (P.N : ℝ) ≤ ℓ / 10 ^ 6 := hΛ13_23.trans hΛ23
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
    · omega
    · omega
    · have : P.M = 3 * P.Mpre := rfl
      omega
    · refine hexpN _ (30 * (log (log (P.N : ℝ)) + 1) ^ 2)
        ((Params.Kξ_le hP hL).trans (by linarith [exp_pos (30 * (log (log (P.N : ℝ)) + 1) ^ 2)]))
        ?_
      linarith only [hll, hΛs, hℓ]
    · omega
    · omega
    · obtain ⟨-, h⟩ := Params.Mbins_le hP hL
      exact hexpN _ (0.191 * Lambda13 (P.N : ℝ))
        (h.trans (by linarith [exp_pos (0.191 * Lambda13 (P.N : ℝ))]))
        (by linarith only [hΛs, hℓ, hΛ0])
    · have h := (Params.expWin_bounds hP.Mwed_win).2
      exact hexpN _ (45 * (P.L2h : ℝ) ^ 2)
        (h.trans (by linarith [exp_pos (45 * (P.L2h : ℝ) ^ 2)]))
        (by linarith only [hL2, hlsq, hll, hΛs, hℓ])
    · omega
    · have h := (Params.K0_bounds hP hL).2
      exact hexpN _ (161 * log (log (P.N : ℝ)) ^ 2) (h.trans (by
        linarith [exp_pos (161 * log (log (P.N : ℝ)) ^ 2)]))
        (by linarith only [hlsq, hll, hΛs, hℓ])
    · have h := Params.Egcd_le hP hL
      have hq := rpow_quarter_add_le hℓ
      exact hexpN _ ((log (P.N : ℝ) + 1) ^ ((1 : ℝ) / 4) + 3) (h.trans (by
        linarith [exp_pos ((log (P.N : ℝ) + 1) ^ ((1 : ℝ) / 4) + 3)])) (by linarith only [hq])
    · have h := Params.Kch_le hP hL
      unfold L13 at h
      exact hexpN _ (3 / 5 * Lambda13 (P.N : ℝ))
        (by linarith [exp_pos (3 / 5 * Lambda13 (P.N : ℝ))])
        (by linarith only [hΛs, hℓ, hΛ0])
    · have h := (Params.expWin_bounds hP.Mcf_win).2
      have h16 : log (16 : ℝ) < 3 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
        have := Real.log_two_lt_d9; push_cast; linarith
      exact hexpN _ (log 16 + 3.1 * (P.Λ13h : ℝ)) (h.trans (by
        linarith [exp_pos (log 16 + 3.1 * (P.Λ13h : ℝ))]))
        (by linarith only [h16, hΛ13h.2, hΛs, hℓ])
    · have h := (Params.expWin_bounds hP.Tout_win).2
      exact hexpN _ (2 * (P.Λ13h : ℝ)) (h.trans (by
        linarith [exp_pos (2 * (P.Λ13h : ℝ))])) (by linarith only [hΛ13h.2, hΛs, hℓ])
  -- the derived scalars
  have hd : ∀ x ∈ [P.d, P.r0, P.Q0, P.J, P.Plog, P.ucap, P.Lgrid, P.Λ0, P.M, P.W, P.prec,
      P.Tel, P.TGbox, P.Tbox, PhaseC.Th0 P, Primitives.Tcz P, Lch P],
      x ≤ P.N := by
    have hWM : P.W ≤ P.M := Nat.div_le_self _ _
    have hdl : (P.d : ℝ) ≤ 2 * (ℓ + 1) := by
      have : (P.d : ℝ) ≤ lg P.N := by exact_mod_cast (show P.d ≤ lg P.N by omega)
      linarith
    have hL1p : (P.L1h : ℝ) + 1 ≤ ℓ + 2 := by linarith
    have hL1p0 : 0 ≤ (P.L1h : ℝ) + 1 := by linarith
    have hsq : ((P.L1h : ℝ) + 1) ^ 2 ≤ (ℓ + 2) ^ 2 := pow_le_pow_left₀ hL1p0 hL1p 2
    have hcu : ((P.L1h : ℝ) + 1) ^ 3 ≤ (ℓ + 2) ^ 3 := pow_le_pow_left₀ hL1p0 hL1p 3
    have h20 : 20 * (P.d : ℝ) * ((P.L1h : ℝ) + 1) ^ 2 ≤ 40 * (ℓ + 1) * (ℓ + 2) ^ 2 := by
      have := mul_le_mul hdl hsq (by positivity) (by positivity)
      linarith only [this]
    have hΛs : Lambda13 (P.N : ℝ) ≤ ℓ / 10 ^ 6 := hΛ13_23.trans hΛ23
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact hlgN _ (by omega)
    · obtain ⟨-, h⟩ := Params.r0_bounds (P := P) (by
        have : (0 : ℝ) ≤ P.Υh := by linarith
        exact_mod_cast this)
      exact small _ (by linarith only [h, hΥh.2, hUℓ, hℓ2, hℓ])
    · omega
    · exact hlgN _ (by omega)
    · have := Params.Plog_le_lam hP hL
      exact small _ (by linarith only [this, hΛℓ, hℓ2, hℓ])
    · have := ucap_le_log hP hL
      exact small _ (by linarith only [this, hℓ2, hℓ])
    · have hu := ucap_le_log hP hL
      have hu0 : (0 : ℝ) ≤ P.ucap := Nat.cast_nonneg _
      have hQ0 := (Params.Q0_facts hP hL).1
      have hlq := abs_le.1 (Params.ℓQ_near hP hL)
      have hlogQ : log (P.Q0 : ℝ) ≤ ℓ := by
        rw [hℓdef]; exact log_le_log (by linarith) (by exact_mod_cast (by omega : P.Q0 ≤ P.N))
      have hlQ1 : 1 ≤ log (P.Q0 : ℝ) := by
        rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
      have hm : (P.ucap : ℝ) * (P.ℓQ : ℝ) ≤ (5 * ℓ) * (ℓ + 1) :=
        mul_le_mul hu (by linarith [hlq.2]) (by linarith [hlq.1]) (by linarith)
      have hc := ceil_rat_le (x := 6 * P.ucap * P.ℓQ) (y := 6 * (5 * ℓ) * (ℓ + 1))
        (by push_cast; linarith only [hm]) (by positivity)
      have e : (P.Lgrid : ℝ) = (⌈6 * P.ucap * P.ℓQ⌉₊ : ℕ) := rfl
      exact small _ (by rw [e]; linarith only [hc, hqq, hℓ3, hℓ1])
    · have hc := ceil_rat_le (x := 32 * P.Λ13h) (y := 32 * (ℓ + 1))
        (by push_cast; linarith only [hΛ13h.2, hΛℓ]) (by positivity)
      have e : (P.Λ0 : ℝ) = (⌈32 * P.Λ13h⌉₊ : ℕ) := rfl
      exact small _ (by rw [e]; linarith only [hc, hℓ2, hℓ1])
    · omega
    · omega
    · -- `P = ⌈8 ln̂(M)⌉` (PDF p. 30), `ln̂(M) ≤ ln M + 2^{-P_log}`
      obtain ⟨-, -, hM1⟩ := Params.M_log hP hL
      have hlogM : log (P.M : ℝ) ≤ ℓ := by
        rw [hℓdef]
        exact log_le_log (by linarith) (by exact_mod_cast (by omega : P.M ≤ P.N))
      have hdyle : ((P.lnh (P.M : ℚ) : ℚ) : ℝ) ≤ log (P.M : ℝ) + 1 := by
        have hMN2 : P.M ≤ P.N ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero _)
        have hM2 : (2 : ℚ) ≤ P.M := by
          have h3 := exp_le_exp.2 (Params.M_log hP hL).1
          have h1 := add_one_le_exp (1 : ℝ)
          have h2 : exp (log (P.M : ℝ)) = P.M := exp_log (by linarith)
          have h4 := exp_le_exp.2 (show (1 : ℝ) ≤ 8 * Lambda23 (P.N : ℝ) - 10 by linarith)
          have : (2 : ℝ) ≤ P.M := by linarith
          exact_mod_cast this
        obtain ⟨-, he⟩ := hP.lnh_spec (P.M : ℚ) hM2 (by exact_mod_cast hMN2)
          (by simp; exact_mod_cast hMN2) (by simp; exact Nat.one_le_iff_ne_zero.2 (by positivity))
        have := (abs_le.1 he).2
        have h1 : (2 : ℝ)⁻¹ ^ P.Plog ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        push_cast at this ⊢
        linarith
      have hc := ceil_rat_le (x := 8 * P.lnh (P.M : ℚ)) (y := 8 * (ℓ + 1))
        (by push_cast; linarith) (by positivity)
      have e : (P.prec : ℝ) = (⌈8 * P.lnh (P.M : ℚ)⌉₊ : ℕ) := rfl
      exact small _ (by rw [e]; linarith only [hc, hℓ2, hℓ1])
    · have hc := ceil_real_le (x := 10 * ((P.L1h : ℝ) + 1) ^ 2) (y := 10 * (ℓ + 2) ^ 2)
        (by linarith only [hsq]) (by positivity)
      have e : (P.Tel : ℝ) = (⌈10 * ((P.L1h : ℝ) + 1) ^ 2⌉₊ : ℕ) := rfl
      exact small _ (by rw [e]; linarith only [hc, hq2, hℓ3, hℓ1])
    · have hc := ceil_real_le (x := 10 ^ 3 * ((P.L1h : ℝ) + 1) ^ 2) (y := 10 ^ 3 * (ℓ + 2) ^ 2)
        (by linarith only [hsq]) (by positivity)
      have e : (P.TGbox : ℝ) = (⌈10 ^ 3 * ((P.L1h : ℝ) + 1) ^ 2⌉₊ : ℕ) := rfl
      exact small _ (by rw [e]; linarith only [hc, hq2, hℓ3, hℓ1])
    · have hc := ceil_real_le (x := 10 ^ 4 * ((P.L1h : ℝ) + 1) ^ 3) (y := 10 ^ 4 * (ℓ + 2) ^ 3)
        (by linarith only [hcu]) (by positivity)
      have e : (P.Tbox : ℝ) = (⌈10 ^ 4 * ((P.L1h : ℝ) + 1) ^ 3⌉₊ : ℕ) := rfl
      exact small _ (by rw [e]; linarith only [hc, hq3, hℓ1])
    · have hc := ceil_real_le (x := 20 * (P.d : ℝ) * ((P.L1h : ℝ) + 1) ^ 2)
        (y := 40 * (ℓ + 1) * (ℓ + 2) ^ 2) h20 (by positivity)
      have e : (PhaseC.Th0 P : ℝ) = (⌈20 * (P.d : ℝ) * ((P.L1h : ℝ) + 1) ^ 2⌉₊ : ℕ) := rfl
      exact small _ (by rw [e]; linarith only [hc, hq12, hℓ1])
    · have hc := ceil_real_le (x := 20 * (P.d : ℝ) * ((P.L1h : ℝ) + 1) ^ 2)
        (y := 40 * (ℓ + 1) * (ℓ + 2) ^ 2) h20 (by positivity)
      have e : (Primitives.Tcz P : ℝ) = (⌈20 * (P.d : ℝ) * ((P.L1h : ℝ) + 1) ^ 2⌉₊ : ℕ) := rfl
      exact small _ (by rw [e]; linarith only [hc, hq12, hℓ1])
    · have hc := ceil_rat_le (x := (P.L1h + 1) ^ 2) (y := (ℓ + 2) ^ 2) (by push_cast; exact hsq)
        (by positivity)
      have e : (Lch P : ℝ) = 4 * (⌈(P.L1h + 1) ^ 2⌉₊ : ℕ) + 40 := by simp [Lch]
      exact small _ (by rw [e]; linarith only [hc, hq2, hℓ3, hℓ1])
  have hY : ∀ j, P.Y j ≤ P.N := fun j => (Params.Y_le_Q0 hP hL j).trans (by omega)
  have hb := Params.storedBits_le hr hf hd hY
  have hb' : ((P.storedBits : ℕ) : ℝ) ≤ (P.J + 50) * (P.N.size + 1) + 5 := by exact_mod_cast hb
  have hJ : (P.J : ℝ) ≤ 2 * (ℓ + 1) := by
    have : (P.J : ℝ) ≤ lg P.N := by exact_mod_cast (show P.J ≤ lg P.N by omega)
    linarith
  have hm : ((P.J : ℝ) + 50) * ((P.N.size : ℝ) + 1) ≤ (2 * (ℓ + 1) + 50) * (2 * (ℓ + 1) + 1) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  nlinarith only [hb', hm, hℓ]

/-- The seven dyadic approximations of `Params.ofN N` (Definition 2.7(1), computed in
`Params/Computed.lean`) have numerator and denominator at most `N`, for `LargeN N` and
`10¹⁰ (ln N + 1)³ ≤ N`. -/
theorem Params.ofN_rat_le {N : ℕ} (hL : LargeN N) (hNa : Nalg < N)
    (hK : 10 ^ 10 * (log (N : ℝ) + 1) ^ 3 ≤ N) :
    ∀ q ∈ [(Params.ofN N).L1h, (Params.ofN N).L2h, (Params.ofN N).Λ13h, (Params.ofN N).Λ23h,
      (Params.ofN N).Υh, (Params.ofN N).L1qh, (Params.ofN N).κ0h],
      q.num.natAbs ≤ N ∧ q.den ≤ N := by
  have hP : (Params.ofN N).Spec := Params.ofN_spec N hNa
  clear hNa
  have hL' : LargeN (Params.ofN N).N := hL
  have hℓ : 10 ^ 4 ≤ log (N : ℝ) := hL.logN
  have eL1 : |((Params.ofN N).L1h : ℝ) - log (N : ℝ)| ≤ 2⁻¹ ^ 25 := hP.L1h_err
  have eL2 : |((Params.ofN N).L2h : ℝ) - log (log (N : ℝ))| ≤ 2⁻¹ ^ 25 := hP.L2h_err
  have eΛ13 : |((Params.ofN N).Λ13h : ℝ) - Lambda13 (N : ℝ)| ≤ 2⁻¹ ^ 20 := hP.Λ13h_err
  have eΛ23 : |((Params.ofN N).Λ23h : ℝ) - Lambda23 (N : ℝ)| ≤ 2⁻¹ ^ 20 := hP.Λ23h_err
  have eΥ : |((Params.ofN N).Υh : ℝ) - Ups (N : ℝ)| ≤ 2⁻¹ ^ 20 := hP.Υh_err
  have hℓ1 : 1 ≤ (log (N : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have hℓ2 : log (N : ℝ) + 1 ≤ (log (N : ℝ) + 1) ^ 3 := by
    calc log (N : ℝ) + 1 = (log (N : ℝ) + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hN0 : (0 : ℝ) < N := by
    have : (1 : ℝ) < N := by
      by_contra h; push Not at h
      have := log_nonpos (by positivity) h; linarith
    linarith
  have hdy : ∀ q : ℚ, IsDyadic 30 q → 0 ≤ q → (q : ℝ) ≤ log (N : ℝ) + 1 →
      q.num.natAbs ≤ N ∧ q.den ≤ N := by
    intro q hd hq0 hq
    refine dyadic_num_den_le hd hq0 ?_ ?_
    · have : (q : ℝ) * 2 ^ 30 ≤ (log (N : ℝ) + 1) * 2 ^ 30 :=
        mul_le_mul_of_nonneg_right hq (by positivity)
      nlinarith
    · have : ((2 ^ 30 : ℕ) : ℝ) ≤ N := by push_cast; nlinarith
      exact_mod_cast this
  have hnear : ∀ (q : ℚ) (x : ℝ), |(q : ℝ) - x| ≤ 2⁻¹ ^ 20 → 1 ≤ x → x ≤ log (N : ℝ) →
      0 ≤ q ∧ (q : ℝ) ≤ log (N : ℝ) + 1 := by
    intro q x h h1 h2
    have := abs_le.1 h
    have : (2 : ℝ)⁻¹ ^ 20 ≤ 1 / 2 := by norm_num
    refine ⟨?_, by linarith⟩
    have : (0 : ℝ) ≤ q := by linarith
    exact_mod_cast this
  have h25 : (2 : ℝ)⁻¹ ^ 25 ≤ 2⁻¹ ^ 20 := by norm_num
  obtain ⟨d1, d2, d3, d4, d5⟩ := hP.dyadic
  have hΛ0 : 0 ≤ Lambda13 (N : ℝ) := Lambda13_nonneg_of_one_le_log (by linarith)
  have hΛℓ : Lambda13 (N : ℝ) ≤ log N := Lambda13_le_log (by linarith)
  obtain ⟨hm8, -, -, -⟩ := Params.m_facts hP hL'
  have hΛ23 := DescCtx.Params.Lambda23_le_log hP hL'
  have hU := hL.U
  have hUℓ : Ups (N : ℝ) ≤ log N := Ups_le_log hL.e_le_log
  have hll0 := hL.loglog
  have hllℓ : log (log (N : ℝ)) ≤ log N := by
    have := log_le_sub_one_of_pos (show 0 < log (N : ℝ) by linarith); linarith
  have hL1 := hnear _ _ (eL1.trans h25) (by linarith) le_rfl
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hdy _ d1 hL1.1 hL1.2
  · obtain ⟨a, b⟩ := hnear _ _ (eL2.trans h25) (by linarith) hllℓ
    exact hdy _ d2 a b
  · have hm : 1 ≤ Lambda13 (N : ℝ) := by
      have := hL.lamloglog
      have : (1 : ℝ) ≤ (log (log (N : ℝ)) + 1) ^ 2 := one_le_pow₀ (by linarith)
      linarith
    obtain ⟨a, b⟩ := hnear _ _ eΛ13 hm hΛℓ
    exact hdy _ d3 a b
  · obtain ⟨a, b⟩ := hnear _ _ eΛ23
      (by change (10 : ℝ) ^ 8 ≤ Lambda23 (N : ℝ) at hm8; linarith)
      (by change Lambda23 (N : ℝ) ≤ log (N : ℝ) / 10 ^ 6 at hΛ23; linarith)
    exact hdy _ d4 a b
  · obtain ⟨a, b⟩ := hnear _ _ eΥ (by linarith) hUℓ
    exact hdy _ d5 a b
  · -- `L̂₁^{1/4}` is `rootDy 4 L̂₁`, dyadic at `30`
    have hL1h0 : 1 ≤ ((Params.ofN N).L1h : ℝ) := by
      have := abs_le.1 eL1; linarith [this.1, show (2 : ℝ)⁻¹ ^ 25 ≤ 1 by norm_num]
    have h1 : ((Params.ofN N).L1h : ℝ) ^ ((1 : ℝ) / 4) ≤ ((Params.ofN N).L1h : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1h0 (by norm_num)
    rw [Real.rpow_one] at h1
    have hq := abs_le.1 hP.L1qh_err
    have hq0 : (0 : ℝ) ≤ (Params.ofN N).L1qh := by
      have : (1 : ℝ) ≤ ((Params.ofN N).L1h : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.one_le_rpow hL1h0 (by norm_num)
      linarith [hq.1, show (2 : ℝ)⁻¹ ^ 20 ≤ 1 / 2 by norm_num]
    refine hdy _ (FixedPoint.rootDy_dyadic _ _) (by exact_mod_cast hq0) ?_
    have : (2 : ℝ)⁻¹ ^ 20 ≤ 1 / 2 := by norm_num
    have : (2 : ℝ)⁻¹ ^ 25 ≤ 1 / 2 := by norm_num
    linarith [hq.2, (abs_le.1 eL1).2]
  · -- `κ̂₀` is `2^{−P_log}`-dyadic, `2^{P_log} ≤ e^{P_log} ≤ N`
    have hPl := Params.Plog_le_lam hP hL'
    change ((Params.ofN N).Plog : ℝ) ≤ Lambda13 (N : ℝ) at hPl
    have h2P : (2 : ℝ) ^ (Params.ofN N).Plog ≤ N := by
      calc (2 : ℝ) ^ (Params.ofN N).Plog ≤ exp (Params.ofN N).Plog := two_pow_le_exp _
        _ ≤ exp (log N) := exp_le_exp.2 (by linarith)
        _ = N := exp_log hN0
    obtain ⟨hd, he⟩ := hP.κ0h_spec
    have hκ0 : 0.3 ≤ κ0 ∧ κ0 ≤ 0.4 := by
      unfold κ0; constructor
      · have := Real.log_two_gt_d9; linarith
      · have := Real.log_two_lt_d9; linarith
    have hε : (2 : ℝ)⁻¹ ^ (Params.ofN N).Plog ≤ 1 / 10 := by
      have : (2 : ℝ) ^ 4 ≤ 2 ^ (Params.ofN N).Plog := by
        have : 4 ≤ (Params.ofN N).Plog := by
          unfold Params.Plog
          have h4 : ((4 : ℕ) : ℚ) ≤ 60 * (Params.ofN N).L2h ^ 2 + 40 := by
            have := sq_nonneg ((Params.ofN N).L2h); push_cast; linarith
          exact_mod_cast h4.trans (Nat.le_ceil _)
        exact pow_le_pow_right₀ (by norm_num) this
      rw [inv_pow]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num at this ⊢
      linarith
    have he' := abs_le.1 he
    have hq0 : (0 : ℝ) ≤ (Params.ofN N).κ0h := by linarith [he'.1]
    refine dyadic_num_den_le hd (by exact_mod_cast hq0) ?_ ?_
    · nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (Params.ofN N).Plog, he'.2]
    · have : ((2 ^ (Params.ofN N).Plog : ℕ) : ℝ) ≤ N := by push_cast; exact h2P
      exact_mod_cast this

/-- **The record `Params.ofN N` is stored in `(ln N)^{O(1)}` bits** (Lemma 2.8, PDF p. 12: every
quantity of Definition 2.7 is computed "in `(ln N)^{O(1)}` bit operations and `(ln N)^{O(1)}`
space"): for large `N`, `Params.storedBits (Params.ofN N) ≤ 200 (ln N + 1)²`. -/
theorem storedBits_ofN_le : ∀ᶠ N : ℕ in atTop,
    ((Params.ofN N).storedBits : ℝ) ≤ 200 * (log N + 1) ^ 2 := by
  filter_upwards [eventually_LargeN, eventually_gt_atTop Nalg,
    polylog_le_L13 (10 ^ 10) 3 (show (0 : ℝ) < 1 by norm_num)] with N hL hNa hpoly
  have hP : (Params.ofN N).Spec := Params.ofN_spec N hNa
  have hℓ : 10 ^ 4 ≤ log (N : ℝ) := hL.logN
  have hN0 : (0 : ℝ) < N := by
    have : (1 : ℝ) < N := by
      by_contra h; push Not at h
      have := log_nonpos (by positivity) h; linarith
    linarith
  have hK : 10 ^ 10 * (log (N : ℝ) + 1) ^ 3 ≤ (N : ℝ) := by
    have := hpoly; rw [one_mul] at this
    calc 10 ^ 10 * (log (N : ℝ) + 1) ^ 3 ≤ exp (Lambda13 (N : ℝ)) := this
      _ ≤ exp (log N) := exp_le_exp.2 (Lambda13_le_log (by linarith))
      _ = N := exp_log hN0
  exact Params.storedBits_le_poly (P := Params.ofN N) hP hL hK (Params.ofN_rat_le hL hNa hK)


/-- **Step 2 (`SingleSplit`)** (PDF p. 45: "Each iteration of the outer-phase loop overwrites
its phase workspace"; p. 47: "Failed outer phases overwrite the same workspace"): the parameters,
the background thread and the held record of Definition 2.7 with the test bit
(`Params.storedBits`, `storedBits_ofN_le`) take `(ln N)^{O(1)} ≤ L_N(1/3, 1)`. -/
theorem singleSplitC_wsp_le (prim : Primitives) [StatedStepCosts prim.C] :
    ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → SSIn N → ∀ M, N ≤ M →
      wsp (prim.singleSplitC (prim.facBelow M) N) ≤ ENNReal.ofReal (L13 N 1) +
        wsp (PhaseC.phaseC prim (Params.ofN N) (prim.facBelow M)) := by
  obtain ⟨N₄, hV⟩ := valid_and_Kch_add_one_le
  have hpl := polylog_le_L13
    (2 * ((2 ^ 32 * ((prim.C : ℝ) + 1) + 3 * prim.C + 19) * 2 ^ (prim.C + 3)))
    (prim.C + 3) (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨N₅, h5⟩ := eventually_atTop.1 hpl
  obtain ⟨N₆, h6⟩ := eventually_atTop.1 (storedBits_ofN_le.and
    (polylog_le_L13 402 2 (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨max N₄ (max (max N₅ N₆) (Nalg + 1)), fun N hN hSS M hM => ?_⟩
  have hNalg := hSS.1
  have hvalid : (Params.ofN N).Valid :=
    (hV (Params.ofN N) (Params.ofN_spec N hNalg) (by show N₄ ≤ N; omega)).1
  set ph := PhaseC.phaseC prim (Params.ofN N) (prim.facBelow M)
  set a : ℕ := 2 ^ 32 * ((prim.C + 1) * lg N ^ 3) + ((Params.ofN N).storedBits + 1) +
    (prim.C + 6) * (N.size + 2)
  have hsp : ∀ ω, (prim.singleSplitC (prim.facBelow M) N).space ω ≤ (a : ℕ∞) + ph.worstSpace := by
    intro ω
    classical
    have hdet := prim.detB_paramsCoreC (N := N) (E := lg N)
      ⟨hNalg, one_le_lg N, LapCost.lt_two_pow_lg N⟩
    unfold Primitives.singleSplitC Primitives.paramsC
    refine Comp.space_bind_le (fun ω => ?_) (fun ω v hv ω' => ?_) ω
    · exact le_trans ((hdet.space ω).trans
        (by exact_mod_cast (show 2 ^ 32 * ((prim.C + 1) * lg N ^ 3) ≤ a by omega))) le_self_add
    · have : v = (Params.ofN N, true) := by
        rw [prim.out_paramsCoreC hNalg ω] at hv
        rw [← Option.some.inj hv]; simp [hvalid]
      subst this
      simp only [if_true]
      have hr := (raceAdmissible_race ph (prim.bgC N) ω').2.2
      have h1 : (⨆ j, ph.space (phaseCoins ω' j)) ≤ ph.worstSpace :=
        iSup_le fun j => le_iSup (fun ω => ph.space ω) _
      have h2 := space_bgC_le prim N ω'
      have hbits : Sized.bits (Params.ofN N, true) = (Params.ofN N).storedBits + 1 := rfl
      calc (Sized.bits (Params.ofN N, true) : ℕ∞) + (race ph (prim.bgC N)).space ω'
          ≤ (((Params.ofN N).storedBits + 1 : ℕ) : ℕ∞) +
              (ph.worstSpace + (((prim.C + 6) * (N.size + 2) : ℕ) : ℕ∞)) := by
            rw [hbits]
            gcongr
            exact hr.trans (add_le_add h1 h2)
        _ = (((Params.ofN N).storedBits + 1 : ℕ) : ℕ∞) +
              (((prim.C + 6) * (N.size + 2) : ℕ) + ph.worstSpace) := by
            rw [add_comm ph.worstSpace]
        _ ≤ (a : ℕ∞) + ph.worstSpace := by
            rw [← add_assoc]; gcongr
            exact_mod_cast (show (Params.ofN N).storedBits + 1 + (prim.C + 6) * (N.size + 2) ≤ a
              by omega)
  have hW : (prim.singleSplitC (prim.facBelow M) N).worstSpace ≤ (a : ℕ∞) + ph.worstSpace :=
    iSup_le hsp
  have ha : (a : ℝ) ≤ L13 N 1 := by
    have hlg := lg_le_two_log (show 1 ≤ N by omega)
    have hsz : (N.size : ℝ) ≤ lg N := by exact_mod_cast le_max_right 1 N.size
    set x : ℝ := 2 * (log N + 1)
    have hlN : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hx : 1 ≤ x := by simp only [x]; linarith
    have hx1 : x ≤ x ^ (prim.C + 3) := by
      calc x = x ^ 1 := (pow_one x).symm
        _ ≤ _ := pow_le_pow_right₀ hx (by omega)
    have h1 : (1 : ℝ) ≤ x ^ (prim.C + 3) := le_trans hx hx1
    have hlgx : (lg N : ℝ) ^ 3 ≤ x ^ (prim.C + 3) :=
      (pow_le_pow_left₀ (by positivity) hlg 3).trans (pow_le_pow_right₀ hx (by omega))
    have hC0 : (0 : ℝ) ≤ prim.C := by positivity
    obtain ⟨hsb, hsb2⟩ := h6 N (by omega)
    have hsbL : ((Params.ofN N).storedBits : ℝ) + 1 ≤ L13 N 1 / 2 := by
      have h402 : 402 * (log (N : ℝ) + 1) ^ 2 ≤ L13 N 1 := hsb2
      have h1 : (1 : ℝ) ≤ (log (N : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      linarith only [hsb, h402, h1]
    have hold : 2 ^ 32 * ((prim.C + 1) * (lg N : ℝ) ^ 3) + 1 + (prim.C + 6) * (N.size + 2)
        ≤ L13 N 1 / 2 := by
     calc 2 ^ 32 * (((prim.C : ℝ) + 1) * (lg N : ℝ) ^ 3) + 1 + (prim.C + 6) * (N.size + 2)
      _ ≤ 2 ^ 32 * ((prim.C + 1) * x ^ (prim.C + 3)) + x ^ (prim.C + 3) +
            (prim.C + 6) * (3 * x ^ (prim.C + 3)) := by
          have hs : (N.size : ℝ) + 2 ≤ 3 * x ^ (prim.C + 3) := by linarith
          have hc : ((prim.C : ℝ) + 1) * (lg N : ℝ) ^ 3 ≤ (prim.C + 1) * x ^ (prim.C + 3) :=
            mul_le_mul_of_nonneg_left hlgx (by positivity)
          have hc6 : ((prim.C : ℝ) + 6) * (N.size + 2) ≤ (prim.C + 6) * (3 * x ^ (prim.C + 3)) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
          linarith
      _ = (2 ^ 32 * ((prim.C : ℝ) + 1) + 3 * prim.C + 19) * x ^ (prim.C + 3) := by ring
      _ = (2 ^ 32 * ((prim.C : ℝ) + 1) + 3 * prim.C + 19) * 2 ^ (prim.C + 3) *
            (log N + 1) ^ (prim.C + 3) := by
          simp only [x, mul_pow]; ring
      _ ≤ L13 N 1 / 2 := by
          have := h5 N (by omega)
          rw [L13]; linarith
    have hae : (a : ℝ) =
        (2 ^ 32 * ((prim.C + 1) * (lg N : ℝ) ^ 3) + 1 + (prim.C + 6) * (N.size + 2)) +
        ((Params.ofN N).storedBits : ℝ) := by
      simp only [a]; push_cast; ring
    rw [hae]; linarith
  calc wsp (prim.singleSplitC (prim.facBelow M) N)
      ≤ (((a : ℕ∞) + ph.worstSpace : ℕ∞) : ℝ≥0∞) := by exact_mod_cast hW
    _ = (a : ℝ≥0∞) + wsp ph := by push_cast; rfl
    _ ≤ ENNReal.ofReal (L13 N 1) + wsp ph := by
        gcongr
        rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal ha

/-- **Step 2 recurrence** (PDF p. 47): `S(N) ≤ e^{37.6Λ} + S₁ + S₂` for large `N`. -/
theorem factorC_wsp_rec (hC : ClassicalInputs) (prim : Primitives) [StatedStepCosts prim.C] :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N → ∀ S₁ S₂ : ℝ, 0 ≤ S₁ → 0 ≤ S₂ →
      (∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ sqrt N / 2 → wsp (prim.factorC M) ≤ ENNReal.ofReal S₁) →
      (∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) →
        wsp (prim.factorC M) ≤ ENNReal.ofReal S₂) →
      wsp (prim.factorC N) ≤
        ENNReal.ofReal (exp (37.6 * Lam N) + exp (0 * Lam N) * S₁ + exp (0 * Lam N) * S₂) := by
  obtain ⟨N₁, hf⟩ := factorC_worstSpace_le_singleSplitC prim
  obtain ⟨N₂, hs⟩ := singleSplitC_wsp_le prim
  obtain ⟨N₃, hph⟩ := phaseC_wsp_le hC prim
  obtain ⟨N₅, he⟩ := eventually_atTop.1 eventually_exp_one_le_log
  set N₀ := max (max N₂ N₃) (max N₅ (Nalg + 1)) with hN₀
  obtain ⟨C₀, hC₀⟩ := hf N₀
  have habs : ∀ᶠ N : ℕ in atTop, L13 N 1 + (max C₀ 0 + (L13 N 1 + (L13 N 37.4 + 2))) ≤
      exp (37.6 * Lam N) := by
    filter_upwards [polylog_le_L13 (max C₀ 0 + 2) 0 (show (0 : ℝ) < 0.1 by norm_num),
      polylog_le_L13 5 0 (show (0 : ℝ) < 0.1 by norm_num), eventually_exp_one_le_log]
      with N h1 h2 he
    simp only [pow_zero, mul_one] at h1 h2
    rw [Lam_eq_Lambda13 he]
    unfold L13
    have hΛ : 0 ≤ Lambda13 N :=
      Lambda13_nonneg_of_one_le_log (le_trans (by linarith [add_one_le_exp (1 : ℝ)]) he)
    have e1 : exp (1 * Lambda13 N) ≤ exp (37.5 * Lambda13 N) := exp_le_exp.2 (by nlinarith)
    have e2 : exp (37.4 * Lambda13 N) ≤ exp (37.5 * Lambda13 N) := exp_le_exp.2 (by nlinarith)
    have e3 : exp (0.1 * Lambda13 N) ≤ exp (37.5 * Lambda13 N) := exp_le_exp.2 (by nlinarith)
    have e4 : exp (37.6 * Lambda13 N) = exp (0.1 * Lambda13 N) * exp (37.5 * Lambda13 N) := by
      rw [← exp_add]; ring_nf
    have e5 := exp_pos (37.5 * Lambda13 N)
    rw [e4]; nlinarith
  obtain ⟨N₆, h6⟩ := eventually_atTop.1 habs
  refine ⟨max (max N₀ N₁) N₆, fun N hN S₁ S₂ hS₁ hS₂ hb₁ hb₂ => ?_⟩
  have hNN₀ : N₀ < N := by omega
  have hN6 := h6 N (by omega)
  have key : (⨆ (N₂ : ℕ) (_ : N₀ < N₂ ∧ N₂ ≤ N ∧ SSIn N₂),
      wsp (prim.singleSplitC (prim.facBelow N₂) N₂)) ≤
      ENNReal.ofReal (L13 N 1 + (L13 N 37.4 + 2)) + ENNReal.ofReal S₁ + ENNReal.ofReal S₂ := by
    refine iSup₂_le fun N₂ ⟨hlt, hle, hSS⟩ => ?_
    have hN₂e : exp 1 ≤ log (N₂ : ℝ) := he N₂ (by omega)
    have hN₂1 : (1 : ℝ) ≤ N₂ := by exact_mod_cast (show 1 ≤ N₂ by omega)
    have hN₂N : (N₂ : ℝ) ≤ N := by exact_mod_cast hle
    have hsq : sqrt (N₂ : ℝ) / 2 < N₂ := by
      have : sqrt (N₂ : ℝ) ≤ N₂ := by
        rw [sqrt_le_left (by positivity)]; nlinarith
      linarith [sqrt_nonneg (N₂ : ℝ)]
    have hrt : (N₂ : ℝ) ^ ((1 : ℝ) / 10) < N₂ := by
      have h1 : (1 : ℝ) < N₂ := by
        have : (2 : ℝ) ≤ N₂ := by exact_mod_cast (show 2 ≤ N₂ by omega)
        linarith
      calc (N₂ : ℝ) ^ ((1 : ℝ) / 10) < (N₂ : ℝ) ^ (1 : ℝ) :=
            rpow_lt_rpow_of_exponent_lt h1 (by norm_num)
        _ = N₂ := rpow_one _
    have hfb : ∀ m : ℕ, (m : ℝ) < N₂ → prim.facBelow N₂ m = prim.factorC m := by
      intro m hm
      have : m < N₂ := by exact_mod_cast hm
      simp [Primitives.facBelow, this]
    have hphN₂ := hph N₂ (by omega) hSS (prim.facBelow N₂) (prim.ok_facBelow N₂)
      (fun (m : ℕ) hm2 hm => by
        rw [hfb m (lt_of_le_of_lt hm hsq)]
        exact prim.allOut_factorC (by omega)) S₁ S₂ hS₁ hS₂
      (fun (m : ℕ) hm2 hm => by
        rw [hfb m (lt_of_le_of_lt hm hsq)]
        exact hb₁ m hm2 (hm.trans (by gcongr)))
      (fun (m : ℕ) hm2 hm => by
        rw [hfb m (lt_of_le_of_lt hm hrt)]
        exact hb₂ m hm2 (hm.trans (rpow_le_rpow (by positivity) hN₂N (by norm_num))))
    calc wsp (prim.singleSplitC (prim.facBelow N₂) N₂)
        ≤ ENNReal.ofReal (L13 N₂ 1) +
            wsp (PhaseC.phaseC prim (Params.ofN N₂) (prim.facBelow N₂)) :=
          hs N₂ (by omega) hSS N₂ le_rfl
      _ ≤ ENNReal.ofReal (L13 N₂ 1) +
            (ENNReal.ofReal (L13 N₂ 37.4 + 2) + (ENNReal.ofReal S₁ + ENNReal.ofReal S₂)) := by
          gcongr
      _ ≤ ENNReal.ofReal (L13 N 1) +
            (ENNReal.ofReal (L13 N 37.4 + 2) + (ENNReal.ofReal S₁ + ENNReal.ofReal S₂)) := by
          gcongr
          · exact L13_le_L13 hN₂1 hN₂e hN₂N (by norm_num)
          · exact L13_le_L13 hN₂1 hN₂e hN₂N (by norm_num)
      _ = _ := by
          rw [ENNReal.ofReal_add (p := L13 N 1) (by unfold L13; positivity)
            (by unfold L13; positivity)]
          ring
  calc wsp (prim.factorC N)
      ≤ ENNReal.ofReal (L13 N 1) + (ENNReal.ofReal C₀ +
          ⨆ (N₂ : ℕ) (_ : N₀ < N₂ ∧ N₂ ≤ N ∧ SSIn N₂),
            wsp (prim.singleSplitC (prim.facBelow N₂) N₂)) := hC₀ N (by omega)
    _ ≤ ENNReal.ofReal (L13 N 1) + (ENNReal.ofReal (max C₀ 0) +
          (ENNReal.ofReal (L13 N 1 + (L13 N 37.4 + 2)) + ENNReal.ofReal S₁ +
            ENNReal.ofReal S₂)) := by
        gcongr; exact le_max_left _ _
    _ = ENNReal.ofReal (L13 N 1 + (max C₀ 0 + (L13 N 1 + (L13 N 37.4 + 2))))
          + ENNReal.ofReal S₁ + ENNReal.ofReal S₂ := by
        have hm : 0 ≤ max C₀ 0 := le_max_right _ _
        have h1 : 0 ≤ L13 N 1 := (exp_pos _).le
        have h2 : 0 ≤ L13 N 37.4 + 2 := by
          have := (exp_pos (37.4 * Lambda13 N)); unfold L13; linarith
        rw [ENNReal.ofReal_add h1 (add_nonneg hm (add_nonneg h1 h2)),
          ENNReal.ofReal_add hm (add_nonneg h1 h2)]
        ring
    _ ≤ ENNReal.ofReal (exp (37.6 * Lam N)) + ENNReal.ofReal S₁ + ENNReal.ofReal S₂ := by
        gcongr
    _ = _ := by
        simp only [zero_mul, exp_zero, one_mul]
        rw [ENNReal.ofReal_add (by positivity) hS₂, ENNReal.ofReal_add (by positivity) hS₁]

/-- **Proof of Theorem 1.1, Step 2** (PDF pp. 46–47): the worst-case workspace of
`Factor(N)` is `≤ L_N[1/3, 40]`: "strong induction on `N ≥ 2` gives `S_M(N) ≤ C_sp F₃₈(N)`,
proving `S_M(N) ≤ L_N[1/3, 38] ≤ L_N[1/3, 40]`." -/
theorem factorC_worstSpace_leL13 (hC : ClassicalInputs) (prim : Primitives)
    [StatedStepCosts prim.C] :
    LeL13 (fun N => ((prim.factorC N).worstSpace : ℝ≥0∞)) 40 := by
  obtain ⟨N₀, hrec⟩ := factorC_wsp_rec hC prim
  exact (LeL13_of_rec (fun N => wsp (prim.factorC N)) (factorC_wsp_lt_top prim) 38 37.6 0 0 le_rfl
    (by norm_num) space_constants_close.1 space_constants_close.2 N₀ hrec).mono
    (show (38 : ℝ) ≤ 40 by norm_num) (Filter.Eventually.of_forall fun _ => le_rfl)

end IntegerFactorization
