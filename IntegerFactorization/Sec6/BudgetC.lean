import IntegerFactorization.Sec6.FactorC
import IntegerFactorization.Sec6.PhaseCostC
import IntegerFactorization.Sec6.SpaceFinC
import IntegerFactorization.Sec6.FactorCostC
import IntegerFactorization.Sec6.WaldC
import IntegerFactorization.Asymptotics
import IntegerFactorization.Sec6.LapSamplerCost
import IntegerFactorization.Sec6.CharCostL
import IntegerFactorization.Asymp.LNotation

/-!
# Steps 2 and 4 of the proof of Theorem 1.1 over `Comp` (PDF pp. 46–49)

* `step_6_4`: "Strong-induction expected runtime bound `E_ω[T_M(N; ω)] ≤ L_N[1/3, 105]`"
  (PDF pp. 48–49);
* `step_6_2`: "Deterministic workspace bound `S_M(N) ≤ L_N[1/3, 40]`" (PDF pp. 46–47).

Step 4 follows the paper's argument (PDF pp. 48–49):
| step | paper | bound |
|---|---|---|
| `step_6_4_factorC` | Step 4 ¶2 (worklist) | `L(19) + 2 log₂N · (C₀ + max E[T_SingleSplit(N₂)])` |
| `step_6_4_singleSplitC` | Step 4 ¶3 ("× 2", Wald, Step 3) | `L(1) + 6 · E[T_phase(N)]` |
| `step_6_4_phaseC` | Step 4 bullets | `L(55.1) + L(21.2) S₁ + L(23.3) S₂` |
with `S₁` a bound on `E[T(M)]` for `2 ≤ M ≤ √N/2` (the `2 M_cap ≤ L(21.15)` calls of Step 3(b))
and `S₂` for `2 ≤ M ≤ N^{1/10}` (the `2 r₀ M_cap · e^{(ln ln N)²} · T_try · (r + 3) ≤ L(23.3)`
calls in the descent trees). The non-recursive part `L(55.1)` is Steps 1–2 `L(37)`, Gaussian
elimination `L(55)`, Lemma 5.2 `L(38)`, `Y, Z, gcd` `L(19)`. The recurrence closes:
`55.3 < 105`, `21.4 + 105·2^{-1/3} < 105`, `23.5 + 105·10^{-1/3} < 105`.

All of these are proved (no `sorry`); `step_6_4_phaseC` and the space of one phase come from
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

theorem exp_loglog_sq_mono {x y : ℝ} (hx1 : 1 ≤ x) (hx : exp 1 ≤ log x) (hxy : x ≤ y) :
    exp (log (log x) ^ 2) ≤ exp (log (log y) ^ 2) := by
  have hl : 0 < log x := lt_of_lt_of_le (exp_pos 1) hx
  have h1 : log x ≤ log y := log_le_log (by linarith) hxy
  have h0 : 0 ≤ log (log x) := log_nonneg (le_trans (by linarith [add_one_le_exp (1 : ℝ)]) hx)
  have h2 : log (log x) ≤ log (log y) := log_le_log hl h1
  exact exp_le_exp.2 (pow_le_pow_left₀ h0 h2 2)

/-- `(log₂ x)^K ≤ L_N[1/3, δ]` uniformly for `2 ≤ x ≤ N`, eventually in `N`. -/
theorem logb_rpow_le_L13 (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℕ, 2 ≤ x → x ≤ N → logb 2 (x : ℝ) ^ K ≤ exp (δ * Lambda13 N) := by
  set k := ⌈max K 0⌉₊
  filter_upwards [polylog_le_L13 (2 ^ k) k hδ] with N hN x hx hxN
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hxN' : (x : ℝ) ≤ N := by exact_mod_cast hxN
  have hx1 : 1 ≤ logb 2 (x : ℝ) := by
    rw [le_logb_iff_rpow_le one_lt_two (by linarith)]; simpa using hx2
  have hl2 := Real.log_two_gt_d9
  have hlN : logb 2 (x : ℝ) ≤ 2 * (log N + 1) := by
    have hlx : log (x : ℝ) ≤ log N := log_le_log (by linarith) hxN'
    have hl0 : 0 ≤ log (x : ℝ) := log_nonneg (by linarith)
    rw [logb, div_le_iff₀ (by linarith)]
    nlinarith
  calc logb 2 (x : ℝ) ^ K ≤ logb 2 (x : ℝ) ^ (k : ℝ) :=
        rpow_le_rpow_of_exponent_le hx1 (le_trans (le_max_left _ _) (Nat.le_ceil _))
    _ = logb 2 (x : ℝ) ^ k := rpow_natCast _ _
    _ ≤ (2 * (log N + 1)) ^ k := pow_le_pow_left₀ (by linarith) hlN k
    _ = 2 ^ k * (log N + 1) ^ k := mul_pow _ _ _
    _ ≤ _ := hN


/-! ### Closing the induction -/

/-- A finite-valued (for `N ≥ 2`) cost function satisfying a recurrence of the form
`strong_induction_closure3` is `L_N[1/3, c]`. -/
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
  obtain ⟨C, hC⟩ := strong_induction_closure3 (fun N => (T N).toReal)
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

theorem Primitives.ok_facBelow (prim : Primitives) (N m : ℕ) : (prim.facBelow N m).Ok := by
  unfold Primitives.facBelow
  split_ifs
  · exact prim.ok_factorC m
  · exact Comp.ok_pure _

/-! ### Step 4 -/

/-- **T6.4 step (one outer phase)** (PDF pp. 48–49): "Uniformly over all tuples
`(g₀, g₁, f₁, f₂)`, one outer phase of `SingleSplit(N)` has expected cost: Steps 1 and 2 …
`≤ L_N(1/3, 37)`; Step 3 (smooth-ratio calls): At most `M_cap ≤ L_N(1/3, 21.15)` iterations,
each calling `Factor` on at most two integers in `[2, ⌊½√N⌋]` …; Step 3 (descent trees): At most
`2 r₀ M_cap` calls to `DescentTree`, each visiting at most `exp((ln ln N)²)` nodes
(Lemma 4.6(1)), running at most `T_try ≤ L_N(1/3, 2.05)` trials per node, and calling `Factor`
on at most `r + 3 ≤ ln ln N` integers in `[2, N^{1/10}]` per trial …; Steps 4 and 5: Gaussian
elimination takes `O(R_tot³) ≤ L_N(1/3, 55)`, at most 14 invocations of Lemma 5.2 take
`≤ L_N(1/3, 38)`, and evaluating `Y, Z, gcd(Z − Y, N)` takes `≤ L_N(1/3, 19)`." -/
theorem step_6_4_phaseC (hC : ClassicalInputs) (prim : Primitives) :
    ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → SSIn N →
      ∀ fac : ℕ → Comp (List (ℕ × ℕ)), (∀ m, (fac m).Ok) →
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ sqrt N / 2 → (fac m).AllOut (· = facList m)) →
        ∀ S₁ S₂ : ℝ, 0 ≤ S₁ → 0 ≤ S₂ →
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ sqrt N / 2 → (fac m).expTime ≤ ENNReal.ofReal S₁) →
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) →
          (fac m).expTime ≤ ENNReal.ofReal S₂) →
        (PhaseC.phaseC prim (Params.stage4 N) fac).expTime ≤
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

/-- **T6.4 step (`SingleSplit`)** (PDF p. 49): "Multiplying by 2 for step-for-step interleaving
with background trial division and by at most 3 expected outer phases (Wald's identity)"; the
parameters and `ParamsValid(N)` cost `(ln N)^{O(1)} ≤ L_N(1/3, 1)` (Lemma 2.8). -/
theorem step_6_4_singleSplitC (hC : ClassicalInputs) (prim : Primitives) :
    ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → SSIn N → ∀ M, N ≤ M →
      (prim.singleSplitC (prim.facBelow M) N).expTime ≤ ENNReal.ofReal (L13 N 1) +
        6 * (PhaseC.phaseC prim (Params.stage4 N) (prim.facBelow M)).expTime := by
  obtain ⟨N₃, h3⟩ := step_6_3 hC prim
  obtain ⟨N₄, hV⟩ := lemma_2_8_valid
  have hpl := polylog_le_L13 ((prim.C : ℝ) * 2 ^ prim.C) prim.C (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨N₅, h5⟩ := eventually_atTop.1 hpl
  refine ⟨max (max N₃ N₄) (max N₅ (Nalg + 1)), fun N hN hSS M hM => ?_⟩
  obtain ⟨hNalg, hodd, hnp, hpp, hB⟩ := hSS
  have hspec := Params.stage4_spec N hNalg
  have hvalid : (Params.stage4 N).Valid := (hV (Params.stage4 N) hspec (by
    show N₄ ≤ N; omega)).1
  set ph := PhaseC.phaseC prim (Params.stage4 N) (prim.facBelow M)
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
  have hpoly : ((prim.C * lg N ^ prim.C : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (L13 N 1) := by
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
    have hreal : ((prim.C * lg N ^ prim.C : ℕ) : ℝ) ≤ L13 N 1 := by
      have hc : ((prim.C * lg N ^ prim.C : ℕ) : ℝ) = (prim.C : ℝ) * (lg N : ℝ) ^ prim.C := by
        push_cast; ring
      rw [hc]
      calc (prim.C : ℝ) * (lg N : ℝ) ^ prim.C ≤ prim.C * (2 * (log N + 1)) ^ prim.C := by
            gcongr
        _ = prim.C * 2 ^ prim.C * (log N + 1) ^ prim.C := by rw [mul_pow]; ring
        _ ≤ exp (1 * Lambda13 N) := h5 N (by omega)
        _ = L13 N 1 := rfl
    exact le_trans (le_of_eq (ENNReal.ofReal_natCast _).symm) (ENNReal.ofReal_le_ofReal hreal)
  unfold Primitives.singleSplitC
  refine (Comp.expTime_bind_le (prim.ok_polyLogC _ _).1 (fun v => ?_)
    (A := ENNReal.ofReal (L13 N 1)) (B := 2 * (ph.expTime * 3)) ?_ fun ω v hv => ?_).trans ?_
  · split
    · exact meas_race hph.1 (prim.ok_bgC N).1
    · exact (prim.ok_minDivC N).1
  · refine (Comp.expTime_le_of_time_le (t := ((prim.C * lg N ^ prim.C : ℕ) : ℕ∞))
      fun ω => ?_).trans ?_
    · simp [Primitives.polyLogC, Comp.time, Comp.charge]
    · rw [ENat.toENNReal_coe]; exact hpoly
  · have : v = true := by
      simp only [Primitives.polyLogC, Comp.out, Comp.charge, Option.map_some,
        Option.some.injEq] at hv
      rw [← hv]; simpa using hvalid
    subst this
    exact hrace
  · rw [show 2 * (ph.expTime * 3) = 6 * ph.expTime by ring]

/-- **T6.4 step (worklist, `Factor` Steps 1–3)** (PDF p. 48): "`SingleSplit` is called at most
`Ω(N) − 1 < log₂ N` times, and at most `2Ω(N) − 1 < 2 log₂ N` worklist items are ever popped. …
Across all `< 2 log₂ N` worklist items, preprocessing, perfect-power tests, AKS certifications,
and trial divisions up to `B(N₂) ≤ 2B(N)` cost at most `L_N(1/3, 19)`, and calls to
`SingleSplit(N₂)` with `N₂ ≤ N₀` cost at most `C_time`." -/
theorem step_6_4_factorC (prim : Primitives) :
    ∃ N₁ : ℕ, ∀ N₀ : ℕ, ∃ C₀ : ℝ, ∀ N, max N₀ N₁ < N →
      (prim.factorC N).expTime ≤ ENNReal.ofReal (L13 N 19) +
        ENNReal.ofReal (2 * logb 2 N) * (ENNReal.ofReal C₀ +
          ⨆ (N₂ : ℕ) (_ : N₀ < N₂ ∧ N₂ ≤ N ∧ SSIn N₂),
            (prim.singleSplitC (prim.facBelow N₂) N₂).expTime) :=
  factorC_expTime_le prim

/-- The absorption inequalities behind `step_6_4_recC`. -/
theorem step_6_4_absorbC (C₀ : ℝ) (hC₀ : 0 ≤ C₀) : ∀ᶠ N : ℕ in atTop,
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

/-- **T6.4 recurrence** (PDF p. 49): for large `N`,
`E[T(N)] ≤ e^{55.3Λ} + e^{21.4Λ} S₁ + e^{23.5Λ} S₂` with `S₁`, `S₂` bounds on `E[T(M)]` for
`M ≤ √N/2`, resp. `M ≤ N^{1/10}`. -/
theorem step_6_4_recC (hC : ClassicalInputs) (prim : Primitives) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N → ∀ S₁ S₂ : ℝ, 0 ≤ S₁ → 0 ≤ S₂ →
      (∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ sqrt N / 2 → (prim.factorC M).expTime ≤ ENNReal.ofReal S₁) →
      (∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) →
        (prim.factorC M).expTime ≤ ENNReal.ofReal S₂) →
      (prim.factorC N).expTime ≤
        ENNReal.ofReal (exp (55.3 * Lam N) + exp (21.4 * Lam N) * S₁ +
          exp (23.5 * Lam N) * S₂) := by
  obtain ⟨N₁, hf⟩ := step_6_4_factorC prim
  obtain ⟨N₂, hs⟩ := step_6_4_singleSplitC hC prim
  obtain ⟨N₃, hph⟩ := step_6_4_phaseC hC prim
  obtain ⟨N₅, he⟩ := eventually_atTop.1 eventually_exp_one_le_log
  set N₀ := max (max N₂ N₃) (max N₅ (Nalg + 1)) with hN₀
  obtain ⟨C₀, hC₀⟩ := hf N₀
  set C₀' := max C₀ 0
  obtain ⟨N₆, h6⟩ := eventually_atTop.1 (step_6_4_absorbC C₀' (le_max_right _ _))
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
            6 * (PhaseC.phaseC prim (Params.stage4 N₂) (prim.facBelow N₂)).expTime :=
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

/-- **T6.4** (proof of Theorem 1.1, Step 4, PDF pp. 48–49): the expected time of `Factor(N)` is
`≤ L_N[1/3, 105]`. "We prove `E_ω[T_M(N; ω)] ≤ C_time (log₂ N) F₁₀₄(N)` by strong induction on
`N`"; here the strong induction is `LeL13_of_rec` with the recurrence `step_6_4_recC`. -/
theorem step_6_4 (hC : ClassicalInputs) (prim : Primitives) :
    LeL13 (fun N => (prim.factorC N).expTime) 105 := by
  obtain ⟨N₀, hrec⟩ := step_6_4_recC hC prim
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

/-- **T6.2 step (finiteness)** (PDF p. 47: "`C_sp := max(1, max_{2≤M≤N₀} S_M(M))` (finite and
effective by Step 1)"): the worst-case workspace of `Factor(N)` is finite for every `N ≥ 2`. -/
theorem step_6_2_finite (prim : Primitives) :
    ∀ N, 2 ≤ N → wsp (prim.factorC N) < ⊤ := fun N _ => by
  have := prim.worstSpace_factorC_lt_top N
  exact ENat.toENNReal_lt_top.2 this

/-- **T6.2 step (one outer phase)** (PDF p. 47): "Step 1 uses `(ln N)^{O(1)}` space; Step 2 uses
`O(dB ln N) + L_N(1/3, 4) ≤ L_N(1/3, 19)` space (Lemma 5.1(3)). Step 3 stores at most
`R_tot ≤ 4dB ≤ L_N(1/3, 18.1)` accepted relations … totaling `O(R_tot² ln N) ≤ L_N(1/3, 37)` bits.
Each `DescentTree` call uses stack depth `≤ ⌈J/2⌉` with `O(ln N)` bits per frame, overwritten
between calls. Step 4 performs Gaussian elimination in `O(R_tot²) ≤ L_N(1/3, 37)` space and calls
Lemma 5.2 … in space `≤ L_N(1/3, 19)`. … every recursive call `Factor(M)` satisfies
`2 ≤ M ≤ ⌊½√N⌋` and reuses a single recursive tape segment"; the `Factor` calls of the descent
trees are on `M ≤ N^{1/10}`. -/
theorem step_6_2_phaseC (hC : ClassicalInputs) (prim : Primitives) :
    ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → SSIn N →
      ∀ fac : ℕ → Comp (List (ℕ × ℕ)), (∀ m, (fac m).Ok) →
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ sqrt N / 2 → (fac m).AllOut (· = facList m)) →
        ∀ S₁ S₂ : ℝ, 0 ≤ S₁ → 0 ≤ S₂ →
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ sqrt N / 2 → wsp (fac m) ≤ ENNReal.ofReal S₁) →
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) → wsp (fac m) ≤ ENNReal.ofReal S₂) →
        wsp (PhaseC.phaseC prim (Params.stage4 N) fac) ≤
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
  calc wsp (PhaseC.phaseC prim (Params.stage4 N) fac)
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

theorem lg_le_two_log {N : ℕ} (hN : 1 ≤ N) : (lg N : ℝ) ≤ 2 * (log N + 1) := by
  have hlg := lg_le_log N hN
  have hl2 : (1 / 2 : ℝ) < log 2 := by have := Real.log_two_gt_d9; linarith
  have hlN : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN)
  refine hlg.trans ?_
  have h2 : (0 : ℝ) < log 2 := by linarith
  have e : log (N : ℝ) / log 2 + 1 = (log N + log 2) / log 2 := by field_simp
  rw [e, div_le_iff₀ h2]
  have hl2' : log 2 < (1 : ℝ) := by have := Real.log_two_lt_d9; linarith
  nlinarith only [mul_nonneg hlN (by linarith : (0 : ℝ) ≤ 2 * log 2 - 1), h2, hl2']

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

/-- **T6.2 step (`SingleSplit`)** (PDF p. 45: "Each iteration of the outer-phase loop overwrites
its phase workspace"; p. 47: "Failed outer phases overwrite the same workspace"): the parameters,
the background thread and the held test bit take `(ln N)^{O(1)} ≤ L_N(1/3, 1)`. -/
theorem step_6_2_singleSplitC (prim : Primitives) :
    ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → SSIn N → ∀ M, N ≤ M →
      wsp (prim.singleSplitC (prim.facBelow M) N) ≤ ENNReal.ofReal (L13 N 1) +
        wsp (PhaseC.phaseC prim (Params.stage4 N) (prim.facBelow M)) := by
  obtain ⟨N₄, hV⟩ := lemma_2_8_valid
  have hpl := polylog_le_L13 ((4 * (prim.C : ℝ) + 19) * 2 ^ (prim.C + 1)) (prim.C + 1)
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨N₅, h5⟩ := eventually_atTop.1 hpl
  refine ⟨max N₄ (max N₅ (Nalg + 1)), fun N hN hSS M hM => ?_⟩
  have hNalg := hSS.1
  have hvalid : (Params.stage4 N).Valid :=
    (hV (Params.stage4 N) (Params.stage4_spec N hNalg) (by show N₄ ≤ N; omega)).1
  set ph := PhaseC.phaseC prim (Params.stage4 N) (prim.facBelow M)
  set a : ℕ := prim.C * lg N ^ prim.C + 1 + (prim.C + 6) * (N.size + 2)
  have hsp : ∀ ω, (prim.singleSplitC (prim.facBelow M) N).space ω ≤ (a : ℕ∞) + ph.worstSpace := by
    intro ω
    unfold Primitives.singleSplitC
    refine Comp.space_bind_le (fun ω => ?_) (fun ω v hv ω' => ?_) ω
    · simp only [Primitives.polyLogC, Comp.space, Comp.charge, Option.elim_some]
      exact le_trans (by exact_mod_cast (show prim.C * lg N ^ prim.C ≤ a by omega)) le_self_add
    · have : v = true := by
        simp only [Primitives.polyLogC, Comp.out, Comp.charge, Option.map_some,
          Option.some.injEq] at hv
        rw [← hv]; simpa using hvalid
      subst this
      simp only [if_true]
      have hr := (raceAdmissible_race ph (prim.bgC N) ω').2.2
      have h1 : (⨆ j, ph.space (phaseCoins ω' j)) ≤ ph.worstSpace :=
        iSup_le fun j => le_iSup (fun ω => ph.space ω) _
      have h2 := space_bgC_le prim N ω'
      calc (Sized.bits true : ℕ∞) + (race ph (prim.bgC N)).space ω'
          ≤ (1 : ℕ∞) + max ph.worstSpace (((prim.C + 6) * (N.size + 2) : ℕ) : ℕ∞) := by
            gcongr
            · rfl
            · exact hr.trans (max_le_max h1 h2)
        _ ≤ (1 : ℕ∞) + (((prim.C + 6) * (N.size + 2) : ℕ) + ph.worstSpace) := by
            gcongr; exact max_le le_add_self le_self_add
        _ ≤ (a : ℕ∞) + ph.worstSpace := by
            rw [← add_assoc]; gcongr
            exact_mod_cast (show 1 + (prim.C + 6) * (N.size + 2) ≤ a by omega)
  have hW : (prim.singleSplitC (prim.facBelow M) N).worstSpace ≤ (a : ℕ∞) + ph.worstSpace :=
    iSup_le hsp
  have ha : (a : ℝ) ≤ L13 N 1 := by
    have hlg := lg_le_two_log (show 1 ≤ N by omega)
    have hsz : (N.size : ℝ) ≤ lg N := by exact_mod_cast le_max_right 1 N.size
    set x : ℝ := 2 * (log N + 1)
    have hlN : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hx : 1 ≤ x := by simp only [x]; linarith
    have hpow : x ^ prim.C ≤ x ^ (prim.C + 1) := pow_le_pow_right₀ hx (by omega)
    have hx1 : x ≤ x ^ (prim.C + 1) := by
      calc x = x ^ 1 := (pow_one x).symm
        _ ≤ _ := pow_le_pow_right₀ hx (by omega)
    have h1 : (1 : ℝ) ≤ x ^ (prim.C + 1) := le_trans hx hx1
    have hlgx : (lg N : ℝ) ^ prim.C ≤ x ^ prim.C :=
      pow_le_pow_left₀ (by positivity) hlg _
    have hC0 : (0 : ℝ) ≤ prim.C := by positivity
    calc (a : ℝ) = prim.C * (lg N : ℝ) ^ prim.C + 1 + (prim.C + 6) * (N.size + 2) := by
          simp only [a]; push_cast; ring
      _ ≤ prim.C * x ^ (prim.C + 1) + x ^ (prim.C + 1) + (prim.C + 6) * (3 * x ^ (prim.C + 1)) := by
          have hs : (N.size : ℝ) + 2 ≤ 3 * x ^ (prim.C + 1) := by linarith
          have hc : (prim.C : ℝ) * (lg N : ℝ) ^ prim.C ≤ prim.C * x ^ (prim.C + 1) :=
            mul_le_mul_of_nonneg_left (hlgx.trans hpow) hC0
          have hc6 : ((prim.C : ℝ) + 6) * (N.size + 2) ≤ (prim.C + 6) * (3 * x ^ (prim.C + 1)) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
          linarith
      _ = (4 * prim.C + 19) * x ^ (prim.C + 1) := by ring
      _ = (4 * prim.C + 19) * 2 ^ (prim.C + 1) * (log N + 1) ^ (prim.C + 1) := by
          simp only [x, mul_pow]; ring
      _ ≤ exp (1 * Lambda13 N) := h5 N (by omega)
      _ = L13 N 1 := rfl
  calc wsp (prim.singleSplitC (prim.facBelow M) N)
      ≤ (((a : ℕ∞) + ph.worstSpace : ℕ∞) : ℝ≥0∞) := by exact_mod_cast hW
    _ = (a : ℝ≥0∞) + wsp ph := by push_cast; rfl
    _ ≤ ENNReal.ofReal (L13 N 1) + wsp ph := by
        gcongr
        rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal ha

/-- **T6.2 step (worklist)** (PDF p. 47): "In `Factor(N)` for `N > N₀`, the worklist `W` and
multiset `O` occupy `O((log₂ N)²)` bits, and each call to `SingleSplit(N₂)` overwrites the same
tape segment, using at most `C_sp` bits if `N₂ ≤ N₀` and at most `L_N(1/3, 37.4) +
max_{2≤M≤⌊½√N⌋} S_M(M)` bits if `N₀ < N₂ ≤ N`." -/
theorem step_6_2_factorC (prim : Primitives) :
    ∃ N₁ : ℕ, ∀ N₀ : ℕ, ∃ C₀ : ℝ, ∀ N, max N₀ N₁ < N →
      wsp (prim.factorC N) ≤ ENNReal.ofReal (L13 N 1) + (ENNReal.ofReal C₀ +
        ⨆ (N₂ : ℕ) (_ : N₀ < N₂ ∧ N₂ ≤ N ∧ SSIn N₂),
          wsp (prim.singleSplitC (prim.facBelow N₂) N₂)) :=
  factorC_worstSpace_le prim

/-- **T6.2 recurrence** (PDF p. 47): `S(N) ≤ e^{37.6Λ} + S₁ + S₂` for large `N`. -/
theorem step_6_2_recC (hC : ClassicalInputs) (prim : Primitives) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N → ∀ S₁ S₂ : ℝ, 0 ≤ S₁ → 0 ≤ S₂ →
      (∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ sqrt N / 2 → wsp (prim.factorC M) ≤ ENNReal.ofReal S₁) →
      (∀ M : ℕ, 2 ≤ M → (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) →
        wsp (prim.factorC M) ≤ ENNReal.ofReal S₂) →
      wsp (prim.factorC N) ≤
        ENNReal.ofReal (exp (37.6 * Lam N) + exp (0 * Lam N) * S₁ + exp (0 * Lam N) * S₂) := by
  obtain ⟨N₁, hf⟩ := step_6_2_factorC prim
  obtain ⟨N₂, hs⟩ := step_6_2_singleSplitC prim
  obtain ⟨N₃, hph⟩ := step_6_2_phaseC hC prim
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
            wsp (PhaseC.phaseC prim (Params.stage4 N₂) (prim.facBelow N₂)) :=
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

/-- **T6.2** (proof of Theorem 1.1, Step 2, PDF pp. 46–47): the worst-case workspace of
`Factor(N)` is `≤ L_N[1/3, 40]`: "strong induction on `N ≥ 2` gives `S_M(N) ≤ C_sp F₃₈(N)`,
proving `S_M(N) ≤ L_N[1/3, 38] ≤ L_N[1/3, 40]`." -/
theorem step_6_2 (hC : ClassicalInputs) (prim : Primitives) :
    LeL13 (fun N => ((prim.factorC N).worstSpace : ℝ≥0∞)) 40 := by
  obtain ⟨N₀, hrec⟩ := step_6_2_recC hC prim
  exact (LeL13_of_rec (fun N => wsp (prim.factorC N)) (step_6_2_finite prim) 38 37.6 0 0 le_rfl
    (by norm_num) space_constants_close.1 space_constants_close.2 N₀ hrec).mono
    (show (38 : ℝ) ≤ 40 by norm_num) (Filter.Eventually.of_forall fun _ => le_rfl)

end IntegerFactorization
