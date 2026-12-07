module

public import IntegerFactorization.Sec6.RaceC

@[expose] public section

/-!
# Expected time of the race: Wald's identity and "× 2" (proof of Theorem 1.1, Step 4, PDF p. 49)

PDF p. 49: "Multiplying by 2 for step-for-step interleaving with background trial division and by
at most 3 expected outer phases (Wald's identity) yields `E[T_SingleSplit(N)] ≤ 6 C_time …`."

The outer phases read independent coin streams (`phaseCoins ω j`, the coin split of `bind`), so
the foreground loop is a sequence of independent trials. If one phase fails (returns no divisor)
with probability `≤ f < 1`, the expected foreground time is at most `E[phase time] / (1 − f)`
(`lintegral_loopTime_le`, Wald's identity in the form the paper uses), and every admissible race
has expected time at most twice that (`expTime_race_le`). With success probability `> 1/3`
(Step 3), `1/(1 − f) < 3`.
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal

variable {α : Type}

/-- `E[f(evens ω) · g(odds ω)] = E[f] · E[g]`: the two halves of the coin split are independent
fair-coin streams (`measurePreserving_coinSplit`). -/
theorem lintegral_evens_mul_odds {f g : (ℕ → Bool) → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) :
    ∫⁻ ω, f (evens ω) * g (odds ω) ∂coinMeasure =
      (∫⁻ ω, f ω ∂coinMeasure) * ∫⁻ ω, g ω ∂coinMeasure := by
  have hF : Measurable fun p : (ℕ → Bool) × (ℕ → Bool) => f p.1 * g p.2 :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  calc ∫⁻ ω, f (evens ω) * g (odds ω) ∂coinMeasure
      = ∫⁻ p, f p.1 * g p.2 ∂(coinMeasure.prod coinMeasure) :=
        measurePreserving_coinSplit.lintegral_comp hF
    _ = _ := lintegral_prod_mul hf.aemeasurable hg.aemeasurable

theorem phaseCoins_zero (ω : ℕ → Bool) : phaseCoins ω 0 = evens ω := rfl

theorem phaseCoins_succ (ω : ℕ → Bool) (j : ℕ) : phaseCoins ω (j + 1) = phaseCoins (odds ω) j := by
  simp only [phaseCoins, Function.iterate_succ_apply]

variable (phase : Comp (Option α))

/-- The time of one phase, in `ℝ≥0∞`. -/
noncomputable def phT (ω : ℕ → Bool) : ℝ≥0∞ := (phase.time ω : ℝ≥0∞)

open Classical in
/-- `1` if the phase returns no divisor on `ω`, else `0`. -/
noncomputable def phF (ω : ℕ → Bool) : ℝ≥0∞ := if ∃ d, phase.out ω = some (some d) then 0 else 1

/-- The first `n` terms of the foreground loop's time: `Σ_{j<n} T_j · ∏_{i<j} F_i`. -/
noncomputable def loopSum : ℕ → (ℕ → Bool) → ℝ≥0∞
  | 0, _ => 0
  | n + 1, ω => phT phase (evens ω) + phF phase (evens ω) * loopSum n (odds ω)

/-- Probability-style weight `∏_{j<n} F_j`: the first `n` phases all fail. -/
noncomputable def failAll : ℕ → (ℕ → Bool) → ℝ≥0∞
  | 0, _ => 1
  | n + 1, ω => phF phase (evens ω) * failAll n (odds ω)

variable {phase}

theorem measurable_phT (hp : phase.Meas) : Measurable (phT phase) := hp.measurable_time

theorem measurable_phF (hp : phase.Meas) : Measurable (phF phase) := by
  classical
  have : MeasurableSet {ω | ∃ d, phase.out ω = some (some d)} :=
    (show CMeas phase from hp).measurableSet fun v => ∃ d, v.map (·.1) = some (some d)
  exact Measurable.ite this measurable_const measurable_const

theorem measurable_loopSum (hp : phase.Meas) : ∀ n, Measurable (loopSum phase n)
  | 0 => measurable_const
  | n + 1 => ((measurable_phT hp).comp measurable_evens).add
      (((measurable_phF hp).comp measurable_evens).mul
        ((measurable_loopSum hp n).comp measurable_odds))

theorem measurable_failAll (hp : phase.Meas) : ∀ n, Measurable (failAll phase n)
  | 0 => measurable_const
  | n + 1 => ((measurable_phF hp).comp measurable_evens).mul
      ((measurable_failAll hp n).comp measurable_odds)

/-- `E[∏_{j<n} F_j] = P(fail)^n`. -/
theorem lintegral_failAll (hp : phase.Meas) : ∀ n,
    ∫⁻ ω, failAll phase n ω ∂coinMeasure = (∫⁻ ω, phF phase ω ∂coinMeasure) ^ n
  | 0 => by simp [failAll]
  | n + 1 => by
    simp only [failAll]
    rw [lintegral_evens_mul_odds (measurable_phF hp) (measurable_failAll hp n),
      lintegral_failAll hp n, pow_succ, mul_comm]

/-- **Wald, finite form**: `E[Σ_{j<n} T_j ∏_{i<j} F_i] ≤ E[T] · Σ_{i<n} f^i`. -/
theorem lintegral_loopSum_le (hp : phase.Meas) : ∀ n,
    ∫⁻ ω, loopSum phase n ω ∂coinMeasure ≤
      (∫⁻ ω, phT phase ω ∂coinMeasure) *
        ∑ i ∈ Finset.range n, (∫⁻ ω, phF phase ω ∂coinMeasure) ^ i
  | 0 => by simp [loopSum]
  | n + 1 => by
    simp only [loopSum]
    rw [lintegral_add_left (f := fun ω => phT phase (evens ω))
        ((measurable_phT hp).comp measurable_evens),
      lintegral_evens_mul_odds (measurable_phF hp) (measurable_loopSum hp n)]
    have h1 : ∫⁻ ω, phT phase (evens ω) ∂coinMeasure = ∫⁻ ω, phT phase ω ∂coinMeasure := by
      have := lintegral_evens_mul_odds (measurable_phT hp) (measurable_const (a := (1 : ℝ≥0∞)))
      simpa using this
    rw [h1]
    set T := ∫⁻ ω, phT phase ω ∂coinMeasure
    set F := ∫⁻ ω, phF phase ω ∂coinMeasure
    have key : F * ∫⁻ ω, loopSum phase n ω ∂coinMeasure ≤
        T * ∑ i ∈ Finset.range n, F ^ (i + 1) := by
      calc F * ∫⁻ ω, loopSum phase n ω ∂coinMeasure
          ≤ F * (T * ∑ i ∈ Finset.range n, F ^ i) := mul_le_mul' le_rfl (lintegral_loopSum_le hp n)
        _ = T * ∑ i ∈ Finset.range n, F ^ (i + 1) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
    calc T + F * ∫⁻ ω, loopSum phase n ω ∂coinMeasure
        ≤ T + T * ∑ i ∈ Finset.range n, F ^ (i + 1) := add_le_add le_rfl key
      _ = T * ∑ i ∈ Finset.range (n + 1), F ^ i := by
          rw [Finset.sum_range_succ', pow_zero]; ring

/-- `loopSum` is monotone in `n`. -/
theorem loopSum_mono : ∀ n (ω : ℕ → Bool), loopSum phase n ω ≤ loopSum phase (n + 1) ω
  | 0, ω => by simp [loopSum]
  | n + 1, ω => by
    simp only [loopSum]
    gcongr
    exact loopSum_mono n (odds ω)

/-- On a coin sequence where phase `k` is the first to return a divisor, the foreground loop's
time is the `k + 1`-term sum. -/
theorem loopSum_of_first : ∀ (k : ℕ) (ω : ℕ → Bool),
    (∀ i < k, ¬ PhaseSucceeds phase ω i) →
      loopSum phase (k + 1) ω = ∑ j ∈ Finset.range (k + 1), phT phase (phaseCoins ω j)
  | 0, ω, _ => by simp [loopSum, phaseCoins_zero]
  | k + 1, ω, h => by
    have h0 : ¬ PhaseSucceeds phase ω 0 := h 0 (by omega)
    have hF : phF phase (evens ω) = 1 := by
      unfold phF
      rw [ite_eq_right]
      exact fun hd => h0 hd
    have hrest : ∀ i < k, ¬ PhaseSucceeds phase (odds ω) i := fun i hi hs =>
      h (i + 1) (by omega) (by unfold PhaseSucceeds at hs ⊢; rwa [phaseCoins_succ])
    rw [loopSum, hF, one_mul, loopSum_of_first k (odds ω) hrest, Finset.sum_range_succ' _ (k + 1)]
    simp only [phaseCoins_succ, phaseCoins_zero]
    ring

theorem failAll_of_none : ∀ (n : ℕ) (ω : ℕ → Bool), (∀ j, ¬ PhaseSucceeds phase ω j) →
    failAll phase n ω = 1
  | 0, ω, _ => rfl
  | n + 1, ω, h => by
    have hF : phF phase (evens ω) = 1 := by
      unfold phF; rw [ite_eq_right]; exact fun hd => h 0 hd
    rw [failAll, hF, one_mul]
    exact failAll_of_none n (odds ω) fun j hs =>
      h (j + 1) (by unfold PhaseSucceeds at hs ⊢; rwa [phaseCoins_succ])

/-- **Wald's identity** (PDF p. 49, "at most 3 expected outer phases (Wald's identity)"): if one
phase fails with probability `≤ f < 1`, the expected time of the foreground loop is at most
`E[phase time] / (1 − f)`. -/
theorem lintegral_loopTime_le (hp : phase.Meas) {f : ℝ≥0∞}
    (hf : ∫⁻ ω, phF phase ω ∂coinMeasure ≤ f) (hf1 : f < 1) :
    ∫⁻ ω, (loopTime phase ω : ℝ≥0∞) ∂coinMeasure ≤ phase.expTime * (1 - f)⁻¹ := by
  -- the coin sequences on which no phase succeeds are null
  have hnull : coinMeasure {ω | ∀ j, ¬ PhaseSucceeds phase ω j} = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) bot_le
    have hlim : Filter.Tendsto (fun n => f ^ n) Filter.atTop (nhds 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hf1
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (by exact_mod_cast hε))).exists
    calc coinMeasure {ω | ∀ j, ¬ PhaseSucceeds phase ω j}
        ≤ ∫⁻ ω, failAll phase n ω ∂coinMeasure := by
          rw [← lintegral_indicator_one₀ (by
            refine MeasurableSet.nullMeasurableSet ?_
            have : ∀ j, MeasurableSet {ω | PhaseSucceeds phase ω j} := fun j =>
              (cmeas_phaseRun hp j).measurableSet fun v => ∃ d, v.map (·.1) = some (some d)
            simp only [Set.ofPred_forall]
            exact MeasurableSet.iInter fun j => by
              simpa only [Set.compl_ofPred] using (this j).compl)]
          refine lintegral_mono fun ω => ?_
          by_cases hω : ∀ j, ¬ PhaseSucceeds phase ω j
          · rw [Set.indicator_of_mem (by exact hω), failAll_of_none n ω hω]; rfl
          · rw [Set.indicator_of_notMem (by exact hω)]; exact bot_le
      _ = (∫⁻ ω, phF phase ω ∂coinMeasure) ^ n := lintegral_failAll hp n
      _ ≤ f ^ n := by gcongr
      _ ≤ 0 + ε := by rw [zero_add]; exact hn.le
  -- off that null set, `loopTime ≤ ⨆ n, loopSum n`
  have hae : ∀ᵐ ω ∂coinMeasure, (loopTime phase ω : ℝ≥0∞) ≤ ⨆ n, loopSum phase n ω := by
    refine (measure_eq_zero_iff_ae_notMem.1 hnull).mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at hω
    have hex : ∃ j, PhaseSucceeds phase ω j := hω
    classical
    have hk : firstSuccess phase ω = some (Nat.find hex) := by
      simp [firstSuccess, hex]
    rw [loopTime, hk]
    refine le_trans (le_of_eq ?_) (le_iSup _ (Nat.find hex + 1))
    rw [loopSum_of_first _ ω fun i hi => Nat.find_min hex hi]
    exact map_sum ENat.toENNRealRingHom _ _
  calc ∫⁻ ω, (loopTime phase ω : ℝ≥0∞) ∂coinMeasure
      ≤ ∫⁻ ω, ⨆ n, loopSum phase n ω ∂coinMeasure := lintegral_mono_ae hae
    _ = ⨆ n, ∫⁻ ω, loopSum phase n ω ∂coinMeasure :=
        lintegral_iSup (measurable_loopSum hp) fun m n hmn ω => by
          induction hmn with
          | refl => exact le_rfl
          | step _ ih => exact ih.trans (loopSum_mono _ ω)
    _ ≤ phase.expTime * (1 - f)⁻¹ := by
        refine iSup_le fun n => (lintegral_loopSum_le hp n).trans ?_
        gcongr
        · exact le_rfl
        · calc ∑ i ∈ Finset.range n, (∫⁻ ω, phF phase ω ∂coinMeasure) ^ i
              ≤ ∑ i ∈ Finset.range n, f ^ i := by gcongr
            _ ≤ ∑' i, f ^ i := sum_le_tsum (Finset.range n)
            _ = (1 - f)⁻¹ := ENNReal.tsum_geometric f

/-- **Expected time of an admissible race** (PDF p. 49: "Multiplying by 2 for step-for-step
interleaving with background trial division and by at most 3 expected outer phases (Wald's
identity)"): at most `2 · E[phase time] / (1 − f)`. -/
theorem expTime_race_le {b r : Comp α} (hr : RaceAdmissible phase b r) (hp : phase.Meas)
    {f : ℝ≥0∞} (hf : ∫⁻ ω, phF phase ω ∂coinMeasure ≤ f) (hf1 : f < 1) :
    r.expTime ≤ 2 * (phase.expTime * (1 - f)⁻¹) := by
  calc r.expTime = ∫⁻ ω, (r.time ω : ℝ≥0∞) ∂coinMeasure := rfl
    _ ≤ ∫⁻ ω, 2 * (loopTime phase ω : ℝ≥0∞) ∂coinMeasure := by
        refine lintegral_mono fun ω => ?_
        rw [(hr ω).2.1]
        have : (2 * min (loopTime phase ω) (b.time ω) : ℕ∞) ≤ 2 * loopTime phase ω := by
          gcongr; exact min_le_left _ _
        calc ((2 * min (loopTime phase ω) (b.time ω) : ℕ∞) : ℝ≥0∞)
            ≤ ((2 * loopTime phase ω : ℕ∞) : ℝ≥0∞) := by exact_mod_cast this
          _ = 2 * (loopTime phase ω : ℝ≥0∞) := by push_cast; rfl
    _ = 2 * ∫⁻ ω, (loopTime phase ω : ℝ≥0∞) ∂coinMeasure :=
        lintegral_const_mul' _ _ (by norm_num)
    _ ≤ 2 * (phase.expTime * (1 - f)⁻¹) := by gcongr; exact lintegral_loopTime_le hp hf hf1

end IntegerFactorization
