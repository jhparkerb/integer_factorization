import IntegerFactorization.Sec6.LapSamplerLaw
import IntegerFactorization.Sec6.Lemma46

/-!
# Lemma 4.2(2) for Lemma 4.6(2) and Step 1 of the proof of Theorem 6.3

* `palgDist`: `P_alg` (the law of the zero-error Las Vegas sampler, `Palg`) as a finite law on
  `L̃_N ∩ B̃`. `samplerLaw_palgDist`: it satisfies `SamplerLaw`, the conclusion of Lemma 4.2(2)
  that Lemma 4.6(2) takes ("draw `c̃⁽¹⁾, c̃⁽²⁾` independently from `P_alg` (Lemma 4.2(2))",
  PDF p. 39).
* The capped sampler (Definition 6.1 Step 1, PDF p. 45: "draw `c̃⁽¹⁾, c̃⁽²⁾` independently from
  `P_alg` via Lemma 4.2(2) (capping each LLL-box rejection loop at `⌈10(L̂₁+1)²⌉` proposals)")
  is accounted for as in the proof of Theorem 6.3, Step 3 (PDF p. 47): "By Lemmas 4.2(2), 4.3,
  and 4.6(2), Step 1 finishes without timeout and produces … with probability
  `≥ 9/10 · 9/10 − o(1)`". The `o(1)` of the two capped draws is `2 e^{−5(ln N)²}`:
  `lapSampler_expect_ge` (one draw) and `lapSampler_pair_ge` (two independent draws) bound the
  capped draws' success-weighted expectation of a `[0, 1]`-valued event below by its
  `P_alg`-expectation minus the timeout mass.
-/

namespace IntegerFactorization

open Real

namespace PolyCtx

variable (C : PolyCtx)

/-- **`P_alg` as a finite law** on `L̃_N ∩ B̃` (weights `P_alg(c̃)`). -/
noncomputable def palgDist : Dist C.Vec := ⟨C.LNBt.toList.map fun c => (C.Palg c, c)⟩

theorem palgDist_expect (φ : C.Vec → ℝ) :
    C.palgDist.expect φ = ∑ c ∈ C.LNBt, C.Palg c * φ c := by
  unfold Dist.expect palgDist
  rw [List.map_map]
  exact Finset.sum_map_toList _ _

variable {C} (prim : Primitives) (hP : C.P.Spec) (hL : LargeN C.P.N) (hH : C.Hyp)
  (hR : Params.RadiusParams C.P)

include hP hL hH hR in
/-- **`P_alg` satisfies `SamplerLaw`** (Lemma 4.2(2), PDF p. 29: "outputting `c̃ ∈ L̃_N ∩ B̃` with
law `P_alg` obeying `d_TV(P_alg, P_Lap) ≤ L_N(2/3, −1/2)`"). -/
theorem samplerLaw_palgDist (hN : Params.LawNum C.P) : C.SamplerLaw C.palgDist := by
  classical
  refine ⟨⟨fun x hx => ?_, ?_⟩, fun c ⟨w, hw⟩ => ?_, fun S hS => ?_⟩
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    exact C.Palg_nonneg hR c
  · rw [Dist.mass, palgDist_expect]
    simp only [mul_one]
    exact sum_Palg hP hL hH hR
  · obtain ⟨c', hc', he⟩ := List.mem_map.1 hw
    rw [Prod.mk.injEq] at he
    rw [← he.2]
    exact Finset.mem_toList.1 hc'
  · have hprob : C.palgDist.prob (· ∈ S) = ∑ c ∈ S, C.Palg c := by
      unfold Dist.prob
      rw [palgDist_expect]
      calc _ = ∑ c ∈ C.LNBt, (if c ∈ S then C.Palg c else 0) :=
            Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
        _ = ∑ c ∈ S, (if c ∈ S then C.Palg c else 0) :=
            (Finset.sum_subset hS fun c _ hc => by simp [hc]).symm
        _ = ∑ c ∈ S, C.Palg c := Finset.sum_congr rfl fun c hc => by simp [hc]
    rw [hprob]
    exact Palg_tv hP hL hH hR hN S hS

/-- The capped sampler's output probabilities, as reals. -/
noncomputable def pcap [StatedStepCosts prim.C]
    (c : C.Vec) : ℝ := ((C.lapSampler prim).outProb (· = some c)).toReal

include hP hL hH hR in
/-- `0 ≤ Pr_cap[c̃] ≤ P_alg(c̃)`, `Pr_cap[timeout] ≤ e^{−5(ln N)²}`, and
`Pr_cap[timeout] + ∑_{c̃ ∈ L̃_N ∩ B̃} Pr_cap[c̃] = 1`. -/
theorem pcap_facts [StatedStepCosts prim.C] :
    (∀ c, 0 ≤ C.pcap prim c ∧ C.pcap prim c ≤ C.Palg c) ∧
      0 ≤ ((C.lapSampler prim).outProb (· = none)).toReal ∧
      ((C.lapSampler prim).outProb (· = none)).toReal ≤ exp (-5 * log C.N ^ 2) ∧
      ((C.lapSampler prim).outProb (· = none)).toReal + ∑ c ∈ C.LNBt, C.pcap prim c = 1 := by
  have hsome := lapSampler_some_le prim hP hL hH hR
  have hnone := lapSampler_none_le prim hP hL hH hR
  have hmass := lapSampler_mass prim hP hL hH hR
  have hne : ∀ c, (C.lapSampler prim).outProb (· = some c) ≠ ⊤ := fun c =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsome c)
  have hne0 : (C.lapSampler prim).outProb (· = none) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hnone
  refine ⟨fun c => ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal (C.Palg_nonneg hR c) (hsome c)⟩, ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal (exp_pos _).le hnone, ?_⟩
  have := congrArg ENNReal.toReal hmass
  rw [ENNReal.toReal_add hne0 (ENNReal.sum_ne_top.2 fun c _ => hne c),
    ENNReal.toReal_sum fun c _ => hne c, ENNReal.toReal_one] at this
  exact this

include hP hL hH hR in
/-- **One capped draw** (PDF p. 47, Step 1's "`− o(1)`"): for every `[0, 1]`-valued `φ`,
`∑_{c̃} Pr_cap[c̃] φ(c̃) ≥ E_{P_alg}[φ] − e^{−5(ln N)²}`. -/
theorem lapSampler_expect_ge [StatedStepCosts prim.C] (φ : C.Vec → ℝ)
    (hφ : ∀ c, φ c ∈ Set.Icc (0 : ℝ) 1) :
    C.palgDist.expect φ - exp (-5 * log C.N ^ 2) ≤ ∑ c ∈ C.LNBt, C.pcap prim c * φ c := by
  obtain ⟨hp, hf0, hf, hm⟩ := pcap_facts prim hP hL hH hR
  have h1 := sum_Palg hP hL hH hR
  rw [palgDist_expect]
  have key : ∑ c ∈ C.LNBt, (C.Palg c - C.pcap prim c) * φ c ≤
      ∑ c ∈ C.LNBt, (C.Palg c - C.pcap prim c) :=
    Finset.sum_le_sum fun c _ => by
      have := hp c
      nlinarith [(hφ c).1, (hφ c).2]
  have e1 : ∑ c ∈ C.LNBt, (C.Palg c - C.pcap prim c) * φ c =
      ∑ c ∈ C.LNBt, C.Palg c * φ c - ∑ c ∈ C.LNBt, C.pcap prim c * φ c := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun c _ => by ring
  rw [e1, Finset.sum_sub_distrib] at key
  linarith

include hP hL hH hR in
/-- **Two independent capped draws** (PDF p. 47, Step 1: `c̃⁽¹⁾, c̃⁽²⁾` drawn independently, the
`− o(1)` of their timeouts): for every `[0, 1]`-valued `Φ`,
`∑_{c̃⁽¹⁾, c̃⁽²⁾} Pr_cap[c̃⁽¹⁾] Pr_cap[c̃⁽²⁾] Φ ≥ E_{P_alg ⊗ P_alg}[Φ] − 2 e^{−5(ln N)²}`. -/
theorem lapSampler_pair_ge [StatedStepCosts prim.C] (Φ : C.Vec → C.Vec → ℝ)
    (hΦ : ∀ x y, Φ x y ∈ Set.Icc (0 : ℝ) 1) :
    C.palgDist.expect (fun c₁ => C.palgDist.expect fun c₂ => Φ c₁ c₂) -
        2 * exp (-5 * log C.N ^ 2) ≤
      ∑ c₁ ∈ C.LNBt, ∑ c₂ ∈ C.LNBt, C.pcap prim c₁ * C.pcap prim c₂ * Φ c₁ c₂ := by
  obtain ⟨hp, hf0, hf, hm⟩ := pcap_facts prim hP hL hH hR
  have h1 := sum_Palg hP hL hH hR
  set f := ((C.lapSampler prim).outProb (· = none)).toReal
  set p := C.pcap prim
  have hE : C.palgDist.expect (fun c₁ => C.palgDist.expect fun c₂ => Φ c₁ c₂) =
      ∑ c₁ ∈ C.LNBt, ∑ c₂ ∈ C.LNBt, C.Palg c₁ * C.Palg c₂ * Φ c₁ c₂ := by
    simp only [palgDist_expect, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hd : ∀ c₁ c₂, 0 ≤ C.Palg c₁ * C.Palg c₂ - p c₁ * p c₂ := fun c₁ c₂ => by
    have := mul_le_mul (hp c₁).2 (hp c₂).2 (hp c₂).1 (C.Palg_nonneg hR c₁)
    linarith
  have key : ∑ c₁ ∈ C.LNBt, ∑ c₂ ∈ C.LNBt, (C.Palg c₁ * C.Palg c₂ - p c₁ * p c₂) * Φ c₁ c₂ ≤
      ∑ c₁ ∈ C.LNBt, ∑ c₂ ∈ C.LNBt, (C.Palg c₁ * C.Palg c₂ - p c₁ * p c₂) :=
    Finset.sum_le_sum fun c₁ _ => Finset.sum_le_sum fun c₂ _ => by
      have := hd c₁ c₂
      nlinarith [(hΦ c₁ c₂).1, (hΦ c₁ c₂).2]
  have e1 : ∑ c₁ ∈ C.LNBt, ∑ c₂ ∈ C.LNBt, (C.Palg c₁ * C.Palg c₂ - p c₁ * p c₂) * Φ c₁ c₂ =
      ∑ c₁ ∈ C.LNBt, ∑ c₂ ∈ C.LNBt, C.Palg c₁ * C.Palg c₂ * Φ c₁ c₂ -
        ∑ c₁ ∈ C.LNBt, ∑ c₂ ∈ C.LNBt, p c₁ * p c₂ * Φ c₁ c₂ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c₂ _ => by ring
  have e2 : ∑ c₁ ∈ C.LNBt, ∑ c₂ ∈ C.LNBt, (C.Palg c₁ * C.Palg c₂ - p c₁ * p c₂) =
      (∑ c ∈ C.LNBt, C.Palg c) * (∑ c ∈ C.LNBt, C.Palg c) -
        (∑ c ∈ C.LNBt, p c) * (∑ c ∈ C.LNBt, p c) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c₁ _ => by rw [← Finset.sum_sub_distrib]
  rw [e1, e2, h1] at key
  have hs : ∑ c ∈ C.LNBt, p c = 1 - f := by linarith
  rw [hs] at key
  rw [hE]
  nlinarith

end PolyCtx

/-- **Lemma 4.2(2) as Lemma 4.6(2) and Step 1 of Theorem 6.3 consume it**, for every
sufficiently large `N` and every `(g₀, g₁, h₀)` satisfying Definition 4.1: `P_alg` satisfies
`SamplerLaw` (`d_TV(P_alg, P_Lap) ≤ L_N(2/3, −1/2)`, PDF p. 29), and two independent capped draws
lose at most `2 e^{−5(ln N)²}` against `P_alg ⊗ P_alg` (PDF p. 47, Step 1's "`− o(1)`"). -/
theorem palgDist_samplerLaw_and_pair_ge : EvParams fun P =>
  ∀ (prim : Primitives) [StatedStepCosts prim.C]
  (C : PolyCtx),
    C.P = P → C.Hyp → C.SamplerLaw C.palgDist ∧
      ∀ Φ : C.Vec → C.Vec → ℝ, (∀ x y, Φ x y ∈ Set.Icc (0 : ℝ) 1) →
        C.palgDist.expect (fun c₁ => C.palgDist.expect fun c₂ => Φ c₁ c₂) -
            2 * exp (-5 * log C.N ^ 2) ≤
          ∑ c₁ ∈ C.LNBt, ∑ c₂ ∈ C.LNBt, C.pcap prim c₁ * C.pcap prim c₂ * Φ c₁ c₂ :=
  ((Params.radius_params.and Params.evLargeN).and Params.lawNum).mono
    fun P hP ⟨⟨hR, hL⟩, hN⟩ prim _ C hCP hH => by
      subst hCP
      exact ⟨PolyCtx.samplerLaw_palgDist hP hL hH hR hN,
        fun Φ hΦ => PolyCtx.lapSampler_pair_ge prim hP hL hH hR Φ hΦ⟩

end IntegerFactorization
