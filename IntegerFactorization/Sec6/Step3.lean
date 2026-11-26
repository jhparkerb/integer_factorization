import IntegerFactorization.Sec6.Phase
import IntegerFactorization.Params

/-!
# §6 Step 3, concrete steps (item T6.3, Pass 1 skeleton, D9)

Steps of the paper's Step 3 that are stated directly in terms of the paper's objects, in the
form consumed by the abstract core `Phase.OuterPhase.phase_success` (`Sec6/PhaseCore.lean`).

* `step_6_3_smoothRate` — the Proposition 2.3(2) rate `L_N(1/3, −3.05)` (`paper.txt:3906–3925`),
  in the shape of `Phase.Blind.TrialRate`. Proved from `prop23_2` and the numerical step
  `step_6_3_p23_numeric`.
-/

namespace IntegerFactorization

open Real Finset

/-- **T6.3 step (P2.3(2) numerics)** (`paper.txt:3906–3925`). For a set `Q` of `m` root primes
with `(3/4)|P₀(g₀,g₁)| ≤ m ≤ |P₀(g₀,g₁)|`: `m ≥ 16` (PNT, C1), and the lower bound of
Proposition 2.3(2) with `r = r₀`, `s = 1` is `≥ L_N(1/3, −3.05)`:
`C(2r₀,r₀)/|Q_N| · (C(m,2r₀)/2^{ω(N)} − m^{r₀} e^{3r₀+1})
  ≥ (1/8)(4 r₀ ln Q₀)^{−2r₀} − N^{−1/2+o(1)}`. -/
theorem step_6_3_p23_numeric (hC : ClassicalInputs) : EvParams fun P =>
    Odd P.N → ¬ P.N.Prime → ¬ IsPrimePow P.N → (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ g ∈ P.Gbox, ∀ m : ℕ, 3 * (P.rootPrimes g.1 g.2).card ≤ 4 * m →
      m ≤ (P.rootPrimes g.1 g.2).card →
      16 ≤ m ∧
      L13 P.N (-3.05) ≤ ((Nat.choose (2 * P.r0) P.r0 : ℝ) / Nat.card (sqSub (ZMod P.N)ˣ)) *
        ((m.choose (2 * P.r0) : ℝ) / 2 ^ P.N.primeFactors.card -
          (m : ℝ) ^ P.r0 * exp (3 * P.r0 + 1)) := by
  sorry

/-- **T6.3 step (smooth rate)** (`paper.txt:3906–3925`). For a good base pair and any
`Q ⊆ P₀(g₀,g₁)` with `|Q| ≥ (3/4)|P₀(g₀,g₁)|` (e.g. `Q_good` of L4.6(2)), a uniform
`t ∈ G_N` gives `SplitEvent N Q r₀ (t²)` with probability `≥ L_N(1/3, −3.05)`. -/
theorem step_6_3_smoothRate (hC : ClassicalInputs) : EvParams fun P =>
    Odd P.N → ¬ P.N.Prime → ¬ IsPrimePow P.N → (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ g ∈ P.Gbox, ∀ Q ⊆ P.rootPrimes g.1 g.2, 3 * (P.rootPrimes g.1 g.2).card ≤ 4 * Q.card →
      L13 P.N (-3.05) * Nat.card (ZMod P.N)ˣ ≤
        Nat.card {t : (ZMod P.N)ˣ // SplitEvent P.N Q P.r0 ((t ^ 2 : (ZMod P.N)ˣ) : ZMod P.N)} := by
  obtain ⟨N₀, hN₀⟩ := step_6_3_p23_numeric hC
  refine ⟨max N₀ 4, fun P hP hN hodd hnp hpp hB g hg Q hQ hQc => ?_⟩
  have h4 : 4 ≤ P.N := le_trans (le_max_right _ _) hN
  haveI : NeZero P.N := ⟨by omega⟩
  obtain ⟨h16, hnum⟩ := hN₀ P hP (le_trans (le_max_left _ _) hN) hodd hnp hpp hB g hg Q.card hQc
    (card_le_card hQ)
  -- hypotheses of Proposition 2.3(2)
  have hQp : ∀ p ∈ Q, p.Prime ∧ p.Coprime P.N := by
    intro p hp
    have := hQ hp
    simp only [Params.rootPrimes, mem_filter] at this
    refine ⟨this.2.1, (Nat.Prime.coprime_iff_not_dvd this.2.1).2 fun h => this.2.2 ?_⟩
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left h 3) _) _
  have hQle : ∀ p ∈ Q, p ≤ P.Q0 := by
    intro p hp
    have := hQ hp
    simp only [Params.rootPrimes, mem_filter, mem_Ioc] at this
    exact this.1.2
  have hsize : ∀ A ⊆ Q, A.card = P.r0 → 4 * (∏ p ∈ A, p) ^ 2 ≤ P.N := by
    intro A hA hAc
    have : ∏ p ∈ A, p ≤ P.Q0 ^ P.r0 := by
      rw [← hAc]
      exact prod_le_pow_card A _ _ fun p hp => hQle p (hA hp)
    calc 4 * (∏ p ∈ A, p) ^ 2 ≤ 4 * (P.Q0 ^ P.r0) ^ 2 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left this 2)
      _ = 4 * P.Q0 ^ (2 * P.r0) := by rw [← pow_mul, mul_comm P.r0 2]
      _ ≤ P.N := P.Q0_spec h4
  have h23 := prop23_2 hodd Q hQp P.r0 h16 hsize 1 (one_mem _)
  have hcpos : (0 : ℝ) < Fintype.card (ZMod P.N)ˣ := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hcpos] at h23
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc L13 P.N (-3.05) * (Fintype.card (ZMod P.N)ˣ : ℝ)
      ≤ _ * (Fintype.card (ZMod P.N)ˣ : ℝ) := mul_le_mul_of_nonneg_right hnum hcpos.le
    _ ≤ _ := h23
    _ ≤ _ := by simp only [one_mul]; exact le_of_eq (by congr)

/-! ### T6.3 for the abstract outer phase (Definition 6.1) -/

namespace Phase

open Classical in
/-- **T6.3 step (setup)** (`paper.txt:3884–3891`). Steps 1–2 end in a proper early split or a
good setup with probability `≥ (3/4)(98/100)`: Lemma 4.3 (`9/10` over `G_box`), Lemma 4.6(2)
(`9/10` over `P_alg ⊗ P_alg`), Lemma 5.1(3) (`99/100` over the characters, `≥ 98/100` after the
`o(1)` losses), the irreducibility of `h₀` and `f̃_ι` (Lemma 4.2(1)), and the support of `P_alg`. -/
theorem step_6_3_setup (hC : ClassicalInputs) : EvParams fun P =>
    Odd P.N → ¬ P.N.Prime → ¬ IsPrimePow P.N → (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ [NeZero P.N] (palg : (C : PolyCtx) → Dist C.Vec) (hpalg : ∀ C, (palg C).Valid),
      (∀ C : PolyCtx, C.P = P → C.Hyp → C.SamplerLaw (palg C)) →
      (3 / 4 : ℝ) * (98 / 100) ≤
        (outerPhase P palg hpalg).setup.expect ((outerPhase P palg hpalg).goodValue Setup.Good) := by
  sorry

/-- **T6.3 step (descents)** (`paper.txt:3925–3929`). On a good setup, if `w` gives the splitting
event for `Q_good` (`x₁ = ∏_A q₀`, `y₁ = ∏_B q₀`, `A, B ⊆ Q_good` disjoint `r₀`-sets), the trial
hits (accepts, or returns a verified split) unless one of the `2r₀` descent trees fails: union
bound, `≥ 1 − 2r₀ (ln N)^{−2}`. (The checks of Step 3(b) pass: `r₀ ≥ 1`, `4x₁² ≤ N`, and the
`q₀ ∈ Q_good` are coprime to `N` and to `c_{1,d} c_{2,d}`; descent splits are proper.) -/
theorem step_6_3_descents : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) → ∀ σ : Setup P, σ.Good → ∀ w : ZMod P.N,
      SplitEvent P.N (σ.C.Qgood σ.c₁ σ.c₂) P.r0 w →
      1 - 2 * P.r0 * (log P.N) ^ (-(2 : ℝ)) ≤ (trialLaw σ w).prob TrialOut.IsHit := by
  sorry

/-- **T6.3 step (rate numerics)** (`paper.txt:3929–3931`):
`(1 − 2r₀(ln N)^{−2}) L_N(1/3, −3.05) ≥ (3/4) L_N(1/3, −3.05) ≥ 2 exp(−3.1 Λ̂_{1/3})`. -/
theorem step_6_3_rate_numeric : EvParams fun P =>
    0 ≤ 1 - 2 * P.r0 * (log P.N) ^ (-(2 : ℝ)) ∧
    2 * exp (-(3.1 * P.Λ13h)) ≤ (1 - 2 * P.r0 * (log P.N) ^ (-(2 : ℝ))) * L13 P.N (-3.05) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_Ups_ge 2, eventually_log_ge 100,
    eventually_const_mul_L13_le (8 / 3 * exp 3.1) (a := -3.1) (b := -3.05) (by norm_num)]
    with N hU hL hK P hPN hP
  subst hPN
  set L := log (P.N : ℝ) with hLdef
  have hΥ := abs_le.1 hP.Υh_near
  have hΛ := abs_le.1 hP.Λ13h_near
  have he : exp 1 ≤ L := by have := Real.exp_one_lt_d9; linarith
  have hUl := Ups_le_log he
  have hΥ0 : (0 : ℚ) ≤ P.Υh := by
    have : (0 : ℝ) ≤ P.Υh := by linarith
    exact_mod_cast this
  have hr := (Params.r0_bounds hΥ0).2
  have hL0 : 0 < L := by linarith
  have hrp : L ^ (-(2 : ℝ)) = 1 / L ^ 2 := by
    rw [rpow_neg hL0.le, one_div]; norm_cast
  have ht : 2 * (P.r0 : ℝ) * L ^ (-(2 : ℝ)) ≤ 1 / 4 := by
    rw [hrp, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have ht0 : 0 ≤ 2 * (P.r0 : ℝ) * L ^ (-(2 : ℝ)) := by positivity
  refine ⟨by linarith, ?_⟩
  have h1 : exp (-(3.1 * (P.Λ13h : ℝ))) ≤ exp 3.1 * L13 P.N (-3.1) := by
    unfold L13; rw [← exp_add, exp_le_exp]; linarith
  have hL13 : 0 ≤ L13 P.N (-3.05) := (exp_pos _).le
  calc 2 * exp (-(3.1 * (P.Λ13h : ℝ))) ≤ 3 / 4 * (8 / 3 * exp 3.1 * L13 P.N (-3.1)) := by
        linarith
    _ ≤ 3 / 4 * L13 P.N (-3.05) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hL13

/-- **T6.3 step (Step 4)** (`paper.txt:3934–3951`). On a good setup, Step 4 succeeds on any
`R_tot` accepted relations: the parity bookkeeping puts `Γ_{T_x,ι}` in `V′_{A_ι}` (Lemma 5.1(1)),
`λ ↦ ([Γ_{T_x,1}], [Γ_{T_x,2}])` is `𝔽₂`-linear into `E₁ × E₂` of dimension `≤ 2`, so some `λ`
gives squares; Lemma 5.2 returns `β̂_ι`, and (6.1) gives `Y ∈ G_N` with `Y² = ∏_{T_x} w_m`.
(Needs `P.Spec`: the tuned smoothness bounds `y_{s,a} ≤ y(j)`, `y_r ≤ B` of Lemma 2.8(4).) -/
theorem step_6_3_finish : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ [NeZero P.N] (palg : (C : PolyCtx) → Dist C.Vec) (hpalg : ∀ C, (palg C).Valid)
      (σ : Setup P), σ.Good → ((outerPhase P palg hpalg).blind σ).FinishSpec := by
  sorry

/-- **T6.3 step (verified splits)**: every split returned by a trial is a proper divisor
(`gcd(x₁, N)`, `gcd(y₁, N)` in `(1, N)`, and descent splits are verified). -/
theorem step_6_3_splitsProper {P : Params} [NeZero P.N] (palg : (C : PolyCtx) → Dist C.Vec)
    (hpalg : ∀ C, (palg C).Valid) (σ : Setup P) :
    ((outerPhase P palg hpalg).blind σ).SplitsProper := by
  classical
  have hall : ∀ w, (trialLaw σ w).All fun o => ∀ d, o = .split d → Proper P.N d := by
    intro w
    unfold trialLaw
    dsimp only
    refine Dist.all_ite (fun h => Dist.all_pure ?_) fun _ => Dist.all_ite (fun h => Dist.all_pure ?_)
      fun _ => Dist.all_ite (fun _ => Dist.all_pure ?_) fun _ =>
        Dist.all_ite (fun _ => Dist.all_pure ?_) fun _ => Dist.all_map ?_
    · rintro d ⟨⟩
      refine ⟨h.1, h.2, ?_⟩
      exact Int.ofNat_dvd.1 (Int.gcd_dvd_right _ _)
    · rintro d ⟨⟩
      refine ⟨h.1, h.2, ?_⟩
      exact Int.ofNat_dvd.1 (Int.gcd_dvd_right _ _)
    · rintro d ⟨⟩
    · rintro d ⟨⟩
    · intro r d hd
      split at hd
      · cases hd
      · split_ifs at hd with hp
        · cases hd; exact hp
      · cases hd
  intro ω₁ w d h
  exact hall w _ (List.getElem_mem _) d h

theorem two_le_card_primeFactors {N : ℕ} (h1 : 1 < N) (hpp : ¬ IsPrimePow N) :
    2 ≤ N.primeFactors.card := by
  have hne : N.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 h1
  have h0 := hne.card_pos
  have : N.primeFactors.card ≠ 1 := fun h => hpp (isPrimePow_iff_card_primeFactors_eq_one.2 h)
  omega

/-- **T6.3, abstract** (`paper.txt:3878–3959`): for large odd composite `N` that is not a prime
power and has no prime factor `≤ B`, one abstract outer phase (Definition 6.1, for any sampler law
satisfying Lemma 4.2(2)) returns a proper divisor with probability `> 1/3`. Proved from
`phase_success` modulo the steps above. -/
theorem step_6_3_abstract (hC : ClassicalInputs) : EvParams fun P =>
    Odd P.N → ¬ P.N.Prime → ¬ IsPrimePow P.N → (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ [NeZero P.N] (palg : (C : PolyCtx) → Dist C.Vec) (hpalg : ∀ C, (palg C).Valid),
      (∀ C : PolyCtx, C.P = P → C.Hyp → C.SamplerLaw (palg C)) →
      (1 / 3 : ℝ) < (outerPhase P palg hpalg).success := by
  classical
  obtain ⟨N₁, h1⟩ := step_6_3_setup hC
  obtain ⟨N₂, h2⟩ := step_6_3_rate_numeric
  obtain ⟨N₃, h3⟩ := step_6_3_smoothRate hC
  obtain ⟨N₄, h4⟩ := step_6_3_descents
  obtain ⟨N₅, h5⟩ := step_6_3_finish
  refine ⟨max (max (max N₁ N₂) (max N₃ 4)) (max N₄ N₅),
    fun P hP hN' hodd hnp hpp hB _ palg hpalg hS => ?_⟩
  have hN := le_trans (le_max_left _ _) hN'
  have hdesc := h4 P hP (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN')) hB
  have hfin := h5 P hP (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN')) hB
  have hN4 : 4 ≤ P.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN1 : 1 < P.N := by omega
  have hk := two_le_card_primeFactors hN1 hpp
  have hset := h1 P hP (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN) hodd hnp hpp
    hB palg hpalg hS
  obtain ⟨hε0, hεp⟩ := h2 P hP (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have hsm := h3 P hP (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN) hodd hnp hpp hB
  refine (outerPhase P palg hpalg).phase_success hodd hN1 hk Setup.Good hset ?_
  intro σ hσ
  set p : ℝ := 2 * exp (-(3.1 * P.Λ13h)) with hp
  refine ⟨p, by positivity, ?_, step_6_3_splitsProper palg hpalg σ, ?_,
    hfin palg hpalg σ hσ, ?_⟩
  · -- `R_tot ≥ 8`
    change 8 ≤ Rtot σ
    simp only [Rtot, Drow, Lch]
    omega
  · -- the trial rate
    change (Blind.ofDist PRel (trialLaw σ) (valid_trialLaw σ) (finish σ) (Rtot σ)).TrialRate p
    apply Blind.ofDist_trialRate
    set ε : ℝ := 2 * P.r0 * (log P.N) ^ (-(2 : ℝ))
    have hgood := hσ
    obtain ⟨hCH, hgb, -, -, ⟨-, -, -, hQ⟩, -⟩ := hgood
    obtain ⟨C, hCP, c₁, c₂, ch₁, ch₂⟩ := σ
    subst hCP
    have hQsub : C.Qgood c₁ c₂ ⊆ C.P.rootPrimes C.g₀ C.g₁ := by
      intro q hq
      simp only [PolyCtx.Qgood, Params.goodRootPrimes, Finset.mem_filter] at hq
      exact hq.1.1
    have hrate := hsm (C.g₀, C.g₁) hgb (C.Qgood c₁ c₂) hQsub hQ
    have hper : ∀ t : (ZMod C.P.N)ˣ,
        (1 - ε) * (if SplitEvent C.P.N (C.Qgood c₁ c₂) C.P.r0 ((t ^ 2 : (ZMod C.P.N)ˣ) : ZMod C.P.N)
          then 1 else 0) ≤
        (trialLaw ⟨C, rfl, c₁, c₂, ch₁, ch₂⟩ ((t ^ 2 : (ZMod C.P.N)ˣ) : ZMod C.P.N)).prob
          TrialOut.IsHit := by
      intro t
      split_ifs with hs
      · rw [mul_one]
        exact hdesc _ hσ _ hs
      · rw [mul_zero]
        exact Dist.prob_nonneg (valid_trialLaw _ _).1 _
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hper t
    rw [← Finset.mul_sum, Finset.sum_boole] at hsum
    have hcard : (Nat.card {t : (ZMod C.P.N)ˣ // SplitEvent C.P.N (C.Qgood c₁ c₂) C.P.r0
        ((t ^ 2 : (ZMod C.P.N)ˣ) : ZMod C.P.N)} : ℝ) =
        ((Finset.univ.filter fun t : (ZMod C.P.N)ˣ => SplitEvent C.P.N (C.Qgood c₁ c₂) C.P.r0
          ((t ^ 2 : (ZMod C.P.N)ˣ) : ZMod C.P.N)).card : ℝ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Nat.card_eq_fintype_card, hcard] at hrate
    have hU : (0 : ℝ) ≤ Fintype.card (ZMod C.P.N)ˣ := by positivity
    calc p * Fintype.card (ZMod C.P.N)ˣ
        ≤ (1 - ε) * L13 C.P.N (-3.05) * Fintype.card (ZMod C.P.N)ˣ :=
          mul_le_mul_of_nonneg_right hεp hU
      _ = (1 - ε) * (L13 C.P.N (-3.05) * Fintype.card (ZMod C.P.N)ˣ) := by ring
      _ ≤ (1 - ε) * _ := mul_le_mul_of_nonneg_left hrate hε0
      _ ≤ _ := hsum
  · -- `16 R_tot ≤ M_cap p`
    change 16 * (Rtot σ : ℝ) ≤ (Mcap σ : ℝ) * p
    have hM : 8 * (Rtot σ : ℝ) * exp (3.1 * P.Λ13h) ≤ Mcap σ := Nat.le_ceil _
    have he : exp (3.1 * (P.Λ13h : ℝ)) * exp (-(3.1 * P.Λ13h)) = 1 := by
      rw [← exp_add]; simp
    have hpos : 0 ≤ exp (-(3.1 * (P.Λ13h : ℝ))) := (exp_pos _).le
    calc 16 * (Rtot σ : ℝ) = 8 * (Rtot σ : ℝ) * exp (3.1 * P.Λ13h) * p := by
          rw [hp]; linear_combination (-16 * (Rtot σ : ℝ)) * he
      _ ≤ (Mcap σ : ℝ) * p := mul_le_mul_of_nonneg_right hM (by positivity)

end Phase

end IntegerFactorization
