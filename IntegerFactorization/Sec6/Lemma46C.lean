module

public import IntegerFactorization.Sec6.TreeBadC
public import IntegerFactorization.Sec6.LapSamplerDist

@[expose] public section

/-!
# Lemma 4.6(2) for the capped `DescentTree` (PDF p. 39 statement, pp. 39–41 proof)

"With probability `≥ 9/10` over `(c̃⁽¹⁾, c̃⁽²⁾) ∼ P_alg ⊗ P_alg`: `gcd(c_{1,d}c_{2,d}, N) = 1`,
`gcd(g₁^{d−1} f̃′_ι(c_{ι,d} m_N), N) = 1` (`ι = 1, 2`), and the subset `Q_good` … satisfies
`|Q_good| ≥ ¾|P₀(g₀, g₁)|`" (Lemma 4.6(2), PDF p. 39), with `Q_good` for the capped
`DescentTree` (`PolyCtx.QgoodC`, `PolyCtx.DescentReadyC`, `Sec6/DescentTreeComp.lean`).

The assembly is that of the paper's proof: the Markov bound over `Q₀(g₀,g₁)`
(`bad_le_badBoundC`), the total-variation step (`expect_expect_le_E2_of_samplerLaw`), the
leading-coefficient
and derivative steps, the numerics, and the path telescoping for the capped tree
(`E2_treeFailC_le`). `μ` is any law obeying the conclusion of Lemma 4.2(2)
(`PolyCtx.SamplerLaw`: "outputting `c̃ ∈ L̃_N ∩ B̃` with law `P_alg` obeying
`d_TV(P_alg, P_Lap) ≤ L_N(2/3, −1/2)`", PDF p. 29).
-/

namespace IntegerFactorization

open Real Polynomial

namespace PolyCtx

variable (C : PolyCtx) (prim : Primitives) (fac : ℕ → Comp (List (ℕ × ℕ)))

/-- The term of a root prime `q₀` in the Markov bound. -/
noncomputable def qTermC [StatedStepCosts prim.C] (q₀ : ℕ) (c₁ c₂ : C.Vec) : ℝ :=
  (C.ind (C.F1 q₀) c₁ + C.ind (C.F1 q₀) c₂) + log C.N ^ 2 * C.treeFailC prim fac q₀ c₁ c₂

theorem qTermC_nonneg [StatedStepCosts prim.C] (q₀ : ℕ)
    (c₁ c₂ : C.Vec) : 0 ≤ C.qTermC prim fac q₀ c₁ c₂ := by
  unfold qTermC
  have := C.ind_nonneg (C.F1 q₀) c₁; have := C.ind_nonneg (C.F1 q₀) c₂
  have := C.treeFailC_nonneg prim fac q₀ c₁ c₂
  have : 0 ≤ log C.N ^ 2 * C.treeFailC prim fac q₀ c₁ c₂ := by positivity
  linarith

/-- The pointwise union bound behind the assembly of Lemma 4.6(2). -/
noncomputable def badBoundC [StatedStepCosts prim.C] (c₁ c₂ : C.Vec) : ℝ :=
  ((C.ind (C.Bt \ C.Bcore) c₁ + C.ind (C.Bt \ C.Bcore) c₂) +
    ∑ p ∈ C.N.primeFactors, C.pTerm p c₁ c₂) +
    16 / (C.P.goodRootPrimes C.g₀ C.g₁).card *
      ∑ q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁, C.qTermC prim fac q₀ c₁ c₂

theorem badBoundC_nonneg [StatedStepCosts prim.C]
    (c₁ c₂ : C.Vec) : 0 ≤ C.badBoundC prim fac c₁ c₂ := by
  unfold badBoundC
  have := C.ind_nonneg (C.Bt \ C.Bcore) c₁; have := C.ind_nonneg (C.Bt \ C.Bcore) c₂
  have := Finset.sum_nonneg fun p (_ : p ∈ C.N.primeFactors) => C.pTerm_nonneg p c₁ c₂
  have : 0 ≤ 16 / ((C.P.goodRootPrimes C.g₀ C.g₁).card : ℝ) *
      ∑ q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁, C.qTermC prim fac q₀ c₁ c₂ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun q₀ _ => C.qTermC_nonneg prim fac q₀ c₁ c₂)
  linarith

theorem E2_qTermC [StatedStepCosts prim.C] {U : Finset C.Vec} (h : C.Z0 U ≠ 0) (q₀ : ℕ) :
    C.E2 U U (C.qTermC prim fac q₀) =
      2 * C.P0 U (C.F1 q₀) + log C.N ^ 2 * C.E2 U U (C.treeFailC prim fac q₀) := by
  show C.E2 U U (fun c₁ c₂ => C.qTermC prim fac q₀ c₁ c₂) = _
  simp only [qTermC]
  rw [C.E2_add, C.E2_pair_ind h, C.E2_const_mul]

theorem E2_badBoundC [StatedStepCosts prim.C] {U : Finset C.Vec} (h : C.Z0 U ≠ 0) :
    C.E2 U U (C.badBoundC prim fac) = (2 * C.P0 U (C.Bt \ C.Bcore) +
      ∑ p ∈ C.N.primeFactors, (2 * C.P0 U (C.F1 p) + 2 * C.P0 U (C.F2 p))) +
      16 / (C.P.goodRootPrimes C.g₀ C.g₁).card * ∑ q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁,
        (2 * C.P0 U (C.F1 q₀) + log C.N ^ 2 * C.E2 U U (C.treeFailC prim fac q₀)) := by
  show C.E2 U U (fun c₁ c₂ => C.badBoundC prim fac c₁ c₂) = _
  simp only [badBoundC]
  rw [C.E2_add, C.E2_add, C.E2_pair_ind h, C.E2_const_mul, C.E2_sum, C.E2_sum]
  simp only [C.E2_pTerm h, C.E2_qTermC prim fac h]

open Classical in
theorem bad_le_badBoundC [StatedStepCosts prim.C] (hN : C.N ≠ 0) (hlog : 0 < log C.N)
    (hQ : 4 * (C.P.rootPrimes C.g₀ C.g₁).card ≤ 5 * (C.P.goodRootPrimes C.g₀ C.g₁).card)
    {c₁ c₂ : C.Vec} (h₁ : c₁ ∈ C.LNBt) (h₂ : c₂ ∈ C.LNBt) :
    (if C.DescentReadyC prim fac c₁ c₂ then 0 else 1) ≤ C.badBoundC prim fac c₁ c₂ := by
  have hB₁ := C.LNBt_subset h₁
  have hB₂ := C.LNBt_subset h₂
  by_cases hR : C.DescentReadyC prim fac c₁ c₂
  · rw [if_pos hR]; exact C.badBoundC_nonneg prim fac c₁ c₂
  rw [if_neg hR]
  have hA1 := C.ind_nonneg (C.Bt \ C.Bcore) c₁
  have hA2 := C.ind_nonneg (C.Bt \ C.Bcore) c₂
  have hS1 := Finset.sum_nonneg fun p (_ : p ∈ C.N.primeFactors) => C.pTerm_nonneg p c₁ c₂
  have hS2 : 0 ≤ 16 / ((C.P.goodRootPrimes C.g₀ C.g₁).card : ℝ) *
      ∑ q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁, C.qTermC prim fac q₀ c₁ c₂ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun q₀ _ => C.qTermC_nonneg prim fac q₀ c₁ c₂)
  unfold badBoundC
  -- core
  by_cases hcore : c₁ ∈ C.Bcore ∧ c₂ ∈ C.Bcore
  swap
  · rcases not_and_or.1 hcore with h | h
    · rw [C.ind_of_mem (Finset.mem_sdiff.2 ⟨hB₁, h⟩)]; linarith
    · rw [C.ind_of_mem (Finset.mem_sdiff.2 ⟨hB₂, h⟩)]; linarith
  -- gcd conditions
  by_cases hg : Int.gcd (C.cd c₁ * C.cd c₂) C.N = 1 ∧
      Int.gcd (C.g₁ ^ (C.d - 1) * (derivative (C.ftil c₁)).eval (C.cd c₁ * C.mN)) C.N = 1 ∧
      Int.gcd (C.g₁ ^ (C.d - 1) * (derivative (C.ftil c₂)).eval (C.cd c₂ * C.mN)) C.N = 1
  swap
  · suffices h : ∃ p ∈ C.N.primeFactors, 1 ≤ C.pTerm p c₁ c₂ by
      obtain ⟨p, hp, h1⟩ := h
      have := Finset.single_le_sum (fun p _ => C.pTerm_nonneg p c₁ c₂) hp
      linarith
    have i11 := fun p => C.ind_nonneg (C.F1 p) c₁
    have i12 := fun p => C.ind_nonneg (C.F1 p) c₂
    have i21 := fun p => C.ind_nonneg (C.F2 p) c₁
    have i22 := fun p => C.ind_nonneg (C.F2 p) c₂
    unfold pTerm
    rcases not_and_or.1 hg with h | h
    · obtain ⟨p, hp, hpx⟩ := exists_prime_of_gcd_ne_one hN h
      refine ⟨p, hp, ?_⟩
      have hpp := (Nat.mem_primeFactors.1 hp).1
      rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hpp)).dvd_or_dvd hpx with h' | h'
      · rw [C.ind_of_mem (C.mem_F1.2 ⟨hB₁, h'⟩)]
        linarith [i12 p, i21 p, i22 p]
      · rw [C.ind_of_mem (C.mem_F1.2 ⟨hB₂, h'⟩)]
        linarith [i11 p, i21 p, i22 p]
    rcases not_and_or.1 h with h | h
    · obtain ⟨p, hp, hpx⟩ := exists_prime_of_gcd_ne_one hN h
      refine ⟨p, hp, ?_⟩
      by_cases hc : (p : ℤ) ∣ C.cd c₁
      · rw [C.ind_of_mem (C.mem_F1.2 ⟨hB₁, hc⟩)]
        linarith [i12 p, i21 p, i22 p]
      · rw [C.ind_of_mem (C.mem_F2.2 ⟨hB₁, hc, hpx⟩)]
        linarith [i11 p, i12 p, i22 p]
    · obtain ⟨p, hp, hpx⟩ := exists_prime_of_gcd_ne_one hN h
      refine ⟨p, hp, ?_⟩
      by_cases hc : (p : ℤ) ∣ C.cd c₂
      · rw [C.ind_of_mem (C.mem_F1.2 ⟨hB₂, hc⟩)]
        linarith [i11 p, i21 p, i22 p]
      · rw [C.ind_of_mem (C.mem_F2.2 ⟨hB₂, hc, hpx⟩)]
        linarith [i11 p, i12 p, i21 p]
  -- the count of `Q_good` is too small: Markov term
  set Q := C.P.goodRootPrimes C.g₀ C.g₁ with hQdef
  have hsub : C.QgoodC prim fac c₁ c₂ ⊆ Q := Finset.filter_subset _ _
  have hcnt : Q.card < 16 * (Q \ C.QgoodC prim fac c₁ c₂).card := by
    have hR' : ¬ 3 * (C.P.rootPrimes C.g₀ C.g₁).card ≤ 4 * (C.QgoodC prim fac c₁ c₂).card :=
      fun h => hR ⟨hg.1, hg.2.1, hg.2.2, h⟩
    rw [Finset.card_sdiff_of_subset hsub]
    have := Finset.card_le_card hsub
    omega
  have hQpos : (0 : ℝ) < Q.card := by
    have := Finset.card_le_card (Finset.sdiff_subset : Q \ C.QgoodC prim fac c₁ c₂ ⊆ Q)
    have : 0 < Q.card := by omega
    exact_mod_cast this
  have hone : ∀ q₀ ∈ Q \ C.QgoodC prim fac c₁ c₂, 1 ≤ C.qTermC prim fac q₀ c₁ c₂ := by
    intro q₀ hq
    obtain ⟨hq₀, hng⟩ := Finset.mem_sdiff.1 hq
    have hng' : ¬ (¬ (q₀ : ℤ) ∣ C.cd c₁ * C.cd c₂ ∧
        ENNReal.ofReal (1 - (log C.N) ^ (-(2 : ℝ))) ≤
          ((DescCtx.mk C c₁ c₂).descentTreeC prim fac q₀).outProb DOut.NotFail) :=
      fun h => hng (by unfold QgoodC; exact Finset.mem_filter.2 ⟨hq₀, h⟩)
    have hz1 := C.ind_nonneg (C.F1 q₀) c₁
    have hz2 := C.ind_nonneg (C.F1 q₀) c₂
    have htf := C.treeFailC_nonneg prim fac q₀ c₁ c₂
    have htf2 : 0 ≤ log C.N ^ 2 * C.treeFailC prim fac q₀ c₁ c₂ := by positivity
    unfold qTermC
    by_cases hdv : (q₀ : ℤ) ∣ C.cd c₁ * C.cd c₂
    · have hqp : q₀.Prime := by
        have := (Finset.mem_filter.1 hq₀).1
        unfold Params.rootPrimes at this
        exact (Finset.mem_filter.1 this).2.1
      rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hqp)).dvd_or_dvd hdv with h' | h'
      · rw [C.ind_of_mem (C.mem_F1.2 ⟨hB₁, h'⟩)]; linarith
      · rw [C.ind_of_mem (C.mem_F1.2 ⟨hB₂, h'⟩)]; linarith
    · have hlt : (((DescCtx.mk C c₁ c₂).descentTreeC prim fac q₀).outProb DOut.NotFail).toReal <
          1 - (log C.N) ^ (-(2 : ℝ)) := by
        by_contra h
        exact hng' ⟨hdv, (ENNReal.ofReal_le_iff_le_toReal (Comp.outProb_ne_top _ _)).2 (not_lt.1 h)⟩
      have htf' : C.treeFailC prim fac q₀ c₁ c₂ =
          1 - (((DescCtx.mk C c₁ c₂).descentTreeC prim fac q₀).outProb DOut.NotFail).toReal := by
        unfold treeFailC; rw [if_pos ⟨hcore.1, hcore.2, hdv, hg.1⟩]
      have hrp : (log C.N) ^ (-(2 : ℝ)) = ((log C.N) ^ 2)⁻¹ := by
        rw [Real.rpow_neg hlog.le]; norm_cast
      rw [hrp] at hlt
      have hl2 : 0 < log C.N ^ 2 := by positivity
      have h3 : ((log C.N) ^ 2)⁻¹ < C.treeFailC prim fac q₀ c₁ c₂ := by rw [htf']; linarith
      have := mul_lt_mul_of_pos_left h3 hl2
      rw [mul_inv_cancel₀ hl2.ne'] at this
      linarith
  have hsum : ((Q \ C.QgoodC prim fac c₁ c₂).card : ℝ) ≤ ∑ q₀ ∈ Q, C.qTermC prim fac q₀ c₁ c₂ := by
    calc ((Q \ C.QgoodC prim fac c₁ c₂).card : ℝ) =
        ∑ _q₀ ∈ Q \ C.QgoodC prim fac c₁ c₂, (1 : ℝ) := by simp
      _ ≤ ∑ q₀ ∈ Q \ C.QgoodC prim fac c₁ c₂, C.qTermC prim fac q₀ c₁ c₂ := Finset.sum_le_sum hone
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          fun q₀ _ _ => C.qTermC_nonneg prim fac q₀ c₁ c₂
  have hcntR : (Q.card : ℝ) < 16 * (Q \ C.QgoodC prim fac c₁ c₂).card := by exact_mod_cast hcnt
  have : 1 ≤ 16 / (Q.card : ℝ) * ∑ q₀ ∈ Q, C.qTermC prim fac q₀ c₁ c₂ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hQpos]
    linarith
  linarith

end PolyCtx

/-- **L4.6(2)** global descent readiness: if `|Q₀(g₀,g₁)| ≥ (4/5)|P₀(g₀,g₁)|` and `μ` is a law on
`L̃_N ∩ B̃` within `L_N(2/3, −1/2)` of `P_Lap` in total variation (Lemma 4.2(2)), then with
`μ ⊗ μ`-probability `≥ 9/10` the leading coefficients and derivative values are coprime to `N` and
`|Q_good| ≥ (3/4)|P₀(g₀,g₁)|`. -/
theorem descentReadyC_prob_ge_of_samplerLaw (hC : ClassicalInputs) :
    EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
      (C.g₀, C.g₁) ∈ P.Gbox →
      ∀ (prim : Primitives) [StatedStepCosts prim.C]
        (fac : ℕ → Comp (List (ℕ × ℕ))), FacSpec fac P.N →
        (∀ m, (fac m).Ok) →
      4 * (P.rootPrimes C.g₀ C.g₁).card ≤ 5 * (P.goodRootPrimes C.g₀ C.g₁).card →
      ∀ μ : Dist C.Vec, C.SamplerLaw μ →
        (9 / 10 : ℝ) ≤ μ.expect fun c₁ => μ.prob fun c₂ => C.DescentReadyC prim fac c₁ c₂ := by
  classical
  have H := (P0_PLap_tails_le.and P0_prime_dvd_cd_le).and
    ((P0_prime_dvd_deriv_le.and (E2_treeFailC_le hC)).and
      (descentReady_numeric.and (Params.rootPrimes_gt_B.and
        (show EvParams fun P => 3 ≤ P.N from ⟨3, fun _ _ h => h⟩))))
  refine H.mono fun P _ ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7⟩ => ?_
  intro C hCP hHyp hg prim _ fac hfac hfacOk hQ μ hμ
  subst hCP
  set S := ∑ r ∈ Finset.range ((C.P.J - 1) / 2 + 2),
    (3 * logb 2 C.N) ^ r * (2 * exp (-25 * C.P.llN ^ 2)) with hS
  have hZ := (C.Z0_LNBt_pos hμ).ne'
  have hNne : C.N ≠ 0 := by show C.P.N ≠ 0; omega
  have hlog : 0 < log C.N := Real.log_pos (by exact_mod_cast (by show 1 < C.P.N; omega))
  -- the bound under `P_Lap ⊗ P_Lap`
  have hL5 : 0 ≤ L13 C.N (-5) := (exp_pos _).le
  have hlead : ∀ p, p.Prime → C.P.B < p → ¬ p ∣ C.g₀ * C.g₁ →
      C.P0 C.LNBt (C.F1 p) ≤ 3 * L13 C.N (-5) := fun p hp hBp hpg => by
    have := h2 C rfl hHyp hg p hp hBp hpg
    unfold PolyCtx.F1; convert this
  have hderiv : ∀ p ∈ C.N.primeFactors, C.P0 C.LNBt (C.F2 p) ≤ 3 * L13 C.N (-5) := fun p hp => by
    have := h3 C rfl hHyp hg p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    unfold PolyCtx.F2; convert this
  have hpN : ∀ p ∈ C.N.primeFactors, C.P.B < p ∧ ¬ p ∣ C.g₀ * C.g₁ := fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    refine ⟨hHyp.1.1 p hpp hpd, fun h => ?_⟩
    have hcop := hHyp.1.2.2.2.2.2.2
    exact hpp.one_lt.ne' ((Nat.Coprime.coprime_dvd_left h hcop).eq_one_of_dvd hpd)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun r _ => mul_nonneg (pow_nonneg (mul_nonneg
    (by norm_num) (Real.logb_nonneg one_lt_two (by exact_mod_cast (by show 1 ≤ C.P.N; omega)))) _)
    (by positivity)
  have hK : 0 ≤ 6 * L13 C.N (-5) + log C.N ^ 2 * S := by positivity
  have hE : C.E2 C.LNBt C.LNBt (fun c₁ c₂ => if C.DescentReadyC prim fac c₁ c₂ then 0 else 1) ≤
      2 * L13 C.N (-5 / 2) + 12 * C.N.primeFactors.card * L13 C.N (-5) +
        16 * (6 * L13 C.N (-5) + log C.N ^ 2 * S) := by
    refine (C.E2_mono fun c hc c' hc' => C.bad_le_badBoundC prim fac hNne hlog hQ hc hc').trans ?_
    rw [C.E2_badBoundC prim fac hZ]
    have hA := (h1 C rfl hHyp).2.1
    have hsp : ∑ p ∈ C.N.primeFactors, (2 * C.P0 C.LNBt (C.F1 p) + 2 * C.P0 C.LNBt (C.F2 p)) ≤
        12 * C.N.primeFactors.card * L13 C.N (-5) := by
      calc _ ≤ ∑ p ∈ C.N.primeFactors, (12 * L13 C.N (-5)) := Finset.sum_le_sum fun p hp => by
              have := hlead p (Nat.prime_of_mem_primeFactors hp) (hpN p hp).1 (hpN p hp).2
              have := hderiv p hp; linarith
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    set Q := C.P.goodRootPrimes C.g₀ C.g₁ with hQdef
    have hterm : ∀ q₀ ∈ Q, 2 * C.P0 C.LNBt (C.F1 q₀) + log C.N ^ 2 * C.E2 C.LNBt C.LNBt
        (C.treeFailC prim fac q₀) ≤ 6 * L13 C.N (-5) + log C.N ^ 2 * S := fun q₀ hq₀ => by
      have hr : q₀ ∈ C.P.rootPrimes C.g₀ C.g₁ := (Finset.mem_filter.1 hq₀).1
      have hr' := hr
      unfold Params.rootPrimes at hr'
      obtain ⟨-, hqp, hqd⟩ := Finset.mem_filter.1 hr'
      have h1' := hlead q₀ hqp (h6 _ _ q₀ hr) fun h =>
        hqd (h.trans ⟨3 * C.P.N, by ring⟩)
      have h2' := h4 C rfl hHyp hg q₀ hq₀ prim fac hfac hfacOk
      have := mul_le_mul_of_nonneg_left h2' (sq_nonneg (log (C.N : ℝ)))
      linarith
    have hsq : 16 / (Q.card : ℝ) * ∑ q₀ ∈ Q, (2 * C.P0 C.LNBt (C.F1 q₀) +
        log C.N ^ 2 * C.E2 C.LNBt C.LNBt (C.treeFailC prim fac q₀)) ≤
        16 * (6 * L13 C.N (-5) + log C.N ^ 2 * S) := by
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      rcases Nat.eq_zero_or_pos Q.card with h0 | hpos
      · rw [h0]; simp only [Nat.cast_zero, div_zero, zero_mul]; positivity
      · have hc : (0 : ℝ) < Q.card := by exact_mod_cast hpos
        calc _ ≤ 16 / (Q.card : ℝ) * (Q.card * (6 * L13 C.N (-5) + log C.N ^ 2 * S)) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = _ := by field_simp
    linarith
  have htv := expect_expect_le_E2_of_samplerLaw C μ hμ
    (fun c₁ c₂ => if C.DescentReadyC prim fac c₁ c₂ then 0 else 1)
    (fun x y => by constructor <;> split_ifs <;> norm_num)
  have hprob : (μ.expect fun c₁ => μ.prob fun c₂ => C.DescentReadyC prim fac c₁ c₂) =
      1 - μ.expect (fun c₁ => μ.expect fun c₂ =>
        if C.DescentReadyC prim fac c₁ c₂ then 0 else 1) := by
    rw [← Dist.expect_one_sub hμ.1]
    congr 1; funext c₁
    unfold Dist.prob; rw [← Dist.expect_one_sub hμ.1]
    congr 1; funext c₂; split_ifs <;> norm_num
  rw [hprob]
  have h5' := h5
  simp only [PolyCtx.N] at *
  linarith

/-- **Lemma 4.6(2) for the capped `DescentTree`, over `P_alg ⊗ P_alg`** (PDF p. 39): "Draw
`c̃⁽¹⁾, c̃⁽²⁾` independently from `P_alg` (Lemma 4.2(2)). … with probability at least `9/10` …
`|Q_good| ≥ ¾|P₀(g₀, g₁)|`" — `descentReadyC_prob_ge_of_samplerLaw` with `μ = P_alg` (`palgDist`,
which satisfies
`SamplerLaw` by Lemma 4.2(2), `palgDist_samplerLaw_and_pair_ge`). -/
theorem lemma_4_6_2C_palg (hC : ClassicalInputs) :
    EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
      (C.g₀, C.g₁) ∈ P.Gbox →
      ∀ (prim : Primitives) [StatedStepCosts prim.C]
        (fac : ℕ → Comp (List (ℕ × ℕ))), FacSpec fac P.N →
        (∀ m, (fac m).Ok) →
      4 * (P.rootPrimes C.g₀ C.g₁).card ≤ 5 * (P.goodRootPrimes C.g₀ C.g₁).card →
        (9 / 10 : ℝ) ≤ C.palgDist.expect fun c₁ =>
          C.palgDist.prob fun c₂ => C.DescentReadyC prim fac c₁ c₂ :=
  ((descentReadyC_prob_ge_of_samplerLaw hC).and palgDist_samplerLaw_and_pair_ge).mono fun P _ ⟨h,
      hs⟩ C hCP hH hg prim _ fac
    hfac hfacOk hQ => h C hCP hH hg prim fac hfac hfacOk hQ C.palgDist (hs prim C hCP hH).1

end IntegerFactorization
