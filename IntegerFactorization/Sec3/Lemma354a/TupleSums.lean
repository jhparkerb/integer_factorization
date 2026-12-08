module

public import IntegerFactorization.Sec3.Lemma354a.Skeleton

@[expose] public section

/-!
# Lemma 3.5(4)(a), part 3: counting infrastructure and tuple sums.
-/

namespace IntegerFactorization

open Real
open APAsymp

/-! ### Algebraic helpers for the tuple sums of the principal term -/

namespace APAsymp

/-- `ω/z + e^{−ℓ₀} ≤ (3/2) e^{−35(ln ln N)²}` for `ω ≤ 2 ln N`. -/
theorem coef_le {P : Params} (hL : LargeN P.N) {w : ℝ} (hw : w ≤ 2 * log (P.N : ℝ)) :
    w / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) + exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)) ≤
      (3 / 2) * exp (-35 * P.llN ^ 2) := by
  obtain ⟨-, -, -, hl_ge⟩ := z_facts hL
  have h1 := z_coef hL hw
  have h2 : exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)) ≤ exp (-35 * P.llN ^ 2) :=
    exp_le_exp.2 (by linarith)
  linarith

/-- Sum of per-tuple estimates `|C_p − c L_p| ≤ E L_p + w`. -/
theorem abs_sum_sub_le {ι : Type*} (T : Finset ι) (Cf Lf : ι → ℝ) (c E w : ℝ)
    (h : ∀ p ∈ T, |Cf p - c * Lf p| ≤ E * Lf p + w) :
    |∑ p ∈ T, Cf p - c * ∑ p ∈ T, Lf p| ≤ E * ∑ p ∈ T, Lf p + (T.card : ℝ) * w := by
  have e : ∑ p ∈ T, Cf p - c * ∑ p ∈ T, Lf p = ∑ p ∈ T, (Cf p - c * Lf p) := by
    rw [Finset.mul_sum, Finset.sum_sub_distrib]
  rw [e]
  calc |∑ p ∈ T, (Cf p - c * Lf p)| ≤ ∑ p ∈ T, |Cf p - c * Lf p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ T, (E * Lf p + w) := Finset.sum_le_sum h
    _ = E * ∑ p ∈ T, Lf p + (T.card : ℝ) * w := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]

theorem mul_one_div_mul_cancel {a S : ℝ} (ha : a ≠ 0) : a * (1 / a * S) = S := by
  rw [← mul_assoc, mul_one_div_cancel ha, one_mul]

/-- Final algebra of the Brun step: `E₁ S₁ ≤ ¼ e^{−34(ln ln N)²} ν D`. -/
theorem brun_E1_bound {E1 e S1 F φ m R nbr lnN ν D e34 : ℝ} (hE1 : E1 ≤ 3 * e) (he : 0 ≤ e)
    (hS1 : S1 = 2 * F * m * R * nbr) (hF : 0 ≤ F) (hm : m ≤ 3 * lnN * φ) (hm0 : 0 ≤ m)
    (hφ : 0 ≤ φ) (hR : 0 ≤ R) (hn0 : 0 ≤ nbr) (hn : nbr ≤ 2 * ν) (hν : 0 ≤ ν) (hlnN : 0 ≤ lnN)
    (hD : D = (2 * R + 1) * F * φ) (h96 : 72 * lnN * e ≤ e34) (_hE10 : 0 ≤ E1) :
    E1 * S1 ≤ (1 / 4) * e34 * ν * D := by
  have h1 : 2 * F * m ≤ 2 * F * (3 * lnN * φ) := mul_le_mul_of_nonneg_left hm (by linarith)
  have h2 : 2 * F * m * R ≤ 2 * F * (3 * lnN * φ) * R := mul_le_mul_of_nonneg_right h1 hR
  have hpos : 0 ≤ 2 * F * (3 * lnN * φ) * R :=
    mul_nonneg (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hlnN) hφ)) hR
  have h3 : 2 * F * m * R * nbr ≤ 2 * F * (3 * lnN * φ) * R * (2 * ν) :=
    mul_le_mul h2 hn hn0 hpos
  have h4 : E1 * S1 ≤ (3 * e) * (2 * F * (3 * lnN * φ) * R * (2 * ν)) := by
    rw [hS1]
    exact mul_le_mul hE1 h3 (by
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hF) hm0) hR) hn0)
      (by linarith)
  have hD2 : 2 * (F * φ * R) ≤ D := by
    rw [hD]; nlinarith [mul_nonneg hF hφ]
  have hc0 : 0 ≤ 18 * e * lnN * ν :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) he) hlnN) hν
  have h5 : 18 * e * lnN * ν * (2 * (F * φ * R)) ≤ 18 * e * lnN * ν * D :=
    mul_le_mul_of_nonneg_left hD2 hc0
  have h6 : (3 * e) * (2 * F * (3 * lnN * φ) * R * (2 * ν)) =
      18 * e * lnN * ν * (2 * (F * φ * R)) := by ring
  have hνD : 0 ≤ ν * D := by
    have : 0 ≤ D := by rw [hD]; exact mul_nonneg (mul_nonneg (by linarith) hF) hφ
    exact mul_nonneg hν this
  have h7 : 18 * e * lnN * ν * D ≤ (1 / 4) * e34 * ν * D := by
    have := mul_le_mul_of_nonneg_right h96 hνD
    nlinarith [this]
  linarith

end APAsymp

namespace APAsymp

/-- Final algebra of the edge step. -/
theorem edge_E_bound {φ m E1 η g Sinv F ν R u lnN D e29 : ℝ}
    (hm0 : 0 < m) (hg0 : 0 < g) (hS : Sinv ≤ 10 * u * F * ν) (hS0 : 0 ≤ Sinv) (hu : u ≤ lnN)
    (_hu0 : 0 ≤ u) (hE10 : 0 ≤ E1) (h3E : 3 * lnN * E1 ≤ 1) (hmφ : m ≤ 3 * lnN * φ)
    (hφ : 0 ≤ φ) (hη : 0 ≤ η) (hF : 0 ≤ F) (hν : 0 ≤ ν) (hR : 0 ≤ R) (hlnN : 0 ≤ lnN)
    (hD : D = (2 * R + 1) * F * φ) (he : 1000 * lnN * η ≤ e29) :
    (φ / m + E1) * (8 * η * (2 * (g * m) * R) / g) * Sinv ≤ (1 / 4) * e29 * ν * D := by
  have e1 : (φ / m + E1) * (8 * η * (2 * (g * m) * R) / g) = 16 * η * R * (φ + E1 * m) := by
    have hm' : m ≠ 0 := hm0.ne'
    have hg' : g ≠ 0 := hg0.ne'
    first | (field_simp; ring) | field_simp
  rw [e1]
  have h1 : E1 * m ≤ E1 * (3 * lnN * φ) := mul_le_mul_of_nonneg_left hmφ hE10
  have h2 : E1 * (3 * lnN * φ) ≤ φ := by
    calc E1 * (3 * lnN * φ) = (3 * lnN * E1) * φ := by ring
      _ ≤ 1 * φ := mul_le_mul_of_nonneg_right h3E hφ
      _ = φ := one_mul _
  have h3 : φ + E1 * m ≤ 2 * φ := by linarith
  have hc0 : 0 ≤ 16 * η * R := mul_nonneg (mul_nonneg (by norm_num) hη) hR
  have h4 : 16 * η * R * (φ + E1 * m) ≤ 16 * η * R * (2 * φ) :=
    mul_le_mul_of_nonneg_left h3 hc0
  have h5 : 16 * η * R * (φ + E1 * m) * Sinv ≤ 16 * η * R * (2 * φ) * (10 * u * F * ν) :=
    mul_le_mul h4 hS hS0 (mul_nonneg hc0 (by linarith))
  have h6 : 16 * η * R * (2 * φ) * (10 * u * F * ν) ≤
      16 * η * R * (2 * φ) * (10 * lnN * F * ν) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc0 (by linarith))
    have := mul_le_mul_of_nonneg_right hu (mul_nonneg hF hν)
    nlinarith [this]
  have hT0 : 0 ≤ η * lnN * R * φ * F * ν :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hη hlnN) hR) hφ) hF) hν
  have hνD : 0 ≤ ν * D := by
    have : 0 ≤ D := by rw [hD]; exact mul_nonneg (mul_nonneg (by linarith) hF) hφ
    exact mul_nonneg hν this
  have h7 := mul_le_mul_of_nonneg_right he hνD
  have h8 : 1000 * lnN * η * (ν * D) = 2000 * (η * lnN * R * φ * F * ν) +
      1000 * (η * lnN * φ * F * ν) := by rw [hD]; ring
  have h9 : 0 ≤ η * lnN * φ * F * ν :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hη hlnN) hφ) hF) hν
  have h10 : 16 * η * R * (2 * φ) * (10 * lnN * F * ν) = 320 * (η * lnN * R * φ * F * ν) := by ring
  nlinarith [h5, h6, h7, h8, h9, h10, hT0]

end APAsymp

/-- **L3.5(4a) step (tuple-count error terms)**: the per-tuple additive errors of Lemma 3.3 (at most
`12 z^{2ℓ₀} y₁^{3/5}` each, e.g. `6 z^{2ℓ₀} √r ln r` with `r ≤ y₁^{3/5}`) summed over all tuples
in `P(y₁)^{4u₀−1}` and divided by `D` are `≤ ½ e^{−34(ln ln N)²} ν(z₀)` (this is the second part of
`sum_heavyBound_div_D_le`, stated generally). -/
theorem tuple_err_sum_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, APAsympHyp P y₁ u₀ z₀ R mAP → ∀ A2 : ℝ,
      A2 ≤ 12 * zc P * (y₁ : ℝ) ^ ((3 : ℝ) / 5) →
        A2 * ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) ≤
          (1 / 2) * (exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP) := by
  refine ((mAP_X0_pos_and_cutoff_params.and
    (nu_bounds_ZP_pow_and_lower hC.pnt hC.brunTitchmarsh)).and
    (EvParams.of_eventually
      (Φ := fun P => LargeN P.N ∧ P.llN ^ 4 ≤ (1 / 30000) * Lambda13 (P.N : ℝ)) (by
      filter_upwards [eventually_LargeN, eventually_ll4_le (δ := 1 / 30000) (by norm_num)]
        with N hL h4 P hPN _
      subst hPN; exact ⟨hL, h4⟩))).mono ?_
  rintro P hP ⟨⟨hpar, hsand⟩, hL, hll4⟩ y₁ u₀ z₀ R mAP hA A2 hA2gen
  obtain ⟨hm, hX, -, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hX2 := hA.X0_ge_half hL hX
  obtain ⟨hz0, hz1⟩ := hA.z_lower hX
  have hlo := hA.2.2.2.1
  have hHpos : 0 < H mAP R := lt_of_lt_of_le (mul_pos hX (exp_pos _)) hlo
  have hν := (hsand y₁ u₀ hA.1.1 (z₀ : ℝ) hz0 hA.1.2.2.2).1
  have hω := hA.1.2.1
  have hgy := hA.1.2.2.1
  have hu1 := hA.one_le_u₀
  have hD := D_pos u₀ z₀ R mAP hm
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have hgR : (0 : ℝ) < g z₀ mAP := by exact_mod_cast hg
  have hm'pos : 0 < m' z₀ mAP := m'_pos hm
  have hm'R : (0 : ℝ) < m' z₀ mAP := by exact_mod_cast hm'pos
  have hφpos : (0 : ℝ) < Nat.totient (m' z₀ mAP) := by
    exact_mod_cast Nat.totient_pos.2 hm'pos
  have hFpos : (0 : ℝ) < ((4 * u₀).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hZ0 : 0 ≤ ZP y₁ := ZP_nonneg y₁
  obtain ⟨hBy, -, hu, -, h4u, -⟩ := hA.1.1
  have hu10 : (10 : ℝ) ≤ u₀ := le_trans (le_max_left _ _) hu
  have hl := hL.lam
  have hlogN := hL.logN
  have hUU := hL.U
  have hly := logy_ge hP hL hBy
  have hy1 := one_lt_of_logy_ge hL hly
  have hy0 : (0 : ℝ) < y₁ := by linarith
  have hly0 : (0 : ℝ) < log (y₁ : ℝ) := by linarith
  have hexp1 : exp 1 ≤ log (P.N : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9]) hlogN
  have hlog1 : 1 < log (P.N : ℝ) := by linarith [add_one_le_exp (1 : ℝ)]
  have hL0 : (0 : ℝ) < log (P.N : ℝ) := by linarith
  have hΛ : Ups (P.N : ℝ) * log (log (P.N : ℝ)) = Lambda13 (P.N : ℝ) := Ups_mul_loglog hlog1
  have hll105 := hL.loglog
  have hll0 : 0 ≤ log (log (P.N : ℝ)) := by linarith
  have hllΛ : log (log (P.N : ℝ)) ≤ Lambda13 (P.N : ℝ) / 10 ^ 6 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith only [mul_nonneg (sub_nonneg.2 hUU) hll0, hΛ]
  have hll2 := llN_sq_le hL
  have hlogNle : log (P.N : ℝ) ≤ exp (Lambda13 (P.N : ℝ) / 2) := by
    calc log (P.N : ℝ) = exp (log (log (P.N : ℝ))) := (exp_log (by linarith)).symm
      _ ≤ _ := exp_le_exp.2 (by linarith)
  have hulog : (u₀ : ℝ) ≤ log (P.N : ℝ) := by
    have := Ups_le_log hexp1
    linarith
  have hs0 : 0 < sqrt (u₀ : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsu : sqrt (u₀ : ℝ) ≤ log (P.N : ℝ) := by
    have : sqrt (u₀ : ℝ) ≤ u₀ :=
        Real.sqrt_le_iff.2 ⟨by linarith only [hu10], by nlinarith only [hu10]⟩
    linarith
  have hu0Λ : (u₀ : ℝ) ≤ Lambda13 (P.N : ℝ) / 400 := by
    have hUpsΛ : Ups (P.N : ℝ) * 105 ≤ Lambda13 (P.N : ℝ) := by
      rw [← hΛ]; exact mul_le_mul_of_nonneg_left hll105 (by linarith)
    linarith only [h4u, hUpsΛ]
  have hκ := Params.κ0_bounds
  have hzc0 : 0 ≤ zc P := by unfold zc; positivity

  -- `D`, `H`, `g`, `m'`
  have hmAPg : (mAP : ℝ) = g z₀ mAP * m' z₀ mAP := by
    have h : mAP = g z₀ mAP * m' z₀ mAP := (Nat.mul_div_cancel' (Nat.gcd_dvd_right z₀ mAP)).symm
    have := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at this
    exact this
  have hHg : H mAP R = 2 * ((g z₀ mAP : ℝ) * (m' z₀ mAP : ℝ)) * R := by
    unfold H; rw [hmAPg]
  have hDd : D u₀ z₀ R mAP = (2 * (R : ℝ) + 1) * ((4 * u₀).factorial : ℝ) *
      (Nat.totient (m' z₀ mAP) : ℝ) := by unfold D F; rfl
  have hRr : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  -- `m' ≤ 3 ln N · φ(m')`
  have hmφ : (m' z₀ mAP : ℝ) ≤ 3 * log (P.N : ℝ) * Nat.totient (m' z₀ mAP) := by
    have h1 := totient_ratio_le (m' z₀ mAP) hm'pos
    rw [div_le_iff₀ hφpos] at h1
    have h2 : (omega (m' z₀ mAP) : ℝ) ≤ (omega mAP : ℝ) := by
      have : (m' z₀ mAP).primeFactors ⊆ mAP.primeFactors :=
        Nat.primeFactors_mono (m'_dvd z₀ mAP) hm.ne'
      exact_mod_cast Finset.card_le_card this
    have h3 : ((omega (m' z₀ mAP) : ℝ) + 1) * Nat.totient (m' z₀ mAP) ≤
        3 * log (P.N : ℝ) * Nat.totient (m' z₀ mAP) :=
      mul_le_mul_of_nonneg_right (by linarith) hφpos.le
    linarith
  -- `Z^n ≤ 10 √u₀ (4u₀)! ν`
  have hZn : ZP y₁ ^ (4 * u₀ - 1) ≤ 10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) *
      nu z₀ y₁ u₀ := by
    have h := hν
    rw [div_le_iff₀ hFpos] at h
    have h2 : 1 / (10 * sqrt (u₀ : ℝ)) * ZP y₁ ^ (4 * u₀ - 1) ≤
        nu z₀ y₁ u₀ * ((4 * u₀).factorial : ℝ) := h
    have h3 : (0 : ℝ) < 10 * sqrt (u₀ : ℝ) := by positivity
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ h3] at h2
    linarith
  have hν0 : 0 ≤ nu z₀ y₁ u₀ := nu_nonneg _ _ _
  have he0 : 0 < exp (-34 * P.llN ^ 2) := exp_pos _
  have he35 : 0 < exp (-35 * P.llN ^ 2) := exp_pos _
  -- second part: `A2 |P|^n ≤ ½ e ν D`
  have hpart2 : A2 * ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) ≤
      (1 / 2) * (exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP) := by
    -- cardinality of `P(y₁)`
    have hPc : ((dyadicPrimes y₁).card : ℝ) ≤ y₁ * ZP y₁ := by
      have hq : ∀ q ∈ dyadicPrimes y₁, (1 : ℝ) ≤ y₁ * (1 / (q : ℝ)) := by
        intro q hq
        obtain ⟨hqp, -, hqy⟩ := Weight.mem_primes.1 hq
        have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
        have : (q : ℝ) ≤ y₁ := by exact_mod_cast hqy
        rw [mul_one_div, le_div_iff₀ hq0]; linarith
      calc ((dyadicPrimes y₁).card : ℝ) = ∑ q ∈ dyadicPrimes y₁, (1 : ℝ) := by simp
        _ ≤ ∑ q ∈ dyadicPrimes y₁, (y₁ : ℝ) * (1 / (q : ℝ)) := Finset.sum_le_sum hq
        _ = y₁ * ZP y₁ := by rw [← Finset.mul_sum]; rfl
    have hPcn : ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) ≤
        (y₁ : ℝ) ^ (4 * u₀ - 1) * (10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) *
          nu z₀ y₁ u₀) := by
      calc _ ≤ ((y₁ : ℝ) * ZP y₁) ^ (4 * u₀ - 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hPc _
        _ = (y₁ : ℝ) ^ (4 * u₀ - 1) * ZP y₁ ^ (4 * u₀ - 1) := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hZn (pow_nonneg hy0.le _)
    have hy35 : (y₁ : ℝ) ^ ((3 : ℝ) / 5) = exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) :=
      Real.rpow_def_of_pos hy0 _
    have hcastn : ((4 * u₀ - 1 : ℕ) : ℝ) = 4 * (u₀ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 4 * u₀)]; norm_num
    have hyn : (y₁ : ℝ) ^ (4 * u₀ - 1) = exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)) := by
      rw [← hcastn, exp_nat_mul, exp_log hy0]
    obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 4 * (u₀ : ℝ) * (log (y₁ : ℝ) - κ0) - 2 -
        Lambda13 (P.N : ℝ) / 5 := ⟨_, rfl⟩
    have hHW : (1 / 2) * exp W ≤ H mAP R := by
      have e1 : exp W = exp (4 * (u₀ : ℝ) * (log (y₁ : ℝ) - κ0) - 2) *
          exp (-1 / 5 * Lambda13 (P.N : ℝ)) := by
        rw [← exp_add, hW]; congr 1; ring
      have h1 := mul_le_mul_of_nonneg_right hz1 (exp_pos (-1 / 5 * Lambda13 (P.N : ℝ))).le
      have h2 := mul_le_mul_of_nonneg_right hX2 (exp_pos (-1 / 5 * Lambda13 (P.N : ℝ))).le
      have h3 : X0 z₀ R mAP * exp (-1 / 5 * Lambda13 (P.N : ℝ)) ≤ H mAP R := hlo
      rw [e1]
      linarith only [h1, h2, h3]
    have hgb : (g z₀ mAP : ℝ) ≤ exp (log (y₁ : ℝ) * ((3 : ℝ) / 10)) := by
      have h := hgy
      rw [Real.rpow_def_of_pos hy0] at h
      exact h
    have hDlow : H mAP R * ((4 * u₀).factorial : ℝ) ≤
        3 * (g z₀ mAP : ℝ) * log (P.N : ℝ) * D u₀ z₀ R mAP := by
      rw [hDd, hHg]
      have hk : 0 ≤ (g z₀ mAP : ℝ) * (2 * (R : ℝ) + 1) * ((4 * u₀).factorial : ℝ) :=
        mul_nonneg (mul_nonneg hgR.le (by positivity)) hFpos.le
      linarith only [mul_le_mul_of_nonneg_left hmφ hk,
        mul_nonneg (mul_nonneg hgR.le hFpos.le) hm'R.le]
    have hzc : zc P ≤ exp (Lambda13 (P.N : ℝ) / 10) :=
      (zc_le hL hll4).trans (exp_le_exp.2 (by linarith))
    have hnum2 := heavy_num2 (Lm := Lambda13 (P.N : ℝ)) (ly := log (y₁ : ℝ)) (zc := zc P)
      (s := sqrt (u₀ : ℝ)) (L := log (P.N : ℝ)) (ll2 := P.llN ^ 2) (uk := 4 * (u₀ : ℝ) * κ0)
      hl hly hzc hzc0 hs0.le hsu hlogNle (by linarith)
      (by
        linarith only [mul_le_mul_of_nonneg_left hκ.2.le (by linarith only [hu10] : (0 : ℝ) ≤ u₀),
            hu0Λ])
    have hMnn : 0 ≤ 720 * log (P.N : ℝ) * zc P * sqrt (u₀ : ℝ) *
        (exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) * exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ))) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL0.le) hzc0) hs0.le)
        (mul_nonneg (exp_pos _).le (exp_pos _).le)
    have hA : 720 * (g z₀ mAP : ℝ) * log (P.N : ℝ) * zc P * sqrt (u₀ : ℝ) *
        exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) * exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)) ≤
        exp (-34 * P.llN ^ 2) * H mAP R := by
      have e2 : exp (34 * P.llN ^ 2 + (-(log (y₁ : ℝ) / 10) + 4 * (u₀ : ℝ) * κ0 + 2 +
          Lambda13 (P.N : ℝ) / 5)) * (exp (-34 * P.llN ^ 2) * exp W) =
          exp (log (y₁ : ℝ) * ((3 : ℝ) / 10)) * exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) *
            exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)) := by
        rw [← exp_add, ← exp_add, ← exp_add, ← exp_add, hW]; congr 1; ring
      have hid : 2 * (exp (log (y₁ : ℝ) * ((3 : ℝ) / 10)) *
          (720 * log (P.N : ℝ) * zc P * sqrt (u₀ : ℝ) *
            (exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) * exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ))))) =
          (1440 * zc P * sqrt (u₀ : ℝ) * log (P.N : ℝ) *
            exp (34 * P.llN ^ 2 + (-(log (y₁ : ℝ) / 10) + 4 * (u₀ : ℝ) * κ0 + 2 +
              Lambda13 (P.N : ℝ) / 5))) * (exp (-34 * P.llN ^ 2) * exp W) := by
        calc _ = (1440 * zc P * sqrt (u₀ : ℝ) * log (P.N : ℝ)) *
              (exp (log (y₁ : ℝ) * ((3 : ℝ) / 10)) * exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) *
                exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ))) := by ring
          _ = (1440 * zc P * sqrt (u₀ : ℝ) * log (P.N : ℝ)) *
              (exp (34 * P.llN ^ 2 + (-(log (y₁ : ℝ) / 10) + 4 * (u₀ : ℝ) * κ0 + 2 +
                Lambda13 (P.N : ℝ) / 5)) * (exp (-34 * P.llN ^ 2) * exp W)) := by rw [e2]
          _ = _ := by ring
      have hbound2 : (1440 * zc P * sqrt (u₀ : ℝ) * log (P.N : ℝ) *
            exp (34 * P.llN ^ 2 + (-(log (y₁ : ℝ) / 10) + 4 * (u₀ : ℝ) * κ0 + 2 +
              Lambda13 (P.N : ℝ) / 5))) * (exp (-34 * P.llN ^ 2) * exp W) ≤
          1 * (exp (-34 * P.llN ^ 2) * exp W) :=
        mul_le_mul_of_nonneg_right hnum2 (by positivity)
      have hgY : (g z₀ mAP : ℝ) * (720 * log (P.N : ℝ) * zc P * sqrt (u₀ : ℝ) *
          (exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) * exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)))) ≤
          exp (log (y₁ : ℝ) * ((3 : ℝ) / 10)) * (720 * log (P.N : ℝ) * zc P * sqrt (u₀ : ℝ) *
            (exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) * exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)))) :=
        mul_le_mul_of_nonneg_right hgb hMnn
      have hWH := mul_le_mul_of_nonneg_left hHW he0.le
      linarith only [hid, hbound2, hgY, hWH]
    have hA2' : A2 ≤ 12 * zc P * exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) := by
      rw [← hy35]; exact hA2gen
    have h2 : A2 * ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) ≤
        (12 * zc P * exp (log (y₁ : ℝ) * ((3 : ℝ) / 5))) *
          (exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)) *
            (10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) * nu z₀ y₁ u₀)) := by
      refine mul_le_mul hA2' ?_ (pow_nonneg (Nat.cast_nonneg _) _)
        (mul_nonneg (mul_nonneg (by norm_num) hzc0) (exp_pos _).le)
      rw [← hyn]; exact hPcn
    have hc0 : 0 < 3 * (g z₀ mAP : ℝ) * log (P.N : ℝ) := mul_pos (mul_pos (by norm_num) hgR) hL0
    refine le_of_mul_le_mul_left ?_ hc0
    have hnf : 0 ≤ nu z₀ y₁ u₀ * ((4 * u₀).factorial : ℝ) := mul_nonneg hν0 hFpos.le
    have h3 := mul_le_mul_of_nonneg_right
      (show 360 * (g z₀ mAP : ℝ) * log (P.N : ℝ) * zc P * sqrt (u₀ : ℝ) *
        exp (log (y₁ : ℝ) * ((3 : ℝ) / 5)) * exp ((4 * (u₀ : ℝ) - 1) * log (y₁ : ℝ)) ≤
          (1 / 2) * (exp (-34 * P.llN ^ 2) * H mAP R) by linarith [hA]) hnf
    have h4 := mul_le_mul_of_nonneg_left hDlow
      (show 0 ≤ (1 / 2) * (exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀) from
        mul_nonneg (by norm_num) (mul_nonneg he0.le hν0))
    have h5 := mul_le_mul_of_nonneg_left h2 hc0.le
    linarith [h3, h4, h5]
  exact hpart2

/-- **L3.5(4a) step (principal term, Brun part)** (PDF p. 22): for the indicator
`1_{[1,1+δ₁]}` (so `M_prin = ∑_{X₀ ≤ g n′ ≤ X₀+H} w′(n′)`), Lemma 3.3(1) on each `J_P`, the
cancellation `(g_AP m′)^{-1} = m_AP^{-1} = 2R/H`, `m′/φ(m′) ≤ 3 ln N`,
`g_AP X₀/(y₁ H) ≤ y₁^{-7/10} L_N(1/3,1/5) ≤ y₁^{-0.68}`, and
`Z_𝒫(y₁)^{4u₀−1}/(4u₀)! ≤ 10 √u₀ ν(z₀;y₁,u₀)` give
`|M_prin/D − (2R/(2R+1)) ν̄_{m′}(X₀, H)| ≤ e^{−34(ln ln N)²} ν(z₀)`
(`ν̄_{m′}` = `nubarRed`, the sum over `P_{m′}(y₁)^{4u₀−1}`). -/
theorem abs_Mψ_indicator_sub_nubarRed_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, APAsympHyp P y₁ u₀ z₀ R mAP →
      |Mψ y₁ u₀ z₀ R mAP ((Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) / D u₀ z₀ R mAP -
          (2 * (R : ℝ) / (2 * R + 1)) *
            nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP)| ≤
        exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  refine ((mAP_X0_pos_and_cutoff_params.and (abs_nu_nubar_sub_nu_le hC.pnt hC.brunTitchmarsh)).and
    ((tuple_err_sum_le hC).and
      (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
        filter_upwards [eventually_LargeN] with N hL P hPN _
        subst hPN; exact hL)))).mono ?_
  rintro P hP ⟨⟨hpar, hcont⟩, hcerr, hL⟩ y₁ u₀ z₀ R mAP hA
  obtain ⟨hm, hX, ⟨hδ0, hδ⟩, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hlo := hA.2.2.2.1
  have hhi := hA.2.2.2.2
  have hmR : (0 : ℝ) ≤ mAP * R := by positivity
  have hXz : X0 z₀ R mAP ≤ z₀ := by unfold X0; linarith
  have hz0 : (0 : ℝ) < z₀ := lt_of_lt_of_le hX hXz
  have he0 : 0 < exp (-29 * P.llN ^ 2) := exp_pos _
  have hHpos : 0 < H mAP R := lt_of_lt_of_le (mul_pos hX (exp_pos _)) hlo
  have hXe : X0 z₀ R mAP * exp (-29 * P.llN ^ 2) ≤ z₀ * exp (-29 * P.llN ^ 2) :=
    mul_le_mul_of_nonneg_right hXz he0.le
  have hc := (hcont y₁ u₀ hA.1.1 (z₀ : ℝ) hz0 hA.1.2.2.2 (X0 z₀ R mAP) (H mAP R)
    (by
      rw [abs_le]
      have hH2' : H mAP R = 2 * (mAP * R) := by unfold H; ring
      unfold X0 at hXe hhi ⊢
      constructor <;> linarith only [hhi, hH2', hmR, mul_nonneg hmR he0.le,
        mul_nonneg he0.le hz0.le])
    hHpos (by linarith)).2
  have hν0 : 0 ≤ nu z₀ y₁ u₀ := nu_nonneg _ _ _
  have h28 : exp (-28 * P.llN ^ 2) ≤ 1 := by
    rw [exp_le_one_iff]; linarith only [sq_nonneg P.llN]
  have hnb : nubar (X0 z₀ R mAP) (H mAP R) y₁ u₀ ≤ 2 * nu z₀ y₁ u₀ := by
    have h1 := (abs_le.1 hc).2
    nlinarith [mul_le_mul_of_nonneg_right h28 hν0]
  have hnbr_le := nubarRed_le_nubar (X0 z₀ R mAP) (H mAP R) hHpos.le y₁ u₀ (m' z₀ mAP)
  have hnbr0 : 0 ≤ nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) := by
    have := hHpos.le
    unfold nubarRed
    positivity
  have hnbr2 : nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) ≤ 2 * nu z₀ y₁ u₀ :=
    hnbr_le.trans hnb
  -- basic positivity
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have hgR : (0 : ℝ) < g z₀ mAP := by exact_mod_cast hg
  have hm'pos : 0 < m' z₀ mAP := m'_pos hm
  have hm'R : (0 : ℝ) < m' z₀ mAP := by exact_mod_cast hm'pos
  have hφpos : (0 : ℝ) < Nat.totient (m' z₀ mAP) := by exact_mod_cast Nat.totient_pos.2 hm'pos
  have hFpos : (0 : ℝ) < ((4 * u₀).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hD0 := D_pos u₀ z₀ R mAP hm
  have hDd : D u₀ z₀ R mAP = (2 * (R : ℝ) + 1) * ((4 * u₀).factorial : ℝ) *
      (Nat.totient (m' z₀ mAP) : ℝ) := by unfold D F; rfl
  have hmAPg : (mAP : ℝ) = g z₀ mAP * m' z₀ mAP := by
    have h : mAP = g z₀ mAP * m' z₀ mAP := (Nat.mul_div_cancel' (Nat.gcd_dvd_right z₀ mAP)).symm
    have := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at this
    exact this
  have hHg : H mAP R = 2 * ((g z₀ mAP : ℝ) * (m' z₀ mAP : ℝ)) * R := by
    unfold H; rw [hmAPg]
  have hRr : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hδX : δ1 z₀ R mAP * X0 z₀ R mAP = H mAP R := by
    unfold δ1; exact div_mul_cancel₀ _ hX.ne'
  have hb' : (1 + δ1 z₀ R mAP) * X0 z₀ R mAP = X0 z₀ R mAP + H mAP R := by
    rw [add_mul, one_mul, hδX]
  have hLn : 0 < log (P.N : ℝ) := by have := hL.logN; linarith
  have hmφ : (m' z₀ mAP : ℝ) ≤ 3 * log (P.N : ℝ) * Nat.totient (m' z₀ mAP) := by
    have h1 := totient_ratio_le (m' z₀ mAP) hm'pos
    rw [div_le_iff₀ hφpos] at h1
    have h2 : (omega (m' z₀ mAP) : ℝ) ≤ (omega mAP : ℝ) := by
      have : (m' z₀ mAP).primeFactors ⊆ mAP.primeFactors :=
        Nat.primeFactors_mono (m'_dvd z₀ mAP) hm.ne'
      exact_mod_cast Finset.card_le_card this
    have h3 : ((omega (m' z₀ mAP) : ℝ) + 1) * Nat.totient (m' z₀ mAP) ≤
        3 * log (P.N : ℝ) * Nat.totient (m' z₀ mAP) :=
      mul_le_mul_of_nonneg_right (by linarith [hA.1.2.1, hL.logN]) hφpos.le
    linarith
  -- the numerical constants `z`, `ℓ₀`
  obtain ⟨hz16, hℓ0, hz_ge, hl_ge⟩ := z_facts hL
  have hωm : (omega (m' z₀ mAP) : ℝ) ≤ 2 * log (P.N : ℝ) := by
    have h2 : (omega (m' z₀ mAP) : ℝ) ≤ (omega mAP : ℝ) := by
      have : (m' z₀ mAP).primeFactors ⊆ mAP.primeFactors :=
        Nat.primeFactors_mono (m'_dvd z₀ mAP) hm.ne'
      exact_mod_cast Finset.card_le_card this
    exact h2.trans hA.1.2.1
  have hcoef := coef_le hL hωm
  have hz0' : (0 : ℝ) < ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) := by linarith
  have hE1def : 2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) =
      2 * ((omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ)) := mul_div_assoc _ _ _
  have hE1 : 2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
      2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)) ≤ 3 * exp (-35 * P.llN ^ 2) := by
    linarith
  have hE10 : 0 ≤ 2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
      2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)) := by positivity
  have hzc := zc_ge hL
  have hzc0 : 0 ≤ zc P := le_trans (exp_pos _).le hzc
  have hωzc : (omega (m' z₀ mAP) : ℝ) ≤ (1 / 2) * zc P := by
    have hb5 := (lnN_le_exp hL).1
    have h5 : exp (5 * P.llN ^ 2) ≤ exp (40 * P.llN ^ 2) :=
      exp_le_exp.2 (by linarith only [sq_nonneg P.llN])
    linarith
  have hzcd : ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ^ (2 * ⌈35 * P.llN ^ 2⌉₊) = zc P := rfl
  -- the tuples
  have hpr : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP), ∀ i, (p i).Prime := fun p hp i =>
    (Weight.mem_primes.1 (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hp i)).1).1
  have hPpos : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP), 0 < ∏ i, p i := fun p hp =>
    Finset.prod_pos fun i _ => (hpr p hp i).pos
  have hsupp2 : ∀ u : ℝ, 0 < u →
      (Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator (1 : ℝ → ℝ) u ≠ 0 → u ≤ 2 := by
    intro u hu hne
    by_contra hlt
    push Not at hlt
    apply hne
    rw [Set.indicator_of_notMem]
    intro hmem
    linarith [hmem.2]
  have hMind := Mψ_eq_tuples y₁ u₀ z₀ R mAP hm hX hXz
    ((Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) hsupp2
  obtain ⟨Lf, hLf⟩ : ∃ Lf : (Fin (4 * u₀ - 1) → ℕ) → ℝ, ∀ p, Lf p =
      max 0 (min (X0 z₀ R mAP + H mAP R) ((y₁ : ℝ) * ((∏ i, p i : ℕ) : ℝ)) -
        max (X0 z₀ R mAP) ((y₁ : ℝ) * ((∏ i, p i : ℕ) : ℝ) / 2)) /
        ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)) := ⟨_, fun _ => rfl⟩
  obtain ⟨Cf, hCf⟩ : ∃ Cf : (Fin (4 * u₀ - 1) → ℕ) → ℝ, ∀ p, Cf p =
      ((Kwin y₁ (g z₀ mAP) (m' z₀ mAP)
        (1 * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)))
        ((1 + δ1 z₀ R mAP) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)))).card : ℝ) :=
    ⟨_, fun _ => rfl⟩
  have hMind' : Mψ y₁ u₀ z₀ R mAP ((Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) =
      ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), Cf p := by
    rw [hMind]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hCf]
    exact sum_indicator_Icc hX hg (hPpos p hp) 1 (1 + δ1 z₀ R mAP)
  have hpt : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
      |Cf p - (Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP * Lf p| ≤
        (2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
          2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ))) * Lf p +
          (2 * zc P + (omega (m' z₀ mAP) : ℝ)) := by
    intro p hp
    have hPp := hPpos p hp
    have hPR : (0 : ℝ) < ((∏ i, p i : ℕ) : ℝ) := by exact_mod_cast hPp
    have hq : (0 : ℝ) < (g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ) := mul_pos hgR hPR
    have hℓ : 0 ≤ 1 * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)) :=
      div_nonneg (by linarith) hq.le
    have hK := Kwin_count (y₁ := y₁) (g := g z₀ mAP) (m := m' z₀ mAP) hg hm'pos
      (h := (1 + δ1 z₀ R mAP) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)))
      hℓ hz16 hℓ0
    have hwl := win_len (y₁ := y₁) hg hPp (1 * X0 z₀ R mAP) ((1 + δ1 z₀ R mAP) * X0 z₀ R mAP)
    have e : max 0 (min ((1 + δ1 z₀ R mAP) * X0 z₀ R mAP) ((y₁ : ℝ) * ((∏ i, p i : ℕ) : ℝ)) -
          max (1 * X0 z₀ R mAP) ((y₁ : ℝ) * ((∏ i, p i : ℕ) : ℝ) / 2)) =
        max 0 (min (X0 z₀ R mAP + H mAP R) ((y₁ : ℝ) * ((∏ i, p i : ℕ) : ℝ)) -
          max (X0 z₀ R mAP) ((y₁ : ℝ) * ((∏ i, p i : ℕ) : ℝ) / 2)) := by
      rw [one_mul, hb']
    rw [hwl, e, ← hLf p] at hK
    rw [hCf p]
    rw [hzcd] at hK
    linarith
  have hsum := abs_sum_sub_le (redTuples y₁ u₀ (m' z₀ mAP)) Cf Lf
    ((Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP)
    (2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
      2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)))
    (2 * zc P + (omega (m' z₀ mAP) : ℝ)) hpt
  rw [← hMind'] at hsum
  -- `g · ∑ L = F H ν̄_red`
  have hS1g : (g z₀ mAP : ℝ) * ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), Lf p =
      ((4 * u₀).factorial : ℝ) * H mAP R *
        nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) := by
    have hFH : ((4 * u₀).factorial : ℝ) * H mAP R ≠ 0 := (mul_pos hFpos hHpos).ne'
    have e1 : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP), (g z₀ mAP : ℝ) * Lf p =
        max 0 (min (X0 z₀ R mAP + H mAP R) ((y₁ : ℝ) * ((∏ i, p i : ℕ) : ℝ)) -
          max (X0 z₀ R mAP) ((y₁ : ℝ) * ((∏ i, p i : ℕ) : ℝ) / 2)) / ((∏ i, p i : ℕ) : ℝ) := by
      intro p hp
      rw [hLf p, ← mul_div_assoc, mul_div_mul_left _ _ hgR.ne']
    rw [Finset.mul_sum, Finset.sum_congr rfl e1]
    unfold nubarRed
    exact (mul_one_div_mul_cancel hFH).symm
  have hS1 : ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), Lf p =
      2 * ((4 * u₀).factorial : ℝ) * m' z₀ mAP * R *
        nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) := by
    refine mul_left_cancel₀ hgR.ne' ?_
    rw [hS1g, hHg]; ring
  have hLf0 : ∀ p, 0 ≤ Lf p := fun p => by
    rw [hLf p]
    exact div_nonneg (le_max_left _ _) (mul_nonneg hgR.le (Nat.cast_nonneg _))
  -- the identity for the main term
  have hcD : (2 * (R : ℝ) / (2 * R + 1)) *
      nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) * D u₀ z₀ R mAP =
      (Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP * ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), Lf p := by
    rw [hDd, hS1]
    have h2R : (2 * (R : ℝ) + 1) ≠ 0 := by positivity
    have hm'0 : (m' z₀ mAP : ℝ) ≠ 0 := hm'R.ne'
    first | (field_simp; ring) | field_simp
  -- the tuple-count error term
  have hcard : ((redTuples y₁ u₀ (m' z₀ mAP)).card : ℝ) ≤
      ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) := by
    have hSD : redPrimes y₁ (m' z₀ mAP) ⊆ dyadicPrimes y₁ := Finset.filter_subset _ _
    have hcardS : ((redPrimes y₁ (m' z₀ mAP)).card : ℝ) ≤ ((dyadicPrimes y₁).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hSD
    have hcardT : ((redTuples y₁ u₀ (m' z₀ mAP)).card : ℝ) =
        ((redPrimes y₁ (m' z₀ mAP)).card : ℝ) ^ (4 * u₀ - 1) := by
      unfold redTuples; rw [Fintype.card_piFinset]; simp
    rw [hcardT]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcardS _
  have hy1 : (1 : ℝ) ≤ y₁ := by
    have hy2 := two_g_lt hP hL hA
    have : 1 ≤ y₁ := by omega
    exact_mod_cast this
  have hA2 : 2 * zc P + (omega (m' z₀ mAP) : ℝ) ≤ 12 * zc P * (y₁ : ℝ) ^ ((3 : ℝ) / 5) := by
    have h1 : (1 : ℝ) ≤ (y₁ : ℝ) ^ ((3 : ℝ) / 5) := Real.one_le_rpow hy1 (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left h1 hzc0, hωzc, hzc0]
  have hce := hcerr y₁ u₀ z₀ R mAP hA _ hA2
  have hN : ((redTuples y₁ u₀ (m' z₀ mAP)).card : ℝ) * (2 * zc P + (omega (m' z₀ mAP) : ℝ)) ≤
      (1 / 2) * (exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP) := by
    have h0 : 0 ≤ 2 * zc P + (omega (m' z₀ mAP) : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) (omega (m' z₀ mAP)); linarith
    calc _ ≤ ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) * (2 * zc P + (omega (m' z₀ mAP) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard h0
      _ = (2 * zc P + (omega (m' z₀ mAP) : ℝ)) * ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) :=
          mul_comm _ _
      _ ≤ _ := hce
  -- the `E₁` term
  have h1000 := (lnN_le_exp hL).2
  have h96 : 72 * log (P.N : ℝ) * exp (-35 * P.llN ^ 2) ≤ exp (-34 * P.llN ^ 2) := by
    have e : exp (P.llN ^ 2) * exp (-35 * P.llN ^ 2) = exp (-34 * P.llN ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have := mul_le_mul_of_nonneg_right h1000 (exp_pos (-35 * P.llN ^ 2)).le
    linarith only [this, e, mul_pos hLn (exp_pos (-35 * P.llN ^ 2))]
  have hE1S := brun_E1_bound (E1 := 2 * (omega (m' z₀ mAP) : ℝ) /
      ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) + 2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)))
    (e := exp (-35 * P.llN ^ 2)) (S1 := ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), Lf p)
    (F := ((4 * u₀).factorial : ℝ)) (φ := (Nat.totient (m' z₀ mAP) : ℝ)) (m := (m' z₀ mAP : ℝ))
    (R := (R : ℝ)) (nbr := nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP))
    (lnN := log (P.N : ℝ)) (ν := nu z₀ y₁ u₀) (D := D u₀ z₀ R mAP)
    (e34 := exp (-34 * P.llN ^ 2)) hE1 (exp_pos _).le hS1 hFpos.le hmφ hm'R.le hφpos.le hRr hnbr0
    hnbr2 hν0 hLn.le hDd h96 hE10
  -- conclusion
  have hid : (2 * (R : ℝ) / (2 * R + 1)) *
      nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) =
        ((Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP * ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), Lf p) /
          D u₀ z₀ R mAP := by
    rw [← hcD]; exact (mul_div_cancel_right₀ _ hD0.ne').symm
  rw [hid, ← sub_div, abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
  have hνD : 0 ≤ exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP :=
    mul_nonneg (mul_nonneg (exp_pos _).le hν0) hD0.le
  linarith [hsum, hE1S, hN, hνD]


/-- **L3.5(4a) step (principal term, restored tuples)** (PDF p. 22): restoring the
tuples with some `pᵢ ∣ m′` adds at most `(4u₀−1) 2^{ω(m′)} y₁^{-1} Z_P^{4u₀−2}/(4u₀)! ≪
y₁^{-1/2} ν(z₀)` (part (3)). -/
theorem nubar_sub_nubarRed_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, APAsympHyp P y₁ u₀ z₀ R mAP →
      nubar (X0 z₀ R mAP) (H mAP R) y₁ u₀ -
          nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) ≤
        (1 / 2) * exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  obtain ⟨y₀, hy₀⟩ := ZP_lower hC.pnt
  refine ((mAP_X0_pos_and_cutoff_params.and
    (nu_bounds_ZP_pow_and_lower hC.pnt hC.brunTitchmarsh)).and
    ((admissible_y_ge y₀).and (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
      filter_upwards [eventually_LargeN] with N hL P hPN _
      subst hPN; exact hL)))).mono ?_
  rintro P hP ⟨⟨hpar, hsand⟩, hyge, hL⟩ y₁ u₀ z₀ R mAP hA
  obtain ⟨hm, hX, -, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hlo := hA.2.2.2.1
  have hHpos : 0 < H mAP R := lt_of_lt_of_le (mul_pos hX (exp_pos _)) hlo
  have hmR : (0 : ℝ) ≤ mAP * R := by positivity
  have hz0 : (0 : ℝ) < z₀ := by unfold X0 at hX; linarith
  have hν := (hsand y₁ u₀ hA.1.1 (z₀ : ℝ) hz0 hA.1.2.2.2).1
  have hy : y₀ ≤ (y₁ : ℝ) := hyge y₁ u₀ hA.1.1
  have hZlow := hy₀ y₁ hy
  have hu1 : 1 ≤ u₀ := hA.one_le_u₀
  have hω := hA.1.2.1
  have hkey := gap_key hP hL hA.1.1
  obtain ⟨hBy, -, hu, -, h4u, -⟩ := hA.1.1
  have hl := hL.lam
  have hly := logy_ge hP hL hBy
  have hy1 := one_lt_of_logy_ge hL hly
  have hy0 : (0 : ℝ) < y₁ := by linarith
  have hly0 : 0 < log (y₁ : ℝ) := by linarith
  have hexp1 : exp 1 ≤ log (P.N : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9]) hL.logN
  have hL0 : 0 < log (P.N : ℝ) := by linarith [add_one_le_exp (1 : ℝ)]
  have hu10 : (10 : ℝ) ≤ u₀ := le_trans (le_max_left _ _) hu
  have hs0 : 0 < sqrt (u₀ : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hFpos : (0 : ℝ) < ((4 * u₀).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hZ0 : 0 ≤ ZP y₁ := ZP_nonneg y₁
  -- the cancellation structure
  have hsub : redTuples y₁ u₀ (m' z₀ mAP) ⊆ primeTuples y₁ u₀ := by
    intro p hp
    unfold redTuples at hp
    unfold primeTuples
    rw [Fintype.mem_piFinset] at hp ⊢
    intro i
    exact (Finset.mem_filter.1 (hp i)).1
  have hSD : redPrimes y₁ (m' z₀ mAP) ⊆ dyadicPrimes y₁ := Finset.filter_subset _ _
  obtain ⟨T, hT⟩ : ∃ T : (Fin (4 * u₀ - 1) → ℕ) → ℝ, ∀ p, T p =
      max 0 (min (X0 z₀ R mAP + H mAP R) (y₁ * (∏ i, p i : ℕ)) -
        max (X0 z₀ R mAP) (y₁ * (∏ i, p i : ℕ) / 2)) / ((∏ i, p i : ℕ) : ℝ) := ⟨_, fun _ => rfl⟩
  have hnub : nubar (X0 z₀ R mAP) (H mAP R) y₁ u₀ =
      1 / (((4 * u₀).factorial : ℝ) * H mAP R) * ∑ p ∈ primeTuples y₁ u₀, T p := by
    unfold nubar; simp only [hT]
  have hnubR : nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) =
      1 / (((4 * u₀).factorial : ℝ) * H mAP R) * ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), T p := by
    unfold nubarRed; simp only [hT]
  have hTle : ∀ p : Fin (4 * u₀ - 1) → ℕ,
      T p ≤ H mAP R * (1 / ((∏ i, p i : ℕ) : ℝ)) := by
    intro p
    rw [hT]
    have hN : max 0 (min (X0 z₀ R mAP + H mAP R) (y₁ * (∏ i, p i : ℕ)) -
        max (X0 z₀ R mAP) (y₁ * (∏ i, p i : ℕ) / 2)) ≤ H mAP R := by
      refine max_le hHpos.le ?_
      linarith [min_le_left (X0 z₀ R mAP + H mAP R) ((y₁ : ℝ) * ((∏ i, p i : ℕ) : ℝ)),
        le_max_left (X0 z₀ R mAP) ((y₁ : ℝ) * ((∏ i, p i : ℕ) : ℝ) / 2)]
    calc _ = max 0 (min (X0 z₀ R mAP + H mAP R) (y₁ * (∏ i, p i : ℕ)) -
          max (X0 z₀ R mAP) (y₁ * (∏ i, p i : ℕ) / 2)) * (1 / ((∏ i, p i : ℕ) : ℝ)) := by ring
      _ ≤ H mAP R * (1 / ((∏ i, p i : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
  have hsd := Finset.sum_sdiff hsub (f := T)
  have hsd' := Finset.sum_sdiff hsub (f := fun p => H mAP R * (1 / ((∏ i, p i : ℕ) : ℝ)))
  have hle : ∑ p ∈ primeTuples y₁ u₀ \ redTuples y₁ u₀ (m' z₀ mAP), T p ≤
      ∑ p ∈ primeTuples y₁ u₀ \ redTuples y₁ u₀ (m' z₀ mAP),
        H mAP R * (1 / ((∏ i, p i : ℕ) : ℝ)) := Finset.sum_le_sum fun p _ => hTle p
  have hZP : ∑ p ∈ primeTuples y₁ u₀, H mAP R * (1 / ((∏ i, p i : ℕ) : ℝ)) =
      H mAP R * ZP y₁ ^ (4 * u₀ - 1) := by
    rw [← Finset.mul_sum]; unfold primeTuples ZP; rw [sum_pi_inv]
  have hZR : ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), H mAP R * (1 / ((∏ i, p i : ℕ) : ℝ)) =
      H mAP R * (∑ q ∈ redPrimes y₁ (m' z₀ mAP), (1 : ℝ) / (q : ℝ)) ^ (4 * u₀ - 1) := by
    rw [← Finset.mul_sum]; unfold redTuples; rw [sum_pi_inv]
  -- `Z`, `Zr`, `c`
  have hZc := Finset.sum_sdiff hSD (f := fun q : ℕ => (1 : ℝ) / (q : ℝ))
  have hZdef : ZP y₁ = ∑ q ∈ dyadicPrimes y₁, (1 : ℝ) / (q : ℝ) := rfl
  obtain ⟨Zr, hZr⟩ : ∃ Zr : ℝ, Zr = ∑ q ∈ redPrimes y₁ (m' z₀ mAP), (1 : ℝ) / (q : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∑ q ∈ dyadicPrimes y₁ \ redPrimes y₁ (m' z₀ mAP),
      (1 : ℝ) / (q : ℝ) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]; exact Finset.sum_nonneg fun q _ => by positivity
  have hZr0 : 0 ≤ Zr := by
    rw [hZr]; exact Finset.sum_nonneg fun q _ => by positivity
  have hZrc : ZP y₁ = c + Zr := by rw [hZdef, hc, hZr]; exact hZc.symm
  have hcb : c ≤ 4 * log (P.N : ℝ) / y₁ := by
    have hq : ∀ q ∈ dyadicPrimes y₁ \ redPrimes y₁ (m' z₀ mAP),
        (1 : ℝ) / (q : ℝ) ≤ 2 / y₁ := by
      intro q hq
      obtain ⟨hqD, -⟩ := Finset.mem_sdiff.1 hq
      obtain ⟨hqp, hq2, -⟩ := Weight.mem_primes.1 hqD
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
      rw [div_le_div_iff₀ hq0 hy0]
      have : (y₁ : ℝ) < 2 * q := by exact_mod_cast hq2
      linarith
    have hcard := card_bad_le y₁ z₀ mAP hm
    calc c ≤ ∑ q ∈ dyadicPrimes y₁ \ redPrimes y₁ (m' z₀ mAP), (2 : ℝ) / y₁ := by
          rw [hc]; exact Finset.sum_le_sum hq
      _ = ((dyadicPrimes y₁ \ redPrimes y₁ (m' z₀ mAP)).card : ℝ) * (2 / y₁) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * log (P.N : ℝ)) * (2 / y₁) :=
          mul_le_mul_of_nonneg_right (hcard.trans hω) (by positivity)
      _ = 4 * log (P.N : ℝ) / y₁ := by ring
  -- the difference
  have hnk : (4 * u₀ - 1 : ℕ) = (4 * u₀ - 2) + 1 := by omega
  have hnk1 : (4 * u₀ - 1 - 1 : ℕ) = 4 * u₀ - 2 := by omega
  have hpw := pow_sub_pow_le (a := Zr) (b := ZP y₁) (4 * u₀ - 1) hZr0 (by linarith)
  rw [hnk1] at hpw
  have hd : nubar (X0 z₀ R mAP) (H mAP R) y₁ u₀ -
      nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) ≤
      (1 / ((4 * u₀).factorial : ℝ)) *
        (((4 * u₀ - 1 : ℕ) : ℝ) * ZP y₁ ^ (4 * u₀ - 2) * c) := by
    rw [hnub, hnubR, ← mul_sub]
    have h1 : ∑ p ∈ primeTuples y₁ u₀, T p - ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), T p =
        ∑ p ∈ primeTuples y₁ u₀ \ redTuples y₁ u₀ (m' z₀ mAP), T p := by linarith
    have h2 : ∑ p ∈ primeTuples y₁ u₀ \ redTuples y₁ u₀ (m' z₀ mAP),
          H mAP R * (1 / ((∏ i, p i : ℕ) : ℝ)) =
        H mAP R * (ZP y₁ ^ (4 * u₀ - 1) - Zr ^ (4 * u₀ - 1)) := by
      rw [← hZr] at hZR
      rw [mul_sub]
      linarith
    have hpref : 0 ≤ 1 / (((4 * u₀).factorial : ℝ) * H mAP R) :=
      div_nonneg zero_le_one (mul_pos hFpos hHpos).le
    have hHne : H mAP R ≠ 0 := hHpos.ne'
    have hF0' : ((4 * u₀).factorial : ℝ) ≠ 0 := hFpos.ne'
    have h3 : 1 / (((4 * u₀).factorial : ℝ) * H mAP R) * H mAP R =
        1 / ((4 * u₀).factorial : ℝ) := by
      field_simp
    calc 1 / (((4 * u₀).factorial : ℝ) * H mAP R) *
          (∑ p ∈ primeTuples y₁ u₀, T p - ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), T p)
        ≤ 1 / (((4 * u₀).factorial : ℝ) * H mAP R) *
          (H mAP R * (ZP y₁ ^ (4 * u₀ - 1) - Zr ^ (4 * u₀ - 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ hpref
          rw [h1, ← h2]; exact hle
      _ = (1 / ((4 * u₀).factorial : ℝ)) * (ZP y₁ ^ (4 * u₀ - 1) - Zr ^ (4 * u₀ - 1)) := by
          rw [← h3]; ring
      _ ≤ (1 / ((4 * u₀).factorial : ℝ)) *
          (((4 * u₀ - 1 : ℕ) : ℝ) * ZP y₁ ^ (4 * u₀ - 2) * c) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : ZP y₁ - Zr = c := by linarith
          rw [this] at hpw
          exact hpw
  -- final numerics
  have he0 : 0 < exp (-34 * P.llN ^ 2) := exp_pos _
  have hE1 : exp (-34 * P.llN ^ 2) * exp (34 * P.llN ^ 2) = 1 := by
    rw [← exp_add, show -34 * P.llN ^ 2 + 34 * P.llN ^ 2 = 0 by ring, exp_zero]
  have hk0 : (0 : ℝ) ≤ ((4 * u₀ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hk4 : ((4 * u₀ - 1 : ℕ) : ℝ) ≤ 4 * (u₀ : ℝ) := by
    have : (4 * u₀ - 1 : ℕ) ≤ 4 * u₀ := Nat.sub_le _ _
    exact_mod_cast this
  have hkeyR : 240 * ((4 * u₀ - 1 : ℕ) : ℝ) * sqrt u₀ * log (P.N : ℝ) * log (y₁ : ℝ) ≤
      exp (-34 * P.llN ^ 2) * y₁ := by
    have h2 : 240 * ((4 * u₀ - 1 : ℕ) : ℝ) * sqrt u₀ * log (P.N : ℝ) * log (y₁ : ℝ) ≤
        240 * (4 * (u₀ : ℝ)) * sqrt u₀ * log (P.N : ℝ) * log (y₁ : ℝ) := by
      have : 240 * ((4 * u₀ - 1 : ℕ) : ℝ) ≤ 240 * (4 * (u₀ : ℝ)) := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right this hs0.le) hL0.le) hly0.le
    have h3 : exp (-34 * P.llN ^ 2) * (240 * (4 * (u₀ : ℝ)) * sqrt u₀ * log (P.N : ℝ) *
        log (y₁ : ℝ) * exp (34 * P.llN ^ 2)) =
        240 * (4 * (u₀ : ℝ)) * sqrt u₀ * log (P.N : ℝ) * log (y₁ : ℝ) := by
      calc _ = (240 * (4 * (u₀ : ℝ)) * sqrt u₀ * log (P.N : ℝ) * log (y₁ : ℝ)) *
            (exp (-34 * P.llN ^ 2) * exp (34 * P.llN ^ 2)) := by ring
        _ = _ := by rw [hE1, mul_one]
    have h4 := mul_le_mul_of_nonneg_left hkey he0.le
    linarith
  have hkZ : ((4 * u₀ - 1 : ℕ) : ℝ) * (4 * log (P.N : ℝ) / y₁) ≤
      exp (-34 * P.llN ^ 2) * ZP y₁ / (20 * sqrt u₀) := by
    have h60 : (0 : ℝ) < 60 * sqrt u₀ * log (y₁ : ℝ) := mul_pos (mul_pos (by norm_num) hs0) hly0
    have h20 : (0 : ℝ) < 20 * sqrt u₀ := mul_pos (by norm_num) hs0
    have h3ly : (0 : ℝ) < 3 * log (y₁ : ℝ) := by linarith
    have h1 : ((4 * u₀ - 1 : ℕ) : ℝ) * (4 * log (P.N : ℝ) / y₁) ≤
        exp (-34 * P.llN ^ 2) / (60 * sqrt u₀ * log y₁) := by
      rw [show ((4 * u₀ - 1 : ℕ) : ℝ) * (4 * log (P.N : ℝ) / y₁) =
          4 * ((4 * u₀ - 1 : ℕ) : ℝ) * log (P.N : ℝ) / y₁ by ring,
        div_le_div_iff₀ hy0 h60]
      linarith only [hkeyR]
    have h2 : exp (-34 * P.llN ^ 2) / (60 * sqrt u₀ * log y₁) ≤
        exp (-34 * P.llN ^ 2) * ZP y₁ / (20 * sqrt u₀) := by
      have hz : 1 / (3 * log (y₁ : ℝ)) ≤ ZP y₁ := hZlow
      rw [div_le_div_iff₀ h60 h20]
      rw [div_le_iff₀ h3ly] at hz
      linarith only [mul_le_mul_of_nonneg_left hz (mul_pos he0 hs0).le]
    exact h1.trans h2
  have hF0 : ((4 * u₀).factorial : ℝ) ≠ 0 := hFpos.ne'
  have hs00 : sqrt (u₀ : ℝ) ≠ 0 := hs0.ne'
  have hW0 : 0 ≤ ZP y₁ ^ (4 * u₀ - 2) := pow_nonneg hZ0 _
  have hν' : 1 / (10 * sqrt (u₀ : ℝ)) * (ZP y₁ ^ (4 * u₀ - 2) * ZP y₁) /
      ((4 * u₀).factorial : ℝ) ≤ nu z₀ y₁ u₀ := by
    have e : ZP y₁ ^ (4 * u₀ - 1) = ZP y₁ ^ (4 * u₀ - 2) * ZP y₁ := by
      rw [hnk, pow_succ]
    rw [e] at hν
    exact hν
  have hcfin : 0 ≤ ZP y₁ ^ (4 * u₀ - 2) / ((4 * u₀).factorial : ℝ) := div_nonneg hW0 hFpos.le
  calc _ ≤ _ := hd
    _ ≤ (1 / ((4 * u₀).factorial : ℝ)) *
        (((4 * u₀ - 1 : ℕ) : ℝ) * ZP y₁ ^ (4 * u₀ - 2) * (4 * log (P.N : ℝ) / y₁)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcb (mul_nonneg hk0 hW0))
          (by positivity)
    _ = (ZP y₁ ^ (4 * u₀ - 2) / ((4 * u₀).factorial : ℝ)) *
        (((4 * u₀ - 1 : ℕ) : ℝ) * (4 * log (P.N : ℝ) / y₁)) := by ring
    _ ≤ (ZP y₁ ^ (4 * u₀ - 2) / ((4 * u₀).factorial : ℝ)) *
        (exp (-34 * P.llN ^ 2) * ZP y₁ / (20 * sqrt u₀)) :=
        mul_le_mul_of_nonneg_left hkZ hcfin
    _ = (1 / 2) * exp (-34 * P.llN ^ 2) *
        (1 / (10 * sqrt (u₀ : ℝ)) * (ZP y₁ ^ (4 * u₀ - 2) * ZP y₁) /
          ((4 * u₀).factorial : ℝ)) := by
        first | (field_simp; ring) | field_simp
    _ ≤ (1 / 2) * exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ :=
        mul_le_mul_of_nonneg_left hν' (by positivity)

/-- **L3.5(4a) step (principal term, the factor `2R/(2R+1)`)** (PDF p. 22):
`(2R+1)^{-1} ≤ y₁^{-20}` (as `R ≥ y₁^{20}`) and `ν̄ ≤ 2ν` (part (3)). -/
theorem nubar_div_two_R_add_one_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, APAsympHyp P y₁ u₀ z₀ R mAP →
      1 / (2 * (R : ℝ) + 1) * nubar (X0 z₀ R mAP) (H mAP R) y₁ u₀ ≤
        (1 / 2) * exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  refine ((mAP_X0_pos_and_cutoff_params.and (abs_nu_nubar_sub_nu_le hC.pnt hC.brunTitchmarsh)).and
    (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
      filter_upwards [eventually_LargeN] with N hL P hPN _
      subst hPN; exact hL))).mono ?_
  rintro P hP ⟨⟨hpar, hcont⟩, hL⟩ y₁ u₀ z₀ R mAP hA
  obtain ⟨hm, hX, -, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hlo := hA.2.2.2.1
  have hhi := hA.2.2.2.2
  have hmR : (0 : ℝ) ≤ mAP * R := by positivity
  have hXz : X0 z₀ R mAP ≤ z₀ := by unfold X0; linarith
  have hz0 : (0 : ℝ) < z₀ := lt_of_lt_of_le hX hXz
  have he0 : 0 < exp (-29 * P.llN ^ 2) := exp_pos _
  have hHpos : 0 < H mAP R := lt_of_lt_of_le (mul_pos hX (exp_pos _)) hlo
  have hXe : X0 z₀ R mAP * exp (-29 * P.llN ^ 2) ≤ z₀ * exp (-29 * P.llN ^ 2) :=
    mul_le_mul_of_nonneg_right hXz he0.le
  have hc := (hcont y₁ u₀ hA.1.1 (z₀ : ℝ) hz0 hA.1.2.2.2 (X0 z₀ R mAP) (H mAP R)
    (by
      rw [abs_le]
      have hH2' : H mAP R = 2 * (mAP * R) := by unfold H; ring
      unfold X0 at hXe hhi ⊢
      constructor <;> linarith only [hhi, hH2', hmR, mul_nonneg hmR he0.le,
        mul_nonneg he0.le hz0.le])
    hHpos (by linarith)).2
  have hν0 : 0 ≤ nu z₀ y₁ u₀ := nu_nonneg _ _ _
  have h28 : exp (-28 * P.llN ^ 2) ≤ 1 := by
    rw [exp_le_one_iff]; linarith only [sq_nonneg P.llN]
  -- `ν̄ ≤ 2ν`
  have hnb : nubar (X0 z₀ R mAP) (H mAP R) y₁ u₀ ≤ 2 * nu z₀ y₁ u₀ := by
    have h1 := (abs_le.1 hc).2
    nlinarith [mul_le_mul_of_nonneg_right h28 hν0]
  -- `1/(2R+1) ≤ ¼ e^{−34 (ln ln N)²}`
  have hR := APAsymp.R_large hP hL hA hm hX
  have h2R : (0 : ℝ) < 2 * R + 1 := by positivity
  have hinv : 1 / (2 * (R : ℝ) + 1) ≤ (1 / 4) * exp (-34 * P.llN ^ 2) := by
    rw [div_le_iff₀ h2R]
    have e : exp (-34 * P.llN ^ 2) * exp (34 * P.llN ^ 2) = 1 := by
      rw [← exp_add, show -34 * P.llN ^ 2 + 34 * P.llN ^ 2 = 0 by ring, exp_zero]
    nlinarith [mul_le_mul_of_nonneg_left hR (exp_pos (-34 * P.llN ^ 2)).le]
  calc 1 / (2 * (R : ℝ) + 1) * nubar (X0 z₀ R mAP) (H mAP R) y₁ u₀
      ≤ 1 / (2 * (R : ℝ) + 1) * (2 * nu z₀ y₁ u₀) :=
        mul_le_mul_of_nonneg_left hnb (by positivity)
    _ ≤ (1 / 4) * exp (-34 * P.llN ^ 2) * (2 * nu z₀ y₁ u₀) :=
        mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = (1 / 2) * exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ := by ring

/-- **L3.5(4a) step (principal term, restoring tuples)** (PDF p. 22): `2R/(2R+1) =
1 − O(y₁^{-20})` and the restored tuples. Proved from `nubar_sub_nubarRed_le` (restored tuples) and
`nubar_div_two_R_add_one_le` (the factor `2R/(2R+1)`). -/
theorem abs_nubarRed_scaled_sub_nubar_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, APAsympHyp P y₁ u₀ z₀ R mAP →
      |(2 * (R : ℝ) / (2 * R + 1)) * nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) -
          nubar (X0 z₀ R mAP) (H mAP R) y₁ u₀| ≤ exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  refine ((mAP_X0_pos_and_cutoff_params.and (nubar_sub_nubarRed_le hC)).and
    (nubar_div_two_R_add_one_le hC)).mono fun P _ h y₁ u₀ z₀ R mAP hA => ?_
  obtain ⟨⟨hpar, hgap⟩, hfac⟩ := h
  obtain ⟨hm, hX, -, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hHpos : 0 < H mAP R := lt_of_lt_of_le (mul_pos hX (exp_pos _)) hA.2.2.2.1
  have hle := nubarRed_le_nubar (X0 z₀ R mAP) (H mAP R) hHpos.le y₁ u₀ (m' z₀ mAP)
  have hr0 : 0 ≤ nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) := by
    have := hHpos.le
    unfold nubarRed
    positivity
  have hg := hgap y₁ u₀ z₀ R mAP hA
  have hf := hfac y₁ u₀ z₀ R mAP hA
  have hν0 : 0 ≤ nu z₀ y₁ u₀ := nu_nonneg _ _ _
  have hE : 0 ≤ exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ := mul_nonneg (exp_pos _).le hν0
  have h2R : (2 * (R : ℝ) + 1) ≠ 0 := by positivity
  have hc : 2 * (R : ℝ) / (2 * R + 1) = 1 - 1 / (2 * R + 1) := by
    field_simp; ring
  have ha : 0 ≤ 1 / (2 * (R : ℝ) + 1) := by positivity
  have har : 1 / (2 * (R : ℝ) + 1) * nubarRed (X0 z₀ R mAP) (H mAP R) y₁ u₀ (m' z₀ mAP) ≤
      1 / (2 * (R : ℝ) + 1) * nubar (X0 z₀ R mAP) (H mAP R) y₁ u₀ :=
    mul_le_mul_of_nonneg_left hle ha
  have har0 := mul_nonneg ha hr0
  rw [hc, abs_le]
  constructor <;> nlinarith [har, har0, hg, hf, hle, hE]

/-- **L3.5(4a) step (principal term, edges)** (PDF p. 22): Lemma 3.1(1) bounds
`|M±_prin − M_prin|` by the sum of `w′(n′)` over two intervals `g n′ ∈ [X₀ e^{−η₁δ₁}, X₀ e^{η₁δ₁}]`,
`[(X₀+H)e^{−η₁δ₁}, (X₀+H)e^{η₁δ₁}]` of length `≤ 6η₁H`; Lemma 3.3(1) as above gives
`≤ (240 √u₀ η₁ + O(y₁^{-0.65})) ν(z₀) ≤ e^{−29(ln ln N)²} ν(z₀)` after division by `D`. -/
theorem abs_Mψ_sub_Mψ_indicator_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, APAsympHyp P y₁ u₀ z₀ R mAP → ∀ ψm ψp : ℝ → ℝ,
      CutoffPair (δ1 z₀ R mAP) (η1 P) ψm ψp → ∀ ψ, ψ = ψm ∨ ψ = ψp →
        |Mψ y₁ u₀ z₀ R mAP ψ / D u₀ z₀ R mAP -
            Mψ y₁ u₀ z₀ R mAP ((Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) / D u₀ z₀ R mAP| ≤
          exp (-29 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  refine ((mAP_X0_pos_and_cutoff_params.and
    (nu_bounds_ZP_pow_and_lower hC.pnt hC.brunTitchmarsh)).and
    ((tuple_err_sum_le hC).and
      (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
        filter_upwards [eventually_LargeN] with N hL P hPN _
        subst hPN; exact hL)))).mono ?_
  rintro P hP ⟨⟨hpar, hsand⟩, hcerr, hL⟩ y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ
  obtain ⟨hm, hX, ⟨hδ0, hδ⟩, ⟨hη0, hη⟩⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hlo := hA.2.2.2.1
  have hmR : (0 : ℝ) ≤ mAP * R := by positivity
  have hXz : X0 z₀ R mAP ≤ z₀ := by unfold X0; linarith
  have hz0 : (0 : ℝ) < z₀ := lt_of_lt_of_le hX hXz
  have hHpos : 0 < H mAP R := lt_of_lt_of_le (mul_pos hX (exp_pos _)) hlo
  have hν := (hsand y₁ u₀ hA.1.1 (z₀ : ℝ) hz0 hA.1.2.2.2).1
  have hν0 : 0 ≤ nu z₀ y₁ u₀ := nu_nonneg _ _ _
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have hgR : (0 : ℝ) < g z₀ mAP := by exact_mod_cast hg
  have hm'pos : 0 < m' z₀ mAP := m'_pos hm
  have hm'R : (0 : ℝ) < m' z₀ mAP := by exact_mod_cast hm'pos
  have hφpos : (0 : ℝ) < Nat.totient (m' z₀ mAP) := by exact_mod_cast Nat.totient_pos.2 hm'pos
  have hFpos : (0 : ℝ) < ((4 * u₀).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hD0 := D_pos u₀ z₀ R mAP hm
  have hDd : D u₀ z₀ R mAP = (2 * (R : ℝ) + 1) * ((4 * u₀).factorial : ℝ) *
      (Nat.totient (m' z₀ mAP) : ℝ) := by unfold D F; rfl
  have hmAPg : (mAP : ℝ) = g z₀ mAP * m' z₀ mAP := by
    have h : mAP = g z₀ mAP * m' z₀ mAP := (Nat.mul_div_cancel' (Nat.gcd_dvd_right z₀ mAP)).symm
    have := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at this
    exact this
  have hHg : H mAP R = 2 * ((g z₀ mAP : ℝ) * (m' z₀ mAP : ℝ)) * R := by
    unfold H; rw [hmAPg]
  have hRr : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hδX : δ1 z₀ R mAP * X0 z₀ R mAP = H mAP R := by
    unfold δ1; exact div_mul_cancel₀ _ hX.ne'
  have hLn : 0 < log (P.N : ℝ) := by have := hL.logN; linarith
  have hmφ : (m' z₀ mAP : ℝ) ≤ 3 * log (P.N : ℝ) * Nat.totient (m' z₀ mAP) := by
    have h1 := totient_ratio_le (m' z₀ mAP) hm'pos
    rw [div_le_iff₀ hφpos] at h1
    have h2 : (omega (m' z₀ mAP) : ℝ) ≤ (omega mAP : ℝ) := by
      have : (m' z₀ mAP).primeFactors ⊆ mAP.primeFactors :=
        Nat.primeFactors_mono (m'_dvd z₀ mAP) hm.ne'
      exact_mod_cast Finset.card_le_card this
    have h3 : ((omega (m' z₀ mAP) : ℝ) + 1) * Nat.totient (m' z₀ mAP) ≤
        3 * log (P.N : ℝ) * Nat.totient (m' z₀ mAP) :=
      mul_le_mul_of_nonneg_right (by linarith [hA.1.2.1, hL.logN]) hφpos.le
    linarith
  obtain ⟨hz16, hℓ0, hz_ge, hl_ge⟩ := z_facts hL
  have hωm : (omega (m' z₀ mAP) : ℝ) ≤ 2 * log (P.N : ℝ) := by
    have h2 : (omega (m' z₀ mAP) : ℝ) ≤ (omega mAP : ℝ) := by
      have : (m' z₀ mAP).primeFactors ⊆ mAP.primeFactors :=
        Nat.primeFactors_mono (m'_dvd z₀ mAP) hm.ne'
      exact_mod_cast Finset.card_le_card this
    exact h2.trans hA.1.2.1
  have hcoef := coef_le hL hωm
  have hz0' : (0 : ℝ) < ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) := by linarith
  have hE1def : 2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) =
      2 * ((omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ)) := mul_div_assoc _ _ _
  have hE1 : 2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
      2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)) ≤ 3 * exp (-35 * P.llN ^ 2) := by
    linarith
  have hE10 : 0 ≤ 2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
      2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)) := by positivity
  have hzc := zc_ge hL
  have hzc0 : 0 ≤ zc P := le_trans (exp_pos _).le hzc
  have hωzc : (omega (m' z₀ mAP) : ℝ) ≤ (1 / 2) * zc P := by
    have hb5 := (lnN_le_exp hL).1
    have h5 : exp (5 * P.llN ^ 2) ≤ exp (40 * P.llN ^ 2) :=
      exp_le_exp.2 (by linarith only [sq_nonneg P.llN])
    linarith
  have hzcd : ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ^ (2 * ⌈35 * P.llN ^ 2⌉₊) = zc P := rfl
  have hpr : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP), ∀ i, (p i).Prime := fun p hp i =>
    (Weight.mem_primes.1 (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hp i)).1).1
  have hPpos : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP), 0 < ∏ i, p i := fun p hp =>
    Finset.prod_pos fun i _ => (hpr p hp i).pos
  -- the two edge windows
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = η1 P * δ1 z₀ R mAP := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact mul_pos (exp_pos _) hδ0
  have hxδ : x ≤ δ1 z₀ R mAP / 8 := by
    rw [hx]
    have := mul_le_mul_of_nonneg_right hη hδ0.le
    linarith
  have hdx : exp x - exp (-x) ≤ 3 * x := by
    have h1 : exp x ≤ 1 + 2 * x := exp_le_one_add_two hx0.le (by linarith)
    have h2 : 1 - x ≤ exp (-x) := by have := add_one_le_exp (-x); linarith
    linarith
  have hdx0 : 0 ≤ exp x - exp (-x) := by
    have : exp (-x) ≤ exp x := exp_le_exp.2 (by linarith)
    linarith
  have hη1 : 0 < η1 P := exp_pos _
  -- pointwise comparison `|ψ − 1_{[1,1+δ₁]}| ≤ 1_A + 1_B`
  have hpw : ∀ u : ℝ, 0 < u →
      |ψ u - (Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator (1 : ℝ → ℝ) u| ≤
        (Set.Icc (exp (-x)) (exp x)).indicator (1 : ℝ → ℝ) u +
        (Set.Icc ((1 + δ1 z₀ R mAP) * exp (-x)) ((1 + δ1 z₀ R mAP) * exp x)).indicator
          (1 : ℝ → ℝ) u := by
    obtain ⟨-, -, hsw, -, -, -, hdf⟩ := hψ
    rw [← hx] at hdf
    intro u hu
    have h1 := hsw u hu
    have h2 := hdf u hu
    rcases hψψ with h | h
    · rw [h, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · rw [h, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hsupp2 : ∀ u : ℝ, 0 < u →
      (Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator (1 : ℝ → ℝ) u ≠ 0 → u ≤ 2 := by
    intro u hu hne
    by_contra hlt
    push Not at hlt
    apply hne
    rw [Set.indicator_of_notMem]
    intro hmem
    linarith [hmem.2]
  have hMdiff : Mψ y₁ u₀ z₀ R mAP ψ - Mψ y₁ u₀ z₀ R mAP
      ((Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) =
      ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
        (ψ ((g z₀ mAP : ℝ) * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP) -
          (Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator (1 : ℝ → ℝ)
            ((g z₀ mAP : ℝ) * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP)) := by
    rw [Mψ_eq_tuples y₁ u₀ z₀ R mAP hm hX hXz ψ (cutoff_supp hδ hψ hψψ),
      Mψ_eq_tuples y₁ u₀ z₀ R mAP hm hX hXz _ hsupp2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
  -- per-tuple window counts
  obtain ⟨Cf, hCf⟩ : ∃ Cf : (Fin (4 * u₀ - 1) → ℕ) → ℝ, ∀ p, Cf p =
      ((Kwin y₁ (g z₀ mAP) (m' z₀ mAP)
        (exp (-x) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)))
        (exp x * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)))).card : ℝ) +
      ((Kwin y₁ (g z₀ mAP) (m' z₀ mAP)
        (((1 + δ1 z₀ R mAP) * exp (-x)) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)))
        (((1 + δ1 z₀ R mAP) * exp x) * X0 z₀ R mAP /
          ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)))).card : ℝ) := ⟨_, fun _ => rfl⟩
  have hCfp : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
      ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
        |ψ ((g z₀ mAP : ℝ) * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP) -
          (Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator (1 : ℝ → ℝ)
            ((g z₀ mAP : ℝ) * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP)| ≤ Cf p := by
    intro p hp
    have hPp := hPpos p hp
    rw [hCf p, ← sum_indicator_Icc hX hg hPp, ← sum_indicator_Icc hX hg hPp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkp : (0 : ℝ) < ((k * ∏ i, p i : ℕ) : ℝ) := by
      have hk0 : 0 < k := by
        have hk' := ((mem_redIntsCop_iff hg).1 hk).1
        have h0 : (0 : ℝ) ≤ (y₁ : ℝ) / (2 * g z₀ mAP) := by positivity
        have : (0 : ℝ) < k := lt_of_le_of_lt h0 hk'
        exact_mod_cast this
      exact_mod_cast Nat.mul_pos hk0 hPp
    exact hpw _ (div_pos (mul_pos hgR hkp) hX)
  -- the bound for `Cf p`
  have hwin : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
      Cf p ≤ ((Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP +
          (2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
            2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)))) *
          ((8 * η1 P * H mAP R / g z₀ mAP) * (1 / ((∏ i, p i : ℕ) : ℝ))) +
        (4 * zc P + 2 * (omega (m' z₀ mAP) : ℝ)) := by
    intro p hp
    have hPp := hPpos p hp
    have hPR : (0 : ℝ) < ((∏ i, p i : ℕ) : ℝ) := by exact_mod_cast hPp
    have hq : (0 : ℝ) < (g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ) := mul_pos hgR hPR
    have hA' := win_cnt_le (y₁ := y₁) (g := g z₀ mAP) (m := m' z₀ mAP) (P := ∏ i, p i) hg
      hm'pos hX hPp (lo := exp (-x)) (hi := exp x) (exp_pos _).le hz16 hℓ0
    have hB' := win_cnt_le (y₁ := y₁) (g := g z₀ mAP) (m := m' z₀ mAP) (P := ∏ i, p i) hg
      hm'pos hX hPp (lo := (1 + δ1 z₀ R mAP) * exp (-x)) (hi := (1 + δ1 z₀ R mAP) * exp x)
      (mul_nonneg (by linarith) (exp_pos _).le) hz16 hℓ0
    rw [hzcd] at hA' hB'
    have hC0 : 0 ≤ (Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP +
        (2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
          2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ))) := by
      have : 0 ≤ (Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP := by positivity
      linarith
    -- widths
    have hxe : exp (-x) ≤ exp x := exp_le_exp.2 (by linarith)
    have hd0 : (0 : ℝ) ≤ δ1 z₀ R mAP := hδ0.le
    have hwA : max 0 (exp x * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)) -
        exp (-x) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ))) =
        (exp x - exp (-x)) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)) := by
      rw [max_eq_right]
      · ring
      · rw [← sub_div, ← sub_mul]
        exact div_nonneg (mul_nonneg (sub_nonneg.2 hxe) hX.le) hq.le
    have hwB : max 0 (((1 + δ1 z₀ R mAP) * exp x) * X0 z₀ R mAP /
          ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)) -
        ((1 + δ1 z₀ R mAP) * exp (-x)) * X0 z₀ R mAP /
          ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ))) =
        (1 + δ1 z₀ R mAP) * (exp x - exp (-x)) * X0 z₀ R mAP /
          ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)) := by
      rw [max_eq_right]
      · ring
      · rw [← sub_div, ← sub_mul]
        refine div_nonneg (mul_nonneg ?_ hX.le) hq.le
        have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + δ1 z₀ R mAP) (sub_nonneg.2 hxe)
        linarith
    rw [hwA] at hA'
    rw [hwB] at hB'
    have hnum : (exp x - exp (-x)) * X0 z₀ R mAP +
        (1 + δ1 z₀ R mAP) * (exp x - exp (-x)) * X0 z₀ R mAP ≤ 8 * η1 P * H mAP R := by
      have e1 : (exp x - exp (-x)) * X0 z₀ R mAP +
          (1 + δ1 z₀ R mAP) * (exp x - exp (-x)) * X0 z₀ R mAP =
          (exp x - exp (-x)) * ((2 + δ1 z₀ R mAP) * X0 z₀ R mAP) := by ring
      have h1 : (exp x - exp (-x)) * ((2 + δ1 z₀ R mAP) * X0 z₀ R mAP) ≤
          (3 * x) * ((2 + δ1 z₀ R mAP) * X0 z₀ R mAP) :=
        mul_le_mul_of_nonneg_right hdx (mul_nonneg (by linarith) hX.le)
      have h2 : (3 * x) * ((2 + δ1 z₀ R mAP) * X0 z₀ R mAP) =
          3 * η1 P * (2 + δ1 z₀ R mAP) * H mAP R := by rw [hx, ← hδX]; ring
      have h3 : δ1 z₀ R mAP * (η1 P * H mAP R) ≤ (1 / 2) * (η1 P * H mAP R) :=
        mul_le_mul_of_nonneg_right hδ (mul_nonneg hη1.le hHpos.le)
      have h4 : 0 ≤ η1 P * H mAP R := mul_nonneg hη1.le hHpos.le
      rw [e1]
      linarith only [h1, h2, h3, h4]
    have hsplit : (exp x - exp (-x)) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)) +
        (1 + δ1 z₀ R mAP) * (exp x - exp (-x)) * X0 z₀ R mAP /
          ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)) ≤
        (8 * η1 P * H mAP R / g z₀ mAP) * (1 / ((∏ i, p i : ℕ) : ℝ)) := by
      have e2 : (8 * η1 P * H mAP R / g z₀ mAP) * (1 / ((∏ i, p i : ℕ) : ℝ)) =
          (8 * η1 P * H mAP R) / ((g z₀ mAP : ℝ) * ((∏ i, p i : ℕ) : ℝ)) := by
        rw [div_mul_div_comm, mul_one]
      rw [e2, ← add_div]
      exact div_le_div_of_nonneg_right hnum hq.le
    rw [hCf p]
    linarith only [hA', hB', mul_le_mul_of_nonneg_left hsplit hC0]
  -- the sum over tuples
  have hsumC : ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), Cf p ≤
      ((Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP +
          (2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
            2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)))) *
        ((8 * η1 P * H mAP R / g z₀ mAP) *
          ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), (1 / ((∏ i, p i : ℕ) : ℝ))) +
        ((redTuples y₁ u₀ (m' z₀ mAP)).card : ℝ) *
          (4 * zc P + 2 * (omega (m' z₀ mAP) : ℝ)) := by
    calc ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), Cf p
        ≤ ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
          (((Nat.totient (m' z₀ mAP) : ℝ) / m' z₀ mAP +
            (2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
              2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)))) *
            ((8 * η1 P * H mAP R / g z₀ mAP) * (1 / ((∏ i, p i : ℕ) : ℝ))) +
          (4 * zc P + 2 * (omega (m' z₀ mAP) : ℝ))) := Finset.sum_le_sum hwin
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
            nsmul_eq_mul]
  -- `∑ 1/P ≤ Z_P^{4u₀−1}`
  have hZn : ZP y₁ ^ (4 * u₀ - 1) ≤ 10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) *
      nu z₀ y₁ u₀ := by
    obtain ⟨hBy, -, hu, -, -, -⟩ := hA.1.1
    have hu10 : (10 : ℝ) ≤ u₀ := le_trans (le_max_left _ _) hu
    have h := hν
    rw [div_le_iff₀ hFpos] at h
    have h2 : 1 / (10 * sqrt (u₀ : ℝ)) * ZP y₁ ^ (4 * u₀ - 1) ≤
        nu z₀ y₁ u₀ * ((4 * u₀).factorial : ℝ) := h
    have h3 : (0 : ℝ) < 10 * sqrt (u₀ : ℝ) := by
      have : (0 : ℝ) < sqrt (u₀ : ℝ) := Real.sqrt_pos.2 (by linarith)
      linarith
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ h3] at h2
    linarith
  have hSinv : ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), (1 / ((∏ i, p i : ℕ) : ℝ)) ≤
      10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) * nu z₀ y₁ u₀ := by
    have hSD : redPrimes y₁ (m' z₀ mAP) ⊆ dyadicPrimes y₁ := Finset.filter_subset _ _
    have hZr : ∑ q ∈ redPrimes y₁ (m' z₀ mAP), (1 : ℝ) / (q : ℝ) ≤ ZP y₁ :=
      Finset.sum_le_sum_of_subset_of_nonneg hSD fun q _ _ => by positivity
    have hZr0 : 0 ≤ ∑ q ∈ redPrimes y₁ (m' z₀ mAP), (1 : ℝ) / (q : ℝ) :=
      Finset.sum_nonneg fun q _ => by positivity
    have : ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), (1 / ((∏ i, p i : ℕ) : ℝ)) =
        (∑ q ∈ redPrimes y₁ (m' z₀ mAP), (1 : ℝ) / (q : ℝ)) ^ (4 * u₀ - 1) := by
      unfold redTuples; rw [sum_pi_inv]
    rw [this]
    exact (pow_le_pow_left₀ hZr0 hZr _).trans hZn
  have hSinv0 : 0 ≤ ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), (1 / ((∏ i, p i : ℕ) : ℝ)) :=
    Finset.sum_nonneg fun p _ => by positivity
  -- the count error term
  have hcard : ((redTuples y₁ u₀ (m' z₀ mAP)).card : ℝ) ≤
      ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) := by
    have hSD : redPrimes y₁ (m' z₀ mAP) ⊆ dyadicPrimes y₁ := Finset.filter_subset _ _
    have hcardS : ((redPrimes y₁ (m' z₀ mAP)).card : ℝ) ≤ ((dyadicPrimes y₁).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hSD
    have hcardT : ((redTuples y₁ u₀ (m' z₀ mAP)).card : ℝ) =
        ((redPrimes y₁ (m' z₀ mAP)).card : ℝ) ^ (4 * u₀ - 1) := by
      unfold redTuples; rw [Fintype.card_piFinset]; simp
    rw [hcardT]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcardS _
  have hy1 : (1 : ℝ) ≤ y₁ := by
    have hy2 := two_g_lt hP hL hA
    have : 1 ≤ y₁ := by omega
    exact_mod_cast this
  have hA2 : 4 * zc P + 2 * (omega (m' z₀ mAP) : ℝ) ≤ 12 * zc P * (y₁ : ℝ) ^ ((3 : ℝ) / 5) := by
    have h1 : (1 : ℝ) ≤ (y₁ : ℝ) ^ ((3 : ℝ) / 5) := Real.one_le_rpow hy1 (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left h1 hzc0, hωzc, hzc0]
  have hce := hcerr y₁ u₀ z₀ R mAP hA _ hA2
  have hN : ((redTuples y₁ u₀ (m' z₀ mAP)).card : ℝ) *
      (4 * zc P + 2 * (omega (m' z₀ mAP) : ℝ)) ≤
      (1 / 2) * (exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP) := by
    have h0 : 0 ≤ 4 * zc P + 2 * (omega (m' z₀ mAP) : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) (omega (m' z₀ mAP)); linarith
    calc _ ≤ ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) *
          (4 * zc P + 2 * (omega (m' z₀ mAP) : ℝ)) := mul_le_mul_of_nonneg_right hcard h0
      _ = (4 * zc P + 2 * (omega (m' z₀ mAP) : ℝ)) *
          ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) := mul_comm _ _
      _ ≤ _ := hce
  -- the main term
  have h1000 := (lnN_le_exp hL).2
  have hu : (u₀ : ℝ) ≤ log (P.N : ℝ) := by
    obtain ⟨hBy, -, hu, -, h4u, -⟩ := hA.1.1
    have hexp1 : exp 1 ≤ log (P.N : ℝ) :=
      le_trans (by linarith [Real.exp_one_lt_d9]) hL.logN
    have := Ups_le_log hexp1
    linarith
  have hsu : sqrt (u₀ : ℝ) ≤ log (P.N : ℝ) := by
    obtain ⟨hBy, -, hu', -, h4u, -⟩ := hA.1.1
    have hu10 : (10 : ℝ) ≤ u₀ := le_trans (le_max_left _ _) hu'
    have : sqrt (u₀ : ℝ) ≤ u₀ :=
        Real.sqrt_le_iff.2 ⟨by linarith only [hu10], by nlinarith only [hu10]⟩
    linarith
  have hexp29 : 1000 * log (P.N : ℝ) * η1 P ≤ exp (-29 * P.llN ^ 2) := by
    have e : exp (P.llN ^ 2) * η1 P = exp (-29 * P.llN ^ 2) := by
      unfold η1; rw [← exp_add]; congr 1; ring
    have := mul_le_mul_of_nonneg_right h1000 hη1.le
    linarith
  have h3E : 3 * log (P.N : ℝ) * (2 * (omega (m' z₀ mAP) : ℝ) /
        ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) + 2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ))) ≤ 1 := by
    have e : exp (P.llN ^ 2) * exp (-35 * P.llN ^ 2) = exp (-34 * P.llN ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have h34 : exp (-34 * P.llN ^ 2) ≤ 1 := by
      rw [exp_le_one_iff]; linarith only [sq_nonneg P.llN]
    have h1 := mul_le_mul_of_nonneg_right h1000 (exp_pos (-35 * P.llN ^ 2)).le
    have h2 := mul_le_mul_of_nonneg_left hE1 (by linarith : (0 : ℝ) ≤ 3 * log (P.N : ℝ))
    linarith only [h1, e, h34, h2, mul_pos hLn (exp_pos (-35 * P.llN ^ 2))]
  have hK := edge_E_bound (φ := (Nat.totient (m' z₀ mAP) : ℝ)) (m := (m' z₀ mAP : ℝ))
    (E1 := 2 * (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
      2 * exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)))
    (η := η1 P) (g := (g z₀ mAP : ℝ))
    (Sinv := ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), (1 / ((∏ i, p i : ℕ) : ℝ)))
    (F := ((4 * u₀).factorial : ℝ)) (ν := nu z₀ y₁ u₀) (R := (R : ℝ)) (u := sqrt (u₀ : ℝ))
    (lnN := log (P.N : ℝ)) (D := D u₀ z₀ R mAP) (e29 := exp (-29 * P.llN ^ 2))
    hm'R hgR hSinv hSinv0 hsu (Real.sqrt_nonneg _) hE10 h3E hmφ hφpos.le hη1.le hFpos.le hν0
    hRr hLn.le hDd hexp29
  rw [← hHg] at hK
  -- conclusion
  have hD0' := hD0
  rw [← sub_div, abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
  have hsumabs : |Mψ y₁ u₀ z₀ R mAP ψ - Mψ y₁ u₀ z₀ R mAP
      ((Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1)| ≤
      ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), Cf p := by
    rw [hMdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hCfp p hp)
  have hνD : 0 ≤ exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP :=
    mul_nonneg (mul_nonneg (exp_pos _).le hν0) hD0.le
  have h34le : exp (-34 * P.llN ^ 2) ≤ exp (-29 * P.llN ^ 2) :=
    exp_le_exp.2 (by linarith only [sq_nonneg P.llN])
  have hνD2 : exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP ≤
      exp (-29 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP := by
    have := mul_le_mul_of_nonneg_right h34le (mul_nonneg hν0 hD0.le)
    linarith only [this]
  have hνD3 : 0 ≤ exp (-29 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP :=
    mul_nonneg (mul_nonneg (exp_pos _).le hν0) hD0.le
  linarith [hsumabs, hsumC, hK, hN, hνD, hνD2, hνD3]

/-- **L3.5(4a) step (principal term, numerics)**: the four errors add up to `¼e^{−27(ln ln N)²}`. -/
theorem principal_err_numeric : EvParams fun P =>
    exp (-29 * P.llN ^ 2) + 2 * exp (-34 * P.llN ^ 2) + exp (-28 * P.llN ^ 2) ≤
      (1 / 4) * exp (-27 * P.llN ^ 2) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_loglog_ge 4] with N h P hPN _
  subst hPN; unfold Params.llN
  set x := log (log (P.N : ℝ))
  have hy : 16 ≤ x ^ 2 := by nlinarith
  set y := x ^ 2
  have h17 : (17 : ℝ) ≤ exp y := by linarith [add_one_le_exp y]
  have he : exp (-y) ≤ 1 / 17 := by
    rw [exp_neg]
    calc (exp y)⁻¹ ≤ (17 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h17
      _ = 1 / 17 := by norm_num
  have hB : ∀ c : ℝ, 28 ≤ c → exp (-c * y) ≤ exp (-27 * y) * (1 / 17) := fun c hc => by
    have h1 : exp (-c * y) = exp (-27 * y) * exp (-((c - 27) * y)) := by
      rw [← exp_add]; congr 1; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left (le_trans (exp_le_exp.2 ?_) he) (exp_pos _).le
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (by linarith : (0 : ℝ) ≤ y)]
  have h29 := hB 29 (by norm_num)
  have h34 := hB 34 (by norm_num)
  have h28 := hB 28 (by norm_num)
  have := exp_pos (-27 * y)
  linarith

/-- **L3.5(4a) step (principal term)** (PDF p. 22): Lemma 3.3(1) on each
`J_P`, the `φ(m′)` cancellation, restoring tuples with `pᵢ ∣ m′`, part (3) (`ν̄ ≈ ν`) and
Lemma 3.1(1) for `ψ± − 1` give
`|M±_prin/((2R+1)(4u₀)! φ(m′)) − ν(z₀)| ≤ ¼e^{−27(ln ln N)²} ν(z₀)`. -/
theorem abs_Mψ_div_D_sub_nu_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, APAsympHyp P y₁ u₀ z₀ R mAP → ∀ ψm ψp : ℝ → ℝ,
      CutoffPair (δ1 z₀ R mAP) (η1 P) ψm ψp → ∀ ψ, ψ = ψm ∨ ψ = ψp →
        |Mψ y₁ u₀ z₀ R mAP ψ / D u₀ z₀ R mAP - nu z₀ y₁ u₀| ≤
          (1 / 4) * exp (-27 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  refine ((mAP_X0_pos_and_cutoff_params.and (abs_nu_nubar_sub_nu_le hC.pnt hC.brunTitchmarsh)).and
    (((abs_Mψ_indicator_sub_nubarRed_le hC).and (abs_nubarRed_scaled_sub_nubar_le hC)).and
      ((abs_Mψ_sub_Mψ_indicator_le hC).and principal_err_numeric))).mono
    fun P _ h y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ => ?_
  obtain ⟨⟨hpar, hcont⟩, ⟨hbrun, hrest⟩, hedge, hnum⟩ := h
  obtain ⟨hm, hX, -, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hlo := hA.2.2.2.1
  have hhi := hA.2.2.2.2
  have hmR : (0 : ℝ) ≤ mAP * R := by positivity
  have hXz : X0 z₀ R mAP ≤ z₀ := by unfold X0; linarith
  have hz0 : (0 : ℝ) < z₀ := lt_of_lt_of_le hX hXz
  have he0 : 0 < exp (-29 * P.llN ^ 2) := exp_pos _
  have hHpos : 0 < H mAP R := lt_of_lt_of_le (mul_pos hX (exp_pos _)) hlo
  have hXe : X0 z₀ R mAP * exp (-29 * P.llN ^ 2) ≤ z₀ * exp (-29 * P.llN ^ 2) :=
    mul_le_mul_of_nonneg_right hXz he0.le
  have hH2 : H mAP R = 2 * (mAP * R) := by unfold H; ring
  have hc := (hcont y₁ u₀ hA.1.1 (z₀ : ℝ) hz0 hA.1.2.2.2 (X0 z₀ R mAP) (H mAP R)
    (by
      rw [abs_le]
      have hH2' : H mAP R = 2 * (mAP * R) := by unfold H; ring
      unfold X0 at hXe hhi ⊢
      constructor <;> linarith only [hhi, hH2', hmR, mul_nonneg hmR he0.le,
        mul_nonneg he0.le hz0.le])
    hHpos (by linarith)).2
  have hν0 : 0 ≤ nu z₀ y₁ u₀ := nu_nonneg _ _ _
  have h1 := abs_le.1 (hedge y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ)
  have h2 := abs_le.1 (hbrun y₁ u₀ z₀ R mAP hA)
  have h3 := abs_le.1 (hrest y₁ u₀ z₀ R mAP hA)
  have h4 := abs_le.1 hc
  have hn := mul_le_mul_of_nonneg_right hnum hν0
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- **L3.5(4a) step (one heavy character, one tuple)** (PDF p. 22): for `χ ∈ X₁`
induced by `χ*` mod `r` (`2 ≤ r ≤ y₁^{3/5}`, `r ∣ m′`) and a fixed tuple `p ∈ P_{m′}(y₁)^{4u₀−1}`
with product `P`, the inner sum `∑_{m′₁ ∈ I′, (m′₁,m′)=1} χ*(m′₁) ψ±(g P m′₁/X₀)` is supported on an
interval of length `≤ 2H/(gP)` and nonempty only for `P ≤ 4X₀/y₁`; Riemann–Stieltjes partial
summation (`∫ |f_P′| ≤ ∫ |ψ±′| = 2`, Lemma 3.1(1)) and Lemma 3.3(2) with
`z = ⌈e^{40(ln ln N)²}⌉`, `ℓ₀ = ⌈35(ln ln N)²⌉` bound it by `3 sup|A| ≤ heavyBound`. -/
theorem norm_inner_sum_le_heavyBound (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, APAsympHyp P y₁ u₀ z₀ R mAP → ∀ ψm ψp : ℝ → ℝ,
      CutoffPair (δ1 z₀ R mAP) (η1 P) ψm ψp → ∀ ψ, ψ = ψm ∨ ψ = ψp →
        ∀ χ ∈ X1 P.N y₁ z₀ mAP, ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
          ‖∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP), χ (k : ZMod (m' z₀ mAP)) *
              (ψ (g z₀ mAP * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP) : ℂ)‖ ≤
            heavyBound P y₁ z₀ R mAP χ.conductor (∏ i, p i) := by
  refine (mAP_X0_pos_and_cutoff_params.and
    (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
      filter_upwards [eventually_LargeN] with N hL P hPN _
      subst hPN; exact hL))).mono ?_
  rintro P hP ⟨hpar, hL⟩ y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ χ hχ p hp
  obtain ⟨hm, hX, ⟨hδ0, hδ⟩, ⟨hη0, hη⟩⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hmR : (0 : ℝ) ≤ mAP * R := by positivity
  have hXz : X0 z₀ R mAP ≤ z₀ := by unfold X0; linarith
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have hgR : (0 : ℝ) < g z₀ mAP := by exact_mod_cast hg
  have hm'pos : 0 < m' z₀ mAP := m'_pos hm
  have hy2 := two_g_lt hP hL hA
  have hy1 : (0 : ℝ) < y₁ := by
    have : 0 < y₁ := by omega
    exact_mod_cast this
  have hpr : ∀ i, (p i).Prime := fun i =>
    (Weight.mem_primes.1 (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hp i)).1).1
  have hPn : 0 < ∏ i, p i := Finset.prod_pos fun i _ => (hpr i).pos
  obtain ⟨Pn, hPnd⟩ : ∃ Pn : ℕ, Pn = ∏ i, p i := ⟨_, rfl⟩
  rw [← hPnd] at hPn ⊢
  have hPnR : (0 : ℝ) < Pn := by exact_mod_cast hPn
  have hq : (0 : ℝ) < (g z₀ mAP : ℝ) * Pn := mul_pos hgR hPnR
  have hcutoff := cutoff_supp hδ hψ hψψ
  have hkpos : ∀ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP), 0 < k := by
    intro k hk
    have hk' := ((mem_redIntsCop_iff hg).1 hk).1
    have h0 : (0 : ℝ) ≤ (y₁ : ℝ) / (2 * g z₀ mAP) := by positivity
    have : (0 : ℝ) < k := lt_of_le_of_lt h0 hk'
    exact_mod_cast this
  unfold heavyBound
  split_ifs with hcase
  · -- the main case `P ≤ 4 X₀ / y₁`
    -- the cutoff `ψ`
    have hcom : GevreyCutoffCommon (δ1 z₀ R mAP) (η1 P) ψ := by
      obtain ⟨hc1, hc2, -⟩ := hψ
      rcases hψψ with h | h
      · rw [h]; exact hc1
      · rw [h]; exact hc2
    obtain ⟨hcd, hrange, hvar, -, -, -, -⟩ := hcom
    have hcd1 : ContDiffOn ℝ 1 ψ (Set.Ioi 0) :=
      hcd.of_le (by first | exact le_top | exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    -- the support window
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = η1 P * δ1 z₀ R mAP := ⟨_, rfl⟩
    have hx0 : 0 < x := by
      rw [hx]; exact mul_pos (exp_pos _) hδ0
    have hxδ : x ≤ δ1 z₀ R mAP / 8 := by
      rw [hx]
      have := mul_le_mul_of_nonneg_right hη hδ0.le
      linarith
    have hsupp : ∀ u : ℝ, 0 < u → ψ u ≠ 0 →
        exp (-x) ≤ u ∧ u ≤ (1 + δ1 z₀ R mAP) * exp x := by
      have hA1 : exp (-x) ≤ 1 := exp_le_one_iff.2 (by linarith)
      have hB1 : 1 + δ1 z₀ R mAP ≤ (1 + δ1 z₀ R mAP) * exp x :=
        le_mul_of_one_le_right (by linarith) (one_le_exp hx0.le)
      obtain ⟨-, -, -, hmS, hpS, -, -⟩ := hψ
      intro u hu hne
      rcases hψψ with h | h
      · rw [h] at hne
        have := hmS u hu hne
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · rw [h] at hne
        have := hpS u hu hne
        rw [hx]
        exact this
    -- the window width
    have hBA : (1 + δ1 z₀ R mAP) * exp x - exp (-x) ≤ 2 * δ1 z₀ R mAP := by
      have h1 : exp x ≤ 1 + 2 * x := exp_le_one_add_two hx0.le (by linarith)
      have h2 : 1 - x ≤ exp (-x) := by have := add_one_le_exp (-x); linarith
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 + δ1 z₀ R mAP)
      have h4 := mul_le_mul_of_nonneg_right hδ hx0.le
      nlinarith
    have hδX : δ1 z₀ R mAP * X0 z₀ R mAP = H mAP R := by
      unfold δ1; exact div_mul_cancel₀ _ hX.ne'
    have hlohi : exp (-x) ≤ (1 + δ1 z₀ R mAP) * exp x := by
      have hA1 : exp (-x) ≤ 1 := exp_le_one_iff.2 (by linarith)
      have hB1 : 1 + δ1 z₀ R mAP ≤ (1 + δ1 z₀ R mAP) * exp x :=
        le_mul_of_one_le_right (by linarith) (one_le_exp hx0.le)
      linarith
    obtain ⟨ℓw, hℓw⟩ : ∃ ℓw : ℝ, ℓw = exp (-x) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * Pn) :=
      ⟨_, rfl⟩
    obtain ⟨hw, hhw⟩ : ∃ hw : ℝ,
        hw = ((1 + δ1 z₀ R mAP) * exp x) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * Pn) := ⟨_, rfl⟩
    have hℓw0 : 0 ≤ ℓw := by
      rw [hℓw]; exact div_nonneg (mul_nonneg (exp_pos _).le hX.le) hq.le
    have hhw0 : 0 ≤ hw := by
      rw [hhw]
      exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (exp_pos _).le) hX.le) hq.le
    have hww : 0 ≤ hw - ℓw := by
      rw [hℓw, hhw]
      exact sub_nonneg.2 (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlohi hX.le) hq.le)
    have hwidth : hw - ℓw ≤ 2 * (H mAP R / ((g z₀ mAP : ℝ) * Pn)) := by
      have e1 : hw - ℓw = ((1 + δ1 z₀ R mAP) * exp x - exp (-x)) * X0 z₀ R mAP /
          ((g z₀ mAP : ℝ) * Pn) := by rw [hℓw, hhw]; ring
      rw [e1]
      calc ((1 + δ1 z₀ R mAP) * exp x - exp (-x)) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * Pn)
          ≤ (2 * δ1 z₀ R mAP) * X0 z₀ R mAP / ((g z₀ mAP : ℝ) * Pn) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBA hX.le) hq.le
        _ = 2 * (H mAP R / ((g z₀ mAP : ℝ) * Pn)) := by rw [← hδX]; ring
    -- reduce the inner sum to the window
    obtain ⟨W, hW⟩ : ∃ W : Finset ℕ, W = Kwin y₁ (g z₀ mAP) (m' z₀ mAP) ℓw hw := ⟨_, rfl⟩
    have hWK : ∀ k ∈ W, k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP) := fun k hk => by
      rw [hW] at hk; exact (Finset.mem_filter.1 hk).1
    have hS1 : ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP), χ (k : ZMod (m' z₀ mAP)) *
          (ψ ((g z₀ mAP : ℝ) * ((k * Pn : ℕ) : ℝ) / X0 z₀ R mAP) : ℂ) =
        ∑ k ∈ W, χ (k : ZMod (m' z₀ mAP)) *
          (ψ ((g z₀ mAP : ℝ) * ((k * Pn : ℕ) : ℝ) / X0 z₀ R mAP) : ℂ) := by
      rw [hW]
      symm
      unfold Kwin
      refine Finset.sum_filter_of_ne fun k hk hne => ?_
      have hψne : ψ ((g z₀ mAP : ℝ) * ((k * Pn : ℕ) : ℝ) / X0 z₀ R mAP) ≠ 0 := by
        intro h0; apply hne; rw [h0]; simp
      have hkp : (0 : ℝ) < ((k * Pn : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (hkpos k hk) hPn
      have hu : 0 < (g z₀ mAP : ℝ) * ((k * Pn : ℕ) : ℝ) / X0 z₀ R mAP :=
        div_pos (mul_pos hgR hkp) hX
      have hs := hsupp _ hu hψne
      have := (win_iff hX hg hPn (exp (-x)) ((1 + δ1 z₀ R mAP) * exp x)).1 ⟨hs.1, hs.2⟩
      rw [hℓw, hhw]; exact this
    -- the Abel summation set-up
    obtain ⟨c', hc'⟩ : ∃ c' : ℕ → ℂ, ∀ k, c' k =
        if k ∈ W then χ.primitiveCharacter (k : ZMod χ.conductor) else 0 := ⟨_, fun _ => rfl⟩
    have hc0 : c' 0 = 0 := by
      rw [hc']
      have : (0 : ℕ) ∉ W := fun h0 => by
        have := hkpos 0 (hWK 0 h0); omega
      rw [ite_eq_right this]
    have hb : (1 / 2 : ℝ) ≤ hw + 1 := by linarith
    have hWsub : W ⊆ Finset.Ioc 0 ⌊hw + 1⌋₊ := by
      intro k hk
      have hk0 := hkpos k (hWK k hk)
      have hk1 : (k : ℝ) ≤ hw := by
        rw [hW] at hk; exact (Finset.mem_filter.1 hk).2.2
      exact Finset.mem_Ioc.2 ⟨hk0, Nat.le_floor (by linarith)⟩
    have hxh : (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∈
        Xheavy P.N y₁ := by
      have hχ' := hχ
      simp only [X1, Xall, Finset.mem_filter, Finset.mem_univ, true_and] at hχ'
      exact hχ'.2
    have hrmem := (mem_Xheavy.1 hxh).1
    have hr2 : 2 ≤ χ.conductor := (Finset.mem_Icc.1 hrmem).1
    have hr3 : χ.conductor ≠ 2 := fun h =>
      prim_ne_two χ.primitiveCharacter χ.primitiveCharacter_isPrimitive h
    have hr3' : 3 ≤ χ.conductor := by omega
    have hr3R : (3 : ℝ) ≤ χ.conductor := by exact_mod_cast hr3'
    have hrdvd : χ.conductor ∣ m' z₀ mAP := DirichletCharacter.conductor_dvd_level χ
    -- the numerical constants
    obtain ⟨hz16, hℓ0, hz_ge, hl_ge⟩ := z_facts hL
    have hωm : (omega (m' z₀ mAP) : ℝ) ≤ 2 * log (P.N : ℝ) := by
      have h2 : (omega (m' z₀ mAP) : ℝ) ≤ (omega mAP : ℝ) := by
        have : (m' z₀ mAP).primeFactors ⊆ mAP.primeFactors :=
          Nat.primeFactors_mono (m'_dvd z₀ mAP) hm.ne'
        exact_mod_cast Finset.card_le_card this
      exact h2.trans hA.1.2.1
    have hcoef : (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
        exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)) ≤ (3 / 2) * exp (-35 * P.llN ^ 2) := by
      have h1 := z_coef hL hωm
      have h2 : exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)) ≤ exp (-35 * P.llN ^ 2) :=
        exp_le_exp.2 (by linarith)
      linarith
    have hcoef0 : 0 ≤ (omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
        exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ)) := by
      have : (0 : ℝ) < ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) := by linarith
      positivity
    have hzc := zc_ge hL
    have hωzc : (omega (m' z₀ mAP) : ℝ) ≤ (1 / 2) * zc P := by
      have hb5 := (lnN_le_exp hL).1
      have h5 : exp (5 * P.llN ^ 2) ≤ exp (40 * P.llN ^ 2) :=
        exp_le_exp.2 (by linarith only [sq_nonneg P.llN])
      linarith
    have hzc0 : 0 ≤ zc P := le_trans (exp_pos _).le hzc
    have hs17 : (17 / 10 : ℝ) ≤ sqrt (χ.conductor : ℝ) * log (χ.conductor : ℝ) := by
      have h1 : (17 / 10 : ℝ) ≤ sqrt (χ.conductor : ℝ) :=
        Real.le_sqrt_of_sq_le (by
          have h3c : (3 : ℝ) ≤ χ.conductor := by exact_mod_cast hr3'
          linarith only [h3c])
      have h2 : (1 : ℝ) ≤ log (χ.conductor : ℝ) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        have := Real.exp_one_lt_d9
        have e : (2.7182818286 : ℝ) ≤ 3 := by norm_num
        linarith
      calc (17 / 10 : ℝ) = 17 / 10 * 1 := by ring
        _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (Real.sqrt_nonneg _)
    -- the bound `M` for the partial sums
    obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = ((omega (m' z₀ mAP) : ℝ) / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) +
        exp (-((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ))) * (hw - ℓw) +
        zc P * sqrt (χ.conductor : ℝ) * log (χ.conductor : ℝ) + zc P +
        (omega (m' z₀ mAP) : ℝ) := ⟨_, rfl⟩
    have hPS : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (hw + 1),
        ‖∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k‖ ≤ M := by
      intro t ht
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have hfil : (Finset.Icc 0 ⌊t⌋₊).filter (fun k => k ∈ W) =
          Kwin y₁ (g z₀ mAP) (m' z₀ mAP) ℓw (min hw t) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, hW, Kwin, le_min_iff]
        rw [Nat.le_floor_iff ht0]
        constructor
        · rintro ⟨⟨-, hkt⟩, hk, h1, h2⟩
          exact ⟨hk, h1, h2, hkt⟩
        · rintro ⟨hk, h1, h2, hkt⟩
          exact ⟨⟨Nat.zero_le _, hkt⟩, hk, h1, h2⟩
      have hsum : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k =
          ∑ k ∈ Kwin y₁ (g z₀ mAP) (m' z₀ mAP) ℓw (min hw t),
            χ.primitiveCharacter (k : ZMod χ.conductor) := by
        rw [← hfil, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hc']
      rw [hsum]
      have hK := Kwin_chi hC.polyaVinogradov (y₁ := y₁) hg hm'pos (h := min hw t) hℓw0 hz16 hℓ0
        χ.primitiveCharacter (by omega) χ.primitiveCharacter_isPrimitive hrdvd
      have hL1 : max 0 (min (min hw t) ((y₁ : ℝ) / g z₀ mAP) -
          max ℓw ((y₁ : ℝ) / (2 * g z₀ mAP))) ≤ hw - ℓw := by
        refine max_le hww ?_
        exact sub_le_sub (le_trans (min_le_left _ _) (min_le_left _ _)) (le_max_left _ _)
      have hzcd : ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ^ (2 * ⌈35 * P.llN ^ 2⌉₊) = zc P := rfl
      rw [hzcd] at hK
      rw [hMd]
      have := mul_le_mul_of_nonneg_left hL1 hcoef0
      linarith
    -- Abel summation
    have hcc : 0 < (g z₀ mAP : ℝ) * Pn / X0 z₀ R mAP := div_pos hq hX
    have habel := abel_psi hcd1 hrange hvar hcc c' hc0 hb hPS
    have hsub : ∑ k ∈ W, (ψ ((g z₀ mAP : ℝ) * Pn / X0 z₀ R mAP * k) : ℂ) * c' k =
        ∑ k ∈ Finset.Ioc 0 ⌊hw + 1⌋₊,
          (ψ ((g z₀ mAP : ℝ) * Pn / X0 z₀ R mAP * k) : ℂ) * c' k :=
      Finset.sum_subset hWsub (fun k _ hk => by simp [hc', hk])
    have heq : ∑ k ∈ Finset.Ioc 0 ⌊hw + 1⌋₊,
          (ψ ((g z₀ mAP : ℝ) * Pn / X0 z₀ R mAP * k) : ℂ) * c' k =
        ∑ k ∈ W, χ (k : ZMod (m' z₀ mAP)) *
          (ψ ((g z₀ mAP : ℝ) * ((k * Pn : ℕ) : ℝ) / X0 z₀ R mAP) : ℂ) := by
      rw [← hsub]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hcop : Nat.Coprime k (m' z₀ mAP) := (Finset.mem_filter.1 (hWK k hk)).2
      have hχk := DirichletCharacter.primitiveCharacter_apply_of_isCoprime (χ := χ)
        (a := (k : ℤ)) (Nat.isCoprime_iff_coprime.2 hcop)
      simp only [Int.cast_natCast] at hχk
      have hargs : (g z₀ mAP : ℝ) * ((k * Pn : ℕ) : ℝ) / X0 z₀ R mAP =
          (g z₀ mAP : ℝ) * Pn / X0 z₀ R mAP * k := by push_cast; ring
      rw [hc', ite_eq_left hk, hχk, hargs, mul_comm]
    -- the final numerical comparison
    have hfinal : 3 * M ≤ 9 * exp (-35 * P.llN ^ 2) * H mAP R / ((g z₀ mAP : ℝ) * Pn) +
        6 * zc P * sqrt (χ.conductor : ℝ) * log (χ.conductor : ℝ) := by
      have h1 := mul_le_mul hcoef hwidth hww (by positivity)
      have hdiv : 9 * exp (-35 * P.llN ^ 2) * H mAP R / ((g z₀ mAP : ℝ) * Pn) =
          9 * exp (-35 * P.llN ^ 2) * (H mAP R / ((g z₀ mAP : ℝ) * Pn)) := mul_div_assoc _ _ _
      rw [hMd, hdiv]
      have h2 : zc P + (omega (m' z₀ mAP) : ℝ) ≤
          zc P * (sqrt (χ.conductor : ℝ) * log (χ.conductor : ℝ)) := by
        linarith only [mul_le_mul_of_nonneg_left hs17 hzc0, hωzc, hzc0]
      linarith only [h1, h2]
    rw [hS1, ← heq]
    exact habel.trans hfinal
  · -- `P > 4 X₀ / y₁`: all terms vanish
    have hbig : 4 * X0 z₀ R mAP < Pn * y₁ := by
      have := not_le.1 hcase
      rw [div_lt_iff₀ hy1] at this
      linarith
    have hzero : ∀ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
        χ (k : ZMod (m' z₀ mAP)) *
          (ψ ((g z₀ mAP : ℝ) * ((k * Pn : ℕ) : ℝ) / X0 z₀ R mAP) : ℂ) = 0 := by
      intro k hk
      have hk' := (mem_redIntsCop_iff hg).1 hk
      have hψ0 : ψ ((g z₀ mAP : ℝ) * ((k * Pn : ℕ) : ℝ) / X0 z₀ R mAP) = 0 := by
        by_contra hne
        have hkp : (0 : ℝ) < ((k * Pn : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (hkpos k hk) hPn
        have hu : 0 < (g z₀ mAP : ℝ) * ((k * Pn : ℕ) : ℝ) / X0 z₀ R mAP :=
          div_pos (mul_pos hgR hkp) hX
        have hle := hcutoff _ hu hne
        rw [div_le_iff₀ hX] at hle
        have hk2 : (y₁ : ℝ) < 2 * g z₀ mAP * k := by
          have := hk'.1
          rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * g z₀ mAP)] at this
          linarith
        push_cast at hle
        nlinarith [mul_lt_mul_of_pos_left hk2 hPnR, hbig]
      rw [hψ0]; simp
    rw [Finset.sum_eq_zero hzero]
    simp

/-- **L3.5(4a) step (one heavy character, sum over tuples)** (PDF p. 22): summing
`heavyBound` over `p ∈ P_{m′}(y₁)^{4u₀−1}` and dividing by `D = (2R+1)(4u₀)! φ(m′)`, with
`H/(g(2R+1)) ≤ m′`, `m′/φ(m′) ≤ 3 ln N`, `∑_p 1/P ≤ Z_P^{4u₀−1} ≤ 10√u₀ (4u₀)! ν(z₀)` (part (3)),
`|P(y₁)|^{4u₀−1} y₁/(X₀ (4u₀)! ν) ≤ L_N(1/3, 0.005)` and
`z^{2ℓ₀} √r ln r · g X₀/(y₁ H) ≤ y₁^{−0.37}` (`r ≤ y₁^{3/5}`, `g ≤ y₁^{3/10}`), gives `≤
e^{−34(ln ln N)²} ν(z₀)`. -/
theorem sum_heavyBound_div_D_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, APAsympHyp P y₁ u₀ z₀ R mAP →
      ∀ χ ∈ X1 P.N y₁ z₀ mAP,
        (∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
            heavyBound P y₁ z₀ R mAP χ.conductor (∏ i, p i)) / D u₀ z₀ R mAP ≤
          exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  refine (((mAP_X0_pos_and_cutoff_params.and
    (nu_bounds_ZP_pow_and_lower hC.pnt hC.brunTitchmarsh)).and
    (EvParams.of_eventually
      (Φ := fun P => LargeN P.N ∧ P.llN ^ 4 ≤ (1 / 30000) * Lambda13 (P.N : ℝ)) (by
      filter_upwards [eventually_LargeN, eventually_ll4_le (δ := 1 / 30000) (by norm_num)]
        with N hL h4 P hPN _
      subst hPN; exact ⟨hL, h4⟩))).and (tuple_err_sum_le hC)).mono ?_
  rintro P hP ⟨⟨⟨hpar, hsand⟩, hL, hll4⟩, hcard⟩ y₁ u₀ z₀ R mAP hA χ hχ
  obtain ⟨hm, hX, -, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hX2 := hA.X0_ge_half hL hX
  obtain ⟨hz0, hz1⟩ := hA.z_lower hX
  have hlo := hA.2.2.2.1
  have hHpos : 0 < H mAP R := lt_of_lt_of_le (mul_pos hX (exp_pos _)) hlo
  have hν := (hsand y₁ u₀ hA.1.1 (z₀ : ℝ) hz0 hA.1.2.2.2).1
  have hω := hA.1.2.1
  have hgy := hA.1.2.2.1
  have hu1 := hA.one_le_u₀
  have hD := D_pos u₀ z₀ R mAP hm
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have hgR : (0 : ℝ) < g z₀ mAP := by exact_mod_cast hg
  have hm'pos : 0 < m' z₀ mAP := m'_pos hm
  have hm'R : (0 : ℝ) < m' z₀ mAP := by exact_mod_cast hm'pos
  have hφpos : (0 : ℝ) < Nat.totient (m' z₀ mAP) := by
    exact_mod_cast Nat.totient_pos.2 hm'pos
  have hFpos : (0 : ℝ) < ((4 * u₀).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hZ0 : 0 ≤ ZP y₁ := ZP_nonneg y₁
  obtain ⟨hBy, -, hu, -, h4u, -⟩ := hA.1.1
  have hu10 : (10 : ℝ) ≤ u₀ := le_trans (le_max_left _ _) hu
  have hl := hL.lam
  have hlogN := hL.logN
  have hUU := hL.U
  have hly := logy_ge hP hL hBy
  have hy1 := one_lt_of_logy_ge hL hly
  have hy0 : (0 : ℝ) < y₁ := by linarith
  have hly0 : (0 : ℝ) < log (y₁ : ℝ) := by linarith
  have hexp1 : exp 1 ≤ log (P.N : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9]) hlogN
  have hlog1 : 1 < log (P.N : ℝ) := by linarith [add_one_le_exp (1 : ℝ)]
  have hL0 : (0 : ℝ) < log (P.N : ℝ) := by linarith
  have hΛ : Ups (P.N : ℝ) * log (log (P.N : ℝ)) = Lambda13 (P.N : ℝ) := Ups_mul_loglog hlog1
  have hll105 := hL.loglog
  have hll0 : 0 ≤ log (log (P.N : ℝ)) := by linarith
  have hllΛ : log (log (P.N : ℝ)) ≤ Lambda13 (P.N : ℝ) / 10 ^ 6 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith only [mul_nonneg (sub_nonneg.2 hUU) hll0, hΛ]
  have hll2 := llN_sq_le hL
  have hlogNle : log (P.N : ℝ) ≤ exp (Lambda13 (P.N : ℝ) / 2) := by
    calc log (P.N : ℝ) = exp (log (log (P.N : ℝ))) := (exp_log (by linarith)).symm
      _ ≤ _ := exp_le_exp.2 (by linarith)
  have hulog : (u₀ : ℝ) ≤ log (P.N : ℝ) := by
    have := Ups_le_log hexp1
    linarith
  have hs0 : 0 < sqrt (u₀ : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsu : sqrt (u₀ : ℝ) ≤ log (P.N : ℝ) := by
    have : sqrt (u₀ : ℝ) ≤ u₀ :=
        Real.sqrt_le_iff.2 ⟨by linarith only [hu10], by nlinarith only [hu10]⟩
    linarith
  have hu0Λ : (u₀ : ℝ) ≤ Lambda13 (P.N : ℝ) / 400 := by
    have hUpsΛ : Ups (P.N : ℝ) * 105 ≤ Lambda13 (P.N : ℝ) := by
      rw [← hΛ]; exact mul_le_mul_of_nonneg_left hll105 (by linarith)
    linarith only [h4u, hUpsΛ]
  have hκ := Params.κ0_bounds
  -- the conductor of `χ`
  have hχ' := hχ
  simp only [X1, Xall, Finset.mem_filter, Finset.mem_univ, true_and] at hχ'
  obtain ⟨hχ1, hχh⟩ := hχ'
  have hrmem := (mem_Xheavy.1 hχh).1
  have hr2 : 2 ≤ χ.conductor := (Finset.mem_Icc.1 hrmem).1
  have hr3 : χ.conductor ≤ ⌊(y₁ : ℝ) ^ ((3 : ℝ) / 5)⌋₊ := (Finset.mem_Icc.1 hrmem).2
  have hrR : (χ.conductor : ℝ) ≤ (y₁ : ℝ) ^ ((3 : ℝ) / 5) :=
    (Nat.cast_le.2 hr3).trans (Nat.floor_le (Real.rpow_nonneg hy0.le _))
  have hr2R : (2 : ℝ) ≤ χ.conductor := by exact_mod_cast hr2
  have hlogr : log (χ.conductor : ℝ) ≤ 2 * sqrt (χ.conductor : ℝ) := by
    have h := Real.log_le_rpow_div (Nat.cast_nonneg _ : (0 : ℝ) ≤ χ.conductor)
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    have e : sqrt (χ.conductor : ℝ) / (1 / 2) = 2 * sqrt (χ.conductor : ℝ) := by ring
    linarith
  have hsr : sqrt (χ.conductor : ℝ) * sqrt (χ.conductor : ℝ) = χ.conductor :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hzc0 : 0 ≤ zc P := by unfold zc; positivity
  have hlog0 : 0 ≤ log (χ.conductor : ℝ) := Real.log_nonneg (by linarith)
  have hA2le : 6 * zc P * sqrt (χ.conductor : ℝ) * log (χ.conductor : ℝ) ≤
      12 * zc P * (y₁ : ℝ) ^ ((3 : ℝ) / 5) := by
    have h1 : sqrt (χ.conductor : ℝ) * log (χ.conductor : ℝ) ≤ 2 * χ.conductor := by
      linarith only [mul_le_mul_of_nonneg_left hlogr (Real.sqrt_nonneg (χ.conductor : ℝ)), hsr]
    calc 6 * zc P * sqrt (χ.conductor : ℝ) * log (χ.conductor : ℝ)
        = 6 * zc P * (sqrt (χ.conductor : ℝ) * log (χ.conductor : ℝ)) := by ring
      _ ≤ 6 * zc P * (2 * (y₁ : ℝ) ^ ((3 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) hzc0)
      _ = _ := by ring
  -- the pointwise bound for `heavyBound`
  obtain ⟨A1, hA1⟩ : ∃ A1 : ℝ, A1 = 9 * exp (-35 * P.llN ^ 2) * H mAP R / g z₀ mAP := ⟨_, rfl⟩
  obtain ⟨A2, hA2d⟩ : ∃ A2 : ℝ, A2 = 6 * zc P * sqrt (χ.conductor : ℝ) *
      log (χ.conductor : ℝ) := ⟨_, rfl⟩
  have hA10 : 0 ≤ A1 := by
    rw [hA1]
    exact div_nonneg (mul_nonneg (by positivity) hHpos.le) hgR.le
  have hA20 : 0 ≤ A2 := by
    rw [hA2d]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hzc0) (Real.sqrt_nonneg _)) hlog0
  have hpt : ∀ p : Fin (4 * u₀ - 1) → ℕ,
      heavyBound P y₁ z₀ R mAP χ.conductor (∏ i, p i) ≤
        A1 * (1 / ((∏ i, p i : ℕ) : ℝ)) + A2 := by
    intro p
    unfold heavyBound
    split_ifs with h
    · apply le_of_eq
      rw [hA1, hA2d, div_mul_div_comm, mul_one]
    · exact add_nonneg (mul_nonneg hA10 (by positivity)) hA20
  have hSD : redPrimes y₁ (m' z₀ mAP) ⊆ dyadicPrimes y₁ := Finset.filter_subset _ _
  have hZr : ∑ q ∈ redPrimes y₁ (m' z₀ mAP), (1 : ℝ) / (q : ℝ) ≤ ZP y₁ :=
    Finset.sum_le_sum_of_subset_of_nonneg hSD fun q _ _ => by positivity
  have hZr0 : 0 ≤ ∑ q ∈ redPrimes y₁ (m' z₀ mAP), (1 : ℝ) / (q : ℝ) :=
    Finset.sum_nonneg fun q _ => by positivity
  have hcardS : ((redPrimes y₁ (m' z₀ mAP)).card : ℝ) ≤ ((dyadicPrimes y₁).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hSD
  have hcardT : ((redTuples y₁ u₀ (m' z₀ mAP)).card : ℝ) =
      ((redPrimes y₁ (m' z₀ mAP)).card : ℝ) ^ (4 * u₀ - 1) := by
    unfold redTuples; rw [Fintype.card_piFinset]; simp
  have hsum : ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
        heavyBound P y₁ z₀ R mAP χ.conductor (∏ i, p i) ≤
      A1 * ZP y₁ ^ (4 * u₀ - 1) + A2 * ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) := by
    calc _ ≤ ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), (A1 * (1 / ((∏ i, p i : ℕ) : ℝ)) + A2) :=
          Finset.sum_le_sum fun p _ => hpt p
      _ = A1 * (∑ q ∈ redPrimes y₁ (m' z₀ mAP), (1 : ℝ) / (q : ℝ)) ^ (4 * u₀ - 1) +
          A2 * ((redPrimes y₁ (m' z₀ mAP)).card : ℝ) ^ (4 * u₀ - 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcardT]
          unfold redTuples
          rw [sum_pi_inv]
          ring
      _ ≤ _ := by
          refine add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZr0 hZr _) hA10)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardS _) hA20)
  -- `D`, `H`, `g`, `m'`
  have hmAPg : (mAP : ℝ) = g z₀ mAP * m' z₀ mAP := by
    have h : mAP = g z₀ mAP * m' z₀ mAP := (Nat.mul_div_cancel' (Nat.gcd_dvd_right z₀ mAP)).symm
    have := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at this
    exact this
  have hHg : H mAP R = 2 * ((g z₀ mAP : ℝ) * (m' z₀ mAP : ℝ)) * R := by
    unfold H; rw [hmAPg]
  have hA1v : A1 = 18 * exp (-35 * P.llN ^ 2) * (m' z₀ mAP : ℝ) * R := by
    have hgne : (g z₀ mAP : ℝ) ≠ 0 := hgR.ne'
    rw [hA1, hHg, div_eq_iff hgne]; ring
  have hDd : D u₀ z₀ R mAP = (2 * (R : ℝ) + 1) * ((4 * u₀).factorial : ℝ) *
      (Nat.totient (m' z₀ mAP) : ℝ) := by unfold D F; rfl
  have hRr : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  -- `m' ≤ 3 ln N · φ(m')`
  have hmφ : (m' z₀ mAP : ℝ) ≤ 3 * log (P.N : ℝ) * Nat.totient (m' z₀ mAP) := by
    have h1 := totient_ratio_le (m' z₀ mAP) hm'pos
    rw [div_le_iff₀ hφpos] at h1
    have h2 : (omega (m' z₀ mAP) : ℝ) ≤ (omega mAP : ℝ) := by
      have : (m' z₀ mAP).primeFactors ⊆ mAP.primeFactors :=
        Nat.primeFactors_mono (m'_dvd z₀ mAP) hm.ne'
      exact_mod_cast Finset.card_le_card this
    have h3 : ((omega (m' z₀ mAP) : ℝ) + 1) * Nat.totient (m' z₀ mAP) ≤
        3 * log (P.N : ℝ) * Nat.totient (m' z₀ mAP) :=
      mul_le_mul_of_nonneg_right (by linarith) hφpos.le
    linarith
  -- `Z^n ≤ 10 √u₀ (4u₀)! ν`
  have hZn : ZP y₁ ^ (4 * u₀ - 1) ≤ 10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) *
      nu z₀ y₁ u₀ := by
    have h := hν
    rw [div_le_iff₀ hFpos] at h
    have h2 : 1 / (10 * sqrt (u₀ : ℝ)) * ZP y₁ ^ (4 * u₀ - 1) ≤
        nu z₀ y₁ u₀ * ((4 * u₀).factorial : ℝ) := h
    have h3 : (0 : ℝ) < 10 * sqrt (u₀ : ℝ) := by positivity
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ h3] at h2
    linarith
  have hν0 : 0 ≤ nu z₀ y₁ u₀ := nu_nonneg _ _ _
  have he0 : 0 < exp (-34 * P.llN ^ 2) := exp_pos _
  have he35 : 0 < exp (-35 * P.llN ^ 2) := exp_pos _
  have hE : exp (-34 * P.llN ^ 2) = exp (-35 * P.llN ^ 2) * exp (P.llN ^ 2) := by
    rw [← exp_add]; congr 1; ring
  -- first part: `A1 Z^n ≤ ½ e ν D`
  have hpart1 : A1 * ZP y₁ ^ (4 * u₀ - 1) ≤
      (1 / 2) * (exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP) := by
    have hnum : 540 * log (P.N : ℝ) * sqrt (u₀ : ℝ) ≤ exp (P.llN ^ 2) := by
      have hsL : sqrt (u₀ : ℝ) * log (P.N : ℝ) ≤ log (P.N : ℝ) * log (P.N : ℝ) :=
        mul_le_mul_of_nonneg_right hsu hL0.le
      have hLL : log (P.N : ℝ) * log (P.N : ℝ) = exp (2 * log (log (P.N : ℝ))) := by
        rw [two_mul, exp_add, exp_log hL0]
      have h540 : (540 : ℝ) ≤ exp 540 := by linarith [add_one_le_exp (540 : ℝ)]
      have hll2' : 540 + 2 * log (log (P.N : ℝ)) ≤ P.llN ^ 2 := by
        unfold Params.llN; linarith only [mul_nonneg hll0 (sub_nonneg.2 hll105), hll105]
      calc 540 * log (P.N : ℝ) * sqrt (u₀ : ℝ) = 540 * (sqrt (u₀ : ℝ) * log (P.N : ℝ)) := by ring
        _ ≤ exp 540 * exp (2 * log (log (P.N : ℝ))) := by
            rw [← hLL]
            exact mul_le_mul h540 hsL (mul_nonneg (Real.sqrt_nonneg _) hL0.le) (exp_pos _).le
        _ = exp (540 + 2 * log (log (P.N : ℝ))) := by rw [← exp_add]
        _ ≤ exp (P.llN ^ 2) := exp_le_exp.2 hll2'
    have hFD : (1 / 2) * (exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP) ≥
        exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * (R * ((4 * u₀).factorial : ℝ) *
          (Nat.totient (m' z₀ mAP) : ℝ)) := by
      rw [hDd]
      have hnn : 0 ≤ exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ := mul_nonneg he0.le hν0
      have : 0 ≤ ((4 * u₀).factorial : ℝ) * (Nat.totient (m' z₀ mAP) : ℝ) :=
        mul_nonneg hFpos.le hφpos.le
      linarith only [mul_nonneg hnn this]
    refine le_trans ?_ hFD
    -- `A1 Z^n ≤ 540 e35 ln N √u₀ φ R (4u₀)! ν`
    have h1 : A1 * ZP y₁ ^ (4 * u₀ - 1) ≤ 18 * exp (-35 * P.llN ^ 2) * (3 * log (P.N : ℝ) *
        Nat.totient (m' z₀ mAP)) * R * (10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) *
          nu z₀ y₁ u₀) := by
      rw [hA1v]
      have hc : 0 ≤ 18 * exp (-35 * P.llN ^ 2) * R := by positivity
      calc 18 * exp (-35 * P.llN ^ 2) * (m' z₀ mAP : ℝ) * R * ZP y₁ ^ (4 * u₀ - 1)
          = (18 * exp (-35 * P.llN ^ 2) * R) * ((m' z₀ mAP : ℝ) * ZP y₁ ^ (4 * u₀ - 1)) := by ring
        _ ≤ (18 * exp (-35 * P.llN ^ 2) * R) * ((3 * log (P.N : ℝ) *
              Nat.totient (m' z₀ mAP)) * (10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) *
                nu z₀ y₁ u₀)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hmφ hZn (pow_nonneg hZ0 _)
              (mul_nonneg (mul_nonneg (by norm_num) hL0.le) hφpos.le)) hc
        _ = _ := by ring
    refine h1.trans ?_
    have hee : exp (-34 * P.llN ^ 2) = exp (-35 * P.llN ^ 2) * exp (P.llN ^ 2) := hE
    have hB0 : 0 ≤ exp (-35 * P.llN ^ 2) * nu z₀ y₁ u₀ * (R * ((4 * u₀).factorial : ℝ) *
        (Nat.totient (m' z₀ mAP) : ℝ)) :=
      mul_nonneg (mul_nonneg he35.le hν0) (mul_nonneg (mul_nonneg hRr hFpos.le) hφpos.le)
    calc 18 * exp (-35 * P.llN ^ 2) * (3 * log (P.N : ℝ) * Nat.totient (m' z₀ mAP)) * R *
          (10 * sqrt (u₀ : ℝ) * ((4 * u₀).factorial : ℝ) * nu z₀ y₁ u₀)
        = (540 * log (P.N : ℝ) * sqrt (u₀ : ℝ)) *
          (exp (-35 * P.llN ^ 2) * nu z₀ y₁ u₀ * (R * ((4 * u₀).factorial : ℝ) *
            (Nat.totient (m' z₀ mAP) : ℝ))) := by ring
      _ ≤ exp (P.llN ^ 2) * (exp (-35 * P.llN ^ 2) * nu z₀ y₁ u₀ * (R * ((4 * u₀).factorial : ℝ) *
            (Nat.totient (m' z₀ mAP) : ℝ))) := mul_le_mul_of_nonneg_right hnum hB0
      _ = exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * (R * ((4 * u₀).factorial : ℝ) *
            (Nat.totient (m' z₀ mAP) : ℝ)) := by rw [hee]; ring
  -- second part: `A2 |P|^n ≤ ½ e ν D` (the general tuple-count error bound)
  have hpart2 : A2 * ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) ≤
      (1 / 2) * (exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ * D u₀ z₀ R mAP) :=
    hcard y₁ u₀ z₀ R mAP hA A2 (by rw [hA2d]; exact hA2le)
  rw [div_le_iff₀ hD]
  linarith [hsum, hpart1, hpart2]

/-- **L3.5(4a) step (one heavy character)** (PDF p. 22): for `χ ∈ X₁`, partial
summation in `m′₁` against Lemma 3.3(2) (Pólya–Vinogradov, conductor `r ≤ y₁^{3/5}`) gives
`|S±(χ)|/((2R+1)(4u₀)! φ(m′)) ≤ e^{−34(ln ln N)²} ν(z₀)`. -/
theorem norm_Sχ_div_D_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, APAsympHyp P y₁ u₀ z₀ R mAP → ∀ ψm ψp : ℝ → ℝ,
      CutoffPair (δ1 z₀ R mAP) (η1 P) ψm ψp → ∀ ψ, ψ = ψm ∨ ψ = ψp →
        ∀ χ ∈ X1 P.N y₁ z₀ mAP,
          ‖Sχ y₁ u₀ z₀ R mAP χ ψ‖ / D u₀ z₀ R mAP ≤ exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  refine ((mAP_X0_pos_and_cutoff_params.and (norm_inner_sum_le_heavyBound hC)).and
    (sum_heavyBound_div_D_le hC)).mono
    fun P _ h y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ χ hχ => ?_
  obtain ⟨⟨hpar, hin⟩, hsum⟩ := h
  obtain ⟨hm, hX, ⟨-, hδ⟩, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hmR : (0 : ℝ) ≤ mAP * R := by positivity
  have hXz : X0 z₀ R mAP ≤ z₀ := by unfold X0; linarith
  have hS := Sχ_eq_tuples y₁ u₀ z₀ R mAP hm hX hXz χ ψ (cutoff_supp hδ hψ hψψ)
  have hD0 := D_pos u₀ z₀ R mAP hm
  have hnorm : ‖Sχ y₁ u₀ z₀ R mAP χ ψ‖ ≤
      ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), heavyBound P y₁ z₀ R mAP χ.conductor (∏ i, p i) := by
    rw [hS]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    have hfac : ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
        χ ((k * ∏ i, p i : ℕ) : ZMod (m' z₀ mAP)) *
          (ψ (g z₀ mAP * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP) : ℂ) =
        χ ((∏ i, p i : ℕ) : ZMod (m' z₀ mAP)) *
          ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP), χ (k : ZMod (m' z₀ mAP)) *
            (ψ (g z₀ mAP * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Nat.cast_mul, map_mul]
      ring
    rw [hfac, norm_mul]
    calc _ ≤ 1 * ‖∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP), χ (k : ZMod (m' z₀ mAP)) *
            (ψ (g z₀ mAP * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP) : ℂ)‖ :=
          mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
      _ ≤ _ := by
          rw [one_mul]
          exact hin y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ χ hχ p hp
  have hs := hsum y₁ u₀ z₀ R mAP hA χ hχ
  rw [div_le_iff₀ hD0] at hs ⊢
  exact hnorm.trans hs

/-- **L3.5(4a) step (number of heavy characters)** (PDF p. 22): `|X₁| ≤ (ln N)^83`
by part (2) (a character mod `m′` is determined by its primitive character). -/
theorem card_X1_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, APAsympHyp P y₁ u₀ z₀ R mAP →
      ((X1 P.N y₁ z₀ mAP).card : ℝ) ≤ (log P.N) ^ 83 := by
  refine (lemma_3_5_2 hC.largeSieve hC.pnt).mono fun P _ h y₁ u₀ z₀ R mAP hA => ?_
  classical
  refine le_trans ?_ (h y₁ u₀ hA.1.1).1
  have hinj : Set.InjOn (fun χ : DirichletCharacter ℂ (m' z₀ mAP) =>
      (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ r : ℕ, DirichletCharacter ℂ r))
      (X1 P.N y₁ z₀ mAP : Set (DirichletCharacter ℂ (m' z₀ mAP))) := by
    intro χ _ χ' _ he
    rw [← χ.changeLevel_primitiveCharacter, ← χ'.changeLevel_primitiveCharacter]
    exact changeLevel_eq_of_sigma_eq _ _ _ _ he
  have := Finset.card_le_card_of_injOn _ (fun χ hχ => (Finset.mem_filter.1 hχ).2) hinj
  exact_mod_cast this


/-- **L3.5(4a) step (remaining characters, Mellin inversion)** (PDF p. 22): Lemma 3.1(2)
(Mellin inversion, `S±(χ) = (1/2π)∫ ψ̂±(it) (X₀/g)^{it} A(χ,it) Q(χ,it)^{4u₀−1} dt`, the
Dirichlet series being a finite sum), the bound `|ψ̂±(it)(X₀/g)^{it}| = |ψ̂±(it)|`, and the
trivial bounds `|A| ≤ y₁/g`, `|Q| ≤ |P(y₁)|` on the tail `|t| > T_Mel`, give: if `K` bounds
`∑_{χ ∈ X₂} |A||Q|^{4u₀−1}` on `|t| ≤ T_Mel`, then
`|∑_{χ ∈ X₂} χ̄(z₀′) S±(χ)| ≤ (2π)^{−1} ‖ψ̂‖₁ K + (2π)^{−1} |X₂| (y₁/g) |P(y₁)|^{4u₀−1}
∫_{|t|>T_Mel} |ψ̂|`. -/
theorem norm_charSum_X2_le_mellin : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, APAsympHyp P y₁ u₀ z₀ R mAP → ∀ ψm ψp : ℝ → ℝ,
      CutoffPair (δ1 z₀ R mAP) (η1 P) ψm ψp → ∀ ψ, ψ = ψm ∨ ψ = ψp →
        ∀ K : ℝ, (∀ t : ℝ, |t| ≤ TMel P.N →
            ∑ χ ∈ X2 P.N y₁ z₀ mAP,
              ‖Apoly y₁ z₀ mAP χ t‖ * ‖Qpoly y₁ z₀ mAP χ t‖ ^ (4 * u₀ - 1) ≤ K) →
          ‖charSum y₁ u₀ z₀ R mAP (X2 P.N y₁ z₀ mAP) ψ‖ ≤
            (1 / (2 * π)) * mnorm ψ * K +
              (1 / (2 * π)) * ((X2 P.N y₁ z₀ mAP).card : ℝ) * ((y₁ : ℝ) / g z₀ mAP) *
                ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) * mtail (TMel P.N) ψ := by
  refine mAP_X0_pos_and_cutoff_params.mono ?_
  intro P hP hpar y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ K hK
  obtain ⟨hm, hX, ⟨-, hδ⟩, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hmR : (0 : ℝ) ≤ mAP * R := by positivity
  have hXz : X0 z₀ R mAP ≤ z₀ := by unfold X0; linarith
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have hgR : (0 : ℝ) < g z₀ mAP := by exact_mod_cast hg
  have hψsupp := cutoff_supp hδ hψ hψψ
  have hcom : GevreyCutoffCommon (δ1 z₀ R mAP) (η1 P) ψ := by
    obtain ⟨hc1, hc2, -⟩ := hψ
    rcases hψψ with h | h
    · rw [h]; exact hc1
    · rw [h]; exact hc2
  obtain ⟨-, -, -, -, hinv, -, -⟩ := hcom
  have hinv' : ∀ u : ℝ, 0 < u → (ψ u : ℂ) =
      (1 / (2 * (π : ℂ))) * ∫ t : ℝ, mel ψ t * (u : ℂ) ^ (-(Complex.I * t)) := hinv
  have hmn : mnorm ψ = ∫ t : ℝ, ‖mel ψ t‖ := rfl
  have hmt : mtail (TMel P.N) ψ = ∫ t in {t : ℝ | TMel P.N < |t|}, ‖mel ψ t‖ := rfl
  have h2π : (0 : ℝ) < 1 / (2 * π) := by positivity
  have hnorm2π : ‖(1 / (2 * (π : ℂ)))‖ = 1 / (2 * π) := by
    rw [show (1 / (2 * (π : ℂ))) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2π]
  have hΦ0 : 0 ≤ mnorm ψ := MeasureTheory.integral_nonneg fun t => norm_nonneg _
  have htail0 : 0 ≤ mtail (TMel P.N) ψ := MeasureTheory.integral_nonneg fun t => norm_nonneg _
  have hK0 : 0 ≤ K := by
    refine le_trans (Finset.sum_nonneg fun χ _ => ?_) (hK 0 ?_)
    · exact mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
    · rw [abs_zero]; exact TMel_nonneg _
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ((X2 P.N y₁ z₀ mAP).card : ℝ) *
      (((y₁ : ℝ) / g z₀ mAP) * ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1)) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  by_cases hz : ∀ u : ℝ, 0 < u → ψ u = 0
  · -- every `S^ψ(χ)` vanishes
    have hS0 : ∀ χ : DirichletCharacter ℂ (m' z₀ mAP), Sχ y₁ u₀ z₀ R mAP χ ψ = 0 := by
      intro χ
      unfold Sχ
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn1 : (0 : ℝ) < n := Nat.cast_pos.2 (Finset.mem_Icc.1 hn).1
      have hpos : (0 : ℝ) < g z₀ mAP * n / X0 z₀ R mAP := div_pos (mul_pos hgR hn1) hX
      rw [hz _ hpos]; simp
    have hcs0 : charSum y₁ u₀ z₀ R mAP (X2 P.N y₁ z₀ mAP) ψ = 0 := by
      unfold charSum
      exact Finset.sum_eq_zero fun χ _ => by rw [hS0 χ, mul_zero]
    rw [hcs0, norm_zero]
    have hrest : 0 ≤ (1 / (2 * π)) * ((X2 P.N y₁ z₀ mAP).card : ℝ) * ((y₁ : ℝ) / g z₀ mAP) *
        ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1) * mtail (TMel P.N) ψ :=
      mul_nonneg (by positivity) htail0
    have h1 : 0 ≤ (1 / (2 * π)) * mnorm ψ * K := mul_nonneg (mul_nonneg h2π.le hΦ0) hK0
    linarith
  · push Not at hz
    obtain ⟨u₁, hu₁, hψu₁⟩ := hz
    have hJ : MeasureTheory.Integrable
        (fun t : ℝ => mel ψ t * (u₁ : ℂ) ^ (-(Complex.I * t))) := by
      by_contra hnot
      have h := hinv' u₁ hu₁
      rw [MeasureTheory.integral_undef hnot, mul_zero] at h
      exact hψu₁ (Complex.ofReal_eq_zero.1 h)
    have hΦint : MeasureTheory.Integrable (fun t : ℝ => ‖mel ψ t‖) :=
      hJ.norm.congr (Filter.Eventually.of_forall fun t => by
        simp only [norm_mul, norm_ofReal_cpow_imag u₁ hu₁ t, mul_one])
    have hint : ∀ u : ℝ, 0 < u → MeasureTheory.Integrable
        (fun t : ℝ => mel ψ t * (u : ℂ) ^ (-(Complex.I * t))) := by
      intro u hu
      have hw : Continuous fun t : ℝ => (((u / u₁ : ℝ)) : ℂ) ^ (-(Complex.I * t)) := by
        refine Continuous.const_cpow (by fun_prop) (Or.inl ?_)
        exact_mod_cast (div_pos hu hu₁).ne'
      have hu₁c : (u₁ : ℂ) ≠ 0 := by exact_mod_cast hu₁.ne'
      have hmul : ∀ t : ℝ, mel ψ t * (u : ℂ) ^ (-(Complex.I * t)) =
          (mel ψ t * (u₁ : ℂ) ^ (-(Complex.I * t))) *
            (((u / u₁ : ℝ)) : ℂ) ^ (-(Complex.I * t)) := by
        intro t
        have h1 : (u : ℂ) = (u₁ : ℂ) * ((u / u₁ : ℝ) : ℂ) := by
          push_cast; field_simp
        rw [mul_assoc, ← Complex.mul_cpow_ofReal_nonneg hu₁.le (div_pos hu hu₁).le, ← h1]
      have hfun : (fun t : ℝ => mel ψ t * (u : ℂ) ^ (-(Complex.I * t))) =
          fun t : ℝ => (mel ψ t * (u₁ : ℂ) ^ (-(Complex.I * t))) *
            (((u / u₁ : ℝ)) : ℂ) ^ (-(Complex.I * t)) := funext hmul
      rw [hfun]
      refine hJ.norm.mono' (hJ.aestronglyMeasurable.mul hw.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t => le_of_eq ?_)
      rw [norm_mul, norm_ofReal_cpow_imag _ (div_pos hu hu₁) t, mul_one]
    obtain ⟨fk, hfk⟩ : ∃ fk : DirichletCharacter ℂ (m' z₀ mAP) →
        (Fin (4 * u₀ - 1) → ℕ) → ℕ → ℝ → ℂ,
        ∀ χ p k t, fk χ p k t = χ ((k * ∏ i, p i : ℕ) : ZMod (m' z₀ mAP)) *
          (mel ψ t * (((g z₀ mAP * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP : ℝ) : ℂ) ^
            (-(Complex.I * t)))) := ⟨_, fun _ _ _ _ => rfl⟩
    have hpos : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP), ∀ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
        0 < (g z₀ mAP : ℝ) * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP := by
      intro p hp k hk
      have := tuple_pos hp hk
      exact div_pos (mul_pos hgR (by exact_mod_cast this)) hX
    have hfk_int : ∀ χ : DirichletCharacter ℂ (m' z₀ mAP), ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
        ∀ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP), MeasureTheory.Integrable (fk χ p k) := by
      intro χ p hp k hk
      have h := (hint _ (hpos p hp k hk)).const_mul
        (χ ((k * ∏ i, p i : ℕ) : ZMod (m' z₀ mAP)))
      have e : fk χ p k = fun t => χ ((k * ∏ i, p i : ℕ) : ZMod (m' z₀ mAP)) *
          (mel ψ t * (((g z₀ mAP * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP : ℝ) : ℂ) ^
            (-(Complex.I * t)))) := funext (hfk χ p k)
      rw [e]; exact h
    have hSχ : ∀ χ : DirichletCharacter ℂ (m' z₀ mAP), Sχ y₁ u₀ z₀ R mAP χ ψ =
        (1 / (2 * (π : ℂ))) * ∫ t : ℝ,
          ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
            fk χ p k t := by
      intro χ
      rw [Sχ_eq_tuples y₁ u₀ z₀ R mAP hm hX hXz χ ψ hψsupp,
        ← sum_sum_integral _ _ (fk χ) (hfk_int χ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [hfk]
      rw [hinv' _ (hpos p hp k hk), MeasureTheory.integral_const_mul]
      ring
    have hcs : charSum y₁ u₀ z₀ R mAP (X2 P.N y₁ z₀ mAP) ψ =
        (1 / (2 * (π : ℂ))) * ∫ t : ℝ, mel ψ t *
          ((((g z₀ mAP : ℝ) / X0 z₀ R mAP : ℝ) : ℂ) ^ (-(Complex.I * t))) *
          ∑ χ ∈ X2 P.N y₁ z₀ mAP, χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ *
            (Apoly y₁ z₀ mAP χ t * Qpoly y₁ z₀ mAP χ t ^ (4 * u₀ - 1)) := by
      have hgint : ∀ χ ∈ X2 P.N y₁ z₀ mAP, MeasureTheory.Integrable (fun t : ℝ =>
          χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ * ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
            ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP), fk χ p k t) := fun χ _ =>
        (MeasureTheory.integrable_finsetSum _ fun p hp =>
          MeasureTheory.integrable_finsetSum _ fun k hk => hfk_int χ p hp k hk).const_mul _
      unfold charSum
      calc ∑ χ ∈ X2 P.N y₁ z₀ mAP, χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ *
              Sχ y₁ u₀ z₀ R mAP χ ψ
          = ∑ χ ∈ X2 P.N y₁ z₀ mAP, (1 / (2 * (π : ℂ))) * ∫ t : ℝ,
              χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ * ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
                ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP), fk χ p k t := by
            refine Finset.sum_congr rfl fun χ _ => ?_
            rw [hSχ χ, MeasureTheory.integral_const_mul]; ring
        _ = (1 / (2 * (π : ℂ))) * ∫ t : ℝ, ∑ χ ∈ X2 P.N y₁ z₀ mAP,
              χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ * ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP),
                ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP), fk χ p k t := by
            rw [← Finset.mul_sum, MeasureTheory.integral_finsetSum _ hgint]
        _ = _ := by
            congr 1
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
            dsimp only
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun χ _ => ?_
            have h := term_integrand y₁ u₀ z₀ R mAP hg hX χ ψ t
            simp only [hfk]
            rw [h]
            ring
    -- the bounds
    have hbG : ∀ t : ℝ, ‖∑ χ ∈ X2 P.N y₁ z₀ mAP, χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ *
        (Apoly y₁ z₀ mAP χ t * Qpoly y₁ z₀ mAP χ t ^ (4 * u₀ - 1))‖ ≤
        ∑ χ ∈ X2 P.N y₁ z₀ mAP, ‖Apoly y₁ z₀ mAP χ t‖ * ‖Qpoly y₁ z₀ mAP χ t‖ ^ (4 * u₀ - 1) := by
      intro t
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
      rw [norm_mul, norm_mul, norm_pow]
      calc _ ≤ 1 * (‖Apoly y₁ z₀ mAP χ t‖ * ‖Qpoly y₁ z₀ mAP χ t‖ ^ (4 * u₀ - 1)) :=
            mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _)
              (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
        _ = _ := one_mul _
    have hbC : ∀ t : ℝ, ∑ χ ∈ X2 P.N y₁ z₀ mAP,
        ‖Apoly y₁ z₀ mAP χ t‖ * ‖Qpoly y₁ z₀ mAP χ t‖ ^ (4 * u₀ - 1) ≤ C := by
      intro t
      calc _ ≤ ∑ χ ∈ X2 P.N y₁ z₀ mAP,
            (((y₁ : ℝ) / g z₀ mAP) * ((dyadicPrimes y₁).card : ℝ) ^ (4 * u₀ - 1)) :=
          Finset.sum_le_sum fun χ _ => mul_le_mul (norm_Apoly_le y₁ z₀ mAP hg χ t)
            (pow_le_pow_left₀ (norm_nonneg _) (norm_Qpoly_le y₁ z₀ mAP χ t) _)
            (pow_nonneg (norm_nonneg _) _) (by positivity)
        _ = C := by rw [Finset.sum_const, nsmul_eq_mul, hC]
    have hSm : MeasurableSet {t : ℝ | TMel P.N < |t|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, ∀ t, b t = K * ‖mel ψ t‖ +
        C * ({t : ℝ | TMel P.N < |t|}.indicator (fun t => ‖mel ψ t‖) t) := ⟨_, fun _ => rfl⟩
    have hbfun : b = fun t => K * ‖mel ψ t‖ +
        C * ({t : ℝ | TMel P.N < |t|}.indicator (fun t => ‖mel ψ t‖) t) := funext hb
    have hbint : MeasureTheory.Integrable b := by
      rw [hbfun]
      exact (hΦint.const_mul K).add ((hΦint.indicator hSm).const_mul C)
    have hpt : ∀ t : ℝ, ‖mel ψ t *
          ((((g z₀ mAP : ℝ) / X0 z₀ R mAP : ℝ) : ℂ) ^ (-(Complex.I * t))) *
          ∑ χ ∈ X2 P.N y₁ z₀ mAP, χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ *
            (Apoly y₁ z₀ mAP χ t * Qpoly y₁ z₀ mAP χ t ^ (4 * u₀ - 1))‖ ≤ b t := by
      intro t
      rw [hb, norm_mul, norm_mul, norm_ofReal_cpow_imag _ (div_pos hgR hX) t, mul_one]
      by_cases ht : TMel P.N < |t|
      · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | TMel P.N < |t|} from ht)]
        have hG := (hbG t).trans (hbC t)
        nlinarith [mul_le_mul_of_nonneg_left hG (norm_nonneg (mel ψ t)),
          mul_nonneg hK0 (norm_nonneg (mel ψ t))]
      · rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | TMel P.N < |t|} from fun h => ht h),
          mul_zero, add_zero]
        have hG := (hbG t).trans (hK t (not_lt.1 ht))
        nlinarith [mul_le_mul_of_nonneg_left hG (norm_nonneg (mel ψ t))]
    have hfinal : ‖charSum y₁ u₀ z₀ R mAP (X2 P.N y₁ z₀ mAP) ψ‖ ≤
        (1 / (2 * π)) * (K * mnorm ψ + C * mtail (TMel P.N) ψ) := by
      rw [hcs, norm_mul, hnorm2π]
      refine mul_le_mul_of_nonneg_left ?_ h2π.le
      calc _ ≤ ∫ t : ℝ, ‖mel ψ t *
            ((((g z₀ mAP : ℝ) / X0 z₀ R mAP : ℝ) : ℂ) ^ (-(Complex.I * t))) *
            ∑ χ ∈ X2 P.N y₁ z₀ mAP, χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ *
              (Apoly y₁ z₀ mAP χ t * Qpoly y₁ z₀ mAP χ t ^ (4 * u₀ - 1))‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, b t :=
            MeasureTheory.integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun t => norm_nonneg _) hbint
              (Filter.Eventually.of_forall hpt)
        _ = K * mnorm ψ + C * mtail (TMel P.N) ψ := by
            simp only [hb]
            rw [MeasureTheory.integral_add (hΦint.const_mul K)
              ((hΦint.indicator hSm).const_mul C), MeasureTheory.integral_const_mul,
              MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator hSm, hmn, hmt]
    calc _ ≤ _ := hfinal
      _ = _ := by rw [hC]; ring

/-- **L3.5(4a) step (remaining characters, pointwise bound)** (PDF p. 23): for `χ ∈ X₂`
induced by `χ*` mod `r` (`r ∣ m′ ∣ m_AP`, so `r ≤ Q_AP`) and `|t| ≤ T_Mel`: if `r ≤ y₁^{3/5}` then
`χ* ∉ X_heavy(y₁)` gives `|P_{y₁}(χ*,it)| ≤ (ln N)^{−20}|P(y₁)|`; if `r > y₁^{3/5}` then
`r ∉ F_bad` gives `|P_{y₁}(χ*,it)|^{u₀} ≤ θ_ls |P(y₁)|^{u₀}`; removing the `≤ 2 ln N` primes
`p ∣ m′` gives `|Q(χ,it)|^{u₀} ≤ (11/10)θ_ls |P(y₁)|^{u₀}` (we state the constant `2`). -/
theorem norm_Qpoly_pow_le_θls (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, APAsympHyp P y₁ u₀ z₀ R mAP →
      ∀ χ ∈ X2 P.N y₁ z₀ mAP, ∀ t : ℝ, |t| ≤ TMel P.N →
        ‖Qpoly y₁ z₀ mAP χ t‖ ^ u₀ ≤ 2 * θls P.N * ((dyadicPrimes y₁).card : ℝ) ^ u₀ := by
  obtain ⟨x₀, hx4, hx₀⟩ := dyadicPrimes_card_ge hC.pnt
  refine ((mAP_X0_pos_and_cutoff_params.and (admissible_y_ge x₀)).and
    (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
      filter_upwards [eventually_LargeN] with N hL P hPN _
      subst hPN; exact hL))).mono ?_
  rintro P hP ⟨⟨hpar, hyge⟩, hL⟩ y₁ u₀ z₀ R mAP hA χ hχ t ht
  obtain ⟨hm, hX, -, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  have hm' : 0 < m' z₀ mAP := m'_pos hm
  have : NeZero (m' z₀ mAP) := ⟨hm'.ne'⟩
  have hy : x₀ ≤ (y₁ : ℝ) := hyge y₁ u₀ hA.1.1
  have hu1 : 1 ≤ u₀ := hA.one_le_u₀
  have hu0 : u₀ ≠ 0 := by omega
  have hu0R : (u₀ : ℝ) ≠ 0 := by exact_mod_cast hu0
  obtain ⟨⟨hadm, hω, -, -⟩, hQ, hFb, -, -⟩ := hA
  obtain ⟨hBy, -, hu, -, h4u, -⟩ := hadm
  have hu10 : (10 : ℝ) ≤ u₀ := le_trans (le_max_left _ _) hu
  have huU : Ups P.N / 30 ≤ u₀ := le_trans (le_max_right _ _) hu
  have hu0pos : (0 : ℝ) < u₀ := by linarith
  have hl := hL.lam
  have hlogN := hL.logN
  have hUU := hL.U
  have hly := logy_ge hP hL hBy
  have hy1 := one_lt_of_logy_ge hL hly
  have hy0 : (0 : ℝ) < y₁ := by linarith
  have hexp1 : exp 1 ≤ log (P.N : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9]) hlogN
  have hlog1 : 1 < log (P.N : ℝ) := by linarith [add_one_le_exp (1 : ℝ)]
  have hΛ : Ups (P.N : ℝ) * log (log (P.N : ℝ)) = Lambda13 (P.N : ℝ) := Ups_mul_loglog hlog1
  have hll0 : 0 ≤ log (log (P.N : ℝ)) := by have := hL.loglog; linarith
  have hllΛ : log (log (P.N : ℝ)) ≤ Lambda13 (P.N : ℝ) / 10 ^ 6 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith only [mul_nonneg (sub_nonneg.2 hUU) hll0, hΛ]
  have hlogNle : log (P.N : ℝ) ≤ exp (Lambda13 (P.N : ℝ) / 2) := by
    calc log (P.N : ℝ) = exp (log (log (P.N : ℝ))) := (exp_log (by linarith)).symm
      _ ≤ _ := exp_le_exp.2 (by linarith)
  have hulog : (u₀ : ℝ) ≤ log (P.N : ℝ) := by
    have := Ups_le_log hexp1
    linarith
  -- the primes `P(y₁)`
  have hPlow : exp (log (y₁ : ℝ) / 2) / 6 ≤ ((dyadicPrimes y₁).card : ℝ) := by
    have h1 := hx₀ y₁ hy
    have hly0 : 0 < log (y₁ : ℝ) := by linarith
    have hE : exp (log (y₁ : ℝ) / 2) * exp (log (y₁ : ℝ) / 2) = y₁ := by
      rw [← exp_add, show log (y₁ : ℝ) / 2 + log (y₁ : ℝ) / 2 = log y₁ by ring, exp_log hy0]
    have hE1 : log (y₁ : ℝ) ≤ 2 * exp (log (y₁ : ℝ) / 2) := by
      linarith [add_one_le_exp (log (y₁ : ℝ) / 2)]
    refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_nonneg (exp_pos (log (y₁ : ℝ) / 2)).le (sub_nonneg.2 hE1)]
  have hPlow' : exp (17 / 2 * Lambda13 (P.N : ℝ)) / 6 ≤ ((dyadicPrimes y₁).card : ℝ) := by
    have h := exp_le_exp.2 (show 17 / 2 * Lambda13 (P.N : ℝ) ≤ log (y₁ : ℝ) / 2 by linarith)
    linarith
  have hPpos : 0 < ((dyadicPrimes y₁).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hPlow'
  -- the threshold `s`
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = exp (-(3 / 5 * Lambda13 (P.N : ℝ)) / u₀) *
      ((dyadicPrimes y₁).card : ℝ) := ⟨_, rfl⟩
  have hspos : 0 < s := by rw [hs]; positivity
  have hθ : θls P.N = exp (-(3 / 5 * Lambda13 (P.N : ℝ))) := by
    unfold θls L13; congr 1; ring
  have hspow : s ^ u₀ = θls P.N * ((dyadicPrimes y₁).card : ℝ) ^ u₀ := by
    rw [hs, mul_pow, ← exp_nat_mul, hθ]
    congr 2
    field_simp
  have hsge : exp (211 / 25 * Lambda13 (P.N : ℝ)) / 6 ≤ s := by
    have hc : -(3 / 50 * Lambda13 (P.N : ℝ)) ≤ -(3 / 5 * Lambda13 (P.N : ℝ)) / u₀ := by
      rw [le_div_iff₀ hu0pos]
      nlinarith [mul_nonneg (sub_nonneg.2 hu10) (by linarith : (0 : ℝ) ≤ Lambda13 (P.N : ℝ))]
    calc exp (211 / 25 * Lambda13 (P.N : ℝ)) / 6
        = exp (-(3 / 50 * Lambda13 (P.N : ℝ))) *
            (exp (17 / 2 * Lambda13 (P.N : ℝ)) / 6) := by
          rw [← mul_div_assoc, ← exp_add]; congr 2; ring
      _ ≤ exp (-(3 / 5 * Lambda13 (P.N : ℝ)) / u₀) * ((dyadicPrimes y₁).card : ℝ) :=
          mul_le_mul (exp_le_exp.2 hc) hPlow' (by positivity) (exp_pos _).le
      _ = s := hs.symm
  -- `u₀ · ω(m_AP) ≤ s / 2`
  have hb0 : (0 : ℝ) ≤ (omega mAP : ℝ) := Nat.cast_nonneg _
  have hub : (u₀ : ℝ) * (omega mAP : ℝ) ≤ s / 2 := by
    have h1 : (u₀ : ℝ) * (omega mAP : ℝ) ≤ log (P.N : ℝ) * (2 * log (P.N : ℝ)) :=
      mul_le_mul hulog hω hb0 (by linarith)
    have h2 : (log (P.N : ℝ)) ^ 2 ≤ exp (Lambda13 (P.N : ℝ)) := by
      calc (log (P.N : ℝ)) ^ 2 ≤ (exp (Lambda13 (P.N : ℝ) / 2)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hlogNle 2
        _ = exp (Lambda13 (P.N : ℝ)) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    have h3 : 24 * exp (Lambda13 (P.N : ℝ)) ≤ exp (211 / 25 * Lambda13 (P.N : ℝ)) := by
      have e : exp (211 / 25 * Lambda13 (P.N : ℝ)) =
          exp (Lambda13 (P.N : ℝ)) * exp (186 / 25 * Lambda13 (P.N : ℝ)) := by
        rw [← exp_add]; congr 1; ring
      rw [e]
      have := add_one_le_exp (186 / 25 * Lambda13 (P.N : ℝ))
      nlinarith [mul_le_mul_of_nonneg_left this (exp_pos (Lambda13 (P.N : ℝ))).le,
        mul_le_mul_of_nonneg_left hl (exp_pos (Lambda13 (P.N : ℝ))).le]
    nlinarith [h1, h2, h3, hsge]
  -- the primitive character
  have hX2 : χ ≠ 1 ∧ (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∉
      Xheavy P.N y₁ := by
    have hχ' := hχ
    simp only [X2, Finset.mem_filter] at hχ'
    obtain ⟨hall, hn1⟩ := hχ'
    have hne : χ ≠ 1 := by
      have h := hall
      simp only [Xall, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
    refine ⟨hne, fun h => hn1 ?_⟩
    simp only [X1, Finset.mem_filter]
    exact ⟨hall, h⟩
  have hr1 : χ.conductor ≠ 1 := fun h =>
    hX2.1 (DirichletCharacter.eq_one_iff_conductor_eq_one.2 h)
  have hr0 : χ.conductor ≠ 0 := DirichletCharacter.conductor_ne_zero χ
  have h2le : 2 ≤ χ.conductor := by omega
  have hrd : χ.conductor ∣ m' z₀ mAP := DirichletCharacter.conductor_dvd_level χ
  have hrmAP : χ.conductor ∣ mAP := hrd.trans (m'_dvd z₀ mAP)
  have hrle : χ.conductor ≤ QAP y₁ u₀ := (Nat.le_of_dvd hm hrmAP).trans hQ
  have hprim : χ.primitiveCharacter ∈ primChars χ.conductor :=
    mem_primChars.2 χ.primitiveCharacter_isPrimitive
  have htI : t ∈ Set.Icc (-TMel P.N) (TMel P.N) := Set.mem_Icc.2 (abs_le.1 ht)
  have ha : ‖Pchi y₁ χ.primitiveCharacter t‖ ≤ s := by
    by_cases hcase : χ.conductor ≤ ⌊(y₁ : ℝ) ^ ((3 : ℝ) / 5)⌋₊
    · -- not heavy
      have hnot := hX2.2
      rw [mem_Xheavy] at hnot
      have h0 : ¬ ∃ t ∈ Set.Icc (-TMel P.N) (TMel P.N),
          (log (P.N : ℝ)) ^ (-(20 : ℝ)) * ((dyadicPrimes y₁).card : ℝ) <
            ‖Pchi y₁ χ.primitiveCharacter t‖ :=
        fun h => hnot ⟨Finset.mem_Icc.2 ⟨h2le, hcase⟩, hprim, h⟩
      push Not at h0
      refine (h0 t htI).trans ?_
      rw [hs]
      refine mul_le_mul_of_nonneg_right ?_ hPpos.le
      rw [Real.rpow_def_of_pos (show (0 : ℝ) < log (P.N : ℝ) by linarith)]
      refine exp_le_exp.2 ?_
      rw [le_div_iff₀ hu0pos]
      linarith only [mul_le_mul_of_nonneg_left huU hll0, hΛ, hL.lam]
    · -- not in `F_bad`
      have hmem : χ.conductor ∈ Finset.Ioc ⌊(y₁ : ℝ) ^ ((3 : ℝ) / 5)⌋₊ (QAP y₁ u₀) :=
        Finset.mem_Ioc.2 ⟨by omega, hrle⟩
      have hnot : χ.conductor ∉ Fbad P.N y₁ u₀ := fun h => hFb _ h hrmAP
      rw [mem_Fbad] at hnot
      have h0 : ¬ ∃ χ' ∈ primChars χ.conductor, ∃ t ∈ Set.Icc (-TMel P.N) (TMel P.N),
          θls P.N * ((dyadicPrimes y₁).card : ℝ) ^ u₀ < ‖Pchi y₁ χ' t‖ ^ u₀ :=
        fun h => hnot ⟨hmem, h⟩
      push Not at h0
      have h1 := h0 _ hprim t htI
      rw [← hspow] at h1
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hspos.le hu0).1 h1
  have hQle : ‖Qpoly y₁ z₀ mAP χ t‖ ≤ s + (omega mAP : ℝ) :=
    (norm_Qpoly_le_Pchi y₁ z₀ mAP hm χ t).trans (by linarith)
  calc ‖Qpoly y₁ z₀ mAP χ t‖ ^ u₀ ≤ (s + (omega mAP : ℝ)) ^ u₀ :=
        pow_le_pow_left₀ (norm_nonneg _) hQle u₀
    _ ≤ 2 * s ^ u₀ := pow_add_le u₀ hspos hb0 hub
    _ = 2 * θls P.N * ((dyadicPrimes y₁).card : ℝ) ^ u₀ := by rw [hspow]; ring

