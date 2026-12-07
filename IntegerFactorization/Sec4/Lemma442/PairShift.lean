module

public import IntegerFactorization.Sec4.Lemma442.RootData

@[expose] public section

/-!
# Lemma 4.4(2), part 5: pair-shift windows and boxes.
-/

namespace IntegerFactorization

open Real

/-- `PolyCtx.boxRn` (Lemma 4.4(1)) shadows the root `boxRn` inside `PolyCtx.*` declarations. -/
local notation "boxRn₀" => IntegerFactorization.boxRn

/-! #### Window algebra for the pair shifts -/

/-- Window arithmetic for a general `m_AP = m`. -/
theorem ap_window_width_bounds {D ε Lm z0 R m : ℝ} (hD : 0 < D) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 100)
    (hLm : 0 ≤ Lm) (hz : |z0 - D| ≤ ε * D) (hm : 0 ≤ m) (hR0 : 0 ≤ R)
    (hR : m * R ≤ ε * D / 6) (hRL : D * Lm ≤ m * R) :
    (z0 - m * R) * Lm ≤ 2 * m * R ∧ 2 * m * R ≤ (z0 - m * R) * ε := by
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have hmR : 0 ≤ m * R := mul_nonneg hm hR0
  have hεD : ε * D ≤ D / 100 := by nlinarith [mul_le_mul_of_nonneg_right hε hD.le]
  constructor
  · have h1 : z0 * Lm ≤ (D + ε * D) * Lm := mul_le_mul_of_nonneg_right (by linarith) hLm
    have h2 : (D + ε * D) * Lm = (1 + ε) * (D * Lm) := by ring
    have h3 : (1 + ε) * (D * Lm) ≤ (1 + ε) * (m * R) :=
      mul_le_mul_of_nonneg_left hRL (by linarith)
    have h4 : ε * (m * R) ≤ 1 / 100 * (m * R) := mul_le_mul_of_nonneg_right hε hmR
    nlinarith [mul_nonneg hmR hLm]
  · have h4 : D / 2 ≤ z0 - m * R := by linarith
    have h5 : D / 2 * ε ≤ (z0 - m * R) * ε := mul_le_mul_of_nonneg_right h4 hε0
    nlinarith

/-- Upper window bound for the pair shift: `3|det|·R ≤ ε M aᵈ / 6`. -/
theorem pairSh_window_upper_numeric {a A K W0 W M e ε det R : ℝ} (ha : 0 < a) (hA : 0 ≤ A)
    (hK : 0 < K)
    (_hdet0 : 0 ≤ det) (hdet : 3 * det ≤ 2 * a * K) (hR : R ≤ 3 / 2 * W0 * A) (hR0 : 0 ≤ R)
    (_hW0 : 0 ≤ W0) (hKW : K * W0 ≤ W * e) (hWM : W ≤ M) (he0 : 0 ≤ e) (hM : 0 ≤ M)
    (he : 18 * e ≤ ε) : 3 * det * R ≤ ε * (M * (a * A)) / 6 := by
  have haA : 0 ≤ a * A := mul_nonneg ha.le hA
  have h1 : 3 * det * R ≤ (2 * a * K) * (3 / 2 * W0 * A) :=
    mul_le_mul hdet hR hR0 (by have := mul_pos ha hK; linarith)
  have h2 : (2 * a * K) * (3 / 2 * W0 * A) = 3 * (a * A) * (K * W0) := by ring
  have h3 : 3 * (a * A) * (K * W0) ≤ 3 * (a * A) * (W * e) :=
    mul_le_mul_of_nonneg_left hKW (by linarith)
  have h4 : 3 * (a * A) * (W * e) ≤ 3 * (a * A) * (M * e) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWM he0) (by linarith)
  have h5 := mul_le_mul_of_nonneg_left he (mul_nonneg haA hM)
  nlinarith

/-- Lower window bound for the pair shift: `M aᵈ L ≤ m R_min`. -/
theorem pairSh_window_lower_numeric {a A a₂ K W0 W M e T Mb E Lm m Rmin : ℝ}
    (ha : 0 < a) (hA : 0 ≤ A) (hK : 0 < K) (hT : 0 < T) (hMb : 0 < Mb) (_hE : 0 ≤ E)
    (hLm : 0 ≤ Lm) (he : 0 ≤ e) (hW : 0 ≤ W) (_hW0 : 0 ≤ W0) (_hm : 0 ≤ m) (hR : 0 ≤ Rmin)
    (_hM : 0 ≤ M)
    (hdet : 15 * a * a₂ ≤ 64 * Mb * m) (ha₂ : 3 * K ≤ 4 * a₂)
    (hRm : e * W0 * A ≤ 2 * Rmin) (hWe : W * e ≤ 2 * T * K * W0)
    (hMW : M ≤ 36 * E * W) (hkey : 820 * Mb * T * E * Lm ≤ e * e) :
    M * (a * A) * Lm ≤ m * Rmin := by
  have haA : 0 ≤ a * A := mul_nonneg ha.le hA
  have hP : 0 ≤ a * A * Lm := mul_nonneg haA hLm
  -- S2
  have s1 : M * (a * A) * Lm ≤ 36 * E * W * (a * A) * Lm := by
    have := mul_le_mul_of_nonneg_right hMW haA
    exact mul_le_mul_of_nonneg_right (by linarith) hLm
  have s2 : 820 * Mb * T * (M * (a * A) * Lm) ≤ 36 * (a * A) * W * (e * e) := by
    have h := mul_le_mul_of_nonneg_left s1 (by have := mul_pos hMb hT; nlinarith : 0 ≤ 820 * Mb * T)
    have h' := mul_le_mul_of_nonneg_left hkey (mul_nonneg haA hW)
    nlinarith
  -- S3
  have t1 : 45 / 256 * (a * K) ≤ Mb * m := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.2 ha₂)]
  have t2 : T * (45 / 256 * (a * K)) * Rmin ≤ T * (Mb * m) * Rmin :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t1 hT.le) hR
  have t3 : T * (45 / 256 * (a * K)) * (e * W0 * A / 2) ≤ T * (45 / 256 * (a * K)) * Rmin :=
    mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg hT.le (mul_nonneg (by norm_num) (mul_pos ha hK).le))
  have t4 : T * (45 / 256 * (a * K)) * (e * W0 * A / 2) =
      45 / 512 * (a * A) * e * (T * K * W0) := by ring
  have t5 : 45 / 512 * (a * A) * e * (W * e / 2) ≤ 45 / 512 * (a * A) * e * (T * K * W0) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg (by norm_num) haA) he)
  have s3 : 36 * (a * A) * W * (e * e) ≤ 820 * Mb * T * (m * Rmin) := by
    have hPWee : 0 ≤ (a * A) * W * (e * e) := mul_nonneg (mul_nonneg haA hW) (mul_nonneg he he)
    nlinarith
  have hpos : 0 < 820 * Mb * T := by have := mul_pos hMb hT; nlinarith
  exact le_of_mul_le_mul_left (s2.trans s3) hpos


/-! #### The tuned smoothness parameter at a root: `S_bad`, size of `y`, `Q_AP` -/

/-- `m ≤ Q_AP(y, u)` from a logarithmic bound. -/
theorem le_QAP_of_log_le {y u m : ℕ} (hm : 0 < m) (hy0 : (0 : ℝ) < y)
    (h : log (m : ℝ) ≤ (u : ℝ) * log (y : ℝ) * (1 / 2) + log (y : ℝ) * (-(1 : ℝ) / 16)) :
    m ≤ QAP y u := by
  unfold QAP x1
  apply Nat.le_floor
  have hA : ((y ^ u : ℕ) : ℝ) = (y : ℝ) ^ u := by push_cast; ring
  rw [hA, rpow_def_of_pos (pow_pos hy0 u), rpow_def_of_pos hy0, ← exp_add, log_pow]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  calc (m : ℝ) = exp (log (m : ℝ)) := (exp_log hmpos).symm
    _ ≤ _ := exp_le_exp.2 h

/-- An element of `F_bad(y, u)` for tuned `(y, u)` lies in `S_bad`. -/
theorem Params.tuned_Fbad_Sbad {P : Params} {X : ℚ} {k : ℕ} (hk : 2 ≤ k)
    (hadm : P.Admissible (P.tuned X k).2 (P.tuned X k).1) (hy : (P.tuned X k).2 ≠ 0)
    {f : ℕ} (hf : f ∈ Fbad P.N (P.tuned X k).2 (P.tuned X k).1) : f ∈ P.Sbad := by
  classical
  unfold Params.tuned at hadm hy hf
  split_ifs at hadm hy hf with hc
  · obtain ⟨-, -, -, hkJ, -, -, h0, hLg⟩ := hc
    try dsimp only at hadm hf
    have hu := hadm.2.2.2.1
    unfold Params.Sbad
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_range, Finset.mem_filter]
    refine ⟨k, ⟨hk, hkJ⟩, (P.ℓstar X k).toNat, by omega, (P.u0raw X k).toNat,
      ⟨by omega, hadm⟩, hf⟩
  all_goals (first | exact absurd rfl hy | skip)

/-- Size of the tuned `y` at a root: `0.18 Λ_{2/3} ≤ ln y` and `y < q₀`. -/
theorem PolyCtx.root_y_bounds (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w : ℤ × ℤ} (hw : w ∈ C.P.Rq0 C.g₀ C.g₁ q₀) :
    0.18 * Lambda23 (C.P.N : ℝ) ≤ log ((C.tuned0 w).2 : ℝ) ∧ (C.tuned0 w).2 < q₀ := by
  obtain ⟨hB, -, hq1, hq2⟩ := Params.Rq0_facts hq hw
  have hT := Params.root_case hP hL hq1 hq2 hB
  obtain ⟨hBq, hlq1, hlq2⟩ := Params.top_range hP hL hq1 hq2
  have h3 := hT.2.2.1
  have h4 := hT.2.2.2.1
  obtain ⟨hY0, hY1, hY2⟩ := Params.Y_log hP hL (j := 2)
    (by have := Params.four_le_J hP hL; omega)
  obtain ⟨hQna, hQnb⟩ := abs_le.1 (Params.ℓQ_near hP hL)
  obtain ⟨hQ160, hQ1, hQ2⟩ := Params.Q0_facts hP hL
  obtain ⟨hm8, -, -, -⟩ := Params.m_facts hP hL
  have hp : (3 / 4 : ℝ) ^ 2 = 9 / 16 := by norm_num
  rw [hp] at hY1 hY2
  have hlogy : (1 - (1 : ℝ) / 1000) * log ((C.P.Y 2 : ℕ) : ℝ) ≤ log ((C.tuned0 w).2 : ℝ) := by
    have h := log_le_log (rpow_pos_of_pos hY0 _) h3
    rw [log_rpow hY0] at h
    exact h
  constructor
  · linarith
  · have hy0 : (0 : ℝ) < ((C.P.Y 2 : ℕ) : ℝ) := hY0
    have hq0 : (0 : ℝ) < q₀ := by
      have : (0 : ℝ) < C.P.B := by
        obtain ⟨-, -, hB0⟩ := Params.B_log hP hL; exact hB0
      have h2 : (C.P.B : ℝ) < q₀ := by exact_mod_cast hBq
      linarith
    have hlt : log ((C.P.Y 2 : ℕ) : ℝ) < log (q₀ : ℝ) := by linarith
    have := (log_lt_log_iff hy0 hq0).1 hlt
    have h5 : C.P.Y 2 < q₀ := by exact_mod_cast this
    exact lt_of_le_of_lt h4 h5


/-! #### `exists_pairSh_boxGeom_APAsympHyp` -/

/-- `u ln y ≥ 2Λ_{2/3} − 3` at a root. -/
theorem PolyCtx.root_u_logy (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w : ℤ × ℤ} (hw : w ∈ C.P.Rq0 C.g₀ C.g₁ q₀) :
    2 * Lambda23 (C.P.N : ℝ) - 3 ≤ ((C.tuned0 w).1 : ℝ) * log ((C.tuned0 w).2 : ℝ) := by
  obtain ⟨hadm, hD, -, -, -⟩ := C.root_point hP hL hq hw
  have hhalf := C.root_half hP hL hq hw
  obtain ⟨hM1, hM2, hM0⟩ := Params.M_log hP hL
  obtain ⟨h1, h2⟩ := abs_le.1 hhalf
  obtain ⟨-, -, h750, -, -, -⟩ := Params.root_geom hP hL hq hw
  have hκ : 0 ≤ κ0 := div_nonneg (log_nonneg (by norm_num)) (by norm_num)
  have ha1 : (1 : ℝ) ≤ w.1 := by
    have : (1 : ℤ) ≤ w.1 := by omega
    exact_mod_cast this
  have hpow : 1 ≤ (w.1 : ℝ) ^ C.P.d := one_le_pow₀ ha1
  have hMpos : (0 : ℝ) < C.P.M := by linarith
  have hlogM : log (C.P.M : ℝ) ≤ log ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d) :=
    log_le_log hMpos (by nlinarith)
  have hu0 : 0 ≤ ((C.tuned0 w).1 : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg hu0 hκ]

/-- Lemma 3.5(4)(a) hypotheses at a root for a general modulus `m`. -/
theorem PolyCtx.apAsympHyp_root (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w : ℤ × ℤ} (hw : w ∈ C.P.Rq0 C.g₀ C.g₁ q₀)
    {z0 R m : ℕ}
    (hz : |(z0 : ℝ) - (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d| ≤
      exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d))
    (hm : 0 < m) (hmN : m ≤ C.P.N)
    (hgcd : (Nat.gcd z0 m : ℝ) ≤ ((C.tuned0 w).2 : ℝ) ^ ((3 : ℝ) / 10))
    (hQ : m ≤ QAP (C.tuned0 w).2 (C.tuned0 w).1)
    (hF : ∀ f ∈ Fbad C.P.N (C.tuned0 w).2 (C.tuned0 w).1, ¬ f ∣ m)
    (hRu : (m : ℝ) * R ≤ exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d) / 6)
    (hRl : (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d * L13 C.P.N (-1 / 5) ≤ m * R) :
    APAsympHyp C.P (C.tuned0 w).2 (C.tuned0 w).1 z0 R m := by
  obtain ⟨hadm, hD, -, -, -⟩ := C.root_point hP hL hq hw
  have hε : exp (-29 * C.P.llN ^ 2) ≤ 1 / 100 :=
    le_trans (exp_neg_mul_sq_le_inv_10000 (by norm_num) hL.loglog) (by norm_num)
  have hLm0 : 0 ≤ L13 C.P.N (-1 / 5) := (exp_pos _).le
  obtain ⟨h1, h2⟩ := ap_window_width_bounds (Lm := L13 C.P.N (-1 / 5)) hD (exp_pos _).le hε hLm0 hz
    (Nat.cast_nonneg m) (Nat.cast_nonneg R) hRu hRl
  unfold APAsympHyp APHyp
  refine ⟨⟨hadm, omega_le_two_log hm hmN, hgcd, C.ap_pt hP hL hq hw hz⟩, hQ, hF, ?_, ?_⟩
  · unfold APAsymp.X0 APAsymp.H
    linarith [h1]
  · unfold APAsymp.X0 APAsymp.H
    linarith [h2]

/-- Shared arithmetic of the pair modulus `m = q₀ · 3t`: `gcd(z₀, m) ≤ 3t` if `q₀ ∤ z₀`. -/
theorem gcd_le_cofactor_of_not_dvd {q t z0 m : ℕ} (hqp : q.Prime) (hMt : m = q * (3 * t))
    (ht : 0 < t)
    (hnot : ¬ q ∣ z0) : Nat.gcd z0 m ≤ 3 * t := by
  have hcop : Nat.Coprime (Nat.gcd z0 m) q := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 fun h => hnot ?_)
    exact h.trans (Nat.gcd_dvd_left _ _)
  have hdv : Nat.gcd z0 m ∣ 3 * t := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rw [← hMt]; exact Nat.gcd_dvd_right _ _
  exact Nat.le_of_dvd (by omega) hdv

/-- `exists_pairSh_boxGeom_APAsympHyp`, case `q₀ ∤ f_c(a₁)`: the `APAsympHyp` clause. -/
theorem PolyCtx.far_clause (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w₁ w₂ : ℤ × ℤ}
    (hw₁ : w₁ ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (hw₂ : w₂ ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (hne : w₁ ≠ w₂)
    {z0 R : ℕ}
    (hnot : ¬ q₀ ∣ z0)
    (hz : |(z0 : ℝ) - (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d| ≤
      exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d))
    (hRu : (pairM w₁ w₂ : ℝ) * R ≤
      exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d) / 6)
    (hRl : (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d * L13 C.P.N (-1 / 5) ≤ pairM w₁ w₂ * R) :
    APAsympHyp C.P (C.tuned0 w₁).2 (C.tuned0 w₁).1 z0 R (pairM w₁ w₂) := by
  classical
  obtain ⟨t, ht0, hMt, ht3, hMle, hMexp⟩ := C.pair_t hP hL hq hw₁ hw₂ hne
  obtain ⟨hadm, hD, -, -, -⟩ := C.root_point hP hL hq hw₁
  have hadm' := hadm
  obtain ⟨hBy, hyQ, -, -, -, -⟩ := hadm'
  have hly := APAsymp.logy_ge hP hL hBy
  obtain ⟨hyexp, hy2, hu10, hulog⟩ := Params.Admissible.facts hP hL hadm
  have hl := hL.lam
  obtain ⟨hm8, -, -, -⟩ := Params.m_facts hP hL
  obtain ⟨hB, -, hq1, hq2⟩ := Params.Rq0_facts hq hw₁
  obtain ⟨hBq, hlq1, hlq2⟩ := Params.top_range hP hL hq1 hq2
  have hy0 : (0 : ℝ) < ((C.tuned0 w₁).2 : ℝ) := by
    have : (0 : ℝ) < (2 : ℝ) ^ 100 := by positivity
    linarith
  have hu1 : 1 ≤ (C.tuned0 w₁).1 := by
    have : (1 : ℝ) ≤ ((C.tuned0 w₁).1 : ℝ) := by linarith
    exact_mod_cast this
  have hyS : ∀ s : ℝ, 0 ≤ s → exp (17 * Lambda13 (C.P.N : ℝ) * s) ≤
      ((C.tuned0 w₁).2 : ℝ) ^ s := by
    intro s hs
    rw [rpow_def_of_pos hy0]
    exact exp_le_exp.2 (by linarith only [mul_le_mul_of_nonneg_right hly hs])
  have hqp : q₀.Prime := ((Finset.mem_filter.1 ((Finset.mem_filter.1 hq).1)).2).1
  have hm0 : 0 < pairM w₁ w₂ := by
    rw [hMt]; exact Nat.mul_pos hqp.pos (by omega)
  have hmN : pairM w₁ w₂ ≤ C.P.N := by
    have hNpos : (0 : ℝ) < C.P.N := by
      have := hP.four_le_N
      have : (0 : ℕ) < C.P.N := by omega
      exact_mod_cast this
    have hscale := hL.scales.1
    have hU := hL.U
    have h1 : (pairM w₁ w₂ : ℝ) ≤ (C.P.N : ℝ) := by
      calc (pairM w₁ w₂ : ℝ) ≤ exp (Lambda23 (C.P.N : ℝ) / 2) := hMexp
        _ ≤ exp (log (C.P.N : ℝ)) := exp_le_exp.2 (by
          have := mul_nonneg (sub_nonneg.2 hU) (show (0 : ℝ) ≤ Lambda23 (C.P.N : ℝ) by linarith)
          linarith only [this, hscale, hm8, hU])
        _ = C.P.N := exp_log hNpos
    exact_mod_cast h1
  have h3t : (3 * t : ℝ) ≤ exp (4 * Lambda13 (C.P.N : ℝ) + 4) := ht3
  have hgcd : (Nat.gcd z0 (pairM w₁ w₂) : ℝ) ≤ ((C.tuned0 w₁).2 : ℝ) ^ ((3 : ℝ) / 10) := by
    have hle := gcd_le_cofactor_of_not_dvd hqp hMt ht0 hnot
    have h1 : (Nat.gcd z0 (pairM w₁ w₂) : ℝ) ≤ 3 * t := by exact_mod_cast hle
    exact h1.trans (h3t.trans ((exp_le_exp.2 (by linarith)).trans (hyS _ (by norm_num))))
  have hmpos : (0 : ℝ) < pairM w₁ w₂ := by exact_mod_cast hm0
  have hQ : pairM w₁ w₂ ≤ QAP (C.tuned0 w₁).2 (C.tuned0 w₁).1 := by
    refine le_QAP_of_log_le hm0 hy0 ?_
    have hlogm : log (pairM w₁ w₂ : ℝ) ≤ Lambda23 (C.P.N : ℝ) / 2 :=
      (log_le_iff_le_exp hmpos).2 hMexp
    have hul := C.root_u_logy hP hL hq hw₁
    have hyQ' : (((C.tuned0 w₁).2 : ℕ) : ℝ) ≤ C.P.Q0 := by exact_mod_cast hyQ
    have hly' : log ((C.tuned0 w₁).2 : ℝ) ≤ log (C.P.Q0 : ℝ) := log_le_log hy0 hyQ'
    obtain ⟨hQ160, hQ1, hQ2⟩ := Params.Q0_facts hP hL
    linarith only [hlogm, hul, hly', hQ2, hm8]
  have hF : ∀ f ∈ Fbad C.P.N (C.tuned0 w₁).2 (C.tuned0 w₁).1, ¬ f ∣ pairM w₁ w₂ := by
    intro f hf hdvf
    have hy : (C.tuned0 w₁).2 ≠ 0 := by
      intro h; rw [h] at hy0; norm_num at hy0
    have hfS := Params.tuned_Fbad_Sbad (X := ((C.P.M : ℚ) * (w₁.1 : ℚ) ^ C.d)) (k := 2)
      le_rfl hadm hy hf
    have hQexc : q₀ ∉ C.P.Qexc := ((Finset.mem_filter.1 hq).2).2.1
    have hqf : ¬ q₀ ∣ f := fun hd => hQexc (Finset.mem_filter.2
      ⟨Finset.mem_Ioc.2 ⟨hBq, hq2⟩, hqp, Or.inr ⟨f, hfS, hd⟩⟩)
    have hcop : Nat.Coprime f q₀ := ((Nat.Prime.coprime_iff_not_dvd hqp).2 hqf).symm
    have hf3 : f ∣ 3 * t := by
      refine hcop.dvd_of_dvd_mul_left ?_
      rw [← hMt]; exact hdvf
    have hfle : f ≤ 3 * t := Nat.le_of_dvd (by omega) hf3
    have h1 := (Finset.mem_filter.1 hf).1
    rw [Finset.mem_Ioc] at h1
    have h2 : ((3 * t : ℕ) : ℝ) ≤ ((C.tuned0 w₁).2 : ℝ) ^ ((3 : ℝ) / 5) := by
      push_cast
      exact h3t.trans ((exp_le_exp.2 (by linarith)).trans (hyS _ (by norm_num)))
    have h3 : 3 * t ≤ ⌊((C.tuned0 w₁).2 : ℝ) ^ ((3 : ℝ) / 5)⌋₊ := Nat.le_floor h2
    omega
  exact C.apAsympHyp_root hP hL hq hw₁ hz hm0 hmN hgcd hQ hF hRu hRl


/-! #### Box and windows for the pair shift -/

/-- Adjacent-bin window: `3·1.01·D ≤ Y₃ R`. -/
theorem adjBins_window_numeric {a A K W0 W M e T E Y3 R : ℝ} (ha : 0 < a) (hA : 0 < A) (hK : 0 < K)
    (hT : 0 < T) (_hE : 0 ≤ E) (hW : 0 ≤ W) (_hW0 : 0 ≤ W0) (he : 0 ≤ e) (hY3 : 0 ≤ Y3)
    (_hM : 0 ≤ M) (hRm : e * W0 * A ≤ 2 * R) (hWe : W * e ≤ 2 * T * K * W0)
    (hMW : M ≤ 36 * E * W) (hkey : 437 * E * a * T * K ≤ Y3 * (e * e)) :
    3 * (101 / 100 * (M * (a * A))) ≤ Y3 * R := by
  have haA : 0 ≤ a * A := mul_nonneg ha.le hA.le
  have hTK : 0 < 2 * T * K := by have := mul_pos hT hK; linarith
  have s1 : 3 * (101 / 100 * (M * (a * A))) ≤ 3 * (101 / 100 * (36 * E * W * (a * A))) := by
    have := mul_le_mul_of_nonneg_right hMW haA
    linarith
  have s2 : (2 * T * K) * (3 * (101 / 100 * (36 * E * W * (a * A)))) =
      218.16 * (E * a * T * K) * (W * A) := by ring
  have hWA : 0 ≤ W * A := mul_nonneg hW hA.le
  have s3 : 218.16 * (E * a * T * K) * (W * A) ≤ 218.16 * (Y3 * (e * e) / 437) * (W * A) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hWA
    linarith
  have s4 : 218.16 * (Y3 * (e * e) / 437) * (W * A) ≤ 1 / 2 * (Y3 * (e * e) * (W * A)) := by
    have : 0 ≤ Y3 * (e * e) * (W * A) :=
      mul_nonneg (mul_nonneg hY3 (mul_nonneg he he)) hWA
    nlinarith
  have t1 : (2 * T * K) * (Y3 * (e * W0 * A / 2)) ≤ (2 * T * K) * (Y3 * R) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hY3) hTK.le
  have t2 : (2 * T * K) * (Y3 * (e * W0 * A / 2)) = Y3 * e * A * (T * K * W0) := by ring
  have t3 : Y3 * e * A * (W * e / 2) ≤ Y3 * e * A * (T * K * W0) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg hY3 he) hA.le)
  have hfin : (2 * T * K) * (3 * (101 / 100 * (M * (a * A)))) ≤ (2 * T * K) * (Y3 * R) := by
    have u1 := mul_le_mul_of_nonneg_left s1 hTK.le
    nlinarith
  exact le_of_mul_le_mul_left hfin hTK


/-- Box geometry and window bounds for the pair shift `pairSh w₁ w₂ (d−1)`: `BoxGeom`; the upper
bound `m R ≤ ε M a₁ᵈ/6` on `[R_min,R_n]`; the lower bound `M a₁ᵈ L_N(1/3,−1/5) ≤ m R` for
non-adjacent bins; and `3·1.01 M a₁ᵈ ≤ (y/2)³ R` (used for adjacent bins). -/
theorem PolyCtx.pair_window (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w₁ w₂ : ℤ × ℤ}
    (hw₁ : w₁ ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (hw₂ : w₂ ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (hne : w₁ ≠ w₂) :
    ∃ W₀ Δ Rmin : ℕ, C.BoxGeom (C.P.d - 1) w₁.1 (-w₁.2) W₀ Rmin Δ (C.pairSh w₁ w₂ (C.P.d - 1)) ∧
      (∀ R : ℕ, R ≤ boxRn₀ (C.P.d - 1) w₁.1 (-w₁.2) W₀ →
        (pairM w₁ w₂ : ℝ) * R ≤
          exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d) / 6) ∧
      (¬ AdjBins (C.P.slopeBin w₁) (C.P.slopeBin w₂) →
        ∀ R : ℕ, Rmin ≤ R →
          (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d * L13 C.P.N (-1 / 5) ≤ pairM w₁ w₂ * R) ∧
      (∀ R : ℕ, Rmin ≤ R →
        3 * (101 / 100 * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d)) ≤
          (((C.tuned0 w₁).2 : ℝ) / 2) ^ 3 * R) := by
  classical
  obtain ⟨hb1, h31, h7501, hg1, hae1, -⟩ := Params.root_geom hP hL hq hw₁
  obtain ⟨hb2, h32, h7502, hg2, hae2, -⟩ := Params.root_geom hP hL hq hw₂
  obtain ⟨hab1, -⟩ := Params.root_fst_upper_bounds hP hL hq hw₁
  obtain ⟨hab2, -⟩ := Params.root_fst_upper_bounds hP hL hq hw₂
  obtain ⟨t, ht0, hMt, ht3, hMle, hMexp⟩ := C.pair_t hP hL hq hw₁ hw₂ hne
  obtain ⟨hm8, e2, e1, hmU⟩ := Params.m_facts hP hL
  have hl := hL.lam
  have hll := hL.loglog
  have hlll := hL.lamloglog
  have hU := hL.U
  obtain ⟨hMb0, hMb⟩ := Params.Mbins_le hP hL
  have hMW := Params.M_le_W hP hL
  obtain ⟨hy18, -⟩ := C.root_y_bounds hP hL hq hw₁
  obtain ⟨hM1, hM2, hM0⟩ := Params.M_log hP hL
  obtain ⟨hd1, hd2⟩ := Params.d_near hP hL
  have hWM : (C.P.W : ℝ) ≤ C.P.M := by
    have : C.P.W ≤ C.P.M := by unfold Params.W; exact Nat.div_le_self _ _
    exact_mod_cast this
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = w₂.1.natAbs + w₂.2.natAbs := ⟨_, rfl⟩
  have hb1p : (0 : ℝ) < w₁.2 := by exact_mod_cast hb1
  have hb2p : (0 : ℝ) < w₂.2 := by exact_mod_cast hb2
  have h31r : (3 : ℝ) * w₁.2 ≤ w₁.1 := by exact_mod_cast h31
  have h32r : (3 : ℝ) * w₂.2 ≤ w₂.1 := by exact_mod_cast h32
  have ha1p : (0 : ℝ) < w₁.1 := by linarith only [h31r, hb1p]
  have ha2p : (0 : ℝ) < w₂.1 := by linarith only [h32r, hb2p]
  have h7502r : (750 : ℝ) ≤ w₂.1 := by exact_mod_cast h7502
  have hKr : (K : ℝ) = (w₂.1 : ℝ) + w₂.2 := by
    rw [hKdef, Nat.cast_add, natAbs_cast_eq_abs, natAbs_cast_eq_abs, abs_of_pos ha2p,
        abs_of_pos hb2p]
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ K := by rw [hKr]; linarith only [h7502r, hb2p]
    exact_mod_cast this
  have hKpos : (0 : ℝ) < K := by rw [hKr]; linarith only [ha2p, hb2p]
  have hK34 : 3 * (K : ℝ) ≤ 4 * w₂.1 := by rw [hKr]; linarith only [h32r]
  have hKa : (w₂.1 : ℝ) ≤ K := by rw [hKr]; linarith only [hb2p]
  have hexp4 : (4 : ℝ) ≤ exp (Lambda23 (C.P.N : ℝ) / 4) := by
    have := add_one_le_exp (Lambda23 (C.P.N : ℝ) / 4); linarith only [this, hm8]
  have hKe : (K : ℝ) ≤ exp (Lambda23 (C.P.N : ℝ) / 2) := by
    have : exp (Lambda23 (C.P.N : ℝ) / 2) =
        exp (Lambda23 (C.P.N : ℝ) / 4) * exp (Lambda23 (C.P.N : ℝ) / 4) := by
      rw [← exp_add]; congr 1; ring
    rw [this]
    linarith only [mul_le_mul_of_nonneg_left hexp4 (exp_pos (Lambda23 (C.P.N : ℝ) / 4)).le,
      hK34, hae2, exp_pos (Lambda23 (C.P.N : ℝ) / 4)]
  have hd2' : 2 ≤ C.P.d := by
    have hdd := hd1
    have : (2 : ℝ) ≤ C.P.d := by linarith only [hdd, hU]
    exact_mod_cast this
  obtain ⟨W₀, Rmin, hbox, hKW, hWe, ⟨hT1, hTle⟩, hRm, hRn⟩ :=
    C.boxPar_exists hP hL hb1 h31 hg1 h7501
    hae1 (C.P.d - 1) K (by omega) (Nat.sub_le _ _) hK1 hKe (C.pairSh w₁ w₂ (C.P.d - 1))
    (fun W₀ v hv => by rw [hKdef]; exact C.pairSh_linf w₁ w₂ _ W₀ v hv)
  have hRmin1 : 1 ≤ Rmin := hbox.2.2.2.2.2.1
  have hε0 := exp_pos (-29 * C.P.llN ^ 2)
  have he0 := exp_pos (-32 * C.P.llN ^ 2)
  have he18 : 18 * exp (-32 * C.P.llN ^ 2) ≤ exp (-29 * C.P.llN ^ 2) := by
    have h32 : exp (-32 * C.P.llN ^ 2) = exp (-29 * C.P.llN ^ 2) * exp (-3 * C.P.llN ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have h3s : exp (-3 * C.P.llN ^ 2) ≤ 1 / 10000 := exp_neg_mul_sq_le_inv_10000 (by norm_num) hll
    rw [h32]
    linarith only [mul_le_mul_of_nonneg_left h3s hε0.le, hε0]
  have hMpos : (0 : ℝ) < C.P.M := by linarith only [hM0]
  have hA1 : (1 : ℝ) ≤ (w₁.1 : ℝ) ^ (C.P.d - 1) := by
    have : (1 : ℝ) ≤ w₁.1 := by exact_mod_cast (by omega : (1 : ℤ) ≤ w₁.1)
    exact one_le_pow₀ this
  have hpow : (w₁.1 : ℝ) ^ C.P.d = w₁.1 * (w₁.1 : ℝ) ^ (C.P.d - 1) := by
    have hd : C.P.d = C.P.d - 1 + 1 := by omega
    conv_lhs => rw [hd]
    exact pow_succ' _ _
  have hpair_le : (pairM w₁ w₂ : ℝ) ≤ 2 * w₁.1 * K := by
    linarith only [hMle, mul_le_mul_of_nonneg_left hKa ha1p.le, mul_pos ha1p hKpos]
  have hT0 : (0 : ℝ) < ((C.P.d : ℝ) + 1) * C.P.Λ0 := by linarith only [hT1]
  have hlll' : 10 ^ 5 * (C.P.llN + 1) ^ 2 ≤ Lambda13 (C.P.N : ℝ) := hlll
  have hll' : 105 ≤ C.P.llN := hll
  have hl9 : (10 : ℝ) ^ 9 ≤ Lambda13 (C.P.N : ℝ) := by
    have : (10 : ℝ) ^ 4 ≤ (C.P.llN + 1) ^ 2 := by nlinarith only [hll']
    linarith only [hlll', this]
  have hℓ1 : C.P.llN ^ 2 ≤ (C.P.llN + 1) ^ 2 := by nlinarith only [hll']
  have hl3m : 10 ^ 6 * Lambda13 (C.P.N : ℝ) ≤ Lambda23 (C.P.N : ℝ) := by
    rw [e2]
    linarith only [mul_nonneg (sub_nonneg.2 hU)
      (by linarith only [hl] : (0 : ℝ) ≤ Lambda13 (C.P.N : ℝ))]
  have hee : exp (-32 * C.P.llN ^ 2) * exp (-32 * C.P.llN ^ 2) = exp (-64 * C.P.llN ^ 2) := by
    rw [← exp_add]; congr 1; ring
  refine ⟨W₀, K * W₀, Rmin, hbox, ?_, ?_, ?_⟩
  · -- upper bound
    intro R hR2
    have hRR : (R : ℝ) ≤ 3 / 2 * W₀ * (w₁.1 : ℝ) ^ (C.P.d - 1) := hRn R hR2
    have hup := pairSh_window_upper_numeric (a := (w₁.1 : ℝ)) (A := (w₁.1 : ℝ) ^ (C.P.d - 1)) (K :=
        (K : ℝ))
      (W0 := (W₀ : ℝ)) (W := (C.P.W : ℝ)) (M := (C.P.M : ℝ)) (e := exp (-32 * C.P.llN ^ 2))
      (ε := exp (-29 * C.P.llN ^ 2)) (det := (pairM w₁ w₂ : ℝ) / 3) (R := (R : ℝ)) ha1p
      (by linarith only [hA1]) hKpos (by positivity) (by linarith only [hpair_le]) hRR
      (Nat.cast_nonneg R)
      (Nat.cast_nonneg W₀) hKW hWM he0.le hMpos.le he18
    rw [hpow]
    linarith only [hup]
  · -- lower bound (non-adjacent bins)
    intro hna R hR
    have hna' := hna
    unfold AdjBins Params.slopeBin at hna'
    have hr1 : 3 ≤ (w₁.1 : ℝ) / w₁.2 := (le_div_iff₀ hb1p).2 (by linarith only [h31r])
    have hr2 : 3 ≤ (w₂.1 : ℝ) / w₂.2 := (le_div_iff₀ hb2p).2 (by linarith only [h32r])
    have hbins := le_abs_det_of_not_adjBins hb1p hb2p hMb0 hr1 hr2 hna'
    rw [div_mul_cancel₀ _ hb1p.ne', div_mul_cancel₀ _ hb2p.ne'] at hbins
    have hM3 : (pairM w₁ w₂ : ℝ) = 3 * |(w₂.2 : ℝ) * w₁.1 - w₂.1 * w₁.2| := by
      unfold pairM
      rw [Nat.cast_mul, natAbs_cast_eq_abs]
      (try push_cast)
      (try ring)
    have hdet15 : 15 * (w₁.1 : ℝ) * w₂.1 ≤ 64 * (C.P.Mbins : ℝ) * pairM w₁ w₂ := by
      have h8 : (w₁.1 : ℝ) * w₂.1 ≤ 64 * ((w₁.2 : ℝ) * w₂.2) := by
        have := mul_le_mul hab1 hab2 ha2p.le (by linarith only [hb1p])
        linarith only [this]
      rw [hM3]
      linarith only [h8, hbins]
    have hkeyF : 820 * (C.P.Mbins : ℝ) * (((C.P.d : ℝ) + 1) * C.P.Λ0) *
        exp (30 * (C.P.llN + 1) ^ 2) * L13 C.P.N (-1 / 5) ≤
        exp (-32 * C.P.llN ^ 2) * exp (-32 * C.P.llN ^ 2) := by
      have hLm : L13 C.P.N (-1 / 5) = exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) := rfl
      have hLm0 := (exp_pos (-1 / 5 * Lambda13 (C.P.N : ℝ))).le
      have hE0 := (exp_pos (30 * (C.P.llN + 1) ^ 2)).le
      have h1 : (C.P.Mbins : ℝ) * (((C.P.d : ℝ) + 1) * C.P.Λ0) ≤
          exp (0.191 * Lambda13 (C.P.N : ℝ)) * (34 * exp (Lambda13 (C.P.N : ℝ) / 200)) :=
        mul_le_mul hMb hTle hT0.le (exp_pos _).le
      have h4 : (27880 : ℝ) ≤ exp 27879 := by linarith only [add_one_le_exp (27879 : ℝ)]
      have hA1 := exp_pos (0.191 * Lambda13 (C.P.N : ℝ))
      have hA2 := exp_pos (Lambda13 (C.P.N : ℝ) / 200)
      calc 820 * (C.P.Mbins : ℝ) * (((C.P.d : ℝ) + 1) * C.P.Λ0) *
            exp (30 * (C.P.llN + 1) ^ 2) * L13 C.P.N (-1 / 5)
          = 820 * ((C.P.Mbins : ℝ) * (((C.P.d : ℝ) + 1) * C.P.Λ0)) *
            exp (30 * (C.P.llN + 1) ^ 2) * L13 C.P.N (-1 / 5) := by ring
        _ ≤ 820 * (exp (0.191 * Lambda13 (C.P.N : ℝ)) * (34 * exp (Lambda13 (C.P.N : ℝ) / 200))) *
            exp (30 * (C.P.llN + 1) ^ 2) * L13 C.P.N (-1 / 5) := by
            rw [hLm]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (by norm_num)) hE0) hLm0
        _ = 27880 * exp (0.191 * Lambda13 (C.P.N : ℝ)) * exp (Lambda13 (C.P.N : ℝ) / 200) *
            exp (30 * (C.P.llN + 1) ^ 2) * exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) := by
            rw [hLm]; ring
        _ ≤ exp 27879 * exp (0.191 * Lambda13 (C.P.N : ℝ)) * exp (Lambda13 (C.P.N : ℝ) / 200) *
            exp (30 * (C.P.llN + 1) ^ 2) * exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h4 hA1.le) hA2.le) hE0) hLm0
        _ = exp (27879 + 0.191 * Lambda13 (C.P.N : ℝ) + Lambda13 (C.P.N : ℝ) / 200 +
              30 * (C.P.llN + 1) ^ 2 + -1 / 5 * Lambda13 (C.P.N : ℝ)) := by
            rw [exp_add, exp_add, exp_add, exp_add]
        _ ≤ exp (-32 * C.P.llN ^ 2) * exp (-32 * C.P.llN ^ 2) := by
            rw [hee]
            exact exp_le_exp.2 (by linarith only [hlll', hll', sq_nonneg C.P.llN])
    have hlow := pairSh_window_lower_numeric (a := (w₁.1 : ℝ)) (A := (w₁.1 : ℝ) ^ (C.P.d - 1))
      (a₂ := (w₂.1 : ℝ)) (K := (K : ℝ)) (W0 := (W₀ : ℝ)) (W := (C.P.W : ℝ))
      (M := (C.P.M : ℝ)) (e := exp (-32 * C.P.llN ^ 2))
      (T := ((C.P.d : ℝ) + 1) * C.P.Λ0) (Mb := (C.P.Mbins : ℝ))
      (E := exp (30 * (C.P.llN + 1) ^ 2)) (Lm := L13 C.P.N (-1 / 5)) (m := (pairM w₁ w₂ : ℝ))
      (Rmin := (Rmin : ℝ)) ha1p (by linarith only [hA1]) hKpos hT0 hMb0 (exp_pos _).le
      (exp_pos _).le
      he0.le (Nat.cast_nonneg _) (Nat.cast_nonneg W₀) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hMpos.le hdet15 hK34 hRm hWe hMW hkeyF
    have hR' : (Rmin : ℝ) ≤ R := by exact_mod_cast hR
    have hm0 : (0 : ℝ) ≤ pairM w₁ w₂ := Nat.cast_nonneg _
    rw [hpow]
    linarith only [hlow, mul_le_mul_of_nonneg_left hR' hm0]
  · -- adjacent bins
    intro R hR
    obtain ⟨hadm, hD, -, -, -⟩ := C.root_point hP hL hq hw₁
    obtain ⟨hyexp, hy2, hu10, hulog⟩ := Params.Admissible.facts hP hL hadm
    have hy0 : (0 : ℝ) < ((C.tuned0 w₁).2 : ℝ) := lt_of_lt_of_le (by positivity) hy2
    have hyh : (0 : ℝ) < ((C.tuned0 w₁).2 : ℝ) / 2 := half_pos hy0
    have e3 : (((C.tuned0 w₁).2 : ℝ) / 2) ^ 3 =
        exp (3 * log (((C.tuned0 w₁).2 : ℝ) / 2)) := by
      rw [show (3 : ℝ) * log (((C.tuned0 w₁).2 : ℝ) / 2) =
        ((3 : ℕ) : ℝ) * log (((C.tuned0 w₁).2 : ℝ) / 2) by norm_num, exp_nat_mul,
        exp_log hyh]
    have hlog2 : log (((C.tuned0 w₁).2 : ℝ) / 2) = log ((C.tuned0 w₁).2 : ℝ) - log 2 :=
      log_div hy0.ne' (by norm_num)
    have hY3 : exp (0.54 * Lambda23 (C.P.N : ℝ) - 3) ≤ (((C.tuned0 w₁).2 : ℝ) / 2) ^ 3 := by
      rw [e3]
      exact exp_le_exp.2 (by rw [hlog2]; linarith only [hy18, log_two_lt_d9])
    have hY3pos : 0 ≤ (((C.tuned0 w₁).2 : ℝ) / 2) ^ 3 := by positivity
    have hKb : (K : ℝ) ≤ 4 / 3 * exp (Lambda23 (C.P.N : ℝ) / 4) := by linarith only [hK34, hae2]
    have hEpos := exp_pos (30 * (C.P.llN + 1) ^ 2)
    have hkeyA : 437 * exp (30 * (C.P.llN + 1) ^ 2) * (w₁.1 : ℝ) *
        (((C.P.d : ℝ) + 1) * C.P.Λ0) * K ≤
        (((C.tuned0 w₁).2 : ℝ) / 2) ^ 3 * (exp (-32 * C.P.llN ^ 2) * exp (-32 * C.P.llN ^ 2)) := by
      have h1 : (w₁.1 : ℝ) * (((C.P.d : ℝ) + 1) * C.P.Λ0) ≤
          exp (Lambda23 (C.P.N : ℝ) / 4) * (34 * exp (Lambda13 (C.P.N : ℝ) / 200)) :=
        mul_le_mul hae1 hTle hT0.le (exp_pos _).le
      have h2 : (w₁.1 : ℝ) * (((C.P.d : ℝ) + 1) * C.P.Λ0) * K ≤
          (exp (Lambda23 (C.P.N : ℝ) / 4) * (34 * exp (Lambda13 (C.P.N : ℝ) / 200))) *
            (4 / 3 * exp (Lambda23 (C.P.N : ℝ) / 4)) :=
        mul_le_mul h1 hKb hKpos.le (by positivity)
      have h4 : (19811 : ℝ) ≤ exp 19811 := by linarith only [add_one_le_exp (19811 : ℝ)]
      have hA1 := exp_pos (Lambda23 (C.P.N : ℝ) / 4)
      have hA2 := exp_pos (Lambda13 (C.P.N : ℝ) / 200)
      calc 437 * exp (30 * (C.P.llN + 1) ^ 2) * (w₁.1 : ℝ) *
            (((C.P.d : ℝ) + 1) * C.P.Λ0) * K
          = 437 * exp (30 * (C.P.llN + 1) ^ 2) *
            ((w₁.1 : ℝ) * (((C.P.d : ℝ) + 1) * C.P.Λ0) * K) := by ring
        _ ≤ 437 * exp (30 * (C.P.llN + 1) ^ 2) *
            ((exp (Lambda23 (C.P.N : ℝ) / 4) * (34 * exp (Lambda13 (C.P.N : ℝ) / 200))) *
              (4 / 3 * exp (Lambda23 (C.P.N : ℝ) / 4))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (437 * 34 * (4 / 3)) * exp (30 * (C.P.llN + 1) ^ 2) * exp (Lambda23 (C.P.N : ℝ) / 4) *
            exp (Lambda13 (C.P.N : ℝ) / 200) * exp (Lambda23 (C.P.N : ℝ) / 4) := by ring
        _ ≤ exp 19811 * exp (30 * (C.P.llN + 1) ^ 2) * exp (Lambda23 (C.P.N : ℝ) / 4) *
            exp (Lambda13 (C.P.N : ℝ) / 200) * exp (Lambda23 (C.P.N : ℝ) / 4) := by
            have hc : (437 * 34 * (4 / 3) : ℝ) ≤ exp 19811 := by
              linarith only [add_one_le_exp (19811 : ℝ)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hEpos.le) hA1.le)
              hA2.le) hA1.le
        _ = exp (19811 + 30 * (C.P.llN + 1) ^ 2 + Lambda23 (C.P.N : ℝ) / 4 +
              Lambda13 (C.P.N : ℝ) / 200 + Lambda23 (C.P.N : ℝ) / 4) := by
            rw [exp_add, exp_add, exp_add, exp_add]
        _ ≤ exp (0.54 * Lambda23 (C.P.N : ℝ) - 3) * exp (-64 * C.P.llN ^ 2) := by
            rw [← exp_add]
            exact exp_le_exp.2 (by linarith only [hlll', hl3m, hll', sq_nonneg C.P.llN, hm8])
        _ ≤ _ := by
            rw [hee]
            exact mul_le_mul_of_nonneg_right hY3 (exp_pos _).le
    have hRm' : exp (-32 * C.P.llN ^ 2) * W₀ * (w₁.1 : ℝ) ^ (C.P.d - 1) ≤ 2 * (R : ℝ) := by
      have : (Rmin : ℝ) ≤ R := by exact_mod_cast hR
      linarith only [this, hRm]
    have := adjBins_window_numeric (a := (w₁.1 : ℝ)) (A := (w₁.1 : ℝ) ^ (C.P.d - 1)) (K := (K : ℝ))
      (W0 := (W₀ : ℝ)) (W := (C.P.W : ℝ)) (M := (C.P.M : ℝ)) (e := exp (-32 * C.P.llN ^ 2))
      (T := ((C.P.d : ℝ) + 1) * C.P.Λ0) (E := exp (30 * (C.P.llN + 1) ^ 2))
      (Y3 := (((C.tuned0 w₁).2 : ℝ) / 2) ^ 3) (R := (R : ℝ)) ha1p (by linarith only [hA1]) hKpos hT0
      hEpos.le (Nat.cast_nonneg _) (Nat.cast_nonneg W₀) he0.le hY3pos hMpos.le hRm' hWe hMW
      hkeyA
    rw [hpow]
    exact this


/-! #### Exceptional cores, and the adjacent-bin clause -/

/-- If `q₀ ∣ f_{c̃}(a₁)` then `q₀ ∣ f_{c̃+δ}(a₁)` for every pair shift `δ`, and `w̃(f) = 0`. -/
theorem PolyCtx.pair_vanish (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w₁ w₂ : ℤ × ℤ}
    (hw₁ : w₁ ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (hw₂ : w₂ ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (hne : w₁ ≠ w₂)
    {c : C.Vec} (hdv : (q₀ : ℤ) ∣ C.f c w₁.1 w₁.2) (v : Fin (C.P.d - 1 + 1) → ℤ) :
    C.X0a w₁ (c + C.pairSh w₁ w₂ (C.P.d - 1) v) = 0 := by
  classical
  obtain ⟨t, ht0, hMt, -, -, -⟩ := C.pair_t hP hL hq hw₁ hw₂ hne
  obtain ⟨-, hylt⟩ := C.root_y_bounds hP hL hq hw₁
  have hqp : q₀.Prime := ((Finset.mem_filter.1 ((Finset.mem_filter.1 hq).1)).2).1
  have hd1 := (Params.d_near hP hL).1
  have hU := hL.U
  have hd : C.d = (C.P.d - 1) + 1 := by
    have : (1 : ℝ) ≤ C.P.d := by linarith
    have : 1 ≤ C.P.d := by exact_mod_cast this
    show C.P.d = (C.P.d - 1) + 1
    omega
  have hS := C.pairSh_S1 (C.P.d - 1) hd w₁ w₂ v
  have hfa := C.f_add c (C.pairSh w₁ w₂ (C.P.d - 1) v) w₁.1 w₁.2
  have hdvf : (q₀ : ℤ) ∣ C.f (c + C.pairSh w₁ w₂ (C.P.d - 1) v) w₁.1 w₁.2 := by
    rw [hfa, hS]
    refine dvd_add hdv (Dvd.dvd.mul_right ?_ _)
    rw [hMt]
    push_cast
    exact dvd_mul_right _ _
  unfold PolyCtx.X0a
  rw [wt_eq_zero_of_prime_dvd hqp hylt _ hdvf]
  simp

/-- Size, positivity and `gcd` facts for the pair modulus. -/
theorem PolyCtx.pair_gcd_N (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w₁ w₂ : ℤ × ℤ}
    (hw₁ : w₁ ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (hw₂ : w₂ ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (hne : w₁ ≠ w₂) :
    0 < pairM w₁ w₂ ∧ pairM w₁ w₂ ≤ C.P.N ∧
      ∀ z0 : ℕ, ¬ q₀ ∣ z0 →
        (Nat.gcd z0 (pairM w₁ w₂) : ℝ) ≤ ((C.tuned0 w₁).2 : ℝ) ^ ((3 : ℝ) / 10) := by
  classical
  obtain ⟨t, ht0, hMt, ht3, hMle, hMexp⟩ := C.pair_t hP hL hq hw₁ hw₂ hne
  obtain ⟨hadm, hD, -, -, -⟩ := C.root_point hP hL hq hw₁
  have hadm' := hadm
  obtain ⟨hBy, hyQ, -, -, -, -⟩ := hadm'
  have hly := APAsymp.logy_ge hP hL hBy
  obtain ⟨hyexp, hy2, hu10, hulog⟩ := Params.Admissible.facts hP hL hadm
  have hl := hL.lam
  have hy0 : (0 : ℝ) < ((C.tuned0 w₁).2 : ℝ) := by
    have : (0 : ℝ) < (2 : ℝ) ^ 100 := by positivity
    linarith
  have hqp : q₀.Prime := ((Finset.mem_filter.1 ((Finset.mem_filter.1 hq).1)).2).1
  have hm0 : 0 < pairM w₁ w₂ := by
    rw [hMt]; exact Nat.mul_pos hqp.pos (by omega)
  refine ⟨hm0, ?_, ?_⟩
  · have hNpos : (0 : ℝ) < C.P.N := by
      have := hP.four_le_N
      have : (0 : ℕ) < C.P.N := by omega
      exact_mod_cast this
    have hscale := hL.scales.1
    have hU := hL.U
    obtain ⟨hm8, -, -, -⟩ := Params.m_facts hP hL
    have h1 : (pairM w₁ w₂ : ℝ) ≤ (C.P.N : ℝ) := by
      calc (pairM w₁ w₂ : ℝ) ≤ exp (Lambda23 (C.P.N : ℝ) / 2) := hMexp
        _ ≤ exp (log (C.P.N : ℝ)) := exp_le_exp.2 (by
          have := mul_nonneg (sub_nonneg.2 hU) (show (0 : ℝ) ≤ Lambda23 (C.P.N : ℝ) by linarith)
          linarith only [this, hscale, hm8, hU])
        _ = C.P.N := exp_log hNpos
    exact_mod_cast h1
  · intro z0 hnot
    have hle := gcd_le_cofactor_of_not_dvd hqp hMt ht0 hnot
    have h1 : (Nat.gcd z0 (pairM w₁ w₂) : ℝ) ≤ 3 * t := by exact_mod_cast hle
    have hyS : exp (17 * Lambda13 (C.P.N : ℝ) * ((3 : ℝ) / 10)) ≤
        ((C.tuned0 w₁).2 : ℝ) ^ ((3 : ℝ) / 10) := by
      rw [rpow_def_of_pos hy0]
      exact exp_le_exp.2 (by
        linarith only [mul_le_mul_of_nonneg_right hly (by norm_num : (0 : ℝ) ≤ 3 / 10)])
    exact h1.trans (ht3.trans ((exp_le_exp.2 (by linarith)).trans hyS))

/-- `exists_pairSh_boxGeom_APHyp`, case `q₀ ∤ f_c(a₁)`: the per-`R` clause. -/
theorem PolyCtx.adj_clause (C : PolyCtx) (_hP : C.P.Spec) (hL : LargeN C.P.N) {w₁ : ℤ × ℤ}
    {z0 R m : ℕ} (hm : 0 < m)
    (hz : |(z0 : ℝ) - (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d| ≤
      exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d))
    (hD : 0 < (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d) (hR1 : 1 ≤ R)
    (hRu : (m : ℝ) * R ≤ exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d) / 6)
    (hA : 3 * (101 / 100 * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d)) ≤
      (((C.tuned0 w₁).2 : ℝ) / 2) ^ 3 * R) :
    1 ≤ R ∧ 6 * m * ((z0 : ℝ) / (2 * m * R : ℝ)) ≤ (((C.tuned0 w₁).2 : ℝ) / 2) ^ (2 + 1) ∧
      (2 * m * R : ℝ) ≤ z0 / 2 := by
  have hε : exp (-29 * C.P.llN ^ 2) ≤ 1 / 100 :=
    le_trans (exp_neg_mul_sq_le_inv_10000 (by norm_num) hL.loglog) (by norm_num)
  have hε0 := (exp_pos (-29 * C.P.llN ^ 2)).le
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have hεD : exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d) ≤
      1 / 100 * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d) := mul_le_mul_of_nonneg_right hε hD.le
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hRpos : (0 : ℝ) < R := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    linarith
  have hm' := hmpos.ne'
  have hR' := hRpos.ne'
  refine ⟨hR1, ?_, ?_⟩
  · have e : 6 * (m : ℝ) * ((z0 : ℝ) / (2 * m * R : ℝ)) = 3 * z0 / R := by
      field_simp; ring
    rw [e, div_le_iff₀ hRpos]
    have e2 : (((C.tuned0 w₁).2 : ℝ) / 2) ^ (2 + 1) = (((C.tuned0 w₁).2 : ℝ) / 2) ^ 3 := rfl
    rw [e2]
    linarith
  · linarith

end IntegerFactorization
