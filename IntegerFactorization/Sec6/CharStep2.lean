import IntegerFactorization.Sec6.CharLaw
import IntegerFactorization.Sec5.IchLower
import IntegerFactorization.Params

/-!
# The capped `I_ch` sampler: timeout `≤ L_N(1/3, −1)` and Step 2's `98/100` (PDF pp. 41–42, 47)

Lemma 5.1(3) (PDF p. 41): "(capping outer proposals at `⌈exp(2Λ̂_{1/3})⌉` and Cantor–Zassenhaus
splits at `⌈20d(L̂₁+1)²⌉` couples identically to the uncapped sampler off probability
`≤ L_N(1/3, −1)`)". Proof (PDF p. 42): "`|I_ch(ι)| = (½ + o(1)) Li(x_ch)` […]. Each sample
therefore needs expected `O(d ln x_ch) ≤ L_N(1/3, 0.6)` proposals, giving […] capped timeout
probability `≤ L_N(1/3, −1)`."

* `chDraw_timeout_le`: for every sufficiently large `N`, the capped sampler of `I_ch(ι)` times out
  with probability `≤ L_N(1/3, −1)`, from `chDraw_none_real` (`Pr[timeout] ≤ T_out(2 · 2^{−T_el} +
  2^d (7/8)^{T_cz} + T_cz 2^{−T_el}) + (1 − |I_ch|/(4Kd))^{T_out}`), `|I_ch| ≥ x_ch/(4 ln x_ch)`
  (`xch_div_four_log_le_card_Ich`), `ln x_ch ≤ K_ch ≤ L_N(1/3, 3/5)` (`Params.Kch_le`):
  the outer cap `T_out ≥ e^{2Λ−2}` is `e^{1.4Λ}/(16e² ln N)` times the expected number
  `≤ 16 d ln x_ch` of proposals.
* `Lch_timeout_le`: `2 L_ch L_N(1/3, −1) ≤ 1/100` for large `N`.
* `chDraw_jointKernel_card_le_four_ge`: Proof of Theorem 1.1, Step 3 (PDF p. 47): "By Lemma 5.1(3),
  Step 2 finishes
  without timeout and yields `dim_{𝔽₂}(E₁ × E₂) ≤ 2` with probability `≥ 98/100`", for the `L_ch`
  i.i.d. capped draws `iidDraw (chDraw P f̃_ι) L_ch` (`ι = 1, 2`): `iid_pair_cert_ge` with
  `jointKernel_card_le_four_frac_ge`, `chDraw_real` and `chDraw_timeout_le`.
-/

namespace IntegerFactorization

open Real Polynomial
open scoped ENNReal

/-- `Λ_{1/3}(x) ≤ ln x` for `ln x ≥ 1`. -/
theorem Lambda13_le_log {x : ℝ} (hx : 1 ≤ log x) : Lambda13 x ≤ log x := by
  unfold Lambda13
  have hll0 : 0 ≤ log (log x) := log_nonneg hx
  have hll : log (log x) ≤ log x :=
    (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc log x ^ ((1 : ℝ) / 3) * log (log x) ^ ((2 : ℝ) / 3)
      ≤ log x ^ ((1 : ℝ) / 3) * log x ^ ((2 : ℝ) / 3) := by gcongr
    _ = log x := by rw [← rpow_add (by linarith)]; norm_num

/-- `(1/2)^n ≤ e^{−n/2}`. -/
theorem half_pow_le_exp (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ exp (-(n / 2)) := by
  have h : (1 / 2 : ℝ) ≤ exp (-(1 / 2)) := by
    have h2 : exp (1 / 2 : ℝ) ≤ 2 := by
      have := exp_le_one_add_two (x := 1 / 2) (by norm_num) (by norm_num); linarith
    rw [exp_neg]
    calc (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      _ ≤ (exp (1 / 2))⁻¹ := inv_anti₀ (exp_pos _) h2
  calc (1 / 2 : ℝ) ^ n ≤ exp (-(1 / 2)) ^ n := pow_le_pow_left₀ (by norm_num) h n
    _ = exp (-(n / 2)) := by rw [← exp_nat_mul]; ring_nf

/-- `(7/8)^n ≤ e^{−n/8}`. -/
theorem seven_eighths_pow_le_exp (n : ℕ) : (7 / 8 : ℝ) ^ n ≤ exp (-(n / 8)) := by
  have h : (7 / 8 : ℝ) ≤ exp (-(1 / 8)) := by
    have := add_one_le_exp (-(1 / 8) : ℝ); linarith
  calc (7 / 8 : ℝ) ^ n ≤ exp (-(1 / 8)) ^ n := pow_le_pow_left₀ (by norm_num) h n
    _ = exp (-(n / 8)) := by rw [← exp_nat_mul]; ring_nf

/-- `2^d ≤ e^d`. -/
theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ exp n := by
  have h : (2 : ℝ) ≤ exp 1 := by have := add_one_le_exp (1 : ℝ); linarith
  calc (2 : ℝ) ^ n ≤ exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h n
    _ = exp n := by rw [← exp_nat_mul, mul_one]

/-- The polylogarithmic bounds used below (`polylog_le_L13`). -/
theorem char_polylog : EvParams fun P =>
    2208 * exp 2 * (log (P.N : ℝ) + 1) ^ 3 ≤ exp (1 * Lambda13 P.N) ∧
      6 * exp 2 * (log (P.N : ℝ) + 1) ^ 0 ≤ exp (1 * Lambda13 P.N) ∧
      32 * exp 2 * (log (P.N : ℝ) + 1) ^ 2 ≤ exp (1.4 * Lambda13 P.N) ∧
      12000 * (log (P.N : ℝ) + 1) ^ 2 ≤ exp (1 * Lambda13 P.N) :=
  EvParams.of_eventually (by
    filter_upwards [polylog_le_L13 (2208 * exp 2) 3 one_pos, polylog_le_L13 (6 * exp 2) 0 one_pos,
      polylog_le_L13 (32 * exp 2) 2 (by norm_num : (0 : ℝ) < 1.4),
      polylog_le_L13 12000 2 one_pos] with N h1 h2 h3 h4 P hPN _
    subst hPN
    exact ⟨h1, h2, h3, h4⟩)

/-- Term 1 of the timeout bound: `T (2 + T_cz) 2^{−T_el} ≤ e^{−Λ}/6`. -/
theorem timeout_term1 {T Tcz L Λ : ℝ} (Tel : ℕ) (hT : T ≤ 2 * exp (2 * Λ + 2)) (hT0 : 0 ≤ T)
    (hTcz : Tcz ≤ 20 * L * (L + 2) ^ 2 + 1) (hTcz0 : 0 ≤ Tcz) (hTel : 10 * L ^ 2 ≤ Tel)
    (hL1 : 1 ≤ L) (hΛL : Λ ≤ L) (hp : 2208 * exp 2 * (L + 1) ^ 3 ≤ exp Λ) :
    T * (2 * (1 / 2 : ℝ) ^ Tel + Tcz * (1 / 2 : ℝ) ^ Tel) ≤ exp (-Λ) / 6 := by
  have hh' : (1 / 2 : ℝ) ^ Tel ≤ exp (-(5 * L ^ 2)) :=
    (half_pow_le_exp Tel).trans (exp_le_exp.2 (by linarith))
  have hpoly : 2 + Tcz ≤ 184 * (L + 1) ^ 3 := by
    have h1 : (L + 2) ^ 2 ≤ 4 * (L + 1) ^ 2 := by nlinarith
    have h2 : 20 * L * (L + 2) ^ 2 ≤ 80 * (L + 1) ^ 3 := by
      have : 0 ≤ L := by linarith
      calc 20 * L * (L + 2) ^ 2 ≤ 20 * (L + 1) * (4 * (L + 1) ^ 2) := by gcongr; linarith
        _ = 80 * (L + 1) ^ 3 := by ring
    have h3 : 3 ≤ 104 * (L + 1) ^ 3 := by
      have : 1 ≤ (L + 1) ^ 3 := one_le_pow₀ (by linarith)
      linarith
    linarith
  have he2 : 0 < exp (2 : ℝ) := exp_pos _
  have hprod : T * (2 + Tcz) ≤ exp Λ / 6 * exp (2 * Λ) := by
    calc T * (2 + Tcz) ≤ 2 * exp (2 * Λ + 2) * (184 * (L + 1) ^ 3) :=
          mul_le_mul hT hpoly (by linarith) (by positivity)
      _ = 368 * exp 2 * (L + 1) ^ 3 * exp (2 * Λ) := by rw [exp_add]; ring
      _ ≤ exp Λ / 6 * exp (2 * Λ) := by
          refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
          linarith
  have hLL : L ≤ L ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hL1
  calc T * (2 * (1 / 2 : ℝ) ^ Tel + Tcz * (1 / 2 : ℝ) ^ Tel)
      = T * (2 + Tcz) * (1 / 2 : ℝ) ^ Tel := by ring
    _ ≤ exp Λ / 6 * exp (2 * Λ) * exp (-(5 * L ^ 2)) :=
        mul_le_mul hprod hh' (by positivity) (by positivity)
    _ = exp (3 * Λ - 5 * L ^ 2) / 6 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← exp_add, ← exp_add]; ring_nf
    _ ≤ exp (-Λ) / 6 := by
        gcongr
        linarith

/-- Term 2 of the timeout bound: `T 2^d (7/8)^{T_cz} ≤ e^{−Λ}/3`. -/
theorem timeout_term2 {T L Λ : ℝ} (d Tcz : ℕ) (hT : T ≤ 2 * exp (2 * Λ + 2)) (hT0 : 0 ≤ T)
    (hdL : (d : ℝ) ≤ L) (hTcz : 20 * L ^ 2 ≤ Tcz) (hL2 : 2 ≤ L) (hΛL : Λ ≤ L)
    (hp : 6 * exp 2 ≤ exp Λ) :
    T * (2 ^ d * (7 / 8 : ℝ) ^ Tcz) ≤ exp (-Λ) / 3 := by
  have h2d : (2 : ℝ) ^ d ≤ exp L := (two_pow_le_exp _).trans (exp_le_exp.2 hdL)
  have h78 : (7 / 8 : ℝ) ^ Tcz ≤ exp (-(5 / 2 * L ^ 2)) :=
    (seven_eighths_pow_le_exp _).trans (exp_le_exp.2 (by linarith))
  have hLL : 2 * L ≤ L ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hL2 (by linarith)
  calc T * (2 ^ d * (7 / 8 : ℝ) ^ Tcz)
      ≤ 2 * exp (2 * Λ + 2) * (exp L * exp (-(5 / 2 * L ^ 2))) :=
        mul_le_mul hT (mul_le_mul h2d h78 (by positivity) (by positivity)) (by positivity)
          (by positivity)
    _ = 2 * exp 2 * exp (2 * Λ + L - 5 / 2 * L ^ 2) := by
        rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add, ← exp_add]; ring_nf
    _ ≤ exp Λ / 3 * exp (2 * Λ + L - 5 / 2 * L ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    _ = exp (3 * Λ + L - 5 / 2 * L ^ 2) / 3 := by
        rw [div_mul_eq_mul_div, ← exp_add]; ring_nf
    _ ≤ exp (-Λ) / 3 := by
        gcongr
        linarith

/-- Term 3 of the timeout bound: `(1 − x)^T ≤ e^{−Λ}/3` once `Λ + 2 ≤ T x`, `x ≤ 1`. -/
theorem timeout_term3 {x Λ : ℝ} (T : ℕ) (hx1 : x ≤ 1) (hTx : Λ + 2 ≤ T * x) :
    (1 - x) ^ T ≤ exp (-Λ) / 3 := by
  have hx0 : 0 ≤ 1 - x := by linarith
  have hlog3 : log 3 ≤ 2 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have h1 := add_one_le_exp (1 : ℝ)
    have h2 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_pos (1 : ℝ)]
  calc (1 - x) ^ T ≤ exp (-x) ^ T :=
        pow_le_pow_left₀ hx0 (by linarith [add_one_le_exp (-x)]) _
    _ = exp (-(T * x)) := by rw [← exp_nat_mul]; ring_nf
    _ ≤ exp (-(Λ + log 3)) := exp_le_exp.2 (by linarith)
    _ = exp (-Λ) / 3 := by
        rw [neg_add, exp_add, exp_neg (log 3), exp_log (by norm_num)]; ring

/-- The outer cap is `e^{1.4Λ}/(16e² L)` times the expected number of proposals:
`Λ + 2 ≤ T x` for `T ≥ e^{2Λ−2}`, `x ≥ 1/(16 L e^{0.6Λ})`. -/
theorem timeout_Tx {T x L Λ : ℝ} (hT : exp (2 * Λ - 2) ≤ T) (hT0 : 0 ≤ T)
    (hx : 1 / (16 * L * exp (3 / 5 * Λ)) ≤ x) (hL1 : 1 ≤ L) (hΛL : Λ ≤ L)
    (hp : 32 * exp 2 * (L + 1) ^ 2 ≤ exp (1.4 * Λ)) : Λ + 2 ≤ T * x := by
  have he2 : 0 < exp (2 : ℝ) := exp_pos _
  have h1 : exp (2 * Λ - 2) * (1 / (16 * L * exp (3 / 5 * Λ))) =
      exp (1.4 * Λ) / (16 * exp 2 * L) := by
    rw [show 2 * Λ - 2 = 1.4 * Λ + 3 / 5 * Λ - 2 by ring, sub_eq_add_neg, exp_add, exp_add,
      exp_neg]
    field_simp
  have h2 : 2 * (L + 1) ≤ exp (1.4 * Λ) / (16 * exp 2 * L) := by
    rw [le_div_iff₀ (by positivity)]
    have h3 : 2 * (L + 1) * (16 * exp 2 * L) ≤ 32 * exp 2 * (L + 1) ^ 2 := by
      have : 0 ≤ exp (2 : ℝ) * (L + 1) := by positivity
      nlinarith
    linarith
  calc Λ + 2 ≤ 2 * (L + 1) := by linarith
    _ ≤ exp (1.4 * Λ) / (16 * exp 2 * L) := h2
    _ = exp (2 * Λ - 2) * (1 / (16 * L * exp (3 / 5 * Λ))) := h1.symm
    _ ≤ T * x := mul_le_mul hT hx (by positivity) hT0

/-- **The capped sampler of `I_ch(ι)` times out with probability `≤ L_N(1/3, −1)`** (Lemma 5.1(3),
PDF p. 41; proof, PDF p. 42: "Each sample therefore needs expected `O(d ln x_ch) ≤ L_N(1/3, 0.6)`
proposals, giving […] capped timeout probability `≤ L_N(1/3, −1)`"). -/
theorem chDraw_timeout_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ (F : FormField) (_ : F.Hyp), CertHyp P F → ∀ prim : Primitives,
      ((prim.chDraw P F.ftil).outProb (· = none)).toReal ≤ L13 P.N (-1) := by
  refine (((char_polylog.and Params.evLargeN).and (xch_large 20)).and
    ((xch_div_four_log_le_card_Ich hC).and valid_and_Kch_add_one_le)).mono
    fun P hP hall F hF hH prim => ?_
  obtain ⟨⟨⟨hpoly, hL⟩, hx20⟩, hI, -, hKch⟩ := hall
  obtain ⟨hp1, hp2, hp3, -⟩ := hpoly
  simp only [one_mul, pow_zero, mul_one] at hp1 hp2 hp3
  set L := log (P.N : ℝ) with hLdef
  set Λ := Lambda13 (P.N : ℝ) with hΛdef
  have hL4 : 10 ^ 4 ≤ L := hL.logN
  have hL1 : 1 ≤ L := by linarith
  have hΛL : Λ ≤ L := Lambda13_le_log hL1
  -- the degree `d`
  have hd1 : 1 ≤ P.d := by unfold Params.d; omega
  have hdL : (P.d : ℝ) ≤ L := by
    have h1 := (Params.d_near hP hL).2
    have h2 := Ups_le_log (x := (P.N : ℝ)) (by linarith [exp_one_lt_d9])
    linarith
  -- the polynomial `f̃`
  have hdeg' : F.ftil.natDegree = F.d := natDegree_eq_of_degree_eq_some F.ftil_degree
  have hdeg : 0 < F.ftil.natDegree := by rw [hdeg']; have := hF.2.2.2.1; omega
  have hdd : F.ftil.natDegree ≤ P.d := by rw [hdeg', hH.1]
  -- `x_ch` and the caps
  have hx20' : 20 ≤ P.xch := by exact_mod_cast hx20
  have hx9 : 9 ≤ P.xch / 2 := by omega
  have hK : 1 ≤ P.xch - P.xch / 2 := by omega
  have hTel := Params.Tel_ge hP hL1
  have hT : 2 ≤ P.Tel := by
    have h10 : (10 : ℝ) ≤ 10 * L ^ 2 := by
      have : 1 ≤ L ^ 2 := one_le_pow₀ hL1
      linarith
    have : (2 : ℝ) ≤ P.Tel := by linarith
    exact_mod_cast this
  obtain ⟨hmain, hx1⟩ := prim.chDraw_none_real P F.ftil F.ftil_monic hdeg hdd hK hd1 hx9 hT
  refine hmain.trans ?_
  rw [← Ich_eq_IchF F hF] at hx1 ⊢
  -- the outer cap `T_out = ⌈exp(2Λ̂)⌉`
  have hΛh := abs_le.1 hP.Λ13h_near
  have hT_lo : exp (2 * Λ - 2) ≤ (Primitives.Tout P : ℝ) :=
    le_trans (exp_le_exp.2 (by linarith)) (Nat.le_ceil (exp (2 * (P.Λ13h : ℝ))))
  have hT_hi : (Primitives.Tout P : ℝ) ≤ 2 * exp (2 * Λ + 2) := by
    have h1 := Nat.ceil_lt_add_one (exp_pos (2 * (P.Λ13h : ℝ))).le
    have h2 : exp (2 * (P.Λ13h : ℝ)) ≤ exp (2 * Λ + 2) := exp_le_exp.2 (by linarith)
    have h3 : 1 ≤ exp (2 * Λ + 2) := one_le_exp (by linarith [hL.lam])
    have : (Primitives.Tout P : ℝ) < exp (2 * (P.Λ13h : ℝ)) + 1 := h1
    linarith
  -- the Cantor–Zassenhaus cap `T_cz = ⌈20 d (L̂₁+1)²⌉`
  have hL1h := abs_le.1 hP.L1h_near
  have hd1' : (1 : ℝ) ≤ P.d := by exact_mod_cast hd1
  have hTcz_lo : 20 * L ^ 2 ≤ (Primitives.Tcz P : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    have hsq : L ^ 2 ≤ ((P.L1h : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h0 : 0 ≤ ((P.L1h : ℝ) + 1) ^ 2 := sq_nonneg _
    calc 20 * L ^ 2 ≤ 20 * 1 * ((P.L1h : ℝ) + 1) ^ 2 := by linarith
      _ ≤ 20 * (P.d : ℝ) * ((P.L1h : ℝ) + 1) ^ 2 := by gcongr
  have hTcz_hi : (Primitives.Tcz P : ℝ) ≤ 20 * L * (L + 2) ^ 2 + 1 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 20 * (P.d : ℝ) * ((P.L1h : ℝ) + 1) ^ 2 by
      positivity)
    have hsq : ((P.L1h : ℝ) + 1) ^ 2 ≤ (L + 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 : 20 * (P.d : ℝ) * ((P.L1h : ℝ) + 1) ^ 2 ≤ 20 * L * (L + 2) ^ 2 := by gcongr
    have : (Primitives.Tcz P : ℝ) < 20 * (P.d : ℝ) * ((P.L1h : ℝ) + 1) ^ 2 + 1 := h1
    linarith
  -- `x = |I_ch|/(4Kd) ≥ 1/(16 L e^{0.6Λ})`
  have hlx0 : 0 < log (P.xch : ℝ) := log_pos (by linarith)
  have hlx : log (P.xch : ℝ) ≤ exp (3 / 5 * Λ) := by
    have h1 : log (P.xch : ℝ) ≤ P.Kch := by
      unfold Params.xch
      push_cast
      rw [Real.log_pow]
      have := log_two_lt_d9
      have h0 : (0 : ℝ) ≤ P.Kch := Nat.cast_nonneg _
      nlinarith
    have h2 : (P.Kch : ℝ) + 1 ≤ L13 P.N (3 / 5) := hKch
    unfold L13 at h2
    linarith
  have hxlo : 1 / (16 * L * exp (3 / 5 * Λ)) ≤
      ((F.Ich P.N P.xch).card : ℝ) / (4 * ((P.xch - P.xch / 2 : ℕ) : ℝ) * P.d) := by
    have hIge : (P.xch : ℝ) / (4 * log P.xch) ≤ (F.Ich P.N P.xch).card := hI F hF hH
    have hKx : ((P.xch - P.xch / 2 : ℕ) : ℝ) ≤ P.xch := by exact_mod_cast Nat.sub_le _ _
    have hxpos : (0 : ℝ) < P.xch := by linarith
    have hKpos : (0 : ℝ) < ((P.xch - P.xch / 2 : ℕ) : ℝ) := by exact_mod_cast hK
    calc 1 / (16 * L * exp (3 / 5 * Λ)) ≤ 1 / (16 * L * log P.xch) := by gcongr
      _ = ((P.xch : ℝ) / (4 * log P.xch)) / (4 * P.xch * L) := by field_simp; norm_num
      _ ≤ ((F.Ich P.N P.xch).card : ℝ) / (4 * ((P.xch - P.xch / 2 : ℕ) : ℝ) * P.d) := by
          gcongr
  have hA1 := timeout_term1 P.Tel hT_hi (Nat.cast_nonneg _) hTcz_hi (Nat.cast_nonneg _) hTel hL1
    hΛL hp1
  have hA2 := timeout_term2 P.d (Primitives.Tcz P) hT_hi (Nat.cast_nonneg _) hdL hTcz_lo
    (by linarith) hΛL hp2
  have hA3 := timeout_term3 (Primitives.Tout P) hx1
    (timeout_Tx hT_lo (Nat.cast_nonneg _) hxlo hL1 hΛL hp3)
  unfold L13
  rw [show (-1 : ℝ) * Λ = -Λ by ring]
  have hpos : 0 < exp (-Λ) := exp_pos _
  have hsplit : (Primitives.Tout P : ℝ) * (2 * (1 / 2 : ℝ) ^ P.Tel + (2 ^ P.d *
      (7 / 8 : ℝ) ^ Primitives.Tcz P + Primitives.Tcz P * (1 / 2 : ℝ) ^ P.Tel)) =
      (Primitives.Tout P : ℝ) * (2 * (1 / 2 : ℝ) ^ P.Tel +
        Primitives.Tcz P * (1 / 2 : ℝ) ^ P.Tel) +
        (Primitives.Tout P : ℝ) * (2 ^ P.d * (7 / 8 : ℝ) ^ Primitives.Tcz P) := by ring
  rw [hsplit]
  linarith

/-- **`2 L_ch L_N(1/3, −1) ≤ 1/100`** for large `N` (`L_ch = 4⌈(L̂₁+1)²⌉ + 40`). -/
theorem Lch_timeout_le : EvParams fun P => 2 * (Lch P : ℝ) * L13 P.N (-1) ≤ 1 / 100 := by
  refine (char_polylog.and Params.evLargeN).mono fun P hP hall => ?_
  obtain ⟨⟨-, -, -, hp4⟩, hL⟩ := hall
  simp only [one_mul] at hp4
  set L := log (P.N : ℝ)
  set Λ := Lambda13 (P.N : ℝ)
  have hL1 : 1 ≤ L := by linarith [hL.logN]
  have hL1h := abs_le.1 hP.L1h_near
  have hLch : (Lch P : ℝ) ≤ 60 * (L + 1) ^ 2 := by
    unfold Lch
    have h1 := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ (P.L1h + 1) ^ 2 by positivity)
    have h1' : (⌈(P.L1h + 1) ^ 2⌉₊ : ℝ) < ((P.L1h : ℝ) + 1) ^ 2 + 1 := by exact_mod_cast h1
    have hsq : ((P.L1h : ℝ) + 1) ^ 2 ≤ (L + 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    push_cast
    nlinarith
  unfold L13
  rw [show (-1 : ℝ) * Λ = -Λ by ring, exp_neg]
  have hpos : 0 < exp Λ := exp_pos _
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  nlinarith

/-- The hypotheses of the sampler's law for `f̃ = F.ftil`, for large `N`. -/
theorem char_field_facts : EvParams fun P =>
    ∀ (F : FormField) (_ : F.Hyp), CertHyp P F →
      F.ftil.Monic ∧ 0 < F.ftil.natDegree ∧ F.ftil.natDegree ≤ P.d ∧
        1 ≤ P.xch - P.xch / 2 ∧ 1 ≤ P.d ∧ 1 ≤ P.Tel ∧ 20 ≤ P.xch := by
  refine (Params.evLargeN.and (xch_large 20)).mono fun P hP hall F hF hH => ?_
  obtain ⟨hL, hx20⟩ := hall
  have hdeg' : F.ftil.natDegree = F.d := natDegree_eq_of_degree_eq_some F.ftil_degree
  have hx20' : 20 ≤ P.xch := by exact_mod_cast hx20
  refine ⟨F.ftil_monic, by rw [hdeg']; have := hF.2.2.2.1; omega, by rw [hdeg', hH.1], by omega,
    by unfold Params.d; omega, Params.one_le_Tel hP (by linarith [hL.logN]), hx20'⟩

/-- **Step 2's `98/100`** (Proof of Theorem 1.1, Step 3, PDF p. 47: "By Lemma 5.1(3), Step 2
finishes without timeout and yields `dim_{𝔽₂}(E₁ × E₂) ≤ 2` with probability `≥ 98/100`"): for
the `L_ch` i.i.d. capped draws from `I_ch(1)` and `I_ch(2)` (`Comp.iidDraw (chDraw P f̃_ι) L_ch`,
Definition 6.1 Step 2, PDF p. 45), the probability that both finish without timeout with
`|E₁| |E₂| ≤ 4` (`dim_{𝔽₂}(E₁ × E₂) ≤ 2`) is `≥ 98/100`. From `iid_pair_cert_ge` with
Lemma 5.1(3)'s count (`jointKernel_card_le_four_frac_ge`), the law of one capped draw
(`chDraw_real`), its timeout
`≤ L_N(1/3, −1)` (`chDraw_timeout_le`) and `2 L_ch L_N(1/3, −1) ≤ 1/100` (`Lch_timeout_le`). -/
theorem chDraw_jointKernel_card_le_four_ge (hC : ClassicalInputs) : EvParams fun P =>
    ∀ (F₁ F₂ : FormField) (h₁ : F₁.Hyp) (h₂ : F₂.Hyp), CertHyp P F₁ → CertHyp P F₂ →
      ∀ prim : Primitives,
      (98 / 100 : ℝ) ≤ ∑ t ∈ Fintype.piFinset (fun _ : Fin (Lch P) => F₁.Ich P.N P.xch),
        ∑ u ∈ Fintype.piFinset (fun _ : Fin (Lch P) => F₂.Ich P.N P.xch),
          ((Comp.iidDraw (prim.chDraw P F₁.ftil) (Lch P)).outProb (· = some t)).toReal *
          ((Comp.iidDraw (prim.chDraw P F₂.ftil) (Lch P)).outProb (· = some u)).toReal *
          (if Nat.card (F₁.jointKernel h₁ t) * Nat.card (F₂.jointKernel h₂ u) ≤ 4 then 1
            else 0) := by
  refine ((((jointKernel_card_le_four_frac_ge hC).and
      (chDraw_timeout_le hC)).and Lch_timeout_le).and
    ((xch_div_four_log_le_card_Ich hC).and char_field_facts)).mono
    fun P hP hall F₁ F₂ h₁ h₂ hH₁ hH₂ prim => ?_
  obtain ⟨⟨⟨hcert, htime⟩, hLch⟩, hI, hfacts⟩ := hall
  classical
  -- one field: the law of the capped draw and `I_ch ≠ ∅`
  have law : ∀ (F : FormField) (hF : F.Hyp), CertHyp P F →
      (F.Ich P.N P.xch).Nonempty ∧
      (∀ x ∈ F.Ich P.N P.xch, ((prim.chDraw P F.ftil).outProb (· = some x)).toReal ≤
        1 / (F.Ich P.N P.xch).card) ∧
      ((prim.chDraw P F.ftil).outProb (· = none)).toReal +
        ∑ x ∈ F.Ich P.N P.xch, ((prim.chDraw P F.ftil).outProb (· = some x)).toReal = 1 := by
    intro F hF hH
    obtain ⟨hf, hdeg, hdd, hK, hd, h1, hx20⟩ := hfacts F hF hH
    have hr := prim.chDraw_real P F.ftil hf hdeg hdd hK hd h1
    rw [← Ich_eq_IchF F hF] at hr
    refine ⟨?_, hr.1, hr.2⟩
    have hx : (20 : ℝ) ≤ P.xch := by exact_mod_cast hx20
    have hpos : (0 : ℝ) < (P.xch : ℝ) / (4 * Real.log P.xch) :=
      div_pos (by linarith) (by have := Real.log_pos (by linarith : (1 : ℝ) < P.xch); positivity)
    have hc := lt_of_lt_of_le hpos (hI F hF hH)
    exact Finset.card_pos.1 (by exact_mod_cast hc)
  obtain ⟨ne₁, hu₁, hm₁⟩ := law F₁ h₁ hH₁
  obtain ⟨ne₂, hu₂, hm₂⟩ := law F₂ h₂ hH₂
  have hsmall : (Lch P : ℝ) * (((prim.chDraw P F₁.ftil).outProb (· = none)).toReal +
      ((prim.chDraw P F₂.ftil).outProb (· = none)).toReal) ≤ 1 / 100 := by
    have t₁ := htime F₁ h₁ hH₁ prim
    have t₂ := htime F₂ h₂ hH₂ prim
    have hL0 : (0 : ℝ) ≤ Lch P := Nat.cast_nonneg _
    nlinarith
  have hc := hcert F₁ F₂ h₁ h₂ hH₁.1 hH₂.1 (fun i hi => ⟨hH₁.2.1 i hi, hH₂.2.1 i hi⟩)
    hH₁.2.2 hH₂.2.2
  have h := (iid_pair_cert_ge (F₁.Ich P.N P.xch) (F₂.Ich P.N P.xch) ne₁ ne₂
    (fun x => ((prim.chDraw P F₁.ftil).outProb (· = some x)).toReal)
    (fun x => ((prim.chDraw P F₂.ftil).outProb (· = some x)).toReal)
    ((prim.chDraw P F₁.ftil).outProb (· = none)).toReal
    ((prim.chDraw P F₂.ftil).outProb (· = none)).toReal
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) hu₁ hu₂
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hm₁ hm₂ (Lch P)
    (fun ls => Nat.card (F₁.jointKernel h₁ ls.1) * Nat.card (F₂.jointKernel h₂ ls.2) ≤ 4)
    hc).2 hsmall
  refine h.trans_eq (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_)
  rw [Comp.iidDraw_law (prim.meas_chDraw P _), Comp.iidDraw_law (prim.meas_chDraw P _),
    ENNReal.toReal_prod, ENNReal.toReal_prod]
  congr 1

end IntegerFactorization
