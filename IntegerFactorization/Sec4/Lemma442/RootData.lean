module

public import IntegerFactorization.Sec4.Lemma442.BoxIdentity

@[expose] public section

/-!
# Lemma 4.4(2), part 4: hypotheses and evaluation data at a root; pair geometry.
-/

namespace IntegerFactorization

open Real

/-- `PolyCtx.boxRn` (Lemma 4.4(1)) shadows the root `boxRn` inside `PolyCtx.*` declarations. -/
local notation "boxRn₀" => IntegerFactorization.boxRn

/-! #### Hypotheses of Lemma 3.5(4)(a) and Lemma 3.6(3) at a root, `m_AP = 3` -/

/-- Lemma 3.5(4)(a) hypotheses at a root `a ∈ R_{q₀}` for `m_AP = 3`, from the window bounds
`R ≤ ε M aᵈ/18` and `M aᵈ L_N(1/3,−1/5) ≤ 3R` and `|z₀ − M aᵈ| ≤ ε M aᵈ`. -/
theorem PolyCtx.apAsympHyp_root_three (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w : ℤ × ℤ} (hw : w ∈ C.P.Rq0 C.g₀ C.g₁ q₀)
    {z0 R : ℕ}
    (hz : |(z0 : ℝ) - (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d| ≤
      exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d))
    (hRu : (R : ℝ) ≤ exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d) / 18)
    (hRl : (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d * L13 C.P.N (-1 / 5) ≤ 3 * R) :
    APAsympHyp C.P (C.tuned0 w).2 (C.tuned0 w).1 z0 R 3 := by
  obtain ⟨hadm, hD, -, -, -⟩ := C.root_point hP hL hq hw
  have hadm' := hadm
  obtain ⟨hBy, -, -, -, -, -⟩ := hadm'
  have hly := APAsymp.logy_ge hP hL hBy
  obtain ⟨hyexp, hy2, hu10, hulog⟩ := Params.Admissible.facts hP hL hadm
  have hl := hL.lam
  have hy0 : (0 : ℝ) < ((C.tuned0 w).2 : ℝ) := by
    have : (0 : ℝ) < (2 : ℝ) ^ 100 := by positivity
    linarith
  have hlogy10 : (10 : ℝ) ≤ log ((C.tuned0 w).2 : ℝ) := by linarith
  have hu1 : 1 ≤ (C.tuned0 w).1 := by
    have : (1 : ℝ) ≤ ((C.tuned0 w).1 : ℝ) := by linarith
    exact_mod_cast this
  have hε : exp (-29 * C.P.llN ^ 2) ≤ 1 / 100 :=
    le_trans (exp_neg_mul_sq_le_inv_10000 (by norm_num) hL.loglog) (by norm_num)
  have hLm0 : 0 ≤ L13 C.P.N (-1 / 5) := (exp_pos _).le
  obtain ⟨h1, h2⟩ := ap_window_width_bounds_three (Lm := L13 C.P.N (-1 / 5)) hD
      (exp_pos _).le hε hLm0 hz
    (Nat.cast_nonneg R) hRu hRl
  have hgcd : (Nat.gcd z0 3 : ℝ) ≤ 3 := by
    have h := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right z0 3)
    exact_mod_cast h
  have h3rpow := three_le_rpow_of_ten_le_log hy0 hlogy10
  unfold APAsympHyp APHyp
  refine ⟨⟨hadm, ?_, ?_, C.ap_pt hP hL hq hw hz⟩, ?_, ?_, ?_, ?_⟩
  · exact omega_le_two_log (n := 3) (N := C.P.N) (by norm_num)
      (by have := hP.four_le_N; omega)
  · exact hgcd.trans (h3rpow _ (by norm_num))
  · exact three_le_QAP hy0 hlogy10 hu1
  · exact Fbad_not_dvd_of_le_rpow (by norm_num) (by
      have := h3rpow ((3 : ℝ) / 5) (by norm_num)
      push_cast
      exact this)
  · unfold APAsymp.X0 APAsymp.H
    push_cast
    linarith [h1]
  · unfold APAsymp.X0 APAsymp.H
    push_cast
    linarith [h2]

/-- Lemma 3.6(3) hypotheses at a root for `m_AP = 3`, `Y_forb = 1`, `u′ = 1`. -/
theorem PolyCtx.esk_three (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w : ℤ × ℤ} (hw : w ∈ C.P.Rq0 C.g₀ C.g₁ q₀)
    {z0 R : ℕ}
    (hz : |(z0 : ℝ) - (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d| ≤
      exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d))
    (hR1 : 1 ≤ R)
    (hRu : (R : ℝ) ≤ exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d) / 18)
    (hRl : (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d * L13 C.P.N (-1 / 5) ≤ 3 * R) :
    BadChildHyp C.P (C.tuned0 w).2 (C.tuned0 w).1 w.1 w.2 1 z0 R 3 1 := by
  obtain ⟨hadm, hD, -, -, -⟩ := C.root_point hP hL hq hw
  obtain ⟨hb, h3, h750, hg, hae, hsq⟩ := Params.root_geom hP hL hq hw
  have hadm' := hadm
  obtain ⟨hBy, hyQ, -, -, -, -⟩ := hadm'
  have hly := APAsymp.logy_ge hP hL hBy
  obtain ⟨hyexp, hy2, hu10, hulog⟩ := Params.Admissible.facts hP hL hadm
  have hl := hL.lam
  obtain ⟨hm8, e2, e1, hmU⟩ := Params.m_facts hP hL
  have m_e1 := e1
  have hU := hL.U
  have hy0 : (0 : ℝ) < ((C.tuned0 w).2 : ℝ) := by
    have : (0 : ℝ) < (2 : ℝ) ^ 100 := by positivity
    linarith
  have hlogy10 : (10 : ℝ) ≤ log ((C.tuned0 w).2 : ℝ) := by linarith
  have hu1 : 1 ≤ (C.tuned0 w).1 := by
    have : (1 : ℝ) ≤ ((C.tuned0 w).1 : ℝ) := by linarith
    exact_mod_cast this
  have hy1 : 1 ≤ (C.tuned0 w).2 := by
    have : (1 : ℝ) ≤ ((C.tuned0 w).2 : ℝ) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ 100 := one_le_pow₀ (by norm_num)
      linarith
    exact_mod_cast this
  have hε : exp (-29 * C.P.llN ^ 2) ≤ 1 / 100 :=
    le_trans (exp_neg_mul_sq_le_inv_10000 (by norm_num) hL.loglog) (by norm_num)
  have hLm0 : 0 ≤ L13 C.P.N (-1 / 5) := (exp_pos _).le
  obtain ⟨h1, h2⟩ := ap_window_width_bounds_three (Lm := L13 C.P.N (-1 / 5)) hD
      (exp_pos _).le hε hLm0 hz
    (Nat.cast_nonneg R) hRu hRl
  have hgcd : (Nat.gcd z0 3 : ℝ) ≤ 3 := by
    have h := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right z0 3)
    exact_mod_cast h
  have h3rpow := three_le_rpow_of_ten_le_log hy0 hlogy10
  have hN1 : (1 : ℝ) ≤ C.P.N := by
    have := hP.four_le_N
    have : (1 : ℕ) ≤ C.P.N := by omega
    exact_mod_cast this
  have hNpos : (0 : ℝ) < C.P.N := by linarith
  have hscale := hL.scales.1
  have haN : (w.1 : ℝ) ≤ C.P.N := by
    calc (w.1 : ℝ) ≤ exp (Lambda23 (C.P.N : ℝ) / 4) := hae
      _ ≤ exp (log (C.P.N : ℝ)) := exp_le_exp.2 (by
          have := mul_nonneg (sub_nonneg.2 hU) (show (0 : ℝ) ≤ Lambda23 (C.P.N : ℝ) by linarith)
          linarith only [this, hm8, hU, m_e1])
      _ = C.P.N := exp_log hNpos
  have haN' : w.1 ≤ (C.P.N : ℤ) := by exact_mod_cast haN
  -- numerics for the last two conjuncts
  have hε0 := (exp_pos (-29 * C.P.llN ^ 2)).le
  have hz1 := (abs_le.1 hz).1
  have hz2 := (abs_le.1 hz).2
  have hεD : exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d) ≤
      1 / 100 * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d) :=
    mul_le_mul_of_nonneg_right hε hD.le
  have hRpos : (0 : ℝ) < R := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    linarith
  have k14 : 2 * (3 : ℝ) * R ≤ (z0 : ℝ) / 2 := by linarith
  -- `z₀ ≤ 3.03 R e^{Λ_{1/3}/5}`
  have hE5 : exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) * exp (Lambda13 (C.P.N : ℝ) / 5) = 1 := by
    rw [← exp_add, show -1 / 5 * Lambda13 (C.P.N : ℝ) + Lambda13 (C.P.N : ℝ) / 5 = 0 by ring,
      exp_zero]
  have hLmdef : L13 C.P.N (-1 / 5) = exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) := rfl
  have hzLm : (z0 : ℝ) * exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) ≤ 3.03 * R := by
    have hLm0 : 0 ≤ exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) := (exp_pos _).le
    rw [hLmdef] at hRl
    have e1' : (z0 : ℝ) * exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) ≤
        (1 + 1 / 100) * ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d) *
          exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hLm0
    linarith only [e1', hRl]
  have hz3 : (z0 : ℝ) ≤ 3.03 * R * exp (Lambda13 (C.P.N : ℝ) / 5) := by
    have h5 := mul_le_mul_of_nonneg_right hzLm (exp_pos (Lambda13 (C.P.N : ℝ) / 5)).le
    have e : (z0 : ℝ) * exp (-1 / 5 * Lambda13 (C.P.N : ℝ)) * exp (Lambda13 (C.P.N : ℝ) / 5) =
        z0 := by rw [mul_assoc, hE5, mul_one]
    linarith
  have hbig : 20 * exp (Lambda13 (C.P.N : ℝ) / 5) ≤ exp (17 * Lambda13 (C.P.N : ℝ)) := by
    have e : exp (17 * Lambda13 (C.P.N : ℝ)) =
        exp (Lambda13 (C.P.N : ℝ) / 5) * exp (84 / 5 * Lambda13 (C.P.N : ℝ)) := by
      rw [← exp_add]; congr 1; ring
    rw [e]
    have h1 := add_one_le_exp (84 / 5 * Lambda13 (C.P.N : ℝ))
    have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos (Lambda13 (C.P.N : ℝ) / 5)).le
    have h3 := mul_le_mul_of_nonneg_left hl (exp_pos (Lambda13 (C.P.N : ℝ) / 5)).le
    linarith only [h2, h3, exp_pos (Lambda13 (C.P.N : ℝ) / 5)]
  have hyge : exp (17 * Lambda13 (C.P.N : ℝ)) ≤ ((C.tuned0 w).2 : ℝ) :=
    (le_log_iff_exp_le hy0).1 hly
  have k17 : 6 * (3 : ℝ) * ((z0 : ℝ) / (2 * 3 * (R : ℝ))) ≤ (((C.tuned0 w).2 : ℝ) / 2) ^ 1 := by
    have h6R : (0 : ℝ) < 2 * 3 * (R : ℝ) := by linarith
    have hq1 : (z0 : ℝ) / (2 * 3 * (R : ℝ)) ≤ 0.505 * exp (Lambda13 (C.P.N : ℝ) / 5) := by
      rw [div_le_iff₀ h6R]
      linarith [hz3]
    rw [pow_one]
    linarith only [hq1, hbig, hyge]
  unfold BadChildHyp
  refine ⟨hadm, by omega, haN', by omega, by omega, hg, ?_, le_refl 1, ?_, ?_,
    C.ap_pt hP hL hq hw hz,
    by norm_num, hR1, ?_, le_refl 1, by omega, ?_⟩
  · have hs : sqrt ((C.tuned0 w).2 : ℝ) ≤ (w.1 : ℝ) := by
      have ha0 : (0 : ℝ) < w.1 := by
        have : (0 : ℤ) < w.1 := by omega
        exact_mod_cast this
      exact Real.sqrt_le_iff.2 ⟨ha0.le, hsq _ hy1 hyQ⟩
    first
      | exact le_max_of_le_left hs
      | exact hs.trans (Int.cast_le.2 (le_max_left _ _))
  · rw [Nat.cast_one]; exact one_le_pow₀ hN1
  · refine le_min ?_ (hgcd.trans (h3rpow _ (by norm_num)))
    have : (3 : ℝ) ≤ C.P.B := by
      have := Params.B_ge hP hL
      have h2 : (2 : ℝ) ^ 100 ≤ C.P.B := by exact_mod_cast this
      have : (3 : ℝ) ≤ (2 : ℝ) ^ 100 := by norm_num
      linarith
    exact hgcd.trans this
  · exact_mod_cast k14
  · exact_mod_cast k17


/-! #### Evaluation data at `r = 0` -/

theorem PolyCtx.zero_mem_Bcore (C : PolyCtx) : (0 : C.Vec) ∈ C.Bcore := by
  classical
  unfold PolyCtx.Bcore
  rw [Finset.mem_filter]
  refine ⟨C.zero_mem_Bt, ?_⟩
  simp [PolyCtx.l1]

theorem EvalData.slice_zero_none {C : PolyCtx} (V : EvalData C) (hopt : V.opt = none)
    (w : Fin V.R → ℤ) : V.slice 0 w = C.Bt := by
  classical
  unfold EvalData.slice
  apply Finset.filter_true_of_mem
  intro c _
  refine ⟨fun s hs => absurd hs (Nat.not_lt_zero _), ?_⟩
  simp [EvalData.OptCond, hopt]

theorem EvalData.slice_zero_core {C : PolyCtx} (V : EvalData C) (hopt : V.opt = none)
    (w : Fin V.R → ℤ) : (V.slice 0 w ∩ C.Bcore).Nonempty :=
  ⟨0, Finset.mem_inter.2 ⟨by rw [V.slice_zero_none hopt w]; exact C.zero_mem_Bt,
    C.zero_mem_Bcore⟩⟩

/-- `V.Hyp` for an evaluation datum with no special prime and at most two points. -/
theorem PolyCtx.evalData_Hyp (C : PolyCtx) {R : ℕ} (hR : R ≤ 2) (v : Fin R → ℤ × ℤ)
    (hinj : ∀ s t, s ≠ t → (v s).1 * (v t).2 ≠ (v s).2 * (v t).1)
    (hpt : ∀ s, Int.gcd (v s).1 (v s).2 = 1 ∧ 3 * (v s).2 ≤ (v s).1 ∧ 1 ≤ (v s).2)
    (hprod : ((∏ s, (2 * (v s).1) : ℤ) : ℝ) ≤ L23 C.N 0.80)
    (hN : ∀ s, Int.gcd ((v s).1 * C.g₁ - (v s).2 * C.g₀) C.N = 1) :
    (⟨R, v, none⟩ : EvalData C).Hyp := by
  unfold EvalData.Hyp
  refine ⟨?_, hinj, fun s => ⟨(hpt s).1, (hpt s).2.1, ?_⟩, hprod, hN, ?_⟩
  · show R ≤ (C.P.J + 1) / 2 + 3
    omega
  · show 3 ≤ 3 * (v s).2
    have := (hpt s).2.2
    omega
  · intro q rq h
    first
      | exact absurd h (by simp)
      | cases h

/-- The product bound `∏ 2aₛ ≤ L_N(2/3, 0.80)` for at most two points with `a ≤ e^{Λ_{2/3}/4}`. -/
theorem prod_two_mul_le_exp_of_le {x y m : ℝ} (hm : 10 ^ 8 ≤ m) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxe : x ≤ exp (m / 4)) (hye : y ≤ exp (m / 4)) :
    2 * x * (2 * y) ≤ exp (0.80 * m) ∧ 2 * x ≤ exp (0.80 * m) := by
  have hxy : x * y ≤ exp (m / 4) * exp (m / 4) := mul_le_mul hxe hye (by linarith) (exp_pos _).le
  have e : exp (m / 4) * exp (m / 4) = exp (m / 2) := by rw [← exp_add]; congr 1; ring
  have h4 : 4 ≤ exp 3 := by linarith [add_one_le_exp (3 : ℝ)]
  have h5 : exp 3 * exp (m / 2) ≤ exp (0.80 * m) := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  have h6 : 1 ≤ exp (m / 2) := one_le_exp (by linarith)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h4 (exp_pos (m / 2)).le]
  · have h7 : x ≤ exp (m / 4) * exp (m / 4) := by
      have : 1 ≤ exp (m / 4) := one_le_exp (by linarith)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 (exp_pos (m / 2)).le]


/-- `w̃_{y,u}(n) = 0` if a prime `q > y` divides `n`. -/
theorem wt_eq_zero_of_prime_dvd {y u q : ℕ} (hq : q.Prime) (hqy : y < q) (n : ℤ) (hdvd :
    (q : ℤ) ∣ n) :
    wt y u n = 0 := by
  unfold wt
  split_ifs with hn
  · have h0 : weight y u n.toNat = 0 := by
      unfold weight
      rw [Finset.card_eq_zero]
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨h1, h2, h3⟩ := Weight.mem_reps.1 hx
      have hdn : q ∣ n.toNat := by
        have : (q : ℤ) ∣ (n.toNat : ℤ) := by rw [Int.toNat_of_nonneg hn.le]; exact hdvd
        exact_mod_cast this
      rw [← h3] at hdn
      rcases (Nat.Prime.dvd_mul hq).1 hdn with h | h
      · have hm := Weight.mem_ints.1 h1
        have hpos : 0 < x.1 := by omega
        have := Nat.le_of_dvd hpos h
        omega
      · obtain ⟨i, -, hi⟩ := (hq.prime.dvd_finsetProd_iff _).1 h
        have hp := Weight.mem_primes.1 (h2 i)
        have := (Nat.prime_dvd_prime_iff_eq hq hp.1).1 hi
        omega
    rw [h0]; simp
  · rfl

/-- `x² ≤ e^{x/200}` for `x ≥ 10⁶`. -/
theorem sq_le_exp_div_200 {x : ℝ} (hx : (10 : ℝ) ^ 6 ≤ x) : x ^ 2 ≤ exp (x / 200) :=
  sq_le_exp_div (by norm_num) (by norm_num at hx ⊢; linarith)

/-- **Box parameters, general shift** (PDF p. 37): for `‖sh v‖_∞ ≤ K W₀` on the box
`[−W₀,W₀]^{n+1}`, `W₀ ≈ e^{−32ℓ²} W/((d+1)Λ₀ K)`, `Δ = K W₀`, `R_min = ⌊e^{−32ℓ²} W₀ aⁿ⌋`. -/
theorem PolyCtx.boxPar_exists (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N)
    {a b : ℤ} (hb : 0 < b) (h3 : 3 * b ≤ a) (hg : Int.gcd a b = 1) (ha750 : 750 ≤ a)
    (hae : (a : ℝ) ≤ exp (Lambda23 (C.P.N : ℝ) / 4))
    (n K : ℕ) (hn1 : 1 ≤ n) (hnd : n ≤ C.P.d) (hK1 : 1 ≤ K)
    (hKe : (K : ℝ) ≤ exp (Lambda23 (C.P.N : ℝ) / 2))
    (sh : (Fin (n + 1) → ℤ) → C.Vec)
    (hsh : ∀ W₀ : ℕ, ∀ v ∈ boxZ n W₀, C.linf (sh v) ≤ K * W₀) :
    ∃ W₀ Rmin : ℕ, C.BoxGeom n a (-b) W₀ Rmin (K * W₀) sh ∧
      (K : ℝ) * W₀ ≤ C.P.W * exp (-32 * C.P.llN ^ 2) ∧
      (C.P.W : ℝ) * exp (-32 * C.P.llN ^ 2) ≤
        2 * (((C.P.d : ℝ) + 1) * C.P.Λ0) * K * W₀ ∧
      (1 ≤ ((C.P.d : ℝ) + 1) * C.P.Λ0 ∧
        ((C.P.d : ℝ) + 1) * C.P.Λ0 ≤ 34 * exp (Lambda13 (C.P.N : ℝ) / 200)) ∧
      exp (-32 * C.P.llN ^ 2) * W₀ * (a : ℝ) ^ n ≤ 2 * Rmin ∧
      (∀ R : ℕ, R ≤ boxRn₀ n a (-b) W₀ →
        (R : ℝ) ≤ 3 / 2 * W₀ * (a : ℝ) ^ n) := by
  classical
  obtain ⟨hm8, e2, e1, hmU⟩ := Params.m_facts hP hL
  have hU := hL.U
  have hl := hL.lam
  have hll := hL.loglog
  have hlll := hL.lamloglog
  have hW := Params.W_ge hP hL
  obtain ⟨hd1, hd2⟩ := Params.d_near hP hL
  obtain ⟨hΛa, hΛb⟩ := abs_le.1 hP.Λ13h_near
  have hUl : Ups (C.P.N : ℝ) * log (log (C.P.N : ℝ)) = Lambda13 (C.P.N : ℝ) :=
    Ups_mul_loglog hL.one_lt_log
  have hllN : C.P.llN = log (log (C.P.N : ℝ)) := rfl
  set m := Lambda23 (C.P.N : ℝ) with hmdef
  set l3 := Lambda13 (C.P.N : ℝ) with hl3def
  set ℓ := log (log (C.P.N : ℝ)) with hℓdef
  set U := Ups (C.P.N : ℝ) with hUdef
  have hl3m : 10 ^ 6 * l3 ≤ m := by
    rw [e2]; nlinarith only [mul_nonneg (sub_nonneg.2 hU) (by linarith only [hl] : (0 : ℝ) ≤ l3)]
  have hsq : (10 : ℝ) ^ 4 ≤ (ℓ + 1) ^ 2 := by
    nlinarith only [mul_nonneg (by linarith only [hll] : (0 : ℝ) ≤ ℓ + 1 - 100)
      (by linarith only [hll] : (0 : ℝ) ≤ ℓ + 1 + 100)]
  have hl9 : (10 : ℝ) ^ 9 ≤ l3 := by linarith only [hlll, hsq]
  have hℓ1 : ℓ ^ 2 ≤ (ℓ + 1) ^ 2 := by nlinarith only [hll]
  have hℓ2 : ℓ ^ 2 ≤ l3 / 10 ^ 5 := by linarith only [hlll, hℓ1]
  have hℓ2m : 32 * ℓ ^ 2 ≤ m := by linarith only [hℓ2, hl3m, hl9]
  have hUl3 : U ≤ l3 := by
    nlinarith only [hUl, hll, hU,
      mul_nonneg (sub_nonneg.2 hll) (by linarith only [hU] : (0 : ℝ) ≤ U)]
  have hdl : (C.P.d : ℝ) + 1 ≤ l3 := by linarith only [hd2, hUl3, hU]
  have hdm : (C.P.d : ℝ) + 1 ≤ m := by linarith only [hdl, hl3m, hl9]
  have hnR : (n : ℝ) ≤ C.P.d := by exact_mod_cast hnd
  have hΛ0 : (C.P.Λ0 : ℝ) ≤ 34 * l3 := by
    have h1 : ((⌈32 * C.P.Λ13h⌉₊ : ℕ) : ℝ) < 32 * (C.P.Λ13h : ℝ) + 1 := by
      have := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ 32 * C.P.Λ13h by
        have : (0 : ℝ) ≤ 32 * (C.P.Λ13h : ℝ) := by linarith only [hΛa, hΛb, hl]
        exact_mod_cast this)
      exact_mod_cast this
    have h2 : (C.P.Λ0 : ℝ) = ((⌈32 * C.P.Λ13h⌉₊ : ℕ) : ℝ) := rfl
    rw [h2]; linarith only [h1, hΛa, hΛb, hl]
  have hΛ0pos : 1 ≤ C.P.Λ0 := by
    unfold Params.Λ0
    apply Nat.one_le_iff_ne_zero.2
    have : 0 < ⌈32 * C.P.Λ13h⌉₊ := Nat.ceil_pos.2 (by
      have : (0 : ℝ) < 32 * (C.P.Λ13h : ℝ) := by linarith only [hΛa, hΛb, hl]
      exact_mod_cast this)
    omega
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = ((C.P.d : ℝ) + 1) * C.P.Λ0 := ⟨_, rfl⟩
  have hΛ0r : (1 : ℝ) ≤ C.P.Λ0 := by exact_mod_cast hΛ0pos
  have hT1 : 1 ≤ T := by
    rw [hTdef]
    have h1 : (1 : ℝ) ≤ (C.P.d : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) C.P.d]
    nlinarith only [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hΛ0r), h1, hΛ0r]
  have hTpos : 0 < T := by linarith only [hT1]
  have hTle : T ≤ 34 * exp (l3 / 200) := by
    have h1 := sq_le_exp_div_200 (show (10 : ℝ) ^ 6 ≤ l3 by linarith only [hl9])
    have h2 : ((C.P.d : ℝ) + 1) * C.P.Λ0 ≤ l3 * (34 * l3) :=
      mul_le_mul hdl hΛ0 (Nat.cast_nonneg _) (by linarith only [hl9])
    rw [hTdef]
    have h3 : l3 * (34 * l3) = 34 * l3 ^ 2 := by ring
    linarith only [h1, h2, h3]
  have hK1r : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hKpos : (0 : ℝ) < K := by linarith only [hK1r]
  have hTK1 : 1 ≤ T * K := by
    have := mul_le_mul hT1 hK1r zero_le_one (by linarith only [hT1] : (0 : ℝ) ≤ T)
    linarith only [this]
  have hTKpos : 0 < T * K := by linarith only [hTK1]
  have hTKne : T * (K : ℝ) ≠ 0 := hTKpos.ne'
  have hWpos : (0 : ℝ) < C.P.W := lt_of_lt_of_le (exp_pos _) hW
  have he32 : exp (-32 * ℓ ^ 2) ≤ 1 / 8 :=
    le_trans (exp_neg_mul_sq_le_inv_10000 (by norm_num) hll) (by norm_num)
  have he32pos : 0 < exp (-32 * ℓ ^ 2) := exp_pos _
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) / (T * K) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by
    rw [hVdef]; exact div_nonneg (mul_nonneg hWpos.le he32pos.le) hTKpos.le
  have hVT : V * (T * K) = (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) := (eq_div_iff hTKne).1 hVdef
  have hV7 : exp (7 * m) ≤ V := by
    refine le_of_mul_le_mul_right ?_ hTKpos
    rw [hVT]
    have h1 : exp (7 * m) * (T * K) ≤ exp (7 * m + 33 + l3 / 200 + m / 2) := by
      have h34 : 34 * exp (l3 / 200) ≤ exp 33 * exp (l3 / 200) :=
        mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (33 : ℝ)]) (exp_pos _).le
      have hTK : T * K ≤ (exp 33 * exp (l3 / 200)) * exp (m / 2) :=
        mul_le_mul (hTle.trans h34) hKe hKpos.le (by positivity)
      calc exp (7 * m) * (T * K) ≤ exp (7 * m) * ((exp 33 * exp (l3 / 200)) * exp (m / 2)) :=
            mul_le_mul_of_nonneg_left hTK (exp_pos _).le
        _ = exp (7 * m + 33 + l3 / 200 + m / 2) := by
            rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
    have h2 : exp (7 * m + 33 + l3 / 200 + m / 2) ≤ exp (7.995 * m) * exp (-32 * ℓ ^ 2) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith only [hl3m, hℓ2, hl9])
    have h3 : exp (7.995 * m) * exp (-32 * ℓ ^ 2) ≤ (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) :=
      mul_le_mul_of_nonneg_right hW he32pos.le
    linarith only [h1, h2, h3]
  have hexp7 : 7 * m + 1 ≤ exp (7 * m) := add_one_le_exp (7 * m)
  have hV2 : 2 ≤ V := by linarith only [hV7, hexp7, hm8]
  obtain ⟨W₀, hW₀def⟩ : ∃ W₀ : ℕ, W₀ = ⌊V⌋₊ := ⟨_, rfl⟩
  have hW₀le : (W₀ : ℝ) ≤ V := by rw [hW₀def]; exact Nat.floor_le hV0
  have hW₀gt : V < (W₀ : ℝ) + 1 := by rw [hW₀def]; exact Nat.lt_floor_add_one V
  have hW₀ge : V / 2 ≤ (W₀ : ℝ) := by linarith only [hW₀gt, hV2]
  have hW₀7 : exp (7 * m) / 2 ≤ (W₀ : ℝ) := by linarith only [hW₀ge, hV7]
  have hW₀pos : (0 : ℝ) < W₀ := by linarith only [hW₀ge, hV2]
  have hW₀1 : 1 ≤ W₀ := by
    have : (1 : ℝ) ≤ W₀ := by linarith only [hW₀ge, hV2]
    exact_mod_cast this
  -- `K W₀ ≤ W e^{−32ℓ²}`, `W e^{−32ℓ²} ≤ 2 T K W₀`
  have hKW : (K : ℝ) * W₀ ≤ (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) := by
    have h1 : (K : ℝ) ≤ T * K := by
      linarith only [mul_le_mul_of_nonneg_right hT1 hKpos.le]
    have h2 : (K : ℝ) * W₀ ≤ (T * K) * V :=
      mul_le_mul h1 hW₀le hW₀pos.le hTKpos.le
    linarith only [h2, hVT]
  have hWe : (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) ≤ 2 * T * K * W₀ := by
    rw [← hVT]
    linarith only [mul_le_mul_of_nonneg_right
      (show V ≤ 2 * (W₀ : ℝ) by linarith only [hW₀ge]) hTKpos.le]
  -- the point `a`
  have ha0 : (0 : ℝ) < a := by
    have : (0 : ℤ) < a := by omega
    exact_mod_cast this
  have hAd1 : (1 : ℝ) ≤ (a : ℝ) ^ n := by
    have : (1 : ℝ) ≤ a := by
      have : (1 : ℤ) ≤ a := by omega
      exact_mod_cast this
    exact one_le_pow₀ this
  have hAdnn : (0 : ℝ) ≤ (a : ℝ) ^ n := by linarith only [hAd1]
  have hmax : max |a| |-b| = a := by
    rw [abs_of_pos (by omega : (0 : ℤ) < a), abs_neg, abs_of_pos hb]
    exact max_eq_left (by omega)
  have hexpm : m + 1 ≤ exp m := add_one_le_exp m
  have hd_exp : (n : ℝ) + 1 ≤ exp m := by linarith only [hexpm, hdm, hnR]
  have ha_exp : (a : ℝ) ≤ exp m := hae.trans (exp_le_exp.2 (by linarith only [hm8]))
  have hda : 4 * (n : ℝ) * a ≤ V / 2 := by
    have h1 : (n : ℝ) ≤ exp m := by linarith only [hd_exp]
    have h3 : 4 * (n : ℝ) * a ≤ 4 * (exp m * exp m) := by
      have := mul_le_mul h1 ha_exp ha0.le (exp_pos _).le
      linarith only [this]
    have h4 : 4 * (exp m * exp m) * 2 ≤ exp (7 * m) := by
      have e1' : exp (7 * m) = exp m * exp m * exp (5 * m) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      have e2' : 8 ≤ exp (5 * m) := by have := add_one_le_exp (5 * m); linarith only [this, hm8]
      rw [e1']
      linarith only [mul_le_mul_of_nonneg_left e2' (mul_pos (exp_pos m) (exp_pos m)).le]
    linarith only [h3, h4, hV7]
  obtain ⟨hRn1, hRn2⟩ := boxRn₀_neg_bounds n (by omega : (0 : ℤ) < a) hb h3 W₀
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = exp (-32 * ℓ ^ 2) * W₀ * (a : ℝ) ^ n := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hxdef]; exact mul_nonneg (mul_nonneg he32pos.le hW₀pos.le) hAdnn
  obtain ⟨Rmin, hRmindef⟩ : ∃ Rmin : ℕ, Rmin = ⌊x⌋₊ := ⟨_, rfl⟩
  have hRle : (Rmin : ℝ) ≤ x := by rw [hRmindef]; exact Nat.floor_le hx0
  have hRgt : x < (Rmin : ℝ) + 1 := by rw [hRmindef]; exact Nat.lt_floor_add_one x
  have hxW : 2 ≤ exp (-32 * ℓ ^ 2) * (W₀ : ℝ) := by
    have h1 : exp (-m) * (exp (7 * m) / 2) ≤ exp (-32 * ℓ ^ 2) * (W₀ : ℝ) :=
      mul_le_mul (exp_le_exp.2 (by linarith only [hℓ2m])) hW₀7 (by positivity) (exp_pos _).le
    have h2 : exp (-m) * exp (7 * m) = exp (6 * m) := by
      rw [← exp_add]; congr 1; ring
    have h3 := add_one_le_exp (6 * m)
    linarith only [h1, h2, h3, hl3m, hl9]
  have hx2 : 2 ≤ x := by
    rw [hxdef]
    linarith only [mul_le_mul hxW hAd1 zero_le_one
      (by linarith only [hxW] : (0 : ℝ) ≤ exp (-32 * ℓ ^ 2) * W₀)]
  have hxle : x ≤ (W₀ : ℝ) * (a : ℝ) ^ n := by
    rw [hxdef]
    have h1 : exp (-32 * ℓ ^ 2) ≤ 1 := by linarith only [he32]
    linarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg hW₀pos.le hAdnn)]
  have hRmin1 : 1 ≤ Rmin := by
    rw [hRmindef]; exact Nat.le_floor (by push_cast; linarith only [hx2])
  have hRminRn : Rmin ≤ boxRn₀ n a (-b) W₀ := by
    have : (Rmin : ℝ) ≤ (boxRn₀ n a (-b) W₀ : ℝ) := by linarith only [hRle, hxle, hRn1]
    exact_mod_cast this
  have h4da : 4 * (n : ℤ) * max |a| |-b| ≤ (W₀ : ℤ) := by
    rw [hmax]
    have : 4 * (n : ℝ) * a ≤ W₀ := by linarith only [hda, hW₀ge]
    exact_mod_cast this
  have hη : boxEta n a (-b) W₀ ≤ 2 * exp (-3 * m) := by
    unfold boxEta
    rw [hmax, div_le_iff₀ hW₀pos]
    have h9 : (9 : ℝ) ≤ exp m := by linarith only [hexpm, hm8]
    have h1' : (n : ℝ) ≤ exp m := by linarith only [hd_exp]
    have hA : 9 * (n : ℝ) ≤ exp m * exp m :=
      mul_le_mul h9 h1' (Nat.cast_nonneg _) (exp_pos m).le
    have hB : 9 * (n : ℝ) * ((n : ℝ) + 1) ≤ exp m * exp m * exp m :=
      mul_le_mul hA hd_exp (by positivity) (by positivity)
    have hC : 9 * (n : ℝ) * ((n : ℝ) + 1) * a ≤ exp m * exp m * exp m * exp m :=
      mul_le_mul hB ha_exp ha0.le (by positivity)
    have hexp4 : exp m * exp m * exp m * exp m = exp (-3 * m) * exp (7 * m) := by
      rw [← exp_add, ← exp_add, ← exp_add, ← exp_add]; congr 1; ring
    linarith only [hC, hexp4, mul_le_mul_of_nonneg_left hW₀7 (exp_pos (-3 * m)).le]
  have hρ : boxRho n a (-b) W₀ Rmin ≤ exp (-32 * ℓ ^ 2) + exp (-7 * m) := by
    unfold boxRho
    rw [hmax, div_le_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hW₀pos) (pow_pos ha0 _))]
    have h2W : exp (7 * m) ≤ 2 * (W₀ : ℝ) := by linarith only [hW₀7]
    have h1 : exp (7 * m) ≤ 2 * (W₀ : ℝ) * (a : ℝ) ^ n := by
      linarith only [h2W, mul_le_mul_of_nonneg_left hAd1
        (by linarith only [hW₀pos] : (0 : ℝ) ≤ 2 * (W₀ : ℝ))]
    have hone : 1 ≤ exp (-7 * m) * (2 * (W₀ : ℝ) * (a : ℝ) ^ n) := by
      calc (1 : ℝ) = exp (-7 * m) * exp (7 * m) := by
            rw [← exp_add, show -7 * m + 7 * m = 0 by ring, exp_zero]
        _ ≤ exp (-7 * m) * (2 * (W₀ : ℝ) * (a : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    rw [hxdef] at hRle
    linarith only [hRle, hone]
  have h12 : 12 * exp (-3 * m) ≤ exp (-32 * ℓ ^ 2) := by
    have h1 : 12 * exp (-3 * m) ≤ exp 12 * exp (-3 * m) :=
      mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (12 : ℝ)]) (exp_pos _).le
    have h2 : exp 12 * exp (-3 * m) ≤ exp (-32 * ℓ ^ 2) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith only [hℓ2, hl3m, hl9])
    linarith only [h1, h2]
  have h7m : exp (-7 * m) ≤ exp (-3 * m) := exp_le_exp.2 (by linarith only [hm8])
  have h30 : 2 * exp (-32 * ℓ ^ 2) ≤ exp (-30 * ℓ ^ 2) := by
    have e1' : exp (-30 * ℓ ^ 2) = exp (2 * ℓ ^ 2) * exp (-32 * ℓ ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have e2' : 2 ≤ exp (2 * ℓ ^ 2) := by
      have := add_one_le_exp (2 * ℓ ^ 2); nlinarith only [this, hll, hsq]
    rw [e1']
    linarith only [mul_le_mul_of_nonneg_right e2' he32pos.le]
  have hbox : C.BoxGeom n a (-b) W₀ Rmin (K * W₀) sh := by
    unfold PolyCtx.BoxGeom
    refine ⟨hn1, by omega, by omega, ?_, h4da, hRmin1, hRminRn, ?_, ?_, ?_⟩
    · rw [Int.gcd_neg]; exact hg
    · unfold PolyCtx.BoxOK
      refine ⟨hsh W₀, Nat.mul_pos (by omega) (by omega), ?_, ?_⟩
      · have : (8 : ℝ) * ((K : ℝ) * W₀) ≤ C.P.W := by
          linarith only [hKW, mul_le_mul_of_nonneg_left he32 hWpos.le]
        exact_mod_cast this
      · rw [hllN, div_le_iff₀ hWpos, ← hTdef]
        push_cast
        have h2 : exp (-32 * ℓ ^ 2) ≤ exp (-31 * ℓ ^ 2) :=
          exp_le_exp.2 (by nlinarith only [sq_nonneg ℓ])
        have h3 : (C.P.W : ℝ) * exp (-32 * ℓ ^ 2) ≤ (C.P.W : ℝ) * exp (-31 * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hWpos.le
        have h1 : T * ((K : ℝ) * W₀) ≤ (T * K) * V := by
          have := mul_le_mul_of_nonneg_left hW₀le hTKpos.le
          linarith only [this]
        linarith only [h1, h3, hVT]
    · rw [hllN]
      linarith only [hη, hρ, h12, h7m, h30, he32pos]
    · have hL52 : L13 C.P.N (-5 / 2) = exp (-5 / 2 * l3) := rfl
      rw [hL52]
      have h1 : 2 * exp (-3 * m) ≤ exp (1 + -3 * m) := by
        rw [exp_add]
        exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (1 : ℝ)]) (exp_pos _).le
      have h2 : exp (1 + -3 * m) ≤ exp (-5 / 2 * l3) :=
        exp_le_exp.2 (by linarith only [hl3m, hl9])
      linarith only [h1, h2, hη]
  refine ⟨W₀, Rmin, hbox, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hllN]; exact hKW
  · rw [hllN]; rw [hTdef] at hWe; exact hWe
  · rw [← hTdef]; exact ⟨hT1, hTle⟩
  · rw [hllN]; rw [hxdef] at hx2 hRgt; linarith only [hx2, hRgt]
  · intro R hR
    have hRR : (R : ℝ) ≤ (boxRn₀ n a (-b) W₀ : ℝ) := by exact_mod_cast hR
    linarith only [hRn2, hRR]


/-! #### Pair geometry: the determinant `b₂a₁ − a₂b₁`, slope bins, the shift `pairSh` -/

theorem natAbs_cast_eq_abs (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- A point of `R_{q₀}` lies in the lattice: `q ∣ a − r·b`. -/
theorem Params.Rq0_dvd {P : Params} {g₀ g₁ q : ℕ} {w : ℤ × ℤ} (hw : w ∈ P.Rq0 g₀ g₁ q) :
    (q : ℤ) ∣ w.1 - (rrat g₀ g₁ q : ℤ) * w.2 := by
  classical
  have h1 := (Finset.mem_filter.1 hw).1
  have h2 := (Finset.mem_filter.1 h1).1
  exact (Finset.mem_filter.1 h2).2

/-- `q₀ ∣ b₂a₁ − a₂b₁` for two points of `R_{q₀}`. -/
theorem Params.Rq0_det_dvd {P : Params} {g₀ g₁ q : ℕ} {w₁ w₂ : ℤ × ℤ}
    (hw₁ : w₁ ∈ P.Rq0 g₀ g₁ q) (hw₂ : w₂ ∈ P.Rq0 g₀ g₁ q) :
    (q : ℤ) ∣ w₂.2 * w₁.1 - w₂.1 * w₁.2 := by
  obtain ⟨k₁, hk₁⟩ := Params.Rq0_dvd hw₁
  obtain ⟨k₂, hk₂⟩ := Params.Rq0_dvd hw₂
  exact ⟨w₂.2 * k₁ - w₁.2 * k₂, by linear_combination w₂.2 * hk₁ - w₁.2 * hk₂⟩

/-- Sharper facts about a root: `a ≤ 8b` and `a ≤ e^{ln q₀/2 + 2Λ_{1/3} + 2}`. -/
theorem Params.root_fst_upper_bounds {P : Params} (hP : P.Spec) (hL : LargeN P.N) {g₀ g₁ q₀ : ℕ}
    (hq : q₀ ∈ P.goodRootPrimes g₀ g₁) {w : ℤ × ℤ} (hw : w ∈ P.Rq0 g₀ g₁ q₀) :
    (w.1 : ℝ) ≤ 8 * w.2 ∧
      (w.1 : ℝ) ≤ exp (log (q₀ : ℝ) / 2 + 2 * Lambda13 (P.N : ℝ) + 2) := by
  obtain ⟨hB, hg, hq1, hq2⟩ := Params.Rq0_facts hq hw
  obtain ⟨hBq, hlq1, hlq2⟩ := top_range hP hL hq1 hq2
  obtain ⟨h1, h2, h3, h4⟩ := box_facts hB
  obtain ⟨ha0, ha', hla1, hla2⟩ := a_log hP hL hBq hq2 hB
  exact ⟨by linarith, (log_le_iff_le_exp ha0).1 hla2⟩

/-- `M_bins ≤ e^{0.191 Λ_{1/3}}` and `M_bins > 0`. -/
theorem Params.Mbins_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    (0 : ℝ) < P.Mbins ∧ (P.Mbins : ℝ) ≤ exp (0.191 * Lambda13 (P.N : ℝ)) := by
  have hw := expWin_bounds hP.Mbins_win
  obtain ⟨hΛa, hΛb⟩ := abs_le.1 hP.Λ13h_near
  have hl := hL.lam
  have e0 : exp (19 / 100 * (P.Λ13h : ℝ)) ≤ exp (19 / 100 * (Lambda13 (P.N : ℝ) + 1)) :=
    exp_le_exp.2 (by linarith)
  have e1 : (1 : ℝ) ≤ exp (19 / 100 * (P.Λ13h : ℝ)) := one_le_exp (by linarith)
  have e2 : exp (19 / 100 * (Lambda13 (P.N : ℝ) + 1)) * 3 ≤ exp (0.191 * Lambda13 (P.N : ℝ)) := by
    have : exp (19 / 100 * (Lambda13 (P.N : ℝ) + 1)) * exp 2 ≤
        exp (0.191 * Lambda13 (P.N : ℝ)) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    have h3 : (3 : ℝ) ≤ exp 2 := by linarith [add_one_le_exp (2 : ℝ)]
    nlinarith [exp_pos (19 / 100 * (Lambda13 (P.N : ℝ) + 1))]
  constructor
  · have : (0 : ℝ) < P.Mbins := by
      have h4 : (4 : ℝ) ≤ exp (19 / 100 * (P.Λ13h : ℝ)) := by
        have := add_one_le_exp (19 / 100 * (P.Λ13h : ℝ)); nlinarith
      linarith [hw.1]
    exact this
  · linarith [hw.2, e0, e1, e2]

/-- Non-adjacent slope bins force a large determinant. -/
theorem le_abs_det_of_not_adjBins {b₁ b₂ r₁ r₂ M : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hM : 0 < M)
    (hr₁ : 3 ≤ r₁) (hr₂ : 3 ≤ r₂)
    (hna : ¬ (⌊(r₁ - 3) * M / 5⌋₊ ≤ ⌊(r₂ - 3) * M / 5⌋₊ + 1 ∧
      ⌊(r₂ - 3) * M / 5⌋₊ ≤ ⌊(r₁ - 3) * M / 5⌋₊ + 1)) :
    5 * (b₁ * b₂) ≤ M * |b₂ * (r₁ * b₁) - (r₂ * b₂) * b₁| := by
  have hx₁ : 0 ≤ (r₁ - 3) * M / 5 := by
    have := mul_nonneg (sub_nonneg.2 hr₁) hM.le; linarith
  have hx₂ : 0 ≤ (r₂ - 3) * M / 5 := by
    have := mul_nonneg (sub_nonneg.2 hr₂) hM.le; linarith
  have f1 := Nat.floor_le hx₁
  have f2 := Nat.floor_le hx₂
  have g1 := Nat.lt_floor_add_one ((r₁ - 3) * M / 5)
  have g2 := Nat.lt_floor_add_one ((r₂ - 3) * M / 5)
  have hbb : 0 < b₁ * b₂ := mul_pos hb₁ hb₂
  have hdet : b₂ * (r₁ * b₁) - (r₂ * b₂) * b₁ = (b₁ * b₂) * (r₁ - r₂) := by ring
  rw [hdet, abs_mul, abs_of_pos hbb]
  have key : ∀ ρ σ : ℝ, ∀ F₁ F₂ : ℕ, F₂ + 1 < F₁ → (F₁ : ℝ) ≤ (ρ - 3) * M / 5 →
      (σ - 3) * M / 5 < (F₂ : ℝ) + 1 → 5 ≤ M * (ρ - σ) := by
    intro ρ σ F₁ F₂ h h1 h2
    have : (F₂ : ℝ) + 1 + 1 ≤ F₁ := by exact_mod_cast h
    nlinarith
  by_cases hc : ⌊(r₂ - 3) * M / 5⌋₊ + 1 < ⌊(r₁ - 3) * M / 5⌋₊
  · have := key r₁ r₂ _ _ hc f1 g2
    have h2 : 5 ≤ M * |r₁ - r₂| := by
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (r₁ - r₂)) hM.le]
    nlinarith [mul_le_mul_of_nonneg_left h2 hbb.le]
  · have hc' : ⌊(r₁ - 3) * M / 5⌋₊ + 1 < ⌊(r₂ - 3) * M / 5⌋₊ := by
      by_contra h
      exact hna ⟨by omega, by omega⟩
    have h5 : 5 ≤ M * (r₂ - r₁) := by
      have := key r₂ r₁ _ _ hc' f2 g1
      nlinarith
    have h2 : 5 ≤ M * |r₁ - r₂| := by
      nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (r₁ - r₂)) hM.le]
    nlinarith [mul_le_mul_of_nonneg_left h2 hbb.le]

/-- `q₀`-free determinant data for a pair of distinct points of `R_{q₀}`: `pairM = q₀ · 3t` with
`t ≥ 1`, `3t ≤ e^{4Λ_{1/3}+4}`, and `pairM ≤ a₁a₂`. -/
theorem PolyCtx.pair_t (C : PolyCtx) (hP : C.P.Spec) (hL : LargeN C.P.N) {q₀ : ℕ}
    (hq : q₀ ∈ C.P.goodRootPrimes C.g₀ C.g₁) {w₁ w₂ : ℤ × ℤ}
    (hw₁ : w₁ ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (hw₂ : w₂ ∈ C.P.Rq0 C.g₀ C.g₁ q₀) (hne : w₁ ≠ w₂) :
    ∃ t : ℕ, 0 < t ∧ pairM w₁ w₂ = q₀ * (3 * t) ∧
      (3 * t : ℝ) ≤ exp (4 * Lambda13 (C.P.N : ℝ) + 4) ∧
      (pairM w₁ w₂ : ℝ) ≤ (w₁.1 : ℝ) * w₂.1 ∧
      (pairM w₁ w₂ : ℝ) ≤ exp (Lambda23 (C.P.N : ℝ) / 2) := by
  obtain ⟨hb1, h31, h7501, hg1, hae1, -⟩ := Params.root_geom hP hL hq hw₁
  obtain ⟨hb2, h32, h7502, hg2, hae2, -⟩ := Params.root_geom hP hL hq hw₂
  obtain ⟨-, -, hq1, hq2⟩ := Params.Rq0_facts hq hw₁
  obtain ⟨-, e1a⟩ := Params.root_fst_upper_bounds hP hL hq hw₁
  obtain ⟨-, e2a⟩ := Params.root_fst_upper_bounds hP hL hq hw₂
  have hqpos : (0 : ℝ) < q₀ := by
    have : (0 : ℝ) < C.P.Q0 := by
      have := (Params.Q0_facts hP hL).1; linarith
    have h2 : (C.P.Q0 : ℝ) < 2 * q₀ := by exact_mod_cast hq1
    linarith
  have hcross : w₁.1 * w₂.2 ≠ w₁.2 * w₂.1 := by
    intro h
    apply hne
    exact Params.eq_of_cross_eq_zero (by omega) (by omega) (by omega) (by omega) hg1 hg2
      (by linarith)
  have hdet0 : w₂.2 * w₁.1 - w₂.1 * w₁.2 ≠ 0 := by
    intro h; apply hcross; linarith
  obtain ⟨k, hk⟩ := Params.Rq0_det_dvd hw₁ hw₂
  have hk0 : k ≠ 0 := by
    rintro rfl; apply hdet0; simpa using hk
  refine ⟨k.natAbs, Int.natAbs_pos.2 hk0, ?_, ?_, ?_, ?_⟩
  · unfold pairM
    have hq0 : ((q₀ : ℤ)).natAbs = q₀ := by simp
    rw [hk, Int.natAbs_mul, hq0]; ring
  · -- `3t ≤ e^{4l+4}`
    have hrealdet : ((q₀ : ℝ)) * (k.natAbs : ℝ) = |(w₂.2 : ℝ) * w₁.1 - w₂.1 * w₁.2| := by
      have h : ((w₂.2 * w₁.1 - w₂.1 * w₁.2 : ℤ) : ℝ) = (q₀ : ℝ) * k := by
        rw [hk, Int.cast_mul, Int.cast_natCast]
      push_cast at h
      rw [h, abs_mul, abs_of_pos hqpos, natAbs_cast_eq_abs]
    have hb1r : (3 : ℝ) * w₁.2 ≤ w₁.1 := by exact_mod_cast h31
    have hb2r : (3 : ℝ) * w₂.2 ≤ w₂.1 := by exact_mod_cast h32
    have hb1p : (0 : ℝ) < w₁.2 := by exact_mod_cast hb1
    have hb2p : (0 : ℝ) < w₂.2 := by exact_mod_cast hb2
    have ha1p : (0 : ℝ) < w₁.1 := by linarith
    have ha2p : (0 : ℝ) < w₂.1 := by linarith
    have hdb : |(w₂.2 : ℝ) * w₁.1 - w₂.1 * w₁.2| ≤ (w₁.1 : ℝ) * w₂.1 / 3 := by
      rw [abs_le]; constructor <;> nlinarith [mul_pos hb1p ha2p, mul_pos hb2p ha1p,
        mul_nonneg ha2p.le (sub_nonneg.2 hb1r), mul_nonneg ha1p.le (sub_nonneg.2 hb2r)]
    have hprod : (w₁.1 : ℝ) * w₂.1 ≤ exp (log (q₀ : ℝ) + (4 * Lambda13 (C.P.N : ℝ) + 4)) := by
      have := mul_le_mul e1a e2a ha2p.le (exp_pos _).le
      rw [← exp_add] at this
      refine this.trans (le_of_eq ?_)
      congr 1; ring
    rw [exp_add, exp_log hqpos] at hprod
    have hE := exp_pos (4 * Lambda13 (C.P.N : ℝ) + 4)
    have : (q₀ : ℝ) * (3 * (k.natAbs : ℝ)) ≤ (q₀ : ℝ) * exp (4 * Lambda13 (C.P.N : ℝ) + 4) := by
      nlinarith
    exact le_of_mul_le_mul_left this hqpos
  · -- `pairM ≤ a₁a₂`
    have hb1r : (3 : ℝ) * w₁.2 ≤ w₁.1 := by exact_mod_cast h31
    have hb2r : (3 : ℝ) * w₂.2 ≤ w₂.1 := by exact_mod_cast h32
    have hb1p : (0 : ℝ) < w₁.2 := by exact_mod_cast hb1
    have hb2p : (0 : ℝ) < w₂.2 := by exact_mod_cast hb2
    have ha1p : (0 : ℝ) < w₁.1 := by linarith
    have ha2p : (0 : ℝ) < w₂.1 := by linarith
    have hM : (pairM w₁ w₂ : ℝ) = 3 * |(w₂.2 : ℝ) * w₁.1 - w₂.1 * w₁.2| := by
      unfold pairM
      rw [Nat.cast_mul, natAbs_cast_eq_abs]
      (try push_cast)
      (try ring)
    rw [hM]
    have : |(w₂.2 : ℝ) * w₁.1 - w₂.1 * w₁.2| ≤ (w₁.1 : ℝ) * w₂.1 / 3 := by
      rw [abs_le]; constructor <;> nlinarith [mul_pos hb1p ha2p, mul_pos hb2p ha1p,
        mul_nonneg ha2p.le (sub_nonneg.2 hb1r), mul_nonneg ha1p.le (sub_nonneg.2 hb2r)]
    linarith
  · have hb1r : (3 : ℝ) * w₁.2 ≤ w₁.1 := by exact_mod_cast h31
    have hb2r : (3 : ℝ) * w₂.2 ≤ w₂.1 := by exact_mod_cast h32
    have hb1p : (0 : ℝ) < w₁.2 := by exact_mod_cast hb1
    have hb2p : (0 : ℝ) < w₂.2 := by exact_mod_cast hb2
    have ha1p : (0 : ℝ) < w₁.1 := by linarith
    have ha2p : (0 : ℝ) < w₂.1 := by linarith
    have hM : (pairM w₁ w₂ : ℝ) = 3 * |(w₂.2 : ℝ) * w₁.1 - w₂.1 * w₁.2| := by
      unfold pairM
      rw [Nat.cast_mul, natAbs_cast_eq_abs]
      (try push_cast)
      (try ring)
    have hdb : |(w₂.2 : ℝ) * w₁.1 - w₂.1 * w₁.2| ≤ (w₁.1 : ℝ) * w₂.1 / 3 := by
      rw [abs_le]; constructor <;> nlinarith [mul_pos hb1p ha2p, mul_pos hb2p ha1p,
        mul_nonneg ha2p.le (sub_nonneg.2 hb1r), mul_nonneg ha1p.le (sub_nonneg.2 hb2r)]
    have hp : (w₁.1 : ℝ) * w₂.1 ≤ exp (Lambda23 (C.P.N : ℝ) / 4) * exp (Lambda23 (C.P.N : ℝ) / 4) :=
      mul_le_mul hae1 hae2 ha2p.le (exp_pos _).le
    rw [← exp_add] at hp
    have : exp (Lambda23 (C.P.N : ℝ) / 4 + Lambda23 (C.P.N : ℝ) / 4) =
        exp (Lambda23 (C.P.N : ℝ) / 2) := by congr 1; ring
    rw [this] at hp
    rw [hM]; linarith

/-- `‖pairSh v‖_∞ ≤ (|a₂| + |b₂|) W₀` on the box. -/
theorem PolyCtx.pairSh_linf (C : PolyCtx) (w₁ w₂ : ℤ × ℤ) (n W₀ : ℕ) :
    ∀ v ∈ boxZ n W₀, C.linf (C.pairSh w₁ w₂ n v) ≤ (w₂.1.natAbs + w₂.2.natAbs) * W₀ := by
  intro v hv
  have hq : ∀ j, (extq v j).natAbs ≤ W₀ := by
    intro j
    unfold extq
    split_ifs with h
    · have := (Fintype.mem_piFinset.1 hv) ⟨j, h⟩
      rw [Finset.mem_Icc] at this; omega
    · simp
  have hσ : (pairSign w₁ w₂).natAbs = 1 := by
    unfold pairSign; split_ifs <;> simp
  unfold PolyCtx.linf
  refine Finset.sup_le fun i _ => ?_
  dsimp only [PolyCtx.pairSh, PolyCtx.dirVec]
  refine le_trans (Int.natAbs_sub_le _ _) ?_
  have h1 : (if 1 ≤ (i : ℕ) then pairSign w₁ w₂ * w₂.2 * extq v ((i : ℕ) - 1) else 0).natAbs ≤
      w₂.2.natAbs * W₀ := by
    split_ifs
    · rw [Int.natAbs_mul, Int.natAbs_mul, hσ, one_mul]; exact Nat.mul_le_mul_left _ (hq _)
    · simp
  have h2 : (if (i : ℕ) < n + 1 then pairSign w₁ w₂ * w₂.1 * extq v (i : ℕ) else 0).natAbs ≤
      w₂.1.natAbs * W₀ := by
    split_ifs
    · rw [Int.natAbs_mul, Int.natAbs_mul, hσ, one_mul]; exact Nat.mul_le_mul_left _ (hq _)
    · simp
  calc _ ≤ w₂.2.natAbs * W₀ + w₂.1.natAbs * W₀ := Nat.add_le_add h1 h2
    _ = (w₂.1.natAbs + w₂.2.natAbs) * W₀ := by ring

end IntegerFactorization
