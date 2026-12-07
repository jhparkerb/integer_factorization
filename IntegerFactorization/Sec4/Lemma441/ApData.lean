module

public import IntegerFactorization.Sec4.Lemma441.ShiftSetup

@[expose] public section

/-!
# Lemma 4.4(1), part 4: mass of products of linear forms and AP data helpers.
-/

namespace IntegerFactorization

open Real

/-! #### Helpers for the AP data at a point of the slice -/

theorem wt_zero_of_prime_dvd {y u : ℕ} (hy : 2 ^ 100 ≤ y) (hu : 10 ≤ u) {q : ℕ} (hq : q.Prime)
    (hyq : y < q) {n : ℤ} (h : (q : ℤ) ∣ n) : wt y u n = 0 := by
  by_contra hne
  have hpos : 0 < wt y u n := lt_of_le_of_ne (wt_nonneg y u n) (Ne.symm hne)
  have hn0 : 0 < n := by
    by_contra h'
    unfold wt at hpos
    rw [ite_eq_right h'] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hn0.le
  have hs := (lemma_3_5_1 y u N hy hu hpos).1
  have hqN : q ∣ N := Int.natCast_dvd_natCast.1 h
  have hN0 : N ≠ 0 := by omega
  have := hs q (Nat.mem_primeFactors.2 ⟨hq, hqN, hN0⟩)
  omega

/-- `K_ξ ≥ e^{29.9 (ln ln N)²}`. -/
theorem Params.Kξ_ge_exp {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    exp (29.9 * P.llN ^ 2) ≤ P.Kξ := by
  have hw := (Params.expWin_bounds hP.Kξ_win).1
  have h1 := abs_le.1 hP.L2h_err
  have h25 : ((2 : ℝ)⁻¹) ^ 25 ≤ 1 / 1000 := by norm_num
  have hll : (105 : ℝ) ≤ P.llN := hL.loglog
  have hllN : P.llN = log (log (P.N : ℝ)) := rfl
  have hL2 : P.llN - 1 / 1000 ≤ (P.L2h : ℝ) := by rw [hllN]; linarith [h1.1]
  have hsq : 29.99 * P.llN ^ 2 ≤ 30 * (P.L2h : ℝ) ^ 2 := by nlinarith
  have hexp : exp (29.99 * P.llN ^ 2) ≤ exp (30 * (P.L2h : ℝ) ^ 2) := exp_le_exp.2 hsq
  have e1 : exp (29.99 * P.llN ^ 2) = exp (29.9 * P.llN ^ 2) * exp (0.09 * P.llN ^ 2) := by
    rw [← exp_add]; congr 1; ring
  have e2 : (900 : ℝ) ≤ exp (0.09 * P.llN ^ 2) := by
    have := add_one_le_exp (0.09 * P.llN ^ 2); nlinarith
  have e3 : 1 ≤ exp (29.9 * P.llN ^ 2) := one_le_exp (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left e2 (exp_pos (29.9 * P.llN ^ 2)).le]

/-- `f_{c̃}` is `≈ M a^d` on `B_q`, for every `c̃ ∈ B̃` (the Archimedean part of Lemma 4.2(1)). -/
theorem f_bounds_of_mem_Bq : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ c ∈ C.Bt, ∀ q : ℕ, P.B < q → q ≤ P.Q0 → ∀ w ∈ P.Bq q,
      (P.M : ℝ) * (w.1 : ℝ) ^ P.d * (1 - 1 / P.Kξ) ≤ C.f c w.1 w.2 ∧
      (C.f c w.1 w.2 : ℝ) ≤ P.M * (w.1 : ℝ) ^ P.d * (1 + 2 / P.Kξ) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  intro C hCP hC c hc q hBq hqQ w hw
  subst hCP
  classical
  have hlast := C.coeff_last c
  have hcdi := abs_le.1 (C.abs_le_W_of_mem_Bt hc (Fin.last C.d))
  have hW := Params.W_ge hP hL
  have hW1 : (1 : ℝ) ≤ C.P.W := le_trans (one_le_exp (by
    obtain ⟨hm, -⟩ := Params.m_facts hP hL; linarith)) hW
  have hK0 : 0 < C.P.Kξ := by
    rcases Nat.eq_zero_or_pos C.P.Kξ with h | h
    · exfalso
      have : C.P.W = 0 := by simp [Params.W, h]
      have : (C.P.W : ℝ) = 0 := by exact_mod_cast this
      linarith
    · exact h
  have hK0r : (0 : ℝ) < C.P.Kξ := by exact_mod_cast hK0
  have hWM : (6 * C.P.Kξ * C.P.W : ℝ) ≤ C.P.M := by
    have := Nat.div_mul_le_self C.P.M (6 * C.P.Kξ)
    have : (C.P.W * (6 * C.P.Kξ) : ℕ) ≤ C.P.M := this
    have : ((C.P.W * (6 * C.P.Kξ) : ℕ) : ℝ) ≤ C.P.M := by exact_mod_cast this
    push_cast at this; linarith
  have hMK : 6 * (C.P.W : ℝ) ≤ C.P.M / C.P.Kξ := by
    rw [le_div_iff₀ hK0r]; linarith
  obtain ⟨ha1, ha2, hb1, hb2⟩ := Params.box_facts hw
  set a := (w.1 : ℝ)
  set b := (w.2 : ℝ)
  have hb0 : 0 ≤ b := by linarith
  have hba : 3 * b ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hlow := C.low_part_le hC.2.2.1 hc hb0 hba
  have hlowa := abs_le.1 hlow
  have hfr : (C.f c w.1 w.2 : ℝ) =
      ∑ i : Fin C.d, (C.coeff c i.castSucc : ℝ) * a ^ (i : ℕ) * b ^ (C.d - i) +
        (C.coeff c (Fin.last C.d) : ℝ) * a ^ C.d := by
    rw [C.f_split]; push_cast; rfl
  have hco1 : (C.P.M : ℝ) + 1 ≤ C.coeff c (Fin.last C.d) := by
    rw [hlast]; push_cast
    have : (-(C.P.W : ℝ)) ≤ c (Fin.last C.d) := hcdi.1
    linarith
  have hco2 : (C.coeff c (Fin.last C.d) : ℝ) ≤ C.P.M + 6 * C.P.W + 1 := by
    rw [hlast]; push_cast
    have : (c (Fin.last C.d) : ℝ) ≤ C.P.W := hcdi.2
    linarith
  have had : 0 ≤ a ^ C.d := pow_nonneg ha0 _
  have e1 : (C.P.M : ℝ) * a ^ C.d * (1 - 1 / C.P.Kξ) =
      C.P.M * a ^ C.d - C.P.M / C.P.Kξ * a ^ C.d := by ring
  have e2 : (C.P.M : ℝ) * a ^ C.d * (1 + 2 / C.P.Kξ) =
      C.P.M * a ^ C.d + 2 * (C.P.M / C.P.Kξ) * a ^ C.d := by ring
  have hW6 : 6 * (C.P.W : ℝ) * a ^ C.d ≤ C.P.M / C.P.Kξ * a ^ C.d :=
    mul_le_mul_of_nonneg_right hMK had
  have hWa : a ^ C.d ≤ C.P.W * a ^ C.d := le_mul_of_one_le_left had hW1
  have hc1 : (C.P.M + 1) * a ^ C.d ≤ (C.coeff c (Fin.last C.d) : ℝ) * a ^ C.d :=
    mul_le_mul_of_nonneg_right hco1 had
  have hc2 : (C.coeff c (Fin.last C.d) : ℝ) * a ^ C.d ≤ (C.P.M + 6 * C.P.W + 1) * a ^ C.d :=
    mul_le_mul_of_nonneg_right hco2 had
  rw [hfr, e1, e2]
  constructor <;> nlinarith

namespace PolyCtx

variable (C : PolyCtx)

theorem f_sub_dvd1 (c : C.Vec) (X X' Y : ℤ) :
    (X - X') ∣ C.f c X Y - C.f c X' Y := by
  unfold PolyCtx.f
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  have h := sub_dvd_pow_sub_pow X X' (i : ℕ)
  have e : C.coeff c i * X ^ (i : ℕ) * Y ^ (C.d - i) - C.coeff c i * X' ^ (i : ℕ) * Y ^ (C.d - i) =
      C.coeff c i * (X ^ (i : ℕ) - X' ^ (i : ℕ)) * Y ^ (C.d - i) := by ring
  rw [e]
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h _) _

theorem f_sub_dvd2 (c : C.Vec) (X Y Y' : ℤ) :
    (Y - Y') ∣ C.f c X Y - C.f c X Y' := by
  unfold PolyCtx.f
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  have h := sub_dvd_pow_sub_pow Y Y' (C.d - (i : ℕ))
  have e : C.coeff c i * X ^ (i : ℕ) * Y ^ (C.d - i) - C.coeff c i * X ^ (i : ℕ) * Y' ^ (C.d - i) =
      C.coeff c i * X ^ (i : ℕ) * (Y ^ (C.d - i) - Y' ^ (C.d - i)) := by ring
  rw [e]
  exact Dvd.dvd.mul_left h _

theorem f_smul (c : C.Vec) (t a b : ℤ) : C.f c (t * a) (t * b) = t ^ C.d * C.f c a b := by
  unfold PolyCtx.f
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (i : ℕ) ≤ C.d := Nat.lt_succ_iff.1 i.2
  have : t ^ C.d = t ^ (i : ℕ) * t ^ (C.d - (i : ℕ)) := by
    rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [this, mul_pow, mul_pow]
  ring

/-- If `g ∣ f(a,b)` and `g ∣ b'a − a'b` with `gcd(a,b) = 1`, then `g ∣ f(a',b')`. -/
theorem f_dvd_anc (c : C.Vec) {a b a' b' g : ℤ} (hab : IsCoprime a b)
    (hg1 : g ∣ C.f c a b) (hg2 : g ∣ b' * a - a' * b) : g ∣ C.f c a' b' := by
  have h1 : g ∣ b ^ C.d * C.f c a' b' := by
    have hd := C.f_sub_dvd1 c (b' * a) (b * a') (b' * b)
    have e1 : C.f c (b' * a) (b' * b) = b' ^ C.d * C.f c a b := C.f_smul c b' a b
    have e2 : C.f c (b * a') (b' * b) = b ^ C.d * C.f c a' b' := by
      rw [mul_comm b' b]; exact C.f_smul c b a' b'
    rw [e1, e2] at hd
    have hX : g ∣ b' * a - b * a' := by
      have : b' * a - b * a' = b' * a - a' * b := by ring
      rw [this]; exact hg2
    have h3 : g ∣ b' ^ C.d * C.f c a b := Dvd.dvd.mul_left hg1 _
    have h4 := dvd_sub h3 (dvd_trans hX hd)
    have : b' ^ C.d * C.f c a b - (b' ^ C.d * C.f c a b - b ^ C.d * C.f c a' b') =
        b ^ C.d * C.f c a' b' := by ring
    rwa [this] at h4
  have h2 : g ∣ a ^ C.d * C.f c a' b' := by
    have hd := C.f_sub_dvd2 c (a' * a) (a' * b) (a * b')
    have e1 : C.f c (a' * a) (a' * b) = a' ^ C.d * C.f c a b := C.f_smul c a' a b
    have e2 : C.f c (a' * a) (a * b') = a ^ C.d * C.f c a' b' := by
      rw [mul_comm a' a]; exact C.f_smul c a a' b'
    rw [e1, e2] at hd
    have hY : g ∣ a' * b - a * b' := by
      have : a' * b - a * b' = -(b' * a - a' * b) := by ring
      rw [this]; exact (dvd_neg).2 hg2
    have h3 : g ∣ a' ^ C.d * C.f c a b := Dvd.dvd.mul_left hg1 _
    have h4 := dvd_sub h3 (dvd_trans hY hd)
    have : a' ^ C.d * C.f c a b - (a' ^ C.d * C.f c a b - a ^ C.d * C.f c a' b') =
        a ^ C.d * C.f c a' b' := by ring
    rwa [this] at h4
  have hcop : IsCoprime (a ^ C.d) (b ^ C.d) := hab.pow
  obtain ⟨s, t, hst⟩ := hcop
  have : C.f c a' b' = s * (a ^ C.d * C.f c a' b') + t * (b ^ C.d * C.f c a' b') := by
    linear_combination (-(C.f c a' b')) * hst
  rw [this]
  exact dvd_add (Dvd.dvd.mul_left h2 _) (Dvd.dvd.mul_left h1 _)

end PolyCtx

theorem Delta_le {a b a' b' : ℤ} (hb : 0 ≤ b) (h : 3 * b ≤ a) (hb' : 0 ≤ b') (h' : 3 * b' ≤ a') :
    |b' * a - a' * b| ≤ a' * a := by
  have ha : 0 ≤ a := by linarith
  have ha' : 0 ≤ a' := by linarith
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg ha ha', mul_nonneg hb' ha, mul_nonneg ha' hb,
    mul_le_mul_of_nonneg_left h ha', mul_le_mul_of_nonneg_left h' ha]

/-- `Z ≥ M a^d/(2q)` has `ln Z ≥ 13.1 Λ_{2/3}`. -/
theorem Params.log_Z_ge {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hBq : P.B < q)
    (hqQ : q ≤ P.Q0) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {Z : ℝ}
    (hZ : (P.M : ℝ) * (w.1 : ℝ) ^ P.d / (2 * q) ≤ Z) : 13.1 * Lambda23 (P.N : ℝ) ≤ log Z := by
  obtain ⟨ha0, -, hla1, -⟩ := Params.a_log hP hL hBq hqQ hw
  obtain ⟨hLM1, -, -⟩ := Params.M_log hP hL
  obtain ⟨hd1, hd2⟩ := Params.d_near hP hL
  obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
  obtain ⟨-, -, hq2⟩ := Params.Q0_facts hP hL
  obtain ⟨hm, e2, -, hmU⟩ := Params.m_facts hP hL
  have hU := hL.U
  have hl := hL.lam
  have hMpos : (0 : ℝ) < P.M := by
    rcases Nat.eq_zero_or_pos P.M with h | h
    · rw [h] at hLM1; simp at hLM1; linarith
    · exact_mod_cast h
  have hq0 : (0 : ℝ) < q := lt_trans hB0 (by exact_mod_cast hBq)
  have hlqB : log (P.B : ℝ) ≤ log q := log_le_log hB0 (by exact_mod_cast hBq.le)
  have hlqQ : log (q : ℝ) ≤ log (P.Q0 : ℝ) := log_le_log hq0 (by exact_mod_cast hqQ)
  have hZpos : 0 < Z := lt_of_lt_of_le
    (div_pos (mul_pos hMpos (pow_pos ha0 _)) (by linarith)) hZ
  have hlogZ : log ((P.M : ℝ) * (w.1 : ℝ) ^ P.d / (2 * q)) =
      log P.M + P.d * log (w.1 : ℝ) - (log 2 + log q) := by
    rw [log_div (mul_pos hMpos (pow_pos ha0 _)).ne' (mul_pos (by norm_num) hq0).ne',
        log_mul hMpos.ne'
      (pow_pos ha0 _).ne', log_pow, log_mul (by norm_num) hq0.ne']
  have hlz := log_le_log (div_pos (mul_pos hMpos (pow_pos ha0 _)) (by linarith)) hZ
  rw [hlogZ] at hlz
  have hlog2 : log (2 : ℝ) ≤ 1 := by have := log_two_lt_d9; linarith
  have hla : 11 * Lambda13 (P.N : ℝ) - 17 ≤ log (w.1 : ℝ) := by linarith
  have hdpos : (0 : ℝ) ≤ P.d := by positivity
  have hLmLb : 10 ^ 6 * Lambda13 (P.N : ℝ) ≤ Lambda23 (P.N : ℝ) := by rw [e2]; nlinarith
  have h11 : (0 : ℝ) ≤ 11 * Lambda13 (P.N : ℝ) - 17 := by linarith
  have hp1 : (Ups (P.N : ℝ) / 2 - 2) * (11 * Lambda13 (P.N : ℝ) - 17) ≤
      P.d * (11 * Lambda13 (P.N : ℝ) - 17) := mul_le_mul_of_nonneg_right hd1 h11
  have hp2 : (P.d : ℝ) * (11 * Lambda13 (P.N : ℝ) - 17) ≤ P.d * log (w.1 : ℝ) :=
    mul_le_mul_of_nonneg_left hla hdpos
  nlinarith

theorem Params.m_le_QAP {P : Params} (hP : P.Spec) (hL : LargeN P.N) {y u z0 m : ℕ}
    (hadm : P.Admissible y u)
    (hlog : |4 * (u : ℝ) * (log y - κ0) - log (z0 : ℝ)| ≤ 1)
    (hz : 13.1 * Lambda23 (P.N : ℝ) ≤ log (z0 : ℝ)) (hm0 : 0 < m)
    (hm : (m : ℝ) ≤ exp (1.6 * Lambda23 (P.N : ℝ))) : m ≤ QAP y u := by
  obtain ⟨hB, hy4, hu1, hu2, -, -⟩ := hadm
  obtain ⟨-, -, hB0⟩ := Params.B_log hP hL
  obtain ⟨-, -, hq2⟩ := Params.Q0_facts hP hL
  obtain ⟨hmm, -, -, -⟩ := Params.m_facts hP hL
  have hyb0 : (0 : ℝ) < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hB0 _) hB
  have hκ : 0 ≤ κ0 := by
    unfold κ0; exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  unfold QAP x1
  apply Nat.le_floor
  have hxpos : (0 : ℝ) < ((y ^ u : ℕ) : ℝ) := by
    have : 0 < y := by exact_mod_cast hyb0
    exact_mod_cast pow_pos this _
  have hrhs : 0 < ((y ^ u : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * (y : ℝ) ^ (-(1 : ℝ) / 16) :=
    mul_pos (Real.rpow_pos_of_pos hxpos _) (Real.rpow_pos_of_pos hyb0 _)
  rw [← Real.log_le_log_iff hmpos hrhs, Real.log_mul (Real.rpow_pos_of_pos hxpos _).ne'
    (Real.rpow_pos_of_pos hyb0 _).ne', Real.log_rpow hxpos, Real.log_rpow hyb0]
  have hlogx : Real.log ((y ^ u : ℕ) : ℝ) = u * Real.log y := by
    push_cast; exact Real.log_pow _ _
  rw [hlogx]
  have hlm : log (m : ℝ) ≤ 1.6 * Lambda23 (P.N : ℝ) := (log_le_iff_le_exp hmpos).2 hm
  have hly : log (y : ℝ) ≤ log (P.Q0 : ℝ) := log_le_log hyb0 (by exact_mod_cast hy4)
  have hukap : 0 ≤ (u : ℝ) * κ0 := mul_nonneg hu0 hκ
  obtain ⟨hl1, hl2⟩ := abs_le.1 hlog
  nlinarith

namespace PolyCtx

variable (C : PolyCtx)

/-- `∏_t(2a*_t) · 2a ≤ L_N(2/3, 0.75)` for `a` the first coordinate of a point of `B_q`. -/
theorem anc_prod_le {D : NodeData} (hP : C.P.Spec) (hL : LargeN C.P.N)
    (hch : C.P.DescentChain) (hNH : C.NodeHyp D)
    {w : ℤ × ℤ} (hw : w ∈ C.P.Bq D.q) :
    ((((∏ t : Fin D.r, 2 * (D.astar t).1) * (2 * w.1) : ℤ)) : ℝ) ≤ L23 C.P.N 0.75 := by
  have hNH' := hNH
  obtain ⟨-, -, hqb, -, -, -, -, -⟩ := hNH
  obtain ⟨hBq1, hqQ⟩ := Params.bucket_range hP hL hqb
  have hEq1 := C.ev_Efun_pos hP hL hBq1 hqQ
  obtain ⟨c1, c2, c3, c4⟩ := C.ev_box_ints hw
  have hprodev := C.ev_prod_bound hP hL hch hNH' (e := 1) (by norm_num) (fun _ => w)
    (fun _ => ⟨by show 1 ≤ w.1; omega, c2⟩)
  have hheq : (∏ s : Fin (D.r + 1), 2 * (Fin.append D.astar (fun _ : Fin 1 => w) s).1 : ℤ) =
      (∏ t : Fin D.r, 2 * (D.astar t).1) * (2 * w.1) := by
    rw [Fin.prod_univ_add]
    simp [Fin.append_left, Fin.append_right]
  rw [hheq] at hprodev
  exact hprodev

end PolyCtx

/-- An AP-admissible pair has nonzero cross term `b₂a₁ − a₂b₁` (`E_q ≥ 1`, `M_pair > 0`). -/
theorem Params.APAdmissible.cross_ne {P : Params} {D : AncestorData} {w₁ w₂ : ℤ × ℤ}
    (hadm : P.APAdmissible D w₁ w₂) (hE1 : 1 ≤ P.Efun D.q) :
    w₂.2 * w₁.1 - w₂.1 * w₁.2 ≠ 0 := by
  intro h0
  have h1 := hadm.2.1
  have h2 : (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs = 0 := by
    have : w₂.2 * w₁.1 - w₁.2 * w₂.1 = 0 := by linarith
    rw [this]; rfl
  rw [h2] at h1
  have hMp : (0 : ℝ) < (Mpair P.N : ℝ) := by
    unfold Mpair; exact_mod_cast Nat.ceil_pos.2 (exp_pos _)
  have hEr : (1 : ℝ) ≤ P.Efun D.q := by exact_mod_cast hE1
  have : (0 : ℝ) < (P.Efun D.q : ℝ) ^ 2 / Mpair P.N := by positivity
  push_cast at h1
  exact absurd h1 (not_le.2 this)

/-- Takes `cross ≠ 0`, which AP-admissibility implies (`Params.APAdmissible.cross_ne`). -/
theorem lam_bounds : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ D A,
    C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, w₂.2 * w₁.1 - w₂.1 * w₁.2 ≠ 0 →
      0 < (C.lam D w₁ w₂).natAbs ∧
      ((C.lam D w₁ w₂).natAbs : ℝ) ≤ exp (1.6 * Lambda23 (P.N : ℝ)) ∧
      (D.q : ℤ) ∣ C.lam D w₁ w₂ := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, eventually_descentChain]
    with N hL hch28 P hPN hP C hCP D A hset w₁ hw₁ w₂ hw₂ hcross0
  subst hPN; subst hCP
  have hch : C.P.DescentChain := hch28 _ rfl hP
  obtain ⟨-, -, hNH, -, -, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨-, hqp, hqb, -, -, -, hr, -⟩ := hNH
  obtain ⟨hBq1, hqQ⟩ := Params.bucket_range hP hL hqb
  have hE1 := C.ev_Efun_pos hP hL hBq1 hqQ
  obtain ⟨hEq8, -, hbox⟩ := C.ev_anc_facts hP hL hNH'
  obtain ⟨hm, e2, -, -⟩ := Params.m_facts hP hL
  have hmem : ∀ w ∈ A, w ∈ C.P.latBoxPrim D.q D.rq := fun w hw => C.A_subset_latBoxPrim hcl hw
  have hBqA : ∀ w ∈ A, w ∈ C.P.Bq D.q := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw)).1).1
  obtain ⟨a1, a2, a3, a4⟩ := C.ev_box_ints (hBqA w₁ hw₁)
  obtain ⟨c1, c2, c3, c4⟩ := C.ev_box_ints (hBqA w₂ hw₂)
  have hΔ : ∀ w ∈ A, ∀ t : Fin D.r, 0 < D.anc.Δ t w := by
    intro w hw t
    have h1 := hcl.1 hw
    unfold Params.A0clean at h1
    have h2 := (Finset.mem_filter.1 h1).1
    unfold Params.Aalg at h2
    have h4 : (D.astar t).1 * (C.P.Efun D.q : ℤ) ≤ (C.P.Mwed : ℤ) * ((D.anc.Δ t w : ℕ) : ℤ) :=
      (((Finset.mem_filter.1 h2).2).2 t).1
    by_contra h0
    have h00 : D.anc.Δ t w = 0 := by omega
    rw [h00] at h4
    obtain ⟨b1, b2, b3, b4⟩ := hbox t
    have := hEq8 t
    have hpos : (0 : ℤ) < (D.astar t).1 := by omega
    have hEpos : (0 : ℤ) < (C.P.Efun D.q : ℤ) := by omega
    have := mul_pos hpos hEpos
    simp at h4
    nlinarith
  have hlam0 : C.lam D w₁ w₂ ≠ 0 := by
    unfold PolyCtx.lam
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) hcross0
    refine Finset.prod_ne_zero_iff.2 fun t _ => ?_
    have := hΔ w₁ hw₁ t
    unfold AncestorData.Δ at this
    exact Int.natAbs_pos.1 this
  refine ⟨Int.natAbs_pos.2 hlam0, ?_, ?_⟩
  · -- size
    obtain ⟨P1, hP1⟩ : ∃ P1 : ℤ, P1 = ∏ t : Fin D.r, (D.astar t).1 := ⟨_, rfl⟩
    have hP1pos : 0 ≤ P1 := by
      rw [hP1]
      exact Finset.prod_nonneg fun t _ => by
        obtain ⟨b1, b2, b3, b4⟩ := hbox t; have := hEq8 t; omega
    have hEr : (C.P.Efun D.q : ℤ) ^ D.r ≤ P1 := by
      rw [hP1]
      calc (C.P.Efun D.q : ℤ) ^ D.r = ∏ _t : Fin D.r, (C.P.Efun D.q : ℤ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun t _ => by positivity) (fun t _ => by
          obtain ⟨b1, b2, b3, b4⟩ := hbox t; have := hEq8 t; omega)
    have hpow : w₁.1 ^ D.r ≤ P1 :=
      (pow_le_pow_left₀ (by omega) a2 _).trans hEr
    have hΔprod : (∏ t : Fin D.r, |(D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2|) ≤
        P1 * w₁.1 ^ D.r := by
      rw [hP1]
      calc _ ≤ ∏ t : Fin D.r, ((D.astar t).1 * w₁.1) :=
            Finset.prod_le_prod₀ (fun t _ => abs_nonneg _) (fun t _ => by
              obtain ⟨b1, b2, b3, b4⟩ := hbox t; have := hEq8 t
              exact Delta_le (by omega) (by omega) (by omega) (by omega))
        _ = _ := by rw [Finset.prod_mul_distrib]; simp
    have hcross : |w₂.2 * w₁.1 - w₂.1 * w₁.2| ≤ w₂.1 * w₁.1 :=
      Delta_le (a := w₁.1) (b := w₁.2) (a' := w₂.1) (b' := w₂.2) (by omega) (by omega)
        (by omega) (by omega)
    have hlamabs : |C.lam D w₁ w₂| = 3 * (∏ t : Fin D.r,
        |(D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2|) * |w₂.2 * w₁.1 - w₂.1 * w₁.2| := by
      unfold PolyCtx.lam
      rw [abs_mul, abs_mul, Finset.abs_prod]
      norm_num
    have hprodnn : 0 ≤ ∏ t : Fin D.r, |(D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2| :=
      Finset.prod_nonneg fun _ _ => abs_nonneg _
    have hstep1 : |C.lam D w₁ w₂| ≤ 3 * (P1 * w₁.1 ^ D.r) * (w₂.1 * w₁.1) := by
      rw [hlamabs]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hΔprod (by norm_num)) hcross (abs_nonneg _)
        (mul_nonneg (by norm_num) (mul_nonneg hP1pos (pow_nonneg (by omega) _)))
    have ha1' : w₁.1 ≤ 2 * w₂.1 := by omega
    have hstep2 : 3 * (P1 * w₁.1 ^ D.r) * (w₂.1 * w₁.1) ≤ 6 * (P1 * w₂.1) ^ 2 := by
      have h1 : 3 * (P1 * w₁.1 ^ D.r) ≤ 3 * (P1 * P1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hP1pos) (by norm_num)
      have h2 : w₂.1 * w₁.1 ≤ w₂.1 * (2 * w₂.1) :=
        mul_le_mul_of_nonneg_left ha1' (by omega)
      have h3 := mul_le_mul h1 h2 (by nlinarith) (by positivity)
      nlinarith [h3]
    have hX : P1 * w₂.1 ≤ (∏ t : Fin D.r, 2 * (D.astar t).1) * (2 * w₂.1) := by
      have e : (∏ t : Fin D.r, 2 * (D.astar t).1) = 2 ^ D.r * P1 := by
        rw [hP1, Finset.prod_mul_distrib]; simp
      rw [e]
      have h2r : (1 : ℤ) ≤ 2 ^ D.r := one_le_pow₀ (by norm_num)
      have : 0 ≤ P1 * w₂.1 := mul_nonneg hP1pos (by omega)
      nlinarith
    have hXr := C.anc_prod_le hP hL hch hNH' (hBqA w₂ hw₂)
    have hXZ : (((P1 * w₂.1 : ℤ)) : ℝ) ≤ exp (0.75 * Lambda23 (C.P.N : ℝ)) := by
      have : (((P1 * w₂.1 : ℤ)) : ℝ) ≤
          ((((∏ t : Fin D.r, 2 * (D.astar t).1) * (2 * w₂.1) : ℤ)) : ℝ) :=
        by exact_mod_cast hX
      exact this.trans hXr
    have hXnn : (0 : ℝ) ≤ (((P1 * w₂.1 : ℤ)) : ℝ) := by
      have : 0 ≤ P1 * w₂.1 := mul_nonneg hP1pos (by omega)
      exact_mod_cast this
    have hlamZ : (|C.lam D w₁ w₂| : ℤ) ≤ 6 * (P1 * w₂.1) ^ 2 := hstep1.trans hstep2
    have hlamR : ((C.lam D w₁ w₂).natAbs : ℝ) ≤ 6 * ((((P1 * w₂.1 : ℤ)) : ℝ)) ^ 2 := by
      have h1 : ((C.lam D w₁ w₂).natAbs : ℝ) = ((|C.lam D w₁ w₂| : ℤ) : ℝ) := by
        rw [← Int.natCast_natAbs, Int.cast_natCast]
      rw [h1]
      exact_mod_cast hlamZ
    have h6 : (6 : ℝ) ≤ exp (0.1 * Lambda23 (C.P.N : ℝ)) := by
      have := add_one_le_exp (0.1 * Lambda23 (C.P.N : ℝ)); linarith
    calc ((C.lam D w₁ w₂).natAbs : ℝ) ≤ 6 * ((((P1 * w₂.1 : ℤ)) : ℝ)) ^ 2 := hlamR
      _ ≤ 6 * (exp (0.75 * Lambda23 (C.P.N : ℝ))) ^ 2 := by gcongr
      _ = 6 * exp (1.5 * Lambda23 (C.P.N : ℝ)) := by
          rw [← exp_nat_mul]; congr 2; push_cast; ring
      _ ≤ exp (0.1 * Lambda23 (C.P.N : ℝ)) * exp (1.5 * Lambda23 (C.P.N : ℝ)) :=
          mul_le_mul_of_nonneg_right h6 (exp_pos _).le
      _ = exp (1.6 * Lambda23 (C.P.N : ℝ)) := by rw [← exp_add]; congr 1; ring
  · unfold PolyCtx.lam
    refine dvd_mul_of_dvd_right ?_ _
    have hlatw : ∀ w ∈ A, (D.q : ℤ) ∣ w.1 - (D.rq : ℤ) * w.2 := fun w hw =>
      (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw)).1).2
    have h1 := hlatw w₁ hw₁
    have h2 := hlatw w₂ hw₂
    have : w₂.2 * w₁.1 - w₂.1 * w₁.2 =
        w₂.2 * (w₁.1 - (D.rq : ℤ) * w₁.2) - w₁.2 * (w₂.1 - (D.rq : ℤ) * w₂.2) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

theorem nat_gcd_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℕ) (g : ℕ)
    (hg : 0 < g) : Nat.gcd g (∏ i ∈ s, x i) ≤ ∏ i ∈ s, Nat.gcd g (x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have h1 := gcd_mul_dvd_mul_gcd g (x j) (∏ i ∈ s, x i)
    have hpos : 0 < Nat.gcd g (x j) * Nat.gcd g (∏ i ∈ s, x i) :=
      Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hg) (Nat.gcd_pos_of_pos_left _ hg)
    exact (Nat.le_of_dvd hpos h1).trans (Nat.mul_le_mul_left _ ih)

/-- `g ∣ A * B` gives `g ≤ B · ∏ gcd(g, x_t)` when `A = ∏ x_t`. -/
theorem nat_le_of_dvd_prod_mul {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℕ) {g B : ℕ}
    (hg : 0 < g) (hB : 0 < B) (h : g ∣ (∏ i ∈ s, x i) * B) :
    g ≤ B * ∏ i ∈ s, Nat.gcd g (x i) := by
  have h1 : Nat.gcd g ((∏ i ∈ s, x i) * B) = g := Nat.gcd_eq_left h
  have h2 : Nat.gcd g ((∏ i ∈ s, x i) * B) ∣ Nat.gcd g (∏ i ∈ s, x i) * Nat.gcd g B :=
    gcd_mul_dvd_mul_gcd g (∏ i ∈ s, x i) B
  rw [h1] at h2
  have hpos : 0 < Nat.gcd g (∏ i ∈ s, x i) * Nat.gcd g B :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hg) (Nat.gcd_pos_of_pos_left _ hg)
  have h3 := Nat.le_of_dvd hpos h2
  have h4 : Nat.gcd g B ≤ B := Nat.le_of_dvd hB (Nat.gcd_dvd_right _ _)
  have h5 := nat_gcd_prod_le s x g hg
  calc g ≤ Nat.gcd g (∏ i ∈ s, x i) * Nat.gcd g B := h3
    _ ≤ (∏ i ∈ s, Nat.gcd g (x i)) * B := Nat.mul_le_mul h5 h4
    _ = _ := by ring

theorem Params.Egcd_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    (P.Egcd : ℝ) ≤ exp ((log (P.N : ℝ) + 1) ^ ((1 : ℝ) / 4) + 3) := by
  have hEg := (Params.expWin_bounds hP.Egcd_win).2
  have hLq := abs_le.1 hP.L1qh_err
  have hL1 := abs_le.1 hP.L1h_near
  have hη : (2 : ℝ)⁻¹ ^ 20 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hlogN := hL.logN
  have hL1h0 : (0 : ℝ) ≤ P.L1h := by linarith
  have hq : (P.L1h : ℝ) ^ ((1 : ℝ) / 4) ≤ (log (P.N : ℝ) + 1) ^ ((1 : ℝ) / 4) :=
    rpow_le_rpow hL1h0 (by linarith) (by norm_num)
  have hq0 : (1 : ℝ) ≤ (P.L1h : ℝ) ^ ((1 : ℝ) / 4) :=
    one_le_rpow (by linarith) (by norm_num)
  refine hEg.trans ((two_exp_add_one_le (by linarith)).trans (exp_le_exp.2 ?_))
  linarith

/-- Takes `cross ≠ 0`, which AP-admissibility implies (`Params.APAdmissible.cross_ne`).
The conclusion is `≤ min B y^{3/10}`, as the paper
states (`g_AP ≤ L_N(1/3,4.02) ≤ min(B, y^{3/10})`); needed by Lemma 3.6(3) in `E_sk`. -/
theorem gcd_Z0c_mAPs_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, w₂.2 * w₁.1 - w₂.1 * w₁.2 ≠ 0 → ∀ s : Bool,
      ∀ c ∈ C.sl D s, 0 < C.Z0c D w₁ s c →
      ¬ ((D.q : ℤ) ∣ C.Z0c D w₁ s c ∧ (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ)) →
      ((Nat.gcd (C.Z0c D w₁ s c).toNat (C.mAPs D w₁ w₂ s) : ℕ) : ℝ) ≤
        min (C.P.B : ℝ) (((C.tn D w₁ s).2 : ℝ) ^ ((3 : ℝ) / 10)) := by
  classical
  have H := lam_bounds.and ((latBoxPrim_card_ν_tn_bounds hC).and (EvParams.of_eventually
    (Φ := fun P => LargeN P.N ∧ 165 * (log (log (P.N : ℝ)) + 2) ^ 3 *
        ((log (P.N : ℝ) + 1) ^ ((1 : ℝ) / 4) + 1) ≤ Lambda13 (P.N : ℝ)) (by
      filter_upwards [eventually_LargeN,
        eventually_loglog_cube_mul_log_quarter_le 165 (by norm_num)] with N hL hc P hPN _
      subst hPN; exact ⟨hL, hc⟩)))
  refine H.mono ?_
  rintro P hP ⟨hls, hnu, hL, hcube⟩ C hCP D A hset w₁ hw₁ w₂ hw₂ hcr0 s c hc hZpos hbad
  subst hCP
  obtain ⟨hlampos, -, hqlam⟩ := hls C rfl D A hset w₁ hw₁ w₂ hw₂ hcr0
  obtain ⟨-, -, hnu3⟩ := hnu C rfl D A hset
  obtain ⟨hHyp, -, hNH, -, -, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨-, hqp, hqb, -, -, -, hr, hall, -⟩ := hNH
  obtain ⟨hBq1, hqQ⟩ := Params.bucket_range hP hL hqb
  have hE1 := C.ev_Efun_pos hP hL hBq1 hqQ
  obtain ⟨hEq8, -, hbox⟩ := C.ev_anc_facts hP hL hNH'
  have hmem : ∀ w ∈ A, w ∈ C.P.latBoxPrim D.q D.rq := fun w hw => C.A_subset_latBoxPrim hcl hw
  have hBqA : ∀ w ∈ A, w ∈ C.P.Bq D.q := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw)).1).1
  have hg1 : Int.gcd w₁.1 w₁.2 = 1 := (Finset.mem_filter.1 (hmem w₁ hw₁)).2
  obtain ⟨a1, a2, a3, a4⟩ := C.ev_box_ints (hBqA w₁ hw₁)
  obtain ⟨c1, c2, c3, c4⟩ := C.ev_box_ints (hBqA w₂ hw₂)
  have hqpos : 0 < D.q := hqp.pos
  -- `Q_n`, `F`
  obtain ⟨Qn, hFQ, hlamQ, -⟩ : ∃ Qn : ℕ, (Qn : ℤ) * C.Z0c D w₁ s c = C.f c w₁.1 w₁.2 ∧
      (Qn : ℤ) * C.lamS D w₁ w₂ s = C.lam D w₁ w₂ ∧ (Qn = D.q ∨ Qn = 1) := by
    cases s
    · exact ⟨1, by simp [PolyCtx.Z0c], by simp [PolyCtx.lamS], Or.inr rfl⟩
    · refine ⟨D.q, ?_, ?_, Or.inl rfl⟩
      · have := C.sl_dvd D hc (hmem w₁ hw₁)
        simp only [PolyCtx.Z0c, ite_true]
        exact Int.mul_ediv_cancel' this
      · simp only [PolyCtx.lamS, ite_true]
        exact Int.mul_ediv_cancel' hqlam
  have hz0Z : (((C.Z0c D w₁ s c).toNat : ℕ) : ℤ) = C.Z0c D w₁ s c :=
    Int.toNat_of_nonneg hZpos.le
  have hz0pos : 0 < (C.Z0c D w₁ s c).toNat := by omega
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd (C.Z0c D w₁ s c).toNat (C.mAPs D w₁ w₂ s) := ⟨_, rfl⟩
  rw [← hg]
  have hgpos : 0 < g := by rw [hg]; exact Nat.gcd_pos_of_pos_left _ hz0pos
  have hgz : (g : ℤ) ∣ C.Z0c D w₁ s c := by
    rw [← hz0Z, hg]; exact Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
  have hgm : g ∣ C.mAPs D w₁ w₂ s := by rw [hg]; exact Nat.gcd_dvd_right _ _
  have hgF : (g : ℤ) ∣ C.f c w₁.1 w₁.2 := by rw [← hFQ]; exact Dvd.dvd.mul_left hgz _
  have hq_g : ¬ D.q ∣ g := fun h =>
    hbad ⟨dvd_trans (Int.natCast_dvd_natCast.2 h) hgz,
      Int.natCast_dvd_natCast.2 (dvd_trans h hgm)⟩
  have h3_g : ¬ 3 ∣ g := by
    intro h
    have hd : 2 ≤ C.d := by have := (Params.dJ hP hL).1; show 2 ≤ C.P.d; omega
    refine C.not_three_dvd_f hHyp hd c hg1 ?_
    have : ((3 : ℕ) : ℤ) ∣ (g : ℤ) := Int.natCast_dvd_natCast.2 h
    exact dvd_trans (by exact_mod_cast this) hgF
  -- divisibility of `∏ Δ · cr`
  have hcross_dvd : (D.q : ℤ) ∣ w₂.2 * w₁.1 - w₂.1 * w₁.2 := by
    have hlatw : ∀ w ∈ A, (D.q : ℤ) ∣ w.1 - (D.rq : ℤ) * w.2 := fun w hw =>
      (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw)).1).2
    have h1 := hlatw w₁ hw₁
    have h2 := hlatw w₂ hw₂
    have : w₂.2 * w₁.1 - w₂.1 * w₁.2 =
        w₂.2 * (w₁.1 - (D.rq : ℤ) * w₁.2) - w₁.2 * (w₂.1 - (D.rq : ℤ) * w₂.2) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  obtain ⟨crZ, hcr⟩ := hcross_dvd
  obtain ⟨ProdZ, hProdZ⟩ : ∃ ProdZ : ℤ, ProdZ = ∏ t : Fin D.r,
      ((D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2) := ⟨_, rfl⟩
  have hlam_eq : C.lam D w₁ w₂ = 3 * (D.q * (ProdZ * crZ)) := by
    unfold PolyCtx.lam
    rw [← hProdZ, hcr]; ring
  have hglamS : (g : ℤ) ∣ C.lamS D w₁ w₂ s := Int.natCast_dvd.2 hgm
  have hglam : (g : ℤ) ∣ C.lam D w₁ w₂ := by
    rw [← hlamQ]; exact Dvd.dvd.mul_left hglamS _
  have hc3 : IsCoprime (g : ℤ) 3 := by
    have : Nat.Coprime g 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3_g).symm
    exact_mod_cast Nat.isCoprime_iff_coprime.2 this
  have hcq : IsCoprime (g : ℤ) (D.q : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hqp).2 hq_g).symm
  have hgPC : (g : ℤ) ∣ ProdZ * crZ := by
    rw [hlam_eq] at hglam
    exact hcq.dvd_of_dvd_mul_left (hc3.dvd_of_dvd_mul_left hglam)
  have hcr0 : crZ ≠ 0 := by
    intro h0
    have : C.lam D w₁ w₂ = 0 := by rw [hlam_eq, h0]; ring
    rw [this] at hlampos
    simp at hlampos
  have hgNat : g ∣ (∏ t : Fin D.r, D.anc.Δ t w₁) * crZ.natAbs := by
    have h1 := Int.natCast_dvd.1 hgPC
    rw [Int.natAbs_mul, hProdZ, Int.natAbs_prod] at h1
    exact h1
  have hBpos : 0 < crZ.natAbs := Int.natAbs_pos.2 hcr0
  have hgle := nat_le_of_dvd_prod_mul (Finset.univ : Finset (Fin D.r)) (fun t => D.anc.Δ t w₁)
    hgpos hBpos hgNat
  -- each gcd is at most `E_gcd`
  have hAalg : ∀ t : Fin D.r, Nat.gcd (D.anc.Δ' t w₁) (D.anc.ystar t) ≤ C.P.Egcd := by
    intro t
    have h1 := hcl.1 hw₁
    unfold Params.A0clean at h1
    have h2 := (Finset.mem_filter.1 h1).1
    unfold Params.Aalg at h2
    exact (((Finset.mem_filter.1 h2).2).2 t).2.1
  have hyv : ∀ t : Fin D.r, (C.f c (D.astar t).1 (D.astar t).2).natAbs ∣ D.anc.ystar t := by
    intro t
    cases s
    · have hc' : c ∈ C.sliceO D := hc
      have := (Finset.mem_filter.1 hc').2 t
      rw [this, Int.natAbs_natCast]
      exact Dvd.intro_left _ rfl
    · have hc' : c ∈ C.sliceS D := hc
      have := ((Finset.mem_filter.1 hc').2.1) t
      rw [this, Int.natAbs_natCast]
      exact Dvd.intro _ rfl
  have hgcdt : ∀ t : Fin D.r, Nat.gcd g (D.anc.Δ t w₁) ≤ C.P.Egcd := by
    intro t
    obtain ⟨h, hh⟩ : ∃ h, h = Nat.gcd g (D.anc.Δ t w₁) := ⟨_, rfl⟩
    rw [← hh]
    have hhg : h ∣ g := by rw [hh]; exact Nat.gcd_dvd_left _ _
    have hhΔ : h ∣ D.anc.Δ t w₁ := by rw [hh]; exact Nat.gcd_dvd_right _ _
    have hhF : (h : ℤ) ∣ C.f c w₁.1 w₁.2 :=
      dvd_trans (Int.natCast_dvd_natCast.2 hhg) hgF
    have hhΔZ : (h : ℤ) ∣ (D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2 :=
      Int.natCast_dvd.2 hhΔ
    have hab : IsCoprime w₁.1 w₁.2 := Int.isCoprime_iff_gcd_eq_one.2 hg1
    have hhy := C.f_dvd_anc c hab hhF hhΔZ
    have hhy' : h ∣ D.anc.ystar t :=
      dvd_trans (Int.natCast_dvd.1 hhy) (hyv t)
    have hqh : ¬ D.q ∣ h := fun hq => hq_g (dvd_trans hq hhg)
    have hcop : Nat.Coprime h (D.q ^ ((D.anc.Δ t w₁).factorization D.q)) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hqp).2 hqh).symm
    have hΔdec : D.q ^ ((D.anc.Δ t w₁).factorization D.q) * D.anc.Δ' t w₁ = D.anc.Δ t w₁ :=
      Nat.ordProj_mul_ordCompl_eq_self _ _
    have hhΔ' : h ∣ D.anc.Δ' t w₁ := by
      rw [← hΔdec] at hhΔ
      exact Nat.Coprime.dvd_of_dvd_mul_left hcop hhΔ
    have hyspos : 0 < D.anc.ystar t := by
      have h1 := (hall t).2.2.2.2.2.1
      have h2 := (hall t).2.2.2.2.2.2.2.1
      show 0 < D.yS t * D.yO t
      exact Nat.mul_pos (by omega) (by omega)
    have hdg : h ∣ Nat.gcd (D.anc.Δ' t w₁) (D.anc.ystar t) := Nat.dvd_gcd hhΔ' hhy'
    exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hyspos) hdg).trans (hAalg t)
  have hprodle : ∏ t : Fin D.r, Nat.gcd g (D.anc.Δ t w₁) ≤ C.P.Egcd ^ D.r := by
    calc _ ≤ ∏ _t : Fin D.r, C.P.Egcd := Finset.prod_le_prod (fun t _ => hgcdt t)
      _ = _ := by simp
  have hgB : g ≤ crZ.natAbs * C.P.Egcd ^ D.r :=
    hgle.trans (Nat.mul_le_mul_left _ hprodle)
  -- numerics
  obtain ⟨hBlog, -, hB0⟩ := Params.B_log hP hL
  obtain ⟨-, hE2', -⟩ := Params.E_log hP hL hBq1 hqQ
  have hadm1 := (hnu3 w₁ (hmem w₁ hw₁) s).1
  have hyB : (C.P.B : ℝ) ^ (0.99 : ℝ) ≤ ((C.tn D w₁ s).2 : ℝ) := hadm1.1
  have hy3 : ((C.P.B : ℝ) ^ (0.99 : ℝ)) ^ ((3 : ℝ) / 10) ≤
      ((C.tn D w₁ s).2 : ℝ) ^ ((3 : ℝ) / 10) :=
    rpow_le_rpow (rpow_nonneg hB0.le _) hyB (by norm_num)
  have hBy : exp (0.297 * log (C.P.B : ℝ)) =
      ((C.P.B : ℝ) ^ (0.99 : ℝ)) ^ ((3 : ℝ) / 10) := by
    rw [← rpow_mul hB0.le, rpow_def_of_pos hB0]; congr 1; ring
  -- `|cr| ≤ E²/q`
  have hcrabs : (D.q : ℝ) * (crZ.natAbs : ℝ) ≤ (C.P.Efun D.q : ℝ) ^ 2 := by
    have h1 : |w₂.2 * w₁.1 - w₂.1 * w₁.2| ≤ w₂.1 * w₁.1 :=
      Delta_le (a := w₁.1) (b := w₁.2) (a' := w₂.1) (b' := w₂.2) (by omega) (by omega)
        (by omega) (by omega)
    rw [hcr, abs_mul] at h1
    have h2 : (D.q : ℤ) * (crZ.natAbs : ℤ) ≤ w₂.1 * w₁.1 := by
      have : |(D.q : ℤ)| = D.q := abs_of_nonneg (by positivity)
      rw [this] at h1
      rwa [Int.natCast_natAbs]
    have h3 : w₂.1 * w₁.1 ≤ (C.P.Efun D.q : ℤ) * (C.P.Efun D.q : ℤ) :=
      mul_le_mul c2 a2 (by omega) (by omega)
    have h4 : (D.q : ℤ) * (crZ.natAbs : ℤ) ≤ (C.P.Efun D.q : ℤ) ^ 2 := by
      nlinarith only [h2, h3]
    exact_mod_cast h4
  have hEq : (C.P.Efun D.q : ℝ) ^ 2 ≤ D.q * exp (4 * Lambda13 (C.P.N : ℝ) + 4) := by
    have hE0 : (0 : ℝ) < C.P.Efun D.q := by
      have : (0 : ℝ) < ((C.P.Efun D.q : ℕ) : ℝ) := by exact_mod_cast hE1
      exact this
    have hq0r : (0 : ℝ) < D.q := by exact_mod_cast hqpos
    calc (C.P.Efun D.q : ℝ) ^ 2 = exp (log (C.P.Efun D.q : ℝ)) ^ 2 := by rw [exp_log hE0]
      _ = exp (2 * log (C.P.Efun D.q : ℝ)) := by rw [← exp_nat_mul]; norm_num
      _ ≤ exp (log (D.q : ℝ) + (4 * Lambda13 (C.P.N : ℝ) + 4)) :=
          exp_le_exp.2 (by linarith only [hE2'])
      _ = _ := by rw [exp_add, exp_log hq0r]
  have hBle : (crZ.natAbs : ℝ) ≤ exp (4 * Lambda13 (C.P.N : ℝ) + 4) := by
    have hq0r : (0 : ℝ) < D.q := by exact_mod_cast hqpos
    have := hcrabs.trans hEq
    exact le_of_mul_le_mul_left this hq0r
  have hEgcd := Params.Egcd_le hP hL
  have hJ := Params.J_le hP hL
  have hJ4 := Params.four_le_J hP hL
  have hll : (105 : ℝ) ≤ log (log (C.P.N : ℝ)) := hL.loglog
  have hrle : (D.r : ℝ) ≤ log (log (C.P.N : ℝ)) + 2 := by
    have : 2 * D.r ≤ C.P.J + 1 := by omega
    have h1 : (2 * D.r : ℝ) ≤ C.P.J + 1 := by exact_mod_cast this
    linarith only [h1, hJ, hll]
  have hEgr : (C.P.Egcd : ℝ) ^ D.r ≤ exp (0.03 * Lambda13 (C.P.N : ℝ)) := by
    obtain ⟨Ep, hEp⟩ : ∃ Ep : ℝ, Ep = (log (C.P.N : ℝ) + 1) ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
    rw [← hEp] at hEgcd hcube
    have hEp0 : 0 ≤ Ep := by rw [hEp]; positivity
    have hE0 : (0 : ℝ) ≤ C.P.Egcd := Nat.cast_nonneg _
    calc (C.P.Egcd : ℝ) ^ D.r ≤ exp (Ep + 3) ^ D.r := pow_le_pow_left₀ hE0 hEgcd _
      _ = exp ((D.r : ℝ) * (Ep + 3)) := by rw [← exp_nat_mul]
      _ ≤ exp (0.03 * Lambda13 (C.P.N : ℝ)) := by
          refine exp_le_exp.2 ?_
          have h1 : (D.r : ℝ) * (Ep + 3) ≤ (log (log (C.P.N : ℝ)) + 2) * (Ep + 3) :=
            mul_le_mul_of_nonneg_right hrle (by linarith only [hEp0])
          have hx : 1 ≤ (log (log (C.P.N : ℝ)) + 2) ^ 2 := by nlinarith only [hll]
          have h2 : (log (log (C.P.N : ℝ)) + 2) * (Ep + 3) ≤
              3 * ((log (log (C.P.N : ℝ)) + 2) ^ 3 * (Ep + 1)) := by
            nlinarith only [mul_nonneg
              (by linarith only [hll] : (0 : ℝ) ≤ log (log (C.P.N : ℝ)) + 2) hEp0,
              mul_nonneg (mul_nonneg
                (by linarith only [hll] : (0 : ℝ) ≤ log (log (C.P.N : ℝ)) + 2)
                (by linarith only [hEp0] : (0 : ℝ) ≤ Ep + 1))
                    (by linarith only [hx] : (0 : ℝ) ≤ (log (log (C.P.N : ℝ)) + 2) ^ 2 - 1)]
          linarith only [h1, h2, hcube,
            mul_nonneg (pow_nonneg (by linarith only [hll] :
              (0 : ℝ) ≤ log (log (C.P.N : ℝ)) + 2) 3) (by linarith only [hEp0] : (0 : ℝ) ≤ Ep + 1)]
  have hfin : ((g : ℕ) : ℝ) ≤ exp (4.03 * Lambda13 (C.P.N : ℝ) + 4) := by
    have h1 : ((g : ℕ) : ℝ) ≤ (crZ.natAbs : ℝ) * (C.P.Egcd : ℝ) ^ D.r := by exact_mod_cast hgB
    calc ((g : ℕ) : ℝ) ≤ _ := h1
      _ ≤ exp (4 * Lambda13 (C.P.N : ℝ) + 4) * exp (0.03 * Lambda13 (C.P.N : ℝ)) :=
          mul_le_mul hBle hEgr (by positivity) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  refine le_min ?_ ?_
  · calc ((g : ℕ) : ℝ) ≤ exp (4.03 * Lambda13 (C.P.N : ℝ) + 4) := hfin
      _ ≤ exp (log (C.P.B : ℝ)) := exp_le_exp.2 (by linarith only [hL.lam, hBlog])
      _ = _ := exp_log hB0
  · calc ((g : ℕ) : ℝ) ≤ exp (4.03 * Lambda13 (C.P.N : ℝ) + 4) := hfin
      _ ≤ exp (0.297 * log (C.P.B : ℝ)) := exp_le_exp.2 (by linarith only [hL.lam, hBlog])
      _ = _ := hBy
      _ ≤ _ := hy3

theorem NodeData.GL1_ge (D : NodeData) (w₂ : ℤ × ℤ) (d : ℕ) (ha : ∀ t, 0 ≤ (D.astar t).1)
    (hb : 0 ≤ w₂.1) :
    1 + (∏ t : Fin D.r, (D.astar t).1) * w₂.1 ≤ ((D.GL1 w₂ d : ℕ) : ℤ) := by
  have h0 : (D.Ghat w₂).coeff 0 = (∏ t : Fin D.r, (-(D.astar t).1)) * (-w₂.1) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    unfold NodeData.Ghat
    simp [Polynomial.eval_mul, Polynomial.eval_prod]
  have h1 : (∏ t : Fin D.r, (D.astar t).1) * w₂.1 = |(D.Ghat w₂).coeff 0| := by
    rw [h0, abs_mul, Finset.abs_prod, abs_neg, abs_of_nonneg hb]
    congr 1
    exact Finset.prod_congr rfl fun t _ => by rw [abs_neg, abs_of_nonneg (ha t)]
  have h2 : ((D.Ghat w₂).coeff 0).natAbs ≤
      ∑ k ∈ Finset.range (d + 1), ((D.Ghat w₂).coeff k).natAbs :=
    Finset.single_le_sum (f := fun k => ((D.Ghat w₂).coeff k).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.succ_pos d))
  have h3 : ((((D.Ghat w₂).coeff 0).natAbs : ℕ) : ℤ) ≤
      ((∑ k ∈ Finset.range (d + 1), ((D.Ghat w₂).coeff k).natAbs : ℕ) : ℤ) := by
    exact_mod_cast h2
  have h4 : |(D.Ghat w₂).coeff 0| = ((((D.Ghat w₂).coeff 0).natAbs : ℕ) : ℤ) := Int.abs_eq_natAbs _
  unfold NodeData.GL1
  rw [Nat.cast_add, Nat.cast_one, h1, h4]
  linarith

theorem Lm_eq_Ups_ll {N : ℝ} (h : 1 < log N) : Lambda13 N = Ups N * log (log N) := by
  have hU := Ups_pos h
  have hll : 0 < log (log N) := log_pos h
  have h3 : Ups N ^ 3 = log N / log (log N) := by
    unfold Ups; rw [rpow_third_cube (div_nonneg (by linarith) hll.le)]
  have h4 : log N = Ups N ^ 3 * log (log N) := by rw [h3]; field_simp
  rw [Lambda13_eq_div h, div_eq_iff (pow_pos hU 2).ne']
  exact h4.trans (by ring)

namespace PolyCtx

variable (C : PolyCtx)

/-- `|λ| ≤ 3 (∏ a*_t) a₁^r · a₂ a₁`. -/
theorem lam_abs_le {D : NodeData} (hP : C.P.Spec) (hL : LargeN C.P.N) (hNH : C.NodeHyp D)
    {w₁ w₂ : ℤ × ℤ} (hw₁ : w₁ ∈ C.P.Bq D.q) (hw₂ : w₂ ∈ C.P.Bq D.q) :
    |C.lam D w₁ w₂| ≤ 3 * ((∏ t : Fin D.r, (D.astar t).1) * w₁.1 ^ D.r) * (w₂.1 * w₁.1) := by
  obtain ⟨hEq8, -, hbox⟩ := C.ev_anc_facts hP hL hNH
  obtain ⟨a1, a2, a3, a4⟩ := C.ev_box_ints hw₁
  obtain ⟨c1, c2, c3, c4⟩ := C.ev_box_ints hw₂
  have hΔprod : (∏ t : Fin D.r, |(D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2|) ≤
      (∏ t : Fin D.r, (D.astar t).1) * w₁.1 ^ D.r := by
    calc _ ≤ ∏ t : Fin D.r, ((D.astar t).1 * w₁.1) :=
          Finset.prod_le_prod₀ (fun t _ => abs_nonneg _) (fun t _ => by
            obtain ⟨b1, b2, b3, b4⟩ := hbox t; have := hEq8 t
            exact Delta_le (by omega) (by omega) (by omega) (by omega))
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  have hcross : |w₂.2 * w₁.1 - w₂.1 * w₁.2| ≤ w₂.1 * w₁.1 :=
    Delta_le (a := w₁.1) (b := w₁.2) (a' := w₂.1) (b' := w₂.2) (by omega) (by omega)
      (by omega) (by omega)
  have hlamabs : |C.lam D w₁ w₂| = 3 * (∏ t : Fin D.r,
      |(D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2|) * |w₂.2 * w₁.1 - w₂.1 * w₁.2| := by
    unfold PolyCtx.lam
    rw [abs_mul, abs_mul, Finset.abs_prod]
    norm_num
  rw [hlamabs]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hΔprod (by norm_num)) hcross (abs_nonneg _)
    (mul_nonneg (by norm_num) (mul_nonneg (Finset.prod_nonneg fun t _ => by
      obtain ⟨b1, b2, b3, b4⟩ := hbox t; have := hEq8 t; omega) (pow_nonneg (by omega) _)))

end PolyCtx

theorem lam_mul_boxRn_le_M_pow : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ D A,
    C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A,
      3 * ((C.lam D w₁ w₂).natAbs : ℝ) * (C.boxRn D w₁ w₂ : ℝ) ≤
        exp (-29 * P.llN ^ 2) * ((P.M : ℝ) * (w₁.1 : ℝ) ^ P.d * (1 - 1 / P.Kξ)) := by
  classical
  have H := boxW0_bounds.and (EvParams.of_eventually
    (Φ := fun P => LargeN P.N) (by
      filter_upwards [eventually_LargeN] with N hL P hPN _
      subst hPN; exact hL))
  refine H.mono ?_
  rintro P hP ⟨hbp, hL⟩ C hCP D A hset w₁ hw₁ w₂ hw₂
  subst hCP
  have hset' := hset
  obtain ⟨-, -, hNH, -, -, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨-, hqp, hqb, -, -, -, hr, -⟩ := hNH
  obtain ⟨hBq1, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hnd, hn1⟩ := C.box_n hP hL D hr
  obtain ⟨hEq8, -, hbox⟩ := C.ev_anc_facts hP hL hNH'
  have hmem : ∀ w ∈ A, w ∈ C.P.latBoxPrim D.q D.rq := fun w hw => C.A_subset_latBoxPrim hcl hw
  have hBqA : ∀ w ∈ A, w ∈ C.P.Bq D.q := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw)).1).1
  obtain ⟨a1, a2, a3, a4⟩ := C.ev_box_ints (hBqA w₁ hw₁)
  obtain ⟨c1, c2, c3, c4⟩ := C.ev_box_ints (hBqA w₂ hw₂)
  obtain ⟨hpar1, hpar2, hpar3, hpar4, hpar5, hpar6⟩ := hbp C rfl D A hset' w₁ hw₁ w₂ hw₂
  have hll : (105 : ℝ) ≤ C.P.llN := hL.loglog
  have hKge := Params.Kξ_ge_exp hP hL
  have hK2 : (2 : ℝ) ≤ C.P.Kξ := by
    have h1 : (2 : ℝ) ≤ exp (29.9 * C.P.llN ^ 2) := by
      nlinarith only [add_one_le_exp (29.9 * C.P.llN ^ 2), hll,
        mul_nonneg (sub_nonneg.2 hll) (sub_nonneg.2 hll)]
    linarith only [hKge, h1]
  have hK0r : (0 : ℝ) < C.P.Kξ := by linarith only [hK2]
  have hW := Params.W_ge hP hL
  have hW1 : (1 : ℝ) ≤ C.P.W := le_trans (one_le_exp (by
    obtain ⟨hm, -⟩ := Params.m_facts hP hL; linarith only [hm])) hW
  have hWM : (6 * C.P.Kξ * C.P.W : ℝ) ≤ C.P.M := by
    have := Nat.div_mul_le_self C.P.M (6 * C.P.Kξ)
    have : (C.P.W * (6 * C.P.Kξ) : ℕ) ≤ C.P.M := this
    have : ((C.P.W * (6 * C.P.Kξ) : ℕ) : ℝ) ≤ C.P.M := by exact_mod_cast this
    push_cast at this; linarith only [this]
  have ha0 : (0 : ℝ) ≤ (w₁.1 : ℝ) := by exact_mod_cast (by omega : 0 ≤ w₁.1)
  have hb0 : (0 : ℝ) ≤ (w₁.2 : ℝ) := by exact_mod_cast (by omega : 0 ≤ w₁.2)
  have hba : (w₁.2 : ℝ) ≤ w₁.1 := by exact_mod_cast (by omega : w₁.2 ≤ w₁.1)
  -- `R_n ≤ W₀ (n+1) a^n`
  have hRn : (C.boxRn D w₁ w₂ : ℝ) ≤ (C.boxW0 D w₂ : ℝ) * ((C.boxN D : ℝ) + 1) *
      (w₁.1 : ℝ) ^ C.boxN D := by
    unfold PolyCtx.boxRn
    push_cast
    have hterm : ∀ i ∈ Finset.range (C.boxN D + 1),
        (((|w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i)).toNat : ℕ) : ℝ) ≤ (w₁.1 : ℝ) ^ C.boxN D := by
      intro i hi
      have hi' : i ≤ C.boxN D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have h0 : 0 ≤ |w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i) := by positivity
      have e : (((|w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i)).toNat : ℕ) : ℝ) =
          (w₁.1 : ℝ) ^ i * (w₁.2 : ℝ) ^ (C.boxN D - i) := by
        have := congrArg (fun z : ℤ => (z : ℝ))
          (Int.toNat_of_nonneg h0 : (((|w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i)).toNat : ℕ) : ℤ) = _)
        simp only [Int.cast_natCast, Int.cast_mul, Int.cast_pow] at this
        rw [this, Int.cast_abs, Int.cast_abs,
            abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ w₁.1)),
          abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ w₁.2))]
      rw [e]
      calc (w₁.1 : ℝ) ^ i * (w₁.2 : ℝ) ^ (C.boxN D - i) ≤
          (w₁.1 : ℝ) ^ i * (w₁.1 : ℝ) ^ (C.boxN D - i) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hba _) (pow_nonneg ha0 _)
        _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hi']
    have hs := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    calc (C.boxW0 D w₂ : ℝ) * ∑ i ∈ Finset.range (C.boxN D + 1),
          (((|w₁.1| ^ i * |w₁.2| ^ (C.boxN D - i)).toNat : ℕ) : ℝ)
        ≤ (C.boxW0 D w₂ : ℝ) * (((C.boxN D + 1 : ℕ) : ℝ) * (w₁.1 : ℝ) ^ C.boxN D) :=
          mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
  -- `λ` bound
  have hlam := C.lam_abs_le hP hL hNH' (hBqA w₁ hw₁) (hBqA w₂ hw₂)
  have hP1nn : ∀ t, 0 ≤ (D.astar t).1 := fun t => by
    obtain ⟨b1, b2, b3, b4⟩ := hbox t; have := hEq8 t; omega
  have hGL := D.GL1_ge w₂ C.d hP1nn (by omega)
  have hlamR : ((C.lam D w₁ w₂).natAbs : ℝ) ≤ 3 * ((∏ t : Fin D.r, ((D.astar t).1 : ℝ)) *
      (w₁.1 : ℝ) ^ D.r) * ((w₂.1 : ℝ) * (w₁.1 : ℝ)) := by
    have h1 : ((C.lam D w₁ w₂).natAbs : ℝ) = ((|C.lam D w₁ w₂| : ℤ) : ℝ) := by
      rw [← Int.natCast_natAbs, Int.cast_natCast]
    rw [h1]
    exact_mod_cast hlam
  have hP1R : (∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (w₂.1 : ℝ) + 1 ≤ (D.GL1 w₂ C.d : ℝ) := by
    have h1 : (((∏ t : Fin D.r, (D.astar t).1) * w₂.1 + 1 : ℤ) : ℝ) ≤
        (((D.GL1 w₂ C.d : ℕ) : ℤ) : ℝ) := by exact_mod_cast (by linarith only [hGL] : _ ≤ _)
    push_cast at h1
    linarith only [h1]
  -- `W₀ · GL1 ≤ e^{-32} W / ((d+1) Λ₀)`
  have hΛ0one : (1 : ℝ) ≤ C.P.Λ0 := by
    obtain ⟨h1a, -⟩ := abs_le.1 hP.Λ13h_near
    have hl := hL.lam
    have h3 : (0 : ℝ) < ((C.P.Λ13h : ℚ) : ℝ) := by linarith only [h1a, hl]
    have h4 : (0 : ℚ) < C.P.Λ13h := by exact_mod_cast h3
    have : 1 ≤ C.P.Λ0 := by
      unfold Params.Λ0
      apply Nat.one_le_iff_ne_zero.2
      intro h
      have := Nat.ceil_eq_zero.1 h
      linarith only [this, h4]
    exact_mod_cast this
  have hG1 : (1 : ℝ) ≤ (D.GL1 w₂ C.d : ℝ) := by
    have : 1 ≤ D.GL1 w₂ C.d := by unfold NodeData.GL1; omega
    exact_mod_cast this
  have hden0 : (0 : ℝ) < ((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ) :=
    mul_pos (mul_pos (by positivity) (by linarith only [hΛ0one])) (by linarith only [hG1])
  have hW0le : (C.boxW0 D w₂ : ℝ) * (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)) ≤
      exp (-32 * C.P.llN ^ 2) * C.P.W := by
    have h1 : (C.boxW0 D w₂ : ℝ) ≤ exp (-32 * C.P.llN ^ 2) * (C.P.W : ℝ) /
        (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)) :=
      Nat.floor_le (by positivity)
    rwa [le_div_iff₀ hden0] at h1
  have hn1d : (C.boxN D : ℝ) + 1 ≤ (C.P.d : ℝ) + 1 := by
    have : C.boxN D ≤ C.d := by omega
    have h : (C.boxN D : ℝ) ≤ (C.P.d : ℝ) := by exact_mod_cast this
    linarith only [h]
  -- the final chain
  have hpowd : (w₁.1 : ℝ) ^ D.r * (w₁.1 : ℝ) * (w₁.1 : ℝ) ^ C.boxN D = (w₁.1 : ℝ) ^ C.P.d := by
    have hnd' : C.P.d = D.r + 1 + C.boxN D := hnd
    rw [← pow_succ, ← pow_add]; congr 1; omega
  have hW0nn : (0 : ℝ) ≤ C.boxW0 D w₂ := Nat.cast_nonneg _
  have hP1nnR : (0 : ℝ) ≤ ∏ t : Fin D.r, ((D.astar t).1 : ℝ) :=
    Finset.prod_nonneg fun t _ => by exact_mod_cast hP1nn t
  have ha2 : (0 : ℝ) ≤ (w₂.1 : ℝ) := by exact_mod_cast (by omega : 0 ≤ w₂.1)
  have hadn : 0 ≤ (w₁.1 : ℝ) ^ C.P.d := pow_nonneg ha0 _
  -- `3 λ R_n ≤ 9 (P₁ a₂) a^d (n+1) W₀`
  have hstep : 3 * ((C.lam D w₁ w₂).natAbs : ℝ) * (C.boxRn D w₁ w₂ : ℝ) ≤
      9 * ((∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (w₂.1 : ℝ)) * (w₁.1 : ℝ) ^ C.P.d *
        (((C.boxN D : ℝ) + 1) * (C.boxW0 D w₂ : ℝ)) := by
    have h1 := mul_le_mul hlamR hRn (Nat.cast_nonneg _) (by positivity)
    have e : 3 * ((∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (w₁.1 : ℝ) ^ D.r) *
        ((w₂.1 : ℝ) * (w₁.1 : ℝ)) * ((C.boxW0 D w₂ : ℝ) * ((C.boxN D : ℝ) + 1) *
          (w₁.1 : ℝ) ^ C.boxN D) =
        3 * ((∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (w₂.1 : ℝ)) * ((w₁.1 : ℝ) ^ D.r * (w₁.1 : ℝ) *
          (w₁.1 : ℝ) ^ C.boxN D) * (((C.boxN D : ℝ) + 1) * (C.boxW0 D w₂ : ℝ)) := by ring
    rw [e, hpowd] at h1
    linarith only [h1]
  have hfinal1 : 9 * ((∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (w₂.1 : ℝ)) * (w₁.1 : ℝ) ^ C.P.d *
      (((C.boxN D : ℝ) + 1) * (C.boxW0 D w₂ : ℝ)) ≤
      9 * exp (-32 * C.P.llN ^ 2) * C.P.W * (w₁.1 : ℝ) ^ C.P.d := by
    have h1 : (∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (w₂.1 : ℝ) ≤ (D.GL1 w₂ C.d : ℝ) := by
      linarith only [hP1R]
    have hd1 : (0 : ℝ) ≤ (C.boxW0 D w₂ : ℝ) * (D.GL1 w₂ C.d : ℝ) :=
      mul_nonneg hW0nn (by linarith only [hG1])
    have hd0 : (0 : ℝ) ≤ (C.P.d : ℝ) + 1 := by positivity
    have hW0GL : ((C.boxN D : ℝ) + 1) * (C.boxW0 D w₂ : ℝ) * (D.GL1 w₂ C.d : ℝ) ≤
        exp (-32 * C.P.llN ^ 2) * C.P.W := by
      calc ((C.boxN D : ℝ) + 1) * (C.boxW0 D w₂ : ℝ) * (D.GL1 w₂ C.d : ℝ)
          = ((C.boxN D : ℝ) + 1) * ((C.boxW0 D w₂ : ℝ) * (D.GL1 w₂ C.d : ℝ)) := by ring
        _ ≤ ((C.P.d : ℝ) + 1) * ((C.boxW0 D w₂ : ℝ) * (D.GL1 w₂ C.d : ℝ)) :=
            mul_le_mul_of_nonneg_right hn1d hd1
        _ ≤ ((C.P.d : ℝ) + 1) * C.P.Λ0 * ((C.boxW0 D w₂ : ℝ) * (D.GL1 w₂ C.d : ℝ)) := by
            nlinarith only [mul_nonneg (mul_nonneg hd0 hd1)
                (by linarith only [hΛ0one] : (0 : ℝ) ≤ C.P.Λ0 - 1)]
        _ = (C.boxW0 D w₂ : ℝ) * (((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ)) := by ring
        _ ≤ _ := hW0le
    have hZ : (0 : ℝ) ≤ ((C.boxN D : ℝ) + 1) * (C.boxW0 D w₂ : ℝ) := by positivity
    calc 9 * ((∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (w₂.1 : ℝ)) * (w₁.1 : ℝ) ^ C.P.d *
          (((C.boxN D : ℝ) + 1) * (C.boxW0 D w₂ : ℝ))
        ≤ 9 * (D.GL1 w₂ C.d : ℝ) * (w₁.1 : ℝ) ^ C.P.d *
          (((C.boxN D : ℝ) + 1) * (C.boxW0 D w₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (by norm_num)) hadn) hZ
      _ = 9 * (w₁.1 : ℝ) ^ C.P.d * (((C.boxN D : ℝ) + 1) * (C.boxW0 D w₂ : ℝ) *
            (D.GL1 w₂ C.d : ℝ)) := by ring
      _ ≤ 9 * (w₁.1 : ℝ) ^ C.P.d * (exp (-32 * C.P.llN ^ 2) * C.P.W) :=
          mul_le_mul_of_nonneg_left hW0GL (by positivity)
      _ = _ := by ring
  have hK1 : (1 : ℝ) ≤ C.P.Kξ := by linarith only [hK2]
  have hMpos : (0 : ℝ) ≤ C.P.M := by positivity
  have h12 : (1 : ℝ) / C.P.Kξ ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hK2
  have hMa : 3 * (C.P.W : ℝ) ≤ (C.P.M : ℝ) * (1 - 1 / C.P.Kξ) := by
    have hW0' : (0 : ℝ) ≤ C.P.W := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right hK1 hW0', hWM, h12, hMpos,
      mul_nonneg hMpos (sub_nonneg.2 h12)]
  have he3 : (3 : ℝ) ≤ exp (3 * C.P.llN ^ 2) := by
    nlinarith only [add_one_le_exp (3 * C.P.llN ^ 2), hll,
      mul_nonneg (sub_nonneg.2 hll) (sub_nonneg.2 hll)]
  have he29 : exp (-29 * C.P.llN ^ 2) = exp (-32 * C.P.llN ^ 2) * exp (3 * C.P.llN ^ 2) := by
    rw [← exp_add]; congr 1; ring
  have hex0 : 0 < exp (-32 * C.P.llN ^ 2) := exp_pos _
  have hlast : 9 * exp (-32 * C.P.llN ^ 2) * C.P.W * (w₁.1 : ℝ) ^ C.P.d ≤
      exp (-29 * C.P.llN ^ 2) * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d * (1 - 1 / C.P.Kξ)) := by
    have h1 := mul_le_mul_of_nonneg_right hMa hadn
    have h2 : 3 * exp (-32 * C.P.llN ^ 2) ≤ exp (-29 * C.P.llN ^ 2) := by
      rw [he29]; linarith only [mul_le_mul_of_nonneg_left he3 hex0.le]
    have h3 := mul_le_mul h2 h1 (by positivity) (exp_pos _).le
    linarith only [h3]
  exact hstep.trans (hfinal1.trans hlast)

/-- The parameter product of the lower window bound:
`8 K_ξ M_wed^r M_pair (d+1)Λ₀ 2^{r+2} e^{65 (ln ln N)²} ≤ e^{Λ_{1/3}/5}` for `r ≤ (J+1)/2`. -/
theorem M_pow_le_lam_mul_boxRmin_numeric : EvParams fun P => LargeN P.N ∧ ∀ r : ℕ, r ≤
    (P.J + 1) / 2 →
    8 * (P.Kξ : ℝ) * ((P.Mwed : ℝ) ^ r * (Mpair P.N : ℝ) * (((P.d : ℝ) + 1) * P.Λ0) *
      2 ^ (r + 2)) * exp (65 * P.llN ^ 2) ≤ exp (Lambda13 (P.N : ℝ) / 5) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN,
    eventually_loglog_cube_mul_log_quarter_le 10000 (by norm_num)] with N hL hcube P hPN hP
  subst hPN
  refine ⟨hL, fun r hr => ?_⟩
  have hll : (105 : ℝ) ≤ P.llN := hL.loglog
  have hllN : P.llN = log (log (P.N : ℝ)) := rfl
  have hE0 : (0 : ℝ) ≤ (log (P.N : ℝ) + 1) ^ ((1 : ℝ) / 4) :=
    rpow_nonneg (by have := hL.logN; linarith only [this]) _
  have hy3 : 10000 * (P.llN + 2) ^ 3 ≤ Lambda13 (P.N : ℝ) := by
    rw [hllN]
    nlinarith only [hcube, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10000)
        (pow_nonneg
        (by have h' := hll; rw [hllN] at h'; linarith only [h'] : (0 : ℝ) ≤ log (log (P.N : ℝ)) + 2)
        3)) hE0]
  set y := P.llN + 2 with hy
  have hy0 : (107 : ℝ) ≤ y := by linarith only [hll, hy]
  have hy2 : y ^ 2 ≤ y ^ 3 := by
    nlinarith only [mul_nonneg (sq_nonneg y)
      (sub_nonneg.2 (le_trans (by norm_num) hy0 : (1 : ℝ) ≤ y))]
  have hy1 : y ≤ y ^ 2 := by nlinarith only [hy0]
  have hLm : 10000 * y ^ 3 ≤ Lambda13 (P.N : ℝ) := hy3
  have hLm0 : 10 ^ 8 ≤ Lambda13 (P.N : ℝ) := by
    nlinarith only [hLm, hy0, mul_le_mul_of_nonneg_right hy0 (sq_nonneg y),
      mul_le_mul_of_nonneg_right hy0 (le_trans (by norm_num) hy0 : (0 : ℝ) ≤ y)]
  -- `r ≤ y`
  have hJ := Params.J_le hP hL
  have hrJ : (r : ℝ) ≤ y := by
    have : 2 * r ≤ P.J + 1 := by omega
    have h1 : (2 * r : ℝ) ≤ P.J + 1 := by exact_mod_cast this
    have hy0' := hy0
    rw [hy, hllN] at hy0' ⊢
    linarith only [h1, hJ, hy0']
  -- `K_ξ`
  have hK := Params.Kξ_le hP hL
  have hKe : (P.Kξ : ℝ) ≤ exp (2 + 30 * y ^ 2) := by
    refine hK.trans ?_
    have h3 : (3 : ℝ) ≤ exp 2 := by
      have := add_one_le_exp (2 : ℝ); linarith only [this]
    have : exp (30 * (log (log (P.N : ℝ)) + 1) ^ 2) ≤ exp (30 * y ^ 2) :=
      exp_le_exp.2 (by rw [hy, hllN]; nlinarith only [hll, hllN])
    calc 3 * exp (30 * (log (log (P.N : ℝ)) + 1) ^ 2) ≤ exp 2 * exp (30 * y ^ 2) :=
          mul_le_mul h3 this (exp_pos _).le (exp_pos _).le
      _ = _ := by rw [← exp_add]
  -- `M_wed`
  have hMw := (Params.expWin_bounds hP.Mwed_win).2
  have hL2 := abs_le.1 hP.L2h_near
  have hMwe : (P.Mwed : ℝ) ≤ exp (2 + 45 * y ^ 2) := by
    have h1 : (P.L2h : ℝ) ^ 2 ≤ y ^ 2 := by
      rw [hy, hllN]
      apply pow_le_pow_left₀ (by linarith only [hL2.1, hll, hllN]) (by linarith only [hL2.2, hllN])
    have h2 : exp (45 * (P.L2h : ℝ) ^ 2) ≤ exp (45 * y ^ 2) := exp_le_exp.2 (by linarith only [h1])
    have h3 : (3 : ℝ) ≤ exp 2 := by
      have := add_one_le_exp (2 : ℝ); linarith only [this]
    have h4 := one_le_exp (show (0 : ℝ) ≤ 45 * (P.L2h : ℝ) ^ 2 by positivity)
    calc (P.Mwed : ℝ) ≤ 2 * exp (45 * (P.L2h : ℝ) ^ 2) + 1 := hMw
      _ ≤ 3 * exp (45 * y ^ 2) := by linarith only [h2, h4]
      _ ≤ exp 2 * exp (45 * y ^ 2) := mul_le_mul_of_nonneg_right h3 (exp_pos _).le
      _ = _ := by rw [← exp_add]
  have hMwr : (P.Mwed : ℝ) ^ r ≤ exp (y * (2 + 45 * y ^ 2)) := by
    calc (P.Mwed : ℝ) ^ r ≤ exp (2 + 45 * y ^ 2) ^ r :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hMwe _
      _ = exp ((r : ℝ) * (2 + 45 * y ^ 2)) := by rw [← exp_nat_mul]
      _ ≤ _ := exp_le_exp.2 (mul_le_mul_of_nonneg_right hrJ (by positivity))
  -- `M_pair`
  have hMp : (Mpair P.N : ℝ) ≤ exp (0.15 * Lambda13 (P.N : ℝ) + 1) := by
    unfold Mpair
    have h1 := Nat.ceil_lt_add_one (exp_pos ((3 : ℝ) / 20 * Lambda13 (P.N : ℝ))).le
    have h2 := one_le_exp (show (0 : ℝ) ≤ 3 / 20 * Lambda13 (P.N : ℝ) by positivity)
    have h3 : (2 : ℝ) ≤ exp 1 := by have := add_one_le_exp (1 : ℝ); linarith only [this]
    have : exp (0.15 * Lambda13 (P.N : ℝ) + 1) =
        exp ((3 : ℝ) / 20 * Lambda13 (P.N : ℝ)) * exp 1 := by
      rw [← exp_add]; congr 1; ring
    rw [this]
    show ((⌈exp ((3 : ℝ) / 20 * Lambda13 (P.N : ℝ))⌉₊ : ℕ) : ℝ) ≤ _
    linarith only [h1, h2,
      mul_le_mul_of_nonneg_left h3 (exp_pos ((3 : ℝ) / 20 * Lambda13 (P.N : ℝ))).le]
  -- `(d+1) Λ₀`
  have hΛh := abs_le.1 hP.Λ13h_near
  have hΛ0 : (P.Λ0 : ℝ) ≤ 33 * Lambda13 (P.N : ℝ) := by
    have h0q : (0 : ℚ) ≤ 32 * P.Λ13h := by
      have h3 : (0 : ℝ) ≤ ((P.Λ13h : ℚ) : ℝ) := by linarith only [hΛh.1, hLm0]
      have h4 : (0 : ℚ) ≤ P.Λ13h := by exact_mod_cast h3
      linarith only [h4]
    have h5 := Nat.ceil_lt_add_one h0q
    have h6 : (P.Λ0 : ℝ) ≤ 32 * ((P.Λ13h : ℚ) : ℝ) + 1 := by
      unfold Params.Λ0
      exact_mod_cast h5.le
    linarith only [h6, hΛh.2, hLm0]
  obtain ⟨-, hd2⟩ := Params.d_near hP hL
  have hN1 : 1 < log (P.N : ℝ) := by have := hL.logN; linarith only [this]
  have hUL : Ups (P.N : ℝ) ≤ Lambda13 (P.N : ℝ) := by
    rw [Lm_eq_Ups_ll hN1]
    have h1 := Ups_pos hN1
    have h2 : (1 : ℝ) ≤ log (log (P.N : ℝ)) := by linarith only [hll, hllN]
    nlinarith only [h1, h2, mul_nonneg h1.le (sub_nonneg.2 h2)]
  have hdL : ((P.d : ℝ) + 1) * P.Λ0 ≤ exp (0.01 * Lambda13 (P.N : ℝ) + 4) := by
    have hU6 := hL.U
    have hd1 : (P.d : ℝ) + 1 ≤ Lambda13 (P.N : ℝ) := by linarith only [hd2, hUL, hU6]
    have h5 : 400 * (0.005 * Lambda13 (P.N : ℝ)) ≤ exp (0.005 * Lambda13 (P.N : ℝ)) :=
      mul_le_exp_aux (by norm_num) (by linarith only [hLm0])
    have h33 : (33 : ℝ) ≤ exp 4 := exp_four_ge
    have h6 : Lambda13 (P.N : ℝ) * Lambda13 (P.N : ℝ) ≤
        exp (0.005 * Lambda13 (P.N : ℝ)) * exp (0.005 * Lambda13 (P.N : ℝ)) :=
      mul_le_mul (by linarith only [h5, hLm0]) (by linarith only [h5, hLm0])
        (by linarith only [hLm0]) (exp_pos _).le
    calc ((P.d : ℝ) + 1) * P.Λ0 ≤ Lambda13 (P.N : ℝ) * (33 * Lambda13 (P.N : ℝ)) :=
          mul_le_mul hd1 hΛ0 (Nat.cast_nonneg _) (by linarith only [hLm0])
      _ = 33 * (Lambda13 (P.N : ℝ) * Lambda13 (P.N : ℝ)) := by ring
      _ ≤ exp 4 * (exp (0.005 * Lambda13 (P.N : ℝ)) * exp (0.005 * Lambda13 (P.N : ℝ))) :=
          mul_le_mul h33 h6 (by positivity) (exp_pos _).le
      _ = _ := by rw [← exp_add, ← exp_add]; congr 1; ring
  -- `2^{r+2}`
  have h2r : (2 : ℝ) ^ (r + 2) ≤ exp (y + 2) := by
    calc (2 : ℝ) ^ (r + 2) ≤ exp 1 ^ (r + 2) :=
          pow_le_pow_left₀ (by norm_num) (by have := add_one_le_exp (1 : ℝ); linarith only [this]) _
      _ = exp (((r + 2 : ℕ) : ℝ) * 1) := by rw [← exp_nat_mul]
      _ ≤ _ := exp_le_exp.2 (by push_cast; linarith only [hrJ])
  have h8 : (8 : ℝ) ≤ exp 3 := exp_three_ge
  have h65 : exp (65 * P.llN ^ 2) ≤ exp (65 * y ^ 2) :=
    exp_le_exp.2 (by rw [hy]; nlinarith only [hll])
  have hpos1 : 0 ≤ (P.Mwed : ℝ) ^ r := by positivity
  calc 8 * (P.Kξ : ℝ) * ((P.Mwed : ℝ) ^ r * (Mpair P.N : ℝ) * (((P.d : ℝ) + 1) * P.Λ0) *
        2 ^ (r + 2)) * exp (65 * P.llN ^ 2)
      ≤ exp 3 * exp (2 + 30 * y ^ 2) * (exp (y * (2 + 45 * y ^ 2)) *
        exp (0.15 * Lambda13 (P.N : ℝ) + 1) * exp (0.01 * Lambda13 (P.N : ℝ) + 4) *
        exp (y + 2)) * exp (65 * y ^ 2) := by
        gcongr
    _ = exp (3 + (2 + 30 * y ^ 2) + (y * (2 + 45 * y ^ 2) + (0.15 * Lambda13 (P.N : ℝ) + 1) +
        (0.01 * Lambda13 (P.N : ℝ) + 4) + (y + 2)) + 65 * y ^ 2) := by
        simp only [← exp_add]
    _ ≤ exp (Lambda13 (P.N : ℝ) / 5) := exp_le_exp.2 (by nlinarith only [hy0, hy1, hy2, hLm])

theorem M_pow_mul_le_lam_mul_boxRmin : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ D A,
    C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, ∀ Mq eL : ℝ, 0 < Mq → 0 < eL →
      (P.Efun D.q : ℝ) ^ 2 ≤ ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℝ) * Mq →
      (∀ r : ℕ, r ≤ (P.J + 1) / 2 →
        8 * (P.Kξ : ℝ) * ((P.Mwed : ℝ) ^ r * Mq * (((P.d : ℝ) + 1) * P.Λ0) * 2 ^ (r + 2)) * eL ≤
          exp (-65 * P.llN ^ 2)) →
      (P.M : ℝ) * (w₁.1 : ℝ) ^ P.d * (1 + 2 / P.Kξ) * eL ≤
        2 * ((C.lam D w₁ w₂).natAbs : ℝ) * (C.boxRmin D w₁ w₂ : ℝ) := by
  classical
  have H := boxW0_bounds.and (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL))
  refine H.mono ?_
  rintro P hP ⟨hbp, hL⟩ C hCP D A hset w₁ hw₁ w₂ hw₂ Mq eL hMq heLp hcrQ hnumG
  subst hCP
  have hset' := hset
  obtain ⟨-, -, hNH, -, -, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨-, hqp, hqb, -, -, -, hr, -⟩ := hNH
  obtain ⟨hBq1, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hnd, hn1⟩ := C.box_n hP hL D hr
  have hE1 := C.ev_Efun_pos hP hL hBq1 hqQ
  obtain ⟨hEq8, -, hbox⟩ := C.ev_anc_facts hP hL hNH'
  have hmem : ∀ w ∈ A, w ∈ C.P.latBoxPrim D.q D.rq := fun w hw => C.A_subset_latBoxPrim hcl hw
  have hBqA : ∀ w ∈ A, w ∈ C.P.Bq D.q := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw)).1).1
  obtain ⟨a1, a2h, a3, a4⟩ := C.ev_box_ints (hBqA w₁ hw₁)
  obtain ⟨c1, c2, c3, c4⟩ := C.ev_box_ints (hBqA w₂ hw₂)
  obtain ⟨hpar1, hpar2, hpar3, hpar4, hpar5, hpar6⟩ := hbp C rfl D A hset' w₁ hw₁ w₂ hw₂
  have hr' : D.r ≤ (C.P.J + 1) / 2 := hr
  have hnum' := hnumG D.r hr'
  have hll : (105 : ℝ) ≤ C.P.llN := hL.loglog
  have hP1nn : ∀ t, 0 ≤ (D.astar t).1 := fun t => by
    obtain ⟨b1, b2, b3, b4⟩ := hbox t; have := hEq8 t; omega
  have hP1pos : ∀ t, 1 ≤ (D.astar t).1 := fun t => by
    obtain ⟨b1, b2, b3, b4⟩ := hbox t; have := hEq8 t; omega
  have hEr1 : (1 : ℝ) ≤ C.P.Efun D.q := by exact_mod_cast hE1
  -- (f1) lower bound for `m_O`
  have hΔint : ∀ t : Fin D.r, (D.astar t).1 * (C.P.Efun D.q : ℤ) ≤
      (C.P.Mwed : ℤ) * ((D.anc.Δ t w₁ : ℕ) : ℤ) := by
    intro t
    have h1 := hcl.1 hw₁
    unfold Params.A0clean at h1
    have h2 := (Finset.mem_filter.1 h1).1
    unfold Params.Aalg at h2
    exact (((Finset.mem_filter.1 h2).2).2 t).1
  have hprodZ : (∏ t : Fin D.r, (D.astar t).1) * (C.P.Efun D.q : ℤ) ^ D.r ≤
      (C.P.Mwed : ℤ) ^ D.r * ∏ t : Fin D.r, ((D.anc.Δ t w₁ : ℕ) : ℤ) := by
    calc (∏ t : Fin D.r, (D.astar t).1) * (C.P.Efun D.q : ℤ) ^ D.r
        = ∏ t : Fin D.r, ((D.astar t).1 * (C.P.Efun D.q : ℤ)) := by
          rw [Finset.prod_mul_distrib]; simp
      _ ≤ ∏ t : Fin D.r, ((C.P.Mwed : ℤ) * ((D.anc.Δ t w₁ : ℕ) : ℤ)) :=
          Finset.prod_le_prod₀ (fun t _ => mul_nonneg (hP1nn t) (by positivity))
            (fun t _ => hΔint t)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  have hprodR : (∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (C.P.Efun D.q : ℝ) ^ D.r ≤
      (C.P.Mwed : ℝ) ^ D.r * ∏ t : Fin D.r, ((D.anc.Δ t w₁ : ℕ) : ℝ) := by
    have := (Int.cast_le (R := ℝ)).2 hprodZ
    push_cast at this
    exact this
  have hlamN : (C.lam D w₁ w₂).natAbs =
      3 * (∏ t : Fin D.r, D.anc.Δ t w₁) * (w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs := by
    unfold PolyCtx.lam
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_prod]
    rfl
  have hmO : ((C.lam D w₁ w₂).natAbs : ℝ) = 3 * (∏ t : Fin D.r, ((D.anc.Δ t w₁ : ℕ) : ℝ)) *
      ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℝ) := by
    rw [hlamN]; push_cast; ring
  have hMpos : (0 : ℝ) < Mq := hMq
  have hcrR : (C.P.Efun D.q : ℝ) ^ 2 ≤ ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℝ) * Mq := hcrQ
  have hΔnn : (0 : ℝ) ≤ ∏ t : Fin D.r, ((D.anc.Δ t w₁ : ℕ) : ℝ) :=
    Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hPr0 : (0 : ℝ) ≤ ∏ t : Fin D.r, ((D.astar t).1 : ℝ) :=
    Finset.prod_nonneg fun t _ => by exact_mod_cast hP1nn t
  have hPr1 : (1 : ℝ) ≤ ∏ t : Fin D.r, ((D.astar t).1 : ℝ) := by
    have : (1 : ℤ) ≤ ∏ t : Fin D.r, (D.astar t).1 := by
      have := Finset.prod_pos (s := (Finset.univ : Finset (Fin D.r)))
        (f := fun t => (D.astar t).1) (fun t _ => by have := hP1pos t; omega)
      omega
    exact_mod_cast this
  have hA : 3 * ((∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (C.P.Efun D.q : ℝ) ^ D.r) *
      (C.P.Efun D.q : ℝ) ^ 2 ≤ ((C.lam D w₁ w₂).natAbs : ℝ) *
        ((C.P.Mwed : ℝ) ^ D.r * Mq) := by
    rw [hmO]
    have h1 := mul_le_mul hprodR hcrR (by positivity) (by positivity)
    linarith only [h1]
  -- (f2) `R_min`
  have hmax : max |w₁.1| |w₁.2| = w₁.1 := by
    rw [abs_of_nonneg (by omega : 0 ≤ w₁.1), abs_of_nonneg (by omega : 0 ≤ w₁.2)]
    exact max_eq_left (by omega)
  have haR : (1 : ℝ) ≤ (w₁.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ w₁.1)
  have hxge : 2 ≤ exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) * (w₁.1 : ℝ) ^ C.boxN D := by
    have h1 : exp (-32 * C.P.llN ^ 2) * exp (33 * C.P.llN ^ 2) ≤
        exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) :=
      mul_le_mul_of_nonneg_left hpar5 (exp_pos _).le
    have h2 : exp (-32 * C.P.llN ^ 2) * exp (33 * C.P.llN ^ 2) = exp (C.P.llN ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have h3 : 2 ≤ exp (C.P.llN ^ 2) := by
      nlinarith only [add_one_le_exp (C.P.llN ^ 2), hll,
        mul_nonneg (sub_nonneg.2 hll) (sub_nonneg.2 hll)]
    have h4 : 1 ≤ (w₁.1 : ℝ) ^ C.boxN D := one_le_pow₀ haR
    have h5 : 0 ≤ exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) := by positivity
    linarith only [h1, h2, h3, mul_le_mul_of_nonneg_left h4 h5]
  have hRm : exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) * (w₁.1 : ℝ) ^ C.boxN D ≤
      2 * (C.boxRmin D w₁ w₂ : ℝ) := by
    have hfl := Nat.lt_floor_add_one (exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) *
      ((max |w₁.1| |w₁.2| : ℤ) : ℝ) ^ C.boxN D)
    rw [hmax] at hfl
    unfold PolyCtx.boxRmin
    rw [hmax]
    linarith only [hfl, hxge]
  -- (f4) `GL ≤ 2^{r+2} P₁ a₂`
  have hGL := D.GL1_le w₂ C.d (by omega)
  have hAt : ∀ t : Fin D.r, |(D.astar t).2| + |(D.astar t).1| ≤ 2 * (D.astar t).1 := by
    intro t
    obtain ⟨b1, b2, b3, b4⟩ := hbox t
    rw [abs_of_nonneg (show 0 ≤ (D.astar t).2 by omega),
      abs_of_nonneg (show 0 ≤ (D.astar t).1 by omega)]
    omega
  have hprodAt : (∏ t : Fin D.r, (|(D.astar t).2| + |(D.astar t).1|)) * (|w₂.2| + |w₂.1|) ≤
      (2 ^ D.r * ∏ t : Fin D.r, (D.astar t).1) * (2 * w₂.1) := by
    have e : (∏ t : Fin D.r, 2 * (D.astar t).1) = 2 ^ D.r * ∏ t : Fin D.r, (D.astar t).1 := by
      rw [Finset.prod_mul_distrib]; simp
    rw [← e]
    refine mul_le_mul (Finset.prod_le_prod₀ (fun t _ => by positivity) (fun t _ => hAt t)) ?_
      (by positivity) (Finset.prod_nonneg fun t _ => by have := hP1nn t; omega)
    rw [abs_of_nonneg (show 0 ≤ w₂.2 by omega), abs_of_nonneg (show 0 ≤ w₂.1 by omega)]
    omega
  have hGLR : (D.GL1 w₂ C.d : ℝ) ≤ 2 ^ (D.r + 2) *
      ((∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (w₂.1 : ℝ)) := by
    have h1 : ((D.GL1 w₂ C.d : ℕ) : ℤ) ≤
        1 + (2 ^ D.r * ∏ t : Fin D.r, (D.astar t).1) * (2 * w₂.1) :=
      hGL.trans (by linarith only [hprodAt])
    have h2 : (D.GL1 w₂ C.d : ℝ) ≤ 1 + (2 ^ D.r * ∏ t : Fin D.r, ((D.astar t).1 : ℝ)) *
        (2 * (w₂.1 : ℝ)) := by
      have := (Int.cast_le (R := ℝ)).2 h1
      push_cast at this
      exact this
    have h3 : (1 : ℝ) ≤ (∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (w₂.1 : ℝ) := by
      have : (1 : ℝ) ≤ (w₂.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ w₂.1)
      nlinarith only [hPr1, this, mul_nonneg (sub_nonneg.2 hPr1) (sub_nonneg.2 this)]
    have h4 : (1 : ℝ) ≤ 2 ^ D.r := one_le_pow₀ (by norm_num)
    calc (D.GL1 w₂ C.d : ℝ) ≤ _ := h2
      _ ≤ 2 ^ (D.r + 2) * ((∏ t : Fin D.r, ((D.astar t).1 : ℝ)) * (w₂.1 : ℝ)) := by
          rw [pow_add]
          nlinarith only [h3, h4, mul_le_mul h4 h3 zero_le_one (by positivity : (0 : ℝ) ≤ 2 ^ D.r)]
  -- `M ≤ 12 K_ξ W`
  have hW := Params.W_ge hP hL
  have hW1 : (1 : ℝ) ≤ C.P.W := le_trans (one_le_exp (by
    obtain ⟨hm, -⟩ := Params.m_facts hP hL; linarith only [hm])) hW
  have hKge := Params.Kξ_ge_exp hP hL
  have hK2 : (2 : ℝ) ≤ C.P.Kξ := by
    have h1 : (2 : ℝ) ≤ exp (29.9 * C.P.llN ^ 2) := by
      nlinarith only [add_one_le_exp (29.9 * C.P.llN ^ 2), hll,
        mul_nonneg (sub_nonneg.2 hll) (sub_nonneg.2 hll)]
    linarith only [hKge, h1]
  have hKpos : 0 < C.P.Kξ := by
    have : (2 : ℝ) ≤ C.P.Kξ := hK2
    exact_mod_cast (by linarith only [hK2] : (0 : ℝ) < C.P.Kξ)
  have hM12 : (C.P.M : ℝ) ≤ 12 * C.P.Kξ * C.P.W := by
    have h1 := Nat.lt_mul_div_succ C.P.M (by omega : 0 < 6 * C.P.Kξ)
    have h2 : (C.P.M : ℝ) < ((6 * C.P.Kξ : ℕ) : ℝ) * (((C.P.M / (6 * C.P.Kξ) : ℕ) : ℝ) + 1) := by
      exact_mod_cast h1
    have e : C.P.W = C.P.M / (6 * C.P.Kξ) := rfl
    rw [← e] at h2
    push_cast at h2
    nlinarith only [h2, mul_nonneg (by linarith only [hK2] : (0 : ℝ) ≤ C.P.Kξ) (sub_nonneg.2 hW1)]
  -- the positive pieces
  have hddpos : (0 : ℝ) < ((C.P.d : ℝ) + 1) * C.P.Λ0 := by
    obtain ⟨h1a, -⟩ := abs_le.1 hP.Λ13h_near
    have hl := hL.lam
    have h3 : (0 : ℝ) < ((C.P.Λ13h : ℚ) : ℝ) := by linarith only [h1a, hl]
    have h4 : (0 : ℚ) < C.P.Λ13h := by exact_mod_cast h3
    have : 1 ≤ C.P.Λ0 := by
      unfold Params.Λ0
      apply Nat.one_le_iff_ne_zero.2
      intro h
      have := Nat.ceil_eq_zero.1 h
      linarith only [this, h4]
    have h5 : (1 : ℝ) ≤ C.P.Λ0 := by exact_mod_cast this
    positivity
  have hG1 : (1 : ℝ) ≤ (D.GL1 w₂ C.d : ℝ) := by
    have : 1 ≤ D.GL1 w₂ C.d := by unfold NodeData.GL1; omega
    exact_mod_cast this
  have hdenpos : (0 : ℝ) < ((C.P.d : ℝ) + 1) * C.P.Λ0 * (D.GL1 w₂ C.d : ℝ) :=
    mul_pos hddpos (by linarith only [hG1])
  -- final chain
  set Pr : ℝ := ∏ t : Fin D.r, ((D.astar t).1 : ℝ) with hPr
  set E : ℝ := (C.P.Efun D.q : ℝ) with hEdef
  set a : ℝ := (w₁.1 : ℝ) with hadef
  set a2 : ℝ := (w₂.1 : ℝ) with ha2def
  set mO : ℝ := ((C.lam D w₁ w₂).natAbs : ℝ) with hmOdef
  set Mw : ℝ := (C.P.Mwed : ℝ) with hMwdef
  set Mp : ℝ := Mq with hMpdef
  set dd : ℝ := ((C.P.d : ℝ) + 1) * C.P.Λ0 with hdddef
  set GLv : ℝ := (D.GL1 w₂ C.d : ℝ) with hGLdef
  set W0 : ℝ := (C.boxW0 D w₂ : ℝ) with hW0def
  set W : ℝ := (C.P.W : ℝ) with hWdef
  set Kx : ℝ := (C.P.Kξ : ℝ) with hKxdef
  have haE : a ≤ E := by simp only [hadef, hEdef]; exact_mod_cast a2h
  have ha2E : a2 ≤ E := by simp only [ha2def, hEdef]; exact_mod_cast c2
  have ha2one : 1 ≤ a2 := by simp only [ha2def]; exact_mod_cast (by omega : 1 ≤ w₂.1)
  have ha0 : 0 ≤ a := by linarith only [haR]
  have hE0 : 0 ≤ E := by linarith only [haR, haE]
  have hPrpos : 0 < Pr := by linarith only [hPr1]
  have hMw0 : 0 < Mw := by
    have h1 := Params.Mwed_ge hP hL
    have h2 : 0 < exp ((89 / 2) * log (log (C.P.N : ℝ)) ^ 2) / 4 := by positivity
    simp only [hMwdef]; linarith only [h1, h2]
  have hMp0 : 0 < Mp := hMpos
  have hdd0 : 0 < dd := hddpos
  have hZZ : 0 < Mw ^ D.r * Mp := by positivity
  have hKp : 0 < Mw ^ D.r * Mp * dd * 2 ^ (D.r + 2) := by positivity
  have hK0 : 0 < Kx := by linarith only [hK2]
  set e32 : ℝ := exp (-32 * C.P.llN ^ 2) with he32
  set e33 : ℝ := exp (-33 * C.P.llN ^ 2) with he33
  have he32p : 0 < e32 := exp_pos _
  have he33p : 0 < e33 := exp_pos _
  have h65 : exp (-65 * C.P.llN ^ 2) = e32 * e33 := by
    rw [he32, he33, ← exp_add]; congr 1; ring
  have h24 : 24 * Kx * (Mw ^ D.r * Mp * dd * 2 ^ (D.r + 2)) * eL ≤ 3 * (e32 * e33) := by
    calc 24 * Kx * (Mw ^ D.r * Mp * dd * 2 ^ (D.r + 2)) * eL
        = 3 * (8 * Kx * (Mw ^ D.r * Mp * dd * 2 ^ (D.r + 2)) * eL) := by ring
      _ ≤ 3 * exp (-65 * C.P.llN ^ 2) := by gcongr
      _ = 3 * (e32 * e33) := by rw [h65]
  have hnd' : C.P.d = D.r + 1 + C.boxN D := hnd
  have hd_eq : a ^ C.P.d = a ^ D.r * a * a ^ C.boxN D := by
    rw [hnd', pow_add, pow_succ]
  have hadle : a2 * a ^ C.P.d ≤ E ^ D.r * E ^ 2 * a ^ C.boxN D := by
    rw [hd_eq]
    have h1 : a ^ D.r ≤ E ^ D.r := pow_le_pow_left₀ ha0 haE _
    have h2 : a ^ D.r * a ≤ E ^ D.r * E := mul_le_mul h1 haE ha0 (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ a ^ C.boxN D)
    have h4 := mul_le_mul ha2E h3 (by positivity) hE0
    calc a2 * (a ^ D.r * a * a ^ C.boxN D) ≤ E * (E ^ D.r * E * a ^ C.boxN D) := h4
      _ = _ := by ring
  have hGLR' : GLv ≤ 2 ^ (D.r + 2) * (Pr * a2) := hGLR
  have hmain : 24 * Kx * W * a ^ C.P.d * eL * (dd * GLv) ≤
      mO * (e32 * e33) * a ^ C.boxN D * W := by
    refine le_of_mul_le_mul_right ?_ hZZ
    calc 24 * Kx * W * a ^ C.P.d * eL * (dd * GLv) * (Mw ^ D.r * Mp)
        = 24 * Kx * W * a ^ C.P.d * eL * GLv * (Mw ^ D.r * Mp * dd) := by ring
      _ ≤ 24 * Kx * W * a ^ C.P.d * eL * (2 ^ (D.r + 2) * (Pr * a2)) * (Mw ^ D.r * Mp * dd) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGLR' (by positivity))
            (by positivity)
      _ = (24 * Kx * (Mw ^ D.r * Mp * dd * 2 ^ (D.r + 2)) * eL) * (W * a ^ C.P.d * Pr * a2) := by
          ring
      _ ≤ (3 * (e32 * e33)) * (W * a ^ C.P.d * Pr * a2) :=
          mul_le_mul_of_nonneg_right h24 (by positivity)
      _ = 3 * (e32 * e33) * W * Pr * (a2 * a ^ C.P.d) := by ring
      _ ≤ 3 * (e32 * e33) * W * Pr * (E ^ D.r * E ^ 2 * a ^ C.boxN D) :=
          mul_le_mul_of_nonneg_left hadle (by positivity)
      _ = (3 * (Pr * E ^ D.r) * E ^ 2) * ((e32 * e33) * a ^ C.boxN D * W) := by ring
      _ ≤ (mO * (Mw ^ D.r * Mp)) * ((e32 * e33) * a ^ C.boxN D * W) :=
          mul_le_mul_of_nonneg_right hA (by positivity)
      _ = mO * (e32 * e33) * a ^ C.boxN D * W * (Mw ^ D.r * Mp) := by ring
  have hmO0 : 0 ≤ mO := Nat.cast_nonneg _
  have hW0le : e33 * W / (dd * GLv) ≤ W0 := hpar6
  have hstepb : 24 * Kx * W * a ^ C.P.d * eL ≤ mO * (e32 * W0 * a ^ C.boxN D) := by
    have h1 : 24 * Kx * W * a ^ C.P.d * eL ≤ mO * (e32 * e33) * a ^ C.boxN D * W / (dd * GLv) :=
      (le_div_iff₀ (mul_pos hdd0 (by linarith only [hG1]))).2 hmain
    refine h1.trans ?_
    have h2 : mO * (e32 * e33) * a ^ C.boxN D * W / (dd * GLv) =
        mO * (e32 * a ^ C.boxN D * (e33 * W / (dd * GLv))) := by
      field_simp
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left hW0le (by positivity : (0 : ℝ) ≤ e32 * a ^ C.boxN D)
    have h4 := mul_le_mul_of_nonneg_left h3 hmO0
    nlinarith only [h4]
  have hMa : (C.P.M : ℝ) * a ^ C.P.d * (1 + 2 / Kx) ≤ 24 * Kx * W * a ^ C.P.d := by
    have h1 : 1 + 2 / Kx ≤ 2 := by
      have : 2 / Kx ≤ 1 := by rw [div_le_one hK0]; exact hK2
      linarith only [this]
    have h2 : (C.P.M : ℝ) * (1 + 2 / Kx) ≤ 24 * Kx * W := by
      have hM0 : (0 : ℝ) ≤ C.P.M := Nat.cast_nonneg _
      nlinarith only [mul_le_mul_of_nonneg_left h1 hM0, hM12]
    have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg ha0 C.P.d)
    nlinarith only [h3]
  have hfin := mul_le_mul_of_nonneg_right hMa heLp.le
  have hRm' : mO * (e32 * W0 * a ^ C.boxN D) ≤ mO * (2 * (C.boxRmin D w₁ w₂ : ℝ)) :=
    mul_le_mul_of_nonneg_left hRm hmO0
  nlinarith only [hfin, hstepb, hRm']


theorem M_pow_le_lam_mul_boxRmin : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ D A,
    C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, P.APAdmissible D.anc w₁ w₂ →
      (P.M : ℝ) * (w₁.1 : ℝ) ^ P.d * (1 + 2 / P.Kξ) * L13 P.N (-1 / 5) ≤
        2 * ((C.lam D w₁ w₂).natAbs : ℝ) * (C.boxRmin D w₁ w₂ : ℝ) := by
  refine (M_pow_mul_le_lam_mul_boxRmin.and M_pow_le_lam_mul_boxRmin_numeric).mono ?_
  rintro P hP ⟨hgen, hL, hnum⟩ C hCP D A hset w₁ hw₁ w₂ hw₂ hadm
  subst hCP
  have hMp : (0 : ℝ) < (Mpair C.P.N : ℝ) := by
    unfold Mpair; exact_mod_cast Nat.ceil_pos.2 (exp_pos _)
  refine hgen C rfl D A hset w₁ hw₁ w₂ hw₂ (Mpair C.P.N) (L13 C.P.N (-1 / 5)) hMp (exp_pos _) ?_
    fun r hr => ?_
  · have h1 := hadm.2.1
    have e : w₂.2 * w₁.1 - w₁.2 * w₂.1 = w₂.2 * w₁.1 - w₂.1 * w₁.2 := by ring
    rw [e, div_le_iff₀ hMp] at h1
    exact h1
  · have h := hnum r hr
    have e1 : exp (65 * C.P.llN ^ 2) * exp (-65 * C.P.llN ^ 2) = 1 := by
      rw [← exp_add]; norm_num
    have e2 : exp (Lambda13 (C.P.N : ℝ) / 5) * L13 C.P.N (-1 / 5) = 1 := by
      unfold L13
      rw [← exp_add]
      have : Lambda13 (C.P.N : ℝ) / 5 + -1 / 5 * Lambda13 (C.P.N : ℝ) = 0 := by ring
      rw [this, exp_zero]
    have hL0 : 0 < L13 C.P.N (-1 / 5) := exp_pos _
    calc 8 * (C.P.Kξ : ℝ) * ((C.P.Mwed : ℝ) ^ r * (Mpair C.P.N : ℝ) *
            (((C.P.d : ℝ) + 1) * C.P.Λ0) * 2 ^ (r + 2)) * L13 C.P.N (-1 / 5)
        = (8 * (C.P.Kξ : ℝ) * ((C.P.Mwed : ℝ) ^ r * (Mpair C.P.N : ℝ) *
            (((C.P.d : ℝ) + 1) * C.P.Λ0) * 2 ^ (r + 2)) * exp (65 * C.P.llN ^ 2)) *
            L13 C.P.N (-1 / 5) * exp (-65 * C.P.llN ^ 2) := by
          calc _ = 8 * (C.P.Kξ : ℝ) * ((C.P.Mwed : ℝ) ^ r * (Mpair C.P.N : ℝ) *
                (((C.P.d : ℝ) + 1) * C.P.Λ0) * 2 ^ (r + 2)) * L13 C.P.N (-1 / 5) *
                (exp (65 * C.P.llN ^ 2) * exp (-65 * C.P.llN ^ 2)) := by rw [e1, mul_one]
            _ = _ := by ring
      _ ≤ exp (Lambda13 (C.P.N : ℝ) / 5) * L13 C.P.N (-1 / 5) * exp (-65 * C.P.llN ^ 2) := by
          gcongr
      _ = exp (-65 * C.P.llN ^ 2) := by rw [e2]; ring

/-- **The AP data at a point of the slice** (PDF p. 36): for `c̃ ∈ U_s ∩ B̃_mid`,
`z₀ = f_{c̃}(a₁)/q` (resp. `f_{c̃}(a₁)`) is positive and within `e^{−29(ln ln N)²}` of `X_s(a₁)`
(Lemma 4.2(1)); if `q ∣ z₀` and `q ∣ m_AP` then every `w̃(z₀ + m_AP z)` vanishes (`q > y_{s,a₁}`);
otherwise `g_AP = gcd(z₀, m_AP) ≤ L_N(1/3, 4.02) ≤ min(B, y_{s,a₁}^{3/10})`, `ω(m_AP) ≤ 2 ln N`,
`m_AP ≤ Q_AP`, no divisor of `m_AP` lies in `F_bad` (`m_AP` has no divisor in `S_bad` for
AP-admissible pairs), and `H/X₀ ∈ [L_N(1/3,−1/5), e^{−29(ln ln N)²}]` for `R ∈ [R_min, R_n]`
(Lemma 3.6(4)(i) and `|b₂a₁ − a₂b₁| ≥ E_q²/M_pair`). The hypotheses of Lemma 3.5(4)(a). -/
theorem ap_window_hyps_of_mem_sl_Bmid (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, w₂.2 * w₁.1 - w₂.1 * w₁.2 ≠ 0 →
    ∀ eL : ℝ, 0 < eL →
      (P.M : ℝ) * (w₁.1 : ℝ) ^ P.d * (1 + 2 / P.Kξ) * eL ≤
        2 * ((C.lam D w₁ w₂).natAbs : ℝ) * (C.boxRmin D w₁ w₂ : ℝ) → ∀ s : Bool,
      ∀ c ∈ C.sl D s ∩ C.Bmid,
        0 < C.Z0c D w₁ s c ∧
        |(((C.Z0c D w₁ s c).toNat : ℕ) : ℝ) - C.Xs D w₁ s| ≤
          exp (-29 * P.llN ^ 2) * C.Xs D w₁ s ∧
        ((D.q : ℤ) ∣ C.Z0c D w₁ s c → (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ) → ∀ z : ℤ,
          wt (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c + C.mAPs D w₁ w₂ s * z) = 0) ∧
        (¬ ((D.q : ℤ) ∣ C.Z0c D w₁ s c ∧ (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ)) →
          ∀ R ∈ Finset.Icc (C.boxRmin D w₁ w₂) (C.boxRn D w₁ w₂),
            APHyp P (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c).toNat
              (C.mAPs D w₁ w₂ s) ∧ C.mAPs D w₁ w₂ s ≤ QAP (C.tn D w₁ s).2 (C.tn D w₁ s).1 ∧
            ((∀ f ∈ P.Sbad, ¬ f ∣ Params.mAP D.anc w₁ w₂) →
              ∀ f ∈ Fbad P.N (C.tn D w₁ s).2 (C.tn D w₁ s).1, ¬ f ∣ C.mAPs D w₁ w₂ s) ∧
            APAsymp.X0 (C.Z0c D w₁ s c).toNat R (C.mAPs D w₁ w₂ s) * eL ≤
              APAsymp.H (C.mAPs D w₁ w₂ s) R ∧
            APAsymp.H (C.mAPs D w₁ w₂ s) R ≤
              APAsymp.X0 (C.Z0c D w₁ s c).toNat R (C.mAPs D w₁ w₂ s) * exp (-29 * P.llN ^ 2)) := by
  classical
  have H := f_bounds_of_mem_Bq.and (lam_bounds.and ((latBoxPrim_card_ν_tn_bounds hC).and
    ((gcd_Z0c_mAPs_le hC).and (lam_mul_boxRn_le_M_pow.and
    (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
      filter_upwards [eventually_LargeN] with N hL P hPN _
      subst hPN; exact hL))))))
  refine H.mono ?_
  rintro P hP ⟨hfb, hls, hnu, hgcd, hup, hL⟩ C hCP D A hset w₁ hw₁ w₂ hw₂ hcr0 eL heLp hlow' s c hc
  subst hCP
  obtain ⟨hcS, hcM⟩ := Finset.mem_inter.1 hc
  have hcBt : c ∈ C.Bt := by
    cases s
    · exact (Finset.mem_filter.1 (show c ∈ C.sliceO D from hcS)).1
    · exact (Finset.mem_filter.1 (show c ∈ C.sliceS D from hcS)).1
  obtain ⟨hlampos, hlamle, hqlam⟩ := hls C rfl D A hset w₁ hw₁ w₂ hw₂ hcr0
  obtain ⟨-, -, hnu3⟩ := hnu C rfl D A hset
  have hup' := hup C rfl D A hset w₁ hw₁ w₂ hw₂
  have hset' := hset
  obtain ⟨hHyp, -, hNH, -, -, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨-, hqp, hqb, -, -, -, hr, -⟩ := hNH
  obtain ⟨hBq1, hqQ⟩ := Params.bucket_range hP hL hqb
  have hmem : ∀ w ∈ A, w ∈ C.P.latBoxPrim D.q D.rq := fun w hw => C.A_subset_latBoxPrim hcl hw
  have hBqA : ∀ w ∈ A, w ∈ C.P.Bq D.q := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw)).1).1
  obtain ⟨a1, a2, a3, a4⟩ := C.ev_box_ints (hBqA w₁ hw₁)
  have hqpos : 0 < D.q := hqp.pos
  have hq1 : (1 : ℝ) ≤ D.q := by exact_mod_cast hqpos
  obtain ⟨hFlo, hFhi⟩ := hfb C rfl hHyp c hcBt D.q hBq1 hqQ w₁ (hBqA w₁ hw₁)
  obtain ⟨hadm1, hXpos, hlogX, hyc, hy100⟩ := hnu3 w₁ (hmem w₁ hw₁) s
  have hll : (105 : ℝ) ≤ C.P.llN := hL.loglog
  have hKge := Params.Kξ_ge_exp hP hL
  have hK2 : (2 : ℝ) ≤ C.P.Kξ := by
    have h1 : (2 : ℝ) ≤ exp (29.9 * C.P.llN ^ 2) := by
      nlinarith only [add_one_le_exp (29.9 * C.P.llN ^ 2), hll,
        mul_nonneg (sub_nonneg.2 hll) (sub_nonneg.2 hll)]
    linarith only [hKge, h1]
  have hK0 : (0 : ℝ) < C.P.Kξ := by linarith only [hK2]
  have hEq1 := C.ev_Efun_pos hP hL hBq1 hqQ
  have ha0 : (0 : ℝ) < (w₁.1 : ℝ) := by exact_mod_cast (by omega : 0 < w₁.1)
  obtain ⟨hMlo, -, -⟩ := Params.M_log hP hL
  obtain ⟨hm8, -, -, -⟩ := Params.m_facts hP hL
  have hMpos : (0 : ℝ) < C.P.M := by
    rcases Nat.eq_zero_or_pos C.P.M with h | h
    · rw [h] at hMlo; simp at hMlo; linarith only [hMlo, hm8]
    · exact_mod_cast h
  have hMa0 : (0 : ℝ) < (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d := mul_pos hMpos (pow_pos ha0 _)
  have h1K : 1 / (C.P.Kξ : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hK2
  have hFpos : (0 : ℝ) < (C.f c w₁.1 w₁.2 : ℝ) := by
    nlinarith only [hFlo, hMa0, h1K, mul_nonneg hMa0.le (sub_nonneg.2 h1K)]
  -- `Q_n`
  obtain ⟨Qn, hFQ, hlamQ, hQn, hXQ⟩ : ∃ Qn : ℕ, (Qn : ℤ) * C.Z0c D w₁ s c = C.f c w₁.1 w₁.2 ∧
      (Qn : ℤ) * C.lamS D w₁ w₂ s = C.lam D w₁ w₂ ∧ (Qn = D.q ∨ Qn = 1) ∧
      C.Xs D w₁ s * (Qn : ℝ) = (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d := by
    cases s
    · exact ⟨1, by simp [PolyCtx.Z0c], by simp [PolyCtx.lamS], Or.inr rfl, by simp [PolyCtx.Xs]⟩
    · refine ⟨D.q, ?_, ?_, Or.inl rfl, ?_⟩
      · have := C.sl_dvd D hcS (hmem w₁ hw₁)
        simp only [PolyCtx.Z0c, ite_true]
        exact Int.mul_ediv_cancel' this
      · simp only [PolyCtx.lamS, ite_true]
        exact Int.mul_ediv_cancel' hqlam
      · simp only [PolyCtx.Xs, ite_true]
        field_simp
  have hQpos : (0 : ℝ) < Qn := by
    rcases hQn with h | h <;> rw [h] <;> [exact_mod_cast hqpos; norm_num]
  have hQq : (Qn : ℝ) ≤ D.q := by
    rcases hQn with h | h
    · exact le_of_eq (by rw [h])
    · rw [h]; exact_mod_cast hq1
  have hZR : (C.Z0c D w₁ s c : ℝ) * Qn = (C.f c w₁.1 w₁.2 : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hFQ
    simp only [Int.cast_mul, Int.cast_natCast] at this
    linarith only [this]
  -- (1) positivity
  have hZpos : 0 < C.Z0c D w₁ s c := by
    have : (0 : ℝ) < (C.Z0c D w₁ s c : ℝ) := by
      by_contra h
      push Not at h
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg h hQpos.le, hZR, hFpos]
    exact_mod_cast this
  have hz0Z : (((C.Z0c D w₁ s c).toNat : ℕ) : ℤ) = C.Z0c D w₁ s c :=
    Int.toNat_of_nonneg hZpos.le
  have hz0R : (((C.Z0c D w₁ s c).toNat : ℕ) : ℝ) = (C.Z0c D w₁ s c : ℝ) := by
    exact_mod_cast hz0Z
  -- (2) closeness
  have h2K : 2 / (C.P.Kξ : ℝ) ≤ exp (-29 * C.P.llN ^ 2) := by
    rw [div_le_iff₀ hK0]
    have h1 : exp (-29 * C.P.llN ^ 2) * exp (29.9 * C.P.llN ^ 2) = exp (0.9 * C.P.llN ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have h2 : (2 : ℝ) ≤ exp (0.9 * C.P.llN ^ 2) := by
      nlinarith only [add_one_le_exp (0.9 * C.P.llN ^ 2), hll,
        mul_nonneg (sub_nonneg.2 hll) (sub_nonneg.2 hll)]
    linarith only [h1, h2, mul_le_mul_of_nonneg_left hKge (exp_pos (-29 * C.P.llN ^ 2)).le]
  have hclose : |(((C.Z0c D w₁ s c).toNat : ℕ) : ℝ) - C.Xs D w₁ s| ≤
      exp (-29 * C.P.llN ^ 2) * C.Xs D w₁ s := by
    rw [hz0R]
    have hXs0 : 0 < C.Xs D w₁ s := hXpos
    have hFd : |(C.f c w₁.1 w₁.2 : ℝ) - (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d| ≤
        2 / C.P.Kξ * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d) := by
      rw [abs_le]
      have e1 : (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d * (1 - 1 / C.P.Kξ) =
          C.P.M * (w₁.1 : ℝ) ^ C.P.d - 1 / C.P.Kξ * (C.P.M * (w₁.1 : ℝ) ^ C.P.d) := by ring
      have e2 : (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d * (1 + 2 / C.P.Kξ) =
          C.P.M * (w₁.1 : ℝ) ^ C.P.d + 2 / C.P.Kξ * (C.P.M * (w₁.1 : ℝ) ^ C.P.d) := by ring
      have h0 : 0 ≤ 1 / (C.P.Kξ : ℝ) := by positivity
      constructor <;> nlinarith only [hFlo, hFhi, e1, e2, mul_le_mul_of_nonneg_right
        (show 1 / (C.P.Kξ : ℝ) ≤ 2 / C.P.Kξ by
          rw [div_le_div_iff_of_pos_right hK0]; norm_num) hMa0.le]
    have key : |(C.Z0c D w₁ s c : ℝ) - C.Xs D w₁ s| * Qn ≤
        exp (-29 * C.P.llN ^ 2) * C.Xs D w₁ s * Qn := by
      have e : |(C.Z0c D w₁ s c : ℝ) - C.Xs D w₁ s| * Qn =
          |(C.f c w₁.1 w₁.2 : ℝ) - (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d| := by
        have e1 : |(C.Z0c D w₁ s c : ℝ) - C.Xs D w₁ s| * Qn =
            |((C.Z0c D w₁ s c : ℝ) - C.Xs D w₁ s) * Qn| := by
          rw [abs_mul, abs_of_pos hQpos]
        rw [e1]
        congr 1
        rw [sub_mul, hZR, hXQ]
      rw [e]
      calc _ ≤ 2 / C.P.Kξ * ((C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d) := hFd
        _ = 2 / C.P.Kξ * (C.Xs D w₁ s * Qn) := by rw [hXQ]
        _ ≤ exp (-29 * C.P.llN ^ 2) * (C.Xs D w₁ s * Qn) :=
            mul_le_mul_of_nonneg_right h2K (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right key hQpos
  -- relation of `m` and `m_O`
  have hmQ : (C.mAPs D w₁ w₂ s : ℝ) * Qn = ((C.lam D w₁ w₂).natAbs : ℝ) := by
    have h1 : ((C.lam D w₁ w₂).natAbs : ℕ) = Qn * C.mAPs D w₁ w₂ s := by
      rw [← hlamQ, Int.natAbs_mul, Int.natAbs_natCast]; rfl
    rw [h1]; push_cast; ring
  have hmQN : ((C.lam D w₁ w₂).natAbs : ℕ) = Qn * C.mAPs D w₁ w₂ s := by
    rw [← hlamQ, Int.natAbs_mul, Int.natAbs_natCast]; rfl
  have hm0 : 0 < C.mAPs D w₁ w₂ s := by
    rcases Nat.eq_zero_or_pos (C.mAPs D w₁ w₂ s) with h | h
    · rw [h] at hmQN; simp at hmQN; omega
    · exact h
  have hmle : (C.mAPs D w₁ w₂ s : ℝ) ≤ exp (1.6 * Lambda23 (C.P.N : ℝ)) := by
    have : (C.mAPs D w₁ w₂ s : ℝ) ≤ ((C.lam D w₁ w₂).natAbs : ℝ) := by
      rw [← hmQ]
      have : (1 : ℝ) ≤ Qn := by
        rcases hQn with h | h
        · rw [h]; exact hq1
        · simp [h]
      nlinarith only [this, Nat.cast_nonneg (α := ℝ) (C.mAPs D w₁ w₂ s),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) (C.mAPs D w₁ w₂ s)) (sub_nonneg.2 this)]
    exact this.trans hlamle
  have hj : D.j < C.P.J := hNH'.1
  refine ⟨hZpos, hclose, ?_, ?_⟩
  · -- (3) vanishing
    intro hqz hqm z
    have hycap := Params.ycap_le hP hL hj
    have hyq : (C.tn D w₁ s).2 < D.q := lt_of_le_of_lt (hyc.trans hycap) hqb.1
    have hu10 : 10 ≤ (C.tn D w₁ s).1 := by
      have := le_trans (le_max_left (10 : ℝ) _) hadm1.2.2.1
      exact_mod_cast this
    refine wt_zero_of_prime_dvd hy100 hu10 hqp hyq ?_
    exact dvd_add hqz (dvd_mul_of_dvd_left hqm z)
  · intro hbad R hR
    obtain ⟨hR1, hR2⟩ := Finset.mem_Icc.1 hR
    have hgc := hgcd C rfl D A hset' w₁ hw₁ w₂ hw₂ hcr0 s c hcS hZpos hbad
    have hZposR : (0 : ℝ) < (C.Z0c D w₁ s c : ℝ) := by exact_mod_cast hZpos
    have he200 : exp (-29 * C.P.llN ^ 2) ≤ 1 / 200 := by
      rw [show -29 * C.P.llN ^ 2 = -(29 * C.P.llN ^ 2) by ring, exp_neg]
      have h2 : 200 ≤ exp (29 * C.P.llN ^ 2) := by
        nlinarith only [add_one_le_exp (29 * C.P.llN ^ 2), hll]
      calc (exp (29 * C.P.llN ^ 2))⁻¹ ≤ (200 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
        _ = 1 / 200 := by norm_num
    have hXs0 : 0 < C.Xs D w₁ s := hXpos
    have hz_half : C.Xs D w₁ s / 2 ≤ (C.Z0c D w₁ s c : ℝ) := by
      have h1 := (abs_le.1 hclose).1
      rw [hz0R] at h1
      nlinarith only [h1, mul_le_mul_of_nonneg_right he200 hXs0.le, hXs0]
    have hlogdiff : |log ((C.Z0c D w₁ s c : ℝ)) - log (C.Xs D w₁ s)| ≤ 1 / 100 := by
      have h1 := abs_log_sub_le (by positivity : (0 : ℝ) < C.Xs D w₁ s / 2) hz_half
        (by linarith only [hXs0] : C.Xs D w₁ s / 2 ≤ C.Xs D w₁ s)
      refine h1.trans ?_
      rw [hz0R] at hclose
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < C.Xs D w₁ s / 2)]
      nlinarith only [hclose, mul_le_mul_of_nonneg_right he200 hXs0.le, hXs0]
    have hlog1 : |4 * ((C.tn D w₁ s).1 : ℝ) * (log ((C.tn D w₁ s).2 : ℝ) - κ0) -
        log ((((C.Z0c D w₁ s c).toNat : ℕ) : ℝ))| ≤ 1 := by
      rw [hz0R]
      have h1 := abs_le.1 hlogX
      have h2 := abs_le.1 hlogdiff
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    -- `Q_AP`, size, Fbad, window
    have hz13 : 13.1 * Lambda23 (C.P.N : ℝ) ≤ log ((((C.Z0c D w₁ s c).toNat : ℕ) : ℝ)) := by
      rw [hz0R]
      refine Params.log_Z_ge hP hL hBq1 hqQ (hBqA w₁ hw₁) ?_
      rw [div_le_iff₀ (by positivity)]
      have h1 : (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d ≤ 2 * (C.f c w₁.1 w₁.2 : ℝ) := by
        have e : (C.P.M : ℝ) * (w₁.1 : ℝ) ^ C.P.d * (1 - 1 / C.P.Kξ) =
            C.P.M * (w₁.1 : ℝ) ^ C.P.d - 1 / C.P.Kξ * (C.P.M * (w₁.1 : ℝ) ^ C.P.d) := by ring
        nlinarith only [mul_le_mul_of_nonneg_right h1K hMa0.le, hFlo, e]
      have h2 : (C.f c w₁.1 w₁.2 : ℝ) ≤ (C.Z0c D w₁ s c : ℝ) * D.q := by
        rw [← hZR]; exact mul_le_mul_of_nonneg_left hQq hZposR.le
      nlinarith only [h1, h2]
    have hQAP := Params.m_le_QAP hP hL hadm1 hlog1 hz13 hm0 hmle
    have hNpos : (0 : ℝ) < C.P.N := by
      have h1 := hL.logN
      rcases Nat.eq_zero_or_pos C.P.N with h | h
      · rw [h] at h1; simp at h1; norm_num at h1
      · exact_mod_cast h
    have hmN : C.mAPs D w₁ w₂ s ≤ C.P.N := by
      obtain ⟨e1, -⟩ := hL.scales
      have hU := hL.U
      have h1 : (C.mAPs D w₁ w₂ s : ℝ) ≤ C.P.N := by
        refine hmle.trans ?_
        calc exp (1.6 * Lambda23 (C.P.N : ℝ)) ≤ exp (log (C.P.N : ℝ)) :=
              exp_le_exp.2 (by rw [e1]; nlinarith only [hU, hm8])
          _ = _ := exp_log hNpos
      exact_mod_cast h1
    have hom := omega_le_two_log hm0 hmN
    -- Fbad
    have hFb : (∀ f ∈ C.P.Sbad, ¬ f ∣ Params.mAP D.anc w₁ w₂) →
        ∀ f ∈ Fbad C.P.N (C.tn D w₁ s).2 (C.tn D w₁ s).1, ¬ f ∣ C.mAPs D w₁ w₂ s := by
      intro hSb f hf hfm
      have hypos : 0 < (C.tn D w₁ s).2 := lt_of_lt_of_le (by positivity) hy100
      obtain ⟨k, ℓ, hℓ, hk2, hkJ, hyg⟩ : ∃ k ℓ, ℓ ≤ C.P.Lgrid ∧ 2 ≤ k ∧ k ≤ C.P.J ∧
          (C.tn D w₁ s).2 = C.P.ygrid k ℓ := by
        cases s
        · obtain ⟨ℓ, h1, h2, h3, h4⟩ := Params.tuned_spec (P := C.P)
            (X := (C.P.M : ℚ) * (w₁.1 : ℚ) ^ C.d) (k := min (D.j + 2) C.P.J) hypos
          exact ⟨_, ℓ, h1, h2, h3, h4⟩
        · obtain ⟨ℓ, h1, h2, h3, h4⟩ := Params.tuned_spec (P := C.P)
            (X := (C.P.M : ℚ) * (w₁.1 : ℚ) ^ C.d / D.q) (k := min (D.j + 2) C.P.J) hypos
          exact ⟨_, ℓ, h1, h2, h3, h4⟩
      have hsub := Params.fbad_subset_Sbad hk2 hkJ hℓ hadm1.2.2.2.1 hyg hadm1
      -- `m ∣ m_AP`
      obtain ⟨crZ, hcr⟩ : (D.q : ℤ) ∣ w₂.2 * w₁.1 - w₂.1 * w₁.2 := by
        have hlatw : ∀ w ∈ A, (D.q : ℤ) ∣ w.1 - (D.rq : ℤ) * w.2 := fun w hw =>
          (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw)).1).2
        have h1 := hlatw w₁ hw₁
        have h2 := hlatw w₂ hw₂
        have : w₂.2 * w₁.1 - w₂.1 * w₁.2 =
            w₂.2 * (w₁.1 - (D.rq : ℤ) * w₁.2) - w₁.2 * (w₂.1 - (D.rq : ℤ) * w₂.2) := by ring
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
      have hmAP : Params.mAP D.anc w₁ w₂ = (C.lam D w₁ w₂).natAbs := by
        have hcr' : w₂.2 * w₁.1 - w₁.2 * w₂.1 = D.q * crZ := by linarith only [hcr]
        have hcr2 : (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs = D.q * crZ.natAbs := by
          rw [hcr', Int.natAbs_mul, Int.natAbs_natCast]
        have hmA : Params.mAP D.anc w₁ w₂ = 3 * D.q * (∏ t : Fin D.r, D.anc.Δ t w₁) *
            ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q) := rfl
        have hlamN2 : (C.lam D w₁ w₂).natAbs =
            3 * (∏ t : Fin D.r, D.anc.Δ t w₁) * (D.q * crZ.natAbs) := by
          unfold PolyCtx.lam
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_prod, hcr, Int.natAbs_mul,
            Int.natAbs_natCast]
          rfl
        rw [hmA, hcr2, Nat.mul_div_cancel_left _ hqpos, hlamN2]
        ring
      have hdvd : C.mAPs D w₁ w₂ s ∣ Params.mAP D.anc w₁ w₂ := by
        rw [hmAP, hmQN]; exact Dvd.intro_left _ rfl
      exact hSb f (hsub hf) (dvd_trans hfm hdvd)
    refine ⟨⟨hadm1, hom, hgc.trans (min_le_right _ _), hlog1.trans (by norm_num)⟩, hQAP, hFb,
      ?_, ?_⟩
    · -- lower window bound
      show (((((C.Z0c D w₁ s c).toNat : ℕ) : ℝ)) - (C.mAPs D w₁ w₂ s : ℝ) * (R : ℝ)) *
        eL ≤ 2 * (C.mAPs D w₁ w₂ s : ℝ) * (R : ℝ)
      rw [hz0R]
      refine le_of_mul_le_mul_right ?_ hQpos
      have hL0 : 0 < eL := heLp
      have hmO0 : (0 : ℝ) ≤ ((C.lam D w₁ w₂).natAbs : ℝ) := Nat.cast_nonneg _
      have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
      have e1 : ((C.Z0c D w₁ s c : ℝ) - (C.mAPs D w₁ w₂ s : ℝ) * R) * eL * Qn =
          ((C.f c w₁.1 w₁.2 : ℝ) - ((C.lam D w₁ w₂).natAbs : ℝ) * R) * eL := by
        calc _ = ((C.Z0c D w₁ s c : ℝ) * Qn - ((C.mAPs D w₁ w₂ s : ℝ) * Qn) * R) *
              eL := by ring
          _ = _ := by rw [hZR, hmQ]
      have e2 : 2 * (C.mAPs D w₁ w₂ s : ℝ) * R * Qn = 2 * ((C.lam D w₁ w₂).natAbs : ℝ) * R := by
        calc _ = 2 * ((C.mAPs D w₁ w₂ s : ℝ) * Qn) * R := by ring
          _ = _ := by rw [hmQ]
      rw [e1, e2]
      have h1 : (C.f c w₁.1 w₁.2 : ℝ) * eL ≤
          2 * ((C.lam D w₁ w₂).natAbs : ℝ) * (C.boxRmin D w₁ w₂ : ℝ) :=
        (mul_le_mul_of_nonneg_right hFhi hL0.le).trans hlow'
      have h2 : (C.boxRmin D w₁ w₂ : ℝ) ≤ R := by exact_mod_cast hR1
      have h3 : 2 * ((C.lam D w₁ w₂).natAbs : ℝ) * (C.boxRmin D w₁ w₂ : ℝ) ≤
          2 * ((C.lam D w₁ w₂).natAbs : ℝ) * R :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      nlinarith only [h1, h3, mul_nonneg (mul_nonneg hmO0 hR0) hL0.le]
    · -- upper window bound
      show 2 * (C.mAPs D w₁ w₂ s : ℝ) * (R : ℝ) ≤
        (((((C.Z0c D w₁ s c).toNat : ℕ) : ℝ)) - (C.mAPs D w₁ w₂ s : ℝ) * (R : ℝ)) *
          exp (-29 * C.P.llN ^ 2)
      rw [hz0R]
      refine le_of_mul_le_mul_right ?_ hQpos
      have hmO0 : (0 : ℝ) ≤ ((C.lam D w₁ w₂).natAbs : ℝ) := Nat.cast_nonneg _
      have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
      have e1 : ((C.Z0c D w₁ s c : ℝ) - (C.mAPs D w₁ w₂ s : ℝ) * R) *
          exp (-29 * C.P.llN ^ 2) * Qn =
          ((C.f c w₁.1 w₁.2 : ℝ) - ((C.lam D w₁ w₂).natAbs : ℝ) * R) * exp (-29 * C.P.llN ^ 2) := by
        calc _ = ((C.Z0c D w₁ s c : ℝ) * Qn - ((C.mAPs D w₁ w₂ s : ℝ) * Qn) * R) *
              exp (-29 * C.P.llN ^ 2) := by ring
          _ = _ := by rw [hZR, hmQ]
      have e2 : 2 * (C.mAPs D w₁ w₂ s : ℝ) * R * Qn = 2 * ((C.lam D w₁ w₂).natAbs : ℝ) * R := by
        calc _ = 2 * ((C.mAPs D w₁ w₂ s : ℝ) * Qn) * R := by ring
          _ = _ := by rw [hmQ]
      rw [e1, e2]
      have h2 : (R : ℝ) ≤ (C.boxRn D w₁ w₂ : ℝ) := by exact_mod_cast hR2
      have h3 : 3 * ((C.lam D w₁ w₂).natAbs : ℝ) * R ≤
          exp (-29 * C.P.llN ^ 2) * (C.f c w₁.1 w₁.2 : ℝ) := by
        have :=
            mul_le_mul_of_nonneg_left h2
            (by positivity : (0 : ℝ) ≤ 3 * ((C.lam D w₁ w₂).natAbs : ℝ))
        calc 3 * ((C.lam D w₁ w₂).natAbs : ℝ) * R ≤ 3 * ((C.lam D w₁ w₂).natAbs : ℝ) *
            (C.boxRn D w₁ w₂ : ℝ) := this
          _ ≤ _ := hup'
          _ ≤ _ := mul_le_mul_of_nonneg_left hFlo (exp_pos _).le
      have h4 : exp (-29 * C.P.llN ^ 2) ≤ 1 := by linarith only [he200]
      nlinarith only [h3, mul_nonneg (sub_nonneg.2 h4) (mul_nonneg hmO0 hR0)]

/-- **The AP data at a point of the slice, AP-admissible pairs** (PDF p. 36):
`ap_window_hyps_of_mem_sl_Bmid` with
`e_L = L_N(1/3, −1/5)` (`M_pow_le_lam_mul_boxRmin`) and the `S_bad` hypothesis from admissibility.
-/
theorem ap_hyps_of_mem_sl_Bmid (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, P.APAdmissible D.anc w₁ w₂ → ∀ s : Bool,
      ∀ c ∈ C.sl D s ∩ C.Bmid,
        0 < C.Z0c D w₁ s c ∧
        |(((C.Z0c D w₁ s c).toNat : ℕ) : ℝ) - C.Xs D w₁ s| ≤
          exp (-29 * P.llN ^ 2) * C.Xs D w₁ s ∧
        ((D.q : ℤ) ∣ C.Z0c D w₁ s c → (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ) → ∀ z : ℤ,
          wt (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c + C.mAPs D w₁ w₂ s * z) = 0) ∧
        (¬ ((D.q : ℤ) ∣ C.Z0c D w₁ s c ∧ (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ)) →
          ∀ R ∈ Finset.Icc (C.boxRmin D w₁ w₂) (C.boxRn D w₁ w₂),
            APAsympHyp P (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c).toNat R
              (C.mAPs D w₁ w₂ s)) := by
  refine ((ap_window_hyps_of_mem_sl_Bmid hC).and (M_pow_le_lam_mul_boxRmin.and
    (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
      filter_upwards [eventually_LargeN] with N hL P hPN _
      subst hPN; exact hL)))).mono ?_
  rintro P hP ⟨hgen, hlow, hL⟩ C hCP D A hset w₁ hw₁ w₂ hw₂ hadm s c hc
  subst hCP
  obtain ⟨hBq1, hqQ⟩ := Params.bucket_range hP hL hset.2.2.1.2.2.1
  have hE1 := C.ev_Efun_pos hP hL hBq1 hqQ
  obtain ⟨h1, h2, h3, h4⟩ := hgen C rfl D A hset w₁ hw₁ w₂ hw₂ (hadm.cross_ne hE1)
    (L13 C.P.N (-1 / 5)) (exp_pos _) (hlow C rfl D A hset w₁ hw₁ w₂ hw₂ hadm) s c hc
  refine ⟨h1, h2, h3, fun hbad R hR => ?_⟩
  obtain ⟨a, b, c', d, e⟩ := h4 hbad R hR
  exact ⟨a, b, c' hadm.2.2, d, e⟩


end IntegerFactorization
