module

public import IntegerFactorization.Sec4.Lemma43.Lattice

@[expose] public section

/-!
# Lemma 4.3, part 5: depth-3 assemblies and slope-bin clustering.

Depth-3 assemblies (`nuB_sum_le`, `nuB_le_avg`, `var_cross`, `sum_subBlock_Wrat_sq_le`,
`sum_subBlock_Prune_le`, `Wrat_sub_Prune_le_card_Rq0`), then the slope-bin clustering counts
(`binCount_le`, `adjSum_le`, `bins_bad`, `Mbins_bounds`). `card_subBlock_fail_le` and `lemma_4_3`
are proved in `Sec4/Lemma43/Final.lean` (part 7).
-/

namespace IntegerFactorization

open Real
open Classical

/-! ### Depth-3 assemblies -/

open Classical in
/-- `∑_{B*} ν ≤ 2 q₀ μ_rat` (from `mu_step_exp`). -/
theorem nuB_sum_le (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w ∈ P.Bstar q s, P.nuB q s w ≤ 2 * q * P.μrat q s := by
  have H := (mu_step_exp hC).and Params.evLargeN
  refine H.mono fun P hP ⟨hexp, hL⟩ => ?_
  intro q s hs
  obtain ⟨g', hgs, -⟩ := Params.exists_mem_subBlock hP hL hs
  have hcardpos : 0 < (P.subBlock s).card := Finset.card_pos.2 ⟨g', hgs⟩
  have hI : (0 : ℝ) < (P.subBlock s).card := by exact_mod_cast hcardpos
  obtain ⟨hqp, -, -, -, -⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hw : ∀ w ∈ P.Bstar q s, P.nuB q s w / (2 * q) * (P.subBlock s).card ≤
      ∑ g ∈ P.subBlock s, P.Yab q s w g :=
    fun w hw => (le_div_iff₀ hI).1 (hexp q s hs w hw)
  have hsum := Finset.sum_le_sum hw
  rw [← Finset.sum_mul, ← Finset.sum_div, sum_Yab_eq P q s hcardpos] at hsum
  have h3 : (∑ w ∈ P.Bstar q s, P.nuB q s w) / (2 * q) * (P.subBlock s).card ≤
      P.μrat q s * (P.subBlock s).card := by linarith
  have h4 := (le_of_mul_le_mul_right h3 hI)
  have h5 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * q)).1 h4
  linarith

open Classical in
/-- `ν_{a,b} · E²/100 ≤ (ln N)^5 · 2 q₀ μ_rat` for `(a, b) ∈ B*`: `ν` is at most `(ln N)^5` times
every `ν_{a'}` (`nu_comp`), `|B*| ≥ E²/100` and `∑_{B*} ν ≤ 2 q₀ μ_rat`. -/
theorem nuB_le_avg (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s,
      P.nuB q s w * ((P.Efun q : ℝ) ^ 2 / 100) ≤ (log (P.N : ℝ)) ^ 5 * (2 * q * P.μrat q s) := by
  have H := (((nu_comp hC).and (mu_step_card hC)).and (nuB_sum_le hC)).and Params.evLargeN
  refine H.mono fun P hP ⟨⟨⟨hcomp, hcard⟩, hsum⟩, hL⟩ => ?_
  intro q s hs w hw
  have hlogN : 0 ≤ log (P.N : ℝ) := by linarith [hL.logN]
  have h1 : ((P.Bstar q s).card : ℝ) * P.nuB q s w ≤
      (log (P.N : ℝ)) ^ 5 * ∑ w'' ∈ P.Bstar q s, P.nuB q s w'' := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun w'' hw'' => hcomp q s hs w'' hw'' w hw
  have h2 := mul_le_mul_of_nonneg_left (hsum q s hs) (pow_nonneg hlogN 5)
  have h3 : P.nuB q s w * ((P.Efun q : ℝ) ^ 2 / 100) ≤ ((P.Bstar q s).card : ℝ) * P.nuB q s w := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hcard q s hs) (P.nuB_nonneg q s w)
  linarith

open Classical in
/-- `E² ≥ q e^{4Λ − 12}`. -/
theorem E2_ge_q {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hq : q.Prime)
    (hBq : P.B < q) (hqQ : q ≤ P.Q0) :
    (q : ℝ) * exp (4 * Lambda13 (P.N : ℝ) - 12) ≤ (P.Efun q : ℝ) ^ 2 := by
  obtain ⟨hE, -, h1000⟩ := Params.E_log hP hL hBq hqQ
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hE0 : (0 : ℝ) < P.Efun q := by linarith
  have hEe : exp (log (q : ℝ) / 2 + 2 * Lambda13 (P.N : ℝ) - 6) ≤ P.Efun q :=
    (Real.le_log_iff_exp_le hE0).1 hE
  have h := pow_le_pow_left₀ (exp_pos _).le hEe 2
  have e : exp (log (q : ℝ) / 2 + 2 * Lambda13 (P.N : ℝ) - 6) ^ 2 =
      q * exp (4 * Lambda13 (P.N : ℝ) - 12) := by
    rw [← exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * (log (q : ℝ) / 2 + 2 * Lambda13 (P.N : ℝ) - 6) =
        log q + (4 * Lambda13 (P.N : ℝ) - 12) := by
      push_cast; ring
    rw [this, exp_add, exp_log hq0]
  rwa [e] at h

/-- `2000 (ln N)^14 ≤ e^{2(ln ln N)²}`. -/
theorem polylog14_le {N : ℕ} (hL : LargeN N) :
    2000 * (log (N : ℝ)) ^ 14 ≤ exp (2 * log (log (N : ℝ)) ^ 2) := by
  have hl := hL.loglog
  have hlogN : 0 < log (N : ℝ) := by linarith [hL.logN]
  have hexp : exp (log (log (N : ℝ))) = log (N : ℝ) := exp_log hlogN
  have h14 : (log (N : ℝ)) ^ 14 = exp (14 * log (log (N : ℝ))) := by
    rw [show (14 : ℝ) * log (log (N : ℝ)) = ((14 : ℕ) : ℝ) * log (log (N : ℝ)) by norm_num,
      exp_nat_mul, hexp]
  have h2000 : (2000 : ℝ) ≤ exp (log (log (N : ℝ))) := by
    have h2 : (50 : ℝ) ≤ exp (log (log (N : ℝ)) / 2) := by
      have := add_one_le_exp (log (log (N : ℝ)) / 2); linarith
    calc (2000 : ℝ) ≤ 50 * 50 := by norm_num
      _ ≤ exp (log (log (N : ℝ)) / 2) * exp (log (log (N : ℝ)) / 2) :=
          mul_le_mul h2 h2 (by norm_num) (exp_pos _).le
      _ = exp (log (log (N : ℝ))) := by rw [← exp_add]; congr 1; ring
  calc 2000 * (log (N : ℝ)) ^ 14 ≤ exp (log (log (N : ℝ))) * exp (14 * log (log (N : ℝ))) := by
        rw [h14]
        exact mul_le_mul h2000 le_rfl (exp_pos _).le (exp_pos _).le
    _ = exp (15 * log (log (N : ℝ))) := by rw [← exp_add]; congr 1; ring
    _ ≤ exp (2 * log (log (N : ℝ)) ^ 2) := exp_le_exp.2 (by nlinarith)

/-- `(1 + e^{−26 x²})³ ≤ 1 + e^{−25 x²}` for `x ≥ 105`. -/
theorem one_add_cube_le {x : ℝ} (hx : 105 ≤ x) :
    (1 + exp (-26 * x ^ 2)) ^ 3 ≤ 1 + exp (-25 * x ^ 2) := by
  have he1 : exp (-26 * x ^ 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  have he0 := exp_pos (-26 * x ^ 2)
  have h7 : (7 : ℝ) ≤ exp (x ^ 2) := by
    have := add_one_le_exp (x ^ 2); nlinarith
  have e : exp (-25 * x ^ 2) = exp (-26 * x ^ 2) * exp (x ^ 2) := by
    rw [← exp_add]; congr 1; ring
  have h1 : (1 + exp (-26 * x ^ 2)) ^ 3 ≤ 1 + 7 * exp (-26 * x ^ 2) := by
    nlinarith [mul_nonneg he0.le (sub_nonneg.2 he1),
      mul_nonneg (mul_nonneg he0.le he0.le) (sub_nonneg.2 he1)]
  have h2 := mul_le_mul_of_nonneg_left h7 he0.le
  rw [e]; linarith

open Classical in
/-- **L4.3 sub-step (boundary fibers)**: boundary strips, from the leaf `bdry_fibre`: each
`(a₁, a₂)`-term is at most `E_I[1_{I_bdry}Y_{a₂}]` (as `Y_{a₁} ≤ 1`), summed over the
`≤ E²/(31q₀)` partners `a₁` of `a₂` (L3.6(2)); `E²/q₀ ≤ 200 μ_rat/L_N(1/3,−0.17)`. -/
theorem var_cross_bdry (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s, (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 then
        ∑ g ∈ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0) ≤
      L13 P.N (-0.01) * (P.subBlock s).card * P.μrat q s ^ 2 := by
  classical
  have Hnum : EvParams fun P => LargeN P.N ∧
      (1200 / 31 : ℝ) * L13 P.N (-0.19) ≤ L13 P.N (-0.01) * L13 P.N (-0.17) :=
    EvParams.of_eventually (by
      filter_upwards [eventually_LargeN,
        eventually_const_mul_L13_le (1200 / 31) (a := -0.19) (b := -0.18) (by norm_num)]
        with N hL hK P hPN _
      subst hPN
      refine ⟨hL, ?_⟩
      have e : L13 P.N (-0.01) * L13 P.N (-0.17) = L13 P.N (-0.18) := by
        rw [L13_mul]; norm_num
      rw [e]; exact hK)
  have H := (((bdry_fibre hC).and (mu_step_exp hC)).and (mu_lower_E hC)).and Hnum
  refine H.mono fun P hP ⟨⟨⟨hbf, hexp⟩, hμ⟩, hL, hnum⟩ => ?_
  intro q s hs
  obtain ⟨g', hgs, -⟩ := Params.exists_mem_subBlock hP hL hs
  have hcardpos : 0 < (P.subBlock s).card := Finset.card_pos.2 ⟨g', hgs⟩
  have hI : (0 : ℝ) < (P.subBlock s).card := by exact_mod_cast hcardpos
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have ha : 0 < L13 P.N (-0.17) := by unfold L13; exact exp_pos _
  have hLb : 0 < L13 P.N (-0.19) := by unfold L13; exact exp_pos _
  have hS : ∀ w ∈ P.Bstar q s, ∑ g ∈ P.Ibdry q s, P.Yab q s w g ≤
      6 * L13 P.N (-0.19) * ∑ g ∈ P.subBlock s, P.Yab q s w g := by
    intro w hw
    have h2' : P.nuB q s w / (2 * q) * (P.subBlock s).card ≤
        ∑ g ∈ P.subBlock s, P.Yab q s w g := (le_div_iff₀ hI).1 (hexp q s hs w hw)
    calc ∑ g ∈ P.Ibdry q s, P.Yab q s w g
        ≤ 3 * L13 P.N (-0.19) * (P.subBlock s).card * (P.nuB q s w / q) := hbf q s hs w hw
      _ = 6 * L13 P.N (-0.19) * (P.nuB q s w / (2 * q) * (P.subBlock s).card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2' (mul_nonneg (by norm_num) hLb.le)
  have hbound := sum_filter_le (P.Bstar q s)
    (fun w w' => w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1) (fun _ _ => inferInstance)
    (fun w w' => ∑ g ∈ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g)
    (fun w => ∑ g ∈ P.Ibdry q s, P.Yab q s w g) (fun _ => (1 : ℝ))
    ((P.Efun q : ℝ) ^ 2 / (31 * q))
    (fun w hw => Finset.sum_nonneg fun g _ => (Params.Yab_mem hP hL hs hw g).1)
    (fun w hw w' hw' _ => by
      rw [mul_one]
      exact Finset.sum_le_sum fun g _ => by
        have h1 := Params.Yab_mem hP hL hs hw g
        have h2 := Params.Yab_mem hP hL hs hw' g
        exact mul_le_of_le_one_right h1.1 h2.2)
    (fun w hw => by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (partner_card_le hP hL hs hw)
      intro w' hw'
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw'
      exact Finset.mem_filter.2 ⟨h1, h2.2⟩)
  have hconv : ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s,
      (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 then
        ∑ g ∈ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0) =
      ∑ w ∈ P.Bstar q s, ∑ w' ∈ (P.Bstar q s).filter
        (fun w' => w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1),
        ∑ g ∈ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g :=
    Finset.sum_congr rfl fun w _ => (Finset.sum_filter _ _).symm
  rw [hconv]
  refine hbound.trans ?_
  have hSum : ∑ w ∈ P.Bstar q s, ∑ g ∈ P.Ibdry q s, P.Yab q s w g ≤
      6 * L13 P.N (-0.19) * ((P.subBlock s).card * P.μrat q s) := by
    calc _ ≤ ∑ w ∈ P.Bstar q s, 6 * L13 P.N (-0.19) * ∑ g ∈ P.subBlock s, P.Yab q s w g :=
          Finset.sum_le_sum hS
      _ = 6 * L13 P.N (-0.19) * ∑ w ∈ P.Bstar q s, ∑ g ∈ P.subBlock s, P.Yab q s w g :=
          (Finset.mul_sum _ _ _).symm
      _ = _ := by rw [sum_Yab_eq P q s hcardpos]
  have hX0 : (0 : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / q := by positivity
  have hμ' : (P.Efun q : ℝ) ^ 2 / q * (L13 P.N (-0.17) / 200) ≤ P.μrat q s := by
    calc (P.Efun q : ℝ) ^ 2 / q * (L13 P.N (-0.17) / 200)
        = (P.Efun q : ℝ) ^ 2 / 100 * (L13 P.N (-0.17) / (2 * q)) := by ring
      _ ≤ _ := hμ q s hs
  have hμ0 : 0 ≤ P.μrat q s :=
    le_trans (mul_nonneg hX0 (div_nonneg ha.le (by norm_num))) hμ'
  have hXa : (P.Efun q : ℝ) ^ 2 / q * L13 P.N (-0.17) ≤ 200 * P.μrat q s := by linarith
  have hK0 : (0 : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) := by positivity
  have key : ((P.Efun q : ℝ) ^ 2 / (31 * q) *
        (6 * L13 P.N (-0.19) * ((P.subBlock s).card * P.μrat q s))) * L13 P.N (-0.17) ≤
      (L13 P.N (-0.01) * (P.subBlock s).card * P.μrat q s ^ 2) * L13 P.N (-0.17) := by
    calc _ = (6 / 31) * L13 P.N (-0.19) * (P.subBlock s).card * P.μrat q s *
          ((P.Efun q : ℝ) ^ 2 / q * L13 P.N (-0.17)) := by ring
      _ ≤ (6 / 31) * L13 P.N (-0.19) * (P.subBlock s).card * P.μrat q s *
          (200 * P.μrat q s) :=
          mul_le_mul_of_nonneg_left hXa
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hLb.le) hI.le) hμ0)
      _ = (1200 / 31 * L13 P.N (-0.19)) * ((P.subBlock s).card * P.μrat q s ^ 2) := by ring
      _ ≤ (L13 P.N (-0.01) * L13 P.N (-0.17)) * ((P.subBlock s).card * P.μrat q s ^ 2) :=
          mul_le_mul_of_nonneg_right hnum (mul_nonneg hI.le (sq_nonneg _))
      _ = _ := by ring
  refine le_trans (mul_le_mul_of_nonneg_left hSum hK0) ?_
  exact le_of_mul_le_mul_right key ha

open Classical in
/-- **L4.3 sub-step (interior fibers, `D < D_min`)**: from the leaves `small_pair` and `nu_comp`:
the pair term is `≤ (ln N)^9 |I| ν_w²/q`; `≤ 1 + 32D_min/9` partners with `D < D_min`
(`small_partner_card`); `ν ≤ 200 (ln N)^5 q μ/E²` (`nuB_le_avg`) and `∑ν ≤ 2qμ`; and
`q/E² ≤ e^{−(4Λ−12)} ≤ e^{−35(ln ln N)²}`; the statement keeps the weaker constant
`e^{−33(ln ln N)²}`. -/
theorem var_cross_small (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s, (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧
        pairD q w w' < P.Dmin q then
        ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0) ≤
      exp (-33 * P.llN ^ 2) * (P.subBlock s).card * P.μrat q s ^ 2 := by
  classical
  have H := ((((small_pair hC).and (nu_comp hC)).and (nuB_le_avg hC)).and (nuB_sum_le hC)).and
    Params.evLargeN
  refine H.mono fun P hP ⟨⟨⟨⟨hpair, hcomp⟩, havg⟩, hsum⟩, hL⟩ => ?_
  intro q s hs
  obtain ⟨g', hgs, -⟩ := Params.exists_mem_subBlock hP hL hs
  have hcardpos : 0 < (P.subBlock s).card := Finset.card_pos.2 ⟨g', hgs⟩
  have hI : (0 : ℝ) < (P.subBlock s).card := by exact_mod_cast hcardpos
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hE2pos : (0 : ℝ) < (P.Efun q : ℝ) ^ 2 := by positivity
  have hlogN : 0 < log (P.N : ℝ) := by linarith [hL.logN]
  have hμ0 : 0 ≤ P.μrat q s := by
    unfold Params.μrat Params.Wrat
    refine div_nonneg (Finset.sum_nonneg fun g hg => Finset.sum_nonneg fun w hw => ?_) hI.le
    exact (Params.Yab_mem hP hL hs hw g).1
  have hqne : (q : ℝ) ≠ 0 := hq0.ne'
  have hEne : (P.Efun q : ℝ) ≠ 0 := hEpos.ne'
  have hE2ne : (P.Efun q : ℝ) ^ 2 ≠ 0 := hE2pos.ne'
  have hDm0 : 0 ≤ P.Dmin q := by unfold Params.Dmin; positivity
  have hDmE : P.Dmin q * ((q : ℝ) / (P.Efun q) ^ 2) = exp (-35 * P.llN ^ 2) := by
    have h1 : (P.Efun q : ℝ) ^ 2 / q * ((q : ℝ) / (P.Efun q) ^ 2) = 1 := by field_simp
    calc P.Dmin q * ((q : ℝ) / (P.Efun q) ^ 2)
        = exp (-35 * P.llN ^ 2) * ((P.Efun q : ℝ) ^ 2 / q * ((q : ℝ) / (P.Efun q) ^ 2)) := by
          unfold Params.Dmin; ring
      _ = _ := by rw [h1, mul_one]
  have hqE : (q : ℝ) / (P.Efun q) ^ 2 ≤ exp (-35 * P.llN ^ 2) := by
    have h1 := E2_ge_q hP hL hqp hBq hq2
    have hΛ := hL.lamloglog
    have hΛ4 := hL.lam
    have hll : (35 : ℝ) * P.llN ^ 2 ≤ 4 * Lambda13 (P.N : ℝ) - 12 := by
      unfold Params.llN
      nlinarith [sq_nonneg (log (log (P.N : ℝ))), hL.loglog]
    rw [div_le_iff₀ hE2pos]
    have h2 : exp (35 * P.llN ^ 2) ≤ exp (4 * Lambda13 (P.N : ℝ) - 12) := exp_le_exp.2 hll
    have h3 : exp (-35 * P.llN ^ 2) * exp (35 * P.llN ^ 2) = 1 := by
      rw [← exp_add, show (-35 * P.llN ^ 2 + 35 * P.llN ^ 2 : ℝ) = 0 by ring, exp_zero]
    have h4 := mul_le_mul_of_nonneg_left h2 hq0.le
    calc (q : ℝ) = exp (-35 * P.llN ^ 2) * (q * exp (35 * P.llN ^ 2)) := by
          linear_combination (-(q : ℝ)) * h3
      _ ≤ exp (-35 * P.llN ^ 2) * (q * exp (4 * Lambda13 (P.N : ℝ) - 12)) :=
          mul_le_mul_of_nonneg_left h4 (exp_pos _).le
      _ ≤ exp (-35 * P.llN ^ 2) * (P.Efun q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (exp_pos _).le
  -- the sum over pairs
  have hbound := sum_filter_le (P.Bstar q s)
    (fun w w' => w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ pairD q w w' < P.Dmin q)
    (fun _ _ => inferInstance)
    (fun w w' => ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g)
    (fun w => (log (P.N : ℝ)) ^ 9 * ((P.subBlock s).card : ℝ) * (P.nuB q s w ^ 2 /
        q)) (fun _ => (1 : ℝ)) (1 + 32 * P.Dmin q / 9)
    (fun w hw => mul_nonneg (mul_nonneg (pow_nonneg hlogN.le 9) hI.le)
      (div_nonneg (sq_nonneg _) hq0.le))
    (fun w hw w' hw' hc => by
      rw [mul_one]
      have h1 := hpair q s hs w hw w' hw' hc.1 hc.2.1
      have h2 := hcomp q s hs w hw w' hw'
      have hν := P.nuB_nonneg q s w
      calc _ ≤ (log (P.N : ℝ)) ^ 4 * ((P.subBlock s).card : ℝ) * (P.nuB q s w * P.nuB q s w' /
          q) := h1
        _ ≤ (log (P.N : ℝ)) ^ 4 * ((P.subBlock s).card : ℝ) * (P.nuB q s w * ((log (P.N : ℝ)) ^ 5 *
            P.nuB q s w) / q) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hν) hq0.le)
              (mul_nonneg (pow_nonneg hlogN.le 4) hI.le)
        _ = (log (P.N : ℝ)) ^ 9 * ((P.subBlock s).card : ℝ) * (P.nuB q s w ^ 2 / q) := by ring)
    (fun w hw => by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_))
        (small_partner_card hP hL hs hw hDm0)
      intro w' hw'
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw'
      exact Finset.mem_filter.2 ⟨h1, h2.2⟩)
  have hconv : ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s,
      (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ pairD q w w' < P.Dmin q then
        ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0) =
      ∑ w ∈ P.Bstar q s, ∑ w' ∈ (P.Bstar q s).filter
        (fun w' => w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ pairD q w w' < P.Dmin q),
        ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g :=
    Finset.sum_congr rfl fun w _ => (Finset.sum_filter _ _).symm
  rw [hconv]
  refine hbound.trans ?_
  -- `ν ≤ M`, `∑ν² ≤ M ∑ν ≤ M · 2qμ`
  have hν_le : ∀ w ∈ P.Bstar q s, P.nuB q s w ≤ (log (P.N : ℝ)) ^ 5 * (2 * q * P.μrat q s) /
      ((P.Efun q : ℝ) ^ 2 / 100) :=
    fun w hw => (le_div_iff₀ (by linarith)).2 (havg q s hs w hw)
  have hsq : ∑ w ∈ P.Bstar q s, P.nuB q s w ^ 2 ≤
      (log (P.N : ℝ)) ^ 5 * (2 * q * P.μrat q s) / ((P.Efun q : ℝ) ^ 2 / 100) * (2 * q *
          P.μrat q s) := by
    calc ∑ w ∈ P.Bstar q s, P.nuB q s w ^ 2
        ≤ ∑ w ∈ P.Bstar q s, (log (P.N : ℝ)) ^ 5 * (2 * q * P.μrat q s) / ((P.Efun q : ℝ) ^ 2 /
            100) * P.nuB q s w :=
          Finset.sum_le_sum fun w hw => by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hν_le w hw) (P.nuB_nonneg q s w)
      _ = (log (P.N : ℝ)) ^ 5 * (2 * q * P.μrat q s) / ((P.Efun q : ℝ) ^ 2 / 100) *
          ∑ w ∈ P.Bstar q s, P.nuB q s w :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsum q s hs)
          (div_nonneg (mul_nonneg (pow_nonneg hlogN.le 5)
            (mul_nonneg (mul_nonneg (by norm_num) hq0.le) hμ0)) (by linarith))
  have hH : ∑ w ∈ P.Bstar q s, (log (P.N : ℝ)) ^ 9 * ((P.subBlock s).card : ℝ) * (P.nuB q s w ^ 2 /
      q) =
      (log (P.N : ℝ)) ^ 9 * ((P.subBlock s).card : ℝ) / q * ∑ w ∈ P.Bstar q s, P.nuB q s w ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hHle : ∑ w ∈ P.Bstar q s, (log (P.N : ℝ)) ^ 9 * ((P.subBlock s).card : ℝ) *
      (P.nuB q s w ^ 2 / q) ≤
      400 * (log (P.N : ℝ)) ^ 14 * ((P.subBlock s).card : ℝ) * P.μrat q s ^ 2 * ((q : ℝ) /
          (P.Efun q) ^ 2) := by
    rw [hH]
    calc _ ≤ (log (P.N : ℝ)) ^ 9 * ((P.subBlock s).card : ℝ) / q * ((log (P.N : ℝ)) ^ 5 * (2 * q *
        P.μrat q s) / ((P.Efun q : ℝ) ^ 2 / 100) * (2 * q * P.μrat q s)) :=
          mul_le_mul_of_nonneg_left hsq
            (div_nonneg (mul_nonneg (pow_nonneg hlogN.le 9) hI.le) hq0.le)
      _ = _ := by field_simp; ring
  -- the factor `(1 + 32 D_min/9) q/E²`
  have hKq : (1 + 32 * P.Dmin q / 9) * ((q : ℝ) / (P.Efun q) ^ 2) ≤ 5 * exp (-35 * P.llN ^ 2) := by
    have : (1 + 32 * P.Dmin q / 9) * ((q : ℝ) / (P.Efun q) ^ 2) =
        (q : ℝ) / (P.Efun q) ^ 2 + 32 / 9 * (P.Dmin q * ((q : ℝ) / (P.Efun q) ^ 2)) := by ring
    rw [this, hDmE]
    nlinarith [exp_pos (-35 * P.llN ^ 2)]
  have hnumA := polylog14_le hL
  have hll2 : P.llN = log (log (P.N : ℝ)) := rfl
  have hfin : 2000 * (log (P.N : ℝ)) ^ 14 * exp (-35 * P.llN ^ 2) ≤ exp (-33 * P.llN ^ 2) := by
    have h1 : 2000 * (log (P.N : ℝ)) ^ 14 ≤ exp (2 * P.llN ^ 2) := by rw [hll2]; exact hnumA
    have e : exp (-33 * P.llN ^ 2) = exp (2 * P.llN ^ 2) * exp (-35 * P.llN ^ 2) := by
      rw [← exp_add]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h1 (exp_pos _).le
  have hIμ : 0 ≤ (log (P.N : ℝ)) ^ 14 * ((P.subBlock s).card : ℝ) * P.μrat q s ^ 2 :=
    mul_nonneg (mul_nonneg (pow_nonneg hlogN.le 14) hI.le) (sq_nonneg _)
  calc (1 + 32 * P.Dmin q / 9) * ∑ w ∈ P.Bstar q s, (log (P.N : ℝ)) ^ 9 *
      ((P.subBlock s).card : ℝ) * (P.nuB q s w ^ 2 / q)
      ≤ (1 + 32 * P.Dmin q / 9) * (400 * (log (P.N : ℝ)) ^ 14 * ((P.subBlock s).card : ℝ) *
          P.μrat q s ^ 2 * ((q : ℝ) / (P.Efun q) ^ 2)) :=
        mul_le_mul_of_nonneg_left hHle (by linarith)
    _ = 400 * ((log (P.N : ℝ)) ^ 14 * ((P.subBlock s).card : ℝ) * P.μrat q s ^ 2) *
          ((1 + 32 * P.Dmin q / 9) * ((q : ℝ) / (P.Efun q) ^ 2)) := by ring
    _ ≤ 400 * ((log (P.N : ℝ)) ^ 14 * ((P.subBlock s).card : ℝ) * P.μrat q s ^ 2) * (5 * exp (-35 *
        P.llN ^ 2)) :=
        mul_le_mul_of_nonneg_left hKq (mul_nonneg (by norm_num) hIμ)
    _ = (2000 * (log (P.N : ℝ)) ^ 14 * exp (-35 * P.llN ^ 2)) * (((P.subBlock s).card : ℝ) *
        P.μrat q s ^ 2) := by ring
    _ ≤ exp (-33 * P.llN ^ 2) * (((P.subBlock s).card : ℝ) * P.μrat q s ^ 2) :=
        mul_le_mul_of_nonneg_right hfin (mul_nonneg hI.le (sq_nonneg _))
    _ = _ := by ring

open Classical in
/-- **L4.3 sub-step (interior fibers, `D ≥ D_min`)**: from the leaves `far_pair`, `far_lattice`,
`far_total`: pair term `≤ (1+e)|I|ν_wν_{w'}/q`, summed over `w'` on the lattice of `w`
(`∑ν ≤ (1+e)μ`), then over `w` (`∑ν_w/q ≤ (1+e)μ`); `(1+e)³ ≤ 1 + e^{−25(ln ln N)²}`. -/
theorem var_cross_far (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s, (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧
        P.Dmin q ≤ pairD q w w' then
        ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0) ≤
      (1 + exp (-25 * P.llN ^ 2)) * (P.subBlock s).card * P.μrat q s ^ 2 := by
  classical
  have H := ((((far_pair hC).and (far_lattice hC)).and (far_total hC))).and Params.evLargeN
  refine H.mono fun P hP ⟨⟨⟨hpair, hlat⟩, htot⟩, hL⟩ => ?_
  intro q s hs
  obtain ⟨g', hgs, -⟩ := Params.exists_mem_subBlock hP hL hs
  have hcardpos : 0 < (P.subBlock s).card := Finset.card_pos.2 ⟨g', hgs⟩
  have hI : (0 : ℝ) < (P.subBlock s).card := by exact_mod_cast hcardpos
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hμ0 : 0 ≤ P.μrat q s := by
    unfold Params.μrat Params.Wrat
    refine div_nonneg (Finset.sum_nonneg fun g hg => Finset.sum_nonneg fun w hw => ?_) hI.le
    exact (Params.Yab_mem hP hL hs hw g).1
  have he0 : 0 ≤ exp (-26 * P.llN ^ 2) := (exp_pos _).le
  have hbound := sum_filter_le (P.Bstar q s)
    (fun w w' => w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ P.Dmin q ≤ pairD q w w')
    (fun _ _ => inferInstance)
    (fun w w' => ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g)
    (fun w => (1 + exp (-26 * P.llN ^ 2)) * (P.subBlock s).card * (P.nuB q s w / q))
    (fun w' => P.nuB q s w') ((1 + exp (-26 * P.llN ^ 2)) * P.μrat q s)
    (fun w hw => mul_nonneg (mul_nonneg (by linarith) hI.le)
      (div_nonneg (P.nuB_nonneg q s w) hq0.le))
    (fun w hw w' hw' hc => by
      have h1 := hpair q s hs w hw w' hw' hc.1 hc.2.1 hc.2.2
      exact h1.trans (le_of_eq (by ring)))
    (fun w hw => by
      refine le_trans ?_ (hlat q s hs w hw)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w' _ _ => P.nuB_nonneg q s w')
      intro w' hw'
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw'
      exact Finset.mem_filter.2 ⟨h1, h2.2.1⟩)
  have hconv : ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s,
      (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ P.Dmin q ≤ pairD q w w' then
        ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0) =
      ∑ w ∈ P.Bstar q s, ∑ w' ∈ (P.Bstar q s).filter
        (fun w' => w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ P.Dmin q ≤ pairD q w w'),
        ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g :=
    Finset.sum_congr rfl fun w _ => (Finset.sum_filter _ _).symm
  rw [hconv]
  refine hbound.trans ?_
  have hsum : ∑ w ∈ P.Bstar q s, (1 + exp (-26 * P.llN ^ 2)) * (P.subBlock s).card *
      (P.nuB q s w / q) ≤ (1 + exp (-26 * P.llN ^ 2)) * (P.subBlock s).card *
        ((1 + exp (-26 * P.llN ^ 2)) * P.μrat q s) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (htot q s hs)
      (mul_nonneg (by linarith) hI.le)
  have hcube := one_add_cube_le (x := P.llN) (by unfold Params.llN; exact hL.loglog)
  calc (1 + exp (-26 * P.llN ^ 2)) * P.μrat q s *
        ∑ w ∈ P.Bstar q s, (1 + exp (-26 * P.llN ^ 2)) * (P.subBlock s).card *
          (P.nuB q s w / q)
      ≤ (1 + exp (-26 * P.llN ^ 2)) * P.μrat q s *
        ((1 + exp (-26 * P.llN ^ 2)) * (P.subBlock s).card *
          ((1 + exp (-26 * P.llN ^ 2)) * P.μrat q s)) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (by linarith) hμ0)
    _ = (1 + exp (-26 * P.llN ^ 2)) ^ 3 * ((P.subBlock s).card * P.μrat q s ^ 2) := by ring
    _ ≤ (1 + exp (-25 * P.llN ^ 2)) * ((P.subBlock s).card * P.μrat q s ^ 2) :=
        mul_le_mul_of_nonneg_right hcube (mul_nonneg hI.le (sq_nonneg _))
    _ = _ := by ring


theorem var_cross_numeric : EvParams fun P =>
    L13 P.N (-0.01) + exp (-33 * P.llN ^ 2) + exp (-25 * P.llN ^ 2) ≤ 99 / 10 ^ 7 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_polylog_L13_le 1 0 (ε := 0.01) (η := 1 / 10 ^ 7) (by norm_num)
      (by norm_num),
    eventually_exp_loglog_le (a := 33) (η := 1 / 10 ^ 7) (by norm_num) (by norm_num),
    eventually_exp_loglog_le (a := 25) (η := 1 / 10 ^ 7) (by norm_num) (by norm_num)]
    with N h1 h2 h3 P hPN _
  subst hPN
  simp only [pow_zero, one_mul] at h1
  unfold Params.llN
  linarith

open Classical in
/-- **L4.3 sub-step (second moment, off-diagonal terms)** (PDF pp. 33–34): the pairs
`(a, b) ≠ (a', b')` of `B*_{q₀}` that lie on the same lattice (`q₀ ∣ ab' − a'b`; other pairs have
disjoint supports) satisfy `∑_{(a,b)≠(a',b')} E_I[Y_{a,b}Y_{a',b'}] ≤ (1 + 99·10^{−7}) μ_rat²`:
boundary fibers, interior fibers with `D ≥ D_min` (L3.5(4)(a)) and `D < D_min` (L3.5(4)(b)), and
the uniform comparison of `∑_{a ∈ Λ_{q₀,r} ∩ B*} ν_a` with `μ_rat`. -/
theorem var_cross (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s, (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 then
        ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w' g else 0) ≤
      (1 + 99 / 10 ^ 7) * (P.subBlock s).card * P.μrat q s ^ 2 := by
  classical
  have H := ((var_cross_bdry hC).and (var_cross_small hC)).and
    ((var_cross_far hC).and var_cross_numeric)
  refine H.mono fun P _ ⟨⟨hb, hs⟩, hf, hnum⟩ => ?_
  intro q s hsl
  have h1 := hb q s hsl
  have h2 := hs q s hsl
  have h3 := hf q s hsl
  -- the pointwise decomposition of the sum over `I`
  have hpt : ∀ w w' : ℤ × ℤ,
      (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 then
        ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w' g else 0) =
      (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 then
        ∑ g ∈ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0) +
      (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ pairD q w w' < P.Dmin q then
        ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0) +
      (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ P.Dmin q ≤ pairD q w w' then
        ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0) := by
    intro w w'
    have hsd := Finset.sum_sdiff (P.Ibdry_subset q s)
      (f := fun g => P.Yab q s w g * P.Yab q s w' g)
    by_cases hA : w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1
    · by_cases hD : pairD q w w' < P.Dmin q
      · rw [ite_eq_left hA, ite_eq_left hA, ite_eq_left ⟨hA.1, hA.2, hD⟩,
          ite_eq_right (fun h => absurd h.2.2 (not_le.2 hD))]
        linarith
      · rw [ite_eq_left hA, ite_eq_left hA, ite_eq_right (fun h => hD h.2.2),
          ite_eq_left ⟨hA.1, hA.2, not_lt.1 hD⟩]
        linarith
    · rw [ite_eq_right hA, ite_eq_right hA, ite_eq_right (fun h => hA ⟨h.1, h.2.1⟩),
        ite_eq_right (fun h => hA ⟨h.1, h.2.1⟩)]
      ring
  have hsum : ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s,
      (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 then
        ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w' g else 0) =
      (∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s,
        (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 then
          ∑ g ∈ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0)) +
      (∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s,
        (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ pairD q w w' < P.Dmin q then
          ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0)) +
      (∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s,
        (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ P.Dmin q ≤ pairD q w w' then
          ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g else 0)) := by
    simp only [hpt, Finset.sum_add_distrib]
  rw [hsum]
  have hX : 0 ≤ ((P.subBlock s).card : ℝ) * P.μrat q s ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_right hnum hX
  nlinarith

/-- **L4.3 step (second moment)** (PDF pp. 33–34): diagonal, boundary fibers, interior
fibers with `D ≥ D_min` (L3.5(4)(a)) and `D < D_min` (L3.5(4)(b)), and the uniform comparison of
`∑_{a ∈ Λ_{q₀,r} ∩ B*} ν_a` with `μ_rat` give `Var_I(W_rat) ≤ 10^{−5}μ_rat²`, i.e.
`E_I[W_rat²] ≤ (1 + 10^{−5})μ_rat²`. -/
theorem sum_subBlock_Wrat_sq_le (hC : ClassicalInputs) : EvParams fun P => ∀ q s,
    P.LocalSetting q s →
    ∑ g ∈ P.subBlock s, P.Wrat q s g ^ 2 ≤
      (1 + 1 / 100000) * (P.subBlock s).card * P.μrat q s ^ 2 := by
  classical
  obtain ⟨N₀, h0⟩ := EvParams.of_eventually
    (Φ := fun P => LargeN P.N ∧ (10 : ℝ) ^ 8 ≤ L13 P.N 3.82) (by
    filter_upwards [eventually_LargeN, eventually_const_le_L13 ((10 : ℝ) ^ 8) (δ := 3.82)
      (by norm_num)] with N hL hK P hPN _
    subst hPN; exact ⟨hL, hK⟩)
  have H := (var_cross hC).and (L13_le_μrat hC)
  obtain ⟨N₁, h1⟩ := H
  refine ⟨max N₀ N₁, fun P hP hN q s hs => ?_⟩
  obtain ⟨hL, hK⟩ := h0 P hP (le_trans (le_max_left _ _) hN)
  obtain ⟨hcross, hmu⟩ := h1 P hP (le_trans (le_max_right _ _) hN)
  have hcr := hcross q s hs
  have hμ := hmu q s hs
  have hμ8 : (10 : ℝ) ^ 8 ≤ P.μrat q s := hK.trans hμ
  have hYm := fun w (hw : w ∈ P.Bstar q s) g => Params.Yab_mem hP hL hs hw g
  obtain ⟨g', hgs, -⟩ := Params.exists_mem_subBlock hP hL hs
  have hcardpos : 0 < (P.subBlock s).card := Finset.card_pos.2 ⟨g', hgs⟩
  have hcard0 : (0 : ℝ) < (P.subBlock s).card := by exact_mod_cast hcardpos
  have hqp : q.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hs.2.1).1).2
  -- `∑_g W = |I| μ`
  have hSW : ∑ g ∈ P.subBlock s, P.Wrat q s g = (P.subBlock s).card * P.μrat q s := by
    have hcne : ((P.subBlock s).card : ℝ) ≠ 0 := hcard0.ne'
    unfold Params.μrat; field_simp
  -- expand the square
  have hexp : ∑ g ∈ P.subBlock s, P.Wrat q s g ^ 2 =
      ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s, ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w' g :=
          by
    calc ∑ g ∈ P.subBlock s, P.Wrat q s g ^ 2
        = ∑ g ∈ P.subBlock s, ∑ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s,
            P.Yab q s w g * P.Yab q s w' g := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [sq]; unfold Params.Wrat; rw [Finset.sum_mul_sum]
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_comm]
  -- split into diagonal and cross terms
  have hsplit : ∀ w ∈ P.Bstar q s, ∑ w' ∈ P.Bstar q s, ∑ g ∈ P.subBlock s, P.Yab q s w g *
      P.Yab q s w' g =
      ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w g +
      ∑ w' ∈ P.Bstar q s, (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 then
        ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w' g else 0) := by
    intro w hw
    have hpt : ∀ w' ∈ P.Bstar q s, ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w' g =
        (if w' = w then ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w g else 0) +
        (if w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 then
          ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w' g else 0) := by
      intro w' _
      by_cases h1 : w' = w
      · subst h1; simp
      · by_cases h2 : (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1
        · have hc : w' ≠ w ∧ (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 := ⟨h1, h2⟩
          rw [ite_eq_right h1, ite_eq_left hc, zero_add]
        · rw [ite_eq_right h1, ite_eq_right (fun h => h2 h.2), zero_add]
          exact Finset.sum_eq_zero fun g _ => Params.Yab_mul_eq_zero hqp s g h2
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [ite_eq_left hw]
  have hdiag : ∑ w ∈ P.Bstar q s, ∑ g ∈ P.subBlock s, P.Yab q s w g * P.Yab q s w g ≤
      (P.subBlock s).card * P.μrat q s := by
    rw [← hSW]
    unfold Params.Wrat
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun w hw => ?_
    obtain ⟨h0, h1⟩ := hYm w hw g
    nlinarith
  rw [hexp, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hc1 : ((P.subBlock s).card : ℝ) * P.μrat q s ≤
      1 / 10 ^ 7 * ((P.subBlock s).card * P.μrat q s ^ 2) := by
    have h0 : (0 : ℝ) ≤ (P.subBlock s).card * P.μrat q s :=
      mul_nonneg hcard0.le (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hμ8 h0]
  linarith

/-- **L4.3 step (squarefree pruning)** (PDF p. 34): the expected number of
`(a, b) ∈ B*_{q₀}` with `p² ∣ z_{a,b}` for some `p ∈ P(ȳ_{a,b})` is `≪ B^{−0.9}E²_{q₀}/q₀ ≪
10^{−8}μ_rat`. -/
theorem sum_subBlock_Prune_le (hC : ClassicalInputs) : EvParams fun P => ∀ q s,
    P.LocalSetting q s →
      ∑ g ∈ P.subBlock s, (P.Prune q s g : ℝ) ≤ 1 / 10 ^ 8 * P.μrat q s * (P.subBlock s).card := by
  have H := (prune_step_pair.and prune_step_sum).and
    ((mu_lower_E hC).and prune_numeric_ev)
  refine H.mono fun P _ ⟨⟨hpair, hsum⟩, hlow, hnum⟩ => ?_
  intro q s hs
  have hI0 : (0 : ℝ) ≤ (P.subBlock s).card := Nat.cast_nonneg _
  calc ∑ g ∈ P.subBlock s, (P.Prune q s g : ℝ)
      ≤ ∑ g ∈ P.subBlock s, ∑ w ∈ P.Bstar q s, ∑ p ∈ dyadicPrimes (P.tbar q s w).2,
          P.pruneInd q s w p g := Finset.sum_le_sum fun g _ => P.prune_le_sum q s g
    _ = ∑ w ∈ P.Bstar q s, ∑ p ∈ dyadicPrimes (P.tbar q s w).2,
          ∑ g ∈ P.subBlock s, P.pruneInd q s w p g :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun w _ => Finset.sum_comm)
    _ ≤ ∑ w ∈ P.Bstar q s, ∑ p ∈ dyadicPrimes (P.tbar q s w).2, ((P.subBlock s).card *
          (2 / (q : ℝ) * (if (p : ℤ) ∣ w.1 then 1 / (p : ℝ) else 1 / (p : ℝ) ^ 2))) :=
        Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun p hp => hpair q s hs w hw p hp
    _ = (P.subBlock s).card * ∑ w ∈ P.Bstar q s, ∑ p ∈ dyadicPrimes (P.tbar q s w).2,
          (2 / (q : ℝ) * (if (p : ℤ) ∣ w.1 then 1 / (p : ℝ) else 1 / (p : ℝ) ^ 2)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by rw [Finset.mul_sum]
    _ ≤ (P.subBlock s).card * ((P.Efun q : ℝ) ^ 2 / q * (P.B : ℝ) ^ (-0.9 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hsum q s hs) hI0
    _ ≤ (P.subBlock s).card * (1 / 10 ^ 8 * ((P.Efun q : ℝ) ^ 2 / 100 *
          (L13 P.N (-0.17) / (2 * q)))) :=
        mul_le_mul_of_nonneg_left (hnum q hs.2.1) hI0
    _ ≤ (P.subBlock s).card * (1 / 10 ^ 8 * P.μrat q s) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hlow q s hs) (by norm_num)) hI0
    _ = 1 / 10 ^ 8 * P.μrat q s * (P.subBlock s).card := by ring

/-- **L4.3 step (from `W_rat` to `R_{q₀}`)** (PDF p. 34), deterministic: off `E_skew`,
every `(a, b) ∈ B*_{q₀}` with `Y_{a,b} ≠ 0` that is not pruned lies in `R_{q₀}(g₀, g₁)`, except
at most `ω(N) ≤ log₂ N` pairs with `gcd(ag₁ − bg₀, N) > 1` (by (3.2), as `ℓ > B > E²_{q₀}/q₀`);
and `Y_{a,b} ≤ 1` (Lemma 3.5(1)). -/
theorem Wrat_sub_Prune_le_card_Rq0 : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ g ∈ P.subBlock s, g ∈ P.Gbox → ¬ P.Eskew q g →
      P.Wrat q s g - P.Prune q s g - log P.N / log 2 ≤ (P.Rq0 g.1 g.2 q).card := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP q s hLS g hgs hgB hsk
  subst hPN
  obtain ⟨hNB, hadm, -, -⟩ := hLS
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, hqp⟩, hqexc, hq3N⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, -, -⟩ := Params.top_range hP hL hqtop hq2
  have hgB' := hgB
  simp only [Params.Gbox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hgB'
  obtain ⟨⟨⟨hg0, hg0'⟩, hg1, hg1'⟩, hcop, hcopN⟩ := hgB'
  have hqg : ¬ q ∣ g.1 * g.2 := fun h => hsk (Or.inl h)
  have hqg1 : ¬ q ∣ g.2 := fun h => hqg (dvd_mul_of_dvd_right h _)
  have hqN : ¬ q ∣ P.N := fun h => hq3N (dvd_mul_of_dvd_right h _)
  -- the tuned pair of `z_{a,b}` is good
  have htb : ∀ w ∈ P.Bstar q s, P.tbar q s w = P.tuned (zrat q g w) P.J ∧
      2 ^ 100 ≤ (P.tbar q s w).2 ∧ 10 ≤ (P.tbar q s w).1 := by
    intro w hw
    have hw' := Finset.mem_filter.1 hw
    have e := (hw'.2.2.2.2 g hgs).symm
    have hT := Params.rat_case hP hL hqtop hq2 hw'.1 hg0 hg0' hg1 hg1'
    have hb := hT.bounds hP hL
    rw [e]
    exact ⟨rfl, hb⟩
  have hY : ∀ w ∈ P.Bstar q s, 0 ≤ P.Yab q s w g ∧ P.Yab q s w g ≤ 1 := by
    intro w hw
    obtain ⟨-, hy, hu⟩ := htb w hw
    unfold Params.Yab
    split_ifs
    · exact ⟨(Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _),
        ((Rat.cast_le (K := ℝ)).2 (wt_le_one hy hu _)).trans_eq Rat.cast_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  set T := (P.Bstar q s).filter fun w => P.Yab q s w g ≠ 0 with hT
  -- `W_rat ≤ |T|`
  have hWT : P.Wrat q s g ≤ T.card := by
    unfold Params.Wrat
    rw [← Finset.sum_filter_ne_zero]
    calc ∑ w ∈ T, P.Yab q s w g ≤ ∑ _w ∈ T, (1 : ℝ) :=
          Finset.sum_le_sum fun w hw => (hY w (Finset.mem_filter.1 hw).1).2
      _ = T.card := by simp
  -- the three parts of `T`
  set PrS := (P.Bstar q s).filter fun w => P.Yab q s w g ≠ 0 ∧
    ∃ p ∈ dyadicPrimes (P.tbar q s w).2, (p : ℤ) ^ 2 ∣ Params.zab g.1 g.2 q w
  set BadN := T.filter fun w => Int.gcd (w.1 * g.2 - w.2 * g.1) P.N ≠ 1
  -- facts for points of `T`
  have hTfacts : ∀ w ∈ T, w ∈ P.latBoxPrim q (Params.rrat g.1 g.2 q) ∧
      (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 ∧ 0 <
          wt (P.tbar q s w).2 (P.tbar q s w).1 (Params.zab g.1 g.2 q w) := by
    intro w hw
    obtain ⟨hwB, hY0⟩ := Finset.mem_filter.1 hw
    have hwB' := Finset.mem_filter.1 hwB
    unfold Params.Yab at hY0
    split_ifs at hY0 with hc
    · have hpos : 0 < wt (P.tbar q s w).2 (P.tbar q s w).1 (Params.zab g.1 g.2 q w) := by
        rcases (wt_nonneg (P.tbar q s w).2 (P.tbar q s w).1
          (Params.zab g.1 g.2 q w)).lt_or_eq with h | h
        · exact h
        · exfalso; apply hY0; rw [← h]; simp
      refine ⟨?_, hc.2, hpos⟩
      simp only [Params.latBoxPrim, Params.latBox, Finset.mem_filter]
      exact ⟨⟨hwB'.1, inLam_rrat hqp hqg1 hc.2⟩, hwB'.2.1⟩
    · exact absurd rfl hY0
  have hsub : T ⊆ P.Rq0 g.1 g.2 q ∪ PrS ∪ BadN := by
    intro w hw
    by_cases hb : w ∈ BadN
    · exact Finset.mem_union_right _ hb
    by_cases hp : w ∈ PrS
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    obtain ⟨hlat, hdvd, hpos⟩ := hTfacts w hw
    have hgcd : Int.gcd (w.1 * g.2 - w.2 * g.1) P.N = 1 := by
      by_contra h; exact hb (Finset.mem_filter.2 ⟨hw, h⟩)
    -- the tuned pair of `z` is `tbar`
    have hzq : ((Params.zab g.1 g.2 q w : ℤ) : ℚ) = zrat q g w := by
      unfold Params.zab zrat
      rw [Int.cast_div hdvd (by exact_mod_cast hqp.ne_zero)]; push_cast; rfl
    have htz : P.tuned ((Params.zab g.1 g.2 q w : ℤ) : ℚ) P.J = P.tbar q s w := by
      rw [hzq]; exact ((htb w (Finset.mem_filter.1 hw).1).1).symm
    simp only [Params.Rq0, Finset.mem_filter]
    refine ⟨hlat, hgcd, ?_, ?_⟩
    · rw [htz]; exact hpos
    · intro p hpd
      rw [htz] at hpd
      by_contra hf
      push Not at hf
      have hz0 : 0 < Params.zab g.1 g.2 q w := by
        by_contra h; unfold wt at hpos; rw [ite_eq_right h] at hpos; exact lt_irrefl _ hpos
      have hpp : p.Prime := (Finset.mem_filter.1 hpd).2
      have hd : p ^ 2 ∣ (Params.zab g.1 g.2 q w).toNat :=
        (hpp.pow_dvd_iff_le_factorization (by omega)).2 (by omega)
      have hd' : (p : ℤ) ^ 2 ∣ Params.zab g.1 g.2 q w := by
        have : ((p ^ 2 : ℕ) : ℤ) ∣ ((Params.zab g.1 g.2 q w).toNat : ℤ) :=
            Int.natCast_dvd_natCast.2 hd
        rwa [Int.toNat_of_nonneg hz0.le, Nat.cast_pow] at this
      exact hp (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2,
        p, hpd, hd'⟩)
  -- `|BadN| ≤ ω(N)` by (3.2)
  have hΛh := abs_le.1 hP.Λ13h_near
  have hlam := hL.lam
  have hL1 : (1 : ℝ) ≤ P.Λ13h := by linarith
  have hN0 : P.N ≠ 0 := by have := hP.four_le_N; omega
  have he4 : exp (4 * (P.Λ13h : ℝ)) ≤ P.B := by
    have hBw := (Params.expWin_bounds hP.B_win).1
    have : exp (4 * (P.Λ13h : ℝ)) * 2 + 2 ≤ exp (18 * (P.Λ13h : ℝ)) := by
      have h14 : exp (18 * (P.Λ13h : ℝ)) = exp (4 * (P.Λ13h : ℝ)) * exp (14 * (P.Λ13h : ℝ)) := by
        rw [← exp_add]; ring_nf
      have : 4 ≤ exp (14 * (P.Λ13h : ℝ)) := by linarith [add_one_le_exp (14 * (P.Λ13h : ℝ))]
      have : 1 ≤ exp (4 * (P.Λ13h : ℝ)) := one_le_exp (by linarith)
      nlinarith
    linarith
  have hpick : ∀ w ∈ BadN, ∃ p ∈ P.N.primeFactors, (p : ℤ) ∣ w.1 * g.2 - w.2 * g.1 := by
    intro w hw
    have hg := (Finset.mem_filter.1 hw).2
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
    have hpz : (p : ℤ) ∣ ((Int.gcd (w.1 * g.2 - w.2 * g.1) P.N : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 hpg
    have h1 : (p : ℤ) ∣ w.1 * g.2 - w.2 * g.1 := hpz.trans (Int.gcd_dvd_left _ _)
    have h2 : p ∣ P.N := Int.natCast_dvd_natCast.1 (hpz.trans (Int.gcd_dvd_right _ _))
    exact ⟨p, Nat.mem_primeFactors.2 ⟨hp, h2, hN0⟩, h1⟩
  choose! pk hpk using hpick
  have hinj : Set.InjOn pk (BadN : Set (ℤ × ℤ)) := by
    intro w hw w' hw' heq
    have hw0 := (hTfacts w (Finset.mem_filter.1 hw).1).1
    have hw0' := (hTfacts w' (Finset.mem_filter.1 hw').1).1
    obtain ⟨hpm, hpd⟩ := hpk w hw
    obtain ⟨-, hpd'⟩ := hpk w' hw'
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hpN := Nat.dvd_of_mem_primeFactors hpm
    have hpB : P.B < pk w := hNB _ hpp hpN
    have hmq : Nat.Coprime (pk w) q :=
      (Nat.coprime_primes hpp hqp).2 (fun h => hqN (h ▸ hpN))
    have hmg : Nat.Coprime (pk w) g.2 := by
      refine (Nat.Prime.coprime_iff_not_dvd hpp).2 fun h => ?_
      have h1 : pk w ∣ Nat.gcd (g.1 * g.2) (3 * P.N) :=
        Nat.dvd_gcd (dvd_mul_of_dvd_right h g.1) (dvd_mul_of_dvd_right hpN 3)
      rw [hcopN] at h1
      exact hpp.one_lt.ne' (Nat.dvd_one.1 h1)
    rw [heq] at hpd
    rw [← heq] at hpd'
    have hbig := Params.five_Efun_sq_lt hP hL1 hqp hBq hq2
      (m := pk w) (le_trans he4 (by exact_mod_cast hpB.le))
    exact Params.latBoxPrim_eq_of_dvd hw0 hw0' hmq hmg (by rwa [heq]) hpd' hbig
  have hcardB : BadN.card ≤ P.N.primeFactors.card :=
    Finset.card_le_card_of_injOn pk (fun w hw => (hpk w hw).1) hinj
  have hω := card_primeFactors_mul_log_two_le P.N
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hB' : (BadN.card : ℝ) ≤ log P.N / log 2 := by
    rw [le_div_iff₀ hl2]
    have : (BadN.card : ℝ) ≤ P.N.primeFactors.card := by exact_mod_cast hcardB
    nlinarith
  -- assembly
  have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcard' : (T.card : ℝ) ≤ (P.Rq0 g.1 g.2 q).card + P.Prune q s g + BadN.card := by
    unfold Params.Prune; exact_mod_cast hcard
  linarith


/-! ### Slope-bin clustering (depth 2) -/

namespace Params

variable (P : Params)

open Classical in
/-- `N_α^{bad}`: the points of `R_{q₀}(g₀,g₁)` in the slope bin `K_α` with `a` divisible by some
`f ∈ S_bad` (i.e. `(a,b) ∈ B_bad-a`). -/
noncomputable def binBad (g₀ g₁ q α : ℕ) : ℕ :=
  ((P.Rq0 g₀ g₁ q).filter fun w => P.slopeBin w = α ∧ ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1).card

open Classical in
/-- `N_α^{good}`: the same off `B_bad-a`. -/
noncomputable def binGood (g₀ g₁ q α : ℕ) : ℕ :=
  ((P.Rq0 g₀ g₁ q).filter fun w => P.slopeBin w = α ∧ ¬ ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1).card

theorem binCount_le (g₀ g₁ q α : ℕ) :
    P.binCount g₀ g₁ q α ≤ P.binGood g₀ g₁ q α + P.binBad g₀ g₁ q α := by
  classical
  unfold binCount binGood binBad
  refine le_trans (Finset.card_le_card (t :=
    ((P.Rq0 g₀ g₁ q).filter fun w => P.slopeBin w = α ∧ ¬ ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∪
    ((P.Rq0 g₀ g₁ q).filter fun w => P.slopeBin w = α ∧ ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1)) ?_)
    (Finset.card_union_le _ _)
  intro w hw
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
  by_cases h : ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, h2, h⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, h2, h⟩)

end Params

/-- `∑_{|α−β| ≤ 1} a_α a_β ≤ 3 ∑_α a_α²`. -/
theorem adj_aux (M : ℕ) (a : ℕ → ℝ) :
    ∑ α ∈ Finset.range M, ∑ β ∈ Finset.range M,
      (if α ≤ β + 1 ∧ β ≤ α + 1 then a α * a β else 0) ≤ 3 * ∑ α ∈ Finset.range M, a α ^ 2 := by
  classical
  have hnbR : ∀ α : ℕ, (((Finset.range M).filter fun β => α ≤ β + 1 ∧ β ≤ α + 1).card : ℝ)
      ≤ 3 := by
    intro α
    have hs : ((Finset.range M).filter fun β => α ≤ β + 1 ∧ β ≤ α + 1) ⊆
        Finset.Icc (α - 1) (α + 1) := by
      intro β hβ
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hβ
      rw [Finset.mem_Icc]; omega
    have h2 := Finset.card_le_card hs
    rw [Nat.card_Icc] at h2
    have h3 : α + 1 + 1 - (α - 1) ≤ 3 := by omega
    exact_mod_cast h2.trans h3
  have hnbC : ∀ β : ℕ, (((Finset.range M).filter fun α => α ≤ β + 1 ∧ β ≤ α + 1).card : ℝ)
      ≤ 3 := by
    intro β
    have hs : ((Finset.range M).filter fun α => α ≤ β + 1 ∧ β ≤ α + 1) ⊆
        Finset.Icc (β - 1) (β + 1) := by
      intro α hα
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hα
      rw [Finset.mem_Icc]; omega
    have h2 := Finset.card_le_card hs
    rw [Nat.card_Icc] at h2
    have h3 : β + 1 + 1 - (β - 1) ≤ 3 := by omega
    exact_mod_cast h2.trans h3
  have hrow : ∑ α ∈ Finset.range M, ∑ β ∈ Finset.range M,
      (if α ≤ β + 1 ∧ β ≤ α + 1 then a α ^ 2 / 2 else 0) ≤
      3 / 2 * ∑ α ∈ Finset.range M, a α ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right (hnbR α) (show 0 ≤ a α ^ 2 / 2 by positivity)
    linarith
  have hcol : ∑ α ∈ Finset.range M, ∑ β ∈ Finset.range M,
      (if α ≤ β + 1 ∧ β ≤ α + 1 then a β ^ 2 / 2 else 0) ≤
      3 / 2 * ∑ α ∈ Finset.range M, a α ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right (hnbC β) (show 0 ≤ a β ^ 2 / 2 by positivity)
    linarith
  calc ∑ α ∈ Finset.range M, ∑ β ∈ Finset.range M,
        (if α ≤ β + 1 ∧ β ≤ α + 1 then a α * a β else 0)
      ≤ ∑ α ∈ Finset.range M, ∑ β ∈ Finset.range M,
        ((if α ≤ β + 1 ∧ β ≤ α + 1 then a α ^ 2 / 2 else 0) +
          (if α ≤ β + 1 ∧ β ≤ α + 1 then a β ^ 2 / 2 else 0)) := by
        refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
        by_cases h : α ≤ β + 1 ∧ β ≤ α + 1
        · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
          nlinarith [sq_nonneg (a α - a β)]
        · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]; simp
    _ = (∑ α ∈ Finset.range M, ∑ β ∈ Finset.range M,
          (if α ≤ β + 1 ∧ β ≤ α + 1 then a α ^ 2 / 2 else 0)) +
        (∑ α ∈ Finset.range M, ∑ β ∈ Finset.range M,
          (if α ≤ β + 1 ∧ β ≤ α + 1 then a β ^ 2 / 2 else 0)) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ 3 * ∑ α ∈ Finset.range M, a α ^ 2 := by linarith

namespace Params

variable (P : Params)

theorem adjSum_le (g₀ g₁ q : ℕ) :
    P.adjSum g₀ g₁ q ≤ 3 * ∑ α ∈ Finset.range P.Mbins, ((P.binCount g₀ g₁ q α : ℕ) : ℝ) ^ 2 :=
  adj_aux P.Mbins (fun α => ((P.binCount g₀ g₁ q α : ℕ) : ℝ))

end Params

/-- Converse of `inLam_rrat`: `(a, b) ∈ Λ_{q, r^{rat}}` gives `q ∣ a g₁ − b g₀`. -/
theorem lam_rrat_dvd {q g₀ g₁ : ℕ} (hq : q.Prime) (hg : ¬ q ∣ g₁) {w : ℤ × ℤ}
    (h : Params.InLam q (Params.rrat g₀ g₁ q) w) : (q : ℤ) ∣ w.1 * g₁ - w.2 * g₀ := by
  have := Fact.mk hq
  have h' : (q : ℤ) ∣ w.1 - (Params.rrat g₀ g₁ q : ℤ) * w.2 := h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h' ⊢
  push_cast at h' ⊢
  have hg1 : (g₁ : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hg
  unfold Params.rrat at h'
  rw [ZMod.natCast_zmod_val] at h'
  have hinv := mul_inv_cancel₀ hg1
  linear_combination (g₁ : ZMod q) * h' + ((g₀ : ZMod q) * w.2) * hinv

/-- Counting the pairs `(g₀, g₁) ∈ A × B` with `q ∣ a g₁ − b g₀`, for `B` of diameter `≤ D`,
`q ≤ D ≤ |B|` and `q ∤ a`: at most `2|A||B|/q`. -/
theorem count_fibre {A B : Finset ℕ} {D q : ℕ} (hq : 0 < q) (hqD : q ≤ D)
    (hB : ∀ x ∈ B, ∀ y ∈ B, y ≤ x → x - y ≤ D) (hDB : D ≤ B.card) {a b : ℤ}
    (hc : IsCoprime (q : ℤ) a) :
    (((A ×ˢ B).filter fun g : ℕ × ℕ => (q : ℤ) ∣ a * g.2 - b * g.1).card : ℝ) ≤
      2 * ((A ×ˢ B).card : ℝ) / q := by
  classical
  have h1 : ((A ×ˢ B).filter fun g : ℕ × ℕ => (q : ℤ) ∣ a * g.2 - b * g.1).card =
      ∑ x ∈ A, (B.filter fun y : ℕ => (q : ℤ) ∣ a * y - b * x).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  have h2 : ∀ x ∈ A, (B.filter fun y : ℕ => (q : ℤ) ∣ a * y - b * x).card ≤ D / q + 1 :=
    fun x _ => fiber_card_le hq hB hc x
  have h3 : ∑ x ∈ A, (B.filter fun y : ℕ => (q : ℤ) ∣ a * y - b * x).card ≤
      A.card * (D / q + 1) := by
    calc _ ≤ ∑ x ∈ A, (D / q + 1) := Finset.sum_le_sum h2
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have h5 := nat_div_add_one_le hq hqD
  have hDB' : (D : ℝ) ≤ B.card := by exact_mod_cast hDB
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [h1]
  calc ((∑ x ∈ A, (B.filter fun y : ℕ => (q : ℤ) ∣ a * y - b * x).card : ℕ) : ℝ)
      ≤ (A.card : ℝ) * ((D / q + 1 : ℕ) : ℝ) := by exact_mod_cast h3
    _ ≤ (A.card : ℝ) * (2 * (D : ℝ) / q) := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
    _ ≤ (A.card : ℝ) * (2 * (B.card : ℝ) / q) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact div_le_div_of_nonneg_right (by linarith) hq0.le
    _ = 2 * ((A ×ˢ B).card : ℝ) / q := by rw [Finset.card_product]; push_cast; ring

namespace Params

variable (P : Params)

open Classical in
/-- Pointwise bound for the bad slope-bin part: for `q ∤ g₀g₁` and `r^{rat}` non-skewed,
`∑_α N_{α,bad}² ≤ (E²/(31q)) · #{(a,b) ∈ B_q ∩ B_{bad-a} : q ∣ a g₁ − b g₀}`
(`N_{α,bad} ≤ |Λ ∩ B_q| ≤ E²/(31q)` and the bins are disjoint). -/
theorem binBad_sq_le (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {g : ℕ × ℕ} (hqp : q.Prime)
    (hq2 : q ≤ P.Q0) (hBq : P.B < q) (hnd : ¬ q ∣ g.1 * g.2)
    (hns : P.NonSkewed q (rrat g.1 g.2 q)) :
    ∑ α ∈ Finset.range P.Mbins, ((P.binBad g.1 g.2 q α : ℕ) : ℝ) ^ 2 ≤
      (P.Efun q : ℝ) ^ 2 / (31 * q) *
        ((((P.Bq q).filter fun w : ℤ × ℤ => (∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∧
          (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1).card : ℕ) : ℝ) := by
  classical
  have hg2 : ¬ q ∣ g.2 := fun h => hnd (dvd_mul_of_dvd_right h _)
  obtain ⟨T, hT⟩ : ∃ T : Finset (ℤ × ℤ),
      T = (P.Rq0 g.1 g.2 q).filter fun w => ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1 := ⟨_, rfl⟩
  have hTR : ∀ w ∈ T, w ∈ P.latBoxPrim q (rrat g.1 g.2 q) ∧ ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1 := by
    intro w hw
    rw [hT, Finset.mem_filter] at hw
    exact ⟨(Finset.mem_filter.1 hw.1).1, hw.2⟩
  have hTlat : T ⊆ P.latBox q (rrat g.1 g.2 q) := by
    intro w hw
    exact (Finset.mem_filter.1 (hTR w hw).1).1
  have hTsub : T ⊆ (P.Bq q).filter fun w : ℤ × ℤ => (∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∧
      (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 := by
    intro w hw
    obtain ⟨h1, h2⟩ := hTR w hw
    obtain ⟨hB, hLam, -⟩ := Params.mem_latBoxPrim h1
    exact Finset.mem_filter.2 ⟨hB, h2, lam_rrat_dvd hqp hg2 hLam⟩
  have hK : (T.card : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) :=
    (Nat.cast_le.2 (Finset.card_le_card hTlat)).trans
      (latBox_two_sided hP hL hqp hBq hq2 hns).2
  have hx : ∀ α, P.binBad g.1 g.2 q α = (T.filter fun w => P.slopeBin w = α).card := by
    intro α
    unfold Params.binBad
    congr 1
    ext w
    simp only [Finset.mem_filter, hT]
    tauto
  have hxT : ∀ α, P.binBad g.1 g.2 q α ≤ T.card := fun α => by
    rw [hx α]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hsum : ∑ α ∈ Finset.range P.Mbins, P.binBad g.1 g.2 q α ≤ T.card := by
    simp_rw [hx]
    calc ∑ α ∈ Finset.range P.Mbins, (T.filter fun w => P.slopeBin w = α).card
        = ∑ α ∈ Finset.range P.Mbins, ∑ w ∈ T, if P.slopeBin w = α then 1 else 0 :=
          Finset.sum_congr rfl fun α _ => Finset.card_filter _ _
      _ = ∑ w ∈ T, ∑ α ∈ Finset.range P.Mbins, if P.slopeBin w = α then 1 else 0 :=
          Finset.sum_comm
      _ ≤ ∑ w ∈ T, 1 := Finset.sum_le_sum fun w _ => by
          rw [Finset.sum_ite_eq]; split_ifs <;> simp
      _ = T.card := by simp
  have hK0 : (0 : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) := by positivity
  calc ∑ α ∈ Finset.range P.Mbins, ((P.binBad g.1 g.2 q α : ℕ) : ℝ) ^ 2
      ≤ ∑ α ∈ Finset.range P.Mbins, (P.Efun q : ℝ) ^ 2 / (31 * q) *
          ((P.binBad g.1 g.2 q α : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          ((Nat.cast_le.2 (hxT α)).trans hK) (Nat.cast_nonneg _)
    _ = (P.Efun q : ℝ) ^ 2 / (31 * q) *
          ((∑ α ∈ Finset.range P.Mbins, P.binBad g.1 g.2 q α : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) * (T.card : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.2 hsum) hK0
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card hTsub)) hK0

end Params

open Classical in
/-- **L4.3 sub-step (bad slope-bin part)** (PDF p. 34): on `{q₀ ∤ g₀g₁, r^{rat} ∈
F^{ns}}`, `E_I[∑_α N_{α,bad}²] ≤ (E_I #{(a,b) ∈ B_bad-a ∩ Λ_{q₀,r}})² ≤ L_N(1/3,−9.0)(E²/q₀)²
≤ L_N(1/3,−8.5) μ_rat²`. Proof: pointwise `∑_α N_{α,bad}² ≤ (E²/(31q₀)) · #{(a,b) ∈ B_bad-a :
q₀ ∣ ag₁ − bg₀}` (`binBad_sq_le`), swap the sums, count the `g ∈ I` on each line
(`count_fibre`), `|B_bad-a| ≤ L_N(1/3,−9.1)E²` (`mu_card_bada_L13`), and `μ_rat ≥ E²L_N(1/3,−0.17)
/(200q₀)` (`mu_lower_E`). -/
theorem bins_bad (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ g ∈ P.subBlock s, (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, ((P.binBad g.1 g.2 q α : ℕ) : ℝ) ^ 2 else 0) ≤
      L13 P.N (-8.5) * P.μrat q s ^ 2 * (P.subBlock s).card := by
  classical
  obtain ⟨N₁, h1⟩ := mu_card_bada_L13 hC
  obtain ⟨N₂, h2⟩ := mu_lower_E hC
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N ∧
      (80000 / 31 : ℝ) * L13 P.N (-9.1) ≤ L13 P.N (-8.5) * L13 P.N (-0.17) ^ 2) (by
    filter_upwards [eventually_LargeN,
      eventually_const_mul_L13_le (80000 / 31) (a := -9.1) (b := -8.84) (by norm_num)]
      with N hL hK P hPN _
    subst hPN
    refine ⟨hL, ?_⟩
    have e : L13 P.N (-8.5) * L13 P.N (-0.17) ^ 2 = L13 P.N (-8.84) := by
      rw [sq, L13_mul, L13_mul]; norm_num
    rw [e]; exact hK)
  refine ⟨max N₁ (max N₂ N₃), fun P hP hN q s hs => ?_⟩
  have hN1 : N₁ ≤ P.N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ P.N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN3 : N₃ ≤ P.N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  obtain ⟨hL, hnum⟩ := h3 P hP hN3
  have hBd := h1 P hP hN1 q s hs
  have hμ := h2 P hP hN2 q s hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  obtain ⟨hq', hqp, hq1, hq2, hqtop, hBq, -, -, -, -, hE0, hEq, hEpos,
      hq0⟩ := Params.adm_ctx hP hL hadm
  obtain ⟨-, hqbig, hqD⟩ := Params.skew_numerics hP hL hq'
  have ha : 0 < L13 P.N (-0.17) := by unfold L13; exact exp_pos _
  have hLb : 0 ≤ L13 P.N (-9.1) := by unfold L13; exact (exp_pos _).le
  have hLm : 0 ≤ L13 P.N (-8.5) := by unfold L13; exact (exp_pos _).le
  have hI0 : (0 : ℝ) ≤ (P.subBlock s).card := Nat.cast_nonneg _
  -- the number of `g ∈ I` on each line `q ∣ a g₁ − b g₀`
  have hcount : ∀ w ∈ P.Bq q,
      (((P.subBlock s).filter fun g : ℕ × ℕ => (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1).card : ℝ) ≤
        2 * ((P.subBlock s).card : ℝ) / q := by
    intro w hw
    obtain ⟨hb1, hb2, -, -⟩ := Params.box_facts hw
    have hw1pos : 0 < w.1 := by
      have : (0 : ℝ) < w.1 := by linarith
      exact_mod_cast this
    have hwq : w.1 < (q : ℤ) := by
      have : (w.1 : ℝ) < q := by linarith
      exact_mod_cast this
    have hqa : ¬ (q : ℤ) ∣ w.1 := fun h => absurd (Int.le_of_dvd hw1pos h) (not_le.2 hwq)
    have hcop : IsCoprime (q : ℤ) w.1 :=
      (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hqp).irreducible).2 hqa
    have := count_fibre (A := P.block s.1) (B := P.block s.2) (D := (P.G + 1) / P.nG)
      hqp.pos hqD (fun x hx y hy hxy => Params.block_diam hx hy hxy)
      (Params.block_card_ge hs2) (b := w.2) hcop
    simpa only [Params.subBlock] using this
  -- pointwise bound
  have hpt : ∀ g ∈ P.subBlock s,
      (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, ((P.binBad g.1 g.2 q α : ℕ) : ℝ) ^ 2 else 0) ≤
      (P.Efun q : ℝ) ^ 2 / (31 * q) *
        ((((P.Bq q).filter fun w : ℤ × ℤ => (∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∧
          (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1).card : ℕ) : ℝ) := by
    intro g _
    by_cases hc : g ∈ P.Gbox ∧ ¬ P.Eskew q g
    · rw [ite_eq_left hc]
      have hE := hc.2
      unfold Params.Eskew at hE
      rw [not_or, not_not] at hE
      exact Params.binBad_sq_le P hP hL hqp hq2 hBq hE.1 hE.2
    · rw [ite_eq_right hc]; positivity
  -- swapping the sums
  have hswap : ∑ g ∈ P.subBlock s,
      ((((P.Bq q).filter fun w : ℤ × ℤ => (∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∧
          (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1).card : ℕ) : ℝ) ≤
      (((P.Bq q).filter fun w : ℤ × ℤ => ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1).card : ℝ) *
        (2 * ((P.subBlock s).card : ℝ) / q) := by
    have e1 : ∀ g ∈ P.subBlock s,
        ((((P.Bq q).filter fun w : ℤ × ℤ => (∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∧
          (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1).card : ℕ) : ℝ) =
        ∑ w ∈ P.Bq q, (if (∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∧
          (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 then (1 : ℝ) else 0) := by
      intro g _
      rw [Finset.natCast_card_filter]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    calc ∑ w ∈ P.Bq q, ∑ g ∈ P.subBlock s, (if (∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∧
          (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 then (1 : ℝ) else 0)
        ≤ ∑ w ∈ P.Bq q, (if ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1 then
            2 * ((P.subBlock s).card : ℝ) / q else 0) := by
          refine Finset.sum_le_sum fun w hw => ?_
          by_cases hA : ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1
          · rw [ite_eq_left hA]
            have e : ∑ g ∈ P.subBlock s, (if (∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∧
                (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 then (1 : ℝ) else 0) =
                (((P.subBlock s).filter fun g : ℕ × ℕ =>
                  (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1).card : ℝ) := by
              rw [Finset.natCast_card_filter]
              exact Finset.sum_congr rfl fun g _ => by simp [hA]
            rw [e]; exact hcount w hw
          · rw [ite_eq_right hA]
            refine le_of_eq (Finset.sum_eq_zero fun g _ => ?_)
            simp [hA]
      _ = _ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  -- numerics
  have hK0 : (0 : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) := by positivity
  have hm0 : 0 ≤ (P.Efun q : ℝ) ^ 2 / 100 * (L13 P.N (-0.17) / (2 * q)) :=
    mul_nonneg (by positivity) (div_nonneg ha.le (by positivity))
  have hμ2 : ((P.Efun q : ℝ) ^ 2 / 100 * (L13 P.N (-0.17) / (2 * q))) ^ 2 ≤ P.μrat q s ^ 2 :=
    pow_le_pow_left₀ hm0 hμ 2
  have hT0 : (0 : ℝ) ≤ (P.Efun q : ℝ) ^ 4 / (q : ℝ) ^ 2 := by positivity
  have hTI : (0 : ℝ) ≤ (P.Efun q : ℝ) ^ 4 / (q : ℝ) ^ 2 * ((P.subBlock s).card : ℝ) / 40000 := by
    positivity
  calc ∑ g ∈ P.subBlock s, (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, ((P.binBad g.1 g.2 q α : ℕ) : ℝ) ^ 2 else 0)
      ≤ ∑ g ∈ P.subBlock s, (P.Efun q : ℝ) ^ 2 / (31 * q) *
        ((((P.Bq q).filter fun w : ℤ × ℤ => (∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∧
          (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1).card : ℕ) : ℝ) := Finset.sum_le_sum hpt
    _ = (P.Efun q : ℝ) ^ 2 / (31 * q) * ∑ g ∈ P.subBlock s,
        ((((P.Bq q).filter fun w : ℤ × ℤ => (∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) ∧
          (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1).card : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) *
        ((((P.Bq q).filter fun w : ℤ × ℤ => ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1).card : ℝ) *
          (2 * ((P.subBlock s).card : ℝ) / q)) := mul_le_mul_of_nonneg_left hswap hK0
    _ ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) *
        (L13 P.N (-9.1) * (P.Efun q : ℝ) ^ 2 * (2 * ((P.subBlock s).card : ℝ) / q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBd (by positivity)) hK0
    _ = 80000 / 31 * L13 P.N (-9.1) * (((P.Efun q : ℝ) ^ 4 / (q : ℝ) ^ 2 *
          ((P.subBlock s).card : ℝ)) / 40000) := by ring
    _ ≤ L13 P.N (-8.5) * L13 P.N (-0.17) ^ 2 * (((P.Efun q : ℝ) ^ 4 / (q : ℝ) ^ 2 *
          ((P.subBlock s).card : ℝ)) / 40000) := mul_le_mul_of_nonneg_right hnum hTI
    _ = L13 P.N (-8.5) * ((P.Efun q : ℝ) ^ 2 / 100 * (L13 P.N (-0.17) / (2 * q))) ^ 2 *
          ((P.subBlock s).card : ℝ) := by ring
    _ ≤ L13 P.N (-8.5) * P.μrat q s ^ 2 * (P.subBlock s).card := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ2 hLm) hI0

/-- `1 ≤ M_bins ≤ e^{Λ_{1/3}(N)}`. -/
theorem Mbins_bounds {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    (1 : ℝ) ≤ P.Mbins ∧ (P.Mbins : ℝ) ≤ exp (Lambda13 (P.N : ℝ)) := by
  obtain ⟨hM1, hM2⟩ := Params.expWin_bounds hP.Mbins_win
  have hΛ := abs_le.1 hP.Λ13h_near
  have hlam := hL.lam
  have hxl : (1000 : ℝ) ≤ 19 / 100 * (P.Λ13h : ℝ) := by linarith [hΛ.1]
  have hex := add_one_le_exp (19 / 100 * (P.Λ13h : ℝ))
  refine ⟨by linarith, ?_⟩
  have e : exp (Lambda13 (P.N : ℝ)) = exp (19 / 100 * (P.Λ13h : ℝ)) *
      exp (Lambda13 (P.N : ℝ) - 19 / 100 * (P.Λ13h : ℝ)) := by
    rw [← exp_add]; congr 1; ring
  have h3 : (3 : ℝ) ≤ exp (Lambda13 (P.N : ℝ) - 19 / 100 * (P.Λ13h : ℝ)) := by
    have := add_one_le_exp (Lambda13 (P.N : ℝ) - 19 / 100 * (P.Λ13h : ℝ))
    linarith [hΛ.2]
  have hpos := exp_pos (19 / 100 * (P.Λ13h : ℝ))
  rw [e]
  have := mul_le_mul_of_nonneg_left h3 hpos.le
  linarith

end IntegerFactorization
