import IntegerFactorization.Sec4.Lemma43.Basic

/-!
# Lemma 4.3, part 2: first moment and pruning (rounding boundary, sharp fibre chain,
`mu_step_*`, `prune_step_*`, `lemma_4_3_step_mu`).
-/

namespace IntegerFactorization

open Real
open Classical

/-- The numerics of `mu_card_round_sharp`: `T (E/8+1)(252 E e^{−29t²} + 1) ≤ E² e^{−28t²}` for
`T ≤ e^{5t}`, `E ≥ e^{1000 t²}`, `t ≥ 105`. -/
theorem mcr_numeric_sharp {E T t : ℝ} (hE : 1000 ≤ E) (hT0 : 0 ≤ T) (hTe : T ≤ exp (5 * t))
    (hEe : exp (1000 * t ^ 2) ≤ E) (ht : 105 ≤ t) :
    T * ((E / 8 + 1) * (12 * E * (21 * exp (-29 * t ^ 2)) + 1)) ≤
      E ^ 2 * exp (-28 * t ^ 2) := by
  have hE0 : 0 ≤ E := by linarith
  have ht2 : (11025 : ℝ) ≤ t ^ 2 := by nlinarith
  have hx := exp_pos (-28 * t ^ 2)
  have h1 : T * exp (-29 * t ^ 2) ≤ exp (-28 * t ^ 2) / 200 := by
    have a : exp (5 * t) * exp (-29 * t ^ 2) = exp (-28 * t ^ 2) * exp (5 * t - t ^ 2) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have b : exp (5 * t - t ^ 2) ≤ 1 / 200 := exp_le_inv_200 (by nlinarith)
    have c := mul_le_mul_of_nonneg_right hTe (exp_pos (-29 * t ^ 2)).le
    have d := mul_le_mul_of_nonneg_left b hx.le
    linarith
  have h2 : T ≤ E * exp (-28 * t ^ 2) / 700 := by
    have a : exp (1000 * t ^ 2) = exp (5 * t) * exp (972 * t ^ 2 - 5 * t) * exp (28 * t ^ 2) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have b : (700 : ℝ) ≤ exp (972 * t ^ 2 - 5 * t) := by
      have := add_one_le_exp (972 * t ^ 2 - 5 * t)
      nlinarith
    have c : exp (28 * t ^ 2) * exp (-28 * t ^ 2) = 1 := by rw [← exp_add]; norm_num
    have d : 700 * exp (5 * t) ≤ exp (5 * t) * exp (972 * t ^ 2 - 5 * t) :=
      by nlinarith [exp_pos (5 * t)]
    have e1 : exp (1000 * t ^ 2) * exp (-28 * t ^ 2) =
        exp (5 * t) * exp (972 * t ^ 2 - 5 * t) := by
      rw [a, mul_assoc, mul_assoc, c, mul_one]
    have f := mul_le_mul_of_nonneg_right hEe hx.le
    rw [e1] at f
    have g : 700 * T ≤ E * exp (-28 * t ^ 2) := by nlinarith
    linarith
  have h8 : E / 8 + 1 ≤ E / 7 := by linarith
  have s1 : (E / 8 + 1) * (12 * E * (21 * exp (-29 * t ^ 2)) + 1) ≤
      (E / 7) * (12 * E * (21 * exp (-29 * t ^ 2)) + 1) :=
    mul_le_mul_of_nonneg_right h8 (by have := mul_nonneg hE0 (exp_pos (-29 * t ^ 2)).le; linarith)
  have s2 := mul_le_mul_of_nonneg_left s1 hT0
  have a : E ^ 2 * (T * exp (-29 * t ^ 2)) ≤ E ^ 2 * (exp (-28 * t ^ 2) / 200) :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg E)
  have b : E * T ≤ E * (E * exp (-28 * t ^ 2) / 700) := mul_le_mul_of_nonneg_left h2 hE0
  nlinarith

open Classical in
/-- **L4.3 sub-step (rounding boundary, sharp)** (PDF p. 33): the pairs `(a, b) ∈ B_{q₀}` whose
tuned pair `(u₀, y*)` of `z_{a,b}(g)` is not constant over the sub-block `I` number at most
`O(M_G^{-1}) E² ≤ E²/1000`. (`ln z_{a,b}` varies by `≪ 1/M_G` over `I`, and the thresholds of
`u₀(·, B)` and `ℓ*(·, B)` are separated, so only a strip of `≪ M_G^{-1}E²` pairs meets one.) -/
theorem mu_card_round_sharp : EvParams fun P => ∀ q s, P.LocalSetting q s →
    (((P.Bq q).filter fun w : ℤ × ℤ =>
        ¬ ∀ g ∈ P.subBlock s, P.tuned (zrat q g w) P.J = P.tbar q s w).card : ℝ) ≤
      (P.Efun q : ℝ) ^ 2 * exp (-28 * P.llN ^ 2) := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP q s hs
  subst hPN
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  have hqI := Finset.mem_Ioc.1 (Finset.mem_filter.1 hq').1
  have hqp : q.Prime := (Finset.mem_filter.1 hq').2
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, hlq1, hlq2⟩ := Params.top_range hP hL hqtop hqI.2
  obtain ⟨hE1, hE2, hE0⟩ := Params.E_log hP hL hBq hqI.2
  have hEq := Params.Efun_lt hP hL hBq hqI.2
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  obtain ⟨hGlo, hGhi, hG0⟩ := Params.G_log hP hL
  obtain ⟨hB1, hB2, hB0⟩ := Params.B_log hP hL
  have ht105 : (105 : ℝ) ≤ P.llN := hL.loglog
  have hlam2 : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  have hlam := hL.lam
  have hlogN := hL.logN
  have ht2 : (11025 : ℝ) ≤ P.llN ^ 2 := hL.llN_sq
  obtain ⟨hbs0, hbs0'⟩ := Params.blockStart_range hP hL hq' hs1
  obtain ⟨hbs1, hbs1'⟩ := Params.blockStart_range hP hL hq' hs2
  -- the small parameters
  have hε : (2 : ℝ)⁻¹ ^ P.Plog ≤ exp (-29 * P.llN ^ 2) := by
    refine (Params.eta_le_exp P.Plog).trans (exp_le_exp.2 ?_)
    have hPl : (60 : ℝ) * (P.L2h : ℝ) ^ 2 + 40 ≤ P.Plog := by
      have h := Nat.le_ceil (60 * P.L2h ^ 2 + 40)
      have : ((60 * P.L2h ^ 2 + 40 : ℚ) : ℝ) ≤ ((⌈60 * P.L2h ^ 2 + 40⌉₊ : ℚ) : ℝ) := by
        exact_mod_cast h
      push_cast at this; exact this
    have hL2' : P.llN - 1 ≤ P.L2h := by
      have := (abs_le.1 hP.L2h_near).1
      unfold Params.llN; linarith
    have h3 : (P.llN - 1) ^ 2 ≤ (P.L2h : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hL2' 2
    nlinarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 21 * exp (-29 * P.llN ^ 2) := ⟨_, rfl⟩
  have hδhalf : δ ≤ 1 / 2 := by
    have := exp_le_inv_1e5 (show -29 * P.llN ^ 2 ≤ -100000 by nlinarith)
    rw [hδ]; linarith
  have hδ0 : (0 : ℝ) ≤ δ := by rw [hδ]; exact mul_nonneg (by norm_num) (exp_pos _).le
  -- the block `D` and the corner
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (P.G + 1) / P.nG := ⟨_, rfl⟩
  have hDn_nat : D * P.nG ≤ P.G + 1 := by rw [hD]; exact Nat.div_mul_le_self _ _
  have hGnat : 1 ≤ P.G := by
    have : 0 < P.G := by exact_mod_cast hG0
    exact this
  have hDn : (D : ℝ) * P.nG ≤ 2 * P.G := by
    have h1 : (D : ℝ) * P.nG ≤ P.G + 1 := by exact_mod_cast hDn_nat
    have h2 : (1 : ℝ) ≤ P.G := by exact_mod_cast hGnat
    linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hnGa : exp (30 * P.llN ^ 2) ≤ (P.nG : ℝ) := Params.nG_ge
  have hD4 : 4 * (D : ℝ) ≤ 8 * P.G * exp (-30 * P.llN ^ 2) := by
    have h1 : exp (-30 * P.llN ^ 2) * exp (30 * P.llN ^ 2) = 1 := by
      rw [← exp_add]; norm_num
    have h2 : (D : ℝ) * exp (30 * P.llN ^ 2) ≤ 2 * P.G :=
      (mul_le_mul_of_nonneg_left hnGa hD0).trans hDn
    have h3 := mul_le_mul_of_nonneg_right h2 (exp_pos (-30 * P.llN ^ 2)).le
    have h4 : (D : ℝ) * (exp (-30 * P.llN ^ 2) * exp (30 * P.llN ^ 2)) = D := by
      rw [h1, mul_one]
    linarith
  have hexp3029 : exp (-30 * P.llN ^ 2) ≤ exp (-29 * P.llN ^ 2) :=
    exp_le_exp.2 (by linarith only [sq_nonneg P.llN])
  -- every `ln̂ Y_J` is large
  have hY : (1 / 2 : ℚ) < P.lnh (P.Y P.J) := by
    obtain ⟨hy1, -, hy3, -, -⟩ := Params.Yk_facts hP hL (k := P.J)
    have h4 := Params.eta_le (P := P)
    have hr : (1 / 2 : ℝ) < (P.lnh (P.Y P.J) : ℝ) := by
      have := (abs_le.1 hy3).1
      linarith
    have hr' : ((1 / 2 : ℚ) : ℝ) < (P.lnh (P.Y P.J) : ℝ) := by push_cast; exact hr
    exact Rat.cast_lt.1 hr'
  -- bad pairs lie near thresholds
  have hbadthr : ∀ w ∈ P.Bq q,
      (¬ ∀ g ∈ P.subBlock s, P.tuned (zrat q g w) P.J = P.tbar q s w) →
      ∃ θ ∈ P.thresholds P.J, |(θ : ℝ) - log (((w.1 : ℝ) * P.blockStart s.2 -
        (w.2 : ℝ) * P.blockStart s.1) / q)| ≤ δ := by
    intro w hwB hnot
    push Not at hnot
    obtain ⟨g, hg, hgne⟩ := hnot
    obtain ⟨hg0m, hg1m⟩ := Finset.mem_product.1 hg
    obtain ⟨hg0, hg0'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg0m).1
    obtain ⟨hg1, hg1'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg1m).1
    -- tuned data at the corner and at `g`
    have hTX : P.TunedGood (zrat q (P.blockStart s.1, P.blockStart s.2) w) P.J 0.16 :=
      Params.rat_case hP hL hqtop hqI.2 hwB hbs0 hbs0' hbs1 hbs1'
    have hTg : P.TunedGood (zrat q g w) P.J 0.16 :=
      Params.rat_case hP hL hqtop hqI.2 hwB hg0 hg0' hg1 hg1'
    obtain ⟨hux1, hux2, -, -, hyx3, hyx4, -, -, -⟩ := hTX
    obtain ⟨hug1, hug2, -, -, hyg3, hyg4, -, -, -⟩ := hTg
    have hB99 : (0 : ℝ) < (P.B : ℝ) ^ (0.99 : ℝ) := Real.rpow_pos_of_pos hB0 _
    have hpx : 0 < (P.tuned (zrat q (P.blockStart s.1, P.blockStart s.2) w) P.J).2 := by
      have := lt_of_lt_of_le hB99 hyx3; exact_mod_cast this
    have hpg : 0 < (P.tuned (zrat q g w) P.J).2 := by
      have := lt_of_lt_of_le hB99 hyg3; exact_mod_cast this
    obtain ⟨θ, hθmem, hθ⟩ := Params.tuned_threshold hY hpx hpg hux2 hug2
      (fun h => hgne (h.symm.trans rfl))
    refine ⟨θ, hθmem, ?_⟩
    -- error terms
    obtain ⟨hlowb, hupb, herrb⟩ := Params.lnh_zrat hP hL hq' hwB (g := (P.blockStart s.1,
        P.blockStart s.2)) hbs0 hbs0' hbs1 hbs1'
    obtain ⟨hlowg, hupg, herrg⟩ := Params.lnh_zrat hP hL hq' hwB hg0 hg0' hg1 hg1'
    have hθR : |(θ : ℝ) - (P.lnh (zrat q (P.blockStart s.1, P.blockStart s.2) w) : ℝ)| ≤
        2 * |(P.lnh (zrat q (P.blockStart s.1, P.blockStart s.2) w) : ℝ) -
          (P.lnh (zrat q g w) : ℝ)| := by
      exact_mod_cast hθ
    -- the logarithms of the two values of `z` are close
    set zb : ℝ := ((zrat q (P.blockStart s.1, P.blockStart s.2) w : ℚ) : ℝ) with hzb
    set zg : ℝ := ((zrat q g w : ℚ) : ℝ) with hzg
    have hm : (0 : ℝ) < (P.Efun q : ℝ) * P.G / (4 * q) :=
      div_pos (mul_pos hEpos hG0) (by linarith)
    have hEne := hEpos.ne'
    have hGne := hG0.ne'
    have hqne := hq0.ne'
    have hbs := Params.blockStart_le_of_mem hg0m
    have hbs' := Params.blockStart_le_of_mem hg1m
    rw [← hD] at hbs hbs'
    have e1 : (P.blockStart s.1 : ℝ) ≤ g.1 := by exact_mod_cast hbs.1
    have e2 : (g.1 : ℝ) ≤ P.blockStart s.1 + D := by exact_mod_cast hbs.2
    have e3 : (P.blockStart s.2 : ℝ) ≤ g.2 := by exact_mod_cast hbs'.1
    have e4 : (g.2 : ℝ) ≤ P.blockStart s.2 + D := by exact_mod_cast hbs'.2
    obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hwB
    have hw1nn : (0 : ℝ) ≤ w.1 := by linarith
    have hw2nn : (0 : ℝ) ≤ w.2 := by linarith
    have hzbr : zb = ((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q :=
      Params.zrat_real q (P.blockStart s.1, P.blockStart s.2) w
    have hzgr : zg = ((w.1 : ℝ) * g.2 - (w.2 : ℝ) * g.1) / q := Params.zrat_real q g w
    have hnum : |(w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1 -
        ((w.1 : ℝ) * g.2 - (w.2 : ℝ) * g.1)| ≤ P.Efun q * D := by
      have a1 := mul_le_mul_of_nonneg_left (show (g.2 : ℝ) - P.blockStart s.2 ≤ D by linarith) hw1nn
      have a2 := mul_le_mul_of_nonneg_left (show (g.1 : ℝ) - P.blockStart s.1 ≤ D by linarith) hw2nn
      have a3 := mul_nonneg hw1nn (show (0 : ℝ) ≤ (g.2 : ℝ) - P.blockStart s.2 by linarith)
      have a4 := mul_nonneg hw2nn (show (0 : ℝ) ≤ (g.1 : ℝ) - P.blockStart s.1 by linarith)
      have a5 : (w.1 : ℝ) * D ≤ P.Efun q * D := mul_le_mul_of_nonneg_right hb2 hD0
      have a6 : (w.2 : ℝ) * D ≤ P.Efun q * D :=
        mul_le_mul_of_nonneg_right (by linarith) hD0
      rw [abs_le]; constructor <;> linarith
    have hdist : |zb - zg| ≤ P.Efun q * D / q := by
      rw [hzbr, hzgr, ← sub_div, abs_div, abs_of_pos hq0]
      exact div_le_div_of_nonneg_right hnum hq0.le
    have hlogd : |Real.log zb - Real.log zg| ≤ 8 * exp (-30 * P.llN ^ 2) := by
      refine (abs_log_sub_le hm hlowb hlowg).trans ?_
      have h1 : |zb - zg| / ((P.Efun q : ℝ) * P.G / (4 * q)) ≤
          (P.Efun q * D / q) / ((P.Efun q : ℝ) * P.G / (4 * q)) :=
        div_le_div_of_nonneg_right hdist hm.le
      refine h1.trans ?_
      have e : (P.Efun q * D / q) / ((P.Efun q : ℝ) * P.G / (4 * q)) = 4 * D / P.G := by
        first | (field_simp; done) | (field_simp; ring)
      rw [e, div_le_iff₀ hG0]
      linarith
    -- assemble
    have hz1 := abs_sub_le (θ : ℝ) (P.lnh (zrat q (P.blockStart s.1, P.blockStart s.2) w) : ℝ)
      (Real.log zb)
    have hz2 := abs_sub_le (P.lnh (zrat q (P.blockStart s.1, P.blockStart s.2) w) : ℝ)
      (Real.log zb) (P.lnh (zrat q g w) : ℝ)
    have hz3 := abs_sub_le (Real.log zb) (Real.log zg) (P.lnh (zrat q g w) : ℝ)
    have hz4 : |Real.log zg - (P.lnh (zrat q g w) : ℝ)| = |(P.lnh (zrat q g w) : ℝ) -
        Real.log zg| :=
      abs_sub_comm _ _
    have hz5 : |(P.lnh (zrat q (P.blockStart s.1, P.blockStart s.2) w) : ℝ) - Real.log zb| ≤
        (2 : ℝ)⁻¹ ^ P.Plog := herrb
    have hz6 : |(P.lnh (zrat q g w) : ℝ) - Real.log zg| ≤ (2 : ℝ)⁻¹ ^ P.Plog := herrg
    have hfin : |(θ : ℝ) - Real.log zb| ≤ δ := by
      linarith
    rw [hzbr] at hfin
    exact hfin
  -- the number of thresholds
  have hT := Params.thresholds_card (P := P) P.J
  have hℓN : (0 : ℝ) < log (P.N : ℝ) := by linarith
  have hJ4 : (4 : ℝ) ≤ P.J := by exact_mod_cast Params.four_le_J hP hL
  have hgs : ((P.J : ℝ) - 1) * ((P.Lgrid : ℝ) + 1) ≤ 12 * log (P.N : ℝ) * P.llN :=
    Params.grid_size hP hL
  have hLg : (P.Lgrid : ℝ) + 1 ≤ 4 * log (P.N : ℝ) * P.llN := by
    have h1 := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ (P.J : ℝ) - 1 by linarith)
      (show (0 : ℝ) ≤ (P.Lgrid : ℝ) + 1 by positivity)
    linarith
  obtain ⟨-, hQlo, hQhi⟩ := Params.Q0_facts hP hL
  obtain ⟨hm23, e2, e1, hmU⟩ := Params.m_facts hP hL
  have hucap : (P.ucap : ℝ) ≤ P.Lgrid := by
    have h1 : (6 * (P.ucap : ℚ) * P.ℓQ : ℚ) ≤ (P.Lgrid : ℚ) := Nat.le_ceil _
    have h2 : ((6 * (P.ucap : ℚ) * P.ℓQ : ℚ) : ℝ) ≤ (P.Lgrid : ℝ) := by exact_mod_cast h1
    push_cast at h2
    have hℓQ : (1 : ℝ) ≤ P.ℓQ := by
      have := (abs_le.1 (Params.ℓQ_near hP hL)).1
      linarith
    have h3 := mul_le_mul_of_nonneg_left hℓQ (show (0 : ℝ) ≤ 6 * (P.ucap : ℝ) by positivity)
    have h4 : (0 : ℝ) ≤ P.ucap := Nat.cast_nonneg _
    linarith
  have hTle : ((P.thresholds P.J).card : ℝ) ≤ exp (5 * P.llN) := by
    have h1 : ((P.thresholds P.J).card : ℝ) ≤ (P.ucap : ℝ) * ((P.Lgrid : ℝ) + 2) := by
      exact_mod_cast hT
    have hL0 : (0 : ℝ) ≤ P.Lgrid := Nat.cast_nonneg _
    have h2 : (P.ucap : ℝ) * ((P.Lgrid : ℝ) + 2) ≤ ((P.Lgrid : ℝ) + 2) * ((P.Lgrid : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have e : log (P.N : ℝ) = exp P.llN := (exp_log hℓN).symm
    have hte : P.llN ≤ exp P.llN := by linarith only [add_one_le_exp P.llN]
    have h4 : log (P.N : ℝ) * P.llN ≤ exp (2 * P.llN) := by
      rw [e]
      calc exp P.llN * P.llN ≤ exp P.llN * exp P.llN :=
            mul_le_mul_of_nonneg_left hte (exp_pos _).le
        _ = exp (2 * P.llN) := by rw [← exp_add]; congr 1; ring
    have hlt1 : (0 : ℝ) ≤ log (P.N : ℝ) * P.llN := mul_nonneg hℓN.le (by linarith only [ht105])
    have hlt2 : (1 : ℝ) ≤ log (P.N : ℝ) * P.llN := by
      have h1 : (1 : ℝ) ≤ log (P.N : ℝ) := by linarith
      have := mul_le_mul h1 ht105 (by norm_num) (by linarith)
      linarith only [this]
    have h3 : (P.Lgrid : ℝ) + 2 ≤ 5 * (log (P.N : ℝ) * P.llN) := by
      linarith only [hLg, hlt2]
    have h5 : ((P.Lgrid : ℝ) + 2) * ((P.Lgrid : ℝ) + 2) ≤
        (5 * (log (P.N : ℝ) * P.llN)) * (5 * (log (P.N : ℝ) * P.llN)) :=
      mul_self_le_mul_self (by linarith) h3
    have h6 : (log (P.N : ℝ) * P.llN) * (log (P.N : ℝ) * P.llN) ≤
        exp (2 * P.llN) * exp (2 * P.llN) := mul_self_le_mul_self hlt1 h4
    have h7 : exp (2 * P.llN) * exp (2 * P.llN) = exp (4 * P.llN) := by
      rw [← exp_add]; congr 1; ring
    have h8 : (25 : ℝ) ≤ exp P.llN := by linarith [add_one_le_exp P.llN]
    have h9 : exp (5 * P.llN) = exp P.llN * exp (4 * P.llN) := by
      rw [← exp_add]; congr 1; ring
    have h10 := mul_le_mul_of_nonneg_right h8 (exp_pos (4 * P.llN)).le
    linarith only [h1, h2, h5, h6, h7, h9, h10]
  have hEexp : exp (5 * P.llN + 1000) ≤ (P.Efun q : ℝ) := by
    rw [← Real.le_log_iff_exp_le hEpos]
    have hlq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hqp.one_lt.le)
    nlinarith only [hlq0, hE1, hlam2, sq_nonneg P.llN, ht105, sq_nonneg P.llN, hL.llN_ge,
        hL.lam, hL.lamloglog]
  -- the union bound
  have hEexp2 : exp (1000 * P.llN ^ 2) ≤ (P.Efun q : ℝ) := by
    rw [← Real.le_log_iff_exp_le hEpos]
    have hlq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hqp.one_lt.le)
    nlinarith only [hlq0, hE1, hlam2, sq_nonneg P.llN, ht105]
  have hmain : ∀ Bad : Finset (ℤ × ℤ), Bad ⊆ (P.thresholds P.J).biUnion
      (fun θ : ℚ => (P.Bq q).filter fun w : ℤ × ℤ =>
        |(θ : ℝ) - log (((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q)| ≤ δ) →
      (Bad.card : ℝ) ≤ (P.Efun q : ℝ) ^ 2 * exp (-28 * P.llN ^ 2) := by
    intro Bad hB
    have h1 : (Bad.card : ℝ) ≤ (((P.thresholds P.J).biUnion
      (fun θ : ℚ => (P.Bq q).filter fun w : ℤ × ℤ =>
        |(θ : ℝ) - log (((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q)| ≤
            δ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hB
    have h2 : ((((P.thresholds P.J).biUnion
      (fun θ : ℚ => (P.Bq q).filter fun w : ℤ × ℤ =>
        |(θ : ℝ) - log (((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q)| ≤
            δ)).card : ℕ) : ℝ) ≤
        ∑ θ ∈ P.thresholds P.J, (((P.Bq q).filter fun w : ℤ × ℤ =>
        |(θ : ℝ) - log (((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q)| ≤
            δ).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h3 : ∑ θ ∈ P.thresholds P.J, (((P.Bq q).filter fun w : ℤ × ℤ =>
        |(θ : ℝ) - log (((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q)| ≤
            δ).card : ℝ) ≤
        ∑ _θ ∈ P.thresholds P.J, (((P.Efun q : ℝ) / 8 + 1) * (12 * P.Efun q * δ + 1)) :=
      Finset.sum_le_sum fun θ _ => Params.strip_count_log hqp.pos hEpos hG0 hbs0' hbs1 hbs1'
        (θ : ℝ) δ hδ0 hδhalf
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    refine (h1.trans (h2.trans h3)).trans ?_
    rw [hδ]
    exact mcr_numeric_sharp hE0 (Nat.cast_nonneg _) hTle hEexp2 ht105
  refine hmain _ ?_
  intro w hw
  obtain ⟨hwB, hnot⟩ := Finset.mem_filter.1 hw
  obtain ⟨θ, hθ, hθd⟩ := hbadthr w hwB hnot
  exact Finset.mem_biUnion.2 ⟨θ, hθ, Finset.mem_filter.2 ⟨hwB, hθd⟩⟩

open Classical in
/-- **L4.3 sub-step (rounding boundary)** (PDF p. 33): the pairs `(a, b) ∈ B_{q₀}` whose
tuned pair `(u₀, y*)` of `z_{a,b}(g)` is not constant over the sub-block `I` number at most
`E²/1000` (the weak form of `mu_card_round_sharp`). -/
theorem mu_card_round : EvParams fun P => ∀ q s, P.LocalSetting q s →
    (((P.Bq q).filter fun w : ℤ × ℤ =>
        ¬ ∀ g ∈ P.subBlock s, P.tuned (zrat q g w) P.J = P.tbar q s w).card : ℝ) ≤
      (P.Efun q : ℝ) ^ 2 / 1000 := by
  refine (mu_card_round_sharp.and Params.evLargeN).mono fun P hP ⟨hsh, hL⟩ => ?_
  intro q s hs
  refine (hsh q s hs).trans ?_
  have h1 : exp (-28 * P.llN ^ 2) ≤ 1 / 100000 :=
    exp_le_inv_1e5 (by linarith only [hL.llN_sq])
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (P.Efun q : ℝ))
  linarith [sq_nonneg (P.Efun q : ℝ)]

/-- **L4.3 sub-step (`|B*_{q₀}|`)** (PDF p. 33): `B*_{q₀}` is `B_{q₀}`
(`|B_{q₀}| ≈ E²/32`), restricted to primitive pairs (density `6/π²`), minus the skewed residues
(`≤ 84 S_skew^{-2}E²`, from (3.2)), `B_{bad-a}` (`≤ L_N(1/3,−9.1)E²`) and the rounding-boundary
pairs (`O(M_G^{-1}E²)`). So `|B*| = (1 − o(1))(6/π²)E²/32 ≥ E²/100`. -/
-- UNCHECKED statement: the constant `1/100` (true density `6/(32π²) ≈ 0.019`, so
-- `1/100` has room) and that all the removed sets are as small as the paper claims.
theorem mu_step_card (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    (P.Efun q : ℝ) ^ 2 / 100 ≤ ((P.Bstar q s).card : ℝ) := by
  classical
  have H := (mu_card_primskew.and (mu_card_bada hC)).and mu_card_round
  refine H.mono fun P _ ⟨⟨hps, hbd⟩, hrd⟩ => ?_
  intro q s hs
  have h1 := hps q s hs
  have h2 := hbd q s hs
  have h3 := hrd q s hs
  set S := (P.Bq q).filter fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1 ∧
      P.NonSkewed q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val with hS
  set Bd := (P.Bq q).filter fun w : ℤ × ℤ => ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1 with hBd
  set Rd := (P.Bq q).filter fun w : ℤ × ℤ =>
    ¬ ∀ g ∈ P.subBlock s, P.tuned (zrat q g w) P.J = P.tbar q s w with hRd
  have hsub : S ⊆ (P.Bstar q s ∪ Bd) ∪ Rd := by
    intro w hw
    obtain ⟨hwB, hg, hns⟩ := Finset.mem_filter.1 hw
    by_cases hr : ∀ g ∈ P.subBlock s, P.tuned (zrat q g w) P.J = P.tbar q s w
    · by_cases hb : ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hwB, hb⟩))
      · refine Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨hwB, hg, ?_, hns, hr⟩))
        intro f hf hd
        exact hb ⟨f, hf, hd⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hwB, hr⟩)
  have hc : S.card ≤ (P.Bstar q s).card + Bd.card + Rd.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hc' : (S.card : ℝ) ≤ (P.Bstar q s).card + Bd.card + Rd.card := by exact_mod_cast hc
  nlinarith [sq_nonneg (P.Efun q : ℝ)]

/-- A window of the progression of valid second coordinates inside an interval `S = [lo, hi]`:
`c + q k ∈ S` for `k ≤ 2R`, `q ∣ a c − b g₀`, and `|S| ≤ q(2R+1) + 2q`. -/
theorem exists_window {S : Finset ℕ} {lo hi q : ℕ} (hS : S = Finset.Icc lo hi) (hq : q.Prime)
    (hqc : q ≤ S.card) {a b : ℤ} {g0 : ℕ} (ha : ¬ (q : ℤ) ∣ a) :
    ∃ c R : ℕ, (q : ℤ) ∣ a * c - b * g0 ∧ (∀ k ≤ 2 * R, c + q * k ∈ S) ∧
      S.card ≤ q * (2 * R + 1) + 2 * q := by
  haveI := Fact.mk hq
  have ha' : (a : ZMod q) ≠ 0 := by
    intro h; exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a q).1 h)
  have hcard : S.card = hi + 1 - lo := by rw [hS]; simp
  have hqpos := hq.pos
  have hlohi : lo + q ≤ hi + 1 := by
    have : q ≤ hi + 1 - lo := hcard ▸ hqc
    omega
  obtain ⟨i, hiq, hival⟩ : ∃ i : ℕ, i < q ∧ (lo : ZMod q) + (i : ZMod q) =
      (a : ZMod q)⁻¹ * ((b : ZMod q) * (g0 : ZMod q)) :=
    ⟨((a : ZMod q)⁻¹ * ((b : ZMod q) * (g0 : ZMod q)) - (lo : ZMod q)).val, ZMod.val_lt _, by
      rw [ZMod.natCast_zmod_val]; ring⟩
  have hvalid : (q : ℤ) ∣ a * ((lo + i : ℕ) : ℤ) - b * g0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hival, ← mul_assoc, mul_inv_cancel₀ ha', one_mul, sub_self]
  have hDq1 : q * ((hi - (lo + i)) / q) ≤ hi - (lo + i) := Nat.mul_div_le _ _
  have hDq2 := Nat.div_add_mod (hi - (lo + i)) q
  have hDq3 : (hi - (lo + i)) % q < q := Nat.mod_lt _ hqpos
  refine ⟨lo + i, ((hi - (lo + i)) / q) / 2, hvalid, ?_, ?_⟩
  · intro k hk
    have hk' : k ≤ (hi - (lo + i)) / q := le_trans hk (by omega)
    have : q * k ≤ q * ((hi - (lo + i)) / q) := Nat.mul_le_mul_left q hk'
    rw [hS, Finset.mem_Icc]
    omega
  · have : q * ((hi - (lo + i)) / q) ≤ q * (2 * (((hi - (lo + i)) / q) / 2) + 1) :=
      Nat.mul_le_mul_left q (by omega)
    omega

theorem nu_nonneg43 (X₀ : ℝ) (y₁ u₀ : ℕ) : 0 ≤ nu X₀ y₁ u₀ := by
  unfold nu
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => ?_)
  split_ifs <;> positivity

/-- The fibre progression `c + q k` (`0 ≤ k ≤ 2R`) of valid second coordinates for a fixed
`g₀` and `(a, b) ∈ B_{q₀}`, with the size facts of the block it lives in
(`w ∈ B_{q₀}` suffices: only the box facts are used; `Params.fibre_prog` is the case `w ∈ B*`). -/
theorem Params.fibre_prog_Bq {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {g0 : ℕ}
    (hg0m : g0 ∈ P.block s.1) :
    q * q * q ≤ (P.G + 1) / P.nG ∧ (P.G + 1) / P.nG ≤ (P.block s.2).card ∧
      ¬ (q : ℤ) ∣ w.1 ∧ ¬ (q : ℤ) ∣ w.2 ∧
      ∃ c R m : ℕ, w.1 = (m : ℤ) ∧ (q : ℤ) ∣ w.1 * c - w.2 * g0 ∧
        (∀ k ≤ 2 * R, c + q * k ∈ P.block s.2) ∧
        (P.block s.2).card ≤ q * (2 * R + 1) + 2 * q ∧
        (((Params.zab g0 c q w + (m : ℤ) * R).toNat : ℕ) : ℤ) =
          Params.zab g0 c q w + m * R := by
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  obtain ⟨hq', hqp, hq1, hq2, hqtop, hBq, -, -, -, -, hE0, hEq, hEpos,
      hq0⟩ := Params.adm_ctx hP hL hadm
  obtain ⟨-, hqbig, hqD⟩ := Params.skew_numerics hP hL hq'
  have hQ3 := Params.Q0_cube_le hP hL
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw
  -- sizes of the block
  have h20 : 1048576 ≤ q := by have := hqbig; norm_num at this; exact this
  have hcardD : (P.G + 1) / P.nG ≤ (P.block s.2).card := Params.block_card_ge hs2
  have hq3 : q * q * q ≤ (P.G + 1) / P.nG :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2)
      (le_trans (le_of_eq (by ring)) hQ3)
  have h200 : 200 * q ≤ (P.block s.2).card := by
    have : 200 ≤ q * q := by nlinarith
    exact le_trans (Nat.mul_le_mul_right q this) (le_trans hq3 hcardD)
  have hqc : q ≤ (P.block s.2).card := by omega
  have hne : (P.block s.2).Nonempty := Finset.card_pos.1 (by omega)
  have hS := Params.block_eq_Icc hne
  -- the pair `(a, b)`
  have ha0 : 0 ≤ w.1 := by
    have : (0 : ℝ) ≤ (w.1 : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le ha0
  have hw1pos : 0 < w.1 := by
    have : (0 : ℝ) < (w.1 : ℝ) := by linarith
    exact_mod_cast this
  have hw2pos : 0 < w.2 := by
    have : (0 : ℝ) < (w.2 : ℝ) := by linarith
    exact_mod_cast this
  have hwq1 : w.1 < (q : ℤ) := by
    have : (w.1 : ℝ) < q := by linarith
    exact_mod_cast this
  have hwq2 : w.2 < (q : ℤ) := by
    have : (w.2 : ℝ) < q := by linarith
    exact_mod_cast this
  have ha : ¬ (q : ℤ) ∣ w.1 := fun h => absurd (Int.le_of_dvd hw1pos h) (not_le.2 hwq1)
  have hb : ¬ (q : ℤ) ∣ w.2 := fun h => absurd (Int.le_of_dvd hw2pos h) (not_le.2 hwq2)
  obtain ⟨c, R, hc, hmem, hcardle⟩ := exists_window hS hqp hqc (b := w.2) (g0 := g0) ha
  -- `z₀ ≥ 0`
  have hcb : c ∈ P.block s.2 := by simpa using hmem 0 (Nat.zero_le _)
  obtain ⟨hGc, hGc'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hcb).1
  obtain ⟨hGg, hGg'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg0m).1
  have hnum : 0 ≤ w.1 * (c : ℤ) - w.2 * (g0 : ℤ) := by
    have hcr : (P.G : ℝ) ≤ c := by exact_mod_cast hGc
    have hgr : (g0 : ℝ) ≤ 2 * P.G := by exact_mod_cast hGg'
    have hG0 : (0 : ℝ) < P.G := (Params.G_log hP hL).2.2
    have p1 : 3 * (P.Efun q : ℝ) / 4 * P.G ≤ (w.1 : ℝ) * c :=
      mul_le_mul hb1 hcr hG0.le (by linarith)
    have p2 : (w.2 : ℝ) * g0 ≤ (P.Efun q : ℝ) / 4 * (2 * P.G) :=
      mul_le_mul hb4 hgr (Nat.cast_nonneg _) (by linarith)
    have : (0 : ℝ) ≤ (w.1 : ℝ) * c - (w.2 : ℝ) * g0 := by
      nlinarith [mul_pos hEpos hG0]
    exact_mod_cast this
  have hz0 : 0 ≤ Params.zab g0 c q w + (m : ℤ) * R := by
    have : 0 ≤ Params.zab g0 c q w := Int.ediv_nonneg hnum (by positivity)
    have : (0 : ℤ) ≤ (m : ℤ) * R := by positivity
    omega
  have hz : (((Params.zab g0 c q w + (m : ℤ) * R).toNat : ℕ) : ℤ) = Params.zab g0 c q w + m * R :=
    Int.toNat_of_nonneg hz0
  exact ⟨hq3, hcardD, ha, hb, c, R, m, hm, hc, hmem, hcardle, hz⟩

theorem Params.fibre_prog {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bstar q s) {g0 : ℕ}
    (hg0m : g0 ∈ P.block s.1) :
    q * q * q ≤ (P.G + 1) / P.nG ∧ (P.G + 1) / P.nG ≤ (P.block s.2).card ∧
      ¬ (q : ℤ) ∣ w.1 ∧ ¬ (q : ℤ) ∣ w.2 ∧
      ∃ c R m : ℕ, w.1 = (m : ℤ) ∧ (q : ℤ) ∣ w.1 * c - w.2 * g0 ∧
        (∀ k ≤ 2 * R, c + q * k ∈ P.block s.2) ∧
        (P.block s.2).card ≤ q * (2 * R + 1) + 2 * q ∧
        (((Params.zab g0 c q w + (m : ℤ) * R).toNat : ℕ) : ℤ) =
          Params.zab g0 c q w + m * R :=
  Params.fibre_prog_Bq hP hL hs (Finset.mem_filter.1 hw).1 hg0m

open Classical in
/-- **L4.3 sub-step (window average)** (PDF p. 33): for good `g₀`, the progression
`c + q₀ k` (`0 ≤ k ≤ 2R`) of valid second coordinates inside `I^{(s₁)}`, covering all but `2q₀`
of the block, has `z = z₀ + a t` (`|t| ≤ R`), where `z₀ = z_c + aR`. Lemma 3.5(4)(a) applies
(`ω(a) ≤ 2 ln N`, `gcd(z₀, a) = gcd(g₀, a) ≤ B^{1/4} ≤ y^{3/10}`, `a ≤ E_{q₀} ≤ Q_AP`,
`f ∤ a` for `f ∈ S_bad`, window `H/X₀ ∈ [L_N(1/3,−1/5), e^{−29(ln ln N)²}]`, and `|z₀ − z̄| ≪
M_G^{-1} z̄`), giving the average of `w̃_{ȳ,ū}` over the window within `e^{−27(ln ln N)²}` of
`ν(z₀)`, and `ν(z₀)` is within `e^{−28(ln ln N)²}` of `ν(z̄)` by L3.5(3) continuity. -/
theorem fibre_window_sharp (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∀ g0 ∈ P.block s.1, ¬ q ∣ g0 →
      ((Int.gcd (g0 : ℤ) w.1 : ℕ) : ℝ) ≤ (P.B : ℝ) ^ ((1 : ℝ) / 4) →
      ∀ c R m z0 : ℕ, w.1 = (m : ℤ) → (q : ℤ) ∣ w.1 * c - w.2 * g0 →
      (∀ k ≤ 2 * R, c + q * k ∈ P.block s.2) →
      (z0 : ℤ) = Params.zab g0 c q w + m * R →
      (P.block s.2).card ≤ q * (2 * R + 1) + 2 * q →
      |∑ t ∈ Finset.Icc (-(R : ℤ)) R,
          (wt (P.tbar q s w).2 (P.tbar q s w).1 ((z0 : ℤ) + m * t) : ℝ) -
        (2 * (R : ℝ) + 1) *
          nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1| ≤
        4 * exp (-27 * P.llN ^ 2) * ((2 * (R : ℝ) + 1) *
          nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1) := by
  classical
  obtain ⟨N₁, h1⟩ := lemma_3_5_4a hC
  obtain ⟨N₂, h2⟩ := lemma_3_5_3_continuity_nu hC.pnt
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ (max N₂ N₃), fun P hP hN q s hs w hw g0 hg0m hg0q hg0gcd c R m z0 hm hc hmem hz
    hcard => ?_⟩
  have hN1 : N₁ ≤ P.N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ P.N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN3 : N₃ ≤ P.N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hL := h3 P hP hN3
  have h4a := h1 P hP hN1
  have hcont := h2 P hP hN2
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  obtain ⟨hq', hqp, hq1, hq2, hqtop, hBq, hlq1, hlq2, hE1, hE2, hE0, hEq, hEpos,
      hq0⟩ := Params.adm_ctx hP hL hadm
  obtain ⟨-, hqbig, hqD⟩ := Params.skew_numerics hP hL hq'
  have hQ3 := Params.Q0_cube_le hP hL
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw'.1
  obtain ⟨hwgcd, hwS, -, hwtune⟩ := hw'.2
  obtain ⟨hGlo, hGhi, hG0⟩ := Params.G_log hP hL
  obtain ⟨hB1, hB2, hB0⟩ := Params.B_log hP hL
  obtain ⟨-, -, hQhi⟩ := Params.Q0_facts hP hL
  obtain ⟨hm23, e2, e1, hmU⟩ := Params.m_facts hP hL
  have hU := hL.U
  have hlam := hL.lam
  have ht105 : (105 : ℝ) ≤ P.llN := hL.loglog
  have hlam2 : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  have hGnat : 1 ≤ P.G := by
    have : 0 < P.G := by exact_mod_cast hG0
    exact this
  have hG1 : (1 : ℝ) ≤ P.G := by exact_mod_cast hGnat
  -- the block points
  obtain ⟨hGg, hGg'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg0m).1
  have hcb : c ∈ P.block s.2 := by simpa using hmem 0 (Nat.zero_le _)
  have hg1m : c + q * R ∈ P.block s.2 := hmem R (by omega)
  obtain ⟨hGc, hGc'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hcb).1
  obtain ⟨hGd, hGd'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg1m).1
  -- `m = w.1`
  have hmr : (m : ℝ) = (w.1 : ℝ) := by rw [hm, Int.cast_natCast]
  have hm1 : 3 * (P.Efun q : ℝ) / 4 ≤ m := by rw [hmr]; exact hb1
  have hm2 : (m : ℝ) ≤ P.Efun q := by rw [hmr]; exact hb2
  have hmpos : (0 : ℝ) < m := by linarith only [hm1, hEpos]
  have hmpos0 : 0 < m := by exact_mod_cast hmpos
  have hmN : m ≤ P.N := by
    have hmq : (m : ℝ) < q := by linarith only [hm2, hEq]
    have hmq' : m < q := by exact_mod_cast hmq
    have := Params.Q0_le_N (P := P)
    omega
  -- `z₀`
  obtain ⟨k, hk⟩ := hc
  have hzab : Params.zab g0 c q w = k := by
    unfold Params.zab
    rw [hk]
    exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hqp.ne_zero)
  have hz' : (z0 : ℤ) = k + m * R := by rw [hz, hzab]
  have e : w.1 * ((c + q * R : ℕ) : ℤ) - w.2 * g0 = q * (z0 : ℤ) := by
    rw [hz']; push_cast
    linear_combination hk + (q : ℤ) * R * hm
  have hzr : zrat q (g0, c + q * R) w = (z0 : ℚ) := by
    show ((w.1 * ((c + q * R : ℕ) : ℤ) - w.2 * (g0 : ℤ) : ℤ) : ℚ) / (q : ℚ) = (z0 : ℚ)
    rw [e]
    push_cast
    exact mul_div_cancel_left₀ _ (by exact_mod_cast hqp.ne_zero)
  have hzR : ((zrat q (g0, c + q * R) w : ℚ) : ℝ) = (z0 : ℝ) := by
    rw [hzr, Rat.cast_natCast]
  have eR : (w.1 : ℝ) * ((c : ℝ) + q * R) - (w.2 : ℝ) * g0 = q * z0 := by
    have h := congrArg (fun x : ℤ => (x : ℝ)) e
    push_cast at h
    linarith only [h]
  -- the tuned pair
  obtain ⟨yb, ub, htb⟩ : ∃ yb ub : ℕ, P.tbar q s w = (ub, yb) :=
    ⟨(P.tbar q s w).2, (P.tbar q s w).1, rfl⟩
  have hg's : (g0, c + q * R) ∈ P.subBlock s := Finset.mem_product.2 ⟨hg0m, hg1m⟩
  have htune : P.tuned (zrat q (g0, c + q * R) w) P.J = (ub, yb) := by
    rw [← htb]; exact hwtune _ hg's
  have hT : P.TunedGood (zrat q (g0, c + q * R) w) P.J 0.16 :=
    Params.rat_case hP hL hqtop hq2 hw'.1 hGg hGg' hGd hGd'
  obtain ⟨hu1, hu2, -, -, hy3, hy4, hu4, hlog, hpow⟩ := hT
  simp only [htune] at hu1 hu2 hy3 hy4 hu4 hlog hpow
  have hAdm : P.Admissible yb ub := ⟨hy3, hy4, hu1, hu2, by linarith only [hu4], hpow⟩
  have hyb0 : (0 : ℝ) < yb := lt_of_lt_of_le (Real.rpow_pos_of_pos hB0 _) hy3
  have hybpos : 0 < yb := by exact_mod_cast hyb0
  have hκ : 0 ≤ κ0 := by
    unfold κ0; exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hlog' : |4 * (ub : ℝ) * (Real.log yb - κ0) - Real.log (z0 : ℝ)| ≤ 1 / 2 := by
    rw [hzR] at hlog; exact hlog
  -- real facts
  have hGr : (P.G : ℝ) ≤ c := by exact_mod_cast hGc
  have hGr' : (c : ℝ) ≤ 2 * P.G := by exact_mod_cast hGc'
  have hg0r : (g0 : ℝ) ≤ 2 * P.G := by exact_mod_cast hGg'
  have hg1r : (P.G : ℝ) ≤ (c : ℝ) + q * R := by exact_mod_cast hGd
  have hw1nn : (0 : ℝ) ≤ w.1 := by linarith only [hb1, hEpos]
  have hw2nn : (0 : ℝ) ≤ w.2 := by linarith only [hb3, hEpos]
  have p1 : 3 * (P.Efun q : ℝ) / 4 * P.G ≤ (w.1 : ℝ) * ((c : ℝ) + q * R) :=
    mul_le_mul hb1 hg1r hG0.le hw1nn
  have p2 : (w.2 : ℝ) * g0 ≤ (P.Efun q : ℝ) / 4 * (2 * P.G) :=
    mul_le_mul hb4 hg0r (Nat.cast_nonneg _) (by linarith only [hEpos])
  have hzlow : (P.Efun q : ℝ) * P.G / 4 ≤ q * z0 := by linarith only [p1, p2, eR]
  have hz0pos : (0 : ℝ) < z0 := by
    by_contra hcon
    push Not at hcon
    nlinarith only [mul_pos hEpos hG0, hzlow, mul_le_mul_of_nonneg_left hcon hq0.le]
  -- `X₀ = z₀ - m R`
  have hX0eq : (q : ℝ) * ((z0 : ℝ) - m * R) = (m : ℝ) * c - (w.2 : ℝ) * g0 := by
    rw [hmr]; linarith only [eR]
  have p3 : 3 * (P.Efun q : ℝ) / 4 * P.G ≤ (m : ℝ) * c := mul_le_mul hm1 hGr hG0.le hmpos.le
  have hX0low : (P.Efun q : ℝ) * P.G / 4 ≤ (q : ℝ) * ((z0 : ℝ) - m * R) := by
    rw [hX0eq]; linarith only [p3, p2]
  have hX0up : (q : ℝ) * ((z0 : ℝ) - m * R) ≤ 2 * m * P.G := by
    rw [hX0eq]
    have h1 := mul_le_mul_of_nonneg_left hGr' hmpos.le
    have h2 := mul_nonneg hw2nn (Nat.cast_nonneg (α := ℝ) g0)
    linarith only [h1, h2]
  -- sizes of the block
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (P.G + 1) / P.nG := ⟨_, rfl⟩
  have hqD3 : q * q * q ≤ D := by
    rw [hD]
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2) (le_trans (le_of_eq (by ring)) hQ3)
  have h20 : 1048576 ≤ q := by have := hqbig; norm_num at this; exact this
  have hq6 : 6 * q ≤ D := by
    have hqq : 6 ≤ q * q := by
      have := Nat.mul_le_mul h20 h20
      omega
    calc 6 * q ≤ (q * q) * q := Nat.mul_le_mul_right q hqq
      _ ≤ D := hqD3
  have hcardD : D ≤ (P.block s.2).card := by rw [hD]; exact Params.block_card_ge hs2
  have h2Rq_nat : q * (2 * R) ≤ D := by
    have := Params.block_diam (hmem (2 * R) le_rfl) hcb (by omega)
    rw [← hD] at this
    omega
  have hD2R_nat : D ≤ 2 * (q * (2 * R)) := by
    have e1 : q * (2 * R + 1) = q * (2 * R) + q := by ring
    omega
  have hDn_nat : D * P.nG ≤ P.G + 1 := by rw [hD]; exact Nat.div_mul_le_self _ _
  have hD1_nat : P.G + 1 < P.nG * (D + 1) := by
    rw [hD]; exact Nat.lt_mul_div_succ _ P.nG_pos
  have h2Rq : (q : ℝ) * (2 * R) ≤ D := by exact_mod_cast h2Rq_nat
  have hD2R : (D : ℝ) ≤ 2 * (q * (2 * R)) := by exact_mod_cast hD2R_nat
  have hDn : (D : ℝ) * P.nG ≤ P.G + 1 := by exact_mod_cast hDn_nat
  have hD1 : (P.G : ℝ) + 1 < P.nG * (D + 1) := by exact_mod_cast hD1_nat
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hDge1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hnG0 : (0 : ℝ) ≤ P.nG := Nat.cast_nonneg _
  have hGnd : (P.G : ℝ) ≤ 2 * P.nG * D := by
    have h1 := mul_le_mul_of_nonneg_left (show (D : ℝ) + 1 ≤ 2 * D by linarith only [hDge1]) hnG0
    linarith only [h1, hD1]
  -- exponentials
  have hnGa : exp (30 * P.llN ^ 2) ≤ (P.nG : ℝ) := Params.nG_ge
  have hnGb : (P.nG : ℝ) ≤ exp (30 * P.llN ^ 2 + 1) := Params.nG_le
  have ht2 : (11025 : ℝ) ≤ P.llN ^ 2 := hL.llN_sq
  have haδ : 8 ≤ exp (30 * P.llN ^ 2) * exp (-29 * P.llN ^ 2) := by
    rw [← exp_add]
    have h := add_one_le_exp (P.llN ^ 2)
    have e : 30 * P.llN ^ 2 + -29 * P.llN ^ 2 = P.llN ^ 2 := by ring
    rw [e]; linarith only [h, ht2]
  have hδ0 : 0 < exp (-29 * P.llN ^ 2) := exp_pos _
  have hD4 : 4 * (D : ℝ) ≤ P.G * exp (-29 * P.llN ^ 2) := by
    have ha0 := exp_pos (30 * P.llN ^ 2)
    have h1 : 4 * (D : ℝ) * exp (30 * P.llN ^ 2) ≤ 8 * P.G := by
      have := mul_le_mul_of_nonneg_left hnGa hD0
      linarith only [this, hDn, hG1]
    have h2 : 8 * (P.G : ℝ) ≤ P.G * exp (-29 * P.llN ^ 2) * exp (30 * P.llN ^ 2) := by
      have := mul_le_mul_of_nonneg_left haδ hG0.le
      linarith only [this]
    exact le_of_mul_le_mul_right (h1.trans h2) ha0
  -- window, upper bound
  have hH_up : 2 * (m : ℝ) * R ≤ ((z0 : ℝ) - m * R) * exp (-29 * P.llN ^ 2) := by
    have a1 : (q : ℝ) * (2 * (m : ℝ) * R) ≤ P.Efun q * D := by
      have b1 : (m : ℝ) * ((q : ℝ) * (2 * R)) ≤ (m : ℝ) * D :=
        mul_le_mul_of_nonneg_left h2Rq hmpos.le
      have b2 : (m : ℝ) * D ≤ P.Efun q * D := mul_le_mul_of_nonneg_right hm2 hD0
      linarith only [b1, b2]
    have a2 : (P.Efun q : ℝ) * (4 * D) ≤ P.Efun q * (P.G * exp (-29 * P.llN ^ 2)) :=
      mul_le_mul_of_nonneg_left hD4 hEpos.le
    have a3 : (P.Efun q : ℝ) * P.G / 4 * exp (-29 * P.llN ^ 2) ≤
        ((q : ℝ) * ((z0 : ℝ) - m * R)) * exp (-29 * P.llN ^ 2) :=
      mul_le_mul_of_nonneg_right hX0low hδ0.le
    have a4 : (q : ℝ) * (2 * (m : ℝ) * R) ≤
        (q : ℝ) * (((z0 : ℝ) - m * R) * exp (-29 * P.llN ^ 2)) := by linarith only [a1, a2, a3]
    exact le_of_mul_le_mul_left a4 hq0
  -- window, lower bound
  have hL13 : L13 P.N (-1 / 5) = exp (-(Lambda13 (P.N : ℝ) / 5)) := by
    unfold L13; congr 1; ring
  have hbL : 8 * (exp (30 * P.llN ^ 2 + 1) * exp (-(Lambda13 (P.N : ℝ) / 5))) ≤ 1 := by
    rw [← exp_add]
    have hx : 30 * P.llN ^ 2 + 1 + -(Lambda13 (P.N : ℝ) / 5) ≤ -300 := by
      nlinarith only [hlam2, sq_nonneg P.llN, ht105, sq_nonneg P.llN, hL.llN_ge, hL.lam,
          hL.lamloglog]
    have := exp_le_inv_200 hx
    linarith only [this]
  have hL0 : 0 ≤ exp (-(Lambda13 (P.N : ℝ) / 5)) := (exp_pos _).le
  have h4GL : 4 * (P.G : ℝ) * exp (-(Lambda13 (P.N : ℝ) / 5)) ≤ D := by
    have s1 : (P.G : ℝ) * exp (-(Lambda13 (P.N : ℝ) / 5)) ≤
        2 * P.nG * D * exp (-(Lambda13 (P.N : ℝ) / 5)) :=
      mul_le_mul_of_nonneg_right hGnd hL0
    have s2 : (P.nG : ℝ) * (D * exp (-(Lambda13 (P.N : ℝ) / 5))) ≤
        exp (30 * P.llN ^ 2 + 1) * (D * exp (-(Lambda13 (P.N : ℝ) / 5))) :=
      mul_le_mul_of_nonneg_right hnGb (mul_nonneg hD0 hL0)
    have s3 : 8 * (exp (30 * P.llN ^ 2 + 1) * exp (-(Lambda13 (P.N : ℝ) / 5))) * D ≤ 1 * D :=
      mul_le_mul_of_nonneg_right hbL hD0
    linarith only [s1, s2, s3]
  have hH_low : ((z0 : ℝ) - m * R) * L13 P.N (-1 / 5) ≤ 2 * (m : ℝ) * R := by
    rw [hL13]
    have b1 : (m : ℝ) * D ≤ 2 * ((m : ℝ) * (q * (2 * R))) := by
      have := mul_le_mul_of_nonneg_left hD2R hmpos.le
      linarith only [this]
    have b2 : (q : ℝ) * (((z0 : ℝ) - m * R) * exp (-(Lambda13 (P.N : ℝ) / 5))) ≤
        2 * m * P.G * exp (-(Lambda13 (P.N : ℝ) / 5)) := by
      have := mul_le_mul_of_nonneg_right hX0up hL0
      linarith only [this]
    have b3 : (m : ℝ) * (4 * P.G * exp (-(Lambda13 (P.N : ℝ) / 5))) ≤ (m : ℝ) * D :=
      mul_le_mul_of_nonneg_left h4GL hmpos.le
    have b4 : (q : ℝ) * (((z0 : ℝ) - m * R) * exp (-(Lambda13 (P.N : ℝ) / 5))) ≤
        (q : ℝ) * (2 * (m : ℝ) * R) := by linarith only [b1, b2, b3]
    exact le_of_mul_le_mul_left b4 hq0
  -- gcd condition
  have hgcd : (Nat.gcd z0 m : ℝ) ≤ (yb : ℝ) ^ ((3 : ℝ) / 10) := by
    have hd1 : ((Nat.gcd z0 m : ℕ) : ℤ) ∣ (m : ℤ) :=
      Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
    have hd2 : ((Nat.gcd z0 m : ℕ) : ℤ) ∣ (z0 : ℤ) :=
      Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
    have hdk : ((Nat.gcd z0 m : ℕ) : ℤ) ∣ k := by
      have e1 : k = (z0 : ℤ) - m * R := by rw [hz']; ring
      rw [e1]
      exact dvd_sub hd2 (dvd_mul_of_dvd_left hd1 _)
    have hdw1 : ((Nat.gcd z0 m : ℕ) : ℤ) ∣ w.1 := by rw [hm]; exact hd1
    have hdw2g : ((Nat.gcd z0 m : ℕ) : ℤ) ∣ w.2 * g0 := by
      have e2 : w.2 * (g0 : ℤ) = w.1 * c - q * k := by linear_combination (-1 : ℤ) * hk
      rw [e2]
      exact dvd_sub (dvd_mul_of_dvd_left hdw1 _) (dvd_mul_of_dvd_right hdk _)
    have hcop : IsCoprime ((Nat.gcd z0 m : ℕ) : ℤ) w.2 :=
      (Int.isCoprime_iff_gcd_eq_one.2 hwgcd).of_isCoprime_of_dvd_left hdw1
    have hdg0 : ((Nat.gcd z0 m : ℕ) : ℤ) ∣ (g0 : ℤ) := hcop.dvd_of_dvd_mul_left hdw2g
    have hdg : Nat.gcd z0 m ∣ Int.gcd (g0 : ℤ) w.1 := Int.dvd_gcd hdg0 hdw1
    have hgpos : 0 < Int.gcd (g0 : ℤ) w.1 :=
      Int.gcd_pos_of_ne_zero_right _ (by rw [hm]; exact_mod_cast hmpos0.ne')
    have hdle : ((Nat.gcd z0 m : ℕ) : ℝ) ≤ ((Int.gcd (g0 : ℤ) w.1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hgpos hdg
    have hB1' : (1 : ℝ) ≤ P.B := by
      have := Params.B_ge hP hL
      have h1 : (1 : ℕ) ≤ P.B := le_trans (Nat.one_le_two_pow) this
      exact_mod_cast h1
    have hBy : (P.B : ℝ) ^ ((1 : ℝ) / 4) ≤ (yb : ℝ) ^ ((3 : ℝ) / 10) := by
      calc (P.B : ℝ) ^ ((1 : ℝ) / 4) ≤ (P.B : ℝ) ^ (0.297 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hB1' (by norm_num)
        _ = ((P.B : ℝ) ^ (0.99 : ℝ)) ^ ((3 : ℝ) / 10) := by
            rw [← Real.rpow_mul hB0.le]; congr 1; norm_num
        _ ≤ (yb : ℝ) ^ ((3 : ℝ) / 10) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hy3 (by norm_num)
    exact hdle.trans (hg0gcd.trans hBy)
  -- the `Q_AP` bound
  have hlogz : Real.log (P.Efun q : ℝ) + Real.log (P.G : ℝ) - (Real.log 4 + Real.log (q : ℝ)) ≤
      Real.log (z0 : ℝ) := by
    have h1 : (P.Efun q : ℝ) * P.G / (4 * q) ≤ z0 := by
      rw [div_le_iff₀ (mul_pos (by norm_num) hq0)]; linarith only [hzlow]
    have h2 := Real.log_le_log (div_pos (mul_pos hEpos hG0) (mul_pos (by norm_num) hq0)) h1
    rwa [Real.log_div (mul_ne_zero hEpos.ne' hG0.ne') (mul_pos (by norm_num) hq0).ne',
      Real.log_mul hEpos.ne' hG0.ne', Real.log_mul (by norm_num) hq0.ne'] at h2
  have hlog4 : Real.log 4 ≤ 3 / 2 := by
    have h42 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h2 := Real.log_two_lt_d9
    linarith only [h42, h2]
  have hQAP : m ≤ QAP yb ub := by
    unfold QAP x1
    apply Nat.le_floor
    have hxpos : (0 : ℝ) < ((yb ^ ub : ℕ) : ℝ) := by exact_mod_cast pow_pos hybpos _
    have hrhs : 0 < ((yb ^ ub : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * (yb : ℝ) ^ (-(1 : ℝ) / 16) :=
      mul_pos (Real.rpow_pos_of_pos hxpos _) (Real.rpow_pos_of_pos hyb0 _)
    rw [← Real.log_le_log_iff hmpos hrhs, Real.log_mul (Real.rpow_pos_of_pos hxpos _).ne'
      (Real.rpow_pos_of_pos hyb0 _).ne', Real.log_rpow hxpos, Real.log_rpow hyb0]
    have hlogx : Real.log ((yb ^ ub : ℕ) : ℝ) = ub * Real.log yb := by
      push_cast; exact Real.log_pow _ _
    rw [hlogx]
    have hlm : Real.log m ≤ Real.log (P.Efun q : ℝ) := Real.log_le_log hmpos hm2
    have hly : Real.log yb ≤ Real.log q + 1 := by
      have : Real.log (yb : ℝ) ≤ Real.log (P.Q0 : ℝ) :=
        Real.log_le_log hyb0 (by exact_mod_cast hy4)
      linarith only [this, hlq1]
    have hlq : Real.log q ≤ Real.log (P.Q0 : ℝ) := hlq2
    have hukap : 0 ≤ (ub : ℝ) * κ0 := mul_nonneg (Nat.cast_nonneg _) hκ
    have hΛ23 : 10 ^ 6 * Lambda13 (P.N : ℝ) ≤ Lambda23 (P.N : ℝ) := by
      rw [e2]; exact mul_le_mul_of_nonneg_right hU (by linarith only [hlam])
    obtain ⟨hl1, hl2⟩ := abs_le.1 hlog'
    linarith only [hl1, hl2, hlm, hly, hlq, hukap, hΛ23, hlogz, hlog4, hE2, hGlo, hlq1,
      hlq2, hQhi, hlam, hm23, hm2, hm1]
  -- the hypotheses of Lemma 3.5(4)(a)
  have hAP : AP4Hyp P yb ub z0 m :=
    ⟨hAdm, omega_le_two_log hmpos0 hmN, hgcd, le_trans hlog' (by norm_num)⟩
  have hF : ∀ f ∈ Fbad P.N yb ub, ¬ f ∣ m := by
    intro f hf hfm
    have hpos : 0 < (P.tuned (zrat q (g0, c + q * R) w) P.J).2 := by rw [htune]; exact hybpos
    obtain ⟨ℓ, hℓ, hk2, hkJ, hyg⟩ := Params.tuned_spec hpos
    rw [htune] at hyg
    have hsub := Params.fbad_subset_Sbad hk2 hkJ hℓ hu2 hyg hAdm
    exact hwS f (hsub hf) (by rw [hm]; exact Int.natCast_dvd_natCast.2 hfm)
  have key : ((z0 : ℝ) - (m : ℝ) * (R : ℝ)) * L13 P.N (-1 / 5) ≤ 2 * (m : ℝ) * R →
      2 * (m : ℝ) * R ≤ ((z0 : ℝ) - (m : ℝ) * (R : ℝ)) * exp (-29 * P.llN ^ 2) →
      |avgW yb ub z0 m R - nu (z0 : ℝ) yb ub| ≤ exp (-27 * P.llN ^ 2) * nu (z0 : ℝ) yb ub :=
    h4a yb ub z0 R m hAP hQAP hF
  have hkey := key hH_low hH_up
  -- continuity of `ν`
  have hbs0 := Params.blockStart_le_of_mem hg0m
  have hbs1 := Params.blockStart_le_of_mem hg1m
  rw [← hD] at hbs0 hbs1
  have hbs0a : (P.blockStart s.1 : ℝ) ≤ g0 := by exact_mod_cast hbs0.1
  have hbs0b : (g0 : ℝ) ≤ P.blockStart s.1 + D := by exact_mod_cast hbs0.2
  have hbs1a : (P.blockStart s.2 : ℝ) ≤ (c : ℝ) + q * R := by exact_mod_cast hbs1.1
  have hbs1b : (c : ℝ) + q * R ≤ P.blockStart s.2 + D := by exact_mod_cast hbs1.2
  have ezb : ((P.zbar q s w : ℚ) : ℝ) =
      ((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q := by
    unfold Params.zbar zrat
    first | (push_cast; done) | (push_cast; ring)
  have hdiff : (q : ℝ) * (((P.zbar q s w : ℚ) : ℝ) - z0) =
      -((w.1 : ℝ) * ((c : ℝ) + q * R - P.blockStart s.2)) +
        (w.2 : ℝ) * ((g0 : ℝ) - P.blockStart s.1) := by
    have hqA : (q : ℝ) * (((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q) =
        (w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1 := by field_simp
    rw [ezb, mul_sub, hqA]
    linarith only [eR]
  have hA1 : (w.1 : ℝ) * ((c : ℝ) + q * R - P.blockStart s.2) ≤ P.Efun q * D := by
    have h1 := mul_le_mul_of_nonneg_left (show (c : ℝ) + q * R - P.blockStart s.2 ≤ D by
        linarith only [hbs1b])
      hw1nn
    have h2 := mul_le_mul_of_nonneg_right hb2 hD0
    linarith only [h1, h2]
  have hA0 : 0 ≤ (w.1 : ℝ) * ((c : ℝ) + q * R - P.blockStart s.2) :=
    mul_nonneg hw1nn (by linarith only [hbs1a])
  have hB1' : (w.2 : ℝ) * ((g0 : ℝ) - P.blockStart s.1) ≤ P.Efun q * D := by
    have h1 := mul_le_mul_of_nonneg_left (show (g0 : ℝ) - P.blockStart s.1 ≤ D by
        linarith only [hbs0b])
      hw2nn
    have h2 : (w.2 : ℝ) * D ≤ P.Efun q * D :=
      mul_le_mul_of_nonneg_right (by linarith only [hb4, hEpos]) hD0
    linarith only [h1, h2]
  have hB0' : 0 ≤ (w.2 : ℝ) * ((g0 : ℝ) - P.blockStart s.1) :=
    mul_nonneg hw2nn (by linarith only [hbs0a])
  have hED : (P.Efun q : ℝ) * D ≤ q * z0 * exp (-29 * P.llN ^ 2) := by
    have a2 : (P.Efun q : ℝ) * (4 * D) ≤ P.Efun q * (P.G * exp (-29 * P.llN ^ 2)) :=
      mul_le_mul_of_nonneg_left hD4 hEpos.le
    have a3 : (P.Efun q : ℝ) * P.G * exp (-29 * P.llN ^ 2) ≤
        4 * (q * z0) * exp (-29 * P.llN ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hzlow]) hδ0.le
    linarith only [a2, a3]
  have hdist : |((P.zbar q s w : ℚ) : ℝ) - z0| ≤ exp (-29 * P.llN ^ 2) * z0 := by
    rw [abs_le]
    constructor
    · refine le_of_mul_le_mul_left ?_ hq0
      linarith only [hdiff, hA1, hB0', hED]
    · refine le_of_mul_le_mul_left ?_ hq0
      linarith only [hdiff, hA0, hB1', hED]
  have hcn := hcont yb ub hAdm (z0 : ℝ) hz0pos (le_trans hlog' (by norm_num)) _ hdist
  -- numerics
  have e28 : exp (-28 * P.llN ^ 2) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [hL.llN_sq])
  have he28le : exp (-28 * P.llN ^ 2) ≤ exp (-27 * P.llN ^ 2) :=
    exp_le_exp.2 (by linarith only [hL.llN_sq])
  have he27nn : 0 ≤ exp (-27 * P.llN ^ 2) := (exp_pos _).le
  have hν0 : 0 ≤ nu (z0 : ℝ) yb ub := nu_nonneg43 _ _ _
  have hνb : 0 ≤ nu ((P.zbar q s w : ℚ) : ℝ) yb ub := nu_nonneg43 _ _ _
  obtain ⟨hk1, hk2⟩ := abs_le.1 hkey
  obtain ⟨hc1, hc2⟩ := abs_le.1 hcn
  have f2 := mul_le_mul_of_nonneg_right e28 hν0
  have hν0le : nu (z0 : ℝ) yb ub ≤ 2 * nu ((P.zbar q s w : ℚ) : ℝ) yb ub := by
    linarith only [hc1, hc2, f2, hν0, hνb]
  have g1 := mul_le_mul_of_nonneg_left hν0le he27nn
  have g2 := mul_le_mul_of_nonneg_right he28le hν0
  have hfin : |avgW yb ub z0 m R - nu ((P.zbar q s w : ℚ) : ℝ) yb ub| ≤
      4 * exp (-27 * P.llN ^ 2) * nu ((P.zbar q s w : ℚ) : ℝ) yb ub := by
    rw [abs_le]
    constructor <;> linarith only [hk1, hk2, hc1, hc2, g1, g2]
  have hS : ∑ t ∈ Finset.Icc (-(R : ℤ)) R, (wt yb ub ((z0 : ℤ) + m * t) : ℝ) =
      (2 * (R : ℝ) + 1) * avgW yb ub z0 m R := by
    unfold avgW
    have hne : (2 * (R : ℝ) + 1) ≠ 0 := by positivity
    rw [← mul_assoc, mul_one_div_cancel hne, one_mul]
  have hR1 : (0 : ℝ) < 2 * R + 1 := by positivity
  rw [htb]
  dsimp only
  rw [hS]
  have e : (2 * (R : ℝ) + 1) * avgW yb ub z0 m R -
      (2 * (R : ℝ) + 1) * nu ((P.zbar q s w : ℚ) : ℝ) yb ub =
      (2 * (R : ℝ) + 1) * (avgW yb ub z0 m R - nu ((P.zbar q s w : ℚ) : ℝ) yb ub) := by ring
  rw [e, abs_mul, abs_of_pos hR1]
  calc (2 * (R : ℝ) + 1) * |avgW yb ub z0 m R - nu ((P.zbar q s w : ℚ) : ℝ) yb ub|
      ≤ (2 * (R : ℝ) + 1) * (4 * exp (-27 * P.llN ^ 2) * nu ((P.zbar q s w : ℚ) : ℝ) yb ub) :=
        mul_le_mul_of_nonneg_left hfin hR1.le
    _ = 4 * exp (-27 * P.llN ^ 2) * ((2 * (R : ℝ) + 1) * nu ((P.zbar q s w : ℚ) : ℝ) yb ub) := by
        ring

/-! ### Divisor sums `∑_{d ∣ a} d^{-1/2}` (for `fibre_good_g0_sharp`) -/

/-- Rank bound: `∑_{p ∈ S} p^{-1/2} ≤ 2 √|S|` for a finite set of positive integers. -/
theorem sum_inv_sqrt_le_two_sqrt_card (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p) :
    ∑ p ∈ S, 1 / Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt (S.card : ℝ) := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m s hlt ih =>
    have hms : m ∉ s := fun h => lt_irrefl _ (hlt m h)
    have hs' : ∀ p ∈ s, 1 ≤ p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hm1 : 1 ≤ m := hS m (Finset.mem_insert_self _ _)
    have ih' := ih hs'
    -- `|s| + 1 ≤ m`
    have hsub : s ⊆ Finset.Ico 1 m := fun p hp =>
      Finset.mem_Ico.2 ⟨hs' p hp, hlt p hp⟩
    have hcard : s.card + 1 ≤ m := by
      have := Finset.card_le_card hsub
      simp only [Nat.card_Ico] at this
      omega
    rw [Finset.sum_insert hms, Finset.card_insert_of_notMem hms]
    have hcast : ((s.card + 1 : ℕ) : ℝ) = (s.card : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hn0 : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
    have hmr : (s.card : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hcard
    generalize (s.card : ℝ) = n at ih' hn0 hmr ⊢
    obtain ⟨u, hu⟩ : ∃ u, u = Real.sqrt n := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = Real.sqrt (n + 1) := ⟨_, rfl⟩
    rw [← hu] at ih'
    rw [← hv]
    have hu0 : 0 ≤ u := by rw [hu]; exact Real.sqrt_nonneg _
    have hv0 : 0 < v := by rw [hv]; exact Real.sqrt_pos.2 (by linarith)
    have hu2 : u * u = n := by rw [hu]; exact Real.mul_self_sqrt hn0
    have hv2 : v * v = n + 1 := by rw [hv]; exact Real.mul_self_sqrt (by linarith)
    have hvm : v ≤ Real.sqrt (m : ℝ) := by rw [hv]; exact Real.sqrt_le_sqrt hmr
    have h1 : 1 / Real.sqrt (m : ℝ) ≤ 1 / v :=
      one_div_le_one_div_of_le hv0 hvm
    have h2 : 1 / v ≤ 2 * v - 2 * u := by
      rw [div_le_iff₀ hv0]
      nlinarith [sq_nonneg (v - u)]
    linarith

/-- The arithmetic function `n ↦ n^{-1/2}`. -/
noncomputable def invSqrtAF : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else 1 / Real.sqrt (n : ℝ), by simp⟩

theorem invSqrtAF_apply (n : ℕ) (hn : n ≠ 0) : invSqrtAF n = 1 / Real.sqrt (n : ℝ) := by
  simp [invSqrtAF, hn]

theorem invSqrtAF_mul (m n : ℕ) : invSqrtAF (m * n) = invSqrtAF m * invSqrtAF n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [invSqrtAF]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [invSqrtAF]
  rw [invSqrtAF_apply _ (by positivity), invSqrtAF_apply _ hm.ne', invSqrtAF_apply _ hn.ne']
  push_cast
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  field_simp

theorem invSqrtAF_isMultiplicative : invSqrtAF.IsMultiplicative := by
  refine ⟨?_, fun {m n} _ => invSqrtAF_mul m n⟩
  rw [invSqrtAF_apply 1 one_ne_zero]; simp

theorem invSqrtAF_pow (p i : ℕ) : invSqrtAF (p ^ i) = invSqrtAF p ^ i := by
  induction i with
  | zero => simp [invSqrtAF_isMultiplicative.1]
  | succ i ih => rw [pow_succ, invSqrtAF_mul, ih, pow_succ]

/-- `∑_{d ∣ a} d^{-1/2} ≤ exp (8 √ω(a))`. -/
theorem sum_divisors_inv_sqrt_le (a : ℕ) (ha : 0 < a) :
    ∑ d ∈ a.divisors, 1 / Real.sqrt (d : ℝ) ≤ Real.exp (8 * Real.sqrt (a.primeFactors.card : ℝ)) :=
        by
  classical
  have hmul : ((↑ArithmeticFunction.zeta : ArithmeticFunction ℝ) * invSqrtAF).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast.mul invSqrtAF_isMultiplicative
  have hsum : ∑ d ∈ a.divisors, 1 / Real.sqrt (d : ℝ) =
      ((↑ArithmeticFunction.zeta : ArithmeticFunction ℝ) * invSqrtAF) a := by
    rw [ArithmeticFunction.coe_zeta_mul_apply]
    exact Finset.sum_congr rfl fun d hd =>
      (invSqrtAF_apply d (Nat.pos_of_mem_divisors hd).ne').symm
  rw [hsum, ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ hmul ha.ne']
  unfold Finsupp.prod
  rw [Nat.support_factorization]
  have hfac : ∀ p ∈ a.primeFactors,
      ((↑ArithmeticFunction.zeta : ArithmeticFunction ℝ) * invSqrtAF) (p ^ (a.factorization p)) ≤
        Real.exp (4 * (1 / Real.sqrt (p : ℝ))) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [ArithmeticFunction.coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hpp]
    have hx : invSqrtAF p = 1 / Real.sqrt (p : ℝ) := invSqrtAF_apply p hpp.ne_zero
    simp only [invSqrtAF_pow, hx]
    set x : ℝ := 1 / Real.sqrt (p : ℝ) with hxdef
    have hsq : (4 / 3 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      have h : Real.sqrt ((4 / 3) ^ 2) ≤ Real.sqrt (p : ℝ) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hsp : 0 < Real.sqrt (p : ℝ) := by linarith
    have hx0 : 0 ≤ x := by positivity
    have hx34 : x ≤ 3 / 4 := by
      rw [hxdef, div_le_iff₀ hsp]; linarith
    have hx1 : x ≠ 1 := by intro h; linarith
    rw [geom_sum_eq hx1]
    have h1 : (x ^ (a.factorization p + 1) - 1) / (x - 1) ≤ 1 / (1 - x) := by
      have hpow : 0 ≤ x ^ (a.factorization p + 1) := pow_nonneg hx0 _
      have e : (x ^ (a.factorization p + 1) - 1) / (x - 1) =
          (1 - x ^ (a.factorization p + 1)) / (1 - x) := by
        rw [div_eq_div_iff (by intro h; apply hx1; linarith) (by intro h; apply hx1; linarith)]
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h2 : 1 / (1 - x) ≤ 1 + 4 * x := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    exact h1.trans (h2.trans (by linarith [Real.add_one_le_exp (4 * x)]))
  calc ∏ p ∈ a.primeFactors,
        ((↑ArithmeticFunction.zeta : ArithmeticFunction ℝ) * invSqrtAF) (p ^ (a.factorization p))
      ≤ ∏ p ∈ a.primeFactors, Real.exp (4 * (1 / Real.sqrt (p : ℝ))) := by
        refine Finset.prod_le_prod₀ (fun p hp => ?_) hfac
        rw [ArithmeticFunction.coe_zeta_mul_apply]
        exact Finset.sum_nonneg fun d hd => by
          rw [invSqrtAF_apply d (Nat.pos_of_mem_divisors hd).ne']; positivity
    _ = Real.exp (4 * ∑ p ∈ a.primeFactors, 1 / Real.sqrt (p : ℝ)) := by
        rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ Real.exp (8 * Real.sqrt (a.primeFactors.card : ℝ)) := by
        refine Real.exp_le_exp.2 ?_
        have := sum_inv_sqrt_le_two_sqrt_card a.primeFactors fun p hp =>
          (Nat.prime_of_mem_primeFactors hp).one_le
        linarith

open Classical in
/-- **L4.3 leaf (good `g₀`, sharp)** (PDF p. 33): outside a proportion
`≤ e^{−Λ_{1/3}}` of the block `I^{(s₀)}`, `q₀ ∤ g₀` and `gcd(g₀, a) ≤ B^{1/4}`. The second
condition uses `#{g : gcd(g, a) > T} ≤ ∑_{d ∣ a, d > T} (D/d + 1)` with `1/d ≤ d^{-1/2}T^{-1/2}`,
`∑_{d ∣ a} d^{-1/2} ≤ exp (8 √ω(a))` and `ω(a) ≤ Λ_{1/3}²/256` (from `a ≤ E_q`, `ln Q₀ ≲ Λ_{2/3}`).
Stated for `w ∈ B_{q₀}` without `ClassicalInputs`; `fibre_good_g0_tiny` is the case `w ∈ B*`. -/
theorem good_g0_Bq : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bq q, ∃ A' ⊆ P.block s.1,
      (1 - exp (-Lambda13 (P.N : ℝ))) * ((P.block s.1).card : ℝ) ≤ A'.card ∧
      ∀ g0 ∈ A', ¬ q ∣ g0 ∧ ((Int.gcd (g0 : ℤ) w.1 : ℕ) : ℝ) ≤ (P.B : ℝ) ^ ((1 : ℝ) / 4) := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP q s hs w hw
  subst hPN
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  obtain ⟨hq', hqp, hq1, hq2, hqtop, hBq, hlq1, hlq2, hE1', hE2', hE0, hEq, hEpos,
      -⟩ := Params.adm_ctx hP hL hadm
  obtain ⟨-, hqbig, hqD⟩ := Params.skew_numerics hP hL hq'
  have hQ3 := Params.Q0_cube_le hP hL
  obtain ⟨hb1, hb2, -, -⟩ := Params.box_facts hw
  have hw1pos : 0 < w.1 := by
    have : (0 : ℝ) < (w.1 : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hw1pos.le
  have har : (a : ℝ) = (w.1 : ℝ) := by rw [ha, Int.cast_natCast]
  have hapos : 0 < a := by
    have : (0 : ℝ) < a := by rw [har]; linarith
    exact_mod_cast this
  have haq : a < q := by
    have : (a : ℝ) < q := by rw [har]; linarith
    exact_mod_cast this
  have haN : a ≤ P.N := by
    have := Params.Q0_le_N (P := P)
    omega
  have hq0nat : 0 < q := hqp.pos
  have h20 : 1048576 ≤ q := by have := hqbig; norm_num at this; exact this
  obtain ⟨hB1, hB2, hB0⟩ := Params.B_log hP hL
  have hlam2 : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  have ht105 : (105 : ℝ) ≤ P.llN := hL.loglog
  have hlogN := hL.logN
  -- sizes
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (P.G + 1) / P.nG := ⟨_, rfl⟩
  obtain ⟨L, hL'⟩ : ∃ L : ℕ, L = (P.block s.1).card := ⟨_, rfl⟩
  have hDL : D ≤ L := by rw [hD, hL']; exact Params.block_card_ge hs1
  have hqD3 : q * q * q ≤ D := by
    rw [hD]
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2) (le_trans (le_of_eq (by ring)) hQ3)
  have hqq1 : 1 ≤ q := by omega
  have hqle : q ≤ D := by
    refine le_trans ?_ hqD3
    calc q = q * 1 * 1 := by ring
      _ ≤ q * q * q := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hqq1) hqq1
  have hdiam : ∀ x ∈ P.block s.1, ∀ y ∈ P.block s.1, y ≤ x → x - y ≤ D := by
    intro x hx y hy hxy
    rw [hD]; exact Params.block_diam hx hy hxy
  -- (1) multiples of `q`
  set B1 := (P.block s.1).filter (fun g => q ∣ g) with hB1def
  have hB1c : B1.card ≤ D / q + 1 := by
    have := Params.card_class_le hq0nat hdiam (0 : ZMod q)
    refine le_trans (le_of_eq ?_) this
    congr 1
    exact Finset.filter_congr fun x _ => (ZMod.natCast_eq_zero_iff x q).symm
  set ε := exp (-Lambda13 (P.N : ℝ)) with hε
  have hε0 : 0 < ε := exp_pos _
  obtain ⟨hqB, -⟩ := Params.q_ge_exp hP hL hBq
  have hq0r : (0 : ℝ) < q := by exact_mod_cast hq0nat
  have hεq : 4 ≤ ε * q := by
    have h1 : ε * exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ ε * q :=
      mul_le_mul_of_nonneg_left hqB hε0.le
    have h2 : exp 3 ≤ exp (-Lambda13 (P.N : ℝ) + (18 * Lambda13 (P.N : ℝ) - 20)) :=
      exp_le_exp.2 (by nlinarith [hL.lam])
    rw [exp_add, ← hε] at h2
    have h3 := add_one_le_exp (3 : ℝ)
    linarith
  have hDr : (D : ℝ) ≤ L := by exact_mod_cast hDL
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hqL : (q : ℝ) * q * q ≤ L := by
    have : q * q * q ≤ L := hqD3.trans hDL
    exact_mod_cast this
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hapos' : (0 : ℝ) < a := by exact_mod_cast hapos
  -- (1) multiples of `q`
  have hB1R : (B1.card : ℝ) ≤ ε / 2 * L := by
    have h2 : 1 ≤ D / q := (Nat.le_div_iff_mul_le hq0nat).2 (by omega)
    have h3 : D / q * q ≤ D := Nat.div_mul_le_self D q
    have h4 : B1.card ≤ 2 * (D / q) := by omega
    have h5 : B1.card * q ≤ 2 * D := by
      calc B1.card * q ≤ 2 * (D / q) * q := Nat.mul_le_mul_right q h4
        _ = 2 * (D / q * q) := by ring
        _ ≤ 2 * D := by omega
    have h5r : (B1.card : ℝ) * q ≤ 2 * D := by exact_mod_cast h5
    have hB0' : (0 : ℝ) ≤ B1.card := Nat.cast_nonneg _
    have h6 := mul_le_mul_of_nonneg_left hεq hB0'
    nlinarith
  -- (2) large gcd, by the divisor-sum bound
  have hgi : ∀ g : ℕ, Int.gcd (g : ℤ) w.1 = Nat.gcd g a := by
    intro g; rw [ha]; exact Int.gcd_natCast_natCast g a
  set T : ℝ := (P.B : ℝ) ^ ((1 : ℝ) / 4) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos hB0 _
  have hTlow : exp ((18 * Lambda13 (P.N : ℝ) - 20) / 4) ≤ T := by
    have h1 : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ (P.B : ℝ) :=
      (exp_le_exp.2 hB1).trans (le_of_eq (exp_log hB0))
    calc exp ((18 * Lambda13 (P.N : ℝ) - 20) / 4)
        = (exp (18 * Lambda13 (P.N : ℝ) - 20)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.exp_mul]; congr 1; ring
      _ ≤ T := Real.rpow_le_rpow (exp_pos _).le h1 (by norm_num)
  have hsT : exp ((18 * Lambda13 (P.N : ℝ) - 20) / 8) ≤ Real.sqrt T := by
    have h : exp ((18 * Lambda13 (P.N : ℝ) - 20) / 8) ^ 2 ≤ T := by
      rw [← Real.exp_nat_mul]
      refine le_trans (le_of_eq ?_) hTlow
      congr 1; push_cast; ring
    calc exp ((18 * Lambda13 (P.N : ℝ) - 20) / 8)
        = Real.sqrt (exp ((18 * Lambda13 (P.N : ℝ) - 20) / 8) ^ 2) :=
          (Real.sqrt_sq (exp_pos _).le).symm
      _ ≤ Real.sqrt T := Real.sqrt_le_sqrt h
  have hsT0 : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
  set B2 := (P.block s.1).filter
    (fun g : ℕ => T < ((Int.gcd (g : ℤ) w.1 : ℕ) : ℝ)) with hB2def
  set F := a.divisors.filter (fun d : ℕ => T < (d : ℝ)) with hF
  have hsubB2 : B2 ⊆ F.biUnion (fun d => (P.block s.1).filter (fun g => d ∣ g)) := by
    intro g hg
    obtain ⟨hgb, hgT⟩ := Finset.mem_filter.1 hg
    rw [hgi g] at hgT
    refine Finset.mem_biUnion.2 ⟨Nat.gcd g a, Finset.mem_filter.2 ⟨?_, hgT⟩,
      Finset.mem_filter.2 ⟨hgb, Nat.gcd_dvd_left _ _⟩⟩
    exact Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, hapos.ne'⟩
  have hcls : ∀ d ∈ F, ((P.block s.1).filter (fun g => d ∣ g)).card ≤ D / d + 1 := by
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.1 hd).1
    have := Params.card_class_le hdpos hdiam (0 : ZMod d)
    refine le_trans (le_of_eq ?_) this
    congr 1
    exact Finset.filter_congr fun x _ => (ZMod.natCast_eq_zero_iff x d).symm
  have hB2c : (B2.card : ℝ) ≤
      ∑ d ∈ F, ((D : ℝ) * ((1 / Real.sqrt (d : ℝ)) * (1 / Real.sqrt T)) + 1) := by
    have h1 := (Finset.card_le_card hsubB2).trans Finset.card_biUnion_le
    have h2 : B2.card ≤ ∑ d ∈ F, (D / d + 1) :=
      h1.trans (Finset.sum_le_sum hcls)
    have h2r : (B2.card : ℝ) ≤ ∑ d ∈ F, (((D / d : ℕ) : ℝ) + 1) := by exact_mod_cast h2
    refine h2r.trans (Finset.sum_le_sum fun d hd => ?_)
    obtain ⟨hdd, hdT⟩ := Finset.mem_filter.1 hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hdd
    have hdr : (0 : ℝ) < d := by exact_mod_cast hdpos
    have h3 : ((D / d : ℕ) : ℝ) ≤ (D : ℝ) / d := Nat.cast_div_le
    have h4 : 1 / (d : ℝ) ≤ (1 / Real.sqrt (d : ℝ)) * (1 / Real.sqrt T) := by
      have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hdr
      have hle : Real.sqrt T ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hdT.le
      have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = d := Real.mul_self_sqrt hdr.le
      calc 1 / (d : ℝ) = 1 / (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := by rw [hsq]
        _ ≤ 1 / (Real.sqrt (d : ℝ) * Real.sqrt T) :=
          one_div_le_one_div_of_le (mul_pos hsd hsT0) (mul_le_mul_of_nonneg_left hle hsd.le)
        _ = _ := by rw [one_div_mul_one_div]
    have h5 : (D : ℝ) / d = (D : ℝ) * (1 / d) := by ring
    have h6 := mul_le_mul_of_nonneg_left h4 hD0
    linarith
  -- the divisor sum
  have hσ : ∑ d ∈ F, 1 / Real.sqrt (d : ℝ) ≤ exp (8 * Real.sqrt (a.primeFactors.card : ℝ)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun d _ _ => by positivity)).trans (sum_divisors_inv_sqrt_le a hapos)
  -- `ω(a) ≤ Λ²/256`
  have hΛ1 : (10 : ℝ) ^ 4 ≤ Lambda13 (P.N : ℝ) := hL.lam
  have hΛ0 : 0 < Lambda13 (P.N : ℝ) := by linarith
  have hlogN1 : 1 < Real.log (P.N : ℝ) := by linarith
  have hUps : Ups (P.N : ℝ) * P.llN = Lambda13 (P.N : ℝ) := Ups_mul_loglog hlogN1
  obtain ⟨-, e2⟩ := hL.scales
  have hΛ23t : Lambda23 (P.N : ℝ) * P.llN = Lambda13 (P.N : ℝ) * Lambda13 (P.N : ℝ) := by
    rw [e2, ← hUps]; ring
  have hΛ230 : 0 ≤ Lambda23 (P.N : ℝ) := by
    rw [e2]; exact mul_nonneg (by linarith [hL.U]) hΛ0.le
  have hΛ23 : Lambda23 (P.N : ℝ) * 105 ≤ Lambda13 (P.N : ℝ) * Lambda13 (P.N : ℝ) := by
    rw [← hΛ23t]
    exact mul_le_mul_of_nonneg_left ht105 hΛ230
  obtain ⟨-, hQ1, hQ2⟩ := Params.Q0_facts hP hL
  have hωl := card_primeFactors_mul_log_two_le a
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hω0 : (0 : ℝ) ≤ a.primeFactors.card := Nat.cast_nonneg _
  have hlogaE : Real.log a ≤ Real.log (P.Efun q : ℝ) :=
    Real.log_le_log hapos' (by rw [har]; exact hb2)
  have hωΛ : (a.primeFactors.card : ℝ) ≤ Lambda13 (P.N : ℝ) * Lambda13 (P.N : ℝ) / 256 := by
    have h1 : (a.primeFactors.card : ℝ) * (1 / 2) ≤ Real.log a := by
      have := mul_le_mul_of_nonneg_left hl2.le hω0
      linarith
    have hlq3 : Real.log (q : ℝ) ≤ (1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ) := hlq2.trans hQ2
    have hsq := mul_le_mul_of_nonneg_left hΛ1 hΛ0.le
    linarith only [h1, hlogaE, hE2', hlq3, hΛ23, hsq, hΛ1]
  have h8ω : 8 * Real.sqrt (a.primeFactors.card : ℝ) ≤ Lambda13 (P.N : ℝ) / 2 := by
    have h : Real.sqrt (a.primeFactors.card : ℝ) ≤ Lambda13 (P.N : ℝ) / 16 := by
      calc Real.sqrt (a.primeFactors.card : ℝ)
          ≤ Real.sqrt ((Lambda13 (P.N : ℝ) / 16) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hωΛ])
        _ = _ := Real.sqrt_sq (by linarith only [hΛ0])
    linarith
  -- the bound on `B2`
  have hFcard : (F.card : ℝ) ≤ a := by
    have : F.card ≤ a := (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (Nat.card_divisors_le_self a)
    exact_mod_cast this
  have hsum1 : ∑ d ∈ F, ((D : ℝ) * ((1 / Real.sqrt (d : ℝ)) * (1 / Real.sqrt T)) + 1) =
      (D : ℝ) * (1 / Real.sqrt T) * ∑ d ∈ F, 1 / Real.sqrt (d : ℝ) + F.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun d _ => by ring
  have hinvT : 1 / Real.sqrt T ≤ exp (-((18 * Lambda13 (P.N : ℝ) - 20) / 8)) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) hsT
  have hexp : (D : ℝ) * (1 / Real.sqrt T) * ∑ d ∈ F, 1 / Real.sqrt (d : ℝ) ≤ ε / 4 * L := by
    have e1 : exp (-((18 * Lambda13 (P.N : ℝ) - 20) / 8)) *
        exp (8 * Real.sqrt (a.primeFactors.card : ℝ)) ≤ ε / 4 := by
      rw [← exp_add]
      have h4 : 4 * exp (-((18 * Lambda13 (P.N : ℝ) - 20) / 8) +
          8 * Real.sqrt (a.primeFactors.card : ℝ)) ≤ ε := by
        have h3 : (4 : ℝ) ≤ exp 3 := by linarith [add_one_le_exp (3 : ℝ)]
        calc 4 * exp (-((18 * Lambda13 (P.N : ℝ) - 20) / 8) +
              8 * Real.sqrt (a.primeFactors.card : ℝ))
            ≤ exp 3 * exp (-((18 * Lambda13 (P.N : ℝ) - 20) / 8) +
              8 * Real.sqrt (a.primeFactors.card : ℝ)) :=
              mul_le_mul_of_nonneg_right h3 (exp_pos _).le
          _ = exp (3 + (-((18 * Lambda13 (P.N : ℝ) - 20) / 8) +
              8 * Real.sqrt (a.primeFactors.card : ℝ))) := (exp_add _ _).symm
          _ ≤ ε := exp_le_exp.2 (by linarith only [hlam2, h8ω, sq_nonneg P.llN, ht105])
      linarith
    have hσ0 : 0 ≤ ∑ d ∈ F, 1 / Real.sqrt (d : ℝ) := Finset.sum_nonneg fun d _ => by positivity
    have e2' := mul_le_mul hinvT hσ hσ0 (exp_pos _).le
    calc (D : ℝ) * (1 / Real.sqrt T) * ∑ d ∈ F, 1 / Real.sqrt (d : ℝ)
        ≤ L * (1 / Real.sqrt T * ∑ d ∈ F, 1 / Real.sqrt (d : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hDr (by positivity)
      _ ≤ L * (ε / 4) := mul_le_mul_of_nonneg_left (e2'.trans e1) hL0
      _ = ε / 4 * L := by ring
  have haL : (a : ℝ) ≤ ε / 4 * L := by
    have haq' : (a : ℝ) ≤ q := by exact_mod_cast haq.le
    have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0nat
    have h2 : (4 : ℝ) * q ≤ ε * q * q := by
      have := mul_le_mul_of_nonneg_right hεq hq0r.le
      linarith only [this]
    have h4 := mul_le_mul_of_nonneg_right h2 hq0r.le
    have h3 : ε * q * q * q ≤ ε * L := by
      have := mul_le_mul_of_nonneg_left hqL hε0.le
      linarith only [this]
    have h5 : (q : ℝ) ≤ q * q := le_mul_of_one_le_left hq0r.le h1
    linarith only [haq', h4, h3, h5]
  have hB2R : (B2.card : ℝ) ≤ ε / 2 * L := by
    have := hB2c.trans (le_of_eq hsum1)
    linarith [hexp, hFcard, haL]
  -- assembly
  set A' := (P.block s.1).filter
    (fun g : ℕ => ¬ q ∣ g ∧ ((Int.gcd (g : ℤ) w.1 : ℕ) : ℝ) ≤ (P.B : ℝ) ^ ((1 : ℝ) / 4)) with hA'
  have hsub : P.block s.1 ⊆ (A' ∪ B1) ∪ B2 := by
    intro g hg
    by_cases h1 : q ∣ g
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hg, h1⟩))
    · by_cases h2 : T < ((Int.gcd (g : ℤ) w.1 : ℕ) : ℝ)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hg, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨hg, h1, not_lt.1 h2⟩))
  have hcard : L ≤ A'.card + B1.card + B2.card := by
    rw [hL']
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcardR : (L : ℝ) ≤ A'.card + B1.card + B2.card := by exact_mod_cast hcard
  have hLc : (L : ℝ) = ((P.block s.1).card : ℝ) := by rw [hL']
  refine ⟨A', Finset.filter_subset _ _, ?_, fun g0 hg0 => (Finset.mem_filter.1 hg0).2⟩
  rw [← hLc]
  linarith

open Classical in
/-- **L4.3 leaf (good `g₀`, sharp)** (PDF p. 33): the case `w ∈ B*` of `good_g0_Bq`: outside a
proportion `≤ e^{−Λ_{1/3}}` of the block `I^{(s₀)}`, `q₀ ∤ g₀` and `gcd(g₀, a) ≤ B^{1/4}`. -/
theorem fibre_good_g0_tiny (_hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∃ A' ⊆ P.block s.1,
      (1 - exp (-Lambda13 (P.N : ℝ))) * ((P.block s.1).card : ℝ) ≤ A'.card ∧
      ∀ g0 ∈ A', ¬ q ∣ g0 ∧ ((Int.gcd (g0 : ℤ) w.1 : ℕ) : ℝ) ≤ (P.B : ℝ) ^ ((1 : ℝ) / 4) :=
  good_g0_Bq.mono fun _P _ h q s hs w hw => h q s hs w (Finset.mem_filter.1 hw).1

open Classical in
/-- `fibre_good_g0_tiny` with the weaker proportion `e^{−27(ln ln N)²}`. -/
theorem fibre_good_g0_sharp (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∃ A' ⊆ P.block s.1,
      (1 - exp (-27 * P.llN ^ 2)) * ((P.block s.1).card : ℝ) ≤ A'.card ∧
      ∀ g0 ∈ A', ¬ q ∣ g0 ∧ ((Int.gcd (g0 : ℤ) w.1 : ℕ) : ℝ) ≤ (P.B : ℝ) ^ ((1 : ℝ) / 4) := by
  refine ((fibre_good_g0_tiny hC).and Params.evLargeN).mono fun P hP ⟨hT, hL⟩ => ?_
  intro q s hs w hw
  obtain ⟨A', hsub, hcard, hg⟩ := hT q s hs w hw
  refine ⟨A', hsub, ?_, hg⟩
  have hle : exp (-Lambda13 (P.N : ℝ)) ≤ exp (-27 * P.llN ^ 2) :=
    exp_le_exp.2 (by nlinarith only [hL.lamll, hL.llN_ge, sq_nonneg P.llN,
                       hL.llN_ge, hL.lam, hL.lamloglog])
  have h0 : (0 : ℝ) ≤ ((P.block s.1).card : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hle h0]

open Classical in
/-- **L4.3 sub-step (first moment, one fibre, sharp)**: as `mu_exp_fibre` with relative loss
`5 e^{−27(ln ln N)²}` (`fibre_window_sharp`, and `2q₀ ≤ e^{−27(ln ln N)²} |I^{(s₁)}|` as `q₀ > B`).
-/
theorem mu_exp_fibre_sharp (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∃ A' ⊆ P.block s.1,
      (1 - exp (-27 * P.llN ^ 2)) * ((P.block s.1).card : ℝ) ≤ A'.card ∧
      ∀ g0 ∈ A', (1 - 5 * exp (-27 * P.llN ^ 2)) * ((P.block s.2).card : ℝ) *
          (nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 / q) ≤
        ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) := by
  classical
  obtain ⟨N₁, h1⟩ := fibre_good_g0_sharp hC
  obtain ⟨N₂, h2⟩ := fibre_window_sharp hC
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ (max N₂ N₃), fun P hP hN q s hs w hw => ?_⟩
  have hL := h3 P hP (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  obtain ⟨A', hA'sub, hA'card, hA'good⟩ := h1 P hP (le_trans (le_max_left _ _) hN) q s hs w hw
  refine ⟨A', hA'sub, hA'card, fun g0 hg0 => ?_⟩
  obtain ⟨hg0q, hg0gcd⟩ := hA'good g0 hg0
  have hg0m : g0 ∈ P.block s.1 := hA'sub hg0
  have hs0 := hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  obtain ⟨hq', hqp, hq1, hq2, hqtop, hBq, -, -, -, -, hE0, hEq, hEpos,
      hq0⟩ := Params.adm_ctx hP hL hadm
  obtain ⟨hq3, hcardD, -, hb, c, R, m, hm, hc, hmem, hcardle, hz⟩ :=
      Params.fibre_prog hP hL hs0 hw hg0m
  have hwin := h2 P hP (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)) q s hs0 w hw
    g0 hg0m hg0q hg0gcd c R m _ hm hc hmem hz hcardle
  have hlow := Params.Yab_window_lower hqp hg0q hb hm hc hmem hz
    (fun g1 => (Params.Yab_mem hP hL hs0 hw (g0, g1)).1)
  set ν := nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 with hν
  set Sg := ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) with hSg
  have hν0 : 0 ≤ ν := nu_nonneg43 _ _ _
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have hε1 : ε ≤ 1 / 100000 := by
    have ht : (11025 : ℝ) ≤ P.llN ^ 2 := hL.llN_sq
    exact exp_le_inv_1e5 (by linarith only [hL.llN_sq])
  set K : ℝ := ((P.block s.2).card : ℝ) with hK
  have hKq3 : (q : ℝ) * q * q ≤ K := by rw [hK]; exact_mod_cast (hq3.trans hcardD)
  have hKle : K ≤ q * (2 * (R : ℝ) + 1) + 2 * q := by rw [hK]; exact_mod_cast hcardle
  -- `q > B`, so `ε q² ≥ 2`
  obtain ⟨hBl1, -, hB0'⟩ := Params.B_log hP hL
  have hlam2' : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  obtain ⟨hqB, hq2e⟩ := Params.q_ge_exp hP hL hBq
  have hεq : 2 ≤ ε * ((q : ℝ) * q) := by
    have h1 : ε * exp (36 * Lambda13 (P.N : ℝ) - 40) ≤ ε * ((q : ℝ) * q) :=
      mul_le_mul_of_nonneg_left hq2e hε0.le
    have h2 : exp 1 ≤ exp (-27 * P.llN ^ 2 + (36 * Lambda13 (P.N : ℝ) - 40)) :=
      exp_le_exp.2 (by nlinarith only [sq_nonneg P.llN, hlam2', hL.llN_ge, sq_nonneg P.llN,
                         hL.llN_ge, hL.lam, hL.lamloglog])
    rw [exp_add] at h2
    have h3 := add_one_le_exp (1 : ℝ)
    rw [← hε] at h2
    linarith
  -- `2q ≤ ε K`
  have h2qK : 2 * (q : ℝ) ≤ ε * K := by
    have h1 : ε * ((q : ℝ) * q * q) ≤ ε * K := mul_le_mul_of_nonneg_left hKq3 hε0.le
    have h2 := mul_le_mul_of_nonneg_right hεq hq0.le
    linarith
  have hwin' := abs_le.1 hwin
  have hlow' : (1 - 4 * ε) * ((2 * (R : ℝ) + 1) * ν) ≤ Sg := by
    have := hwin'.1
    linarith [hlow]
  have hqR : (1 - ε) * K ≤ q * (2 * (R : ℝ) + 1) := by linarith
  have hK0 : 0 ≤ K := by rw [hK]; exact Nat.cast_nonneg _
  have h4 : 0 ≤ 1 - 4 * ε := by linarith
  have hfin : (1 - 5 * ε) * K * ν ≤ q * Sg := by
    have a1 := mul_le_mul_of_nonneg_left hlow' hq0.le
    have a2 := mul_le_mul_of_nonneg_left hqR (mul_nonneg h4 hν0)
    have hKν : 0 ≤ ε * (ε * (K * ν)) :=
      mul_nonneg hε0.le (mul_nonneg hε0.le (mul_nonneg hK0 hν0))
    nlinarith only [a1, a2, hKν]
  rw [mul_div_assoc', div_le_iff₀ hq0]
  linarith


open Classical in
/-- **L4.3 sub-step (first moment, one fibre)** (PDF p. 33): the `9/10` form of
`mu_exp_fibre_sharp` (`e^{−27(ln ln N)²} ≤ 10⁻⁵`). -/
theorem mu_exp_fibre (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∃ A' ⊆ P.block s.1, 9 * (P.block s.1).card ≤ 10 * A'.card ∧
      ∀ g0 ∈ A', (9 / 10) * ((P.block s.2).card : ℝ) *
          (nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 / q) ≤
        ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) := by
  refine ((mu_exp_fibre_sharp hC).and Params.evLargeN).mono fun P hP ⟨hsh, hL⟩ => ?_
  intro q s hs w hw
  obtain ⟨A', hsub, hcard, hg⟩ := hsh q s hs w hw
  have e27 : exp (-27 * P.llN ^ 2) ≤ 1 / 100000 :=
    exp_le_inv_1e5 (by linarith only [hL.llN_sq])
  refine ⟨A', hsub, ?_, fun g0 hg0 => ?_⟩
  · have h0 : (0 : ℝ) ≤ ((P.block s.1).card : ℝ) := Nat.cast_nonneg _
    have : (9 : ℝ) * (P.block s.1).card ≤ 10 * A'.card := by
      linarith only [hcard, mul_le_mul_of_nonneg_right e27 h0, h0]
    exact_mod_cast this
  · have hν0 := nu_nonneg43 ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1
    have hnn : 0 ≤ ((P.block s.2).card : ℝ) *
        (nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 / q) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg hν0 (Nat.cast_nonneg _))
    refine le_trans ?_ (hg g0 hg0)
    have := mul_le_mul_of_nonneg_right (show (9 / 10 : ℝ) ≤ 1 - 5 * exp (-27 * P.llN ^ 2) by
      linarith only [e27]) hnn
    linarith only [this]


open Classical in
/-- **L4.3 sub-step (first moment, one pair)** (PDF p. 33): for `(a, b) ∈ B*_{q₀}`,
the valid `g₁ ∈ I^{(s₁)}` for fixed `g₀` form a progression `g₁min + q₀ s` with modulus
`a ≤ E_{q₀} ≤ Q_AP`, free of `S_bad`, and span `H ∈ [X₀ L_N(1/3,−1/5), X₀ e^{−29(ln ln N)²}]`;
`gcd(g₀, a) > B^{1/4}` has probability `≤ L_N(1/3,−0.44) ≪ ν`; then Lemma 3.5(4)(a) and
Lemma 3.5(3) (`nu` continuity) give `E_I[Y_{a,b}] = (1 + O(e^{−27(ln ln N)²}))ν_{a,b}/q₀
≥ ν_{a,b}/(2q₀)`. -/
-- UNCHECKED statement: `zbar` cast to `ℝ` as the first argument of `nu`; order `(y*, u₀) = (.2,
-- .1)`
-- of `tbar` as in `Yab`; exact fibre/average bookkeeping (via `lemma_3_5_4a`,
-- `lemma_3_5_3_continuity`).
theorem mu_step_exp (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s,
      nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 / (2 * q) ≤
        (∑ g ∈ P.subBlock s, P.Yab q s w g) / (P.subBlock s).card := by
  classical
  obtain ⟨N₁, h1⟩ := mu_exp_fibre hC
  obtain ⟨N₂, h2⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ N₂, fun P hP hN q s hs w hw => ?_⟩
  have hL := h2 P hP (le_trans (le_max_right _ _) hN)
  obtain ⟨A', hA'sub, hA'card, hfib⟩ := h1 P hP (le_trans (le_max_left _ _) hN) q s hs w hw
  set A := P.block s.1 with hA
  set B1 := P.block s.2 with hB1
  set ν := nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 with hν
  have hν0 : 0 ≤ ν := nu_nonneg43 _ _ _
  obtain ⟨g', hgs, -⟩ := Params.exists_mem_subBlock hP hL hs
  have hApos : 0 < A.card := Finset.card_pos.2 ⟨_, (Finset.mem_product.1 hgs).1⟩
  have hBpos : 0 < B1.card := Finset.card_pos.2 ⟨_, (Finset.mem_product.1 hgs).2⟩
  have hqp : q.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hs.2.1).1).2
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hAr : (0 : ℝ) < A.card := by exact_mod_cast hApos
  have hBr : (0 : ℝ) < B1.card := by exact_mod_cast hBpos
  have hI : ((P.subBlock s).card : ℝ) = A.card * B1.card := by
    unfold Params.subBlock; rw [Finset.card_product, Nat.cast_mul]
  have hsumP : ∑ g ∈ P.subBlock s, P.Yab q s w g =
      ∑ g0 ∈ A, ∑ g1 ∈ B1, P.Yab q s w (g0, g1) := by
    unfold Params.subBlock; rw [Finset.sum_product]
  have hnn : ∀ g0 ∈ A, 0 ≤ ∑ g1 ∈ B1, P.Yab q s w (g0, g1) := fun g0 _ =>
    Finset.sum_nonneg fun g1 _ => (Params.Yab_mem hP hL hs hw (g0, g1)).1
  have hge : (A'.card : ℝ) * ((9 / 10) * (B1.card : ℝ) * (ν / q)) ≤
      ∑ g0 ∈ A, ∑ g1 ∈ B1, P.Yab q s w (g0, g1) := by
    calc (A'.card : ℝ) * ((9 / 10) * (B1.card : ℝ) * (ν / q))
        = ∑ _g0 ∈ A', ((9 / 10) * (B1.card : ℝ) * (ν / q)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ g0 ∈ A', ∑ g1 ∈ B1, P.Yab q s w (g0, g1) := Finset.sum_le_sum hfib
      _ ≤ ∑ g0 ∈ A, ∑ g1 ∈ B1, P.Yab q s w (g0, g1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hA'sub fun g0 hg0 _ => hnn g0 hg0
  have hA'r : (9 / 10) * (A.card : ℝ) ≤ A'.card := by
    have : (9 : ℝ) * A.card ≤ 10 * A'.card := by exact_mod_cast hA'card
    linarith
  rw [hsumP, hI, div_le_div_iff₀ (by linarith) (mul_pos hAr hBr)]
  set S0 := ∑ g0 ∈ A, ∑ g1 ∈ B1, P.Yab q s w (g0, g1) with hS0
  have hk : 0 ≤ (9 / 10) * (B1.card : ℝ) * (ν / q) := by
    have : 0 ≤ ν / q := div_nonneg hν0 hq0.le
    exact mul_nonneg (mul_nonneg (by norm_num) hBr.le) this
  have h2' := mul_le_mul_of_nonneg_right hA'r hk
  have hS : (81 / 100) * ((A.card : ℝ) * B1.card * (ν / q)) ≤ S0 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right hS hq0.le
  have e : (A.card : ℝ) * B1.card * (ν / q) * q = A.card * B1.card * ν := by field_simp
  have hpos := mul_nonneg (mul_nonneg hAr.le hBr.le) hν0
  nlinarith

/-- **L4.3 sub-step (`ν_{a,b}` lower bound)** (PDF p. 33): `ν_{a,b} ≥ L_N(1/3,−0.17)`
by Lemma 2.8(4) (`TunedGood`) and Lemma 3.5(3) (`lemma_3_5_3_bounds`). -/
-- UNCHECKED statement: the exponent `−0.17` (Lemma 3.5(3) as formalised gives `L13(−0.97)` from its
-- 3rd/4th conjunct; the paper's `−0.17` needs the first conjunct `ZP^{4u₀−1}/(4u₀)!`); if this is
-- not derivable, the constant `3.82` in `lemma_4_3_step_mu` is the thing to re-check.
theorem mu_step_nu (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s,
      L13 P.N (-0.17) ≤
        nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 := by
  obtain ⟨N₁, h1⟩ := lemma_3_5_3_bounds hC.pnt
  obtain ⟨N₂, h2⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ N₂, fun P hP hN q s hs w hw => ?_⟩
  have hL := h2 P hP (le_trans (le_max_right _ _) hN)
  have hb := h1 P hP (le_trans (le_max_left _ _) hN)
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  obtain ⟨hg0, hg0'⟩ := Params.blockStart_range hP hL hq' hs1
  obtain ⟨hg1, hg1'⟩ := Params.blockStart_range hP hL hq' hs2
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, hqp⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  have hBq := (Params.top_range hP hL hqtop hq2).1
  have hw' := Finset.mem_filter.1 hw
  have hT := Params.rat_case hP hL hqtop hq2 hw'.1 hg0 hg0' hg1 hg1'
  have hT' : P.TunedGood (P.zbar q s w) P.J 0.16 := hT
  have htb : P.tbar q s w = P.tuned (P.zbar q s w) P.J := rfl
  rw [htb]
  obtain ⟨hu1, hu2, -, -, hy5, hy6, h4u, hz, h8⟩ := hT'
  -- positivity of `z̄`
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw'.1
  obtain ⟨-, -, hE0⟩ := Params.E_log hP hL hBq hq2
  have hGr : (P.G : ℝ) ≤ P.blockStart s.1 := by exact_mod_cast hg0
  have hGr' : (P.blockStart s.1 : ℝ) ≤ 2 * P.G := by exact_mod_cast hg0'
  have hGs : (P.G : ℝ) ≤ P.blockStart s.2 := by exact_mod_cast hg1
  have hGs' : (P.blockStart s.2 : ℝ) ≤ 2 * P.G := by exact_mod_cast hg1'
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  have hbs1 : (0 : ℝ) ≤ P.blockStart s.1 := by linarith
  have hzpos : (0 : ℝ) < ((P.zbar q s w : ℚ) : ℝ) := by
    have e : ((P.zbar q s w : ℚ) : ℝ) =
        ((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q := by
      unfold Params.zbar zrat
      first | (push_cast; done) | (push_cast; ring)
    rw [e]
    refine div_pos ?_ hq0
    have p1 : 3 * (P.Efun q : ℝ) / 4 * P.G ≤ (w.1 : ℝ) * P.blockStart s.2 :=
      mul_le_mul hb1 hGs hG0.le (by linarith)
    have p2 : (w.2 : ℝ) * P.blockStart s.1 ≤ (P.Efun q : ℝ) / 4 * (2 * P.G) :=
      mul_le_mul hb4 hGr' hbs1 (by linarith)
    nlinarith [mul_pos hEpos hG0]
  have hU := hL.U
  have hadm' : P.Admissible (P.tuned (P.zbar q s w) P.J).2 (P.tuned (P.zbar q s w) P.J).1 :=
    ⟨hy5, hy6, hu1, hu2, by linarith, h8⟩
  have hbb := hb _ _ hadm' ((P.zbar q s w : ℚ) : ℝ) hzpos (hz.trans (by norm_num))
  exact (Params.nu_rat_Lbound hP hL hy5 hy6 (le_trans (le_max_left _ _) hu1) h4u).trans hbb.2.2.2

/-- Numerics: `E²/100 · L_N(1/3,−0.17)/(2q) ≥ L_N(1/3, 3.82)`, since `E² ≥ q e^{4Λ−12}`. -/
theorem mu_numeric {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hq : q.Prime)
    (hBq : P.B < q) (hqQ : q ≤ P.Q0) :
    L13 P.N 3.82 ≤ (P.Efun q : ℝ) ^ 2 / 100 * (L13 P.N (-0.17) / (2 * q)) := by
  obtain ⟨hE, -, h1000⟩ := Params.E_log hP hL hBq hqQ
  have hlam := hL.lam
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  unfold L13
  generalize Lambda13 (P.N : ℝ) = Λ at hlam hE ⊢
  have hE0 : (0 : ℝ) < P.Efun q := by linarith
  -- UNCHECKED: name/direction of `Real.le_log_iff_exp_le`
  have hEe : exp (log (q : ℝ) / 2 + 2 * Λ - 6) ≤ P.Efun q := (Real.le_log_iff_exp_le hE0).1 hE
  have hE2 : (q : ℝ) * exp (4 * Λ - 12) ≤ (P.Efun q : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (exp_pos _).le hEe 2
    have e : exp (log (q : ℝ) / 2 + 2 * Λ - 6) ^ 2 = q * exp (4 * Λ - 12) := by
      rw [← exp_nat_mul]
      have : ((2 : ℕ) : ℝ) * (log (q : ℝ) / 2 + 2 * Λ - 6) = log q + (4 * Λ - 12) := by
        push_cast; ring
      rw [this, exp_add, exp_log hq0]
    rwa [e] at h
  have hexp : (200 : ℝ) ≤ exp (0.01 * Λ - 12) := by
    have h2 : (45 : ℝ) ≤ exp ((0.01 * Λ - 12) / 2) := by
      have := add_one_le_exp ((0.01 * Λ - 12) / 2)
      linarith
    calc (200 : ℝ) ≤ 45 * 45 := by norm_num
      _ ≤ exp ((0.01 * Λ - 12) / 2) * exp ((0.01 * Λ - 12) / 2) :=
        mul_le_mul h2 h2 (by norm_num) (exp_pos _).le
      _ = exp (0.01 * Λ - 12) := by rw [← exp_add]; congr 1; ring
  have hkey : 200 * exp (3.82 * Λ) ≤ exp (4 * Λ - 12) * exp (-0.17 * Λ) := by
    have e : exp (4 * Λ - 12) * exp (-0.17 * Λ) = exp (3.82 * Λ) * exp (0.01 * Λ - 12) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hexp (exp_pos (3.82 * Λ)).le
    linarith
  rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
  have hb := exp_pos (-0.17 * Λ)
  have h5 : (q : ℝ) * exp (4 * Λ - 12) * exp (-0.17 * Λ) ≤
      (P.Efun q : ℝ) ^ 2 * exp (-0.17 * Λ) := mul_le_mul_of_nonneg_right hE2 hb.le
  have h6 := mul_le_mul_of_nonneg_left hkey hq0.le
  nlinarith [h5, h6]

/-- `mu_numeric` for all admissible primes. -/
theorem mu_numeric_ev : EvParams fun P => ∀ q ∈ P.admPrimes,
    L13 P.N 3.82 ≤ (P.Efun q : ℝ) ^ 2 / 100 * (L13 P.N (-0.17) / (2 * q)) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP q hq
  subst hPN
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hq
  obtain ⟨⟨⟨hq1, hq2⟩, hqp⟩, -, -⟩ := hq
  have hqtop : P.Q0 < 2 * q := by omega
  exact mu_numeric hP hL hqp (Params.top_range hP hL hqtop hq2).1 hq2

/-- **L4.3 (first moment, assembled)**: `μ_rat = ∑_{(a,b) ∈ B*} E_I[Y_{a,b}]
≥ |B*| · L_N(1/3,−0.17)/(2q₀) ≥ (E²/100) · L_N(1/3,−0.17)/(2q₀)`. -/
theorem mu_lower_E (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    (P.Efun q : ℝ) ^ 2 / 100 * (L13 P.N (-0.17) / (2 * q)) ≤ P.μrat q s := by
  have H := (mu_step_card hC).and ((mu_step_exp hC).and (mu_step_nu hC))
  refine H.mono fun P _ ⟨hcard, hexp, hnu⟩ => ?_
  intro q s hs
  have hqp : q.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hs.2.1).1).2
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have h1 : ∀ w ∈ P.Bstar q s, L13 P.N (-0.17) / (2 * q) ≤
      (∑ g ∈ P.subBlock s, P.Yab q s w g) / (P.subBlock s).card := fun w hw =>
    (div_le_div_of_nonneg_right (hnu q s hs w hw) (by linarith)).trans (hexp q s hs w hw)
  have h2 := Finset.card_nsmul_le_sum (P.Bstar q s) _ _ h1
  rw [nsmul_eq_mul] at h2
  have hnn : 0 ≤ L13 P.N (-0.17) / (2 * q) := by unfold L13; positivity
  have h3 := mul_le_mul_of_nonneg_right (hcard q s hs) hnn
  have h4 : P.μrat q s =
      ∑ w ∈ P.Bstar q s, (∑ g ∈ P.subBlock s, P.Yab q s w g) / (P.subBlock s).card := by
    unfold Params.μrat Params.Wrat
    rw [Finset.sum_comm, Finset.sum_div]
  rw [h4]
  exact h3.trans h2

/-- A subset of a set of diameter `≤ D` whose elements are pairwise congruent mod `M` has at
most `D/M + 1` elements. -/
theorem card_le_of_dvd {A F : Finset ℕ} {D M : ℕ} (hM : 0 < M)
    (hD : ∀ x ∈ A, ∀ y ∈ A, y ≤ x → x - y ≤ D) (hF : F ⊆ A)
    (hdiv : ∀ x ∈ F, ∀ y ∈ F, (M : ℤ) ∣ (x : ℤ) - y) : F.card ≤ D / M + 1 := by
  classical
  rcases F.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · rw [h]; simp
  have key := Params.card_class_le hM hD (x0 : ZMod M)
  refine le_trans (Finset.card_le_card ?_) key
  intro x hx
  refine Finset.mem_filter.2 ⟨hF hx, ?_⟩
  have h1 := hdiv x hx x0 hx0
  have h2 : (((x : ℤ) - x0 : ℤ) : ZMod M) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 h1
  push_cast at h2
  exact sub_eq_zero.1 h2

theorem nat_div_add_one_le' {D m : ℕ} (hm : 0 < m) (h : 4 * m ≤ D) :
    (((D / m + 1 : ℕ)) : ℝ) ≤ 5 / 4 * (D : ℝ) / m := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ((D / m : ℕ) : ℝ) ≤ (D : ℝ) / m := Nat.cast_div_le
  have h3 : 4 * (m : ℝ) ≤ D := by exact_mod_cast h
  push_cast
  rw [le_div_iff₀ hmr]
  have e : (D : ℝ) / m * m = D := by field_simp
  have h4 : ((D / m : ℕ) : ℝ) * m ≤ D := by
    calc _ ≤ (D : ℝ) / m * m := mul_le_mul_of_nonneg_right h1 hmr.le
      _ = D := e
  nlinarith

theorem nat_div_add_one_le {D m : ℕ} (hm : 0 < m) (h : m ≤ D) :
    (((D / m + 1 : ℕ)) : ℝ) ≤ 2 * (D : ℝ) / m := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ((D / m : ℕ) : ℝ) ≤ (D : ℝ) / m := Nat.cast_div_le
  have h3 : (m : ℝ) ≤ D := by exact_mod_cast h
  push_cast
  rw [le_div_iff₀ hmr]
  have hmne : (m : ℝ) ≠ 0 := hmr.ne'
  have e : (D : ℝ) / m * m = D := by field_simp
  have h4 : ((D / m : ℕ) : ℝ) * m ≤ D := by
    calc _ ≤ (D : ℝ) / m * m := mul_le_mul_of_nonneg_right h1 hmr.le
      _ = D := e
  nlinarith

theorem fiber_card_le {B : Finset ℕ} {D M : ℕ} (hM : 0 < M)
    (hB : ∀ x ∈ B, ∀ y ∈ B, y ≤ x → x - y ≤ D) {a b : ℤ} (hc : IsCoprime (M : ℤ) a) (x : ℕ) :
    (B.filter fun y : ℕ => (M : ℤ) ∣ a * y - b * x).card ≤ D / M + 1 := by
  classical
  refine card_le_of_dvd hM hB (Finset.filter_subset _ _) ?_
  intro y hy y' hy'
  have h1 := (Finset.mem_filter.1 hy).2
  have h2 := (Finset.mem_filter.1 hy').2
  have h3 : (M : ℤ) ∣ a * ((y : ℤ) - y') := by
    have := dvd_sub h1 h2
    have e : a * (y : ℤ) - b * x - (a * y' - b * x) = a * ((y : ℤ) - y') := by ring
    rwa [e] at this
  exact hc.dvd_of_dvd_mul_left h3

/-- Pure counting for the pruning step: the pairs `(g₀, g₁) ∈ A × B` (blocks of diameter `≤ D`)
with `q p² ∣ a g₁ − b g₀` number at most `2 |A||B|/(q p)` if `p ∣ a` and `2 |A||B|/(q p²)`
otherwise. -/
theorem prune_count {A B : Finset ℕ} {D q p : ℕ} (hq : q.Prime) (hp : p.Prime) {a b : ℤ}
    (hA : ∀ x ∈ A, ∀ y ∈ A, y ≤ x → x - y ≤ D) (hB : ∀ x ∈ B, ∀ y ∈ B, y ≤ x → x - y ≤ D)
    (hDA : D ≤ A.card) (hDB : D ≤ B.card) (hqa : ¬ (q : ℤ) ∣ a)
    (hab : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ b) (hD : q * p ^ 2 ≤ D) :
    (((A ×ˢ B).filter fun g : ℕ × ℕ => (q : ℤ) ∣ a * g.2 - b * g.1 ∧
        (p : ℤ) ^ 2 ∣ (a * g.2 - b * g.1) / q).card : ℝ) ≤
      (A.card : ℝ) * B.card *
        (2 / (q : ℝ) * (if (p : ℤ) ∣ a then 1 / (p : ℝ) else 1 / (p : ℝ) ^ 2)) := by
  classical
  have hq0 : 0 < q := hq.pos
  have hp0 : 0 < p := hp.pos
  have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hcq : IsCoprime (q : ℤ) a := (Irreducible.coprime_iff_not_dvd hqz.irreducible).2 hqa
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  have hpD : p ≤ D := le_trans (le_trans (Nat.le_self_pow (n := 2) (by norm_num) p)
    (Nat.le_mul_of_pos_left _ hq0)) hD
  have hqD : q ≤ D := le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp0 2)) hD
  have hDr : (D : ℝ) ≤ A.card := by exact_mod_cast hDA
  have hDr' : (D : ℝ) ≤ B.card := by exact_mod_cast hDB
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  by_cases hpa : (p : ℤ) ∣ a
  · rw [ite_eq_left hpa]
    have hpb : ¬ (p : ℤ) ∣ b := hab.resolve_left (not_not.2 hpa)
    set A' := A.filter fun x => p ∣ x with hA'
    have hsub : ((A ×ˢ B).filter fun g : ℕ × ℕ => (q : ℤ) ∣ a * g.2 - b * g.1 ∧
        (p : ℤ) ^ 2 ∣ (a * g.2 - b * g.1) / q) ⊆
        (A' ×ˢ B).filter fun g : ℕ × ℕ => (q : ℤ) ∣ a * g.2 - b * g.1 := by
      intro g hg
      obtain ⟨hgm, hq1, hp2⟩ := Finset.mem_filter.1 hg
      have hn : (q : ℤ) * ((a * g.2 - b * g.1) / q) = a * g.2 - b * g.1 :=
        Int.mul_ediv_cancel' hq1
      have hp1 : (p : ℤ) ∣ a * g.2 - b * g.1 := by
        have := Dvd.dvd.mul_left ((dvd_pow_self (p : ℤ) two_ne_zero).trans hp2) (q : ℤ)
        rwa [hn] at this
      have hbg : (p : ℤ) ∣ b * g.1 := by
        have h0 : (p : ℤ) ∣ a * g.2 := Dvd.dvd.mul_right hpa _
        have h := dvd_sub h0 hp1
        have e : a * g.2 - (a * g.2 - b * g.1) = b * g.1 := by ring
        rwa [e] at h
      have hg1 : (p : ℤ) ∣ (g.1 : ℤ) := (hpz.dvd_or_dvd hbg).resolve_left hpb
      have hgm' := Finset.mem_product.1 hgm
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_filter.2
        ⟨hgm'.1, Int.natCast_dvd_natCast.1 hg1⟩, hgm'.2⟩, hq1⟩
    have hcard1 : ((A ×ˢ B).filter fun g : ℕ × ℕ => (q : ℤ) ∣ a * g.2 - b * g.1 ∧
        (p : ℤ) ^ 2 ∣ (a * g.2 - b * g.1) / q).card ≤ A'.card * (D / q + 1) :=
      (Finset.card_le_card hsub).trans (Params.card_filter_prod_fst_le A' B
        (fun x y => (q : ℤ) ∣ a * y - b * x) (D / q + 1)
        (fun x _ => fiber_card_le (b := b) hq0 hB hcq x))
    have hA'card : A'.card ≤ D / p + 1 :=
      card_le_of_dvd hp0 hA (Finset.filter_subset _ _) fun x hx y hy =>
        dvd_sub (Int.natCast_dvd_natCast.2 (Finset.mem_filter.1 hx).2)
          (Int.natCast_dvd_natCast.2 (Finset.mem_filter.1 hy).2)
    have hqp : 4 ≤ q * p := by nlinarith [hq.two_le, hp.two_le]
    have h4p : 4 * p ≤ D :=
      calc 4 * p ≤ (q * p) * p := Nat.mul_le_mul_right p hqp
        _ = q * p ^ 2 := by ring
        _ ≤ D := hD
    have h4q : 4 * q ≤ D :=
      calc 4 * q ≤ p ^ 2 * q := Nat.mul_le_mul_right q (by nlinarith [hp.two_le])
        _ = q * p ^ 2 := by ring
        _ ≤ D := hD
    have h1 : (A'.card : ℝ) ≤ 5 / 4 * D / p :=
      le_trans (by exact_mod_cast hA'card) (nat_div_add_one_le' hp0 h4p)
    have h2 : (((A ×ˢ B).filter fun g : ℕ × ℕ => (q : ℤ) ∣ a * g.2 - b * g.1 ∧
        (p : ℤ) ^ 2 ∣ (a * g.2 - b * g.1) / q).card : ℝ) ≤
        (A'.card : ℝ) * ((D / q + 1 : ℕ) : ℝ) := by exact_mod_cast hcard1
    have h3 := nat_div_add_one_le' hq0 h4q
    have hDD : (D : ℝ) * D ≤ (A.card : ℝ) * B.card := mul_le_mul hDr hDr' hD0 (Nat.cast_nonneg _)
    have hk : (0 : ℝ) ≤ 1 / ((q : ℝ) * p) := (one_div_pos.2 (mul_pos hqr hpr)).le
    calc _ ≤ (A'.card : ℝ) * ((D / q + 1 : ℕ) : ℝ) := h2
      _ ≤ (5 / 4 * D / p) * (5 / 4 * D / q) :=
          mul_le_mul h1 h3 (Nat.cast_nonneg _) (by positivity)
      _ = 25 / 16 * ((D : ℝ) * D) * (1 / ((q : ℝ) * p)) := by ring
      _ ≤ 2 * ((A.card : ℝ) * B.card) * (1 / ((q : ℝ) * p)) :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hDD, mul_nonneg hD0 hD0]) hk
      _ = (A.card : ℝ) * B.card * (2 / (q : ℝ) * (1 / (p : ℝ))) := by ring
  · rw [ite_eq_right hpa]
    have hM0 : 0 < q * p ^ 2 := Nat.mul_pos hq0 (pow_pos hp0 2)
    have hMc : (((q * p ^ 2 : ℕ)) : ℤ) = (q : ℤ) * (p : ℤ) ^ 2 := by push_cast; ring
    have hcM : IsCoprime (((q * p ^ 2 : ℕ)) : ℤ) a := by
      have h1 : IsCoprime (p : ℤ) a := (Irreducible.coprime_iff_not_dvd hpz.irreducible).2 hpa
      rw [hMc]
      exact hcq.mul_left h1.pow_left
    have hsub : ((A ×ˢ B).filter fun g : ℕ × ℕ => (q : ℤ) ∣ a * g.2 - b * g.1 ∧
        (p : ℤ) ^ 2 ∣ (a * g.2 - b * g.1) / q) ⊆
        (A ×ˢ B).filter fun g : ℕ × ℕ => (((q * p ^ 2 : ℕ)) : ℤ) ∣ a * g.2 - b * g.1 := by
      intro g hg
      obtain ⟨hgm, hq1, hp2⟩ := Finset.mem_filter.1 hg
      have hn : (q : ℤ) * ((a * g.2 - b * g.1) / q) = a * g.2 - b * g.1 :=
        Int.mul_ediv_cancel' hq1
      refine Finset.mem_filter.2 ⟨hgm, ?_⟩
      have := mul_dvd_mul_left (q : ℤ) hp2
      rw [hn] at this
      rw [hMc]
      exact this
    have hcard1 : ((A ×ˢ B).filter fun g : ℕ × ℕ => (q : ℤ) ∣ a * g.2 - b * g.1 ∧
        (p : ℤ) ^ 2 ∣ (a * g.2 - b * g.1) / q).card ≤ A.card * (D / (q * p ^ 2) + 1) :=
      (Finset.card_le_card hsub).trans (Params.card_filter_prod_fst_le A B
        (fun x y => (((q * p ^ 2 : ℕ)) : ℤ) ∣ a * y - b * x) (D / (q * p ^ 2) + 1)
        (fun x _ => fiber_card_le (b := b) hM0 hB hcM x))
    have h3 := nat_div_add_one_le hM0 hD
    rw [Nat.cast_mul, Nat.cast_pow] at h3
    have h2 : (((A ×ˢ B).filter fun g : ℕ × ℕ => (q : ℤ) ∣ a * g.2 - b * g.1 ∧
        (p : ℤ) ^ 2 ∣ (a * g.2 - b * g.1) / q).card : ℝ) ≤
        (A.card : ℝ) * ((D / (q * p ^ 2) + 1 : ℕ) : ℝ) := by exact_mod_cast hcard1
    have hMr : (0 : ℝ) < (q : ℝ) * (p : ℝ) ^ 2 := mul_pos hqr (pow_pos hpr 2)
    have h4 : (2 * (D : ℝ)) / ((q : ℝ) * (p : ℝ) ^ 2) ≤
        (B.card : ℝ) * (2 / (q : ℝ) * (1 / (p : ℝ) ^ 2)) := by
      calc (2 * (D : ℝ)) / ((q : ℝ) * (p : ℝ) ^ 2)
          ≤ (2 * (B.card : ℝ)) / ((q : ℝ) * (p : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (by linarith) hMr.le
        _ = (B.card : ℝ) * (2 / (q : ℝ) * (1 / (p : ℝ) ^ 2)) := by ring
        _ ≤ (B.card : ℝ) * (2 / (q : ℝ) * (1 / (p : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by norm_num) hqr.le) (by positivity))
              (Nat.cast_nonneg _)
    calc _ ≤ (A.card : ℝ) * ((D / (q * p ^ 2) + 1 : ℕ) : ℝ) := h2
      _ ≤ (A.card : ℝ) * ((2 * (D : ℝ)) / ((q : ℝ) * (p : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ ≤ (A.card : ℝ) * ((B.card : ℝ) * (2 / (q : ℝ) * (1 / (p : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
      _ = _ := by ring

open Classical in
/-- **L4.3 sub-step (pruning, one pair and one prime)** (PDF p. 34): for
`(a, b) ∈ B*_{q₀}` and `p ∈ P(ȳ_{a,b})`, the probability over `I` that `q₀ ∣ ag₁ − bg₀` and
`p² ∣ z_{a,b}` is `≤ 2/(p q₀)` if `p ∣ a` and `≤ 2/(p² q₀)` if `p ∤ a` (progression of `g₁`
modulo `q₀`, then modulo `p²` resp. `p`, with the span `H ≥ q₀p²`). -/
-- Paper (p. 34): `∑ (2·𝟏_{p|a}/(p q₀) + 2·𝟏_{p∤a}/(p² q₀))` (the extracted text flattens the
-- stacked `2·𝟏` to `21`; the page image shows the constant is 2).
theorem prune_step_pair (_hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∀ p ∈ dyadicPrimes (P.tbar q s w).2,
      ∑ g ∈ P.subBlock s, P.pruneInd q s w p g ≤
        (P.subBlock s).card * (2 / (q : ℝ) * (if (p : ℤ) ∣ w.1 then 1 / (p : ℝ) else 1 /
            (p : ℝ) ^ 2)) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP q s hs w hw p hpP
  subst hPN
  obtain ⟨hy, hyQ⟩ := Params.tbar_range hP hL hs hw
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  obtain ⟨hq', hqp, hq1, hq2, hqtop, hBq, -, -, -, -, hE0, -, -, -⟩ := Params.adm_ctx hP hL hadm
  have hQ3 := Params.Q0_cube_le hP hL
  have hpp : p.Prime := (Weight.mem_primes.1 hpP).1
  have hpy : p ≤ (P.tbar q s w).2 := (Weight.mem_primes.1 hpP).2.2
  have hpQ : p ≤ P.Q0 := hpy.trans hyQ
  have hDpq : q * p ^ 2 ≤ (P.G + 1) / P.nG :=
    calc q * p ^ 2 ≤ P.Q0 * P.Q0 ^ 2 := Nat.mul_le_mul hq2 (Nat.pow_le_pow_left hpQ 2)
      _ = P.Q0 ^ 3 := by ring
      _ ≤ _ := hQ3
  -- `0 < a < q₀`, so `q₀ ∤ a`
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨hb1, hb2, -, -⟩ := Params.box_facts hw'.1
  have hEq := Params.E_le hP hL hBq hq2
  have hlam := hL.lam
  have hL1 : (1 : ℝ) < L13 P.N 6.9 := by
    unfold L13
    have := add_one_le_exp (6.9 * Lambda13 (P.N : ℝ))
    linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hwq : (w.1 : ℝ) < q := by
    rw [le_div_iff₀ (by linarith)] at hEq
    have := mul_lt_mul_of_pos_left hL1 hEpos
    linarith
  have hw1pos : 0 < w.1 := by
    have : (0 : ℝ) < w.1 := by linarith
    exact_mod_cast this
  have hwq' : w.1 < (q : ℤ) := by exact_mod_cast hwq
  have hqa : ¬ (q : ℤ) ∣ w.1 := fun h => absurd (Int.le_of_dvd hw1pos h) (not_le.2 hwq')
  -- primitivity
  have hab : ¬ (p : ℤ) ∣ w.1 ∨ ¬ (p : ℤ) ∣ w.2 := by
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have h3 := Int.dvd_gcd h1 h2
    rw [hw'.2.1] at h3
    exact hpp.one_lt.ne' (Nat.dvd_one.1 h3)
  have hcount := prune_count (A := P.block s.1) (B := P.block s.2) (D := (P.G + 1) / P.nG)
    (q := q) (p := p) hqp hpp (a := w.1) (b := w.2)
    (fun x hx y hy hxy => Params.block_diam hx hy hxy)
    (fun x hx y hy hxy => Params.block_diam hx hy hxy)
    (Params.block_card_ge hs1) (Params.block_card_ge hs2) hqa hab hDpq
  have hsum : ∑ g ∈ P.subBlock s, P.pruneInd q s w p g ≤
      ((((P.block s.1 ×ˢ P.block s.2).filter fun g : ℕ × ℕ => (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 ∧
        (p : ℤ) ^ 2 ∣ (w.1 * g.2 - w.2 * g.1) / q).card : ℕ) : ℝ) := by
    unfold Params.subBlock
    rw [← Finset.sum_boole]
    refine Finset.sum_le_sum fun g _ => ?_
    unfold Params.pruneInd
    by_cases h : P.Yab q s w g ≠ 0 ∧ (p : ℤ) ^ 2 ∣ Params.zab g.1 g.2 q w
    · rw [ite_eq_left h]
      have hY := h.1
      unfold Params.Yab at hY
      by_cases hc : ¬ q ∣ g.1 * g.2 ∧ (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1
      · have hcond : (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 ∧
            (p : ℤ) ^ 2 ∣ (w.1 * g.2 - w.2 * g.1) / q := ⟨hc.2, h.2⟩
        exact (ite_eq_left hcond).symm.le
      · rw [ite_eq_right hc] at hY
        exact absurd rfl hY
    · rw [ite_eq_right h]
      split_ifs <;> norm_num
  have hI : ((P.subBlock s).card : ℝ) = (P.block s.1).card * (P.block s.2).card := by
    unfold Params.subBlock; rw [Finset.card_product, Nat.cast_mul]
  rw [hI]
  exact hsum.trans hcount

theorem card_dyadicPrimes_le (y : ℕ) : (dyadicPrimes y).card ≤ y := by
  unfold dyadicPrimes dyadicInts
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
  rw [Nat.card_Ioc]; omega

/-- One pair `(a, b)`: the sum over `p ∈ P(y)` of `2/q · (1/p if p ∣ a else 1/p²)` is at most
`2/q · (2 W + 4)/y`, where `W` bounds the number of primes of `P(y)` dividing `a`
(`p > y/2`, `|P(y)| ≤ y`). -/
theorem prune_sum_pair_bound {y : ℕ} {a : ℤ} {q : ℝ} (hq : 0 < q) (hy : 0 < y) {Wm : ℝ}
    (hW : (((dyadicPrimes y).filter fun p : ℕ => (p : ℤ) ∣ a).card : ℝ) ≤ Wm) :
    ∑ p ∈ dyadicPrimes y, (2 / q * (if (p : ℤ) ∣ a then 1 / (p : ℝ) else 1 / (p : ℝ) ^ 2)) ≤
      2 / q * (2 * Wm + 4) / (y : ℝ) := by
  classical
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have hyne : (y : ℝ) ≠ 0 := hy0.ne'
  have h2q : (0 : ℝ) ≤ 2 / q := div_nonneg (by norm_num) hq.le
  have term : ∀ p ∈ dyadicPrimes y, 2 / q * (if (p : ℤ) ∣ a then 1 / (p : ℝ) else 1 /
      (p : ℝ) ^ 2) ≤
      2 / q * ((if (p : ℤ) ∣ a then 2 / (y : ℝ) else 0) + 4 / (y : ℝ) ^ 2) := by
    intro p hp
    obtain ⟨hpp, h1, h2⟩ := Weight.mem_primes.1 hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have h1' : (y : ℝ) < 2 * p := by exact_mod_cast h1
    refine mul_le_mul_of_nonneg_left ?_ h2q
    have e1 : 1 / (p : ℝ) ≤ 2 / y := by
      rw [div_le_div_iff₀ hp0 hy0]; linarith
    have e2 : 1 / (p : ℝ) ^ 2 ≤ 4 / (y : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos (sub_pos.2 h1') (add_pos hy0 (by linarith : (0 : ℝ) < 2 * p))]
    have e3 : (0 : ℝ) ≤ 4 / (y : ℝ) ^ 2 := by positivity
    have e4 : (0 : ℝ) ≤ 2 / (y : ℝ) := by positivity
    split_ifs <;> linarith
  calc ∑ p ∈ dyadicPrimes y, (2 / q * (if (p : ℤ) ∣ a then 1 / (p : ℝ) else 1 / (p : ℝ) ^ 2))
      ≤ ∑ p ∈ dyadicPrimes y, 2 / q * ((if (p : ℤ) ∣ a then 2 / (y : ℝ) else 0) + 4 /
          (y : ℝ) ^ 2) :=
        Finset.sum_le_sum term
    _ = 2 / q * (2 / (y : ℝ) * (((dyadicPrimes y).filter fun p : ℕ => (p : ℤ) ∣ a).card : ℝ) +
          ((dyadicPrimes y).card : ℝ) * (4 / (y : ℝ) ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
          Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        ring
    _ ≤ 2 / q * (2 / (y : ℝ) * Wm + 4 / (y : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ h2q
        have hP : ((dyadicPrimes y).card : ℝ) ≤ y := by exact_mod_cast card_dyadicPrimes_le y
        have h1 : 2 / (y : ℝ) * (((dyadicPrimes y).filter fun p : ℕ => (p : ℤ) ∣ a).card : ℝ) ≤
            2 / (y : ℝ) * Wm := mul_le_mul_of_nonneg_left hW (by positivity)
        have h2 : ((dyadicPrimes y).card : ℝ) * (4 / (y : ℝ) ^ 2) ≤ 4 / y := by
          calc ((dyadicPrimes y).card : ℝ) * (4 / (y : ℝ) ^ 2)
              ≤ (y : ℝ) * (4 / (y : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hP (by positivity)
            _ = 4 / y := by field_simp <;> ring
        linarith
    _ = 2 / q * (2 * Wm + 4) / (y : ℝ) := by ring

/-- `|B_q| ≤ E_q²` (for `E_q ≥ 1`). -/
theorem Bq_card_le (P : Params) (q : ℕ) (hE : 1 ≤ P.Efun q) :
    (P.Bq q).card ≤ P.Efun q * P.Efun q := by
  unfold Params.Bq
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
  have hE0 : (0 : ℚ) < P.Efun q := Nat.cast_pos.2 (by omega)
  apply Nat.mul_le_mul
  · have h1 : 0 < ⌈(3 : ℚ) * P.Efun q / 4⌉ := Int.ceil_pos.2 (by linarith)
    omega
  · have h1 : 0 < ⌈(P.Efun q : ℚ) / 8⌉ := Int.ceil_pos.2 (by linarith)
    have h2 : ⌊(P.Efun q : ℚ) / 4⌋ < (P.Efun q : ℤ) + 1 :=
      Int.floor_lt.2 (by push_cast; linarith)
    omega

open Classical in
/-- **L4.3 sub-step (pruning, sum over pairs and primes)** (PDF p. 34): since
`p > ȳ_{a,b}/2 ≥ B^{0.99}/2` (`TunedGood`), `ω(a) ≤ ln N` and `|B*| ≤ E²`, the double sum is
`≪ B^{−0.9}E²/q₀`. -/
theorem prune_step_sum (_hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w ∈ P.Bstar q s, ∑ p ∈ dyadicPrimes (P.tbar q s w).2,
      (2 / (q : ℝ) * (if (p : ℤ) ∣ w.1 then 1 / (p : ℝ) else 1 / (p : ℝ) ^ 2)) ≤
        (P.Efun q : ℝ) ^ 2 / q * (P.B : ℝ) ^ (-0.9 : ℝ) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, polylog_le_L13 231 1 (δ := 1) (by norm_num)]
    with N hL hK P hPN hP q s hs
  subst hPN
  rw [pow_one, one_mul] at hK
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  obtain ⟨hq', hqp, hq1, hq2, hqtop, hBq, -, -, -, hE2, hE0, -, -, hq0⟩ := Params.adm_ctx hP hL hadm
  obtain ⟨-, -, hqD⟩ := Params.skew_numerics hP hL hq'
  obtain ⟨hlogB, -, hB0⟩ := Params.B_log hP hL
  have hlam := hL.lam
  have hlogN := hL.logN
  have hLpos : 0 < log (P.N : ℝ) := by linarith
  -- a point `g` of the sub-block
  have hD : 0 < (P.G + 1) / P.nG := lt_of_lt_of_le hqp.pos hqD
  obtain ⟨g0, hg0m⟩ := Finset.card_pos.1 (lt_of_lt_of_le hD (Params.block_card_ge hs1))
  obtain ⟨g1, hg1m⟩ := Finset.card_pos.1 (lt_of_lt_of_le hD (Params.block_card_ge hs2))
  have hgs : (g0, g1) ∈ P.subBlock s := Finset.mem_product.2 ⟨hg0m, hg1m⟩
  obtain ⟨hg0, hg0'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg0m).1
  obtain ⟨hg1, hg1'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg1m).1
  -- `B^{0.99} ≤ ȳ` for every `(a, b) ∈ B*`
  have hw_y : ∀ w ∈ P.Bstar q s, (P.B : ℝ) ^ (0.99 : ℝ) ≤ ((P.tbar q s w).2 : ℝ) := by
    intro w hw
    have hw' := Finset.mem_filter.1 hw
    have e := (hw'.2.2.2.2 (g0, g1) hgs).symm
    have hT := Params.rat_case hP hL hqtop hq2 hw'.1 hg0 hg0' hg1 hg1'
    rw [e]
    obtain ⟨-, -, -, -, h5, -, -, -, -⟩ := hT
    exact h5
  -- `ln` bounds
  have hΛle : Lambda13 (P.N : ℝ) ≤ log (P.N : ℝ) := by
    rw [Lambda13_eq_div (x := (P.N : ℝ)) (by linarith)]
    apply div_le_self (by linarith)
    have := hL.U
    nlinarith
  have hqN : log (q : ℝ) ≤ log (P.N : ℝ) :=
    log_le_log hq0 (by exact_mod_cast hq2.trans Params.Q0_le_N)
  have hl2 : (0.69 : ℝ) < log 2 := by have := log_two_gt_d9; linarith
  have hEn : 1000 ≤ P.Efun q := by exact_mod_cast hE0
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hlogE : log (P.Efun q : ℝ) ≤ 3 * log (P.N : ℝ) := by linarith
  -- per pair
  have hperw : ∀ w ∈ P.Bstar q s, ∑ p ∈ dyadicPrimes (P.tbar q s w).2,
      (2 / (q : ℝ) * (if (p : ℤ) ∣ w.1 then 1 / (p : ℝ) else 1 / (p : ℝ) ^ 2)) ≤
        2 / (q : ℝ) * (10 * log (P.N : ℝ) + 4) / (P.B : ℝ) ^ (0.99 : ℝ) := by
    intro w hw
    have hyB := hw_y w hw
    obtain ⟨hb1, hb2, -, -⟩ := Params.box_facts (Finset.mem_filter.1 hw).1
    have hBpos : (0 : ℝ) < (P.B : ℝ) ^ (0.99 : ℝ) := Real.rpow_pos_of_pos hB0 _
    have hy0 : (0 : ℝ) < ((P.tbar q s w).2 : ℝ) := lt_of_lt_of_le hBpos hyB
    have hy : 0 < (P.tbar q s w).2 := by exact_mod_cast hy0
    have ha0 : 0 ≤ w.1 := by
      have : (0 : ℝ) ≤ (w.1 : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le ha0
    have hmr : (m : ℝ) = (w.1 : ℝ) := by rw [hm, Int.cast_natCast]
    have hmpos : (0 : ℝ) < m := by rw [hmr]; linarith
    have hm0 : m ≠ 0 := by intro h; rw [h] at hmpos; simp at hmpos
    have hsub : ((dyadicPrimes (P.tbar q s w).2).filter fun p : ℕ => (p : ℤ) ∣ w.1) ⊆
        m.primeFactors := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      have hpp := (Weight.mem_primes.1 hp1).1
      rw [hm] at hp2
      exact Nat.mem_primeFactors.2 ⟨hpp, Int.natCast_dvd_natCast.1 hp2, hm0⟩
    have hω := card_primeFactors_mul_log_two_le m
    have hlm : log (m : ℝ) ≤ 3 * log (P.N : ℝ) := by
      refine le_trans (log_le_log hmpos ?_) hlogE
      rw [hmr]; exact hb2
    have hcard : (((dyadicPrimes (P.tbar q s w).2).filter fun p : ℕ => (p : ℤ) ∣ w.1).card : ℝ)
        ≤ 5 * log (P.N : ℝ) := by
      have h1 : (((dyadicPrimes (P.tbar q s w).2).filter fun p : ℕ => (p : ℤ) ∣ w.1).card : ℝ) ≤
          m.primeFactors.card := by exact_mod_cast Finset.card_le_card hsub
      by_contra h
      push Not at h
      have := mul_lt_mul_of_pos_right (lt_of_lt_of_le h h1) (by linarith : (0 : ℝ) < log 2)
      nlinarith [mul_pos hLpos (sub_pos.2 hl2)]
    have h1 := prune_sum_pair_bound (a := w.1) hq0 hy hcard
    refine h1.trans ?_
    calc 2 / (q : ℝ) * (2 * (5 * log (P.N : ℝ)) + 4) / ((P.tbar q s w).2 : ℝ)
        = 2 / (q : ℝ) * (10 * log (P.N : ℝ) + 4) / ((P.tbar q s w).2 : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left
        (mul_nonneg (div_nonneg (by norm_num) hq0.le) (by linarith)) hBpos hyB
  -- numerics: `2 (10 ln N + 4) ≤ B^{0.09}`
  have hkey : 2 * (10 * log (P.N : ℝ) + 4) ≤ (P.B : ℝ) ^ (0.09 : ℝ) := by
    rw [Real.rpow_def_of_pos hB0]
    have h1 : exp (Lambda13 (P.N : ℝ)) ≤ exp (log (P.B : ℝ) * 0.09) :=
      exp_le_exp.2 (by linarith)
    linarith
  have hBpos : (0 : ℝ) < (P.B : ℝ) ^ (0.99 : ℝ) := Real.rpow_pos_of_pos hB0 _
  have hrp : (P.B : ℝ) ^ (-0.9 : ℝ) = (P.B : ℝ) ^ (0.09 : ℝ) / (P.B : ℝ) ^ (0.99 : ℝ) := by
    rw [← Real.rpow_sub hB0]; norm_num
  have hcardB : ((P.Bstar q s).card : ℝ) ≤ (P.Efun q : ℝ) ^ 2 := by
    have h1 : (P.Bstar q s).card ≤ P.Efun q * P.Efun q :=
      (Finset.card_filter_le _ _).trans (Bq_card_le P q (by omega))
    have h2 : ((P.Bstar q s).card : ℝ) ≤ ((P.Efun q * P.Efun q : ℕ) : ℝ) := by exact_mod_cast h1
    calc ((P.Bstar q s).card : ℝ) ≤ ((P.Efun q * P.Efun q : ℕ) : ℝ) := h2
      _ = (P.Efun q : ℝ) ^ 2 := by push_cast; ring
  have hc0 : (0 : ℝ) ≤ 2 / (q : ℝ) * (10 * log (P.N : ℝ) + 4) / (P.B : ℝ) ^ (0.99 : ℝ) := by
    exact div_nonneg (mul_nonneg (div_nonneg (by norm_num) hq0.le) (by linarith)) hBpos.le
  calc ∑ w ∈ P.Bstar q s, ∑ p ∈ dyadicPrimes (P.tbar q s w).2,
        (2 / (q : ℝ) * (if (p : ℤ) ∣ w.1 then 1 / (p : ℝ) else 1 / (p : ℝ) ^ 2))
      ≤ ∑ _w ∈ P.Bstar q s, 2 / (q : ℝ) * (10 * log (P.N : ℝ) + 4) / (P.B : ℝ) ^ (0.99 : ℝ) :=
        Finset.sum_le_sum hperw
    _ = (P.Bstar q s).card * (2 / (q : ℝ) * (10 * log (P.N : ℝ) + 4) / (P.B : ℝ) ^ (0.99 : ℝ)) :=
        by
        simp
    _ ≤ (P.Efun q : ℝ) ^ 2 * (2 / (q : ℝ) * (10 * log (P.N : ℝ) + 4) / (P.B : ℝ) ^ (0.99 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcardB hc0
    _ = (P.Efun q : ℝ) ^ 2 / q * (2 * (10 * log (P.N : ℝ) + 4) / (P.B : ℝ) ^ (0.99 : ℝ)) := by
        ring
    _ ≤ (P.Efun q : ℝ) ^ 2 / q * ((P.B : ℝ) ^ (0.09 : ℝ) / (P.B : ℝ) ^ (0.99 : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hkey hBpos.le) (by positivity)
    _ = (P.Efun q : ℝ) ^ 2 / q * (P.B : ℝ) ^ (-0.9 : ℝ) := by rw [hrp]

/-- Numerics: `E²/q · B^{−0.9} ≤ 10^{−8} · (E²/100 · L_N(1/3,−0.17)/(2q))`. -/
theorem prune_numeric {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hq : q.Prime)
    (_hBq : P.B < q) :
    (P.Efun q : ℝ) ^ 2 / q * (P.B : ℝ) ^ (-0.9 : ℝ) ≤
      1 / 10 ^ 8 * ((P.Efun q : ℝ) ^ 2 / 100 * (L13 P.N (-0.17) / (2 * q))) := by
  obtain ⟨hlogB, -, hB0⟩ := Params.B_log hP hL
  have hlam := hL.lam
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hBr : (P.B : ℝ) ^ (-0.9 : ℝ) ≤ L13 P.N (-0.17) / (2 * 10 ^ 10) := by
    rw [Real.rpow_def_of_pos hB0, le_div_iff₀ (by norm_num)]
    unfold L13
    generalize Lambda13 (P.N : ℝ) = Λ at hlam hlogB ⊢
    have h1 : exp (log (P.B : ℝ) * (-0.9)) ≤ exp (-16.2 * Λ + 18) :=
      exp_le_exp.2 (by linarith)
    have h2 : (2 * 10 ^ 10 : ℝ) ≤ exp (16.03 * Λ - 18) := by
      have hy : (80000 : ℝ) ≤ (16.03 * Λ - 18) / 2 := by linarith
      have hq2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ (16.03 * Λ - 18) / 2 by linarith)
      have hsq := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 80000) hy
      have h3 : (150000 : ℝ) ≤ exp ((16.03 * Λ - 18) / 2) := by nlinarith [hy, hsq, hq2]
      calc (2 * 10 ^ 10 : ℝ) ≤ 150000 * 150000 := by norm_num
        _ ≤ exp ((16.03 * Λ - 18) / 2) * exp ((16.03 * Λ - 18) / 2) :=
          mul_le_mul h3 h3 (by norm_num) (exp_pos _).le
        _ = exp (16.03 * Λ - 18) := by rw [← exp_add]; congr 1; ring
    have e : exp (-0.17 * Λ) = exp (-16.2 * Λ + 18) * exp (16.03 * Λ - 18) := by
      rw [← exp_add]; congr 1; ring
    rw [e]
    calc exp (log (P.B : ℝ) * (-0.9)) * (2 * 10 ^ 10)
        ≤ exp (-16.2 * Λ + 18) * (2 * 10 ^ 10) := mul_le_mul_of_nonneg_right h1 (by norm_num)
      _ ≤ exp (-16.2 * Λ + 18) * exp (16.03 * Λ - 18) :=
        mul_le_mul_of_nonneg_left h2 (exp_pos _).le
  have hE0 : 0 ≤ (P.Efun q : ℝ) ^ 2 / q := by positivity
  calc (P.Efun q : ℝ) ^ 2 / q * (P.B : ℝ) ^ (-0.9 : ℝ)
      ≤ (P.Efun q : ℝ) ^ 2 / q * (L13 P.N (-0.17) / (2 * 10 ^ 10)) :=
        mul_le_mul_of_nonneg_left hBr hE0
    _ = 1 / 10 ^ 8 * ((P.Efun q : ℝ) ^ 2 / 100 * (L13 P.N (-0.17) / (2 * q))) := by
        -- UNCHECKED: `field_simp; ring` closes this identity
        field_simp
        ring

/-- `prune_numeric` for all admissible primes. -/
theorem prune_numeric_ev : EvParams fun P => ∀ q ∈ P.admPrimes,
    (P.Efun q : ℝ) ^ 2 / q * (P.B : ℝ) ^ (-0.9 : ℝ) ≤
      1 / 10 ^ 8 * ((P.Efun q : ℝ) ^ 2 / 100 * (L13 P.N (-0.17) / (2 * q))) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP q hq
  subst hPN
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hq
  obtain ⟨⟨⟨hq1, hq2⟩, hqp⟩, -, -⟩ := hq
  have hqtop : P.Q0 < 2 * q := by omega
  exact prune_numeric hP hL hqp (Params.top_range hP hL hqtop hq2).1

/-- **L4.3 step (first moment)** (PDF p. 33): along each progression of `g₁`,
Lemma 3.5(4)(a),(3) give `E_I[Y_{a,b}] = (1 + O(e^{−27(ln ln N)²}))ν_{a,b}/q₀`, with
`ν_{a,b} ≥ L_N(1/3,−0.17)`; summing over `B*_{q₀}` gives `μ_rat ≥ L_N(1/3,3.82)`. -/
theorem lemma_4_3_step_mu (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    L13 P.N 3.82 ≤ P.μrat q s := by
  have H := (mu_lower_E hC).and mu_numeric_ev
  refine H.mono fun P _ ⟨hlow, hnum⟩ => ?_
  intro q s hs
  exact (hnum q hs.2.1).trans (hlow q s hs)

end IntegerFactorization
