import IntegerFactorization.Sec4.Lemma43.CandDefs

/-!
# Lemma 4.3: the fibre estimates for an arbitrary candidate tuned pair

Proofs of `cand_rho_total` and `cand_bdry` (statements in `CandSpec.lean`): the `B*` chain
`fibre_window_sharp` → `col_upper_sharp` → `rho_total` / `bdry_fibre` run for a candidate
`c = (u, y) ∈ C_{a,b}` in place of `(ū_{a,b}, ȳ_{a,b})`. For a candidate, `(u, y)` is the tuned
pair of `z_{a,b}(g')` for some `g' ∈ I` (Lemma 2.8(4), rational case), and every `z_{a,b}(g)`,
`g ∈ I`, is within relative distance `e^{−29(ln ln N)²}` of `z̄_{a,b}`, so the logarithmic window
condition `|4u(ln y − κ₀) − ln z| ≤ 1` holds on all of `I` and Lemma 3.5(4)(a) applies on every
good column, exactly as for `B*`.
-/

namespace IntegerFactorization

open Real
open Classical

/-- Every `z_{a,b}(g)`, `g ∈ I`, is within relative distance `e^{−29(ln ln N)²}` of `z̄_{a,b}`
(PDF p. 33: `|z − z̄| ≤ E_{q₀} L_G/q₀`, `L_G ≤ (G+1)/M_G` and `z̄ ≥ E_{q₀}G/(4q₀)`). -/
theorem zrat_near {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {g : ℕ × ℕ}
    (hg : g ∈ P.subBlock s) :
    |((zrat q g w : ℚ) : ℝ) - ((P.zbar q s w : ℚ) : ℝ)| ≤
      exp (-29 * P.llN ^ 2) * ((P.zbar q s w : ℚ) : ℝ) := by
  obtain ⟨hqp, -, -, -, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  obtain ⟨ha1, ha2, hb1, hb2⟩ := Params.box_facts hw
  obtain ⟨-, -, -, hzlow, -, -⟩ := zbar_facts hP hL hs hw
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  have hGnat : 0 < P.G := by exact_mod_cast hG0
  have hG1 : (1 : ℝ) ≤ P.G := by exact_mod_cast hGnat
  set d := (P.G + 1) / P.nG with hd
  have hdn : d * P.nG ≤ P.G + 1 := Nat.div_mul_le_self _ _
  have hdr : (d : ℝ) * P.nG ≤ P.G + 1 := by exact_mod_cast hdn
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hnGa : exp (30 * P.llN ^ 2) ≤ (P.nG : ℝ) := Params.nG_ge
  have ht2 : (11025 : ℝ) ≤ P.llN ^ 2 := hL.llN_sq
  have haδ : 8 ≤ exp (30 * P.llN ^ 2) * exp (-29 * P.llN ^ 2) := by
    rw [← exp_add]
    have h := add_one_le_exp (P.llN ^ 2)
    have e : 30 * P.llN ^ 2 + -29 * P.llN ^ 2 = P.llN ^ 2 := by ring
    rw [e]; linarith
  have hδ0 : 0 < exp (-29 * P.llN ^ 2) := exp_pos _
  have hD4 : 4 * (d : ℝ) ≤ P.G * exp (-29 * P.llN ^ 2) := by
    have ha0 := exp_pos (30 * P.llN ^ 2)
    have h1 : 4 * (d : ℝ) * exp (30 * P.llN ^ 2) ≤ 8 * P.G := by
      have := mul_le_mul_of_nonneg_left hnGa hd0
      linarith
    have h2 : 8 * (P.G : ℝ) ≤ P.G * exp (-29 * P.llN ^ 2) * exp (30 * P.llN ^ 2) := by
      have := mul_le_mul_of_nonneg_left haδ (by linarith : (0 : ℝ) ≤ P.G)
      linarith
    exact le_of_mul_le_mul_right (h1.trans h2) ha0
  obtain ⟨hg1, hg2⟩ := Finset.mem_product.1 hg
  have hg1b : P.blockStart s.1 ≤ g.1 ∧ g.1 ≤ P.blockStart s.1 + d := P.blockStart_le_of_mem hg1
  have hg2b : P.blockStart s.2 ≤ g.2 ∧ g.2 ≤ P.blockStart s.2 + d := P.blockStart_le_of_mem hg2
  have hg1r : (P.blockStart s.1 : ℝ) ≤ g.1 ∧ (g.1 : ℝ) ≤ P.blockStart s.1 + d :=
    ⟨by exact_mod_cast hg1b.1, by exact_mod_cast hg1b.2⟩
  have hg2r : (P.blockStart s.2 : ℝ) ≤ g.2 ∧ (g.2 : ℝ) ≤ P.blockStart s.2 + d :=
    ⟨by exact_mod_cast hg2b.1, by exact_mod_cast hg2b.2⟩
  set zb : ℝ := ((P.zbar q s w : ℚ) : ℝ) with hzb
  have ezb : zb = ((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q := by
    rw [hzb]; unfold Params.zbar zrat
    first | (push_cast; done) | (push_cast; ring)
  have ez : ((zrat q g w : ℚ) : ℝ) = ((w.1 : ℝ) * g.2 - (w.2 : ℝ) * g.1) / q := by
    unfold zrat
    first | (push_cast; done) | (push_cast; ring)
  have hq' : (q : ℝ) * (((zrat q g w : ℚ) : ℝ) - zb) =
      (w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) - (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1) := by
    rw [ez, ezb]; field_simp; ring
  have h1 : (w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) ≤ P.Efun q * d :=
    mul_le_mul ha2 (by linarith [hg2r.2]) (by linarith [hg2r.1]) (by linarith)
  have h2 : (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1) ≤ P.Efun q * d :=
    mul_le_mul (by linarith) (by linarith [hg1r.2]) (by linarith [hg1r.1]) (by linarith)
  have h3 : 0 ≤ (w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) :=
    mul_nonneg (by linarith) (by linarith [hg2r.1])
  have h4 : 0 ≤ (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1) :=
    mul_nonneg (by linarith) (by linarith [hg1r.1])
  have h5 : |(q : ℝ) * (((zrat q g w : ℚ) : ℝ) - zb)| ≤ P.Efun q * d := by
    rw [hq', abs_le]; constructor <;> linarith only [h1, h2, h3, h4]
  rw [abs_mul, abs_of_pos hq0] at h5
  have hED : (P.Efun q : ℝ) * d ≤ q * (exp (-29 * P.llN ^ 2) * zb) := by
    have a2 : (P.Efun q : ℝ) * (4 * d) ≤ P.Efun q * (P.G * exp (-29 * P.llN ^ 2)) :=
      mul_le_mul_of_nonneg_left hD4 hEpos.le
    have hz4 : (P.Efun q : ℝ) * P.G ≤ 4 * q * zb := by
      rw [div_le_iff₀ (by positivity)] at hzlow; linarith
    have a3 : (P.Efun q : ℝ) * P.G * exp (-29 * P.llN ^ 2) ≤
        4 * q * zb * exp (-29 * P.llN ^ 2) := mul_le_mul_of_nonneg_right hz4 hδ0.le
    nlinarith only [a2, a3]
  exact le_of_mul_le_mul_left (h5.trans hED) hq0

/-- **Candidate facts** (PDF p. 33, Lemma 2.8(4) rational case at the point `g' ∈ I` whose tuned
pair is the candidate): a candidate `(u, y) ∈ C_{a,b}` is admissible, in the range of
`wt_le_one`, has `4u ≤ 0.16 Υ`, `F_bad(y, u) ⊆ S_bad`, and satisfies the logarithmic window
condition at `z̄_{a,b}` and at every `z_{a,b}(g)`, `g ∈ I` (`zrat_near`). -/
theorem cand_facts {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {u y : ℕ}
    (hc : (u, y) ∈ P.candSet q s w) :
    P.Admissible y u ∧ 2 ^ 100 ≤ y ∧ 10 ≤ u ∧ 4 * (u : ℝ) ≤ 0.16 * Ups P.N ∧
      Fbad P.N y u ⊆ P.Sbad ∧
      |4 * (u : ℝ) * (log y - κ0) - log ((P.zbar q s w : ℚ) : ℝ)| ≤ 3 / 4 ∧
      ∀ g ∈ P.subBlock s, |4 * (u : ℝ) * (log y - κ0) - log ((zrat q g w : ℚ) : ℝ)| ≤ 1 := by
  obtain ⟨g', hg', hgc0⟩ := Finset.mem_image.1 hc
  have hgc : P.tuned (zrat q g' w) P.J = (u, y) := hgc0
  have hadm := hs.2.1
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, -⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hg1, hg2⟩ := Finset.mem_product.1 hg'
  obtain ⟨hGg, hGg'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg1).1
  obtain ⟨hGd, hGd'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg2).1
  have hT : P.TunedGood (zrat q g' w) P.J 0.16 :=
    Params.rat_case hP hL hqtop hq2 hw hGg hGg' hGd hGd'
  have hb := hT.bounds hP hL
  obtain ⟨hu1, hu2, -, -, hy3, hy4, hu4, hlog, hpow⟩ := hT
  simp only [hgc] at hu1 hu2 hy3 hy4 hu4 hlog hpow hb
  have hU := hL.U
  have hAdm : P.Admissible y u := ⟨hy3, hy4, hu1, hu2, by linarith, hpow⟩
  have hFsub : Fbad P.N y u ⊆ P.Sbad := by
    have hpos : 0 < (P.tuned (zrat q g' w) P.J).2 := by
      rw [hgc]; exact lt_of_lt_of_le (by positivity) hb.1
    obtain ⟨ℓ, hℓ, hk2, hkJ, hyg⟩ := Params.tuned_spec hpos
    rw [hgc] at hyg
    exact Params.fbad_subset_Sbad hk2 hkJ hℓ hu2 hyg hAdm
  -- logarithmic distances to `z̄`
  obtain ⟨hqp, -, -, -, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  obtain ⟨-, -, -, hzlow, -, -⟩ := zbar_facts hP hL hs hw
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  set zb : ℝ := ((P.zbar q s w : ℚ) : ℝ) with hzb
  have hzb0 : 0 < zb :=
    lt_of_lt_of_le (div_pos (mul_pos (by linarith) hG0) (by positivity)) hzlow
  have he29 : exp (-29 * P.llN ^ 2) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [hL.llN_sq])
  have hnear : ∀ g ∈ P.subBlock s, |log ((zrat q g w : ℚ) : ℝ) - log zb| ≤ 1 / 8 := by
    intro g hg
    have hn := zrat_near hP hL hs hw hg
    rw [← hzb] at hn
    have hn' := abs_le.1 hn
    have hm : 0 < zb / 2 := by linarith
    have hx : zb / 2 ≤ ((zrat q g w : ℚ) : ℝ) := by
      nlinarith only [hn'.1, he29, hzb0]
    refine (abs_log_sub_le hm hx (by linarith)).trans ?_
    rw [div_le_iff₀ hm]
    nlinarith only [hn, he29, hzb0]
  have hlz : |4 * (u : ℝ) * (log y - κ0) - log zb| ≤ 3 / 4 := by
    have h1 := hnear g' hg'
    have := abs_sub_le (4 * (u : ℝ) * (log y - κ0)) (log ((zrat q g' w : ℚ) : ℝ)) (log zb)
    linarith
  refine ⟨hAdm, hb.1, hb.2, hu4, hFsub, hlz, fun g hg => ?_⟩
  have h1 := hnear g hg
  have := abs_sub_le (4 * (u : ℝ) * (log y - κ0)) (log zb) (log ((zrat q g w : ℚ) : ℝ))
  rw [abs_sub_comm (log zb)] at this
  linarith

/-- **Candidate `ν` lower bound** (PDF p. 33, as `mu_step_nu`): for a candidate `(u, y) ∈
C_{a,b}`, `ν(z̄_{a,b}; y, u) ≥ L_N(1/3, −0.17)` (Lemma 2.8(4) gives `4u ≤ 0.16 Υ` at the point
`g'` realising the candidate; Lemma 3.5(3) at `z̄`, which satisfies the window condition). -/
theorem cand_nu_lower (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bq q, ∀ u y : ℕ, (u, y) ∈ P.candSet q s w →
      L13 P.N (-0.17) ≤ nu ((P.zbar q s w : ℚ) : ℝ) y u := by
  obtain ⟨N₁, h1⟩ := lemma_3_5_3_bounds hC.pnt
  obtain ⟨N₂, h2⟩ := Params.evLargeN
  refine ⟨max N₁ N₂, fun P hP hN q s hs w hw u y hc => ?_⟩
  have hL := h2 P hP (le_trans (le_max_right _ _) hN)
  have hb := h1 P hP (le_trans (le_max_left _ _) hN)
  obtain ⟨hA, -, hu10, h4u, -, hlz, -⟩ := cand_facts hP hL hs hw hc
  obtain ⟨hqp, -, -, -, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  obtain ⟨-, -, -, hzlow, -, -⟩ := zbar_facts hP hL hs hw
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  have hzb0 : 0 < ((P.zbar q s w : ℚ) : ℝ) :=
    lt_of_lt_of_le (div_pos (mul_pos (by linarith) hG0) (by positivity)) hzlow
  have hbb := hb y u hA _ hzb0 (hlz.trans (by norm_num))
  exact (Params.nu_rat_Lbound hP hL hA.1 hA.2.1 (by exact_mod_cast hu10) h4u).trans hbb.2.2.2

/-- `ρ^{c} ≤ 1` (`wt_le_one`). -/
theorem Rc_le_one {q : ℕ} {w : ℤ × ℤ} {u y : ℕ} (hy : 2 ^ 100 ≤ y) (hu : 10 ≤ u)
    (g : ℕ × ℕ) : Rc q w (u, y) g ≤ 1 := by
  unfold Rc
  split_ifs
  · exact ((Rat.cast_le (K := ℝ)).2 (wt_le_one hy hu _)).trans_eq Rat.cast_one
  · exact zero_le_one

/-- The sum of `w̃_{y,u}` over a symmetric window of the progression `z₀ + m t` is the sum of
`ρ^{(u,y)}` along the valid second coordinates `c + q k`, `0 ≤ k ≤ 2R` (as `Yab_window_eq`). -/
theorem Rc_window_eq {q : ℕ} (hqp : q.Prime) {w : ℤ × ℤ} {u y g0 c R m z0 : ℕ}
    (hm : w.1 = (m : ℤ)) (hc : (q : ℤ) ∣ w.1 * c - w.2 * g0)
    (hz : (z0 : ℤ) = Params.zab g0 c q w + m * R) :
    ∑ t ∈ Finset.Icc (-(R : ℤ)) R, (wt y u ((z0 : ℤ) + m * t) : ℝ) =
      ∑ k ∈ Finset.range (2 * R + 1), Rc q w (u, y) (g0, c + q * k) := by
  have hqne : (q : ℤ) ≠ 0 := by exact_mod_cast hqp.ne_zero
  have hY : ∀ k : ℕ, Rc q w (u, y) (g0, c + q * k) =
      (wt y u (Params.zab g0 c q w + m * k) : ℝ) := by
    intro k
    have hc2 : (q : ℤ) ∣ w.1 * ((c + q * k : ℕ) : ℤ) - w.2 * g0 := by
      have e : w.1 * ((c + q * k : ℕ) : ℤ) - w.2 * g0 =
          (w.1 * c - w.2 * g0) + (q : ℤ) * (w.1 * k) := by
        push_cast; ring
      rw [e]; exact dvd_add hc (dvd_mul_right _ _)
    have hzab : Params.zab g0 (c + q * k) q w = Params.zab g0 c q w + m * k := by
      have e : w.1 * ((c + q * k : ℕ) : ℤ) - w.2 * g0 =
          (w.1 * c - w.2 * g0) + (w.1 * k) * q := by
        push_cast; ring
      unfold Params.zab
      rw [e, Int.add_mul_ediv_right _ _ hqne, hm]
    unfold Rc
    rw [if_pos hc2]
    show (wt y u (Params.zab g0 (c + q * k) q w) : ℝ) = _
    rw [hzab]
  have hIcc : Finset.Icc (-(R : ℤ)) R =
      (Finset.range (2 * R + 1)).image (fun k : ℕ => (k : ℤ) - R) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(t + R).toNat, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hIcc, Finset.sum_image (by intro x _ y _ h; simpa using h)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hY k]
  have : (z0 : ℤ) + (m : ℤ) * ((k : ℤ) - R) = Params.zab g0 c q w + m * k := by rw [hz]; ring
  rw [this]

/-- The fibre progression `c + q k` (`0 ≤ k ≤ 2R`) of valid second coordinates for a fixed
`g₀` and `(a, b) ∈ B_{q₀}`, with the size facts of the block it lives in (copy of
`Params.fibre_prog`).
Generalised (2026-11-27, `w ∈ B*` weakened to `w ∈ B_{q₀}`; only the box facts are used) —
deviates from the original statement; can be undone. -/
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

open Classical in
/-- Generic trivial column bound: a function `≤ 1` supported on the valid
`g₁` (`q₀ ∣ a g₁ − b g₀`) sums to at most `2|I^{(s₁)}|/q₀` over `I^{(s₁)}` (copy of
`col_trivial_gen`).
Generalised (2026-11-27, `w ∈ B*` weakened to `w ∈ B_{q₀}` and the unused hypothesis `0 ≤ F`
removed) — deviates from the original statement; can be undone. -/
theorem col_trivial_Bq {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) (g0 : ℕ) (F : ℕ → ℝ)
    (hF1 : ∀ g1, F g1 ≤ 1)
    (hFV : ∀ g1 : ℕ, ¬ (q : ℤ) ∣ w.1 * (g1 : ℤ) - w.2 * (g0 : ℤ) → F g1 = 0) :
    ∑ g1 ∈ P.block s.2, F g1 ≤ 2 * ((P.block s.2).card : ℝ) / q := by
  classical
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hQ3 := Params.Q0_cube_le hP hL
  have hq3 : q * q * q ≤ (P.G + 1) / P.nG :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2) (le_trans (le_of_eq (by ring)) hQ3)
  have hcardD : (P.G + 1) / P.nG ≤ (P.block s.2).card := Params.block_card_ge hs2
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hw1pos : 0 < w.1 := by
    have : (0 : ℝ) < (w.1 : ℝ) := by linarith
    exact_mod_cast this
  have hwq1 : w.1 < (q : ℤ) := by
    have : (w.1 : ℝ) < q := by linarith
    exact_mod_cast this
  have ha : ¬ (q : ℤ) ∣ w.1 := fun h => absurd (Int.le_of_dvd hw1pos h) (not_le.2 hwq1)
  set V := (P.block s.2).filter (fun g1 : ℕ => (q : ℤ) ∣ w.1 * (g1 : ℤ) - w.2 * (g0 : ℤ)) with hV
  have hsumV : ∑ g1 ∈ P.block s.2, F g1 = ∑ g1 ∈ V, F g1 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro g1 hg1 hn
    exact hFV g1 (fun h => hn (Finset.mem_filter.2 ⟨hg1, h⟩))
  have hKq : (q : ℝ) ≤ ((P.block s.2).card : ℝ) := by
    have : q ≤ (P.block s.2).card := by
      have h1 : q ≤ q * q * q := by
        have : 1 ≤ q * q := Nat.one_le_iff_ne_zero.2 (by have := hqp.pos; positivity)
        calc q = q * 1 := by ring
          _ ≤ q * (q * q) := Nat.mul_le_mul_left q this
          _ = q * q * q := by ring
      exact h1.trans (hq3.trans hcardD)
    exact_mod_cast this
  rcases V.eq_empty_or_nonempty with hVe | ⟨x, hx⟩
  · rw [hsumV, hVe, Finset.sum_empty]
    positivity
  · have hVcls : V ⊆ (P.block s.2).filter (fun y => (y : ZMod q) = (x : ZMod q)) := by
      intro y hy
      obtain ⟨hyb, hyd⟩ := Finset.mem_filter.1 hy
      refine Finset.mem_filter.2 ⟨hyb, ?_⟩
      obtain ⟨hxb, hxd⟩ := Finset.mem_filter.1 hx
      haveI := Fact.mk hqp
      have h1 : (q : ℤ) ∣ w.1 * ((y : ℤ) - x) := by
        have e : w.1 * ((y : ℤ) - x) = (w.1 * y - w.2 * g0) - (w.1 * x - w.2 * g0) := by ring
        rw [e]; exact dvd_sub hyd hxd
      have hqz := Nat.prime_iff_prime_int.1 hqp
      rcases hqz.dvd_or_dvd h1 with h | h
      · exact absurd h ha
      · have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 h
        push_cast at h2
        exact sub_eq_zero.1 h2
    have hdiam : ∀ x ∈ P.block s.2, ∀ y ∈ P.block s.2, y ≤ x → x - y ≤ (P.G + 1) / P.nG :=
      fun x hx y hy hxy => Params.block_diam hx hy hxy
    have hVc : V.card ≤ (P.G + 1) / P.nG / q + 1 :=
      (Finset.card_le_card hVcls).trans (Params.card_class_le hqp.pos hdiam _)
    have h1 : ∑ g1 ∈ V, F g1 ≤ (V.card : ℝ) := by
      have := Finset.sum_le_card_nsmul V F 1 (fun g1 _ => hF1 g1)
      simpa using this
    have h2 : (V.card : ℝ) ≤ (((P.G + 1) / P.nG / q : ℕ) : ℝ) + 1 := by exact_mod_cast hVc
    have h3 : (((P.G + 1) / P.nG / q : ℕ) : ℝ) ≤ (((P.G + 1) / P.nG : ℕ) : ℝ) / q :=
      Nat.cast_div_le
    have h4 : (((P.G + 1) / P.nG : ℕ) : ℝ) ≤ ((P.block s.2).card : ℝ) := by exact_mod_cast hcardD
    have h6 : (1 : ℝ) ≤ ((P.block s.2).card : ℝ) / q := by
      rw [le_div_iff₀ hq0]; linarith
    have h7 : (((P.G + 1) / P.nG : ℕ) : ℝ) / q ≤ ((P.block s.2).card : ℝ) / q :=
      div_le_div_of_nonneg_right h4 hq0.le
    rw [hsumV]
    have e : 2 * ((P.block s.2).card : ℝ) / q = 2 * (((P.block s.2).card : ℝ) / q) := by ring
    rw [e]
    linarith

open Classical in
/-- **L4.3 leaf (good `g₀`, sharp)** (PDF p. 33): outside a proportion
`≤ e^{−Λ_{1/3}}` of the block `I^{(s₀)}`, `q₀ ∤ g₀` and `gcd(g₀, a) ≤ B^{1/4}`. The second
condition uses `#{g : gcd(g, a) > T} ≤ ∑_{d ∣ a, d > T} (D/d + 1)` with `1/d ≤ d^{-1/2}T^{-1/2}`,
`∑_{d ∣ a} d^{-1/2} ≤ exp (8 √ω(a))` and `ω(a) ≤ Λ_{1/3}²/256` (from `a ≤ E_q`, `ln Q₀ ≲ Λ_{2/3}`).
Copy of `fibre_good_g0_tiny`. Generalised (2026-11-27, `w ∈ B*` weakened to `w ∈ B_{q₀}` and the
unused `ClassicalInputs` argument removed) — deviates from the original statement; can be
undone. -/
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
/-- **Window centre** (PDF p. 33, from `fibre_window_sharp`, for any `(a, b) ∈ B_{q₀}`): for
the progression `c + q₀ k` (`0 ≤ k ≤ 2R`) of valid second coordinates of the column `g₀`, with
centre `z₀ = z_c + aR`: the centre point is in `I` with `z_{a,b} = z₀ > 0`,
`0 < a ≤ min(E_{q₀}, N)`, `E_{q₀}G/4 ≤ q₀ z₀`, and `X₀ = z₀ − aR` has
`E_{q₀}G/4 ≤ q₀ X₀ ≤ 2aG`. -/
theorem window_centre {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {g0 c R m z0 : ℕ}
    (hg0m : g0 ∈ P.block s.1) (hm : w.1 = (m : ℤ)) (hc : (q : ℤ) ∣ w.1 * c - w.2 * g0)
    (hmem : ∀ k ≤ 2 * R, c + q * k ∈ P.block s.2)
    (hz : (z0 : ℤ) = Params.zab g0 c q w + m * R) :
    (g0, c + q * R) ∈ P.subBlock s ∧ ((zrat q (g0, c + q * R) w : ℚ) : ℝ) = (z0 : ℝ) ∧
      (0 : ℝ) < z0 ∧ 0 < m ∧ m ≤ P.N ∧ (m : ℝ) ≤ P.Efun q ∧
      (P.Efun q : ℝ) * P.G / 4 ≤ q * z0 ∧
      (P.Efun q : ℝ) * P.G / 4 ≤ (q : ℝ) * ((z0 : ℝ) - m * R) ∧
      (q : ℝ) * ((z0 : ℝ) - m * R) ≤ 2 * m * P.G := by
  have hs0 := hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  obtain ⟨hq', hqp, hq1, hq2, hqtop, hBq, hlq1, hlq2, hE1, hE2, hE0, hEq, hEpos,
      hq0⟩ := Params.adm_ctx hP hL hadm
  obtain ⟨-, hqbig, hqD⟩ := Params.skew_numerics hP hL hq'
  have hQ3 := Params.Q0_cube_le hP hL
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw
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
  have hmpos : (0 : ℝ) < m := by linarith
  have hmpos0 : 0 < m := by exact_mod_cast hmpos
  have hmN : m ≤ P.N := by
    have hmq : (m : ℝ) < q := by linarith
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
    linarith
  have hg's : (g0, c + q * R) ∈ P.subBlock s := Finset.mem_product.2 ⟨hg0m, hg1m⟩
  -- real facts
  have hGr : (P.G : ℝ) ≤ c := by exact_mod_cast hGc
  have hGr' : (c : ℝ) ≤ 2 * P.G := by exact_mod_cast hGc'
  have hg0r : (g0 : ℝ) ≤ 2 * P.G := by exact_mod_cast hGg'
  have hg1r : (P.G : ℝ) ≤ (c : ℝ) + q * R := by exact_mod_cast hGd
  have hw1nn : (0 : ℝ) ≤ w.1 := by linarith
  have hw2nn : (0 : ℝ) ≤ w.2 := by linarith
  have p1 : 3 * (P.Efun q : ℝ) / 4 * P.G ≤ (w.1 : ℝ) * ((c : ℝ) + q * R) :=
    mul_le_mul hb1 hg1r hG0.le hw1nn
  have p2 : (w.2 : ℝ) * g0 ≤ (P.Efun q : ℝ) / 4 * (2 * P.G) :=
    mul_le_mul hb4 hg0r (Nat.cast_nonneg _) (by linarith)
  have hzlow : (P.Efun q : ℝ) * P.G / 4 ≤ q * z0 := by linarith
  have hz0pos : (0 : ℝ) < z0 := by
    by_contra hcon
    push_neg at hcon
    nlinarith only [mul_pos hEpos hG0, hzlow, mul_le_mul_of_nonneg_left hcon hq0.le]
  -- `X₀ = z₀ - m R`
  have hX0eq : (q : ℝ) * ((z0 : ℝ) - m * R) = (m : ℝ) * c - (w.2 : ℝ) * g0 := by
    rw [hmr]; linarith
  have p3 : 3 * (P.Efun q : ℝ) / 4 * P.G ≤ (m : ℝ) * c := mul_le_mul hm1 hGr hG0.le hmpos.le
  have hX0low : (P.Efun q : ℝ) * P.G / 4 ≤ (q : ℝ) * ((z0 : ℝ) - m * R) := by
    rw [hX0eq]; linarith
  have hX0up : (q : ℝ) * ((z0 : ℝ) - m * R) ≤ 2 * m * P.G := by
    rw [hX0eq]
    have h1 := mul_le_mul_of_nonneg_left hGr' hmpos.le
    have h2 := mul_nonneg hw2nn (Nat.cast_nonneg (α := ℝ) g0)
    linarith
  exact ⟨hg's, hzR, hz0pos, hmpos0, hmN, hm2, hzlow, hX0low, hX0up⟩

/-- **Window size** (PDF p. 33, from `fibre_window_sharp`): the progression `c + q₀ k`
(`0 ≤ k ≤ 2R`) inside `I^{(s₁)}` covering all but `2q₀` of the block has window `H = 2aR` with
`H/X₀ ∈ [L_N(1/3,−1/5), e^{−29(ln ln N)²}]`, `X₀ = z₀ − aR`
(`|I^{(s₁)}| ≍ (G+1)/M_G`, `M_G ≍ e^{30(ln ln N)²}`). -/
theorem window_size {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {c R m z0 : ℕ}
    (hmem : ∀ k ≤ 2 * R, c + q * k ∈ P.block s.2)
    (hcard : (P.block s.2).card ≤ q * (2 * R + 1) + 2 * q)
    (hmpos : (0 : ℝ) < m) (hm2 : (m : ℝ) ≤ P.Efun q)
    (hX0low : (P.Efun q : ℝ) * P.G / 4 ≤ (q : ℝ) * ((z0 : ℝ) - m * R))
    (hX0up : (q : ℝ) * ((z0 : ℝ) - m * R) ≤ 2 * m * P.G) :
    ((z0 : ℝ) - m * R) * L13 P.N (-1 / 5) ≤ 2 * (m : ℝ) * R ∧
      2 * (m : ℝ) * R ≤ ((z0 : ℝ) - m * R) * exp (-29 * P.llN ^ 2) := by
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  obtain ⟨hq', hqp, hq1, hq2, hqtop, hBq, hlq1, hlq2, hE1, hE2, hE0, hEq, hEpos,
      hq0⟩ := Params.adm_ctx hP hL hadm
  obtain ⟨-, hqbig, hqD⟩ := Params.skew_numerics hP hL hq'
  have hQ3 := Params.Q0_cube_le hP hL
  obtain ⟨hGlo, hGhi, hG0⟩ := Params.G_log hP hL
  have ht105 : (105 : ℝ) ≤ P.llN := hL.loglog
  have hlam2 : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  have hcb : c ∈ P.block s.2 := by simpa using hmem 0 (Nat.zero_le _)
  have hG1 : (1 : ℝ) ≤ P.G := by
    have : 0 < P.G := by exact_mod_cast hG0
    exact_mod_cast this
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
    have h1 := mul_le_mul_of_nonneg_left (show (D : ℝ) + 1 ≤ 2 * D by linarith) hnG0
    linarith
  -- exponentials
  have hnGa : exp (30 * P.llN ^ 2) ≤ (P.nG : ℝ) := Params.nG_ge
  have hnGb : (P.nG : ℝ) ≤ exp (30 * P.llN ^ 2 + 1) := Params.nG_le
  have ht2 : (11025 : ℝ) ≤ P.llN ^ 2 := hL.llN_sq
  have haδ : 8 ≤ exp (30 * P.llN ^ 2) * exp (-29 * P.llN ^ 2) := by
    rw [← exp_add]
    have h := add_one_le_exp (P.llN ^ 2)
    have e : 30 * P.llN ^ 2 + -29 * P.llN ^ 2 = P.llN ^ 2 := by ring
    rw [e]; linarith
  have hδ0 : 0 < exp (-29 * P.llN ^ 2) := exp_pos _
  have hD4 : 4 * (D : ℝ) ≤ P.G * exp (-29 * P.llN ^ 2) := by
    have ha0 := exp_pos (30 * P.llN ^ 2)
    have h1 : 4 * (D : ℝ) * exp (30 * P.llN ^ 2) ≤ 8 * P.G := by
      have := mul_le_mul_of_nonneg_left hnGa hD0
      linarith
    have h2 : 8 * (P.G : ℝ) ≤ P.G * exp (-29 * P.llN ^ 2) * exp (30 * P.llN ^ 2) := by
      have := mul_le_mul_of_nonneg_left haδ hG0.le
      linarith
    exact le_of_mul_le_mul_right (h1.trans h2) ha0
  -- window, upper bound
  have hH_up : 2 * (m : ℝ) * R ≤ ((z0 : ℝ) - m * R) * exp (-29 * P.llN ^ 2) := by
    have a1 : (q : ℝ) * (2 * (m : ℝ) * R) ≤ P.Efun q * D := by
      have b1 : (m : ℝ) * ((q : ℝ) * (2 * R)) ≤ (m : ℝ) * D :=
        mul_le_mul_of_nonneg_left h2Rq hmpos.le
      have b2 : (m : ℝ) * D ≤ P.Efun q * D := mul_le_mul_of_nonneg_right hm2 hD0
      linarith
    have a2 : (P.Efun q : ℝ) * (4 * D) ≤ P.Efun q * (P.G * exp (-29 * P.llN ^ 2)) :=
      mul_le_mul_of_nonneg_left hD4 hEpos.le
    have a3 : (P.Efun q : ℝ) * P.G / 4 * exp (-29 * P.llN ^ 2) ≤
        ((q : ℝ) * ((z0 : ℝ) - m * R)) * exp (-29 * P.llN ^ 2) :=
      mul_le_mul_of_nonneg_right hX0low hδ0.le
    have a4 : (q : ℝ) * (2 * (m : ℝ) * R) ≤
        (q : ℝ) * (((z0 : ℝ) - m * R) * exp (-29 * P.llN ^ 2)) := by linarith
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
    linarith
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
    linarith
  have hH_low : ((z0 : ℝ) - m * R) * L13 P.N (-1 / 5) ≤ 2 * (m : ℝ) * R := by
    rw [hL13]
    have b1 : (m : ℝ) * D ≤ 2 * ((m : ℝ) * (q * (2 * R))) := by
      have := mul_le_mul_of_nonneg_left hD2R hmpos.le
      linarith
    have b2 : (q : ℝ) * (((z0 : ℝ) - m * R) * exp (-(Lambda13 (P.N : ℝ) / 5))) ≤
        2 * m * P.G * exp (-(Lambda13 (P.N : ℝ) / 5)) := by
      have := mul_le_mul_of_nonneg_right hX0up hL0
      linarith
    have b3 : (m : ℝ) * (4 * P.G * exp (-(Lambda13 (P.N : ℝ) / 5))) ≤ (m : ℝ) * D :=
      mul_le_mul_of_nonneg_left h4GL hmpos.le
    have b4 : (q : ℝ) * (((z0 : ℝ) - m * R) * exp (-(Lambda13 (P.N : ℝ) / 5))) ≤
        (q : ℝ) * (2 * (m : ℝ) * R) := by linarith
    exact le_of_mul_le_mul_left b4 hq0
  exact ⟨hH_low, hH_up⟩

open Classical in
/-- **Candidate window average** (PDF p. 33; the argument of `fibre_window_sharp` for a candidate
`(u, y) ∈ C_{a,b}` in place of `(ū_{a,b}, ȳ_{a,b})`): for good `g₀` and the progression
`c + q₀ k` (`0 ≤ k ≤ 2R`) of valid second coordinates, Lemma 3.5(4)(a) applies at the centre
`z₀ = z_c + aR` (the window condition `|4u(ln y − κ₀) − ln z₀| ≤ 1` from `cand_facts`;
`f ∤ a` for `f ∈ F_bad(y, u) ⊆ S_bad`), and L3.5(3) continuity moves `ν(z₀)` to `ν(z̄)`. -/
theorem cand_window (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bq q, Int.gcd w.1 w.2 = 1 → (∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w.1) →
    ∀ ub yb : ℕ, (ub, yb) ∈ P.candSet q s w → ∀ g0 ∈ P.block s.1, ¬ q ∣ g0 →
      ((Int.gcd (g0 : ℤ) w.1 : ℕ) : ℝ) ≤ (P.B : ℝ) ^ ((1 : ℝ) / 4) →
      ∀ c R m z0 : ℕ, w.1 = (m : ℤ) → (q : ℤ) ∣ w.1 * c - w.2 * g0 →
      (∀ k ≤ 2 * R, c + q * k ∈ P.block s.2) →
      (z0 : ℤ) = Params.zab g0 c q w + m * R →
      (P.block s.2).card ≤ q * (2 * R + 1) + 2 * q →
      |∑ t ∈ Finset.Icc (-(R : ℤ)) R, (wt yb ub ((z0 : ℤ) + m * t) : ℝ) -
        (2 * (R : ℝ) + 1) * nu ((P.zbar q s w : ℚ) : ℝ) yb ub| ≤
        4 * exp (-27 * P.llN ^ 2) * ((2 * (R : ℝ) + 1) * nu ((P.zbar q s w : ℚ) : ℝ) yb ub) := by
  classical
  obtain ⟨N₁, h1⟩ := lemma_3_5_4a hC
  obtain ⟨N₂, h2⟩ := lemma_3_5_3_continuity_nu hC.pnt
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ (max N₂ N₃), fun P hP hN q s hs w hw hwgcd hwS ub yb hcd g0 hg0m hg0q hg0gcd c R m
    z0 hm hc hmem hz hcard => ?_⟩
  have hN1 : N₁ ≤ P.N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ P.N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN3 : N₃ ≤ P.N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hL := h3 P hP hN3
  have h4a := h1 P hP hN1
  have hcont := h2 P hP hN2
  obtain ⟨hg's, hzR, hz0pos, hmpos0, hmN, hm2, hzlow, hX0low, hX0up⟩ :=
    window_centre hP hL hs hw hg0m hm hc hmem hz
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hmpos0
  obtain ⟨hH_low, hH_up⟩ := window_size hP hL hs hmem hcard hmpos hm2 hX0low hX0up
  have hs0 := hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  obtain ⟨hq', hqp, hq1, hq2, hqtop, hBq, hlq1, hlq2, hE1, hE2, hE0, hEq, hEpos,
      hq0⟩ := Params.adm_ctx hP hL hadm
  obtain ⟨hGlo, hGhi, hG0⟩ := Params.G_log hP hL
  obtain ⟨hB1, hB2, hB0⟩ := Params.B_log hP hL
  obtain ⟨-, -, hQhi⟩ := Params.Q0_facts hP hL
  obtain ⟨hm23, e2, e1, hmU⟩ := Params.m_facts hP hL
  have hU := hL.U
  have hlam := hL.lam
  have ht105 : (105 : ℝ) ≤ P.llN := hL.loglog
  have hlam2 : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  obtain ⟨k, hk⟩ := hc
  have hzab : Params.zab g0 c q w = k := by
    unfold Params.zab
    rw [hk]
    exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hqp.ne_zero)
  have hz' : (z0 : ℤ) = k + m * R := by rw [hz, hzab]
  obtain ⟨hAdm, -, -, -, hFsub, -, hlogall⟩ := cand_facts hP hL hs0 hw hcd
  have hy3 : (P.B : ℝ) ^ (0.99 : ℝ) ≤ yb := hAdm.1
  have hy4 : yb ≤ P.Q0 := hAdm.2.1
  have hyb0 : (0 : ℝ) < yb := lt_of_lt_of_le (Real.rpow_pos_of_pos hB0 _) hy3
  have hybpos : 0 < yb := by exact_mod_cast hyb0
  have hκ : 0 ≤ κ0 := by
    unfold κ0; exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hlog' : |4 * (ub : ℝ) * (Real.log yb - κ0) - Real.log (z0 : ℝ)| ≤ 1 := by
    have h := hlogall _ hg's
    rwa [hzR] at h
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
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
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
      linarith
    have hlq : Real.log q ≤ Real.log (P.Q0 : ℝ) := hlq2
    have hukap : 0 ≤ (ub : ℝ) * κ0 := mul_nonneg (Nat.cast_nonneg _) hκ
    have hΛ23 : 10 ^ 6 * Lambda13 (P.N : ℝ) ≤ Lambda23 (P.N : ℝ) := by
      rw [e2]; exact mul_le_mul_of_nonneg_right hU (by linarith)
    obtain ⟨hl1, hl2⟩ := abs_le.1 hlog'
    linarith
  -- the hypotheses of Lemma 3.5(4)(a)
  have hAP : AP4Hyp P yb ub z0 m :=
    ⟨hAdm, omega_le_two_log hmpos0 hmN, hgcd, le_trans hlog' (by norm_num)⟩
  have hF : ∀ f ∈ Fbad P.N yb ub, ¬ f ∣ m := by
    intro f hf hfm
    exact hwS f (hFsub hf) (by rw [hm]; exact Int.natCast_dvd_natCast.2 hfm)
  have key : ((z0 : ℝ) - (m : ℝ) * (R : ℝ)) * L13 P.N (-1 / 5) ≤ 2 * (m : ℝ) * R →
      2 * (m : ℝ) * R ≤ ((z0 : ℝ) - (m : ℝ) * (R : ℝ)) * exp (-29 * P.llN ^ 2) →
      |avgW yb ub z0 m R - nu (z0 : ℝ) yb ub| ≤ exp (-27 * P.llN ^ 2) * nu (z0 : ℝ) yb ub :=
    h4a yb ub z0 R m hAP hQAP hF
  have hkey := key hH_low hH_up
  -- continuity of `ν` (at `z̄`, via `zrat_near`)
  obtain ⟨-, -, -, hzlowb, -, -⟩ := zbar_facts hP hL hs0 hw
  have hzb0 : 0 < ((P.zbar q s w : ℚ) : ℝ) :=
    lt_of_lt_of_le (div_pos (mul_pos hEpos hG0) (by positivity)) hzlowb
  have hn := zrat_near hP hL hs0 hw hg's
  rw [hzR] at hn
  obtain ⟨-, -, -, -, -, hlz, -⟩ := cand_facts hP hL hs0 hw hcd
  have hcn := hcont yb ub hAdm _ hzb0 (le_trans hlz (by norm_num)) (z0 : ℝ) hn
  -- numerics
  have e28 : exp (-28 * P.llN ^ 2) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [hL.llN_sq])
  have he28le : exp (-28 * P.llN ^ 2) ≤ exp (-27 * P.llN ^ 2) :=
    exp_le_exp.2 (by linarith only [hL.llN_sq])
  have he27nn : 0 ≤ exp (-27 * P.llN ^ 2) := (exp_pos _).le
  have hν0 : 0 ≤ nu (z0 : ℝ) yb ub := nu_nonneg43 _ _ _
  have hνb : 0 ≤ nu ((P.zbar q s w : ℚ) : ℝ) yb ub := nu_nonneg43 _ _ _
  obtain ⟨hk1, hk2⟩ := abs_le.1 hkey
  obtain ⟨hc1, hc2⟩ := abs_le.1 hcn
  have f2 := mul_le_mul_of_nonneg_right e28 hνb
  have hν0le : nu (z0 : ℝ) yb ub ≤ 2 * nu ((P.zbar q s w : ℚ) : ℝ) yb ub := by
    linarith only [hc2, f2, hνb]
  have g1 := mul_le_mul_of_nonneg_left hν0le he27nn
  have g2 := mul_le_mul_of_nonneg_right he28le hνb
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

open Classical in
/-- **Column split** (from `col_upper_sharp`): a function `F ≤ 1` supported on the valid `g₁`
(`q₀ ∣ a g₁ − b g₀`) sums over `I^{(s₁)}` to at most its sum along the progression `c + q₀ k`
(`0 ≤ k ≤ 2R`) plus `3`, when the progression covers all but `2q₀` of the block (the valid `g₁`
form one residue class mod `q₀`). -/
theorem col_split {P : Params} {q : ℕ} (hqp : q.Prime) {s : ℕ × ℕ} {w : ℤ × ℤ}
    (ha : ¬ (q : ℤ) ∣ w.1) {g0 c R : ℕ} (hc : (q : ℤ) ∣ w.1 * c - w.2 * g0)
    (hmem : ∀ k ≤ 2 * R, c + q * k ∈ P.block s.2)
    (hcardD : (P.G + 1) / P.nG ≤ (P.block s.2).card)
    (hcardle : (P.block s.2).card ≤ q * (2 * R + 1) + 2 * q) (F : ℕ → ℝ)
    (hF1 : ∀ g1, F g1 ≤ 1)
    (hFV : ∀ g1 : ℕ, ¬ (q : ℤ) ∣ w.1 * (g1 : ℤ) - w.2 * (g0 : ℤ) → F g1 = 0) :
    ∑ g1 ∈ P.block s.2, F g1 ≤ ∑ k ∈ Finset.range (2 * R + 1), F (c + q * k) + 3 := by
  -- the valid second coordinates
  set V := (P.block s.2).filter (fun g1 : ℕ => (q : ℤ) ∣ w.1 * (g1 : ℤ) - w.2 * (g0 : ℤ)) with hV
  have hsumV : ∑ g1 ∈ P.block s.2, F g1 = ∑ g1 ∈ V, F g1 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro g1 hg1 hn
    exact hFV g1 (fun h => hn (Finset.mem_filter.2 ⟨hg1, h⟩))
  set W := (Finset.range (2 * R + 1)).image (fun k => c + q * k) with hW
  have hinj : Set.InjOn (fun k => c + q * k) (Finset.range (2 * R + 1) : Set ℕ) := by
    intro x _ y _ h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_left hqp.pos (by omega)
  have hWcard : W.card = 2 * R + 1 := by
    rw [hW, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hWV : W ⊆ V := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_filter.2 ⟨hmem k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), ?_⟩
    have e : w.1 * ((c + q * k : ℕ) : ℤ) - w.2 * g0 =
        (w.1 * c - w.2 * g0) + (q : ℤ) * (w.1 * k) := by push_cast; ring
    rw [e]
    exact dvd_add hc (dvd_mul_right _ _)
  have hSigW : ∑ g1 ∈ W, F g1 =
      ∑ k ∈ Finset.range (2 * R + 1), F (c + q * k) :=
    Finset.sum_image hinj
  have hVcls : V ⊆ (P.block s.2).filter (fun x => (x : ZMod q) = (c : ZMod q)) := by
    intro x hx
    obtain ⟨hxb, hxd⟩ := Finset.mem_filter.1 hx
    refine Finset.mem_filter.2 ⟨hxb, ?_⟩
    haveI := Fact.mk hqp
    have h1 : (q : ℤ) ∣ w.1 * ((x : ℤ) - c) := by
      have e : w.1 * ((x : ℤ) - c) = (w.1 * x - w.2 * g0) - (w.1 * c - w.2 * g0) := by ring
      rw [e]; exact dvd_sub hxd hc
    have hqz := Nat.prime_iff_prime_int.1 hqp
    rcases hqz.dvd_or_dvd h1 with h | h
    · exact absurd h ha
    · have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 h
      push_cast at h2
      exact sub_eq_zero.1 h2
  have hdiam : ∀ x ∈ P.block s.2, ∀ y ∈ P.block s.2, y ≤ x → x - y ≤ (P.G + 1) / P.nG :=
    fun x hx y hy hxy => Params.block_diam hx hy hxy
  have hVc : V.card ≤ (P.G + 1) / P.nG / q + 1 :=
    (Finset.card_le_card hVcls).trans (Params.card_class_le hqp.pos hdiam _)
  have hDq : (P.G + 1) / P.nG / q ≤ 2 * R + 3 := by
    refine Nat.div_le_of_le_mul ?_
    have := hcardD.trans hcardle
    nlinarith
  have hsd : (V \ W).card ≤ 3 := by
    have := Finset.card_sdiff_add_card_eq_card hWV
    omega
  have hsdY : ∑ g1 ∈ V \ W, F g1 ≤ 3 := by
    calc ∑ g1 ∈ V \ W, F g1 ≤ ((V \ W).card : ℝ) := by
          have := Finset.sum_le_card_nsmul (V \ W) F 1
            (fun g1 _ => hF1 g1)
          simpa using this
      _ ≤ 3 := by exact_mod_cast hsd
  have hsplit : ∑ g1 ∈ V, F g1 =
      ∑ g1 ∈ V \ W, F g1 + ∑ g1 ∈ W, F g1 :=
    (Finset.sum_sdiff hWV).symm
  rw [hsumV, hsplit, hSigW]
  linarith

/-- **Column numerics** (from `col_upper_sharp`): `q₀` is huge, so for `K ≥ q₀³` and
`ν ≥ L_N(1/3,−0.17)`: `2q₀ ≤ e^{−27(ln ln N)²} K` and `3q₀ ≤ e^{−27(ln ln N)²} K ν`. -/
theorem col_numerics {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {K ν : ℝ} (hKq3 : (q : ℝ) * q * q ≤ K)
    (hνlow : L13 P.N (-0.17) ≤ ν) :
    2 * (q : ℝ) ≤ exp (-27 * P.llN ^ 2) * K ∧
      3 * (q : ℝ) ≤ exp (-27 * P.llN ^ 2) * (K * ν) := by
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have hν0 : 0 ≤ ν := le_trans (by unfold L13; positivity) hνlow
  obtain ⟨hBl1, -, hB0'⟩ := Params.B_log hP hL
  have hlam2' : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  obtain ⟨hqB, hq2e⟩ := Params.q_ge_exp hP hL hBq
  have hεq2 : 2 ≤ ε * ((q : ℝ) * q) := by
    have h1 : ε * exp (36 * Lambda13 (P.N : ℝ) - 40) ≤ ε * ((q : ℝ) * q) :=
      mul_le_mul_of_nonneg_left hq2e hε0.le
    have h2 : exp 1 ≤ exp (-27 * P.llN ^ 2 + (36 * Lambda13 (P.N : ℝ) - 40)) :=
      exp_le_exp.2 (by nlinarith only [sq_nonneg P.llN, hlam2', hL.llN_ge, sq_nonneg P.llN,
                         hL.llN_ge, hL.lam, hL.lamloglog])
    rw [exp_add] at h2
    have h3 := add_one_le_exp (1 : ℝ)
    rw [← hε] at h2
    linarith
  have hqε : 2 * (q : ℝ) ≤ ε * K := by
    have h1 := mul_le_mul_of_nonneg_left hKq3 hε0.le
    have h2 := mul_le_mul_of_nonneg_right hεq2 hq0.le
    linarith
  have hνq2 : 3 ≤ ε * ((q : ℝ) * q * ν) := by
    have h8 := mul_le_mul hq2e hνlow (by unfold L13; positivity) (by positivity)
    have h9 : 3 ≤ ε * (exp (36 * Lambda13 (P.N : ℝ) - 40) * L13 P.N (-0.17)) := by
      unfold L13
      rw [← exp_add]
      have h1 : exp 2 ≤ exp (-27 * P.llN ^ 2 + (36 * Lambda13 (P.N : ℝ) - 40 +
          -0.17 * Lambda13 (P.N : ℝ))) :=
        exp_le_exp.2 (by nlinarith only [sq_nonneg P.llN, hlam2', hL.llN_ge, hL.lam,
                           sq_nonneg P.llN, hL.llN_ge, hL.lam, hL.lamloglog])
      rw [exp_add, ← hε] at h1
      have h2 := add_one_le_exp (2 : ℝ)
      linarith
    have := mul_le_mul_of_nonneg_left h8 hε0.le
    linarith
  have h3q : 3 * (q : ℝ) ≤ ε * (K * ν) := by
    have h1 := mul_le_mul_of_nonneg_right hνq2 hq0.le
    have h2 := mul_le_mul_of_nonneg_left hKq3 (mul_nonneg hε0.le hν0)
    nlinarith only [h1, h2]
  exact ⟨hqε, h3q⟩

open Classical in
/-- **Candidate column upper bound** (the argument of `col_upper_sharp` for a candidate
`(u, y) ∈ C_{a,b}`): on a good column `g₀`, `∑_{g₁} ρ^{(u,y)}(g₀, g₁) ≤
(1 + 7e^{−27(ln ln N)²}) |I^{(s₁)}| ν(z̄; y, u)/q₀` (`cand_window` on the window, at most three
leftover valid points, each `≤ 1`, absorbed using `ν ≥ L_N(1/3, −0.17)`). -/
theorem cand_col_upper (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bq q, Int.gcd w.1 w.2 = 1 → (∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w.1) →
    ∀ ub yb : ℕ, (ub, yb) ∈ P.candSet q s w → ∀ g0 ∈ P.block s.1, ¬ q ∣ g0 →
      ((Int.gcd (g0 : ℤ) w.1 : ℕ) : ℝ) ≤ (P.B : ℝ) ^ ((1 : ℝ) / 4) →
      ∑ g1 ∈ P.block s.2, Rc q w (ub, yb) (g0, g1) ≤
        (1 + 7 * exp (-27 * P.llN ^ 2)) * ((P.block s.2).card : ℝ) *
          (nu ((P.zbar q s w : ℚ) : ℝ) yb ub / q) := by
  classical
  obtain ⟨N₂, h2⟩ := cand_window hC
  obtain ⟨N₄, h4⟩ := cand_nu_lower hC
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₂ (max N₄ N₃), fun P hP hN q s hs w hw hwgcd hwS ub yb hcd g0 hg0m hg0q
    hg0gcd => ?_⟩
  have hL := h3 P hP (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hs0 := hs
  obtain ⟨-, hy100, hu10, -⟩ := cand_facts hP hL hs0 hw hcd
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  obtain ⟨hq', hqp, hq1, hq2, hqtop, hBq, -, -, -, -, hE0, hEq, hEpos,
      hq0⟩ := Params.adm_ctx hP hL hadm
  obtain ⟨hq3, hcardD, ha, hb, c, R, m, hm, hc, hmem, hcardle, hz⟩ :=
      Params.fibre_prog_Bq hP hL hs0 hw hg0m
  have hcb : c ∈ P.block s.2 := by simpa using hmem 0 (Nat.zero_le _)
  have hwin := h2 P hP (le_trans (le_max_left _ _) hN) q s hs0 w hw
    hwgcd hwS ub yb hcd g0 hg0m hg0q hg0gcd c R m _ hm hc hmem hz hcardle
  have hweq := Rc_window_eq (u := ub) (y := yb) hqp hm hc hz
  have hνlow := h4 P hP (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)) q s hs0 w hw
    ub yb hcd
  set ν := nu ((P.zbar q s w : ℚ) : ℝ) yb ub with hν
  have hν0 : 0 ≤ ν := nu_nonneg43 _ _ _
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have hε1 : ε ≤ 1 / 100000 := by
    have ht : (11025 : ℝ) ≤ P.llN ^ 2 := hL.llN_sq
    exact exp_le_inv_1e5 (by linarith only [hL.llN_sq])
  set K : ℝ := ((P.block s.2).card : ℝ) with hK
  have hKq3 : (q : ℝ) * q * q ≤ K := by rw [hK]; exact_mod_cast (hq3.trans hcardD)
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  -- window size
  have hq2R : q * (2 * R) ≤ (P.G + 1) / P.nG := by
    have := Params.block_diam (hmem (2 * R) le_rfl) hcb (by omega)
    simpa using this
  have hqRr : (q : ℝ) * (2 * R + 1) ≤ K + q := by
    have h1 : q * (2 * R) ≤ (P.block s.2).card := hq2R.trans hcardD
    have h2 : (q : ℝ) * (2 * R) ≤ K := by rw [hK]; exact_mod_cast h1
    linarith
  obtain ⟨hqε, h3q⟩ := col_numerics hP hL hs0 hKq3 hνlow
  have hSV0 := col_split hqp ha hc hmem hcardD hcardle (fun g1 => Rc q w (ub, yb) (g0, g1))
    (fun g1 => Rc_le_one hy100 hu10 (g0, g1))
    (fun g1 hn => by unfold Rc; rw [if_neg hn])
  -- assembling
  obtain ⟨hw1, hw2⟩ := abs_le.1 hwin
  set T := ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
    (wt yb ub ((((Params.zab g0 c q w + (m : ℤ) * R).toNat : ℕ) : ℤ) + m * t) : ℝ) with hT
  have hTle : T ≤ (1 + 4 * ε) * ((2 * (R : ℝ) + 1) * ν) := by nlinarith only [hw1, hw2]
  have hSV : ∑ g1 ∈ P.block s.2, Rc q w (ub, yb) (g0, g1) ≤ T + 3 := by
    linarith [hSV0, hweq, hT]
  have hqT : (q : ℝ) * T ≤ (1 + 4 * ε) * ν * (K + q) := by
    have h1 := mul_le_mul_of_nonneg_left hTle hq0.le
    have h2 : (q : ℝ) * ((1 + 4 * ε) * ((2 * (R : ℝ) + 1) * ν)) =
        (1 + 4 * ε) * ν * ((q : ℝ) * (2 * R + 1)) := by ring
    have h3 : (1 + 4 * ε) * ν * ((q : ℝ) * (2 * R + 1)) ≤ (1 + 4 * ε) * ν * (K + q) :=
      mul_le_mul_of_nonneg_left hqRr (by positivity)
    linarith
  rw [mul_div_assoc', le_div_iff₀ hq0]
  have hε2 : 1 + 4 * ε ≤ 2 := by linarith
  have hA : (1 + 4 * ε) * ν ≤ 2 * ν := mul_le_mul_of_nonneg_right hε2 hν0
  have hA' := mul_le_mul_of_nonneg_right hA hq0.le
  have hB := mul_le_mul_of_nonneg_left hqε hν0
  nlinarith [mul_le_mul_of_nonneg_right hSV hq0.le]

open Classical in
/-- **Candidate total mass, sharp form** (the argument of `rho_total` for a candidate):
`∑_{g ∈ I} ρ^{(u,y)}(g) ≤ (1 + 8e^{−27(ln ln N)²}) |I| ν(z̄; y, u)/q₀` (`cand_col_upper` on the
good `g₀`, `col_trivial_Bq` on the `≤ e^{−Λ}|I^{(s₀)}|` bad ones, `ν ≥ L_N(1/3, −0.17)`). -/
theorem cand_rho_total_sharp (hC : ClassicalInputs) : EvParams fun P => ∀ q s,
    P.LocalSetting q s →
    ∀ w ∈ P.Bq q, Int.gcd w.1 w.2 = 1 → (∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w.1) →
    ∀ u y : ℕ, (u, y) ∈ P.candSet q s w →
      ∑ g ∈ P.subBlock s, Rc q w (u, y) g ≤
        (1 + 8 * exp (-27 * P.llN ^ 2)) * (P.subBlock s).card *
          (nu ((P.zbar q s w : ℚ) : ℝ) y u / q) := by
  classical
  have H := (((good_g0_Bq.and (cand_col_upper hC)).and (cand_nu_lower hC)).and
    Params.evLargeN)
  refine H.mono fun P hP hH => ?_
  obtain ⟨⟨⟨hgood, hcol⟩, hnu⟩, hL⟩ := hH
  intro q s hs w hw hwgcd hwS u y hcd
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  obtain ⟨-, hy100, hu10, -⟩ := cand_facts hP hL hs hw hcd
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  obtain ⟨A', hA'sub, hA'card, hA'good⟩ := hgood q s hs w hw
  set A := P.block s.1 with hA
  set B1 := P.block s.2 with hB1
  set ν := nu ((P.zbar q s w : ℚ) : ℝ) y u with hν
  have hν0 : 0 ≤ ν := nu_nonneg43 _ _ _
  have hνlow : L13 P.N (-0.17) ≤ ν := hnu q s hs w hw u y hcd
  set K : ℝ := (B1.card : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have hsum : ∑ g ∈ P.subBlock s, Rc q w (u, y) g =
      ∑ g0 ∈ A, ∑ g1 ∈ B1, Rc q w (u, y) (g0, g1) := by
    unfold Params.subBlock; rw [Finset.sum_product]
  have hper : ∀ g0 ∈ A, ∑ g1 ∈ B1, Rc q w (u, y) (g0, g1) ≤
      (1 + 7 * ε) * K * (ν / q) + (if g0 ∈ A' then 0 else 2 * K / q) := by
    intro g0 hg0A
    by_cases h : g0 ∈ A'
    · rw [if_pos h, add_zero]
      obtain ⟨hq', hgcd⟩ := hA'good g0 h
      exact hcol q s hs w hw hwgcd hwS u y hcd g0 hg0A hq' hgcd
    · rw [if_neg h]
      have h1 := col_trivial_Bq hP hL hs hw g0 (fun g1 => Rc q w (u, y) (g0, g1))
        (fun g1 => Rc_le_one hy100 hu10 _)
        (fun g1 hn => by unfold Rc; rw [if_neg hn])
      have h2 : 0 ≤ (1 + 7 * ε) * K * (ν / q) := by positivity
      linarith
  rw [hsum]
  refine (Finset.sum_le_sum hper).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hite : ∑ g0 ∈ A, (if g0 ∈ A' then 0 else 2 * K / q) =
      ((A \ A').card : ℝ) * (2 * K / q) := by
    rw [← Finset.sum_sdiff hA'sub,
      Finset.sum_eq_zero (s := A') (fun x hx => if_pos hx), add_zero,
      Finset.sum_congr rfl (fun x hx => if_neg (Finset.mem_sdiff.1 hx).2),
      Finset.sum_const, nsmul_eq_mul]
  rw [hite]
  have hBd : ((A \ A').card : ℝ) ≤ exp (-Lambda13 (P.N : ℝ)) * (A.card : ℝ) := by
    have h1 := Finset.card_sdiff_add_card_eq_card hA'sub
    have h2 : ((A \ A').card : ℝ) + A'.card = A.card := by exact_mod_cast h1
    nlinarith
  have h2e : 2 * exp (-Lambda13 (P.N : ℝ)) ≤ ε * ν := by
    have h1 := e_ge_2
    have h2 : exp 1 * exp (-Lambda13 (P.N : ℝ)) ≤ ε * L13 P.N (-0.17) := by
      unfold L13
      rw [hε, ← exp_add, ← exp_add]
      exact exp_le_exp.2 (by nlinarith only [hL.lamll, hL.llN_ge, sq_nonneg P.llN,
                               hL.llN_ge, hL.lam, hL.lamloglog])
    have h3 := mul_le_mul_of_nonneg_right h1 (exp_pos (-Lambda13 (P.N : ℝ))).le
    have h4 := mul_le_mul_of_nonneg_left hνlow hε0.le
    linarith
  have hI : ((P.subBlock s).card : ℝ) = A.card * K := by
    unfold Params.subBlock; rw [Finset.card_product, Nat.cast_mul]
  rw [hI]
  have hAq : 0 ≤ (A.card : ℝ) * (K / q) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hK0 hq0.le)
  have t2 : ((A \ A').card : ℝ) * (2 * K / q) ≤ (ε * ν) * ((A.card : ℝ) * (K / q)) := by
    calc ((A \ A').card : ℝ) * (2 * K / q) ≤
          (exp (-Lambda13 (P.N : ℝ)) * (A.card : ℝ)) * (2 * K / q) :=
          mul_le_mul_of_nonneg_right hBd (by positivity)
      _ = (2 * exp (-Lambda13 (P.N : ℝ))) * ((A.card : ℝ) * (K / q)) := by ring
      _ ≤ (ε * ν) * ((A.card : ℝ) * (K / q)) := mul_le_mul_of_nonneg_right h2e hAq
  have e3 : (1 + 8 * ε) * ((A.card : ℝ) * K) * (ν / q) =
      (A.card : ℝ) * ((1 + 7 * ε) * K * (ν / q)) + (ε * ν) * ((A.card : ℝ) * (K / q)) := by ring
  rw [e3]
  linarith

open Classical in
/-- **Candidate boundary strip, sharp form** (the argument of `bdry_fibre` for a candidate):
`∑_{g ∈ I_bdry} ρ^{(u,y)}(g) ≤ 3 L_N(1/3,−0.19) |I| ν(z̄; y, u)/q₀`. The strip has a proportion
`≤ 2.01 L_N(1/3,−0.19)` of the columns (`strip_card_le`); good columns by `cand_col_upper`, the
bad ones (a proportion `≤ e^{−Λ}`) by `col_trivial_Bq`, and `ν ≥ L_N(1/3,−0.17)`. -/
theorem cand_bdry_sharp (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bq q, Int.gcd w.1 w.2 = 1 → (∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w.1) →
    ∀ u y : ℕ, (u, y) ∈ P.candSet q s w →
      ∑ g ∈ P.Ibdry q s, Rc q w (u, y) g ≤
        3 * L13 P.N (-0.19) * (P.subBlock s).card * (nu ((P.zbar q s w : ℚ) : ℝ) y u / q) := by
  classical
  have H := (((good_g0_Bq.and (cand_col_upper hC)).and (cand_nu_lower hC)).and
    Params.evLargeN)
  refine H.mono fun P hP hH => ?_
  obtain ⟨⟨⟨hgood, hcol⟩, hnu⟩, hL⟩ := hH
  intro q s hs w hw hwgcd hwS u y hcd
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  obtain ⟨-, hy100, hu10, -⟩ := cand_facts hP hL hs hw hcd
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  obtain ⟨A', hA'sub, hA'card, hA'good⟩ := hgood q s hs w hw
  have hstripR := strip_card_le hP hL hs
  set A := P.block s.1 with hA
  set B1 := P.block s.2 with hB1
  set ν := nu ((P.zbar q s w : ℚ) : ℝ) y u with hν
  have hν0 : 0 ≤ ν := nu_nonneg43 _ _ _
  have hνlow : L13 P.N (-0.17) ≤ ν := hnu q s hs w hw u y hcd
  set K : ℝ := (B1.card : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have hε1 : ε ≤ 1 / 100000 := exp_le_inv_1e5 (by linarith only [hL.llN_sq])
  set strip := A.filter (fun g0 : ℕ =>
    g0 < P.blockStart s.1 + P.Efun q * P.Tmin q ∨
      P.blockStart (s.1 + 1) ≤ g0 + P.Efun q * P.Tmin q) with hstrip
  have hIb : P.Ibdry q s = strip ×ˢ B1 := by
    ext g
    simp only [Params.Ibdry, Params.subBlock, Finset.mem_filter, Finset.mem_product, hstrip, hA,
        hB1]
    tauto
  have hsum : ∑ g ∈ P.Ibdry q s, Rc q w (u, y) g =
      ∑ g0 ∈ strip, ∑ g1 ∈ B1, Rc q w (u, y) (g0, g1) := by
    rw [hIb, Finset.sum_product]
  have hper : ∀ g0 ∈ strip, ∑ g1 ∈ B1, Rc q w (u, y) (g0, g1) ≤
      (1 + 7 * ε) * K * (ν / q) + (if g0 ∈ A' then 0 else 2 * K / q) := by
    intro g0 hg0
    have hg0A : g0 ∈ A := (Finset.mem_filter.1 hg0).1
    by_cases h : g0 ∈ A'
    · rw [if_pos h, add_zero]
      obtain ⟨hq', hgcd⟩ := hA'good g0 h
      exact hcol q s hs w hw hwgcd hwS u y hcd g0 hg0A hq' hgcd
    · rw [if_neg h]
      have h1 := col_trivial_Bq hP hL hs hw g0 (fun g1 => Rc q w (u, y) (g0, g1))
        (fun g1 => Rc_le_one hy100 hu10 _)
        (fun g1 hn => by unfold Rc; rw [if_neg hn])
      have h2 : 0 ≤ (1 + 7 * ε) * K * (ν / q) := by positivity
      linarith
  have hs1 := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs1
  have hite : ∑ g0 ∈ strip, (if g0 ∈ A' then 0 else 2 * K / q) ≤
      ((A \ A').card : ℝ) * (2 * K / q) := by
    have h0 : 0 ≤ 2 * K / q := by positivity
    calc ∑ g0 ∈ strip, (if g0 ∈ A' then 0 else 2 * K / q)
        ≤ ∑ g0 ∈ A, (if g0 ∈ A' then 0 else 2 * K / q) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun g0 _ _ => by split_ifs <;> simp [h0])
      _ = ∑ g0 ∈ A \ A', (if g0 ∈ A' then 0 else 2 * K / q) +
          ∑ g0 ∈ A', (if g0 ∈ A' then 0 else 2 * K / q) := (Finset.sum_sdiff hA'sub).symm
      _ = ((A \ A').card : ℝ) * (2 * K / q) := by
          rw [Finset.sum_eq_zero (fun x hx => if_pos hx), add_zero,
            Finset.sum_congr rfl (fun x hx => if_neg (Finset.mem_sdiff.1 hx).2),
            Finset.sum_const, nsmul_eq_mul]
  have hBd : ((A \ A').card : ℝ) ≤ exp (-Lambda13 (P.N : ℝ)) * (A.card : ℝ) := by
    have h1 := Finset.card_sdiff_add_card_eq_card hA'sub
    have h2 : ((A \ A').card : ℝ) + A'.card = A.card := by exact_mod_cast h1
    nlinarith
  have hexp : 4 * exp (-Lambda13 (P.N : ℝ)) ≤ L13 P.N (-0.19) * L13 P.N (-0.17) := by
    unfold L13
    rw [← exp_add]
    have h1 : (4 : ℝ) ≤ exp 3 := by linarith [add_one_le_exp (3 : ℝ)]
    have h2 : exp 3 * exp (-Lambda13 (P.N : ℝ)) ≤ exp (-0.19 * Lambda13 (P.N : ℝ) +
        -0.17 * Lambda13 (P.N : ℝ)) := by
      rw [← exp_add]; exact exp_le_exp.2 (by nlinarith [hL.lam])
    have := mul_le_mul_of_nonneg_right h1 (exp_pos (-Lambda13 (P.N : ℝ))).le
    linarith
  have hL190 : 0 < L13 P.N (-0.19) := by unfold L13; positivity
  have h2e : 4 * exp (-Lambda13 (P.N : ℝ)) ≤ L13 P.N (-0.19) * ν :=
    hexp.trans (mul_le_mul_of_nonneg_left hνlow hL190.le)
  have hI : ((P.subBlock s).card : ℝ) = A.card * K := by
    unfold Params.subBlock; rw [Finset.card_product, Nat.cast_mul]
  rw [hsum, hI]
  have hqν : 0 ≤ ν / q := div_nonneg hν0 hq0.le
  have t1 : (strip.card : ℝ) * ((1 + 7 * ε) * K * (ν / q)) ≤
      (201 / 100) * L13 P.N (-0.19) * A.card * ((1 + 7 * ε) * K * (ν / q)) :=
    mul_le_mul_of_nonneg_right hstripR (by positivity)
  have t2 : ((A \ A').card : ℝ) * (2 * K / q) ≤
      exp (-Lambda13 (P.N : ℝ)) * A.card * (2 * K / q) :=
    mul_le_mul_of_nonneg_right hBd (by positivity)
  have hAq : 0 ≤ (A.card : ℝ) * (K / q) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hK0 hq0.le)
  have t3 : exp (-Lambda13 (P.N : ℝ)) * A.card * (2 * K / q) ≤
      (1 / 2) * (L13 P.N (-0.19) * A.card * (K * (ν / q))) := by
    have e : exp (-Lambda13 (P.N : ℝ)) * A.card * (2 * K / q) =
        (2 * exp (-Lambda13 (P.N : ℝ))) * ((A.card : ℝ) * (K / q)) := by ring
    have e2 : (1 / 2 : ℝ) * (L13 P.N (-0.19) * A.card * (K * (ν / q))) =
        ((1 / 2) * (L13 P.N (-0.19) * ν)) * ((A.card : ℝ) * (K / q)) := by ring
    rw [e, e2]
    exact mul_le_mul_of_nonneg_right (by linarith) hAq
  have hM : 0 ≤ L13 P.N (-0.19) * A.card * (K * (ν / q)) := by positivity
  have e3 : (201 / 100) * L13 P.N (-0.19) * A.card * ((1 + 7 * ε) * K * (ν / q)) =
      (201 / 100) * (1 + 7 * ε) * (L13 P.N (-0.19) * A.card * (K * (ν / q))) := by ring
  have e4 : 3 * L13 P.N (-0.19) * ((A.card : ℝ) * K) * (ν / q) =
      3 * (L13 P.N (-0.19) * A.card * (K * (ν / q))) := by ring
  rw [e4]
  rw [e3] at t1
  have h6 := mul_le_mul_of_nonneg_right hε1 hM
  linarith [hs1, hite, t1, t2, t3, h6]

/-- `1 ≤ (ln N)⁴` and `1 + 8e^{−27(ln ln N)²} ≤ (ln N)⁴` for large `N`. -/
theorem logN_pow4_ge {P : Params} (hL : LargeN P.N) :
    1 + 8 * exp (-27 * P.llN ^ 2) ≤ (log (P.N : ℝ)) ^ 4 := by
  have hε1 : exp (-27 * P.llN ^ 2) ≤ 1 / 100000 := exp_le_inv_1e5 (by linarith only [hL.llN_sq])
  have hl : (2 : ℝ) ≤ log (P.N : ℝ) := by linarith [hL.logN]
  have h16 : (2 : ℝ) ^ 4 ≤ (log (P.N : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hl 4
  linarith

open Classical in
/-- **Candidate total mass** (PDF p. 33–34): for `(a, b) ∈ B_{q₀}` (primitive, off
`B_{bad-a}`) and a candidate pair `c ∈ C_{a,b}`, `∑_{g ∈ I} ρ^{c}_{a,b}(g) ≤
(ln N)⁴ |I| ν_{a,b}(c)/q₀` (from `cand_rho_total_sharp`). -/
theorem cand_rho_total (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bq q, Int.gcd w.1 w.2 = 1 → (∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w.1) →
    ∀ c ∈ P.candSet q s w,
      ∑ g ∈ P.subBlock s, Rc q w c g ≤
        (log (P.N : ℝ)) ^ 4 * (P.subBlock s).card * (P.nuC q s w c / q) := by
  refine ((cand_rho_total_sharp hC).and Params.evLargeN).mono fun P _ hH => ?_
  obtain ⟨h, hL⟩ := hH
  rintro q s hs w hw hwgcd hwS ⟨u, y⟩ hc
  refine (h q s hs w hw hwgcd hwS u y hc).trans ?_
  have hnn : 0 ≤ ((P.subBlock s).card : ℝ) * (P.nuC q s w (u, y) / q) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (P.nuC_nonneg _ _ _ _) (Nat.cast_nonneg _))
  have e1 : (1 + 8 * exp (-27 * P.llN ^ 2)) * ((P.subBlock s).card : ℝ) *
      (nu ((P.zbar q s w : ℚ) : ℝ) y u / q) = (1 + 8 * exp (-27 * P.llN ^ 2)) *
      (((P.subBlock s).card : ℝ) * (P.nuC q s w (u, y) / q)) := by
    unfold Params.nuC; ring
  rw [e1, mul_assoc]
  exact mul_le_mul_of_nonneg_right (logN_pow4_ge hL) hnn

open Classical in
/-- **Candidate boundary strip** (analogue of `bdry_fibre`): `∑_{g ∈ I_bdry} ρ^{c}_{a,b}(g) ≤
3 (ln N)⁴ L_N(1/3,−0.19) |I| ν_{a,b}(c)/q₀` (from `cand_bdry_sharp`, `1 ≤ (ln N)⁴`). -/
theorem cand_bdry (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bq q, Int.gcd w.1 w.2 = 1 → (∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w.1) →
    ∀ c ∈ P.candSet q s w,
      ∑ g ∈ P.Ibdry q s, Rc q w c g ≤
        (log (P.N : ℝ)) ^ 4 * (3 * L13 P.N (-0.19)) * (P.subBlock s).card *
          (P.nuC q s w c / q) := by
  refine ((cand_bdry_sharp hC).and Params.evLargeN).mono fun P _ hH => ?_
  obtain ⟨h, hL⟩ := hH
  rintro q s hs w hw hwgcd hwS ⟨u, y⟩ hc
  refine (h q s hs w hw hwgcd hwS u y hc).trans ?_
  have hL190 : 0 ≤ L13 P.N (-0.19) := by unfold L13; positivity
  have hnn : 0 ≤ 3 * L13 P.N (-0.19) * ((P.subBlock s).card : ℝ) * (P.nuC q s w (u, y) / q) :=
    mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
      (div_nonneg (P.nuC_nonneg _ _ _ _) (Nat.cast_nonneg _))
  have h1 : (1 : ℝ) ≤ (log (P.N : ℝ)) ^ 4 :=
    le_trans (by linarith [exp_pos (-27 * P.llN ^ 2)]) (logN_pow4_ge hL)
  have e1 : (log (P.N : ℝ)) ^ 4 * (3 * L13 P.N (-0.19)) * (P.subBlock s).card *
      (P.nuC q s w (u, y) / q) = (log (P.N : ℝ)) ^ 4 *
      (3 * L13 P.N (-0.19) * ((P.subBlock s).card : ℝ) * (P.nuC q s w (u, y) / q)) := by ring
  rw [e1]
  have e2 : 3 * L13 P.N (-0.19) * ((P.subBlock s).card : ℝ) *
      (nu ((P.zbar q s w : ℚ) : ℝ) y u / q) =
      3 * L13 P.N (-0.19) * ((P.subBlock s).card : ℝ) * (P.nuC q s w (u, y) / q) := rfl
  rw [e2]
  exact le_mul_of_one_le_left hnn h1

end IntegerFactorization
