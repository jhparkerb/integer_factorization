module

public import IntegerFactorization.Sec4.Lemma441.ShiftBridge

@[expose] public section

/-!
# Lemma 4.4(1), part 6: close pairs: one-sided bound, numerics, sizes.
-/

namespace IntegerFactorization

open Real

/-! ### One-sided pointwise bound for the box average (close pairs) -/

/-- **Pointwise upper bound for the box average, abstract form.** As `bx_pt_abs`, but only an
upper bound `avgW ≤ hi` on the windows `R ∈ [R_min, R_n]` is assumed, and the conclusion is
`≤ hi(1 + η' + ρ') + η'` (`box_window` with `lo = 0`). -/
theorem bx_pt_abs_up (y u n W₀ Rmin Rn : ℕ) (a b Z lS : ℤ) (mA : ℕ) (q : ℤ) (Fz : ℤ → ℝ)
    {hi Cb ρ' η' : ℝ} (hFz : ∀ z, Fz z = (wt y u (Z + lS * z) : ℝ))
    (hFz01 : ∀ z, Fz z ∈ Set.Icc (0 : ℝ) 1) (hmA : (mA : ℤ) = |lS|) (hZpos : 0 < Z)
    (hn1 : 1 ≤ n) (ha : a ≠ 0) (hb : b ≠ 0) (hab : Int.gcd a b = 1)
    (hW : 4 * (n : ℤ) * max |a| |b| ≤ W₀)
    (hRn : Rn = W₀ * ∑ i ∈ Finset.range (n + 1), (|a| ^ i * |b| ^ (n - i)).toNat)
    (hRmin : Rmin ≤ Rn) (hCb : Cb = ((max |a| |b| : ℤ) : ℝ))
    (hhi : 0 ≤ hi) (hρ : 0 ≤ ρ') (hη : 0 ≤ η')
    (hzero : q ∣ Z → q ∣ (mA : ℤ) → ∀ z : ℤ, wt y u (Z + mA * z) = 0)
    (hav : ¬ (q ∣ Z ∧ q ∣ (mA : ℤ)) → ∀ R ∈ Finset.Icc Rmin Rn, avgW y u Z.toNat mA R ≤ hi)
    (hQ : 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) ≤ ρ')
    (hεP : 9 * (n : ℝ) * (n + 1) * Cb / W₀ ≤ η') :
    (∑ v ∈ boxZ n W₀, Fz (∑ i, v i * (a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ))))) /
        ((2 * (W₀ : ℝ) + 1) ^ (n + 1)) ≤ hi * (1 + η' + ρ') + η' := by
  classical
  have hZnat : (Z.toNat : ℤ) = Z := Int.toNat_of_nonneg hZpos.le
  obtain ⟨G, hG⟩ : ∃ G : ℤ → ℝ, ∀ t, G t = (wt y u ((Z.toNat : ℤ) + (mA : ℤ) * t) : ℝ) :=
    ⟨fun t => _, fun t => rfl⟩
  have hwin : ∀ R : ℕ, winAvg Fz R = avgW y u Z.toNat mA R := by
    intro R
    have hsum : ∑ z ∈ Finset.Icc (-(R : ℤ)) R, Fz z = ∑ t ∈ Finset.Icc (-(R : ℤ)) R, G t := by
      by_cases h : 0 ≤ lS
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [hFz, hG, hmA, abs_of_nonneg h, hZnat]
      · push Not at h
        rw [← bx_sum_neg R G]
        refine Finset.sum_congr rfl fun z _ => ?_
        have e : Z + lS * z = Z + -lS * -z := by ring
        rw [hFz, hG, hmA, abs_of_neg h, hZnat, e]
    unfold winAvg avgW
    rw [hsum]
    simp only [hG]
  have hrhs : 0 ≤ hi * (1 + η' + ρ') + η' := by positivity
  by_cases hbad : q ∣ Z ∧ q ∣ (mA : ℤ)
  · have hzero' : ∀ z, Fz z = 0 := by
      intro z
      have hz := hzero hbad.1 hbad.2
      by_cases h : 0 ≤ lS
      · have e : Z + lS * z = Z + (mA : ℤ) * z := by rw [hmA, abs_of_nonneg h]
        rw [hFz, e, hz z]; simp
      · push Not at h
        have e : Z + lS * z = Z + (mA : ℤ) * (-z) := by rw [hmA, abs_of_neg h]; ring
        rw [hFz, e, hz (-z)]; simp
    have hs0 : (∑ v ∈ boxZ n W₀,
        Fz (∑ i, v i * (a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ))))) = 0 :=
      Finset.sum_eq_zero fun v _ => hzero' _
    rw [hs0, zero_div]
    exact hrhs
  · have hav' := hav hbad
    have hRb : IntegerFactorization.boxRn n a b W₀ = Rn := hRn.symm
    have hbw := box_window n a b W₀ hn1 ha hb hab hW Rmin (hRb ▸ hRmin) Fz hFz01
      0 hi le_rfl (fun R h1 h2 => by
        have h := hav' R (Finset.mem_Icc.2 ⟨h1, hRb ▸ h2⟩)
        rw [hwin]
        exact ⟨by rw [← hwin R]; exact winAvg_nonneg (fun z => (hFz01 z).1) R, h⟩)
    have hη' : boxEta n a b W₀ = 9 * (n : ℝ) * (n + 1) * Cb / W₀ := by
      unfold boxEta; rw [hCb]
    have hρ' : boxRho n a b W₀ Rmin = 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) := by
      unfold boxRho; rw [hCb]; ring
    have hE : (∑ v ∈ boxZ n W₀, Fz (∑ i, v i * (a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ))))) /
        ((2 * (W₀ : ℝ) + 1) ^ (n + 1)) = boxEf n W₀ (fun w => Fz (boxS n a b w)) := rfl
    rw [hE]
    refine hbw.1.trans ?_
    rw [hη', hρ']
    have h1 : hi * (1 + 9 * (n : ℝ) * (n + 1) * Cb / W₀ +
        1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1)) ≤ hi * (1 + η' + ρ') :=
      mul_le_mul_of_nonneg_left (by linarith) hhi
    linarith

namespace PolyCtx

variable (C : PolyCtx)

/-- One-sided version of `bx_pt`: only `avgW ≤ hi` on `[R_min, R_n]` is needed. -/
theorem bx_pt_up (D : NodeData) (w₁ w₂ : ℤ × ℤ) (s : Bool) (c : C.Vec)
    {n W₀ Rmin Rn : ℕ} {hi Cb ρ' η' : ℝ}
    (hn : C.d = D.r + 1 + n) (hn1 : 1 ≤ n) (ha : w₁.1 ≠ 0) (hb : w₁.2 ≠ 0)
    (hab : Int.gcd w₁.1 w₁.2 = 1) (hW : 4 * (n : ℤ) * max |w₁.1| |w₁.2| ≤ W₀)
    (hRn : Rn = W₀ * ∑ i ∈ Finset.range (n + 1), (|w₁.1| ^ i * |w₁.2| ^ (n - i)).toNat)
    (hRmin : Rmin ≤ Rn) (hCb : Cb = ((max |w₁.1| |w₁.2| : ℤ) : ℝ))
    (hq0 : (D.q : ℤ) ≠ 0) (hqf : s = true → (D.q : ℤ) ∣ C.f c w₁.1 w₁.2)
    (hql : (D.q : ℤ) ∣ C.lam D w₁ w₂)
    (hg : ∀ m, C.gs D w₁ s m ∈ Set.Icc (0 : ℝ) 1)
    (hhi : 0 ≤ hi) (hρ : 0 ≤ ρ') (hη : 0 ≤ η')
    (hZpos : 0 < C.Z0c D w₁ s c)
    (hzero : (D.q : ℤ) ∣ C.Z0c D w₁ s c → (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ) → ∀ z : ℤ,
      wt (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c + C.mAPs D w₁ w₂ s * z) = 0)
    (hav : ¬ ((D.q : ℤ) ∣ C.Z0c D w₁ s c ∧ (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ)) →
      ∀ R ∈ Finset.Icc Rmin Rn,
        avgW (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c).toNat (C.mAPs D w₁ w₂ s) R ≤ hi)
    (hQ : 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) ≤ ρ')
    (hεP : 9 * (n : ℝ) * (n + 1) * Cb / W₀ ≤ η') :
    C.boxAvg n W₀ (C.boxδ D w₂ n) (fun c' => C.gs D w₁ s (C.f c' w₁.1 w₁.2)) c ≤
      hi * (1 + η' + ρ') + η' := by
  classical
  have hmA : ((C.mAPs D w₁ w₂ s : ℕ) : ℤ) = |C.lamS D w₁ w₂ s| := by
    rw [PolyCtx.mAPs]; exact Int.natCast_natAbs _
  have hFz01 : ∀ z : ℤ, (wt (C.tn D w₁ s).2 (C.tn D w₁ s).1
      (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s * z) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro z
    have := hg (C.f c w₁.1 w₁.2 + C.lam D w₁ w₂ * z)
    rwa [C.gs_shift_eq D w₁ w₂ s c z hq0 hqf hql] at this
  have key := bx_pt_abs_up (C.tn D w₁ s).2 (C.tn D w₁ s).1 n W₀ Rmin Rn w₁.1 w₁.2
    (C.Z0c D w₁ s c) (C.lamS D w₁ w₂ s) (C.mAPs D w₁ w₂ s) (D.q : ℤ)
    (fun z => (wt (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s * z) : ℝ))
    (fun z => rfl) hFz01 hmA hZpos hn1 ha hb hab hW hRn hRmin hCb hhi hρ hη hzero hav hQ hεP
  have hbox : C.boxAvg n W₀ (C.boxδ D w₂ n) (fun c' => C.gs D w₁ s (C.f c' w₁.1 w₁.2)) c =
      (∑ v ∈ boxZ n W₀,
        (wt (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s *
          ∑ i, v i * (w₁.1 ^ (i : ℕ) * (-w₁.2) ^ (n - (i : ℕ)))) : ℝ)) /
        ((2 * (W₀ : ℝ) + 1) ^ (n + 1)) := by
    unfold PolyCtx.boxAvg
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    show C.gs D w₁ s (C.f (c + C.boxδ D w₂ n v) w₁.1 w₁.2) = _
    rw [C.f_boxδ D w₁ w₂ n hn v hb c]
    exact C.gs_shift_eq D w₁ w₂ s c _ hq0 hqf hql
  rw [hbox]
  exact key

end PolyCtx

/-! ### Numerics of the close pairs -/

/-- The parameter `u′ = ⌈0.52 Λ_{2/3}(N)/ln(y/2)⌉ + 3` of Lemma 3.5(4)(b) for close pairs
(PDF p. 37). -/
noncomputable def closeU (N : ℝ) (y : ℕ) : ℕ := ⌈0.52 * Lambda23 N / log ((y : ℝ) / 2)⌉₊ + 3

/-- Real-number core of the last bound of `close_num`:
`80√u₀(u′+1)(3(u′+1) ln y)^{u′} ≤ e^{0.034Λ}` when `u′ ≤ 0.031Υ`, `u₀ ≤ Υ`, `ln y ≤ 0.3344Λ_{2/3}`
(`lN = ln N = Υ Λ_{2/3}`, `Λ = Υ ln ln N`). -/
theorem close_S_alg {Λ U M ly lN : ℝ} {u₀ u' : ℕ} (hΛ9 : (10 : ℝ) ^ 9 ≤ Λ) (hU : (10 : ℝ) ^ 6 ≤ U)
    (hll : 105 ≤ log lN) (hLm : Λ = U * log lN) (e1 : lN = U * M) (e2 : M = U * Λ)
    (hlN0 : 0 < lN) (hu4 : 4 * (u₀ : ℝ) ≤ 0.96 * U) (_hu10 : (10 : ℝ) ≤ u₀)
    (hu'U : (u' : ℝ) ≤ 0.031 * U) (hly0 : 0 ≤ ly) (hlyM : ly ≤ 0.3344 * M) :
    80 * sqrt (u₀ : ℝ) * ((u' : ℝ) + 1) * (3 * ((u' : ℝ) + 1) * ly) ^ u' ≤ exp (0.034 * Λ) := by
  have hM0 : 0 ≤ M := by rw [e2]; exact mul_nonneg (by linarith only [hU]) (by linarith only [hΛ9])
  have hT : 3 * ((u' : ℝ) + 1) * ly ≤ lN := by
    rw [e1]
    have h1 : ((u' : ℝ) + 1) ≤ 0.032 * U := by linarith only [hu'U, hU]
    have h2 : 3 * ((u' : ℝ) + 1) * ly ≤ 3 * (0.032 * U) * (0.3344 * M) :=
      mul_le_mul (by linarith only [h1]) hlyM hly0 (by positivity)
    have h3 : 0 ≤ U * M := mul_nonneg (by linarith only [hU]) hM0
    linarith only [h2, h3]
  have hT0 : 0 ≤ 3 * ((u' : ℝ) + 1) * ly := by positivity
  have hpow : (3 * ((u' : ℝ) + 1) * ly) ^ u' ≤ exp (0.031 * Λ) := by
    calc (3 * ((u' : ℝ) + 1) * ly) ^ u' ≤ lN ^ u' := pow_le_pow_left₀ hT0 hT _
      _ = exp ((u' : ℝ) * log lN) := by
          calc lN ^ u' = (exp (log lN)) ^ u' := by rw [Real.exp_log hlN0]
            _ = _ := by rw [← Real.exp_nat_mul]
      _ ≤ exp (0.031 * Λ) := by
          refine exp_le_exp.2 ?_
          rw [hLm]
          have h0 : 0 ≤ log lN := by linarith only [hll]
          have h1 := mul_le_mul_of_nonneg_right hu'U h0
          linarith only [h1]
  have hsq : sqrt (u₀ : ℝ) ≤ U := by
    refine Real.sqrt_le_iff.2 ⟨by linarith only [hU], ?_⟩
    have h0 : (u₀ : ℝ) ≤ U := by linarith only [hu4, hU]
    have h1 : U ≤ U * U := le_mul_of_one_le_right (by linarith only [hU]) (by linarith only [hU])
    rw [sq]; linarith only [h0, h1]
  have hΛU : U ≤ Λ := by
    rw [hLm]; exact le_mul_of_one_le_right (by linarith only [hU]) (by linarith only [hll])
  have hc : 80 * sqrt (u₀ : ℝ) * ((u' : ℝ) + 1) ≤ exp (0.003 * Λ) := by
    have h1 : 10000 * (0.0015 * Λ) ≤ exp (0.0015 * Λ) :=
      mul_le_exp_aux (by norm_num) (by linarith only [hΛ9])
    have h2 : exp (0.003 * Λ) = exp (0.0015 * Λ) * exp (0.0015 * Λ) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : 80 * sqrt (u₀ : ℝ) * ((u' : ℝ) + 1) ≤ 80 * Λ * Λ := by
      have h4 : sqrt (u₀ : ℝ) ≤ Λ := hsq.trans hΛU
      have h5 : ((u' : ℝ) + 1) ≤ Λ := by linarith only [hu'U, hU, hΛU]
      have := mul_le_mul h4 h5 (by positivity) (by linarith only [hU, hΛU])
      linarith only [this]
    rw [h2]
    have h5 := mul_le_mul h1 h1 (by positivity) (by positivity)
    have hΛΛ : 0 ≤ Λ * Λ := mul_self_nonneg Λ
    linarith only [h3, h5, hΛΛ]
  have : exp (0.034 * Λ) = exp (0.003 * Λ) * exp (0.031 * Λ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]
  exact mul_le_mul hc hpow (pow_nonneg hT0 _) (by positivity)

/-- **Numerics of the close pairs** (PDF p. 37): for `y = y_{s,a₁}`, `u₀ = u_{s,a₁}` (tuned
parameters at a node with `q ∈ I_j`) and `u′ = closeU`, one has `u′ ≤ 2u₀`,
`(y/2)^{u′+1} ≥ q B e^{0.52Λ_{2/3}}` (from `(y/2)³ ≥ qB`, `ln q ≤ (16/9 + 10⁻³) ln y(j)`) and
`80√u₀ (u′+1)(3(u′+1) ln y)^{u′} ≤ L_N(1/3, 0.034)` (from `u′ ≤ 0.031Υ`). -/
theorem close_num {P : Params} (hP : P.Spec) (hL : LargeN P.N) {j q : ℕ} (hj : j < P.J)
    (hq : P.InBucket j q) {y u₀ : ℕ} (hu10 : (10 : ℝ) ≤ u₀) (hu0 : Ups (P.N : ℝ) / 30 ≤ u₀)
    (hu4 : 4 * (u₀ : ℝ) ≤ 0.96 * Ups (P.N : ℝ))
    (hy1 : (P.ycap j : ℝ) ^ (1 - (1 : ℝ) / 1000) ≤ y) (hy2 : (y : ℝ) ≤ P.ycap j)
    (hy3 : (P.B : ℝ) ^ (0.99 : ℝ) ≤ y) :
    closeU (P.N : ℝ) y ≤ 2 * u₀ ∧
    (q : ℝ) * P.B * exp (0.52 * Lambda23 (P.N : ℝ)) ≤ ((y : ℝ) / 2) ^ (closeU (P.N : ℝ) y + 1) ∧
    80 * sqrt (u₀ : ℝ) * ((closeU (P.N : ℝ) y : ℝ) + 1) *
      (3 * ((closeU (P.N : ℝ) y : ℝ) + 1) * log (y : ℝ)) ^ closeU (P.N : ℝ) y ≤
        L13 P.N 0.034 := by
  have hΛ := hL.lam
  have hU := hL.U
  have hlam2 := hL.lamloglog
  have hll := hL.loglog
  obtain ⟨e1, e2⟩ := hL.scales
  have hLm := Lm_eq_Ups_ll hL.one_lt_log
  obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
  obtain ⟨hYk17, hYk, -⟩ := Params.Yk_facts hP hL (k := min (j + 2) P.J)
  have hYk17' : 17 * Lambda13 (P.N : ℝ) ≤ log (P.ycap j : ℝ) := hYk17
  have hYk' : log (P.ycap j : ℝ) ≤ (1 / 3 + 1 / 1000) * Lambda23 (P.N : ℝ) := hYk
  clear hYk17 hYk
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hB0 _) hy3
  have hlogy1 : 0.99 * log (P.B : ℝ) ≤ log (y : ℝ) := by
    have := log_le_log (Real.rpow_pos_of_pos hB0 _) hy3
    rwa [Real.log_rpow hB0] at this
  have hycap : (0 : ℝ) < P.ycap j := lt_of_lt_of_le hy0 hy2
  have hlyc : 0.999 * log (P.ycap j : ℝ) ≤ log (y : ℝ) := by
    have := log_le_log (Real.rpow_pos_of_pos hycap _) hy1
    rw [Real.log_rpow hycap] at this; linarith
  have hly_yc : log (y : ℝ) ≤ log (P.ycap j : ℝ) := log_le_log hy0 hy2
  have hratio := Params.log_ratio hP hL hj hq
  have hlyc0 : 0 < log (P.ycap j : ℝ) := by linarith
  rw [div_le_iff₀ hlyc0] at hratio
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hq
  have hq0 : (0 : ℝ) < q := lt_trans hB0 (by exact_mod_cast hBq)
  have hBy : log (P.B : ℝ) ≤ log (P.ycap j : ℝ) :=
    log_le_log hB0 (by exact_mod_cast Params.B_le_ycap hP hL j)
  have hl2 : log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < log 2 := Real.log_pos (by norm_num)
  have hlogy_div : log ((y : ℝ) / 2) = log (y : ℝ) - log 2 := Real.log_div hy0.ne' (by norm_num)
  have hlogN0 : 0 < log (P.N : ℝ) := by linarith [hL.one_lt_log]
  unfold closeU L13
  generalize Lambda13 (P.N : ℝ) = Λ at *
  generalize Lambda23 (P.N : ℝ) = M at *
  generalize Ups (P.N : ℝ) = U at *
  have hΛ9 : (10 : ℝ) ^ 9 ≤ Λ := by nlinarith
  have hly : 17 * Λ ≤ log (y : ℝ) := by linarith
  have hL2 : 16.9 * Λ ≤ log ((y : ℝ) / 2) := by rw [hlogy_div]; linarith
  have hL2pos : 0 < log ((y : ℝ) / 2) := by linarith
  -- the parameter `u′`
  have hM0 : 0 ≤ M := by rw [e2]; positivity
  have hx0 : 0 ≤ 0.52 * M / log ((y : ℝ) / 2) := by positivity
  have hxle : 0.52 * M / log ((y : ℝ) / 2) ≤ 0.0308 * U := by
    rw [div_le_iff₀ hL2pos, e2]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ U by linarith) (sub_nonneg.2 hL2)]
  have hx5 : 0.52 * M ≤ (0.52 * M / log ((y : ℝ) / 2)) * log ((y : ℝ) / 2) := by
    rw [div_mul_cancel₀ _ hL2pos.ne']
  generalize hxdef : 0.52 * M / log ((y : ℝ) / 2) = x at *
  obtain ⟨u', hu'⟩ : ∃ u' : ℕ, u' = ⌈x⌉₊ + 3 := ⟨_, rfl⟩
  rw [← hu']
  have hu'1 : (u' : ℝ) ≤ x + 4 := by
    rw [hu']
    have := Nat.ceil_lt_add_one hx0
    push_cast; linarith
  have hu'2 : x + 3 ≤ (u' : ℝ) := by
    rw [hu']
    have := Nat.le_ceil x
    push_cast; linarith
  have hu'U : (u' : ℝ) ≤ 0.031 * U := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have : (u' : ℝ) ≤ 2 * (u₀ : ℝ) := by linarith
    exact_mod_cast this
  · -- `(y/2)^{u'+1} ≥ q B e^{0.52 Λ_{2/3}}`
    have h3 : log (q : ℝ) + log (P.B : ℝ) ≤ 3 * log ((y : ℝ) / 2) := by
      rw [hlogy_div]; linarith
    have h4 : log (q : ℝ) + log (P.B : ℝ) + 0.52 * M ≤ ((u' : ℝ) + 1) * log ((y : ℝ) / 2) := by
      have := mul_le_mul_of_nonneg_right hu'2 hL2pos.le
      linarith
    have e : ((y : ℝ) / 2) ^ (u' + 1) = exp (((u' + 1 : ℕ) : ℝ) * log ((y : ℝ) / 2)) := by
      calc ((y : ℝ) / 2) ^ (u' + 1) = (exp (log ((y : ℝ) / 2))) ^ (u' + 1) := by
            rw [Real.exp_log (by positivity)]
        _ = _ := by rw [← Real.exp_nat_mul]
    have e2' : (q : ℝ) * P.B * exp (0.52 * M) =
        exp (log (q : ℝ) + log (P.B : ℝ) + 0.52 * M) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hq0, Real.exp_log hB0]
    rw [e, e2']
    exact exp_le_exp.2 (by push_cast; linarith)
  · -- `80√u₀(u'+1)(3(u'+1) ln y)^{u'} ≤ L(1/3, 0.034)`
    have hlyM : log (y : ℝ) ≤ 0.3344 * M := by linarith
    exact close_S_alg hΛ9 hU hll hLm e1 e2 hlogN0 hu4 hu10 hu'U (by linarith) hlyM

/-! ### Sizes for the close pairs -/

theorem nat_mul_pow_916_le (r : ℕ) : (r : ℝ) * (9 / 16 : ℝ) ^ r ≤ 0.64 := by
  have key : ∀ r : ℕ, 2 ≤ r → (r : ℝ) * (9 / 16 : ℝ) ^ r ≤ 81 / 128 := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hp : (0 : ℝ) ≤ (9 / 16 : ℝ) ^ k := by positivity
      have : ((k + 1 : ℕ) : ℝ) * (9 / 16 : ℝ) ^ (k + 1) ≤ (k : ℝ) * (9 / 16 : ℝ) ^ k := by
        rw [pow_succ]; push_cast
        nlinarith [mul_nonneg hp (show (0 : ℝ) ≤ 16 * k - 9 * (k + 1) by linarith)]
      linarith
  rcases Nat.lt_or_ge r 2 with h | h
  · interval_cases r <;> norm_num
  · have := key r h; linarith

namespace PolyCtx

variable (C : PolyCtx)

/-- `2r ≤ j` at a node. -/
theorem ev_two_r_le_j {D : NodeData} (hD : C.NodeHyp D) : 2 * D.r ≤ D.j := by
  have hlow : ∀ k : ℕ, ∀ hk : k < D.r, 2 * k ≤ D.jj ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := C.ev_jj_chain hD ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp [Fin.lt_def])
      omega
  rcases Nat.eq_zero_or_pos D.r with h | h
  · omega
  · have h1 := hlow (D.r - 1) (by omega)
    have h2 := C.ev_jj_lt_j hD ⟨D.r - 1, by omega⟩
    omega

/-- `∏_t Δ_t(a) ≤ L_N(2/3, 0.51)` for `a` a point of `B_q` (PDF p. 37: `ln m₁ ≤ 0.51Λ_{2/3}`;
`ln Δ_t ≤ ln(2E_{p_t}) + ln(2E_q)`, `∑_t ln(2E_{p_t}) ≤ ⅞ ln Q₀ + 0.01Λ_{2/3}` and
`ln(2E_q) ≤ ½ℓ̂_Q (9/16)^r + 2Λ_{1/3} + 5` with `r (9/16)^r ≤ 0.64`). -/
theorem prodΔ_le {D : NodeData} (hP : C.P.Spec) (hL : LargeN C.P.N)
    (hch : C.P.DescentChain) (hD : C.NodeHyp D)
    {w : ℤ × ℤ} (hw : w ∈ C.P.Bq D.q) :
    ((∏ t : Fin D.r, |(D.astar t).2 * w.1 - (D.astar t).1 * w.2| : ℤ) : ℝ) ≤
      exp (0.51 * Lambda23 (C.P.N : ℝ)) := by
  classical
  have hD' := hD
  obtain ⟨hj, hqp, hqb, -, hrq, hns, hr, hall, hstep, hlast, hnq⟩ := hD
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hEq8, hEt8, hbox⟩ := C.ev_anc_facts hP hL hD'
  have hE1 := C.ev_Efun_pos hP hL hBq hqQ
  obtain ⟨c1, c2, c3, c4⟩ := C.ev_box_ints hw
  have hEpos : ∀ i : Fin D.r, (0 : ℝ) < C.P.Efun (D.p i) := fun i => by
    have := hEq8 i
    exact_mod_cast (by omega : 0 < C.P.Efun (D.p i))
  -- the chain
  set p' : ℕ → ℕ := fun t => if h : t < D.r then D.p ⟨t, h⟩ else 0 with hp'
  set j' : ℕ → ℕ := fun t => if h : t < D.r then D.jj ⟨t, h⟩ else 0 with hj'
  have hb : ∀ t < D.r, j' t < C.P.J ∧ C.P.InBucket (j' t) (p' t) := by
    intro t ht
    simp only [hp', hj', dite_eq_left ht]
    exact ⟨(hall ⟨t, ht⟩).1, (hall ⟨t, ht⟩).2.1⟩
  have hs : ∀ t, t + 1 < D.r → j' t + 2 ≤ j' (t + 1) := by
    intro t ht
    have ht0 : t < D.r := by omega
    simp only [hj', dite_eq_left ht, dite_eq_left ht0]
    exact hstep ⟨t, ht0⟩ ⟨t + 1, ht⟩ rfl
  obtain ⟨hrJ, hJll, -, hsum, hsum2⟩ := hch D.r p' j' hb hs  -- Lemma 2.8(3), chain clause
  have hrll : (D.r : ℝ) ≤ 0.65 * log (log (C.P.N : ℝ)) := by
    have : (D.r : ℝ) ≤ (((C.P.J + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hrJ
    linarith
  -- each `Δ_t ≤ a*_t a`
  have hΔ : (∏ t : Fin D.r, |(D.astar t).2 * w.1 - (D.astar t).1 * w.2|) ≤
      ∏ t : Fin D.r, ((D.astar t).1 * w.1) :=
    Finset.prod_le_prod₀ (fun t _ => abs_nonneg _) (fun t _ => by
      obtain ⟨b1, b2, b3, b4⟩ := hbox t; have := hEq8 t
      exact Delta_le (by omega) (by omega) (by omega) (by omega))
  have hΔr : (((∏ t : Fin D.r, |(D.astar t).2 * w.1 - (D.astar t).1 * w.2| : ℤ)) : ℝ) ≤
      ((∏ t : Fin D.r, ((D.astar t).1 * w.1) : ℤ) : ℝ) := by exact_mod_cast hΔ
  have hA : (((∏ t : Fin D.r, ((D.astar t).1 * w.1) : ℤ)) : ℝ) ≤
      (∏ i : Fin D.r, (2 * (C.P.Efun (D.p i) : ℝ))) * (2 * (C.P.Efun D.q : ℝ)) ^ D.r := by
    push_cast
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul ?_ ?_ ?_ ?_
    · refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
      · obtain ⟨b1, -, -, -⟩ := hbox i
        have : (0 : ℤ) ≤ (D.astar i).1 := by omega
        exact_mod_cast this
      · have h := (hbox i).2.1
        have : (((D.astar i).1 : ℤ) : ℝ) ≤ C.P.Efun (D.p i) := by exact_mod_cast h
        linarith
    · refine pow_le_pow_left₀ (by exact_mod_cast (by omega : (0 : ℤ) ≤ w.1)) ?_ _
      have : (w.1 : ℝ) ≤ C.P.Efun D.q := by exact_mod_cast c2
      have h1 : (1 : ℝ) ≤ C.P.Efun D.q := by exact_mod_cast hE1
      linarith
    · exact pow_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ w.1)) _
    · exact Finset.prod_nonneg fun i _ => by have := hEpos i; linarith
  have hB : (∏ i : Fin D.r, (2 * (C.P.Efun (D.p i) : ℝ))) =
      exp (∑ i : Fin D.r, log (2 * (C.P.Efun (D.p i) : ℝ))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [exp_log (by have := hEpos i; linarith)]
  have hS : ∑ i : Fin D.r, log (2 * (C.P.Efun (D.p i) : ℝ)) =
      ∑ t ∈ Finset.range D.r, log (2 * (C.P.Efun (p' t) : ℝ)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => log (2 * (C.P.Efun (p' t) : ℝ))) D.r]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hp']
  have hE1r : (0 : ℝ) < 2 * (C.P.Efun D.q : ℝ) := by
    have : (1 : ℝ) ≤ C.P.Efun D.q := by exact_mod_cast hE1
    linarith
  have hEq : (2 * (C.P.Efun D.q : ℝ)) ^ D.r = exp ((D.r : ℝ) * log (2 * (C.P.Efun D.q : ℝ))) := by
    calc (2 * (C.P.Efun D.q : ℝ)) ^ D.r = (exp (log (2 * (C.P.Efun D.q : ℝ)))) ^ D.r := by
          rw [exp_log hE1r]
      _ = _ := by rw [← Real.exp_nat_mul]
  have hct := Params.chain_term hP hL (t := D.r) (j := D.j) (p := D.q) hj
    (C.ev_two_r_le_j hD') hqb
  have hr916 := nat_mul_pow_916_le D.r
  -- numerics
  obtain ⟨-, hQ1, hQ2⟩ := Params.Q0_facts hP hL
  obtain ⟨hQn1, hQn2⟩ := abs_le.1 (Params.ℓQ_near hP hL)
  obtain ⟨-, e2⟩ := hL.scales
  have hU := hL.U
  have hlam := hL.lam
  have hUll := hL.Uloglog
  have hll := hL.loglog
  have hΛ : 10 ^ 6 * Lambda13 (C.P.N : ℝ) ≤ Lambda23 (C.P.N : ℝ) := by
    rw [e2]; nlinarith
  have hℓQ0 : 0 ≤ (C.P.ℓQ : ℝ) := by
    have := Params.crude hP hL
    nlinarith [this.1]
  have hr0 : (0 : ℝ) ≤ D.r := Nat.cast_nonneg _
  -- `r (ℓ̂_Q/2 (9/16)^r + 2Λ + 5)`
  have hqterm : (D.r : ℝ) * log (2 * (C.P.Efun D.q : ℝ)) ≤
      0.64 * (C.P.ℓQ / 2) + (0.65 * log (log (C.P.N : ℝ))) * (2 * Lambda13 (C.P.N : ℝ) + 5) := by
    have h1 : (D.r : ℝ) * log (2 * (C.P.Efun D.q : ℝ)) ≤
        (D.r : ℝ) * (C.P.ℓQ / 2 * (9 / 16 : ℝ) ^ D.r + (2 * Lambda13 (C.P.N : ℝ) + 5)) :=
      mul_le_mul_of_nonneg_left hct hr0
    have h2 : (D.r : ℝ) * (C.P.ℓQ / 2 * (9 / 16 : ℝ) ^ D.r) ≤ 0.64 * (C.P.ℓQ / 2) := by
      have : (D.r : ℝ) * (C.P.ℓQ / 2 * (9 / 16 : ℝ) ^ D.r) =
          ((D.r : ℝ) * (9 / 16 : ℝ) ^ D.r) * (C.P.ℓQ / 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hr916 (by positivity)
    have h3 : (D.r : ℝ) * (2 * Lambda13 (C.P.N : ℝ) + 5) ≤
        (0.65 * log (log (C.P.N : ℝ))) * (2 * Lambda13 (C.P.N : ℝ) + 5) :=
      mul_le_mul_of_nonneg_right hrll (by linarith)
    nlinarith [h1, h2, h3]
  have htot : ∑ i : Fin D.r, log (2 * (C.P.Efun (D.p i) : ℝ)) +
      (D.r : ℝ) * log (2 * (C.P.Efun D.q : ℝ)) ≤ 0.51 * Lambda23 (C.P.N : ℝ) := by
    rw [hS]
    have h4 : (0.65 * log (log (C.P.N : ℝ))) * (2 * Lambda13 (C.P.N : ℝ) + 5) ≤
        0.01 * Lambda23 (C.P.N : ℝ) := by
      have hm : 200 * log (log (C.P.N : ℝ)) * Lambda13 (C.P.N : ℝ) ≤
          Ups (C.P.N : ℝ) * Lambda13 (C.P.N : ℝ) :=
        mul_le_mul_of_nonneg_right hUll (by linarith)
      rw [e2]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ log (log (C.P.N : ℝ)) by linarith)
        (show (0 : ℝ) ≤ Lambda13 (C.P.N : ℝ) by linarith)]
    nlinarith
  calc ((∏ t : Fin D.r, |(D.astar t).2 * w.1 - (D.astar t).1 * w.2| : ℤ) : ℝ)
      ≤ _ := hΔr.trans hA
    _ = exp (∑ i : Fin D.r, log (2 * (C.P.Efun (D.p i) : ℝ)) +
          (D.r : ℝ) * log (2 * (C.P.Efun D.q : ℝ))) := by
        rw [hB, hEq, exp_add]
    _ ≤ _ := exp_le_exp.2 htot

/-- `E_q² ≤ q L_N(1/3, 4.1)` (Lemma 2.8: `ln E_q ≤ ½ ln q + 2Λ_{1/3} + 2`). -/
theorem Efun_sq_le (hP : C.P.Spec) (hL : LargeN C.P.N) {q : ℕ} (hBq : C.P.B < q)
    (hqQ : q ≤ C.P.Q0) : (C.P.Efun q : ℝ) ^ 2 ≤ (q : ℝ) * L13 C.P.N 4.1 := by
  obtain ⟨-, h2, h3⟩ := Params.E_log hP hL hBq hqQ
  obtain ⟨-, -, hB0⟩ := Params.B_log hP hL
  have hq0 : (0 : ℝ) < q := lt_trans hB0 (by exact_mod_cast hBq)
  have hE0 : (0 : ℝ) < C.P.Efun q := by linarith
  have h5 : (C.P.Efun q : ℝ) ^ 2 = exp (2 * log (C.P.Efun q : ℝ)) := by
    calc (C.P.Efun q : ℝ) ^ 2 = (exp (log (C.P.Efun q : ℝ))) ^ 2 := by rw [exp_log hE0]
      _ = _ := by
        rw [← Real.exp_nat_mul]; norm_num
  have hl := hL.lam
  calc (C.P.Efun q : ℝ) ^ 2 = exp (2 * log (C.P.Efun q : ℝ)) := h5
    _ ≤ exp (log (q : ℝ) + 4.1 * Lambda13 (C.P.N : ℝ)) :=
        exp_le_exp.2 (by linarith)
    _ = _ := by rw [exp_add, exp_log hq0]; rfl

end PolyCtx

/-- Two coprime positive pairs with vanishing cross product coincide. -/
theorem pair_eq_of_cross_zero {a b a' b' : ℤ} (h1 : 0 < a) (h1' : 0 < a')
    (hg : Int.gcd a b = 1) (hg' : Int.gcd a' b' = 1) (h : b' * a - a' * b = 0) :
    (a, b) = (a', b') := by
  have hcop1 : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.2 hg
  have hcop2 : IsCoprime a' b' := Int.isCoprime_iff_gcd_eq_one.2 hg'
  have hd1 : a ∣ a' := by
    have : a ∣ a' * b := ⟨b', by linarith⟩
    exact hcop1.dvd_of_dvd_mul_right this
  have hd2 : a' ∣ a := by
    have : a' ∣ a * b' := ⟨b, by linarith⟩
    exact hcop2.dvd_of_dvd_mul_right this
  have hae : a = a' := Int.dvd_antisymm h1.le h1'.le hd1 hd2
  have hbe : b = b' := by
    have : a' * b = a' * b' := by
      have h' := h
      rw [hae] at h'
      linarith
    exact mul_left_cancel₀ h1'.ne' this
  rw [hae, hbe]

/-! ### The close-pair pointwise bound -/

namespace PolyCtx

variable (C : PolyCtx)

/-- `0 < m_AP ≤ |Λ|` when `q ∣ Λ ≠ 0`. -/
theorem mAPs_facts (D : NodeData) (w₁ w₂ : ℤ × ℤ) (s : Bool) (hq : 0 < D.q)
    (hql : (D.q : ℤ) ∣ C.lam D w₁ w₂) (h0 : 0 < (C.lam D w₁ w₂).natAbs) :
    0 < C.mAPs D w₁ w₂ s ∧ C.mAPs D w₁ w₂ s ≤ (C.lam D w₁ w₂).natAbs := by
  cases s
  · simp only [PolyCtx.mAPs, PolyCtx.lamS]
    exact ⟨h0, le_rfl⟩
  · simp only [PolyCtx.mAPs, PolyCtx.lamS, ite_true]
    obtain ⟨k, hk⟩ := hql
    have hq0 : (D.q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    have hk' : C.lam D w₁ w₂ / D.q = k := by rw [hk]; exact Int.mul_ediv_cancel_left _ hq0
    have hn : (C.lam D w₁ w₂).natAbs = D.q * k.natAbs := by
      rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
    rw [hk']
    refine ⟨Nat.pos_of_ne_zero fun h => ?_, by rw [hn]; exact Nat.le_mul_of_pos_left _ hq⟩
    rw [hn, h] at h0
    simp at h0

/-- `|Λ| = 3 ∏_t |Δ_t(a₁)| · |b₂a₁ − a₂b₁|`. -/
theorem lam_natAbs_real (D : NodeData) (w₁ w₂ : ℤ × ℤ) :
    ((C.lam D w₁ w₂).natAbs : ℝ) = 3 *
      ((∏ t : Fin D.r, |(D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2| : ℤ) : ℝ) *
        ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℝ) := by
  have h : ((C.lam D w₁ w₂).natAbs : ℤ) = 3 *
      (∏ t : Fin D.r, |(D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2|) *
        ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℤ) := by
    rw [Int.natCast_natAbs, Int.natCast_natAbs]
    unfold PolyCtx.lam
    rw [abs_mul, abs_mul, Finset.abs_prod]
    norm_num
  have := congrArg (fun z : ℤ => (z : ℝ)) h
  simpa using this

end PolyCtx

/-- The numeric hypothesis of `M_pow_mul_le_lam_mul_boxRmin` for `M_q = L_N(1/3, 4.1)`,
`e_L = L_N(1/3, −4.3)`
(from `M_pow_le_lam_mul_boxRmin_numeric`, `M_pair ≥ L_N(1/3, 0.15)`). -/
theorem close_window_num (P : Params) (hL : LargeN P.N)
    (hnum : ∀ r : ℕ, r ≤ (P.J + 1) / 2 →
      8 * (P.Kξ : ℝ) * ((P.Mwed : ℝ) ^ r * (Mpair P.N : ℝ) * (((P.d : ℝ) + 1) * P.Λ0) *
        2 ^ (r + 2)) * exp (65 * P.llN ^ 2) ≤ exp (Lambda13 (P.N : ℝ) / 5)) (r : ℕ)
    (hr : r ≤ (P.J + 1) / 2) :
    8 * (P.Kξ : ℝ) * ((P.Mwed : ℝ) ^ r * L13 P.N 4.1 * (((P.d : ℝ) + 1) * P.Λ0) *
        2 ^ (r + 2)) * L13 P.N (-4.3) ≤ exp (-65 * P.llN ^ 2) := by
  have h := hnum r hr
  set X : ℝ := 8 * (P.Kξ : ℝ) * ((P.Mwed : ℝ) ^ r * (((P.d : ℝ) + 1) * P.Λ0) * 2 ^ (r + 2))
    with hX
  have hX0 : 0 ≤ X := by
    have : 0 ≤ (P.Kξ : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ (P.Λ0 : ℝ) := Nat.cast_nonneg _
    rw [hX]; positivity
  have hMp : L13 P.N (3 / 20) ≤ (Mpair P.N : ℝ) := by
    unfold Mpair; exact Nat.le_ceil _
  have hl15 : 0 < L13 P.N (3 / 20) := exp_pos _
  have hh : X * (Mpair P.N : ℝ) * exp (65 * P.llN ^ 2) ≤ exp (Lambda13 (P.N : ℝ) / 5) := by
    have e : X * (Mpair P.N : ℝ) = 8 * (P.Kξ : ℝ) * ((P.Mwed : ℝ) ^ r * (Mpair P.N : ℝ) *
        (((P.d : ℝ) + 1) * P.Λ0) * 2 ^ (r + 2)) := by rw [hX]; ring
    rw [e]; exact h
  have e1 : 8 * (P.Kξ : ℝ) * ((P.Mwed : ℝ) ^ r * L13 P.N 4.1 * (((P.d : ℝ) + 1) * P.Λ0) *
      2 ^ (r + 2)) * L13 P.N (-4.3) = X * L13 P.N (-0.2) := by
    have : L13 P.N 4.1 * L13 P.N (-4.3) = L13 P.N (-0.2) := by
      unfold L13; rw [← exp_add]; congr 1; ring
    rw [hX, ← this]; ring
  rw [e1]
  have ha : 0 < exp (65 * P.llN ^ 2) := exp_pos _
  have e2 : exp (-65 * P.llN ^ 2) * exp (65 * P.llN ^ 2) = 1 := by
    rw [← exp_add]; norm_num
  refine le_of_mul_le_mul_right ?_ ha
  rw [e2]
  have h1 : X * L13 P.N (3 / 20) * exp (65 * P.llN ^ 2) ≤ exp (Lambda13 (P.N : ℝ) / 5) :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMp hX0) ha.le) hh
  have h2 : L13 P.N (-0.2) = L13 P.N (3 / 20) * L13 P.N (-0.35) := by
    unfold L13; rw [← exp_add]; congr 1; ring
  have h3 : exp (Lambda13 (P.N : ℝ) / 5) * L13 P.N (-0.35) = L13 P.N (-0.15) := by
    unfold L13; rw [← exp_add]; congr 1; ring
  have h4 : L13 P.N (-0.15) ≤ 1 := by
    unfold L13
    refine Real.exp_le_one_iff.2 ?_
    nlinarith [hL.lam]
  have h5 : 0 < L13 P.N (-0.35) := exp_pos _
  calc X * L13 P.N (-0.2) * exp (65 * P.llN ^ 2)
      = (X * L13 P.N (3 / 20) * exp (65 * P.llN ^ 2)) * L13 P.N (-0.35) := by rw [h2]; ring
    _ ≤ exp (Lambda13 (P.N : ℝ) / 5) * L13 P.N (-0.35) :=
        mul_le_mul_of_nonneg_right h1 h5.le
    _ ≤ 1 := by rw [h3]; exact h4

/-- Pure arithmetic of the cap hypothesis of Lemma 3.5(4)(b) for close pairs:
`z₀ e_L ≤ 3 m R` (from `X₀ e_L ≤ H`), `m ≤ 3 E q L_q`, `27 L_q L_m ≤ B G` give
`6 m z₀/(2 m R) ≤ q B E G`. -/
theorem close_cap_alg {m z0 R eL Lm Lq E q B G : ℝ} (hm0 : 0 < m) (hR : 1 ≤ R) (hq : 0 ≤ q)
    (hE : 0 ≤ E) (_hLq : 0 ≤ Lq) (hLm : 0 ≤ Lm) (heL1 : eL ≤ 1) (_heL0 : 0 < eL)
    (hLL : eL * Lm = 1) (hXe : (z0 - m * R) * eL ≤ 2 * m * R) (hmR : m ≤ 3 * E * (q * Lq))
    (hB : 27 * (Lq * Lm) ≤ B * G) : 6 * m * (z0 / (2 * m * R)) ≤ q * B * (E * G) := by
  have hR0 : 0 < R := by linarith
  have hmR0 : 0 ≤ m * R := mul_nonneg hm0.le hR0.le
  have h1 : z0 * eL ≤ 3 * m * R := by
    have := mul_le_mul_of_nonneg_left heL1 hmR0
    linarith
  have h2 : z0 ≤ 3 * m * R * Lm := by
    have := mul_le_mul_of_nonneg_right h1 hLm
    calc z0 = z0 * eL * Lm := by rw [mul_assoc, hLL, mul_one]
      _ ≤ 3 * m * R * Lm := this
  have e : 6 * m * (z0 / (2 * m * R)) = 3 * z0 / R := by
    field_simp; ring
  rw [e, div_le_iff₀ hR0]
  have h3 : m * Lm ≤ 3 * E * (q * Lq) * Lm := mul_le_mul_of_nonneg_right hmR hLm
  have h4 : q * E * (27 * (Lq * Lm)) ≤ q * E * (B * G) :=
    mul_le_mul_of_nonneg_left hB (mul_nonneg hq hE)
  have h5 : 9 * m * Lm ≤ q * E * (27 * (Lq * Lm)) := by linarith
  have h6 : 3 * z0 ≤ R * (9 * m * Lm) := by linarith
  have h7 := mul_le_mul_of_nonneg_left (h5.trans h4) hR0.le
  linarith

/-- **The window bound for close pairs** (PDF p. 37), with the Lemma 3.5(4)(b) hypothesis `h4b`
as an argument: from `X₀ e_L ≤ H`, `H ≤ X₀ e^{-29(ln ln N)²}`,
`m ≤ 3 e^{0.51Λ_{2/3}} q L_N(1/3,4.1)`,
`q B e^{0.52Λ_{2/3}} ≤ (y/2)^{u′+1}` and `ν(z₀) ≤ 2ν`: `avgW ≤ 40 S ν`. -/
theorem close_avg_core {P : Params} (hP : P.Spec) (hL : LargeN P.N)
    (h4b : ∀ y₁ u₀ z₀ R mAP u' : ℕ, APHyp P y₁ u₀ z₀ mAP → 1 ≤ u' → u' ≤ 2 * u₀ → 1 ≤ R →
      let H : ℝ := 2 * mAP * R
      6 * mAP * (z₀ / H) ≤ ((y₁ : ℝ) / 2) ^ (u' + 1) → H ≤ z₀ / 2 →
      avgW y₁ u₀ z₀ mAP R ≤
        20 * sqrt u₀ * (u' + 1) * (3 * (u' + 1) * log y₁) ^ u' * nu z₀ y₁ u₀)
    {y u₀ z₀ m R q u' : ℕ} {ν : ℝ}
    (hA4 : APHyp P y u₀ z₀ m) (hm0 : 0 < m) (hR : 1 ≤ R) (hz0 : 0 < z₀)
    (hXe : APAsymp.X0 z₀ R m * L13 P.N (-4.3) ≤ APAsymp.H m R)
    (hHX : APAsymp.H m R ≤ APAsymp.X0 z₀ R m * exp (-29 * P.llN ^ 2))
    (hmR : (m : ℝ) ≤ 3 * exp (0.51 * Lambda23 (P.N : ℝ)) * ((q : ℝ) * L13 P.N 4.1))
    (hu1 : 1 ≤ u') (hnum1 : u' ≤ 2 * u₀)
    (hnum2 : (q : ℝ) * P.B * exp (0.52 * Lambda23 (P.N : ℝ)) ≤ ((y : ℝ) / 2) ^ (u' + 1))
    (hnuz : nu (z₀ : ℝ) y u₀ ≤ 2 * ν) (hx : exp (-27 * P.llN ^ 2) ≤ 1 / 100) :
    avgW y u₀ z₀ m R ≤ 40 * (sqrt (u₀ : ℝ) * ((u' : ℝ) + 1) *
      (3 * ((u' : ℝ) + 1) * log (y : ℝ)) ^ u') * ν := by
  obtain ⟨-, h2y, -, -⟩ := Params.Admissible.facts hP hL hA4.1
  have hy1 : (1 : ℝ) ≤ y := le_trans (by norm_num) h2y
  have hly0 : 0 ≤ log (y : ℝ) := Real.log_nonneg hy1
  have hS0 : 0 ≤ sqrt (u₀ : ℝ) * ((u' : ℝ) + 1) *
      (3 * ((u' : ℝ) + 1) * log (y : ℝ)) ^ u' := by positivity
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm0r : (0 : ℝ) < m := by exact_mod_cast hm0
  have hz0r : (0 : ℝ) < z₀ := by exact_mod_cast hz0
  have hXe' : ((z₀ : ℝ) - m * R) * L13 P.N (-4.3) ≤ 2 * m * R := by
    unfold APAsymp.X0 APAsymp.H at hXe; exact hXe
  have hHX' : 2 * (m : ℝ) * R ≤ ((z₀ : ℝ) - m * R) * exp (-29 * P.llN ^ 2) := by
    unfold APAsymp.X0 APAsymp.H at hHX; exact hHX
  have heL1 : L13 P.N (-4.3) ≤ 1 := by
    unfold L13; exact Real.exp_le_one_iff.2 (by linarith only [hL.lam])
  have heL0 : 0 < L13 P.N (-4.3) := exp_pos _
  have hL43 : L13 P.N (-4.3) * L13 P.N 4.3 = 1 := by
    unfold L13; rw [← exp_add]; norm_num
  have hBlog : 18 * Lambda13 (P.N : ℝ) - 20 ≤ log (P.B : ℝ) := (Params.B_log hP hL).1
  have hB0 : (0 : ℝ) < P.B := (Params.B_log hP hL).2.2
  have hBge : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ P.B := by
    calc _ ≤ exp (log (P.B : ℝ)) := exp_le_exp.2 hBlog
      _ = _ := exp_log hB0
  have h27' : 27 * (L13 P.N 4.1 * L13 P.N 4.3) ≤
      (P.B : ℝ) * exp (0.01 * Lambda23 (P.N : ℝ)) := by
    have h1 : (27 : ℝ) ≤ exp 4 := by linarith [exp_four_ge]
    have h2 : 1 ≤ exp (0.01 * Lambda23 (P.N : ℝ)) := by
      refine one_le_exp ?_
      have : 0 ≤ Lambda23 (P.N : ℝ) := by
        obtain ⟨-, e2⟩ := hL.scales
        rw [e2]; exact mul_nonneg (by linarith only [hL.U]) (by linarith only [hL.lam])
      positivity
    have e1 : L13 P.N 4.1 * L13 P.N 4.3 = L13 P.N 8.4 := by
      unfold L13; rw [← exp_add]; congr 1; ring
    have hl := hL.lam
    rw [e1]
    calc 27 * L13 P.N 8.4 ≤ exp 4 * L13 P.N 8.4 :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = exp (4 + 8.4 * Lambda13 (P.N : ℝ)) := by unfold L13; rw [← exp_add]
      _ ≤ exp (18 * Lambda13 (P.N : ℝ) - 20) := exp_le_exp.2 (by linarith)
      _ ≤ P.B := hBge
      _ = (P.B : ℝ) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hB0.le
  have hcap : 6 * (m : ℝ) * ((z₀ : ℝ) / (2 * m * R)) ≤ ((y : ℝ) / 2) ^ (u' + 1) := by
    have h := close_cap_alg hm0r hRr (Nat.cast_nonneg _) (exp_pos _).le (exp_pos _).le
      (exp_pos _).le heL1 heL0 hL43 hXe' hmR h27'
    have e2 : exp (0.52 * Lambda23 (P.N : ℝ)) =
        exp (0.51 * Lambda23 (P.N : ℝ)) * exp (0.01 * Lambda23 (P.N : ℝ)) := by
      rw [← exp_add]; congr 1; ring
    rw [e2] at hnum2
    exact h.trans hnum2
  have hHz : 2 * (m : ℝ) * R ≤ z₀ / 2 := by
    have h29 : exp (-29 * P.llN ^ 2) ≤ 1 / 2 := by
      have : exp (-29 * P.llN ^ 2) ≤ exp (-27 * P.llN ^ 2) :=
        exp_le_exp.2 (by have := sq_nonneg P.llN; linarith only [this])
      linarith only [this, hx]
    have hmR0 : 0 ≤ (m : ℝ) * R := mul_nonneg hm0r.le (by linarith only [hRr])
    have hX0 : (z₀ : ℝ) - m * R ≤ z₀ := by linarith only [hmR0]
    have h30 := mul_le_mul_of_nonneg_right hX0 (exp_pos (-29 * P.llN ^ 2)).le
    have h31 := mul_le_mul_of_nonneg_left h29 hz0r.le
    linarith only [hHX', h30, h31]
  have hb := h4b y u₀ z₀ R m u' hA4 hu1 hnum1 hR hcap hHz
  refine hb.trans ?_
  have h1 := mul_le_mul_of_nonneg_left hnuz (show (0 : ℝ) ≤ 20 * (sqrt (u₀ : ℝ) *
    ((u' : ℝ) + 1) * (3 * ((u' : ℝ) + 1) * log (y : ℝ)) ^ u') by positivity)
  linarith only [h1]

/-- Final arithmetic of the close-pair pointwise bound. -/
theorem close_final_alg {x L97 ν Sx K34 K35 hb : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 100)
    (hL97 : L97 ≤ 1) (hν97 : L97 ≤ ν) (hν0 : 0 ≤ ν) (hS0 : 0 ≤ Sx)
    (hS80 : 80 * Sx ≤ K34) (hK34 : 1 ≤ K34) (hK35 : 2 * K34 ≤ K35)
    (hup : hb ≤ 40 * Sx * ν * (1 + x * L97 / 40 + x / 10) + x * L97 / 40) :
    hb ≤ K35 * ν := by
  have hη1 : x * L97 / 40 ≤ x * ν / 40 := by
    have := mul_le_mul_of_nonneg_left hν97 hx0
    linarith only [this]
  have hη2 : x * ν / 40 ≤ ν / 4000 := by
    have := mul_le_mul_of_nonneg_right hx1 hν0
    linarith only [this]
  have hη3 : x * L97 / 40 ≤ 1 / 4000 := by
    have := mul_le_mul_of_nonneg_left hL97 hx0
    linarith only [this, hx1]
  have hfac : 1 + x * L97 / 40 + x / 10 ≤ 6 / 5 := by linarith only [hη3, hx1]
  have hSν : 0 ≤ 40 * Sx * ν := by positivity
  have h1 : 40 * Sx * ν * (1 + x * L97 / 40 + x / 10) ≤ 48 * (Sx * ν) := by
    have := mul_le_mul_of_nonneg_left hfac hSν
    linarith only [this]
  have h2 : 48 * (Sx * ν) ≤ (3 / 5) * (K34 * ν) := by
    have := mul_le_mul_of_nonneg_right hS80 hν0
    linarith only [this]
  have h3 := mul_le_mul_of_nonneg_right hK35 hν0
  have h4 := mul_le_mul_of_nonneg_right hK34 hν0
  linarith only [hup, h1, h2, h3, h4, hη1, hη2, hν0]

/-- **Close pairs, pointwise** (PDF p. 37): for `c̃ ∈ U_s ∩ B̃_mid` the box average along the
shift of `a₂` of `g_s(f(a₁))` is `≤ L_N(1/3,0.035)ν_s(a₁)`. Lemma 3.5(4)(b) with
`u′ = ⌈0.52Λ_{2/3}(N)/ln(y_{s,a₁}/2)⌉ + 3` on the windows `R ∈ [R_min, R_n]`
(`ap_window_hyps_of_mem_sl_Bmid` with `e_L = L_N(1/3,−4.3)`, `M_pow_mul_le_lam_mul_boxRmin` with
`M_q = L_N(1/3,4.1)` since
`E_q² ≤ q L_N(1/3,4.1) ≤ |b₂a₁−a₂b₁| L_N(1/3,4.1)`), `box_window` with `lo = 0`
(`bx_pt_up`), and the numerics `close_num`, `prodΔ_le` (`ln m ≤ 0.51Λ_{2/3} + ln q + ...`). -/
theorem boxAvg_gs_le_of_classB (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w₂ ∈ A, ∀ w₁ ∈ P.classB D.anc A w₂, ∀ s : Bool,
      ∀ c ∈ C.sl D s ∩ C.Bmid,
        C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D))
            (fun c' => C.gs D w₁ s (C.f c' w₁.1 w₁.2)) c ≤ L13 P.N 0.035 * C.νs D w₁ s := by
  classical
  refine (((ap_window_hyps_of_mem_sl_Bmid hC).and (M_pow_mul_le_lam_mul_boxRmin.and
    (M_pow_le_lam_mul_boxRmin_numeric.and (box_shift_numeric.and (boxW0_bounds.and
    (gU_gV_mem_Icc.and ((latBoxPrim_card_ν_tn_bounds hC).and
        ((lemma_3_5_4b hC.pnt hC.brunTitchmarsh).and
    ((abs_nu_sub_nu_le hC.pnt hC.brunTitchmarsh).and (exp_neg_llN_sq_small.and
    lam_bounds)))))))))).and lemma_2_8_3).mono ?_
  rintro P hP ⟨⟨hap, hwl, ⟨-, hnum⟩, ⟨hL, h27, h32, -, -, h7⟩, hbp, hgUV, hnu, h4b, hcont,
    ⟨-, hs2, -⟩, hlsz⟩, -, hch⟩ C hCP D A hset w₂ hw₂ w₁ hw₁ s c hc
  subst hCP
  have hset' := hset
  -- membership in class B
  obtain ⟨hw₁e, hw₁cl⟩ := Finset.mem_filter.1 (show w₁ ∈ (A.erase w₂).filter _ from hw₁)
  have hw₁A : w₁ ∈ A := (Finset.mem_erase.1 hw₁e).2
  have hw₁ne : w₁ ≠ w₂ := (Finset.mem_erase.1 hw₁e).1
  obtain ⟨hHyp, hGb, hNH, hneS, hneO, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨hj, hqp, hqb, hqexc, hrq, hns, hr, hall, hstep, hlast, hnq⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  have hE1 := C.ev_Efun_pos hP hL hBq hqQ
  have hmem : ∀ w ∈ A, w ∈ C.P.latBoxPrim D.q D.rq ∧
      Int.gcd (w.1 * C.g₁ - w.2 * C.g₀) C.N = 1 := by
    intro w hw
    have h1 := hcl.1 hw
    unfold Params.A0clean at h1
    have h2 := (Finset.mem_filter.1 h1).1
    unfold Params.Aalg at h2
    have h3 := Finset.mem_filter.1 h2
    exact ⟨h3.1, h3.2.1⟩
  have hBqA : ∀ w ∈ A, w ∈ C.P.Bq D.q := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw).1).1).1
  have hcoord : ∀ w ∈ A, 1 ≤ w.1 ∧ 1 ≤ w.2 ∧ w.2 ≤ w.1 ∧ Int.gcd w.1 w.2 = 1 := by
    intro w hw
    have h := hmem w hw
    have hg1 : Int.gcd w.1 w.2 = 1 := (Finset.mem_filter.1 h.1).2
    obtain ⟨b1, b2, b3, b4⟩ := C.ev_box_ints (hBqA w hw)
    exact ⟨by omega, by omega, by omega, hg1⟩
  have hlatw : ∀ w ∈ A, (D.q : ℤ) ∣ w.1 - (D.rq : ℤ) * w.2 := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hmem w hw).1).1).2
  obtain ⟨hn, hn1⟩ := C.box_n hP hL D hr
  obtain ⟨hpar1, hpar2, hpar3, hpar4, -⟩ := hbp C rfl D A hset' w₁ hw₁A w₂ hw₂
  obtain ⟨ha1, hb1, hba1, hab1⟩ := hcoord w₁ hw₁A
  obtain ⟨ha2, hb2, hba2, hab2⟩ := hcoord w₂ hw₂
  have hqpos : 0 < D.q := hqp.pos
  have hq0 : (D.q : ℤ) ≠ 0 := by exact_mod_cast hqp.ne_zero
  -- the cross product
  have hcross0 : w₂.2 * w₁.1 - w₂.1 * w₁.2 ≠ 0 := by
    intro h0
    have := pair_eq_of_cross_zero (a := w₁.1) (b := w₁.2) (a' := w₂.1) (b' := w₂.2)
      (by omega) (by omega) hab1 hab2 h0
    exact hw₁ne (Prod.ext (congrArg Prod.fst this) (congrArg Prod.snd this))
  have hql : (D.q : ℤ) ∣ C.lam D w₁ w₂ := by
    unfold PolyCtx.lam
    refine dvd_mul_of_dvd_right ?_ _
    have h1 := hlatw w₁ hw₁A
    have h2 := hlatw w₂ hw₂
    have : w₂.2 * w₁.1 - w₂.1 * w₁.2 =
        w₂.2 * (w₁.1 - (D.rq : ℤ) * w₁.2) - w₁.2 * (w₂.1 - (D.rq : ℤ) * w₂.2) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  have hqcr : (D.q : ℤ) ∣ w₂.2 * w₁.1 - w₂.1 * w₁.2 := by
    have h1 := hlatw w₁ hw₁A
    have h2 := hlatw w₂ hw₂
    have : w₂.2 * w₁.1 - w₂.1 * w₁.2 =
        w₂.2 * (w₁.1 - (D.rq : ℤ) * w₁.2) - w₁.2 * (w₂.1 - (D.rq : ℤ) * w₂.2) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  have hqle : (D.q : ℝ) ≤ ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℝ) := by
    have h1 : (D.q : ℤ) ≤ |w₂.2 * w₁.1 - w₂.1 * w₁.2| :=
      Int.le_of_dvd (abs_pos.2 hcross0) ((dvd_abs _ _).2 hqcr)
    have h2 : ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℤ) = |w₂.2 * w₁.1 - w₂.1 * w₁.2| :=
      Int.natCast_natAbs _
    have : (D.q : ℤ) ≤ ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℤ) := by rw [h2]; exact h1
    exact_mod_cast this
  -- the window hypothesis
  have hEsq : (C.P.Efun D.q : ℝ) ^ 2 ≤ ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℝ) * L13 C.P.N 4.1 :=
    (C.Efun_sq_le hP hL hBq hqQ).trans
      (mul_le_mul_of_nonneg_right hqle (exp_pos _).le)
  have hlow := hwl C rfl D A hset' w₁ hw₁A w₂ hw₂ (L13 C.P.N 4.1) (L13 C.P.N (-4.3))
    (exp_pos _) (exp_pos _) hEsq (fun r hr' => close_window_num C.P hL hnum r hr')
  obtain ⟨hZpos, hclose, hzero, hAP⟩ := hap C rfl D A hset' w₁ hw₁A w₂ hw₂ hcross0
    (L13 C.P.N (-4.3)) (exp_pos _) hlow s c hc
  obtain ⟨hcS, hcM⟩ := Finset.mem_inter.1 hc
  obtain ⟨hlam0, -, -⟩ := hlsz C rfl D A hset' w₁ hw₁A w₂ hw₂ hcross0
  obtain ⟨hm0, hmle⟩ := C.mAPs_facts D w₁ w₂ s hqpos hql hlam0
  -- sizes
  have hll : (105 : ℝ) ≤ C.P.llN := hL.loglog
  have hΛ := hL.lam
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have hMpair1 : (1 : ℝ) ≤ Mpair C.P.N := by
    unfold Mpair
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (exp_pos _)).ne'
  have hcr1 : ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℝ) ≤ (C.P.Efun D.q : ℝ) ^ 2 := by
    have h := hw₁cl
    have e : w₂.2 * w₁.1 - w₁.2 * w₂.1 = w₂.2 * w₁.1 - w₂.1 * w₁.2 := by ring
    rw [e] at h
    have hE2 : (0 : ℝ) ≤ (C.P.Efun D.q : ℝ) ^ 2 := by positivity
    have : (C.P.Efun D.q : ℝ) ^ 2 / Mpair C.P.N ≤ (C.P.Efun D.q : ℝ) ^ 2 :=
      div_le_self hE2 hMpair1
    exact (le_of_lt h).trans this
  have hcr2 : ((w₂.2 * w₁.1 - w₂.1 * w₁.2).natAbs : ℝ) ≤ (D.q : ℝ) * L13 C.P.N 4.1 :=
    hcr1.trans (C.Efun_sq_le hP hL hBq hqQ)
  have hprod := C.prodΔ_le hP hL hch hNH' (hBqA w₁ hw₁A)
  have hprod0 : 0 ≤ ((∏ t : Fin D.r, |(D.astar t).2 * w₁.1 - (D.astar t).1 * w₁.2| : ℤ) : ℝ) := by
    exact_mod_cast Finset.prod_nonneg fun t _ => abs_nonneg _
  have hmR : (C.mAPs D w₁ w₂ s : ℝ) ≤ 3 * exp (0.51 * Lambda23 (C.P.N : ℝ)) *
      ((D.q : ℝ) * L13 C.P.N 4.1) := by
    have h1 : (C.mAPs D w₁ w₂ s : ℝ) ≤ ((C.lam D w₁ w₂).natAbs : ℝ) := by exact_mod_cast hmle
    rw [C.lam_natAbs_real D w₁ w₂] at h1
    refine h1.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hprod (by norm_num)) hcr2
      (Nat.cast_nonneg _) (by positivity)
  -- the tuned parameters
  obtain ⟨hTu1, hTu2, hTy1, hTy2, hTy3, hTu4, -⟩ := C.tn_good hP hL hNH' (hBqA w₁ hw₁A) s
  have hu10 : (10 : ℝ) ≤ ((C.tn D w₁ s).1 : ℝ) := (le_max_left _ _).trans hTu1
  have hu30 : Ups (C.P.N : ℝ) / 30 ≤ ((C.tn D w₁ s).1 : ℝ) := (le_max_right _ _).trans hTu1
  obtain ⟨hnum1, hnum2, hnum3⟩ := close_num hP hL hj hqb hu10 hu30 hTu4 hTy1 hTy2 hTy3
  set u' := closeU (C.P.N : ℝ) (C.tn D w₁ s).2 with hu'
  set Sx : ℝ := sqrt ((C.tn D w₁ s).1 : ℝ) * ((u' : ℝ) + 1) *
    (3 * ((u' : ℝ) + 1) * log ((C.tn D w₁ s).2 : ℝ)) ^ u' with hSx
  obtain ⟨hadm, hXpos, hlogX, hyc, hy100⟩ := (hnu C rfl D A hset').2.2 w₁ (hmem w₁ hw₁A).1 s
  have hS0 : 0 ≤ Sx := by
    have : 0 ≤ log ((C.tn D w₁ s).2 : ℝ) := by
      refine log_nonneg ?_
      have h1 : (2 : ℝ) ^ 100 ≤ ((C.tn D w₁ s).2 : ℝ) := by
        exact_mod_cast hy100
      exact le_trans (by norm_num) h1
    rw [hSx]; positivity
  have hν0 := C.νs_nonneg D w₁ s
  set ν := C.νs D w₁ s with hν
  have hν97 : L13 C.P.N (-0.97) ≤ ν := by
    have := (hnu C rfl D A hset').2.1 w₁ (hmem w₁ hw₁A).1
    cases s
    · exact this.2
    · exact this.1
  -- `ν(z₀) ≤ 2ν`
  have hz0Z : (((C.Z0c D w₁ s c).toNat : ℕ) : ℤ) = C.Z0c D w₁ s c :=
    Int.toNat_of_nonneg hZpos.le
  have hz0R : (((C.Z0c D w₁ s c).toNat : ℕ) : ℝ) = (C.Z0c D w₁ s c : ℝ) := by
    exact_mod_cast hz0Z
  have hz0pos : (0 : ℝ) < (((C.Z0c D w₁ s c).toNat : ℕ) : ℝ) := by
    rw [hz0R]; exact_mod_cast hZpos
  have hnuz : nu ((((C.Z0c D w₁ s c).toNat : ℕ) : ℝ)) (C.tn D w₁ s).2 (C.tn D w₁ s).1 ≤ 2 * ν := by
    have h2 := hcont _ _ hadm _ hXpos (hlogX.trans (by norm_num)) _ hclose
    rw [← C.νs_eq D w₁ s] at h2
    have h3 := (abs_le.1 h2).2
    have h4 : exp (-28 * C.P.llN ^ 2) ≤ 1 := by
      have : exp (-28 * C.P.llN ^ 2) ≤ exp 0 :=
        exp_le_exp.2 (by have := sq_nonneg C.P.llN; linarith only [this])
      simpa using this
    have h5 := mul_le_mul_of_nonneg_right h4 hν0
    have hνdef : ν = C.νs D w₁ s := rfl
    linarith only [h3, h5, hνdef]
  -- box parameters
  have hW0 : 1 ≤ C.boxW0 D w₂ := by
    have : (1 : ℝ) ≤ C.boxW0 D w₂ := (one_le_exp (by positivity)).trans hpar1
    exact_mod_cast this
  have hCb1 : (1 : ℤ) ≤ max |w₁.1| |w₁.2| :=
    le_max_of_le_left (by rw [abs_of_nonneg (by omega)]; exact ha1)
  have hCb1r : (1 : ℝ) ≤ ((max |w₁.1| |w₁.2| : ℤ) : ℝ) := by exact_mod_cast hCb1
  set Cb : ℝ := ((max |w₁.1| |w₁.2| : ℤ) : ℝ) with hCb
  set W₀ : ℕ := C.boxW0 D w₂ with hW₀
  have hW0r : (1 : ℝ) ≤ W₀ := by exact_mod_cast hW0
  have hCbn : (1 : ℝ) ≤ Cb ^ C.boxN D := one_le_pow₀ hCb1r
  have hYpos : 0 < Cb ^ C.boxN D := by linarith only [hCbn]
  have hWpos : (0 : ℝ) < W₀ := by linarith only [hW0r]
  have hRminle : (C.boxRmin D w₁ w₂ : ℝ) ≤
      exp (-32 * C.P.llN ^ 2) * ((W₀ : ℝ) * Cb ^ C.boxN D) := by
    have h := Nat.floor_le (show 0 ≤ exp (-32 * C.P.llN ^ 2) * (W₀ : ℝ) * Cb ^ C.boxN D by
      positivity)
    calc (C.boxRmin D w₁ w₂ : ℝ) ≤ exp (-32 * C.P.llN ^ 2) * (W₀ : ℝ) * Cb ^ C.boxN D := h
      _ = _ := by ring
  have hone : 1 ≤ exp (-32 * C.P.llN ^ 2) * ((W₀ : ℝ) * Cb ^ C.boxN D) := by
    have h1 : exp (32 * C.P.llN ^ 2) ≤ (W₀ : ℝ) * Cb ^ C.boxN D := by
      calc exp (32 * C.P.llN ^ 2) ≤ W₀ := hpar1
        _ = (W₀ : ℝ) * 1 := (mul_one _).symm
        _ ≤ (W₀ : ℝ) * Cb ^ C.boxN D := mul_le_mul_of_nonneg_left hCbn hWpos.le
    have h2 : exp (-32 * C.P.llN ^ 2) * exp (32 * C.P.llN ^ 2) = 1 := by
      rw [← exp_add, show (-32 * C.P.llN ^ 2 + 32 * C.P.llN ^ 2 : ℝ) = 0 by ring, exp_zero]
    calc (1 : ℝ) = exp (-32 * C.P.llN ^ 2) * exp (32 * C.P.llN ^ 2) := h2.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
  have hRmin1 : 1 ≤ C.boxRmin D w₁ w₂ := by
    have h : (1 : ℝ) ≤ exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) *
        ((max |w₁.1| |w₁.2| : ℤ) : ℝ) ^ C.boxN D := by
      have e : exp (-32 * C.P.llN ^ 2) * ((W₀ : ℝ) * Cb ^ C.boxN D) =
          exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) *
            ((max |w₁.1| |w₁.2| : ℤ) : ℝ) ^ C.boxN D := by ring
      rw [← e]; exact hone
    unfold PolyCtx.boxRmin
    exact Nat.le_floor (by rw [Nat.cast_one]; exact h)
  have hx1 : exp (-27 * C.P.llN ^ 2) ≤ 1 / 100 := h27
  have hu1 : 1 ≤ u' := by rw [hu']; unfold closeU; omega
  obtain ⟨hQ, -⟩ := bx_Q_alg (x := exp (-27 * C.P.llN ^ 2)) hWpos hYpos hRminle hone
    (by linarith only [h32])
  have hεP : 9 * (C.boxN D : ℝ) * ((C.boxN D : ℝ) + 1) * Cb / W₀ ≤
      exp (-27 * C.P.llN ^ 2) * L13 C.P.N (-0.97) / 40 := by
    have h1 := hpar3
    linarith only [h1, h7]
  have hg : ∀ m, C.gs D w₁ s m ∈ Set.Icc (0 : ℝ) 1 := by
    have hgg := hgUV C rfl D A hset' w₁ hw₁A
    intro m
    cases s
    · exact hgg.2 m
    · exact hgg.1 m
  have hqf : s = true → (D.q : ℤ) ∣ C.f c w₁.1 w₁.2 := by
    intro hs'
    subst hs'
    exact C.sl_dvd D hcS (hmem w₁ hw₁A).1
  -- the window bound
  have hav : ¬ ((D.q : ℤ) ∣ C.Z0c D w₁ s c ∧ (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ)) →
      ∀ R ∈ Finset.Icc (C.boxRmin D w₁ w₂) (C.boxRn D w₁ w₂),
        avgW (C.tn D w₁ s).2 (C.tn D w₁ s).1 (C.Z0c D w₁ s c).toNat (C.mAPs D w₁ w₂ s) R ≤
          40 * Sx * ν := by
    intro hnb R hR
    obtain ⟨hR1, hR2⟩ := Finset.mem_Icc.1 hR
    obtain ⟨hA4, -, -, hXe, hHX⟩ := hAP hnb R hR
    exact close_avg_core hP hL h4b hA4 hm0 (le_trans hRmin1 hR1)
      (by exact_mod_cast hz0pos) hXe hHX hmR hu1 hnum1 hnum2 hnuz hx1
  -- assemble
  have hΛ0 : 0 ≤ Lambda13 (C.P.N : ℝ) := by linarith only [hΛ]
  have hL97 : L13 C.P.N (-0.97) ≤ 1 := by
    unfold L13; exact Real.exp_le_one_iff.2 (by linarith only [hΛ0])
  have hup := C.bx_pt_up D w₁ w₂ s c (Rn := C.boxRn D w₁ w₂) (Rmin := C.boxRmin D w₁ w₂)
    (hi := 40 * Sx * ν) (Cb := Cb) (ρ' := exp (-27 * C.P.llN ^ 2) / 10)
    (η' := exp (-27 * C.P.llN ^ 2) * L13 C.P.N (-0.97) / 40)
    hn hn1 (by omega) (by omega) hab1 hpar2 rfl hpar4 hCb hq0 hqf hql hg
    (mul_nonneg (by linarith only [hS0]) hν0) (by positivity)
    (div_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) (by norm_num)) hZpos hzero hav hQ hεP
  have hK34 : 1 ≤ L13 C.P.N 0.034 := by
    unfold L13; exact one_le_exp (by linarith only [hΛ0])
  have hK35 : 2 * L13 C.P.N 0.034 ≤ L13 C.P.N 0.035 := by
    have e : L13 C.P.N 0.035 = L13 C.P.N 0.034 * exp (0.001 * Lambda13 (C.P.N : ℝ)) := by
      unfold L13; rw [← exp_add]; congr 1; ring
    have h2 : (2 : ℝ) ≤ exp (0.001 * Lambda13 (C.P.N : ℝ)) := by
      have := add_one_le_exp (0.001 * Lambda13 (C.P.N : ℝ))
      linarith only [this, hΛ]
    rw [e]
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ L13 C.P.N 0.034 by linarith only [hK34])
    linarith only [this]
  have hS80 : 80 * Sx ≤ L13 C.P.N 0.034 := by
    have e : 80 * Sx = 80 * sqrt (((C.tn D w₁ s).1 : ℕ) : ℝ) * ((u' : ℝ) + 1) *
        (3 * ((u' : ℝ) + 1) * log (((C.tn D w₁ s).2 : ℕ) : ℝ)) ^ u' := by
      rw [hSx]; ring
    rw [e]; exact hnum3
  exact close_final_alg hx0 hx1 hL97 hν97 hν0 hS0 hS80 hK34 hK35 hup

/-- **Close pairs, one side** (PDF p. 37): Lemma 3.5(4)(b) with
`u′ = ⌈0.52Λ_{2/3}(N)/ln(y_{s,a₁}/2)⌉ + 3` along the box shift of `a₂` gives, for
`0 < |b₂a₁ − a₂b₁| < E_q²/M_pair`,
`E_{U_s}[·_{a₁}·_{a₂}] ≤ L_N(1/3,0.04) ν_s(a₁) E_{U_s}[·_{a₂}] + 3L_N(1/3,−5)`
(the two sides multiply to the paper's `L_N(1/3,0.08)`). Assembled from the pointwise bound
`boxAvg_gs_le_of_classB` (the box shift of `a₂`, as in `E0_gs_mul_le_of_APAdmissible`).

As in the paper: the moment is proved under `P₀` and carried to `P_Lap` by one additive
application of Lemma 4.2(3)(c) at the end of the proof (PDF p. 38, "preserving every stated
inequality"; the transfer error there is additive). The additive `3L_N(1/3,−5)` is the box-shift
error of `E0_gs_mul_le_of_APAdmissible`, the tail the paper writes as `+2L_N(1/3,−5)` on this
single-side
second moment (PDF p. 36); it is absorbed in the aggregate sum of `lemma_4_4_1`. A purely
multiplicative form would be a strengthening beyond the paper, not a return to it. -/
theorem E0_gs_mul_le_of_classB (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w₂ ∈ A, ∀ w₁ ∈ P.classB D.anc A w₂, ∀ s : Bool,
      C.E0 (C.sl D s) (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2) * C.gs D w₂ s (C.f c w₂.1 w₂.2)) ≤
        L13 P.N 0.04 * C.νs D w₁ s * C.E0 (C.sl D s) (fun c => C.gs D w₂ s (C.f c w₂.1 w₂.2)) +
          3 * L13 P.N (-5) := by
  refine ((boxAvg_gs_le_of_classB hC).and (boxδ_mem_Ls_fixes_f.and (exists_E0_sl_boxAvg_bounds.and
    (Z0_sl_pos_and_tails_le.and (box_shift_numeric.and gU_gV_mem_Icc))))).mono ?_
  rintro P hP ⟨hpt, hleg, hsm, htail, ⟨hL, h27, h32, h1000, h5, h7⟩, hgUV⟩ C hCP D A hset w₂ hw₂
    w₁ hw₁ s
  subst hCP
  have hset' := hset
  have hw₁A : w₁ ∈ A :=
    (Finset.mem_erase.1 (Finset.mem_filter.1 (show w₁ ∈ (A.erase w₂).filter _ from hw₁)).1).2
  obtain ⟨hZpos, htmid, htlinf⟩ := htail C rfl D A hset' s
  have hgg1 := hgUV C rfl D A hset' w₁ hw₁A
  have hgg2 := hgUV C rfl D A hset' w₂ hw₂
  have hΦ1 : ∀ c, C.gs D w₁ s (C.f c w₁.1 w₁.2) ∈ Set.Icc (0 : ℝ) 1 := by
    intro c; cases s
    · exact hgg1.2 _
    · exact hgg1.1 _
  have hΦ2 : ∀ c, C.gs D w₂ s (C.f c w₂.1 w₂.2) ∈ Set.Icc (0 : ℝ) 1 := by
    intro c; cases s
    · exact hgg2.2 _
    · exact hgg2.1 _
  have hΦ12 : ∀ c, C.gs D w₁ s (C.f c w₁.1 w₁.2) * C.gs D w₂ s (C.f c w₂.1 w₂.2) ∈
      Set.Icc (0 : ℝ) 1 := fun c => Icc01_mul (hΦ1 c) (hΦ2 c)
  obtain ⟨hlegit, -, -, -⟩ := hleg C rfl D A hset' w₂ hw₂ s
  obtain ⟨el, hel0, hel, hm1, hm2⟩ := hsm C rfl D A hset' w₂ hw₂ s _ hΦ12
  have hν0 := C.νs_nonneg D w₁ s
  have hel' : el ≤ 1 / 100 := by
    have := exp_pos (-32 * C.P.llN ^ 2)
    linarith
  have hε50 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have hUB : C.sl D s ⊆ C.Bt := by
    intro c hc
    cases s
    · rw [PolyCtx.sl_false] at hc
      exact (Finset.mem_filter.1 hc).1
    · rw [PolyCtx.sl_true] at hc
      exact (Finset.mem_filter.1 hc).1
  have hfac : ∀ c, C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D))
      (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2) * C.gs D w₂ s (C.f c w₂.1 w₂.2)) c =
      C.gs D w₂ s (C.f c w₂.1 w₂.2) * C.boxAvg (C.boxN D) (C.boxW0 D w₂)
        (C.boxδ D w₂ (C.boxN D)) (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2)) c := by
    intro c
    unfold PolyCtx.boxAvg
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    show C.gs D w₁ s (C.f (c + C.boxδ D w₂ (C.boxN D) x) w₁.1 w₁.2) *
        C.gs D w₂ s (C.f (c + C.boxδ D w₂ (C.boxN D) x) w₂.1 w₂.2) =
      C.gs D w₂ s (C.f c w₂.1 w₂.2) *
        C.gs D w₁ s (C.f (c + C.boxδ D w₂ (C.boxN D) x) w₁.1 w₁.2)
    rw [(hlegit x hx).2.2 c]
    ring
  have hAB : ∀ c ∈ C.sl D s, c ∈ C.Bmid → C.boxAvg (C.boxN D) (C.boxW0 D w₂)
      (C.boxδ D w₂ (C.boxN D)) (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2) *
        C.gs D w₂ s (C.f c w₂.1 w₂.2)) c ≤
      (fun c => L13 C.P.N 0.035 * C.νs D w₁ s *
        C.gs D w₂ s (C.f c w₂.1 w₂.2)) c := by
    intro c hc hcB
    have hcm : c ∈ C.sl D s ∩ C.Bmid := Finset.mem_inter.2 ⟨hc, hcB⟩
    rw [hfac c]
    have h := hpt C rfl D A hset' w₂ hw₂ w₁ hw₁ s c hcm
    have h2 := (hΦ2 c).1
    nlinarith [mul_le_mul_of_nonneg_left h h2]
  have hA1 : ∀ c, C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D))
      (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2) * C.gs D w₂ s (C.f c w₂.1 w₂.2)) c ≤ 1 :=
    fun c => (C.boxAvg_mem (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D)) hΦ12 c).2
  have hB0 : ∀ c, 0 ≤ (fun c => L13 C.P.N 0.035 * C.νs D w₁ s *
      C.gs D w₂ s (C.f c w₂.1 w₂.2)) c := fun c => by
    have h := (hΦ2 c).1
    exact mul_nonneg (mul_nonneg (exp_pos _).le hν0) h
  have hgl := C.E0_good_le C.Bmid hUB hAB hA1 hB0
  have hBE : C.E0 (C.sl D s) (fun c => L13 C.P.N 0.035 * C.νs D w₁ s *
      C.gs D w₂ s (C.f c w₂.1 w₂.2)) =
      L13 C.P.N 0.035 * C.νs D w₁ s *
        C.E0 (C.sl D s) (fun c => C.gs D w₂ s (C.f c w₂.1 w₂.2)) :=
    C.E0_const_mul _ _ _
  rw [hBE] at hgl
  have hP0 : C.P0 (C.sl D s) (C.Bt \ C.Bmid) ≤ L13 C.P.N (-5) := by
    refine C.P0_sub_le hZpos htmid ?_
    intro c hc
    obtain ⟨hcU, hcB⟩ := Finset.mem_inter.1 hc
    exact Finset.mem_sdiff.2 ⟨hcU, (Finset.mem_sdiff.1 hcB).2⟩
  have hLam : 0 < Lambda13 (C.P.N : ℝ) := by have := hL.lam; linarith
  have hK : exp el * L13 C.P.N 0.035 ≤ L13 C.P.N 0.04 := by
    have h1 : exp el ≤ L13 C.P.N 0.005 := by
      unfold L13
      refine exp_le_exp.2 ?_
      have := hL.lam
      nlinarith
    calc exp el * L13 C.P.N 0.035 ≤ L13 C.P.N 0.005 * L13 C.P.N 0.035 :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = L13 C.P.N 0.04 := by rw [L13_mul]; norm_num
  have hKν : exp el * (L13 C.P.N 0.035 * C.νs D w₁ s) ≤ L13 C.P.N 0.04 * C.νs D w₁ s := by
    nlinarith [mul_le_mul_of_nonneg_right hK hν0]
  have := close_asm_alg (E := C.E0 (C.sl D s) (fun c => C.gs D w₁ s (C.f c w₁.1 w₁.2) *
      C.gs D w₂ s (C.f c w₂.1 w₂.2)))
    (a := C.E0 (C.sl D s) (fun c => C.gs D w₂ s (C.f c w₂.1 w₂.2)))
    (Kp := L13 C.P.N 0.035 * C.νs D w₁ s) (K := L13 C.P.N 0.04 * C.νs D w₁ s)
    hel' hε50
    (C.E0_nonneg fun c _ => (hΦ2 c).1) hKν hm1
    (by nlinarith [hgl, hP0])
  exact this

/-- **L4.4(1) `P₀` part (close pairs, class (iii))** (PDF p. 37): Lemma 3.5(4)(b) with
`u′ = ⌈0.52Λ_{2/3}(N)/ln(y_{s,a₁}/2)⌉ + 3`, for `0 < |b₂a₁ − a₂b₁| < E_q²/M_pair`:
`E[X_{a₁}X_{a₂}] ≤ L_N(1/3,0.08)ν₁ν₂(a₁)E[X_{a₂}] + 15L_N(1/3,−5)` (from the two one-sided
bounds, `close_prod_alg`).

As in the paper: the moment is proved under `P₀` and carried to `P_Lap` by one additive
application of Lemma 4.2(3)(c) at the end of the proof (PDF p. 38, "preserving every stated
inequality"; the transfer error there is additive). The additive `15L_N(1/3,−5)` is the paper's
single-side box-shift tail (`+2L_N(1/3,−5)`, PDF p. 36) propagated to the two-sided product; it is
absorbed in the aggregate sum of `lemma_4_4_1`. A purely multiplicative form would be a
strengthening beyond the paper, not a return to it. -/
theorem E2_Xa_mul_le_of_classB_P0 (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w₂ ∈ A, ∀ w₁ ∈ P.classB D.anc A w₂,
      C.E2 (C.sliceS D) (C.sliceO D) (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) ≤
        L13 P.N 0.08 * C.νν D w₁ * C.E2 (C.sliceS D) (C.sliceO D) (C.Xa D w₂) +
          15 * L13 P.N (-5) := by
  refine (((E0_gs_mul_le_of_classB hC).and gU_gV_mem_Icc).and L13_neg_five_le_hundredth).mono ?_
  intro P hP ⟨⟨h, hg⟩, hε⟩ C hCP D A hset w₂ hw₂ w₁ hw₁
  have hw₁A : w₁ ∈ A :=
    (Finset.mem_erase.1 (Finset.mem_filter.1 (show w₁ ∈ (A.erase w₂).filter _ from hw₁)).1).2
  obtain ⟨hgU1, hgV1⟩ := hg C hCP D A hset w₁ hw₁A
  obtain ⟨hgU2, hgV2⟩ := hg C hCP D A hset w₂ hw₂
  have hS : C.E0 (C.sliceS D) (fun c => C.gU D w₁ (C.f c w₁.1 w₁.2) * C.gU D w₂ (C.f c w₂.1 w₂.2)) ≤
      L13 P.N 0.04 * C.ν1 D w₁ * C.E0 (C.sliceS D) (fun c => C.gU D w₂ (C.f c w₂.1 w₂.2)) +
        3 * L13 P.N (-5) :=
    h C hCP D A hset w₂ hw₂ w₁ hw₁ true
  have hO : C.E0 (C.sliceO D) (fun c => C.gV D w₁ (C.f c w₁.1 w₁.2) * C.gV D w₂ (C.f c w₂.1 w₂.2)) ≤
      L13 P.N 0.04 * C.ν2 D w₁ * C.E0 (C.sliceO D) (fun c => C.gV D w₂ (C.f c w₂.1 w₂.2)) +
        3 * L13 P.N (-5) :=
    h C hCP D A hset w₂ hw₂ w₁ hw₁ false
  have mS := C.E0_mem_Icc (U := C.sliceS D) (φ := fun c => C.gU D w₁ (C.f c w₁.1 w₁.2) *
    C.gU D w₂ (C.f c w₂.1 w₂.2)) fun c => Icc01_mul (hgU1 _) (hgU2 _)
  have mO := C.E0_mem_Icc (U := C.sliceO D) (φ := fun c => C.gV D w₁ (C.f c w₁.1 w₁.2) *
    C.gV D w₂ (C.f c w₂.1 w₂.2)) fun c => Icc01_mul (hgV1 _) (hgV2 _)
  have a2 : 0 ≤ C.E0 (C.sliceS D) (fun c => C.gU D w₂ (C.f c w₂.1 w₂.2)) :=
    C.E0_nonneg fun c _ => (hgU2 _).1
  have b2 : 0 ≤ C.E0 (C.sliceO D) (fun c => C.gV D w₂ (C.f c w₂.1 w₂.2)) :=
    C.E0_nonneg fun c _ => (hgV2 _).1
  have hL4 : 0 ≤ L13 P.N 0.04 := (exp_pos _).le
  have hε0 : 0 ≤ L13 P.N (-5) := (exp_pos _).le
  have key := close_prod_alg mS.1 mO.1
    (mul_nonneg (mul_nonneg hL4 (C.ν1_nonneg D w₁)) a2)
    (mul_nonneg (mul_nonneg hL4 (C.ν2_nonneg D w₁)) b2) hε0 (by linarith only [hε])
    mS.2 mO.2 hS hO
  rw [C.E2_Xa_mul, C.E2_Xa]
  have : L13 P.N 0.08 = L13 P.N 0.04 * L13 P.N 0.04 := by rw [L13_mul]; norm_num
  unfold PolyCtx.νν
  rw [this]
  linarith only [key, show L13 P.N 0.04 * C.ν1 D w₁ * C.E0 (C.sliceS D)
      (fun c => C.gU D w₂ (C.f c w₂.1 w₂.2)) *
      (L13 P.N 0.04 * C.ν2 D w₁ * C.E0 (C.sliceO D) (fun c => C.gV D w₂ (C.f c w₂.1 w₂.2))) =
      L13 P.N 0.04 * L13 P.N 0.04 * (C.ν1 D w₁ * C.ν2 D w₁) *
      (C.E0 (C.sliceS D) (fun c => C.gU D w₂ (C.f c w₂.1 w₂.2)) *
        C.E0 (C.sliceO D) (fun c => C.gV D w₂ (C.f c w₂.1 w₂.2))) by ring]


end IntegerFactorization
