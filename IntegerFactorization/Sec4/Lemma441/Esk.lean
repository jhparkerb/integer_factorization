module

public import IntegerFactorization.Sec4.Lemma441.CloseHalf

@[expose] public section

/-!
# Lemma 4.4(1), part 7: the E_sk bound.
-/

namespace IntegerFactorization

open Real

/-! ### The `E_sk` bound: reduction to the two one-sided shifts -/

/-- **Pointwise upper bound for the box average, general one-variable function.** As
`bx_pt_abs_up`, with `w̃_{y,u}` replaced by an arbitrary `Φ : ℤ → ℝ` (the weight times an event
indicator, as in Lemma 3.6(3)). -/
theorem bx_pt_abs_gen (n W₀ Rmin Rn : ℕ) (a b Z lS : ℤ) (mA : ℕ) (q : ℤ) (Φ : ℤ → ℝ)
    (Fz : ℤ → ℝ)
    {hi Cb ρ' η' : ℝ} (hFz : ∀ z, Fz z = Φ (Z + lS * z))
    (hFz01 : ∀ z, Fz z ∈ Set.Icc (0 : ℝ) 1) (hmA : (mA : ℤ) = |lS|) (hZpos : 0 < Z)
    (hn1 : 1 ≤ n) (ha : a ≠ 0) (hb : b ≠ 0) (hab : Int.gcd a b = 1)
    (hW : 4 * (n : ℤ) * max |a| |b| ≤ W₀)
    (hRn : Rn = W₀ * ∑ i ∈ Finset.range (n + 1), (|a| ^ i * |b| ^ (n - i)).toNat)
    (hRmin : Rmin ≤ Rn) (hCb : Cb = ((max |a| |b| : ℤ) : ℝ))
    (hhi : 0 ≤ hi) (hρ : 0 ≤ ρ') (hη : 0 ≤ η')
    (hzero : q ∣ Z → q ∣ (mA : ℤ) → ∀ z : ℤ, Φ (Z + mA * z) = 0)
    (hav : ¬ (q ∣ Z ∧ q ∣ (mA : ℤ)) → ∀ R ∈ Finset.Icc Rmin Rn,
      1 / (2 * R + 1 : ℝ) * ∑ t ∈ Finset.Icc (-(R : ℤ)) R, Φ ((Z.toNat : ℤ) + (mA : ℤ) * t) ≤ hi)
    (hQ : 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) ≤ ρ')
    (hεP : 9 * (n : ℝ) * (n + 1) * Cb / W₀ ≤ η') :
    (∑ v ∈ boxZ n W₀, Fz (∑ i, v i * (a ^ (i : ℕ) * (-b) ^ (n - (i : ℕ))))) /
        ((2 * (W₀ : ℝ) + 1) ^ (n + 1)) ≤ hi * (1 + η' + ρ') + η' := by
  classical
  have hZnat : (Z.toNat : ℤ) = Z := Int.toNat_of_nonneg hZpos.le
  obtain ⟨G, hG⟩ : ∃ G : ℤ → ℝ, ∀ t, G t = Φ ((Z.toNat : ℤ) + (mA : ℤ) * t) :=
    ⟨fun t => _, fun t => rfl⟩
  have hwin : ∀ R : ℕ, winAvg Fz R =
      1 / (2 * R + 1 : ℝ) * ∑ t ∈ Finset.Icc (-(R : ℤ)) R, Φ ((Z.toNat : ℤ) + (mA : ℤ) * t) := by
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
    unfold winAvg
    rw [hsum]
    simp only [hG]
  have hrhs : 0 ≤ hi * (1 + η' + ρ') + η' := by positivity
  by_cases hbad : q ∣ Z ∧ q ∣ (mA : ℤ)
  · have hzero' : ∀ z, Fz z = 0 := by
      intro z
      have hz := hzero hbad.1 hbad.2
      by_cases h : 0 ≤ lS
      · have e : Z + lS * z = Z + (mA : ℤ) * z := by rw [hmA, abs_of_nonneg h]
        rw [hFz, e, hz z]
      · push Not at h
        have e : Z + lS * z = Z + (mA : ℤ) * (-z) := by rw [hmA, abs_of_neg h]; ring
        rw [hFz, e, hz (-z)]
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
        rw [← hwin R] at h
        exact ⟨winAvg_nonneg (fun z => (hFz01 z).1) R, h⟩)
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

/-- General one-sided version of `bx_pt_up`: the one-variable function `ψ` (applied to
`f_{c̃}(a₁)`) agrees along the shift with `Φ(Z₀ + λ_s S)`. -/
theorem bx_pt_gen (D : NodeData) (w₁ w₂ : ℤ × ℤ) (s : Bool) (c : C.Vec) (ψ Φ : ℤ → ℝ)
    {n W₀ Rmin Rn : ℕ} {hi Cb ρ' η' : ℝ}
    (hn : C.d = D.r + 1 + n) (hn1 : 1 ≤ n) (ha : w₁.1 ≠ 0) (hb : w₁.2 ≠ 0)
    (hab : Int.gcd w₁.1 w₁.2 = 1) (hW : 4 * (n : ℤ) * max |w₁.1| |w₁.2| ≤ W₀)
    (hRn : Rn = W₀ * ∑ i ∈ Finset.range (n + 1), (|w₁.1| ^ i * |w₁.2| ^ (n - i)).toNat)
    (hRmin : Rmin ≤ Rn) (hCb : Cb = ((max |w₁.1| |w₁.2| : ℤ) : ℝ))
    (hψ : ∀ S : ℤ, ψ (C.f c w₁.1 w₁.2 + C.lam D w₁ w₂ * S) =
      Φ (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s * S))
    (hΦ : ∀ z : ℤ, Φ (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s * z) ∈ Set.Icc (0 : ℝ) 1)
    (hhi : 0 ≤ hi) (hρ : 0 ≤ ρ') (hη : 0 ≤ η')
    (hZpos : 0 < C.Z0c D w₁ s c)
    (hzero : (D.q : ℤ) ∣ C.Z0c D w₁ s c → (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ) → ∀ z : ℤ,
      Φ (C.Z0c D w₁ s c + C.mAPs D w₁ w₂ s * z) = 0)
    (hav : ¬ ((D.q : ℤ) ∣ C.Z0c D w₁ s c ∧ (D.q : ℤ) ∣ (C.mAPs D w₁ w₂ s : ℤ)) →
      ∀ R ∈ Finset.Icc Rmin Rn,
        1 / (2 * R + 1 : ℝ) * ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
          Φ (((C.Z0c D w₁ s c).toNat : ℤ) + (C.mAPs D w₁ w₂ s : ℤ) * t) ≤ hi)
    (hQ : 1 / (2 * (W₀ : ℝ) * Cb ^ n) * (2 * (Rmin : ℝ) + 1) ≤ ρ')
    (hεP : 9 * (n : ℝ) * (n + 1) * Cb / W₀ ≤ η') :
    C.boxAvg n W₀ (C.boxδ D w₂ n) (fun c' => ψ (C.f c' w₁.1 w₁.2)) c ≤
      hi * (1 + η' + ρ') + η' := by
  classical
  have hmA : ((C.mAPs D w₁ w₂ s : ℕ) : ℤ) = |C.lamS D w₁ w₂ s| := by
    rw [PolyCtx.mAPs]; exact Int.natCast_natAbs _
  have key := bx_pt_abs_gen n W₀ Rmin Rn w₁.1 w₁.2 (C.Z0c D w₁ s c) (C.lamS D w₁ w₂ s)
    (C.mAPs D w₁ w₂ s) (D.q : ℤ) Φ (fun z => Φ (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s * z))
    (fun z => rfl) hΦ hmA hZpos hn1 ha hb hab hW hRn hRmin hCb hhi hρ hη hzero hav hQ hεP
  have hbox : C.boxAvg n W₀ (C.boxδ D w₂ n) (fun c' => ψ (C.f c' w₁.1 w₁.2)) c =
      (∑ v ∈ boxZ n W₀, Φ (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s *
          ∑ i, v i * (w₁.1 ^ (i : ℕ) * (-w₁.2) ^ (n - (i : ℕ))))) /
        ((2 * (W₀ : ℝ) + 1) ^ (n + 1)) := by
    unfold PolyCtx.boxAvg
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    show ψ (C.f (c + C.boxδ D w₂ n v) w₁.1 w₁.2) = _
    rw [C.f_boxδ D w₁ w₂ n hn v hb c]
    exact hψ _
  rw [hbox]
  exact key

end PolyCtx

/-- The parameter `u′ = ⌈0.52 Λ_{2/3}(N)/ln(y/2)⌉ + 4` of Lemma 3.6(3) for `E_sk` (PDF p. 37). -/
noncomputable def eskU (N : ℝ) (y : ℕ) : ℕ := ⌈0.52 * Lambda23 N / log ((y : ℝ) / 2)⌉₊ + 4

/-- **Numerics of the `E_sk` bound** (PDF p. 37): for `y = y_{s,a₁}`, `u₀ = u_{s,a₁}` (tuned
parameters at a node with `q ∈ I_j`) and `u′ = eskU = ⌈0.52Λ_{2/3}/ln(y/2)⌉ + 4`, one has
`u′ ≤ 2u₀`, `(y/2)^{u′} ≥ q B e^{0.52Λ_{2/3}}` (from `(y/2)³ ≥ qB`,
`ln q ≤ (16/9 + 10⁻³) ln y(j)`) and `80√u₀ (u′+1)(3(u′+1) ln y)^{u′} ≤ L_N(1/3, 0.034)`
(from `u′ ≤ 0.031Υ`). -/
theorem esk_num {P : Params} (hP : P.Spec) (hL : LargeN P.N) {j q : ℕ} (hj : j < P.J)
    (hq : P.InBucket j q) {y u₀ : ℕ} (hu10 : (10 : ℝ) ≤ u₀) (hu0 : Ups (P.N : ℝ) / 30 ≤ u₀)
    (hu4 : 4 * (u₀ : ℝ) ≤ 0.96 * Ups (P.N : ℝ))
    (hy1 : (P.ycap j : ℝ) ^ (1 - (1 : ℝ) / 1000) ≤ y) (hy2 : (y : ℝ) ≤ P.ycap j)
    (hy3 : (P.B : ℝ) ^ (0.99 : ℝ) ≤ y) :
    eskU (P.N : ℝ) y ≤ 2 * u₀ ∧
    (q : ℝ) * P.B * exp (0.52 * Lambda23 (P.N : ℝ)) ≤ ((y : ℝ) / 2) ^ eskU (P.N : ℝ) y ∧
    80 * sqrt (u₀ : ℝ) * ((eskU (P.N : ℝ) y : ℝ) + 1) *
      (3 * ((eskU (P.N : ℝ) y : ℝ) + 1) * log (y : ℝ)) ^ eskU (P.N : ℝ) y ≤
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
  unfold eskU L13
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
  obtain ⟨u', hu'⟩ : ∃ u' : ℕ, u' = ⌈x⌉₊ + 4 := ⟨_, rfl⟩
  rw [← hu']
  have hu'1 : (u' : ℝ) ≤ x + 5 := by
    rw [hu']
    have := Nat.ceil_lt_add_one hx0
    push_cast; linarith
  have hu'2 : x + 4 ≤ (u' : ℝ) := by
    rw [hu']
    have := Nat.le_ceil x
    push_cast; linarith
  have hu'U : (u' : ℝ) ≤ 0.031 * U := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have : (u' : ℝ) ≤ 2 * (u₀ : ℝ) := by linarith
    exact_mod_cast this
  · -- `(y/2)^{u'} ≥ q B e^{0.52 Λ_{2/3}}`
    have h3 : log (q : ℝ) + log (P.B : ℝ) ≤ 3 * log ((y : ℝ) / 2) := by
      rw [hlogy_div]; linarith
    have h4 : log (q : ℝ) + log (P.B : ℝ) + 0.52 * M ≤ (u' : ℝ) * log ((y : ℝ) / 2) := by
      have := mul_le_mul_of_nonneg_right hu'2 hL2pos.le
      linarith
    have e : ((y : ℝ) / 2) ^ u' = exp ((u' : ℝ) * log ((y : ℝ) / 2)) := by
      calc ((y : ℝ) / 2) ^ u' = (exp (log ((y : ℝ) / 2))) ^ u' := by
            rw [Real.exp_log (by positivity)]
        _ = _ := by rw [← Real.exp_nat_mul]
    have e2' : (q : ℝ) * P.B * exp (0.52 * M) =
        exp (log (q : ℝ) + log (P.B : ℝ) + 0.52 * M) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hq0, Real.exp_log hB0]
    rw [e, e2']
    exact exp_le_exp.2 h4
  · -- `80√u₀(u'+1)(3(u'+1) ln y)^{u'} ≤ L(1/3, 0.034)`
    have hlyM : log (y : ℝ) ≤ 0.3344 * M := by linarith
    exact close_S_alg hΛ9 hU hll hLm e1 e2 hlogN0 hu4 hu10 hu'U (by linarith) hlyM

/-- Numerics of the `E_sk` bound, as `L_N` comparisons (`Λ_{1/3} ≥ 10⁴`, `Λ_{2/3} = Υ Λ_{1/3}`,
`Υ ≥ 10⁶`). -/
theorem esk_numeric : EvParams fun P =>
    L13 P.N (-5) ≤ L13 P.N (-0.89) * L13 P.N (-0.97) ∧ 1000 * L23 P.N (-7) ≤ L13 P.N (-1.86) ∧
    3 * L13 P.N (-0.896) ≤ L13 P.N (-0.89) ∧ 106 / 100 * L13 P.N (-0.89) ≤ L13 P.N (-0.86) ∧
    104 / 100 * L13 P.N (-0.86) ≤ L13 P.N (-0.85) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN _
  subst hPN
  have hΛ := hL.lam
  have hU := hL.U
  obtain ⟨-, e2⟩ := hL.scales
  have hM : (10 : ℝ) ^ 6 * Lambda13 (P.N : ℝ) ≤ Lambda23 (P.N : ℝ) := by
    rw [e2]; exact mul_le_mul_of_nonneg_right hU (by linarith)
  have hstep : ∀ a b : ℝ, 0 ≤ b - a → 1 + (b - a) * Lambda13 (P.N : ℝ) ≤
      exp (b * Lambda13 (P.N : ℝ)) / exp (a * Lambda13 (P.N : ℝ)) := by
    intro a b hab
    rw [← Real.exp_sub]
    have := Real.add_one_le_exp ((b - a) * Lambda13 (P.N : ℝ))
    rw [show b * Lambda13 (P.N : ℝ) - a * Lambda13 (P.N : ℝ) =
      (b - a) * Lambda13 (P.N : ℝ) by ring]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [L13_mul]; unfold L13
    exact exp_le_exp.2 (by norm_num; nlinarith)
  · have h1 : 1000 * exp (-7 * Lambda23 (P.N : ℝ)) ≤ exp (-1.86 * Lambda13 (P.N : ℝ)) := by
      have h2 : exp (-7 * Lambda23 (P.N : ℝ)) * exp (5 * Lambda13 (P.N : ℝ)) ≤
          exp (-1.86 * Lambda13 (P.N : ℝ)) := by
        rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
      have h3 : (1000 : ℝ) ≤ exp (5 * Lambda13 (P.N : ℝ)) := by
        have := Real.add_one_le_exp (5 * Lambda13 (P.N : ℝ)); linarith
      nlinarith [exp_pos (-7 * Lambda23 (P.N : ℝ))]
    exact h1
  · have h1 : (3 : ℝ) ≤ exp (0.006 * Lambda13 (P.N : ℝ)) := by
      have := Real.add_one_le_exp (0.006 * Lambda13 (P.N : ℝ)); linarith
    have e : L13 P.N (-0.89) = L13 P.N (-0.896) * exp (0.006 * Lambda13 (P.N : ℝ)) := by
      unfold L13; rw [← exp_add]; congr 1; ring
    rw [e]
    have hA : 0 < L13 P.N (-0.896) := exp_pos _
    nlinarith [mul_le_mul_of_nonneg_left h1 hA.le]
  · have h1 : (2 : ℝ) ≤ exp (0.03 * Lambda13 (P.N : ℝ)) := by
      have := Real.add_one_le_exp (0.03 * Lambda13 (P.N : ℝ)); linarith
    have e : L13 P.N (-0.86) = L13 P.N (-0.89) * exp (0.03 * Lambda13 (P.N : ℝ)) := by
      unfold L13; rw [← exp_add]; congr 1; ring
    rw [e]
    have hA : 0 < L13 P.N (-0.89) := exp_pos _
    nlinarith [mul_le_mul_of_nonneg_left h1 hA.le]
  · have h1 : (2 : ℝ) ≤ exp (0.01 * Lambda13 (P.N : ℝ)) := by
      have := Real.add_one_le_exp (0.01 * Lambda13 (P.N : ℝ)); linarith
    have e : L13 P.N (-0.85) = L13 P.N (-0.86) * exp (0.01 * Lambda13 (P.N : ℝ)) := by
      unfold L13; rw [← exp_add]; congr 1; ring
    rw [e]
    have hA : 0 < L13 P.N (-0.86) := exp_pos _
    nlinarith [mul_le_mul_of_nonneg_left h1 hA.le]

/-- Assembly of the `E_sk` one-sided bound: `E ≤ K a + 2ε` from the box mixture
`e^{−el} E − ε ≤ M`, `M ≤ K′ a + ε` (`el ≤ 1/100`) and the slack `1.02 K′ a + 0.04 ε ≤ K a`. -/
theorem esk_asm2 {E M a Kp K ε el : ℝ} (hel : el ≤ 1 / 100) (hε0 : 0 ≤ ε)
    (hK : 102 / 100 * Kp * a + 4 / 100 * ε ≤ K * a)
    (hmix : exp (-el) * E - ε ≤ M) (hM : M ≤ Kp * a + ε) (hKp : 0 ≤ Kp * a) :
    E ≤ K * a + 2 * ε := by
  have h3 : exp el * exp (-el) = 1 := by rw [← exp_add]; simp
  have h1 : E ≤ exp el * (M + ε) := by
    have h2 : exp (-el) * E ≤ M + ε := by linarith
    calc E = exp el * (exp (-el) * E) := by rw [← mul_assoc, h3, one_mul]
      _ ≤ exp el * (M + ε) := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
  have hexp : exp el ≤ 102 / 100 := by
    have h4 : 1 - el ≤ exp (-el) := by linarith [add_one_le_exp (-el)]
    have h5 := mul_le_mul_of_nonneg_left h4 (exp_pos el).le
    nlinarith [exp_pos el]
  have h5 : exp el * (M + ε) ≤ exp el * (Kp * a + 2 * ε) :=
    mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  have h6 : exp el * (Kp * a + 2 * ε) ≤ 102 / 100 * (Kp * a + 2 * ε) :=
    mul_le_mul_of_nonneg_right hexp (by linarith)
  nlinarith [h1, h5, h6, hK]

/-- The pointwise numerics of `E_sk`: `2 A ν (1 + η′ + ρ′) + η′ ≤ K ν` when `3A ≤ K`,
`η′ ≤ Kν/100`, `η′, ρ′ ≤ 1/1000`. -/
theorem esk_boxpt_alg {A K ν η ρ : ℝ} (hA : 0 ≤ A) (hν : 0 ≤ ν) (h3 : 3 * A ≤ K)
    (hη0 : 0 ≤ η) (_hρ0 : 0 ≤ ρ) (hη : η ≤ K * ν / 100) (hη1 : η ≤ 1 / 1000)
    (hρ : ρ ≤ 1 / 1000) : 2 * A * ν * (1 + η + ρ) + η ≤ K * ν := by
  have h1 : 2 * A * ν * (1 + η + ρ) ≤ 2 * A * ν * (1002 / 1000) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : 3 * A * ν ≤ K * ν := mul_le_mul_of_nonneg_right h3 hν
  have h4 : 0 ≤ A * ν := mul_nonneg hA hν
  nlinarith [h1, h2, hη, h4]

namespace PolyCtx

variable (C : PolyCtx)

open Classical in
/-- `m ↦ 1[∃ p ∈ P_bad(a, Y; y_{s,a}), p ∣ m (/q)] · g_s(m)`: the `E_sk` integrand on side `s`
(`m = f_{c̃}(a)`, divided by `q` on the `S` side). -/
noncomputable def badg (D : NodeData) (w : ℤ × ℤ) (s : Bool) (Yf : ℕ) (m : ℤ) : ℝ :=
  if ∃ p ∈ C.P.Pbad w.1 w.2 Yf (C.tn D w s).2, (p : ℤ) ∣ (if s then m / (D.q : ℤ) else m)
  then C.gs D w s m else 0

theorem badg_mem (D : NodeData) (w : ℤ × ℤ) (s : Bool) (Yf : ℕ)
    (hg : ∀ m, C.gs D w s m ∈ Set.Icc (0 : ℝ) 1) (m : ℤ) :
    C.badg D w s Yf m ∈ Set.Icc (0 : ℝ) 1 := by
  unfold badg
  by_cases h : ∃ p ∈ C.P.Pbad w.1 w.2 Yf (C.tn D w s).2,
      (p : ℤ) ∣ (if s then m / (D.q : ℤ) else m)
  · rw [ite_eq_left h]; exact hg m
  · rw [ite_eq_right h]; exact ⟨le_rfl, zero_le_one⟩

open Classical in
theorem badg_shift (D : NodeData) (w₁ w₂ : ℤ × ℤ) (s : Bool) (c : C.Vec) (Yf : ℕ)
    (hq0 : (D.q : ℤ) ≠ 0) (hqf : s = true → (D.q : ℤ) ∣ C.f c w₁.1 w₁.2)
    (hql : (D.q : ℤ) ∣ C.lam D w₁ w₂) (S : ℤ) :
    C.badg D w₁ s Yf (C.f c w₁.1 w₁.2 + C.lam D w₁ w₂ * S) =
      (fun z : ℤ => if ∃ p ∈ C.P.Pbad w₁.1 w₁.2 Yf (C.tn D w₁ s).2, (p : ℤ) ∣ z then
        (wt (C.tn D w₁ s).2 (C.tn D w₁ s).1 z : ℝ) else 0)
        (C.Z0c D w₁ s c + C.lamS D w₁ w₂ s * S) := by
  have hg := C.gs_shift_eq D w₁ w₂ s c S hq0 hqf hql
  unfold badg
  rw [hg]
  have hz : (if s then (C.f c w₁.1 w₁.2 + C.lam D w₁ w₂ * S) / (D.q : ℤ)
      else C.f c w₁.1 w₁.2 + C.lam D w₁ w₂ * S) = C.Z0c D w₁ s c + C.lamS D w₁ w₂ s * S := by
    cases s
    · simp [PolyCtx.Z0c, PolyCtx.lamS]
    · obtain ⟨u, hu⟩ := hqf rfl
      obtain ⟨v, hv⟩ := hql
      simp only [PolyCtx.Z0c, PolyCtx.lamS, ite_true]
      rw [hu, hv]
      have e1 : ((D.q : ℤ) * u + (D.q : ℤ) * v * S) / D.q = u + v * S := by
        rw [show (D.q : ℤ) * u + (D.q : ℤ) * v * S = (D.q : ℤ) * (u + v * S) by ring]
        exact Int.mul_ediv_cancel_left _ hq0
      have e2 : (D.q : ℤ) * u / D.q = u := Int.mul_ediv_cancel_left _ hq0
      have e3 : (D.q : ℤ) * v / D.q = v := Int.mul_ediv_cancel_left _ hq0
      rw [e1, e2, e3]
  rw [hz]

end PolyCtx

open Classical in
/-- **The window bound for `E_sk`** (PDF p. 37): Lemma 3.6(3) (`h363`) applied to the window of
`w̃(z₀ + m_AP t)` with `X₀ e_L ≤ H`, `H ≤ X₀ e^{-29(ln ln N)²}` (`e_L = L_N(1/3,−1/5)`),
`m ≤ 3 e^{0.51Λ_{2/3}} q L_N(1/3,4.1)`, `q B e^{0.52Λ_{2/3}} ≤ (y/2)^{u′}` and `ν(z₀) ≤ 2ν`:
the bad-prime window average is `≤ 2 L_N(1/3,−0.896) ν`. -/
theorem esk_avg_core {P : Params} (hP : P.Spec) (hL : LargeN P.N)
    (h363 : (∀ p, p.Prime → p ∣ P.N → P.B < p) →
      ∀ (y₁ u₀ : ℕ) (a b : ℤ) (Yforb z₀ R mAP u' : ℕ), P.Admissible y₁ u₀ →
        1 ≤ a → a ≤ P.N → 1 ≤ b → b ≤ P.N → Int.gcd a b = 1 → sqrt y₁ ≤ max a b →
        1 ≤ Yforb → (Yforb : ℝ) ≤ (P.N : ℝ) ^ (P.J ^ 2 + 2 * P.J) →
        (Nat.gcd z₀ mAP : ℝ) ≤ min (P.B : ℝ) ((y₁ : ℝ) ^ ((3 : ℝ) / 10)) →
        |4 * u₀ * (log y₁ - κ0) - log z₀| ≤ 2 →
        1 ≤ mAP → 1 ≤ R → (2 * mAP * R : ℝ) ≤ z₀ / 2 →
        1 ≤ u' → u' ≤ 2 * u₀ → 6 * mAP * (z₀ / (2 * mAP * R : ℝ)) ≤ ((y₁ : ℝ) / 2) ^ u' →
        1 / (2 * R + 1 : ℝ) * ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
            (if ∃ p ∈ P.Pbad a b Yforb y₁, (p : ℤ) ∣ z₀ + mAP * t then
              (wt y₁ u₀ (z₀ + mAP * t) : ℝ) else 0) ≤
          (3 * (u' + 1) * log y₁) ^ u' * L13 P.N (-0.93) * nu z₀ y₁ u₀)
    (hN : ∀ p, p.Prime → p ∣ P.N → P.B < p)
    {y u₀ z₀ m R q u' Yf : ℕ} {a b : ℤ} {ν : ℝ}
    (hA4 : APHyp P y u₀ z₀ m) (hgB : (Nat.gcd z₀ m : ℝ) ≤ P.B)
    (ha1 : 1 ≤ a) (haN : a ≤ P.N) (hb1 : 1 ≤ b) (hbN : b ≤ P.N) (hab : Int.gcd a b = 1)
    (hsq : sqrt y ≤ max a b) (hY1 : 1 ≤ Yf) (hYN : (Yf : ℝ) ≤ (P.N : ℝ) ^ (P.J ^ 2 + 2 * P.J))
    (hm0 : 0 < m) (hR : 1 ≤ R) (hz0 : 0 < z₀)
    (hXe : APAsymp.X0 z₀ R m * L13 P.N (-1 / 5) ≤ APAsymp.H m R)
    (hHX : APAsymp.H m R ≤ APAsymp.X0 z₀ R m * exp (-29 * P.llN ^ 2))
    (hmR : (m : ℝ) ≤ 3 * exp (0.51 * Lambda23 (P.N : ℝ)) * ((q : ℝ) * L13 P.N 4.1))
    (hu1 : 1 ≤ u') (hnum1 : u' ≤ 2 * u₀)
    (hnum2 : (q : ℝ) * P.B * exp (0.52 * Lambda23 (P.N : ℝ)) ≤ ((y : ℝ) / 2) ^ u')
    (hS : (3 * ((u' : ℝ) + 1) * log (y : ℝ)) ^ u' ≤ L13 P.N 0.034)
    (hnuz : nu (z₀ : ℝ) y u₀ ≤ 2 * ν) (hx : exp (-27 * P.llN ^ 2) ≤ 1 / 100) :
    1 / (2 * R + 1 : ℝ) * ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
        (if ∃ p ∈ P.Pbad a b Yf y, (p : ℤ) ∣ (z₀ : ℤ) + (m : ℤ) * t then
          (wt y u₀ ((z₀ : ℤ) + (m : ℤ) * t) : ℝ) else 0) ≤ 2 * L13 P.N (-0.896) * ν := by
  obtain ⟨-, h2y, -, -⟩ := Params.Admissible.facts hP hL hA4.1
  have hy1 : (1 : ℝ) ≤ y := le_trans (by norm_num) h2y
  have hly0 : 0 ≤ log (y : ℝ) := Real.log_nonneg hy1
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm0r : (0 : ℝ) < m := by exact_mod_cast hm0
  have hz0r : (0 : ℝ) < z₀ := by exact_mod_cast hz0
  have hXe' : ((z₀ : ℝ) - m * R) * L13 P.N (-1 / 5) ≤ 2 * m * R := by
    unfold APAsymp.X0 APAsymp.H at hXe; exact hXe
  have hHX' : 2 * (m : ℝ) * R ≤ ((z₀ : ℝ) - m * R) * exp (-29 * P.llN ^ 2) := by
    unfold APAsymp.X0 APAsymp.H at hHX; exact hHX
  have heL1 : L13 P.N (-1 / 5) ≤ 1 := by
    unfold L13; exact Real.exp_le_one_iff.2 (by linarith only [hL.lam])
  have heL0 : 0 < L13 P.N (-1 / 5) := exp_pos _
  have hL5 : L13 P.N (-1 / 5) * L13 P.N (1 / 5) = 1 := by
    unfold L13; rw [← exp_add]; norm_num
  have hBlog : 18 * Lambda13 (P.N : ℝ) - 20 ≤ log (P.B : ℝ) := (Params.B_log hP hL).1
  have hB0 : (0 : ℝ) < P.B := (Params.B_log hP hL).2.2
  have hBge : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ P.B := by
    calc _ ≤ exp (log (P.B : ℝ)) := exp_le_exp.2 hBlog
      _ = _ := exp_log hB0
  have h27' : 27 * (L13 P.N 4.1 * L13 P.N (1 / 5)) ≤
      (P.B : ℝ) * exp (0.01 * Lambda23 (P.N : ℝ)) := by
    have h1 : (27 : ℝ) ≤ exp 4 := by linarith [exp_four_ge]
    have h2 : 1 ≤ exp (0.01 * Lambda23 (P.N : ℝ)) := by
      refine one_le_exp ?_
      have : 0 ≤ Lambda23 (P.N : ℝ) := by
        obtain ⟨-, e2⟩ := hL.scales
        rw [e2]; exact mul_nonneg (by linarith only [hL.U]) (by linarith only [hL.lam])
      positivity
    have e1 : L13 P.N 4.1 * L13 P.N (1 / 5) = L13 P.N 4.3 := by
      unfold L13; rw [← exp_add]; congr 1; ring
    have hl := hL.lam
    rw [e1]
    calc 27 * L13 P.N 4.3 ≤ exp 4 * L13 P.N 4.3 :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = exp (4 + 4.3 * Lambda13 (P.N : ℝ)) := by unfold L13; rw [← exp_add]
      _ ≤ exp (18 * Lambda13 (P.N : ℝ) - 20) := exp_le_exp.2 (by linarith)
      _ ≤ P.B := hBge
      _ = (P.B : ℝ) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hB0.le
  have hcap : 6 * (m : ℝ) * ((z₀ : ℝ) / (2 * m * R)) ≤ ((y : ℝ) / 2) ^ u' := by
    have h := close_cap_alg hm0r hRr (Nat.cast_nonneg _) (exp_pos _).le (exp_pos _).le
      (exp_pos _).le heL1 heL0 hL5 hXe' hmR h27'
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
  have hb := h363 hN y u₀ a b Yf z₀ R m u' hA4.1 ha1 haN hb1 hbN hab hsq hY1 hYN
    (le_min hgB hA4.2.2.1) hA4.2.2.2 (by omega) hR hHz hu1 hnum1 hcap
  refine hb.trans ?_
  have hL93 : (0 : ℝ) ≤ L13 P.N (-0.93) := (exp_pos _).le
  have h1 : (3 * ((u' : ℝ) + 1) * log (y : ℝ)) ^ u' * L13 P.N (-0.93) ≤
      L13 P.N 0.034 * L13 P.N (-0.93) := mul_le_mul_of_nonneg_right hS hL93
  have h2 : L13 P.N 0.034 * L13 P.N (-0.93) = L13 P.N (-0.896) := by
    rw [L13_mul]; norm_num
  rw [h2] at h1
  have h3 := mul_le_mul h1 hnuz (nu_nonneg _ _ _) (exp_pos _).le
  linarith only [h3]

/-- `E_q ≤ N` for `q ∈ (B, Q₀]` (`E_q ≤ q ≤ Q₀ ≤ N`). -/
theorem esk_E_le_N {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hBq : P.B < q)
    (hqQ : q ≤ P.Q0) : (P.Efun q : ℤ) ≤ P.N := by
  have h1 := Params.E_le hP hL hBq hqQ
  have h2 : (1 : ℝ) ≤ L13 P.N 6.9 := one_le_exp (by nlinarith [hL.lam])
  have h3 : (q : ℝ) / L13 P.N 6.9 ≤ q := div_le_self (by positivity) h2
  have h4 : (q : ℝ) ≤ P.N := by exact_mod_cast hqQ.trans Params.Q0_le_N
  have : (P.Efun q : ℝ) ≤ P.N := by linarith
  exact_mod_cast this

/-- **Coordinates of `a ∈ A_clean`** (PDF p. 37): `a, b ≤ N` (`a ≤ E_q ≤ q ≤ Q₀ ≤ N`) and
`a₁ ≥ ¾E_q > √q > √y(j) ≥ √y_{s,a₁}` (`E_q ≥ ½e^{2Λ̂}√q − 8`, `y(j) ≤ Y_{j+1} < q`), so
`√y_{s,a} ≤ max(a, b)`. -/
theorem coord_le_N_and_sqrt_y_le : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w ∈ A, w.1 ≤ (P.N : ℤ) ∧ w.2 ≤ (P.N : ℤ) ∧
      ∀ s : Bool, sqrt ((C.tn D w s).2 : ℝ) ≤ max w.1 w.2 := by
  classical
  refine Params.evLargeN.mono fun P hP hL => ?_
  intro C hCP D A hset w hw
  subst hCP
  obtain ⟨-, -, hNH, -, -, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨hj, hqp, hqb, -⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  have hwB : w ∈ C.P.Bq D.q :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 (C.A_subset_latBoxPrim hcl hw)).1).1
  obtain ⟨a1, a2, a3, a4⟩ := C.ev_box_ints hwB
  have hEN := esk_E_le_N hP hL hBq hqQ
  have hE1 := C.ev_Efun_pos hP hL hBq hqQ
  refine ⟨by omega, by omega, fun s => ?_⟩
  obtain ⟨-, -, -, hTy2, -, -, -⟩ := C.tn_good hP hL hNH' hwB s
  have hyq : (((C.tn D w s).2 : ℕ) : ℝ) ≤ D.q := by
    have h1 : (((C.tn D w s).2 : ℕ) : ℝ) ≤ C.P.ycap D.j := hTy2
    have h2 : C.P.ycap D.j ≤ C.P.Y (D.j + 1) := Params.ycap_le hP hL hj
    have h3 : C.P.Y (D.j + 1) < D.q := hqb.1
    have h4 : (C.P.ycap D.j : ℝ) ≤ D.q := by exact_mod_cast (h2.trans h3.le)
    linarith
  have hq1 : (1 : ℝ) ≤ D.q := by exact_mod_cast hqp.one_lt.le
  have hs1 : (1 : ℝ) ≤ sqrt (D.q : ℝ) := by
    rw [show (1 : ℝ) = sqrt 1 by simp]; exact sqrt_le_sqrt hq1
  obtain ⟨hE, -⟩ := Params.E_two_sided hP hL hBq hqQ
  have hΛ := hP.Λ13h_near
  have hl := hL.lam
  have hexp : (1000 : ℝ) ≤ exp (2 * (C.P.Λ13h : ℝ)) := by
    have := Real.add_one_le_exp (2 * (C.P.Λ13h : ℝ))
    have := abs_le.1 hΛ
    linarith
  have hEq : 500 * sqrt (D.q : ℝ) - 8 ≤ (C.P.Efun D.q : ℝ) := by
    have h5 : 500 * sqrt (D.q : ℝ) ≤ exp (2 * (C.P.Λ13h : ℝ)) / 8 * sqrt (D.q : ℝ) / 2 * 8 := by
      nlinarith
    linarith
  have ha1r : (3 : ℝ) * (C.P.Efun D.q : ℝ) ≤ 4 * (w.1 : ℝ) := by exact_mod_cast a1
  have hsq : sqrt (((C.tn D w s).2 : ℕ) : ℝ) ≤ sqrt (D.q : ℝ) := sqrt_le_sqrt hyq
  have : sqrt (D.q : ℝ) ≤ (w.1 : ℝ) := by nlinarith
  exact (hsq.trans this).trans (by exact_mod_cast le_max_left w.1 w.2)

open Classical in
/-- **`E_sk` pointwise** (PDF p. 37): for `w ∈ A_clean` there is an
AP-admissible partner `w₂ ∈ A_clean` (Lemma 3.6(4)) such that, for every `c̃ ∈ U_s ∩ B̃_mid` and
every forbidden-product `Y_f ≤ N^{J²+2J}`, the box average along the shift of `w₂` of
`1[∃ p ∈ P_bad(a, Y_f; y_{s,a}), p ∣ f(a)(/q)] g_s(f(a))` is `≤ L_N(1/3,−0.89) ν_s(a)`:
Lemma 3.6(3) with `u′ = ⌈0.52Λ_{2/3}/ln(y_{s,a}/2)⌉ + 4` on the windows `R ∈ [R_min, R_n]`
(`ap_pt`, `gcd`, `esk_avg_core`, `esk_num`), `box_window` with `lo = 0` (`bx_pt_gen`). -/
theorem exists_boxAvg_badg_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w ∈ A, ∃ w₂ ∈ A, ∀ s : Bool, ∀ Yf : ℕ, 1 ≤ Yf →
      (Yf : ℝ) ≤ (P.N : ℝ) ^ (P.J ^ 2 + 2 * P.J) → ∀ c ∈ C.sl D s ∩ C.Bmid,
        C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D))
            (fun c' => C.badg D w s Yf (C.f c' w.1 w.2)) c ≤ L13 P.N (-0.89) * C.νs D w s := by
  classical
  refine (((ap_hyps_of_mem_sl_Bmid hC).and <| (gcd_Z0c_mAPs_le hC).and <|
    box_shift_numeric.and <| boxW0_bounds.and <| gU_gV_mem_Icc.and <|
    (latBoxPrim_card_ν_tn_bounds hC).and <| (abs_nu_sub_nu_le hC.pnt hC.brunTitchmarsh).and <|
    (lemma_3_6_3 hC).and <|
    exp_neg_llN_sq_small.and <| lam_bounds.and <| esk_numeric.and <|
    coord_le_N_and_sqrt_y_le).and lemma_2_8_3).mono ?_
  rintro P hP ⟨⟨hap, hgcd, ⟨hL, h27, h32, -, -, h7⟩, hbp, hgUV, hnu, hcont, h363, ⟨-, hs2, -⟩,
    hlsz, ⟨-, n2, n3, -, -⟩, hcoordN⟩, -, hch⟩ C hCP D A hset w hw
  subst hCP
  have hset' := hset
  obtain ⟨hHyp, hGb, hNH, hneS, hneO, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨hj, hqp, hqb, hqexc, hrq, hns, hr, hall, hstep, hlast, hnq⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  have hE1 := C.ev_Efun_pos hP hL hBq hqQ
  obtain ⟨w₂, hw₂, hadm⟩ := hcl.2.2.2.1 w hw
  refine ⟨w₂, hw₂, fun s Yf hY1 hYN c hc => ?_⟩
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
  obtain ⟨hpar1, hpar2, hpar3, hpar4, -⟩ := hbp C rfl D A hset' w hw w₂ hw₂
  obtain ⟨ha1, hb1, hba1, hab1⟩ := hcoord w hw
  obtain ⟨ha2, hb2, hba2, hab2⟩ := hcoord w₂ hw₂
  obtain ⟨haN, hbN, hsqy⟩ := hcoordN C rfl D A hset' w hw
  have hqpos : 0 < D.q := hqp.pos
  have hq0 : (D.q : ℤ) ≠ 0 := by exact_mod_cast hqp.ne_zero
  have hcross0 : w₂.2 * w.1 - w₂.1 * w.2 ≠ 0 := hadm.cross_ne hE1
  have hqcr : (D.q : ℤ) ∣ w₂.2 * w.1 - w₂.1 * w.2 := by
    have h1 := hlatw w hw
    have h2 := hlatw w₂ hw₂
    have : w₂.2 * w.1 - w₂.1 * w.2 =
        w₂.2 * (w.1 - (D.rq : ℤ) * w.2) - w.2 * (w₂.1 - (D.rq : ℤ) * w₂.2) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  have hql : (D.q : ℤ) ∣ C.lam D w w₂ := by
    unfold PolyCtx.lam
    exact dvd_mul_of_dvd_right hqcr _
  obtain ⟨hZpos, hclose, hzero, hAP⟩ := hap C rfl D A hset' w hw w₂ hw₂ hadm s c hc
  obtain ⟨hcS, hcM⟩ := Finset.mem_inter.1 hc
  obtain ⟨hlam0, -, -⟩ := hlsz C rfl D A hset' w hw w₂ hw₂ hcross0
  obtain ⟨hm0, hmle⟩ := C.mAPs_facts D w w₂ s hqpos hql hlam0
  -- sizes
  have hll : (105 : ℝ) ≤ C.P.llN := hL.loglog
  have hΛ := hL.lam
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  -- `|b₂a − a₂b| ≤ E_q² ≤ q L(4.1)`
  have hcr2 : ((w₂.2 * w.1 - w₂.1 * w.2).natAbs : ℝ) ≤ (D.q : ℝ) * L13 C.P.N 4.1 := by
    obtain ⟨a1', a2', a3', a4'⟩ := C.ev_box_ints (hBqA w hw)
    obtain ⟨c1', c2', c3', c4'⟩ := C.ev_box_ints (hBqA w₂ hw₂)
    have h1 : |w₂.2 * w.1 - w₂.1 * w.2| ≤ w₂.1 * w.1 :=
      Delta_le (a := w.1) (b := w.2) (a' := w₂.1) (b' := w₂.2) (by omega) (by omega)
        (by omega) (by omega)
    have h3 : w₂.1 * w.1 ≤ (C.P.Efun D.q : ℤ) * (C.P.Efun D.q : ℤ) :=
      mul_le_mul c2' a2' (by omega) (by omega)
    have h4 : ((w₂.2 * w.1 - w₂.1 * w.2).natAbs : ℤ) ≤ (C.P.Efun D.q : ℤ) ^ 2 := by
      rw [Int.natCast_natAbs]; nlinarith only [h1, h3]
    have h5 : ((w₂.2 * w.1 - w₂.1 * w.2).natAbs : ℝ) ≤ (C.P.Efun D.q : ℝ) ^ 2 := by
      exact_mod_cast h4
    exact h5.trans (C.Efun_sq_le hP hL hBq hqQ)
  have hprod := C.prodΔ_le hP hL hch hNH' (hBqA w hw)
  have hmR : (C.mAPs D w w₂ s : ℝ) ≤ 3 * exp (0.51 * Lambda23 (C.P.N : ℝ)) *
      ((D.q : ℝ) * L13 C.P.N 4.1) := by
    have h1 : (C.mAPs D w w₂ s : ℝ) ≤ ((C.lam D w w₂).natAbs : ℝ) := by exact_mod_cast hmle
    rw [C.lam_natAbs_real D w w₂] at h1
    refine h1.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hprod (by norm_num)) hcr2
      (Nat.cast_nonneg _) (by positivity)
  -- the tuned parameters
  obtain ⟨hTu1, hTu2, hTy1, hTy2, hTy3, hTu4, -⟩ := C.tn_good hP hL hNH' (hBqA w hw) s
  have hu10 : (10 : ℝ) ≤ ((C.tn D w s).1 : ℝ) := (le_max_left _ _).trans hTu1
  have hu30 : Ups (C.P.N : ℝ) / 30 ≤ ((C.tn D w s).1 : ℝ) := (le_max_right _ _).trans hTu1
  obtain ⟨hnum1, hnum2, hnum3⟩ := esk_num hP hL hj hqb hu10 hu30 hTu4 hTy1 hTy2 hTy3
  set u' := eskU (C.P.N : ℝ) (C.tn D w s).2 with hu'
  obtain ⟨hadm', hXpos, hlogX, hyc, hy100⟩ := (hnu C rfl D A hset').2.2 w (hmem w hw).1 s
  have hν0 := C.νs_nonneg D w s
  set ν := C.νs D w s with hν
  have hν97 : L13 C.P.N (-0.97) ≤ ν := by
    have := (hnu C rfl D A hset').2.1 w (hmem w hw).1
    cases s
    · exact this.2
    · exact this.1
  have hz0Z : (((C.Z0c D w s c).toNat : ℕ) : ℤ) = C.Z0c D w s c :=
    Int.toNat_of_nonneg hZpos.le
  have hz0R : (((C.Z0c D w s c).toNat : ℕ) : ℝ) = (C.Z0c D w s c : ℝ) := by
    exact_mod_cast hz0Z
  have hz0pos : (0 : ℝ) < (((C.Z0c D w s c).toNat : ℕ) : ℝ) := by
    rw [hz0R]; exact_mod_cast hZpos
  have hnuz : nu ((((C.Z0c D w s c).toNat : ℕ) : ℝ)) (C.tn D w s).2 (C.tn D w s).1 ≤ 2 * ν := by
    have h2 := hcont _ _ hadm' _ hXpos (hlogX.trans (by norm_num)) _ hclose
    rw [← C.νs_eq D w s] at h2
    have h3 := (abs_le.1 h2).2
    have h4 : exp (-28 * C.P.llN ^ 2) ≤ 1 := by
      have : exp (-28 * C.P.llN ^ 2) ≤ exp 0 :=
        exp_le_exp.2 (by have := sq_nonneg C.P.llN; linarith only [this])
      simpa using this
    have h5 := mul_le_mul_of_nonneg_right h4 hν0
    linarith only [h3, h5]
  -- the gcd
  have hS : (3 * ((u' : ℝ) + 1) * log (((C.tn D w s).2 : ℕ) : ℝ)) ^ u' ≤ L13 C.P.N 0.034 := by
    have hs1 : (1 : ℝ) ≤ 80 * sqrt (((C.tn D w s).1 : ℕ) : ℝ) * ((u' : ℝ) + 1) := by
      have h1 : (1 : ℝ) ≤ sqrt (((C.tn D w s).1 : ℕ) : ℝ) := by
        rw [show (1 : ℝ) = sqrt 1 by simp]; exact sqrt_le_sqrt (by linarith only [hu10])
      have h2 : (0 : ℝ) ≤ (u' : ℝ) := Nat.cast_nonneg _
      nlinarith only [h1, h2]
    have hpw : 0 ≤ (3 * ((u' : ℝ) + 1) * log (((C.tn D w s).2 : ℕ) : ℝ)) ^ u' := by
      have : 0 ≤ log (((C.tn D w s).2 : ℕ) : ℝ) := by
        refine log_nonneg ?_
        have h1 : (2 : ℝ) ^ 100 ≤ (((C.tn D w s).2 : ℕ) : ℝ) := by exact_mod_cast hy100
        exact le_trans (by norm_num) h1
      positivity
    have := mul_le_mul_of_nonneg_right hs1 hpw
    nlinarith only [this, hnum3, hpw]
  -- box parameters
  have hW0 : 1 ≤ C.boxW0 D w₂ := by
    have : (1 : ℝ) ≤ C.boxW0 D w₂ := (one_le_exp (by positivity)).trans hpar1
    exact_mod_cast this
  have hCb1 : (1 : ℤ) ≤ max |w.1| |w.2| :=
    le_max_of_le_left (by rw [abs_of_nonneg (by omega)]; exact ha1)
  have hCb1r : (1 : ℝ) ≤ ((max |w.1| |w.2| : ℤ) : ℝ) := by exact_mod_cast hCb1
  set Cb : ℝ := ((max |w.1| |w.2| : ℤ) : ℝ) with hCb
  set W₀ : ℕ := C.boxW0 D w₂ with hW₀
  have hW0r : (1 : ℝ) ≤ W₀ := by exact_mod_cast hW0
  have hCbn : (1 : ℝ) ≤ Cb ^ C.boxN D := one_le_pow₀ hCb1r
  have hYpos : 0 < Cb ^ C.boxN D := by linarith only [hCbn]
  have hWpos : (0 : ℝ) < W₀ := by linarith only [hW0r]
  have hRminle : (C.boxRmin D w w₂ : ℝ) ≤
      exp (-32 * C.P.llN ^ 2) * ((W₀ : ℝ) * Cb ^ C.boxN D) := by
    have h := Nat.floor_le (show 0 ≤ exp (-32 * C.P.llN ^ 2) * (W₀ : ℝ) * Cb ^ C.boxN D by
      positivity)
    calc (C.boxRmin D w w₂ : ℝ) ≤ exp (-32 * C.P.llN ^ 2) * (W₀ : ℝ) * Cb ^ C.boxN D := h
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
  have hRmin1 : 1 ≤ C.boxRmin D w w₂ := by
    have h : (1 : ℝ) ≤ exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) *
        ((max |w.1| |w.2| : ℤ) : ℝ) ^ C.boxN D := by
      have e : exp (-32 * C.P.llN ^ 2) * ((W₀ : ℝ) * Cb ^ C.boxN D) =
          exp (-32 * C.P.llN ^ 2) * (C.boxW0 D w₂ : ℝ) *
            ((max |w.1| |w.2| : ℤ) : ℝ) ^ C.boxN D := by ring
      rw [← e]; exact hone
    unfold PolyCtx.boxRmin
    exact Nat.le_floor (by rw [Nat.cast_one]; exact h)
  have hx1 : exp (-27 * C.P.llN ^ 2) ≤ 1 / 100 := h27
  have hu1 : 1 ≤ u' := by rw [hu']; unfold eskU; omega
  obtain ⟨hQ, -⟩ := bx_Q_alg (x := exp (-27 * C.P.llN ^ 2)) hWpos hYpos hRminle hone
    (by linarith only [h32])
  have hg : ∀ m, C.gs D w s m ∈ Set.Icc (0 : ℝ) 1 := by
    have hgg := hgUV C rfl D A hset' w hw
    intro m
    cases s
    · exact hgg.2 m
    · exact hgg.1 m
  have hqf : s = true → (D.q : ℤ) ∣ C.f c w.1 w.2 := by
    intro hs'
    subst hs'
    exact C.sl_dvd D hcS (hmem w hw).1
  -- the window bound
  set Φ : ℤ → ℝ := fun z => if ∃ p ∈ C.P.Pbad w.1 w.2 Yf (C.tn D w s).2, (p : ℤ) ∣ z then
    (wt (C.tn D w s).2 (C.tn D w s).1 z : ℝ) else 0 with hΦdef
  have hwt01 : ∀ z : ℤ, (wt (C.tn D w s).2 (C.tn D w s).1
      (C.Z0c D w s c + C.lamS D w w₂ s * z) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro z
    have := hg (C.f c w.1 w.2 + C.lam D w w₂ * z)
    rwa [C.gs_shift_eq D w w₂ s c z hq0 hqf hql] at this
  have hΦ01 : ∀ z : ℤ, Φ (C.Z0c D w s c + C.lamS D w w₂ s * z) ∈ Set.Icc (0 : ℝ) 1 := by
    intro z
    simp only [hΦdef]
    split_ifs
    · exact hwt01 z
    · exact ⟨le_rfl, zero_le_one⟩
  have hΦzero : (D.q : ℤ) ∣ C.Z0c D w s c → (D.q : ℤ) ∣ (C.mAPs D w w₂ s : ℤ) → ∀ z : ℤ,
      Φ (C.Z0c D w s c + C.mAPs D w w₂ s * z) = 0 := by
    intro h1 h2 z
    simp only [hΦdef]
    rw [hzero h1 h2 z]
    simp
  have hav : ¬ ((D.q : ℤ) ∣ C.Z0c D w s c ∧ (D.q : ℤ) ∣ (C.mAPs D w w₂ s : ℤ)) →
      ∀ R ∈ Finset.Icc (C.boxRmin D w w₂) (C.boxRn D w w₂),
        1 / (2 * R + 1 : ℝ) * ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
          Φ (((C.Z0c D w s c).toNat : ℤ) + (C.mAPs D w w₂ s : ℤ) * t) ≤
          2 * L13 C.P.N (-0.896) * ν := by
    intro hnb R hR
    obtain ⟨hR1, hR2⟩ := Finset.mem_Icc.1 hR
    obtain ⟨hA4, -, -, hXe, hHX⟩ := hAP hnb R hR
    have hgB : ((Nat.gcd (C.Z0c D w s c).toNat (C.mAPs D w w₂ s) : ℕ) : ℝ) ≤ C.P.B :=
      (hgcd C rfl D A hset' w hw w₂ hw₂ hcross0 s c hcS hZpos hnb).trans (min_le_left _ _)
    exact esk_avg_core hP hL h363 hHyp.1.1 hA4 hgB ha1 haN hb1 hbN hab1 (hsqy s) hY1 hYN hm0
      (le_trans hRmin1 hR1) (by exact_mod_cast hz0pos) hXe hHX hmR hu1 hnum1 hnum2 hS hnuz hx1
  have hΛ0 : 0 ≤ Lambda13 (C.P.N : ℝ) := by linarith only [hΛ]
  have hL1 : L13 C.P.N (-1.86) ≤ 1 := by
    unfold L13; exact Real.exp_le_one_iff.2 (by linarith only [hΛ0])
  have hη : L23 C.P.N (-7) ≤ L13 C.P.N (-0.89) * ν / 100 := by
    have e : L13 C.P.N (-1.86) = L13 C.P.N (-0.89) * L13 C.P.N (-0.97) := by
      rw [L13_mul]; norm_num
    have := mul_le_mul_of_nonneg_left hν97 (show 0 ≤ L13 C.P.N (-0.89) from (exp_pos _).le)
    rw [e] at n2
    have h0 : 0 ≤ L23 C.P.N (-7) := (exp_pos _).le
    linarith only [n2, this, h0]
  have hη1 : L23 C.P.N (-7) ≤ 1 / 1000 := by
    have : 0 ≤ L13 C.P.N (-1.86) := (exp_pos _).le
    linarith only [n2, hL1]
  have hbx := C.bx_pt_gen D w w₂ s c (C.badg D w s Yf) Φ (Rn := C.boxRn D w w₂)
    (Rmin := C.boxRmin D w w₂) (hi := 2 * L13 C.P.N (-0.896) * ν) (Cb := Cb)
    (ρ' := exp (-27 * C.P.llN ^ 2) / 10) (η' := L23 C.P.N (-7))
    hn hn1 (by omega) (by omega) hab1 hpar2 rfl hpar4 hCb
    (fun S => C.badg_shift D w w₂ s c Yf hq0 hqf hql S) hΦ01
    (mul_nonneg (mul_nonneg (by norm_num) (exp_pos _).le) hν0) (by positivity)
    (exp_pos _).le hZpos hΦzero hav hQ hpar3
  refine hbx.trans ?_
  exact esk_boxpt_alg (exp_pos _).le hν0 n3 (exp_pos _).le (by positivity) hη hη1
    (by linarith only [hx1])

open Classical in
/-- **`E_sk`, one side, `P₀`-expectation** (PDF p. 37): `E_{U_s}[badg] ≤ L_N(1/3,−0.86)ν_s + 2ε`
(box mixture `exists_E0_sl_boxAvg_bounds`, the tail `P₀(B̃ ∖ B̃_mid) ≤ ε`, and
`exists_boxAvg_badg_le`). -/
theorem E0_sl_badg_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w ∈ A, ∀ s : Bool, ∀ Yf : ℕ, 1 ≤ Yf →
      (Yf : ℝ) ≤ (P.N : ℝ) ^ (P.J ^ 2 + 2 * P.J) →
      C.E0 (C.sl D s) (fun c => C.badg D w s Yf (C.f c w.1 w.2)) ≤
        L13 P.N (-0.86) * C.νs D w s + 2 * L13 P.N (-5) := by
  refine ((exists_boxAvg_badg_le hC).and (exists_E0_sl_boxAvg_bounds.and (Z0_sl_pos_and_tails_le.and
    (box_shift_numeric.and (gU_gV_mem_Icc.and ((latBoxPrim_card_ν_tn_bounds hC).and
    esk_numeric)))))).mono ?_
  rintro P hP ⟨hpt, hsm, htail, ⟨hL, h27, h32, h1000, h5, h7⟩, hgUV, hnu,
    ⟨n1, n2, n3, n4, n5⟩⟩ C hCP D A hset w hw s Yf hY1 hYN
  subst hCP
  obtain ⟨w₂, hw₂, hpt'⟩ := hpt C rfl D A hset w hw
  obtain ⟨hZpos, htmid, htlinf⟩ := htail C rfl D A hset s
  have hgg := hgUV C rfl D A hset w hw
  have hg : ∀ m, C.gs D w s m ∈ Set.Icc (0 : ℝ) 1 := by
    intro m; cases s
    · exact hgg.2 m
    · exact hgg.1 m
  have hΦ : ∀ c, C.badg D w s Yf (C.f c w.1 w.2) ∈ Set.Icc (0 : ℝ) 1 :=
    fun c => C.badg_mem D w s Yf hg _
  obtain ⟨el, hel0, hel, hm1, hm2⟩ := hsm C rfl D A hset w₂ hw₂ s _ hΦ
  have hν0 := C.νs_nonneg D w s
  have hUB : C.sl D s ⊆ C.Bt := by
    intro c hc
    cases s
    · rw [PolyCtx.sl_false] at hc
      exact (Finset.mem_filter.1 hc).1
    · rw [PolyCtx.sl_true] at hc
      exact (Finset.mem_filter.1 hc).1
  have hAB : ∀ c ∈ C.sl D s, c ∈ C.Bmid → C.boxAvg (C.boxN D) (C.boxW0 D w₂)
      (C.boxδ D w₂ (C.boxN D)) (fun c' => C.badg D w s Yf (C.f c' w.1 w.2)) c ≤
      (fun _ => L13 C.P.N (-0.89) * C.νs D w s) c := fun c hc hcB =>
    hpt' s Yf hY1 hYN c (Finset.mem_inter.2 ⟨hc, hcB⟩)
  have hA1 : ∀ c, C.boxAvg (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D))
      (fun c' => C.badg D w s Yf (C.f c' w.1 w.2)) c ≤ 1 :=
    fun c => (C.boxAvg_mem (C.boxN D) (C.boxW0 D w₂) (C.boxδ D w₂ (C.boxN D)) hΦ c).2
  have hgl := C.E0_good_le C.Bmid hUB hAB hA1
    (fun _ => mul_nonneg (exp_pos _).le hν0)
  rw [C.E0_const hZpos.ne'] at hgl
  have hP0 : C.P0 (C.sl D s) (C.Bt \ C.Bmid) ≤ L13 C.P.N (-5) := by
    refine C.P0_sub_le hZpos htmid ?_
    intro c hc
    obtain ⟨hcU, hcB⟩ := Finset.mem_inter.1 hc
    exact Finset.mem_sdiff.2 ⟨hcU, (Finset.mem_sdiff.1 hcB).2⟩
  have hν97 : L13 C.P.N (-0.97) ≤ C.νs D w s := by
    have := (hnu C rfl D A hset).2.1 w (C.A_subset_latBoxPrim hset.2.2.2.2.2 hw)
    cases s
    · exact this.2
    · exact this.1
  have hε0 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have hL89 : 0 ≤ L13 C.P.N (-0.89) := (exp_pos _).le
  have hel' : el ≤ 1 / 100 := by
    have := exp_pos (-32 * C.P.llN ^ 2)
    linarith
  have hεKν : L13 C.P.N (-5) ≤ L13 C.P.N (-0.89) * C.νs D w s :=
    n1.trans (mul_le_mul_of_nonneg_left hν97 hL89)
  refine esk_asm2 (Kp := L13 C.P.N (-0.89)) hel' hε0 ?_ hm1 (by linarith only [hgl, hP0])
    (mul_nonneg hL89 hν0)
  have h1 := mul_le_mul_of_nonneg_right n4 hν0
  nlinarith only [h1, hεKν, hL89, hν0]

theorem esk_exp_le (r J : ℕ) (hr : 2 * r ≤ J + 1) (hJ : 4 ≤ J) :
    2 * r ^ 2 + 4 * r + 2 ≤ J ^ 2 + 2 * J := by
  rcases Nat.lt_or_ge J 5 with h | h
  · have : J = 4 := by omega
    subst this
    have : r ≤ 2 := by omega
    interval_cases r <;> omega
  · nlinarith [Nat.mul_le_mul hr hr, Nat.mul_le_mul_right J h]

theorem esk_natAbs_sub_le {x y : ℤ} {M : ℕ} (hx : 0 ≤ x) (hx' : x ≤ M) (hy : 0 ≤ y)
    (hy' : y ≤ M) : (x - y).natAbs ≤ M := by omega


theorem esk_cross_le {N : ℕ} {a b a' b' : ℤ} (ha : 1 ≤ a) (ha2 : a ≤ N) (hb : 1 ≤ b)
    (hb2 : b ≤ N) (ha' : 1 ≤ a') (ha2' : a' ≤ N) (hb' : 1 ≤ b') (hb2' : b' ≤ N) :
    (b * a' - a * b').natAbs ≤ N * N := by
  have hx : b * a' ≤ ((N * N : ℕ) : ℤ) := by
    push_cast; exact mul_le_mul hb2 ha2' (by omega) (by omega)
  have hy : a * b' ≤ ((N * N : ℕ) : ℤ) := by
    push_cast; exact mul_le_mul ha2 hb2' (by omega) (by omega)
  exact esk_natAbs_sub_le (mul_nonneg (by omega) (by omega)) hx
    (mul_nonneg (by omega) (by omega)) hy

/-- **`Y_forb(a)`** (PDF p. 37): `1 ≤ Y_forb(a) = R_anc ∏_t Δ_t(a) y*_{t,1} y*_{t,2}`
(`¬ q ∣ R_anc`, `Δ_t(a) ≠ 0` by `A_alg`(i), `y* ≥ 1`) and `Y_forb(a) N² ≤ N^{J²+2J}`
(each of the `r²` factors of `R_anc` and each `Δ_t(a)` is `≤ N²`, each `y* ≤ N`;
`r ≤ (J+1)/2`, `J ≥ 4`). -/
theorem one_le_Yforb_and_mul_N_sq_le : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w ∈ A, 1 ≤ PolyCtx.Yforb D w ∧
      (PolyCtx.Yforb D w : ℝ) * (P.N : ℝ) ^ 2 ≤ (P.N : ℝ) ^ (P.J ^ 2 + 2 * P.J) := by
  classical
  refine Params.evLargeN.mono fun P hP hL => ?_
  intro C hCP D A hset w hw
  subst hCP
  obtain ⟨hHyp, -, hNH, -, -, hcl⟩ := hset
  have hNH' := hNH
  obtain ⟨hj, hqp, hqb, hqexc, hrq, hns, hr, hall, hstep, hlast, hnq⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  have hE1 := C.ev_Efun_pos hP hL hBq hqQ
  have hN1 : 1 ≤ C.P.N := by
    have h := hL.logN
    have h0 : C.P.N ≠ 0 := by rintro h0; rw [h0] at h; simp at h; linarith
    exact Nat.one_le_iff_ne_zero.2 h0
  have hwB : w ∈ C.P.Bq D.q :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 (C.A_subset_latBoxPrim hcl hw)).1).1
  obtain ⟨a1, a2, a3, a4⟩ := C.ev_box_ints hwB
  have hEN := esk_E_le_N hP hL hBq hqQ
  -- the ancestors
  have hanc : ∀ t : Fin D.r, 1 ≤ (D.astar t).1 ∧ (D.astar t).1 ≤ (C.P.N : ℤ) ∧
      1 ≤ (D.astar t).2 ∧ (D.astar t).2 ≤ (C.P.N : ℤ) := by
    intro t
    obtain ⟨hB', hQ'⟩ := Params.bucket_range hP hL (hall t).2.1
    have hE1' := C.ev_Efun_pos hP hL hB' hQ'
    have hEN' := esk_E_le_N hP hL hB' hQ'
    obtain ⟨b1, b2, b3, b4⟩ := C.ev_box_ints (hall t).2.2.1
    refine ⟨by omega, by omega, by omega, by omega⟩
  -- `Δ_t(a) ≠ 0`, `≤ N²`
  have hΔ0 : ∀ t : Fin D.r, 1 ≤ D.anc.Δ t w := by
    intro t
    have h1 := hcl.1 hw
    unfold Params.A0clean at h1
    have h2 := (Finset.mem_filter.1 h1).1
    unfold Params.Aalg at h2
    have h3 := ((Finset.mem_filter.1 h2).2.2 (show Fin D.anc.r from t)).1
    obtain ⟨c1, c2, c3, c4⟩ := hanc t
    by_contra h0
    have h0' : D.anc.Δ t w = 0 := by omega
    have h3' : (D.astar t).1 * (C.P.Efun D.q : ℤ) ≤ (C.P.Mwed : ℤ) * (D.anc.Δ t w : ℤ) := by
      exact_mod_cast h3
    rw [h0'] at h3'
    have : 0 < (D.astar t).1 * (C.P.Efun D.q : ℤ) := mul_pos (by omega) (by exact_mod_cast hE1)
    simp at h3'
    omega
  have hw1 : 1 ≤ w.1 ∧ w.1 ≤ (C.P.N : ℤ) ∧ 1 ≤ w.2 ∧ w.2 ≤ (C.P.N : ℤ) := by
    refine ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨d1, d2, d3, d4⟩ := hw1
  have hΔle : ∀ t : Fin D.r, D.anc.Δ t w ≤ C.P.N * C.P.N := by
    intro t
    obtain ⟨c1, c2, c3, c4⟩ := hanc t
    exact esk_cross_le c1 c2 c3 c4 d1 d2 d3 d4
  have hRanc : D.anc.Ranc ≤ (C.P.N * C.P.N) ^ (D.r * D.r) := by
    unfold AncestorData.Ranc
    refine (Finset.prod_le_pow_card _ _ ((C.P.N * C.P.N) ^ D.r) fun t₁ _ => ?_).trans
      (le_of_eq (by rw [Finset.card_univ, Fintype.card_fin, ← pow_mul]; rfl))
    refine (Finset.prod_le_pow_card _ _ (C.P.N * C.P.N) fun t₂ _ => ?_).trans
      (le_of_eq (by rw [Finset.card_univ, Fintype.card_fin]; rfl))
    split_ifs
    · obtain ⟨c1, c2, c3, c4⟩ := hanc t₁
      obtain ⟨e1, e2, e3, e4⟩ := hanc t₂
      exact esk_cross_le c1 c2 c3 c4 e1 e2 e3 e4
    · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hyS : ∀ t : Fin D.r, 1 ≤ D.yS t ∧ D.yS t ≤ C.P.N ∧ 1 ≤ D.yO t ∧ D.yO t ≤ C.P.N := by
    intro t
    obtain ⟨-, -, -, -, -, h1, h2, h3, h4, -⟩ := hall t
    exact ⟨h1, h2, h3, h4⟩
  have hprod : ∏ t : Fin D.r, D.anc.Δ t w * D.yS t * D.yO t ≤
      (C.P.N * C.P.N * C.P.N * C.P.N) ^ D.r := by
    refine (Finset.prod_le_pow_card _ _ (C.P.N * C.P.N * C.P.N * C.P.N) fun t _ => ?_).trans
      (by simp)
    obtain ⟨-, h2, -, h4⟩ := hyS t
    exact Nat.mul_le_mul (Nat.mul_le_mul (hΔle t) h2) h4
  have hYle : PolyCtx.Yforb D w ≤ C.P.N ^ (2 * D.r ^ 2 + 4 * D.r) := by
    unfold PolyCtx.Yforb
    calc D.anc.Ranc * ∏ t : Fin D.r, D.anc.Δ t w * D.yS t * D.yO t
        ≤ (C.P.N * C.P.N) ^ (D.r * D.r) * (C.P.N * C.P.N * C.P.N * C.P.N) ^ D.r :=
          Nat.mul_le_mul hRanc hprod
      _ = C.P.N ^ (2 * D.r ^ 2 + 4 * D.r) := by
          have e1 : (C.P.N * C.P.N) ^ (D.r * D.r) = C.P.N ^ (2 * D.r ^ 2) := by
            rw [show C.P.N * C.P.N = C.P.N ^ 2 by ring, ← pow_mul]; congr 1; ring
          have e2 : (C.P.N * C.P.N * C.P.N * C.P.N) ^ D.r = C.P.N ^ (4 * D.r) := by
            rw [show C.P.N * C.P.N * C.P.N * C.P.N = C.P.N ^ 4 by ring, ← pow_mul]
          rw [e1, e2, ← pow_add]
  have hpos : 1 ≤ PolyCtx.Yforb D w := by
    unfold PolyCtx.Yforb
    refine Nat.mul_pos (Nat.pos_of_ne_zero fun h => hnq (h ▸ dvd_zero _)) ?_
    exact Finset.prod_pos fun t _ => Nat.mul_pos (Nat.mul_pos (hΔ0 t) (hyS t).1) (hyS t).2.2.1
  refine ⟨hpos, ?_⟩
  have hJ4 := Params.four_le_J hP hL
  have hN1r : (1 : ℝ) ≤ C.P.N := by exact_mod_cast hN1
  have h1 : (PolyCtx.Yforb D w : ℝ) ≤ (C.P.N : ℝ) ^ (2 * D.r ^ 2 + 4 * D.r) := by
    exact_mod_cast hYle
  calc (PolyCtx.Yforb D w : ℝ) * (C.P.N : ℝ) ^ 2
      ≤ (C.P.N : ℝ) ^ (2 * D.r ^ 2 + 4 * D.r) * (C.P.N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (C.P.N : ℝ) ^ (2 * D.r ^ 2 + 4 * D.r + 2) := by rw [← pow_add]
    _ ≤ (C.P.N : ℝ) ^ (C.P.J ^ 2 + 2 * C.P.J) :=
        pow_le_pow_right₀ hN1r (esk_exp_le D.r C.P.J (by omega) hJ4)

open Classical in
/-- **`E_sk`, `E_2` part (`O` side)** (PDF p. 37): the one-sided average over
`U_O` of `g_V(f(a₁)) 1[∃ p ∈ P_bad(a₁, Y_forb; y_{2,a₁}), p ∣ f(a₁)]`.
Lemma 3.6(3) along the box shift of an AP-admissible partner `a₂` (`ap_pt`, `u′ =
⌈0.52Λ_{2/3}/ln(y_{2,a₁}/2)⌉ + 4`, `Y_forb(a₁) ≤ N^{J²+2J}`, `a₁ ≥ ¾E_q > √y(j)`) bounds the window
averages by `(3(u′+1) ln y)^{u′} L_N(1/3,−0.93) ν(z₀) ≤ L_N(1/3,−0.89) ν₂(a₁)`; `box_window` as in
`boxAvg_gs_le_of_classB` and the tail `P₀(B̃ ∖ B̃_mid) ≤ ε` give the additive error. -/
theorem E0_sliceO_Pbad_gV_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w ∈ A,
      C.E0 (C.sliceO D) (fun c =>
          if ∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned2 D w).2, (p : ℤ) ∣ C.f c w.1 w.2
          then C.gV D w (C.f c w.1 w.2) else 0) ≤
        L13 P.N (-0.85) * C.ν2 D w + 2 * L13 P.N (-5) := by
  refine ((E0_sl_badg_le hC).and (one_le_Yforb_and_mul_N_sq_le.and (esk_numeric.and
    Params.evLargeN))).mono ?_
  rintro P hP ⟨hside, hyf, ⟨-, -, -, -, n5⟩, hL⟩ C hCP D A hset w hw
  subst hCP
  obtain ⟨hY1, hYN2⟩ := hyf C rfl D A hset w hw
  have hN1 : (1 : ℝ) ≤ (C.P.N : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ C.P.N := by
      have h := hL.logN
      have h0 : C.P.N ≠ 0 := by rintro h0; rw [h0] at h; simp at h; linarith
      exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    exact one_le_pow₀ this
  have hYN : (PolyCtx.Yforb D w : ℝ) ≤ (C.P.N : ℝ) ^ (C.P.J ^ 2 + 2 * C.P.J) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hN1).trans hYN2
  have h := hside C rfl D A hset w hw false (PolyCtx.Yforb D w) hY1 hYN
  have e : (fun c => if ∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned2 D w).2,
      (p : ℤ) ∣ C.f c w.1 w.2 then C.gV D w (C.f c w.1 w.2) else 0) =
      fun c => C.badg D w false (PolyCtx.Yforb D w) (C.f c w.1 w.2) := by
    funext c; simp [PolyCtx.badg, PolyCtx.gs, PolyCtx.tn]
  rw [e, ← C.sl_false]
  have hν : C.νs D w false = C.ν2 D w := rfl
  rw [hν] at h
  have hν0 := C.ν2_nonneg D w
  have hpos : 0 < L13 C.P.N (-0.86) := exp_pos _
  have h86 : L13 C.P.N (-0.86) ≤ L13 C.P.N (-0.85) := by linarith only [n5, hpos]
  have := mul_le_mul_of_nonneg_right h86 hν0
  linarith only [h, this]

namespace PolyCtx

variable (C : PolyCtx)

/-- Iterated form of the product expectation: first `E_{U}` over `c̃_S` at fixed `c̃_O`. -/
theorem E2_iter (U U' : Finset C.Vec) (Φ : C.Vec → C.Vec → ℝ) :
    C.E2 U U' Φ = C.E0 U' (fun cO => C.E0 U (fun cS => Φ cS cO)) := by
  unfold E2 E0
  have h1 : ∀ cO : C.Vec, C.GLap cO * ((∑ cS ∈ U, C.GLap cS * Φ cS cO) / C.Z0 U) =
      (∑ cS ∈ U, C.GLap cS * C.GLap cO * Φ cS cO) / C.Z0 U := by
    intro cO
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun cS _ => by ring
  simp only [h1]
  rw [← Finset.sum_div, Finset.sum_comm, div_div]

open Classical in
/-- `Y_cross(c̃_O)`: the product of the primes of `(B, y(j)]` dividing `f_{c̃_O}(a)`. -/
noncomputable def Ycross (D : NodeData) (w : ℤ × ℤ) (cO : C.Vec) : ℕ :=
  ∏ p ∈ (Finset.Ioc C.P.B (C.P.ycap D.j)).filter
    (fun p : ℕ => p.Prime ∧ (p : ℤ) ∣ C.f cO w.1 w.2), p

end PolyCtx

/-- **`Y_cross`** (PDF p. 37): for `c̃_O ∈ U_O`, `f_{c̃_O}(a) ∈ (0, 2N]`
(`fbounds`, `M a^d ≤ N`), so the product `Y_cross` of its distinct primes in `(B, y(j)]` satisfies
`1 ≤ Y_cross ≤ f ≤ N²`. -/
theorem one_le_Ycross_le_N_sq : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w ∈ A, ∀ cO ∈ C.sliceO D,
      1 ≤ C.Ycross D w cO ∧ (C.Ycross D w cO : ℝ) ≤ (P.N : ℝ) ^ 2 := by
  classical
  refine (f_bounds_of_mem_Bq.and Params.evLargeN).mono ?_
  rintro P hP ⟨hfb, hL⟩ C hCP D A hset w hw cO hcO
  subst hCP
  have hcBt : cO ∈ C.Bt := (Finset.mem_filter.1 hcO).1
  obtain ⟨hHyp, -, hNH, -, -, hcl⟩ := hset
  obtain ⟨-, hqp, hqb, -⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  have hwB : w ∈ C.P.Bq D.q :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 (C.A_subset_latBoxPrim hcl hw)).1).1
  obtain ⟨hFlo, hFhi⟩ := hfb C rfl hHyp cO hcBt D.q hBq hqQ w hwB
  obtain ⟨hX0, -, hXN⟩ := Params.alg_X_range hP hL hBq hqQ hwB
  have hXq : (((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d : ℚ) : ℝ) = (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d := by
    push_cast; ring
  rw [hXq] at hXN
  have hX0' : (0 : ℝ) < (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d := by
    have : (0 : ℚ) < (C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d := hX0
    exact_mod_cast this
  have hN0 : (0 : ℝ) < C.P.N := by
    have h := hL.logN
    have h0 : C.P.N ≠ 0 := by rintro h0; rw [h0] at h; simp at h; linarith
    exact_mod_cast Nat.pos_of_ne_zero h0
  have hXN' : (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d ≤ C.P.N :=
    (Real.log_le_log_iff hX0' hN0).1 hXN
  have hN2 : (2 : ℝ) ≤ C.P.N := by
    have h := hL.logN
    by_contra hlt
    push Not at hlt
    have : log (C.P.N : ℝ) ≤ log 2 := log_le_log hN0 hlt.le
    have := Real.log_two_lt_d9
    linarith
  have hK := Params.Kξ_ge_exp hP hL
  have hK2 : (2 : ℝ) ≤ C.P.Kξ := by
    have h1 := Real.add_one_le_exp (29.9 * C.P.llN ^ 2)
    have hll : (105 : ℝ) ≤ C.P.llN := hL.loglog
    nlinarith [sq_nonneg C.P.llN]
  have hKpos : (0 : ℝ) < C.P.Kξ := by linarith
  have hinv : 1 / (C.P.Kξ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK2
  have hinv0 : 0 ≤ 1 / (C.P.Kξ : ℝ) := by positivity
  have hfpos : (0 : ℝ) < (C.f cO w.1 w.2 : ℝ) := by
    have : (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d * (1 - 1 / C.P.Kξ) ≥
        (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hX0'.le
    linarith
  have hfle : (C.f cO w.1 w.2 : ℝ) ≤ (C.P.N : ℝ) ^ 2 := by
    have h1 : (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d * (1 + 2 / C.P.Kξ) ≤
        (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d * 2 :=
      mul_le_mul_of_nonneg_left (by
        have : 2 / (C.P.Kξ : ℝ) = 2 * (1 / C.P.Kξ) := by ring
        linarith) hX0'.le
    nlinarith
  have hfZ : 0 < C.f cO w.1 w.2 := by exact_mod_cast hfpos
  have hfnat : ((C.f cO w.1 w.2).natAbs : ℤ) = C.f cO w.1 w.2 := Int.natAbs_of_nonneg hfZ.le
  have hdvd : C.Ycross D w cO ∣ (C.f cO w.1 w.2).natAbs := by
    unfold PolyCtx.Ycross
    refine Finset.prod_primes_dvd _ (fun p hp => (Finset.mem_filter.1 hp).2.1.prime)
      (fun p hp => Int.natCast_dvd.1 (Finset.mem_filter.1 hp).2.2)
  have hpos : 0 < C.Ycross D w cO := by
    unfold PolyCtx.Ycross
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.1.pos
  refine ⟨hpos, ?_⟩
  have h1 : C.Ycross D w cO ≤ (C.f cO w.1 w.2).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 hfZ.ne') hdvd
  have h2 : ((C.Ycross D w cO : ℕ) : ℝ) ≤ (C.f cO w.1 w.2 : ℝ) := by
    have : ((C.Ycross D w cO : ℕ) : ℤ) ≤ C.f cO w.1 w.2 := by
      have := Int.ofNat_le.2 h1
      omega
    exact_mod_cast this
  exact h2.trans hfle

open Classical in
theorem Params.Pbad_mono (P : Params) (a b : ℤ) {Yf Yf' : ℕ} (h : Yf ∣ Yf') (y : ℕ) :
    P.Pbad a b Yf y ⊆ P.Pbad a b Yf' y := by
  intro p hp
  unfold Params.Pbad at hp ⊢
  rw [Finset.mem_filter] at hp ⊢
  obtain ⟨hI, hpr, h1⟩ := hp
  refine ⟨hI, hpr, ?_⟩
  rcases h1 with h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl (dvd_trans h1 h)))
  · exact Or.inr (Or.inr (Or.inr h1))

open Classical in
/-- **`E_sk` pointwise event inclusion** (PDF p. 37): for `c̃_S ∈ U_S`,
`c̃_O ∈ U_O`: `1_{E_1 ∨ E_3} X_a ≤ g_V(f_{c̃_O}(a)) · badg_{S}(Y_forb Y_cross)(f_{c̃_S}(a))`.
`E_3`'s prime `p ∈ (B, y(j)]` divides `f_{c̃_O}(a)`, so `p ∣ Y_cross`; it divides `f_{c̃_S}(a)`,
`p ≠ q` (`p ≤ y(j) < q`) so `p ∣ f_{c̃_S}(a)/q`, and `p ≤ y_{1,a}` as `g_U = 0` otherwise
(`wt_zero_of_prime_dvd`). -/
theorem Xa_ind_Pbad_S_or_common_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w ∈ A, ∀ cS ∈ C.sliceS D, ∀ cO ∈ C.sliceO D,
      (if (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2,
                (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨
              (∃ p : ℕ, p.Prime ∧ C.P.B < p ∧ p ≤ C.P.ycap D.j ∧
                (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2)
          then C.Xa D w cS cO else 0) ≤
        C.gV D w (C.f cO w.1 w.2) *
          C.badg D w true (PolyCtx.Yforb D w * C.Ycross D w cO) (C.f cS w.1 w.2) := by
  refine ((latBoxPrim_card_ν_tn_bounds hC).and (gU_gV_mem_Icc.and Params.evLargeN)).mono ?_
  rintro P hP ⟨hnu, hgUV, hL⟩ C hCP D A hset w hw cS hcS cO hcO
  subst hCP
  have hset' := hset
  obtain ⟨hHyp, -, hNH, -, -, hcl⟩ := hset
  obtain ⟨hj, hqp, hqb, -⟩ := hNH
  have hmem : w ∈ C.P.latBoxPrim D.q D.rq := C.A_subset_latBoxPrim hcl hw
  obtain ⟨hgU, hgV⟩ := hgUV C rfl D A hset' w hw
  have hq0 : (D.q : ℤ) ≠ 0 := by exact_mod_cast hqp.ne_zero
  have hqm : (D.q : ℤ) ∣ C.f cS w.1 w.2 := C.sl_dvd D (show cS ∈ C.sl D true from hcS) hmem
  have hyq : C.P.ycap D.j < D.q := lt_of_le_of_lt (Params.ycap_le hP hL hj) hqb.1
  obtain ⟨hadm1, -, -, hyc, hy100⟩ := (hnu C rfl D A hset').2.2 w hmem true
  have hu10 : 10 ≤ (C.tuned1 D w).1 := by
    have := le_trans (le_max_left (10 : ℝ) _) hadm1.2.2.1
    exact_mod_cast this
  have hy100' : 2 ^ 100 ≤ (C.tuned1 D w).2 := hy100
  have hRHS0 : 0 ≤ C.gV D w (C.f cO w.1 w.2) *
      C.badg D w true (PolyCtx.Yforb D w * C.Ycross D w cO) (C.f cS w.1 w.2) :=
    mul_nonneg (hgV _).1 (C.badg_mem D w true _ (fun m => hgU m) _).1
  by_cases hE : (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2,
                (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨
              (∃ p : ℕ, p.Prime ∧ C.P.B < p ∧ p ≤ C.P.ycap D.j ∧
                (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2)
  swap
  · rw [ite_eq_right hE]; exact hRHS0
  rw [ite_eq_left hE, C.Xa_eq_gUV]
  by_cases hz : C.gU D w (C.f cS w.1 w.2) = 0
  · rw [hz, zero_mul]; exact hRHS0
  have hcond : ∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w * C.Ycross D w cO)
      (C.tuned1 D w).2, (p : ℤ) ∣ C.f cS w.1 w.2 / D.q := by
    rcases hE with ⟨p, hp, hpd⟩ | ⟨p, hpp, hBp, hpy, hpS, hpO⟩
    · exact ⟨p, Params.Pbad_mono C.P w.1 w.2 (Dvd.intro _ rfl) _ hp, hpd⟩
    · have hpq : p ≠ D.q := by
        intro h
        rw [h] at hpy
        exact absurd hyq (not_lt.2 hpy)
      obtain ⟨m', hm'⟩ := hqm
      have hdiv : C.f cS w.1 w.2 / (D.q : ℤ) = m' := by
        rw [hm']; exact Int.mul_ediv_cancel_left _ hq0
      have hpm : (p : ℤ) ∣ m' := by
        have hp' : (p : ℤ) ∣ (D.q : ℤ) * m' := hm' ▸ hpS
        rcases (Nat.prime_iff_prime_int.1 hpp).dvd_or_dvd hp' with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp hqp).1 (Int.natCast_dvd_natCast.1 h)) hpq
        · exact h
      have hpy1 : p ≤ (C.tuned1 D w).2 := by
        by_contra hlt
        push Not at hlt
        apply hz
        show (wt (C.tuned1 D w).2 (C.tuned1 D w).1 (C.f cS w.1 w.2 / D.q) : ℝ) = 0
        rw [hdiv, wt_zero_of_prime_dvd hy100' hu10 hpp hlt hpm]
        simp
      refine ⟨p, ?_, by rw [hdiv]; exact hpm⟩
      unfold Params.Pbad
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨hBp, hpy1⟩, hpp, Or.inr (Or.inr (Or.inl ?_))⟩
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun p : ℕ => p)
        (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hBp, hpy⟩, hpp, hpO⟩)) _
  have hb : C.badg D w true (PolyCtx.Yforb D w * C.Ycross D w cO) (C.f cS w.1 w.2) =
      C.gU D w (C.f cS w.1 w.2) := by
    unfold PolyCtx.badg
    rw [ite_eq_left (by simpa [PolyCtx.tn] using hcond)]
    rfl
  rw [hb, mul_comm]

open Classical in
/-- **`E_sk`, `E_1 ∨ E_3` part (`S` side, conditioned on `c̃_O`)** (PDF p. 37): for fixed
`c̃_O ∈ U_O` the product `Y_cross(c̃_O)` of the primes of `(B, y(j)]` dividing `f_{c̃_O}(a₁)` is
`≤ N²`, so `E_1 ∨ E_3` is, on the support of `g_U`, the event `∃ p ∈ P_bad(a₁, Y_forb Y_cross;
y_{1,a₁}), p ∣ f_{c̃_S}(a₁)/q`, with `Y_forb Y_cross ≤ N^{J²+2J}`. The one-sided bound
`E0_sl_badg_le` (Lemma 3.6(3) along the `U_S`-box shift of an AP-admissible partner) holds for
each `c̃_O`; the average over `c̃_O` against `g_V` gives `E_{U_O}[g_V] ≤ min(1, (1+4x)ν₂(a₁))`. -/
theorem E2_Xa_Pbad_S_or_common_le (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w ∈ A,
      C.E2 (C.sliceS D) (C.sliceO D) (fun cS cO =>
          if (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2,
                (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨
              (∃ p : ℕ, p.Prime ∧ C.P.B < p ∧ p ≤ C.P.ycap D.j ∧
                (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2)
          then C.Xa D w cS cO else 0) ≤
        L13 P.N (-0.85) * C.νν D w + 4 * L13 P.N (-5) := by
  refine ((E0_sl_badg_le hC).and (one_le_Yforb_and_mul_N_sq_le.and (one_le_Ycross_le_N_sq.and
    ((Xa_ind_Pbad_S_or_common_le hC).and ((exists_E0_gs_bounds hC).and (gU_gV_mem_Icc.and
    (esk_numeric.and (exp_neg_llN_sq_small.and Params.evLargeN)))))))).mono ?_
  rintro P hP ⟨hside, hyf, hcr, hind, hsd, hgUV, ⟨-, -, -, -, n5⟩, ⟨hx1, -, -⟩, hL⟩ C hCP D A
    hset w hw
  subst hCP
  obtain ⟨hY1, hYN2⟩ := hyf C rfl D A hset w hw
  obtain ⟨Eq, -, -, hEq⟩ := hsd C rfl D A hset
  obtain ⟨hgU, hgV⟩ := hgUV C rfl D A hset w hw
  have hε0 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have hK0 : 0 ≤ L13 C.P.N (-0.86) := (exp_pos _).le
  have hν1 := C.ν1_nonneg D w
  have hν2 := C.ν2_nonneg D w
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  -- the `O`-side average of `g_V`
  have hb : C.E0 (C.sliceO D) (fun c => C.gV D w (C.f c w.1 w.2)) ≤
      (1 + 4 * exp (-27 * C.P.llN ^ 2)) * C.ν2 D w := (hEq w hw false).1
  have hg1 := (C.E0_mem_Icc (U := C.sliceO D) (φ := fun c => C.gV D w (C.f c w.1 w.2))
    fun c => hgV _).2
  have hg0 := (C.E0_mem_Icc (U := C.sliceO D) (φ := fun c => C.gV D w (C.f c w.1 w.2))
    fun c => hgV _).1
  -- the `S`-side average at fixed `c̃_O`
  have hN1 : (1 : ℝ) ≤ (C.P.N : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ C.P.N := by
      have h := hL.logN
      have h0 : C.P.N ≠ 0 := by rintro h0; rw [h0] at h; simp at h; linarith
      exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    exact one_le_pow₀ this
  have key : ∀ cO ∈ C.sliceO D, C.E0 (C.sliceS D) (fun cS =>
      if (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2,
                (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨
              (∃ p : ℕ, p.Prime ∧ C.P.B < p ∧ p ≤ C.P.ycap D.j ∧
                (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2)
          then C.Xa D w cS cO else 0) ≤
      C.gV D w (C.f cO w.1 w.2) * (L13 C.P.N (-0.86) * C.ν1 D w + 2 * L13 C.P.N (-5)) := by
    intro cO hcO
    obtain ⟨hc1, hc2⟩ := hcr C rfl D A hset w hw cO hcO
    have hYf1 : 1 ≤ PolyCtx.Yforb D w * C.Ycross D w cO := Nat.mul_pos (by omega) (by omega)
    have hYfN : ((PolyCtx.Yforb D w * C.Ycross D w cO : ℕ) : ℝ) ≤
        (C.P.N : ℝ) ^ (C.P.J ^ 2 + 2 * C.P.J) := by
      push_cast
      calc (PolyCtx.Yforb D w : ℝ) * (C.Ycross D w cO : ℝ)
          ≤ (PolyCtx.Yforb D w : ℝ) * (C.P.N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hc2 (Nat.cast_nonneg _)
        _ ≤ _ := hYN2
    have h := hside C rfl D A hset w hw true (PolyCtx.Yforb D w * C.Ycross D w cO) hYf1 hYfN
    rw [C.sl_true] at h
    have hν : C.νs D w true = C.ν1 D w := rfl
    rw [hν] at h
    calc _ ≤ C.E0 (C.sliceS D) (fun cS => C.gV D w (C.f cO w.1 w.2) *
          C.badg D w true (PolyCtx.Yforb D w * C.Ycross D w cO) (C.f cS w.1 w.2)) :=
          C.E0_mono fun cS hcS => hind C rfl D A hset w hw cS hcS cO hcO
      _ = C.gV D w (C.f cO w.1 w.2) * C.E0 (C.sliceS D) (fun cS =>
          C.badg D w true (PolyCtx.Yforb D w * C.Ycross D w cO) (C.f cS w.1 w.2)) :=
          C.E0_const_mul _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h (hgV _).1
  rw [C.E2_iter]
  calc _ ≤ C.E0 (C.sliceO D) (fun cO => (L13 C.P.N (-0.86) * C.ν1 D w + 2 * L13 C.P.N (-5)) *
        C.gV D w (C.f cO w.1 w.2)) := C.E0_mono fun cO hcO => by
          rw [mul_comm]; exact key cO hcO
    _ = (L13 C.P.N (-0.86) * C.ν1 D w + 2 * L13 C.P.N (-5)) *
        C.E0 (C.sliceO D) (fun c => C.gV D w (C.f c w.1 w.2)) := C.E0_const_mul _ _ _
    _ ≤ L13 C.P.N (-0.85) * C.νν D w + 4 * L13 C.P.N (-5) := by
        unfold PolyCtx.νν
        set g := C.E0 (C.sliceO D) (fun c => C.gV D w (C.f c w.1 w.2)) with hgdef
        have h1 : L13 C.P.N (-0.86) * C.ν1 D w * g ≤
            L13 C.P.N (-0.85) * (C.ν1 D w * C.ν2 D w) := by
          have e1 : L13 C.P.N (-0.86) * C.ν1 D w * g ≤
              L13 C.P.N (-0.86) * C.ν1 D w * ((1 + 4 * exp (-27 * C.P.llN ^ 2)) *
                C.ν2 D w) := mul_le_mul_of_nonneg_left hb (mul_nonneg hK0 hν1)
          have e2 : L13 C.P.N (-0.86) * C.ν1 D w * ((1 + 4 * exp (-27 * C.P.llN ^ 2)) *
              C.ν2 D w) ≤ L13 C.P.N (-0.86) * C.ν1 D w * (104 / 100 * C.ν2 D w) :=
            mul_le_mul_of_nonneg_left (by nlinarith only [hx1, hν2]) (mul_nonneg hK0 hν1)
          have e3 : 104 / 100 * L13 C.P.N (-0.86) * (C.ν1 D w * C.ν2 D w) ≤
              L13 C.P.N (-0.85) * (C.ν1 D w * C.ν2 D w) :=
            mul_le_mul_of_nonneg_right n5 (mul_nonneg hν1 hν2)
          nlinarith only [e1, e2, e3]
        have h2 : 2 * L13 C.P.N (-5) * g ≤ 2 * L13 C.P.N (-5) :=
          mul_le_of_le_one_right (by linarith only [hε0]) hg1
        nlinarith only [h1, h2, hε0]

/-- Pure arithmetic of the `E_sk` assembly: `S + a·o ≤ K ν + 6ε` from `S ≤ L ν + 4ε`,
`o ≤ L ν₂ + 2ε`, `a ≤ min(1, (1+4x)ν₁)` and `(2 + 4x) L ≤ K`. -/
theorem esk_asm_alg {S a o L K ν₁ ν₂ ε x : ℝ} (hx : x ≤ 1 / 100) (hε : 0 ≤ ε)
    (hL : 0 ≤ L) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (ha : a ≤ (1 + 4 * x) * ν₁) (hS : S ≤ L * (ν₁ * ν₂) + 4 * ε)
    (ho : o ≤ L * ν₂ + 2 * ε) (hK : 3 * L ≤ K) : S + a * o ≤ K * (ν₁ * ν₂) + 6 * ε := by
  have h1 : a * o ≤ a * (L * ν₂) + a * (2 * ε) := by
    have := mul_le_mul_of_nonneg_left ho ha0
    linarith only [this]
  have h2 : a * (L * ν₂) ≤ (1 + 4 * x) * ν₁ * (L * ν₂) :=
    mul_le_mul_of_nonneg_right ha (mul_nonneg hL hν₂)
  have h3 : a * (2 * ε) ≤ 2 * ε := by
    have := mul_le_mul_of_nonneg_right ha1 (show (0 : ℝ) ≤ 2 * ε by linarith only [hε])
    linarith only [this]
  have hLνν : 0 ≤ L * (ν₁ * ν₂) := mul_nonneg hL (mul_nonneg hν₁ hν₂)
  have h4 : (1 + 4 * x) * ν₁ * (L * ν₂) ≤ 2 * (L * (ν₁ * ν₂)) := by
    have : (1 + 4 * x) * ν₁ * (L * ν₂) = (1 + 4 * x) * (L * (ν₁ * ν₂)) := by ring
    rw [this]
    nlinarith only [hLνν, hx]
  have h5 : 3 * (L * (ν₁ * ν₂)) ≤ K * (ν₁ * ν₂) := by
    have := mul_le_mul_of_nonneg_right hK (mul_nonneg hν₁ hν₂)
    linarith only [this]
  linarith only [h1, h2, h3, h4, h5, hS]

open Classical in
/-- Pointwise: `1_{E_sk} X_a ≤ 1_{E_1 ∨ E_3} X_a + g_U(f_S(a)) · 1_{E_2} g_V(f_O(a))`. -/
theorem PolyCtx.esk_le (C : PolyCtx) (D : NodeData) (w : ℤ × ℤ) (cS cO : C.Vec)
    (hU : ∀ m, C.gU D w m ∈ Set.Icc (0 : ℝ) 1) (hV : ∀ n, C.gV D w n ∈ Set.Icc (0 : ℝ) 1) :
    (if C.Esk D w cS cO then C.Xa D w cS cO else 0) ≤
      (if (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2,
                (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨
              (∃ p : ℕ, p.Prime ∧ C.P.B < p ∧ p ≤ C.P.ycap D.j ∧
                (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2)
          then C.Xa D w cS cO else 0) +
        C.gU D w (C.f cS w.1 w.2) *
          (if ∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned2 D w).2,
              (p : ℤ) ∣ C.f cO w.1 w.2 then C.gV D w (C.f cO w.1 w.2) else 0) := by
  have hX := C.Xa_nonneg D w cS cO
  have hXe := C.Xa_eq_gUV D w cS cO
  have hg1 := (hU (C.f cS w.1 w.2)).1
  have hg2 := (hV (C.f cO w.1 w.2)).1
  have hB : 0 ≤ C.gU D w (C.f cS w.1 w.2) * C.gV D w (C.f cO w.1 w.2) := mul_nonneg hg1 hg2
  unfold PolyCtx.Esk
  by_cases h1 : (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2,
      (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨ (∃ p : ℕ, p.Prime ∧ C.P.B < p ∧ p ≤ C.P.ycap D.j ∧
        (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2)
  · have hE : (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2,
        (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨ (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w)
          (C.tuned2 D w).2, (p : ℤ) ∣ C.f cO w.1 w.2) ∨ ∃ p : ℕ, p.Prime ∧ C.P.B < p ∧
            p ≤ C.P.ycap D.j ∧ (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2 := by
      rcases h1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    rw [ite_eq_left hE, ite_eq_left h1]
    split_ifs
    · linarith only [hX, hB, hXe, hg1]
    · linarith only [hX, hB, hXe, hg1]
  · by_cases h2 : ∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned2 D w).2,
        (p : ℤ) ∣ C.f cO w.1 w.2
    · have hE : (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2,
          (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨ (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w)
            (C.tuned2 D w).2, (p : ℤ) ∣ C.f cO w.1 w.2) ∨ ∃ p : ℕ, p.Prime ∧ C.P.B < p ∧
              p ≤ C.P.ycap D.j ∧ (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2 :=
        Or.inr (Or.inl h2)
      rw [ite_eq_left hE, ite_eq_right h1, ite_eq_left h2]
      linarith only [hXe]
    · have hE : ¬ ((∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2,
          (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨ (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w)
            (C.tuned2 D w).2, (p : ℤ) ∣ C.f cO w.1 w.2) ∨ ∃ p : ℕ, p.Prime ∧ C.P.B < p ∧
              p ≤ C.P.ycap D.j ∧ (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2) := by
        rintro (h | h | h)
        · exact h1 (Or.inl h)
        · exact h2 h
        · exact h1 (Or.inr h)
      rw [ite_eq_right hE, ite_eq_right h1, ite_eq_right h2]
      simp

open Classical in
/-- **L4.4(1) `P₀` part (`E_sk`)** (PDF p. 37): `a₁ ≥ (3/4)E_q > √y(j)`,
`Y_forb(a₁)Y_cross ≤ N^{J²+2J}`, and Lemma 3.6(3) along the shift of an AP-admissible partner
with `u′ = ⌈0.52Λ_{2/3}(N)/ln(y_{s,a₁}/2)⌉ + 4`:
`E[X_{a} 1_{E_sk(a)}] ≤ L_N(1/3,−0.80)ν₁ν₂(a)`, the paper's displayed `P₀` bound.

Proved from `E0_sliceO_Pbad_gV_le` and `E2_Xa_Pbad_S_or_common_le`:
`1_{E_sk} ≤ 1_{E_1 ∨ E_3} + 1_{E_2}`; the `E_2` term factorizes as
`E_{U_S}[g_U] · E_{U_O}[g_V 1_{E_2}]` with `E_{U_S}[g_U] ≤ min(1, (1+4x)ν₁)`
(`exists_E0_gs_bounds`). This gives
`3L_N(1/3,−0.85)ν₁ν₂ + 6L_N(1/3,−5)` (`esk_asm_alg`), where `6L_N(1/3,−5)` is the two box-shift
tails of `E2_Xa_Pbad_S_or_common_le` and `E0_sliceO_Pbad_gV_le`; the paper leaves that tail
implicit. It is folded into the
`−0.85 → −0.80` slack using `ν₁ν₂ ≥ L_N(1/3,−1.94)` (`latBoxPrim_card_ν_tn_bounds`), so the
statement is the
paper's. -/
theorem E2_Esk_Xa_le_P0 (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → ∀ D A, C.NodeSetting D A → ∀ w ∈ A,
      C.E2 (C.sliceS D) (C.sliceO D)
          (fun cS cO => if C.Esk D w cS cO then C.Xa D w cS cO else 0) ≤
        L13 P.N (-0.80) * C.νν D w := by
  refine (((E2_Xa_Pbad_S_or_common_le hC).and ((E0_sliceO_Pbad_gV_le hC).and
    ((exists_E0_gs_bounds hC).and (gU_gV_mem_Icc.and (exp_neg_llN_sq_small.and
    Params.evLargeN))))).and (latBoxPrim_card_ν_tn_bounds hC)).mono ?_
  rintro P hP ⟨⟨hSX, hO, hside, hg, ⟨hx1, -, -⟩, hL⟩, hnu⟩ C hCP D A hset w hw
  subst hCP
  obtain ⟨hgU, hgV⟩ := hg C rfl D A hset w hw
  obtain ⟨Eq, -, -, hEq⟩ := hside C rfl D A hset
  have hx0 : 0 ≤ exp (-27 * C.P.llN ^ 2) := (exp_pos _).le
  have hε0 : 0 ≤ L13 C.P.N (-5) := (exp_pos _).le
  have hL0 : 0 ≤ L13 C.P.N (-0.85) := (exp_pos _).le
  have hΛ := hL.lam
  have hS := hSX C rfl D A hset w hw
  have ho := hO C rfl D A hset w hw
  have hb : C.E0 (C.sliceS D) (fun c => C.gU D w (C.f c w.1 w.2)) ≤
      (1 + 4 * exp (-27 * C.P.llN ^ 2)) * C.ν1 D w := (hEq w hw true).1
  have ha01 := C.E0_mem_Icc (U := C.sliceS D) (φ := fun c => C.gU D w (C.f c w.1 w.2))
    (fun c => hgU _)
  set ψ : C.Vec → ℝ := fun c => if ∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned2 D w).2,
      (p : ℤ) ∣ C.f c w.1 w.2 then C.gV D w (C.f c w.1 w.2) else 0 with hψ
  set Φ1 : C.Vec → C.Vec → ℝ := fun cS cO =>
    if (∃ p ∈ C.P.Pbad w.1 w.2 (PolyCtx.Yforb D w) (C.tuned1 D w).2,
          (p : ℤ) ∣ C.f cS w.1 w.2 / D.q) ∨
        (∃ p : ℕ, p.Prime ∧ C.P.B < p ∧ p ≤ C.P.ycap D.j ∧
          (p : ℤ) ∣ C.f cS w.1 w.2 ∧ (p : ℤ) ∣ C.f cO w.1 w.2)
    then C.Xa D w cS cO else 0 with hΦ1
  set Φ2 : C.Vec → C.Vec → ℝ := fun cS cO => C.gU D w (C.f cS w.1 w.2) * ψ cO with hΦ2
  have hmono : C.E2 (C.sliceS D) (C.sliceO D)
      (fun cS cO => if C.Esk D w cS cO then C.Xa D w cS cO else 0) ≤
      C.E2 (C.sliceS D) (C.sliceO D) (fun cS cO => Φ1 cS cO + Φ2 cS cO) :=
    C.E2_mono fun cS _ cO _ => C.esk_le D w cS cO hgU hgV
  rw [C.E2_add] at hmono
  have e2 : C.E2 (C.sliceS D) (C.sliceO D) Φ2 =
      C.E0 (C.sliceS D) (fun c => C.gU D w (C.f c w.1 w.2)) * C.E0 (C.sliceO D) ψ :=
    C.E2_mul (C.sliceS D) (C.sliceO D) (fun c => C.gU D w (C.f c w.1 w.2)) ψ
  rw [e2] at hmono
  refine hmono.trans ?_
  have hS' : C.E2 (C.sliceS D) (C.sliceO D) Φ1 ≤ L13 C.P.N (-0.85) * (C.ν1 D w * C.ν2 D w) +
      4 * L13 C.P.N (-5) := hS
  have ho' := ho
  refine (esk_asm_alg hx1 hε0 hL0 (C.ν1_nonneg D w) (C.ν2_nonneg D w) ha01.1 ha01.2 hb
    hS' ho' le_rfl).trans ?_
  -- fold the box-shift tail `6L_N(1/3,−5)` into the `−0.85 → −0.80` slack
  have hK : 4 * L13 C.P.N (-0.85) ≤ L13 C.P.N (-0.80) := by
    have e : L13 C.P.N (-0.80) = L13 C.P.N (-0.85) * exp (0.05 * Lambda13 (C.P.N : ℝ)) := by
      unfold L13; rw [← exp_add]; congr 1; ring
    have h4 : (4 : ℝ) ≤ exp (0.05 * Lambda13 (C.P.N : ℝ)) := by
      have := add_one_le_exp (0.05 * Lambda13 (C.P.N : ℝ))
      linarith only [this, hΛ]
    rw [e]
    have := mul_le_mul_of_nonneg_left h4 hL0
    linarith only [this]
  have h6 : 6 * L13 C.P.N (-5) ≤ L13 C.P.N (-0.85) * L13 C.P.N (-1.94) := by
    have e : L13 C.P.N (-0.85) * L13 C.P.N (-1.94) =
        L13 C.P.N (-5) * exp (2.21 * Lambda13 (C.P.N : ℝ)) := by
      unfold L13; rw [← exp_add, ← exp_add]; congr 1; ring
    have h : (6 : ℝ) ≤ exp (2.21 * Lambda13 (C.P.N : ℝ)) := by
      have := add_one_le_exp (2.21 * Lambda13 (C.P.N : ℝ))
      linarith only [this, hΛ]
    rw [e]
    have := mul_le_mul_of_nonneg_left h hε0
    linarith only [this]
  have hA : C.P.CleanSet C.g₀ C.g₁ D.anc A := hset.2.2.2.2.2
  obtain ⟨-, hν, -⟩ := hnu C rfl D A hset
  obtain ⟨hν1, hν2⟩ := hν w (C.A_subset_latBoxPrim hA hw)
  have hnn : L13 C.P.N (-1.94) ≤ C.ν1 D w * C.ν2 D w := by
    have e : L13 C.P.N (-1.94) = L13 C.P.N (-0.97) * L13 C.P.N (-0.97) := by
      rw [L13_mul]; norm_num
    rw [e]
    exact mul_le_mul hν1 hν2 (exp_pos _).le (C.ν1_nonneg D w)
  have hνν0 : 0 ≤ C.ν1 D w * C.ν2 D w := mul_nonneg (C.ν1_nonneg D w) (C.ν2_nonneg D w)
  have h1 := mul_le_mul_of_nonneg_right hK hνν0
  have h2 := mul_le_mul_of_nonneg_left hnn hL0
  show 3 * L13 C.P.N (-0.85) * (C.ν1 D w * C.ν2 D w) + 6 * L13 C.P.N (-5) ≤
    L13 C.P.N (-0.80) * (C.ν1 D w * C.ν2 D w)
  nlinarith only [h1, h2, h6]


end IntegerFactorization
