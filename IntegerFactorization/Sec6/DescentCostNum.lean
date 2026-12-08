module

public import IntegerFactorization.Sec6.DescentCostNumDef
public import IntegerFactorization.Sec6.TunedValue
public import IntegerFactorization.Sec6.CapNumeric
public import IntegerFactorization.Sec6.DescentTraceNum

@[expose] public section

/-!
# The parameter facts behind Lemma 4.6(1) hold for large `N` (PDF pp. 12–14, 39–40)

`DescCtx.num_eventually`: for large `N`, every descent context `X` with `X.C.P.Spec` and
`X.DescHyp` satisfies `X.Num` (Sec6/DescentCostNumDef.lean).
-/

namespace IntegerFactorization

open Real

namespace DescCtx

/-- A dyadic rational's numerator and denominator are at most `N` (local copy). -/
theorem dyadic_num_den_le_local {k N : ℕ} {q : ℚ} (hd : IsDyadic k q) (h0 : 0 ≤ q)
    (h : (q : ℝ) * 2 ^ k ≤ N) (hk : 2 ^ k ≤ N) (hN : 0 < N) :
    q.num.natAbs ≤ N ∧ q.den ≤ N := by
  set a : ℤ := (q * 2 ^ k).num with ha
  have hqa : ((a : ℚ)) = q * 2 ^ k := Rat.intCast_num_of_den_eq_one hd
  have ha0 : 0 ≤ a := by
    have : (0 : ℚ) ≤ a := by rw [hqa]; positivity
    exact_mod_cast this
  have hb0 : ((2 : ℤ) ^ k) ≠ 0 := by positivity
  have hq : q = Rat.divInt a (2 ^ k) := by
    rw [Rat.divInt_eq_div]; push_cast; rw [hqa]; field_simp
  have haN : a.natAbs ≤ N := by
    have h1 : (a : ℝ) ≤ N := by
      have : ((a : ℚ) : ℝ) = (q : ℝ) * 2 ^ k := by rw [hqa]; push_cast; ring
      push_cast at this; rw [this]; exact h
    have h2 : a ≤ (N : ℤ) := by exact_mod_cast h1
    omega
  constructor
  · by_cases hz : a = 0
    · rw [hq, hz, Rat.zero_divInt]; simp
    · have hd := Rat.num_dvd a hb0
      rw [← hq] at hd
      exact (Nat.le_of_dvd (Int.natAbs_pos.2 hz) (Int.natAbs_dvd_natAbs.2 hd)).trans haN
  · have hd := Rat.den_dvd a (2 ^ k)
    rw [← hq] at hd
    have h1 : (q.den : ℤ) ≤ 2 ^ k := Int.le_of_dvd (by positivity) hd
    have h2 : ((2 : ℤ) ^ k) ≤ N := by exact_mod_cast hk
    omega

/-- **The parameter facts hold for large `N`.** -/
theorem num_eventually : ∃ N₀ : ℕ, ∀ X : DescCtx, X.C.P.Spec → N₀ ≤ X.C.N →
    X.Num ∧ (X.DescHyp → X.Tenth) := by
  obtain ⟨N₀, h⟩ := ((lemma_2_8_3.mono fun _ _ h => h.1).and Params.evLargeN)
  obtain ⟨Nbig0, hbig0⟩ := Filter.eventually_atTop.1
    (polylog_le_L13 (10 ^ 10 : ℝ) 3 (δ := 1) (by norm_num))
  refine ⟨max N₀ Nbig0, fun X hP hN => ?_⟩
  have hN₀ : N₀ ≤ X.C.N := le_trans (le_max_left _ _) hN
  have hNbig₀ : Nbig0 ≤ X.C.N := le_trans (le_max_right _ _) hN
  obtain ⟨hlad, hL⟩ := h X.C.P hP hN₀
  obtain ⟨hJ4, hJle, -, -, -, hlad5⟩ := hlad
  have hQ := Params.num_sizes hP hL
  have hJd := Params.num_J_d hP hL
  have hΛlog : Lambda13 (X.C.N : ℝ) ≤ log (X.C.N : ℝ) :=
    EqTtry.Lambda13_le_log_local (by linarith [hL.logN]) (by exact_mod_cast hL.N_pos)
  have hNpos : (0 : ℝ) < X.C.N := hL.N_pos
  have hNbig : 10 ^ 10 * (log (X.C.N : ℝ) + 1) ^ 3 ≤ (X.C.N : ℝ) := by
    have hb := hbig0 X.C.N hNbig₀
    have hexp : exp (1 * Lambda13 (X.C.N : ℝ)) ≤ (X.C.N : ℝ) := by
      calc exp (1 * Lambda13 (X.C.N : ℝ)) = exp (Lambda13 (X.C.N : ℝ)) := by ring_nf
        _ ≤ exp (log (X.C.N : ℝ)) := exp_le_exp.2 hΛlog
        _ = (X.C.N : ℝ) := exp_log hNpos
    exact hb.trans hexp
  have hPlog : X.C.P.Plog ≤ lg X.C.N := by
    have hPl := Params.Plog_le_lam hP hL
    have hll : (X.C.P.Plog : ℝ) ≤ (lg X.C.N : ℝ) := by
      linarith [log_le_lg X.C.N]
    exact_mod_cast hll
  have hL1pos : 0 < X.C.P.L1h := by
    have h := (abs_le.1 hP.L1h_err).1
    have : (0 : ℝ) < X.C.P.L1h := by linarith [hL.logN]
    exact_mod_cast this
  have hΛpos : 0 < X.C.P.Λ13h := by
    have h := (abs_le.1 hP.Λ13h_err).1
    have h1 : (1 : ℝ) ≤ Lambda13 (X.C.N : ℝ) := by
      have := hL.lamloglog
      have : (1 : ℝ) ≤ (log (log (X.C.N : ℝ)) + 1) ^ 2 := one_le_pow₀ (by linarith [hL.loglog])
      linarith
    have : (0 : ℝ) < X.C.P.Λ13h := by linarith
    exact_mod_cast this
  have hdy : ∀ q : ℚ, IsDyadic 30 q → 0 ≤ q → (q : ℝ) ≤ log (X.C.N : ℝ) + 1 →
      q.num.natAbs ≤ X.C.N ∧ q.den ≤ X.C.N := by
    intro q hd hq0 hq
    refine dyadic_num_den_le_local hd hq0 ?_ ?_ (by exact_mod_cast hL.N_pos)
    · have h : (q : ℝ) * 2 ^ 30 ≤ (log (X.C.N : ℝ) + 1) * 2 ^ 30 :=
        mul_le_mul_of_nonneg_right hq (by positivity)
      have h2 : (log (X.C.N : ℝ) + 1) * 2 ^ 30 ≤ (X.C.N : ℝ) := by
        have hl : (10 : ℝ) ^ 4 ≤ log (X.C.N : ℝ) := hL.logN
        have hp : (0 : ℝ) < log (X.C.N : ℝ) + 1 := by linarith
        have hsq : (2 : ℝ) ^ 30 ≤ 10 ^ 10 * (log (X.C.N : ℝ) + 1) ^ 2 := by
          nlinarith [pow_pos hp 2, sq_nonneg (log (X.C.N : ℝ) + 1)]
        nlinarith [hNbig, mul_le_mul_of_nonneg_right hsq hp.le, pow_pos hp 3]
      linarith
    · have : ((2 ^ 30 : ℕ) : ℝ) ≤ (X.C.N : ℝ) := by
        have hl : (10 : ℝ) ^ 4 ≤ log (X.C.N : ℝ) := hL.logN
        have hp : (0 : ℝ) < log (X.C.N : ℝ) + 1 := by linarith
        have hsq : (2 : ℝ) ^ 30 ≤ 10 ^ 10 * (log (X.C.N : ℝ) + 1) ^ 2 := by
          nlinarith [pow_pos hp 2, sq_nonneg (log (X.C.N : ℝ) + 1)]
        have hcube : 10 ^ 10 * (log (X.C.N : ℝ) + 1) ^ 3 ≤ (X.C.N : ℝ) := hNbig
        have h1 : (1 : ℝ) ≤ log (X.C.N : ℝ) + 1 := by linarith
        have hle : (2 : ℝ) ^ 30 ≤ 10 ^ 10 * (log (X.C.N : ℝ) + 1) ^ 3 := by
          nlinarith [hsq, pow_pos hp 2, pow_pos hp 3, h1]
        have hle' : ((2 ^ 30 : ℕ) : ℝ) ≤ 10 ^ 10 * (log (X.C.N : ℝ) + 1) ^ 3 := by
          exact_mod_cast hle
        exact hle'.trans hcube
      exact_mod_cast this
  have hL1rat : X.C.P.L1h.num.natAbs ≤ X.C.N ∧ X.C.P.L1h.den ≤ X.C.N := by
    have hq0 : (0 : ℚ) ≤ X.C.P.L1h := by exact_mod_cast hL1pos.le
    have hq1 : (X.C.P.L1h : ℝ) ≤ log (X.C.N : ℝ) + 1 := by
      linarith [(abs_le.1 hP.L1h_err).2]
    exact hdy _ hP.dyadic.1 hq0 hq1
  have hΛrat : X.C.P.Λ13h.num.natAbs ≤ X.C.N ∧ X.C.P.Λ13h.den ≤ X.C.N := by
    have hq0 : (0 : ℚ) ≤ X.C.P.Λ13h := by exact_mod_cast hΛpos.le
    have hq1 : (X.C.P.Λ13h : ℝ) ≤ log (X.C.N : ℝ) + 1 := by
      linarith [(abs_le.1 hP.Λ13h_err).2]
    exact hdy _ hP.dyadic.2.2.1 hq0 hq1
  have hL1le : (X.C.P.L1h : ℝ) ≤ lg X.C.N + 1 := by
    have h := (abs_le.1 hP.L1h_err).2
    linarith [log_le_lg X.C.N]
  have hΛle : (X.C.P.Λ13h : ℝ) ≤ lg X.C.N + 1 := by
    have h := (abs_le.1 hP.Λ13h_err).2
    linarith [log_le_lg X.C.N,
      EqTtry.Lambda13_le_log_local (by linarith [hL.logN]) (by exact_mod_cast hL.N_pos)]
  refine ⟨?_, fun hD => ?_⟩
  swap
  · obtain ⟨hC, hc₁, hc₂⟩ := hD
    refine ⟨fun q h1 h2 w hw ι => ?_, fun q h1 h2 w hw => ?_⟩
    · cases ι
      · exact X.C.f_le_tenth hP hL hC h1 h2 hw hc₁
      · exact X.C.f_le_tenth hP hL hC h1 h2 hw hc₂
    · obtain ⟨⟨-, -, -, -, hg1, -⟩, -⟩ := hC
      exact Params.nrat_le_tenth hP hL hg1 h1 h2 hw
  refine {
    four_le_J := hJ4
    J_le := hJd.1
    d_le := hJd.2
    Q0_le := hQ.1
    two_B_le := hQ.2.1
    B_ge := hQ.2.2.1
    E_rng := fun q h1 h2 => Params.num_E hP hL h1 h2
    G_le := hQ.2.2.2.1
    coef_le := ?_
    M_pos := by
      have : (1 : ℝ) ≤ X.C.P.M := (Params.M_log hP hL).2.2
      exact_mod_cast this
    Q0sq := Params.Q0sq_le_tenth hP hL
    tuned_le := fun Y k hY => Params.num_tuned hP hL Y k hY hQ.1
    ladder := hlad5
    bucket_eq := fun j q hj hq => Params.bucket_eq hP hL hj hq
    ycap_le := fun j => by unfold Params.ycap; exact Params.Y_le_Q0 hP hL _
    Y_anti := fun i j hij hj => Params.Y_anti hP hL hij hj
    H0_le := by
      have h1 := Params.H0_lt_B hP hL; have h2 := hQ.1; have h3 := hQ.2.1
      show X.C.P.H0 ≤ X.C.P.N; omega
    Tel_pos := Params.one_le_Tel hP (by linarith [hL.logN])
    Tbox_le := Params.num_Tbox hP hL
    L13_le := ?_
    Ttry_le := ?_
    Mwed_le := ?_
    Plog_le_lg := hPlog
    Nbig := hNbig
    L1h_pos := hL1pos
    Λ13h_pos := hΛpos
    L1h_le_lg := hL1le
    Λ13h_le_lg := hΛle
    L1h_rat := hL1rat
    Λ13h_rat := hΛrat
    L1h_dyadic := hP.dyadic.1
    Λ13h_dyadic := hP.dyadic.2.2.1
    tuned_coarse := Params.tunedCoarse hP hL }
  · have h6 : 6 * X.C.P.W ≤ X.C.P.M := X.C.six_W_le_M
    have hM1 := (Params.M_log hP hL).2.2
    have : (1 : ℝ) ≤ X.C.P.M := hM1
    have : 1 ≤ X.C.P.M := by exact_mod_cast this
    have := hQ.2.2.2.2
    have hM3 : X.C.P.M = 3 * X.C.P.Mpre := rfl
    show X.C.P.M + 6 * X.C.P.W + 4 ≤ X.C.P.N
    omega
  · have hΛ := Params.Lambda23_le_log_div_1e6 hP hL
    obtain ⟨h8, e2, -, -⟩ := Params.m_facts hP hL
    have hU := hL.U
    have hl := hL.lam
    have h13 : Lambda13 (X.C.P.N : ℝ) ≤ Lambda23 (X.C.P.N : ℝ) := by rw [e2]; nlinarith
    have hN0 : (0 : ℝ) < X.C.P.N := hL.N_pos
    show exp (2.05 * Lambda13 (X.C.P.N : ℝ)) ≤ (X.C.P.N : ℝ)
    calc exp (2.05 * Lambda13 (X.C.P.N : ℝ)) ≤ exp (log (X.C.P.N : ℝ)) :=
          exp_le_exp.2 (by nlinarith)
      _ = _ := exp_log hN0
  · intro q h1 h2 κ hκ
    exact Params.Ttry_le_L13 hP hL h1 h2 hκ
  · -- `M_wed ≤ 3 exp(45 L̂₂²) + 1`, `45 L̂₂² ≤ 46 (ln ln N)² ≤ Λ_{1/3}(N) ≤ ln N / 10⁶`
    have hΛ := Params.Lambda23_le_log_div_1e6 hP hL
    obtain ⟨h8, e2, -, -⟩ := Params.m_facts hP hL
    have hU := hL.U
    have hl := hL.lam
    have h13 : Lambda13 (X.C.P.N : ℝ) ≤ Lambda23 (X.C.P.N : ℝ) := by rw [e2]; nlinarith
    have hΛs : Lambda13 (X.C.P.N : ℝ) ≤ log (X.C.P.N : ℝ) / 10 ^ 6 := h13.trans hΛ
    have hℓ : 10 ^ 4 ≤ log (X.C.P.N : ℝ) := hL.logN
    have hL2 := (Params.L2h_sq_bounds hP hL).2
    have hll := hL.lamloglog
    have hll0 := hL.loglog
    have hlsq : log (log (X.C.P.N : ℝ)) ^ 2 ≤ (log (log (X.C.P.N : ℝ)) + 1) ^ 2 := by
      nlinarith only [hll0]
    have hN2 : 2 ≤ X.C.P.N := by
      have := hQ.1; have := hQ.2.1; have := hQ.2.2.1; omega
    have h := (Params.expWin_bounds hP.Mwed_win).2
    exact nat_le_of_le_exp hN2 (h.trans (by linarith [exp_pos (45 * (X.C.P.L2h : ℝ) ^ 2)]))
      (by linarith only [hL2, hlsq, hll, hΛs, hℓ])

end DescCtx

end IntegerFactorization
