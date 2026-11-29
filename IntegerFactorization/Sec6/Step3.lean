import IntegerFactorization.Sec6.Phase
import IntegerFactorization.Params
import IntegerFactorization.Sec4.Lemma43
import IntegerFactorization.Sec5.Lemma513
import IntegerFactorization.IrredCount
import IntegerFactorization.Sec6.TreeBal
import IntegerFactorization.Sec6.IdealPar

/-!
# §6 Step 3, concrete steps (item T6.3)

Steps of the paper's Step 3 that are stated directly in terms of the paper's objects, in the
form consumed by the abstract core `Phase.OuterPhase.phase_success` (`Sec6/PhaseCore.lean`).

* `step_6_3_smoothRate` — the Proposition 2.3(2) rate `L_N(1/3, −3.05)` (PDF pp. 47–48),
  in the shape of `Phase.Blind.TrialRate`. Proved from `prop23_2` and the numerical step
  `step_6_3_p23_numeric`.
-/

namespace IntegerFactorization

open Real Finset

/-- If every prime factor of `N ≠ 0` exceeds `B ≥ 1`, then `ω(N) ln B ≤ ln N`. -/
theorem card_primeFactors_mul_log_le {N B : ℕ} (hN : N ≠ 0) (hB : 1 ≤ B)
    (h : ∀ p, p.Prime → p ∣ N → B < p) : (N.primeFactors.card : ℝ) * log B ≤ log N := by
  have h1 : B ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp =>
      (h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).le
  have h2 : ∏ p ∈ N.primeFactors, p ≤ N :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N)
  have h3 : ((B ^ N.primeFactors.card : ℕ) : ℝ) ≤ N := by exact_mod_cast h1.trans h2
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have := log_le_log (by positivity) h3
  rwa [Nat.cast_pow, log_pow] at this

/-- `|Q_N| · 2^{ω(N)} ≤ N` for odd `N`. -/
theorem card_sqSub_mul_le {N : ℕ} [NeZero N] (hN : Odd N) :
    Nat.card (sqSub (ZMod N)ˣ) * 2 ^ N.primeFactors.card ≤ N := by
  classical
  have h := Subgroup.card_ker_mul_card_range (powMonoidHom 2 : (ZMod N)ˣ →* (ZMod N)ˣ)
  have hker : Nat.card (powMonoidHom 2 : (ZMod N)ˣ →* (ZMod N)ˣ).ker = 2 ^ N.primeFactors.card := by
    rw [← card_muTwo hN, ← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun x => by simp [muTwo, MonoidHom.mem_ker]
  have hU : Nat.card (ZMod N)ˣ ≤ N := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; exact Nat.totient_le N
  unfold sqSub
  rw [mul_comm, ← hker, h]
  exact hU


/-- The real-number core of the T6.3 smoothness-rate numerics. -/
theorem p23_real_ineq (U x lQ lm lk k r ω lN lB l2 : ℝ)
    (hk : k = 2 * r) (hr1 : 1 ≤ r) (hr2 : r ≤ 3 / 2 * U + 5 / 2) (hU : 10 ^ 6 ≤ U)
    (hx : 300 ≤ x) (hUx : 200 * x ≤ U) (hlN : lN = U * U * U * x)
    (h8 : lN - 3 - k < k * lQ) (h9 : lQ - 2 - x + lk ≤ lm) (hlk : lk ≤ k)
    (hω : ω * lB ≤ lN) (hlB : 100 ≤ lB) (hω0 : 0 ≤ ω) (hl2 : 0 < l2) (hl2' : l2 < 0.7) :
    -3.05 * (U * x) ≤ k * (lm - l2 - lk) - l2 - lN ∧
    l2 + ω * l2 + r * lm + 3 * r + 1 ≤ k * (lm - l2 - lk) := by
  have hk0 : 0 ≤ k := by linarith
  have hr0 : 0 ≤ r := by linarith
  have e1 : k * (lQ - 2 - x + lk) ≤ k * lm := mul_le_mul_of_nonneg_left h9 hk0
  have e2 : r * (lQ - 2 - x + lk) ≤ r * lm := mul_le_mul_of_nonneg_left h9 hr0
  constructor
  · -- `k(4 + x) + 4 ≤ 3.05 U x`
    have hk3 : k ≤ 3 * U + 5 := by linarith
    have e3 : k * (4 + x) ≤ (3 * U + 5) * (4 + x) := mul_le_mul_of_nonneg_right hk3 (by linarith)
    have e4 : 12 * U + 5 * x + 24 ≤ 0.05 * (U * x) := by nlinarith
    nlinarith
  · subst hk
    have hωl : ω * l2 ≤ lN / 100 := by nlinarith
    have hrl : r * lk ≤ r * (2 * r) := mul_le_mul_of_nonneg_left hlk hr0
    have hrl2 : r * l2 ≤ 0.7 * r := by nlinarith
    have hr2U : r ≤ 2 * U := by linarith
    have hrx : r * x ≤ 2 * U * (U / 200) :=
        mul_le_mul hr2U (by linarith) (by linarith) (by linarith)
    have hrr : r * r ≤ 2 * U * (2 * U) := mul_le_mul hr2U hr2U hr0 (by linarith)
    have hU3 : 300 * (U * U * U) ≤ lN := by
      rw [hlN]; have : 0 ≤ U * U * U := by positivity
      nlinarith
    have hUU : 9 * (U * U) + 20 * U + 10 ≤ 0.4 * (U * U * U) := by nlinarith
    have hkQ : lN - 3 - 2 * r < 2 * (r * lQ) := by linarith
    have hgoal : 2 * r * (lm - l2 - lk) = 2 * (r * lm) - 2 * (r * l2) - 2 * (r * lk) := by ring
    rw [hgoal]
    nlinarith

theorem p23_m20 (Q lQ lN : ℝ) (hQ : 100 * (lN + 1) ^ 2 ≤ Q) (hlQ1 : 1 ≤ lQ) (hlQN : lQ ≤ lN) :
    20 * lN ≤ Q / (5 * lQ) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : 20 * lN * (5 * lQ) ≤ 100 * lN * lN := by nlinarith
  nlinarith

theorem p23_A2 (m k : ℝ) (hk0 : 0 < k) (h : 2 * k ≤ m) : m / (2 * k) ≤ (m - k) / k := by
  rw [div_le_div_iff₀ (by positivity) hk0]; nlinarith

/-- **T6.3 step (P2.3(2) numerics)** (PDF pp. 47–48). For a set `Q` of `m` root primes
with `(3/4)|P₀(g₀,g₁)| ≤ m ≤ |P₀(g₀,g₁)|`: `m ≥ 16` (PNT, C1), and the lower bound of
Proposition 2.3(2) with `r = r₀`, `s = 1` is `≥ L_N(1/3, −3.05)`:
`C(2r₀,r₀)/|Q_N| · (C(m,2r₀)/2^{ω(N)} − m^{r₀} e^{3r₀+1})
  ≥ (1/8)(4 r₀ ln Q₀)^{−2r₀} − N^{−1/2+o(1)}`. -/
theorem step_6_3_p23_numeric (hC : ClassicalInputs) : EvParams fun P =>
    Odd P.N → ¬ P.N.Prime → ¬ IsPrimePow P.N → (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ g ∈ P.Gbox, ∀ m : ℕ, 3 * (P.rootPrimes g.1 g.2).card ≤ 4 * m →
      m ≤ (P.rootPrimes g.1 g.2).card →
      16 ≤ m ∧
      L13 P.N (-3.05) ≤ ((Nat.choose (2 * P.r0) P.r0 : ℝ) / Nat.card (sqSub (ZMod P.N)ˣ)) *
        ((m.choose (2 * P.r0) : ℝ) / 2 ^ P.N.primeFactors.card -
          (m : ℝ) ^ P.r0 * exp (3 * P.r0 + 1)) := by
  obtain ⟨N₁, h1⟩ := Params.rootPrimes_card_ge hC.pnt
  obtain ⟨N₂, h2⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N ∧
      300 ≤ log (log (P.N : ℝ)) ∧ 100 * (log (P.N : ℝ) + 1) ^ 2 * L13 P.N 0 ≤ L13 P.N 2) (by
    filter_upwards [eventually_LargeN, eventually_loglog_ge 300,
      eventually_polylog_mul_L13_le 100 2 (a := 0) (b := 2) (by norm_num)]
      with N hL hll hK P hPN _
    subst hPN; exact ⟨hL, hll, hK⟩)
  refine ⟨max N₁ N₂, fun P hP hN hodd _ _ hB g hg m hm1 hm2 => ?_⟩
  obtain ⟨hL, hll, hK⟩ := h2 P hP (le_trans (le_max_right _ _) hN)
  obtain ⟨hroot, hQL⟩ := h1 P hP (le_trans (le_max_left _ _) hN) g hg
  have hL0 : L13 P.N 0 = 1 := by simp [L13]
  rw [hL0, mul_one] at hK
  have hlogN := hL.logN
  have hN0 : (0 : ℝ) < P.N := hL.N_pos
  set lN := log (P.N : ℝ) with hlN
  set x := log (log (P.N : ℝ)) with hx
  have hQ0pos : (0 : ℝ) < P.Q0 := lt_of_lt_of_le (exp_pos _) hQL
  have hQN : log (P.Q0 : ℝ) ≤ lN := log_le_log hQ0pos (by exact_mod_cast Params.Q0_le_N)
  obtain ⟨h160, -, -⟩ := Params.Q0_facts hP hL
  have hlQ1 : 1 ≤ log (P.Q0 : ℝ) := by
    rw [le_log_iff_exp_le hQ0pos]; linarith [Real.exp_one_lt_d9]
  -- `m ≥ Q₀ / (5 ln Q₀)`
  have hm : (P.Q0 : ℝ) / (5 * log P.Q0) ≤ m := by
    have h1 : (3 : ℝ) * (P.rootPrimes g.1 g.2).card ≤ 4 * m := by exact_mod_cast hm1
    have h20 : 3 * lN + 3 ≤ (P.Q0 : ℝ) / (20 * log P.Q0) := by
      rw [le_div_iff₀ (by positivity)]
      have : (3 * lN + 3) * (20 * log P.Q0) ≤ 60 * (lN + 1) ^ 2 := by nlinarith
      nlinarith
    have e : (P.Q0 : ℝ) / (3 * log P.Q0) * (3 / 4) - (P.Q0 : ℝ) / (5 * log P.Q0) =
        (P.Q0 : ℝ) / (20 * log P.Q0) := by field_simp; ring
    nlinarith
  -- parameters `r`, `k = 2r`
  have hΥ := abs_le.1 hP.Υh_near
  have hU := hL.U
  have hUl := Ups_le_log (le_trans (by linarith [Real.exp_one_lt_d9]) hlogN)
  have hUx := hL.Uloglog
  have hΛ := Ups_mul_loglog hL.one_lt_log
  obtain ⟨hm8, e2, e1, hmU⟩ := Params.m_facts hP hL
  have hlam := hL.lam
  have hΥ0 : (0 : ℚ) ≤ P.Υh := by
    have : (0 : ℝ) ≤ P.Υh := by linarith
    exact_mod_cast this
  obtain ⟨hr1, hr2⟩ := Params.r0_bounds hΥ0
  set r := P.r0 with hrdef
  have hr : (r : ℝ) ≤ 3 / 2 * Ups P.N + 5 / 2 := by linarith
  have hr0 : (1 : ℝ) ≤ r := by linarith
  have hrN : 1 ≤ r := by exact_mod_cast hr0
  set k := 2 * r with hkdef
  have hk : (k : ℝ) = 2 * r := by simp [hkdef]
  have hk1 : (1 : ℝ) ≤ k := by rw [hk]; linarith
  -- `k ln Q₀ ≤ ln N − ln 4 < k ln(Q₀ + 1)`
  have hspec := Params.Q0_spec (P := P) hP.four_le_N
  have hsucc := Params.Q0_succ (P := P) hrN
  have hl4 : log (4 : ℝ) ≤ 3 := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
  have hl4' : 0 < log (4 : ℝ) := log_pos (by norm_num)
  have hkQ : k * log (P.Q0 : ℝ) + log 4 ≤ lN := by
    have h : ((4 * P.Q0 ^ k : ℕ) : ℝ) ≤ P.N := by exact_mod_cast hspec
    push_cast at h
    have := log_le_log (by positivity) h
    rw [log_mul (by norm_num) (by positivity), log_pow] at this
    linarith
  have hkQ1 : lN < log 4 + k * log ((P.Q0 : ℝ) + 1) := by
    have h : (P.N : ℝ) < ((4 * (P.Q0 + 1) ^ k : ℕ) : ℝ) := by exact_mod_cast hsucc
    push_cast at h
    have := log_lt_log hN0 h
    rwa [log_mul (by norm_num) (by positivity), log_pow] at this
  have hQ1 : log ((P.Q0 : ℝ) + 1) ≤ log P.Q0 + 1 := by
    have : (P.Q0 : ℝ) + 1 ≤ P.Q0 * exp 1 := by
      have := add_one_le_exp (1 : ℝ); nlinarith
    have := log_le_log (by positivity) this
    rwa [log_mul hQ0pos.ne' (exp_pos _).ne', log_exp] at this
  -- `ln ln Q₀ ≤ ln ln N − ln k`
  have hllQ : log (log (P.Q0 : ℝ)) ≤ x - log k := by
    have h1 : log (P.Q0 : ℝ) ≤ lN / k := by rw [le_div_iff₀ (by linarith)]; nlinarith
    have := log_le_log (by linarith) h1
    rwa [log_div (by linarith) (by linarith)] at this
  -- `ln m ≥ ln Q₀ − ln 5 − x + ln k`
  have hl5 : log (5 : ℝ) ≤ 2 := by
    have : (5 : ℝ) ≤ exp 2 := by
      have he : (2.7 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
      have e : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      have := mul_le_mul he he (by norm_num) (by positivity)
      rw [e]; linarith
    calc log (5 : ℝ) ≤ log (exp 2) := log_le_log (by norm_num) this
      _ = 2 := log_exp 2
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hlm : log (P.Q0 : ℝ) - 2 - x + log k ≤ log m := by
    have := log_le_log (by positivity) hm
    rw [log_div hQ0pos.ne' (by positivity), log_mul (by norm_num) (by linarith)] at this
    linarith
  -- sizes
  have hlN1 : 1 ≤ lN := by linarith
  have hUlN : Ups (P.N : ℝ) ≤ lN := hUl
  have hk3 : (k : ℝ) ≤ 3 * Ups P.N + 5 := by rw [hk]; linarith
  have hm20 : 20 * lN ≤ m := by
    have := p23_m20 (P.Q0 : ℝ) (log P.Q0) lN (by linarith) hlQ1 hQN
    linarith
  have hm2k : 2 * (k : ℝ) ≤ m := by linarith
  refine ⟨by exact_mod_cast (show (16 : ℝ) ≤ m by linarith), ?_⟩
  -- `T = ((m − k)/k)^k ≤ C(m, k)`
  set A : ℝ := ((m : ℝ) - k) / k with hAdef
  have hk0 : (0 : ℝ) < k := by linarith
  have hA2 : (m : ℝ) / (2 * k) ≤ A := p23_A2 m k hk0 hm2k
  have hApos : 0 < A := lt_of_lt_of_le (by positivity) hA2
  have hchoose : A ^ k ≤ (m.choose k : ℝ) := by
    have h1 := Nat.pow_le_choose (α := ℝ) k m
    have h2 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    have h3 : (m : ℝ) - k ≤ ((m + 1 - k : ℕ) : ℝ) := by
      have : k ≤ m + 1 := by
        have : (k : ℝ) ≤ m + 1 := by linarith
        exact_mod_cast this
      push_cast [this]; linarith
    have hmk : (0 : ℝ) ≤ (m : ℝ) - k := by linarith
    calc A ^ k = ((m : ℝ) - k) ^ k / (k : ℝ) ^ k := by rw [hAdef, div_pow]
      _ ≤ ((m + 1 - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) := by
          apply div_le_div₀ (by positivity) (pow_le_pow_left₀ hmk h3 k)
            (by exact_mod_cast Nat.factorial_pos k) h2
      _ ≤ _ := h1
  have hlogT : k * (log m - log 2 - log k) ≤ log (A ^ k) := by
    rw [log_pow]
    have := log_le_log (by positivity) hA2
    rw [log_div (by positivity) (by positivity), log_mul (by norm_num) (by positivity)] at this
    exact mul_le_mul_of_nonneg_left (by linarith) hk0.le
  -- the real inequalities
  have hω := card_primeFactors_mul_log_le (N := P.N) (B := P.B) (by have := hP.four_le_N; omega)
    (le_trans (by norm_num) (Params.B_ge hP hL)) hB
  obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hl2' : log (2 : ℝ) < 0.7 := by have := log_two_lt_d9; linarith
  have hlk : log (k : ℝ) ≤ k := by have := log_le_sub_one_of_pos hk0; linarith
  have h8 : lN - 3 - k < k * log (P.Q0 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hQ1 hk0.le
    have e : (k : ℝ) * (log (P.Q0 : ℝ) + 1) = k * log P.Q0 + k := by ring
    linarith
  have hlNe : lN = Ups (P.N : ℝ) * Ups P.N * Ups P.N * x := by
    rw [hlN, e1, e2, ← hΛ]; ring
  have hlB : (100 : ℝ) ≤ log P.B := by linarith
  have hω0 : (0 : ℝ) ≤ P.N.primeFactors.card := Nat.cast_nonneg _
  have hU6 : (10 : ℝ) ^ 6 ≤ Ups P.N := hU
  obtain ⟨hE, hCc⟩ := p23_real_ineq (Ups P.N) x (log P.Q0) (log m) (log k) k r
    P.N.primeFactors.card lN (log P.B) (log 2) hk hr0 hr hU6 hll hUx hlNe h8 hlm hlk hω
    hlB hω0 hl2 hl2'
  -- exponentiate
  have : NeZero P.N := ⟨by have := hP.four_le_N; omega⟩
  set W : ℝ := (2 : ℝ) ^ P.N.primeFactors.card with hWdef
  set QN : ℝ := (Nat.card (sqSub (ZMod P.N)ˣ) : ℝ) with hQNdef
  have hW : W = exp (P.N.primeFactors.card * log 2) := by
    rw [hWdef, exp_nat_mul, exp_log (by norm_num)]
  have hWpos : 0 < W := by positivity
  have hQW : QN * W ≤ P.N := by
    have := card_sqSub_mul_le (N := P.N) hodd
    rw [hQNdef, hWdef]; exact_mod_cast this
  have hQN1 : 1 ≤ QN := by
    rw [hQNdef]
    have : 0 < Nat.card (sqSub (ZMod P.N)ˣ) := Nat.card_pos
    exact_mod_cast this
  have hAk : 0 < A ^ k := pow_pos hApos k
  have hC' : 2 * W * ((m : ℝ) ^ r * exp (3 * r + 1)) ≤ A ^ k := by
    have hm_r : (m : ℝ) ^ r = exp (r * log m) := by rw [exp_nat_mul, exp_log hmpos]
    have e : exp (log 2 + P.N.primeFactors.card * log 2 + r * log m + (3 * r + 1)) =
        2 * W * ((m : ℝ) ^ r * exp (3 * r + 1)) := by
      rw [exp_add (log 2 + P.N.primeFactors.card * log 2 + r * log m) (3 * r + 1),
        exp_add (log 2 + P.N.primeFactors.card * log 2) (r * log m),
        exp_add (log 2) (P.N.primeFactors.card * log 2), exp_log (by norm_num), ← hW, ← hm_r]
      ring
    rw [← e]
    rw [← exp_log hAk]
    exact exp_le_exp.2 (by linarith)
  have hE' : L13 P.N (-3.05) ≤ A ^ k / (2 * P.N) := by
    have e : A ^ k / (2 * P.N) = exp (log (A ^ k) - log 2 - lN) := by
      rw [exp_sub, exp_sub, exp_log hAk, exp_log (by norm_num), hlN, exp_log hN0]; ring
    rw [e]
    unfold L13
    rw [← hΛ]
    exact exp_le_exp.2 (by linarith)
  have hc1 : (1 : ℝ) ≤ (Nat.choose k r : ℝ) := by
    have : 0 < Nat.choose k r := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hbr : A ^ k / (2 * W) ≤ (m.choose k : ℝ) / W - (m : ℝ) ^ r * exp (3 * r + 1) := by
    have h2W : (0 : ℝ) < 2 * W := mul_pos two_pos hWpos
    have e : 2 * W * ((m : ℝ) ^ r * exp (3 * r + 1)) = (m : ℝ) ^ r * exp (3 * r + 1) * (2 * W) := by
      ring
    have h1 : (m : ℝ) ^ r * exp (3 * r + 1) ≤ A ^ k / (2 * W) :=
      (le_div_iff₀ h2W).2 (e ▸ hC')
    have h2 : A ^ k / W ≤ (m.choose k : ℝ) / W := div_le_div_of_nonneg_right hchoose hWpos.le
    have h3 : A ^ k / W = 2 * (A ^ k / (2 * W)) := by ring
    have h4 := sub_le_sub_right h2 ((m : ℝ) ^ r * exp (3 * r + 1))
    calc A ^ k / (2 * W) = A ^ k / W - A ^ k / (2 * W) := by rw [h3]; ring
      _ ≤ A ^ k / W - (m : ℝ) ^ r * exp (3 * r + 1) := sub_le_sub_left h1 _
      _ ≤ _ := h4
  have hQpos : 0 < QN := lt_of_lt_of_le one_pos hQN1
  calc L13 P.N (-3.05) ≤ A ^ k / (2 * P.N) := hE'
    _ ≤ A ^ k / (2 * (QN * W)) := div_le_div_of_nonneg_left hAk.le
        (mul_pos two_pos (mul_pos hQpos hWpos)) (mul_le_mul_of_nonneg_left hQW zero_le_two)
    _ = 1 / QN * (A ^ k / (2 * W)) := by ring
    _ ≤ (Nat.choose k r : ℝ) / QN * (A ^ k / (2 * W)) := by
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc1 hQpos.le)
          (div_nonneg hAk.le (mul_pos two_pos hWpos).le)
    _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left hbr (div_nonneg (le_trans zero_le_one hc1) hQpos.le)


/-- **T6.3 step (smooth rate)** (PDF pp. 47–48). For a good base pair and any
`Q ⊆ P₀(g₀,g₁)` with `|Q| ≥ (3/4)|P₀(g₀,g₁)|` (e.g. `Q_good` of L4.6(2)), a uniform
`t ∈ G_N` gives `SplitEvent N Q r₀ (t²)` with probability `≥ L_N(1/3, −3.05)`. -/
theorem step_6_3_smoothRate (hC : ClassicalInputs) : EvParams fun P =>
    Odd P.N → ¬ P.N.Prime → ¬ IsPrimePow P.N → (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ g ∈ P.Gbox, ∀ Q ⊆ P.rootPrimes g.1 g.2, 3 * (P.rootPrimes g.1 g.2).card ≤ 4 * Q.card →
      L13 P.N (-3.05) * Nat.card (ZMod P.N)ˣ ≤
        Nat.card {t : (ZMod P.N)ˣ // SplitEvent P.N Q P.r0 ((t ^ 2 : (ZMod P.N)ˣ) : ZMod P.N)} := by
  obtain ⟨N₀, hN₀⟩ := step_6_3_p23_numeric hC
  refine ⟨max N₀ 4, fun P hP hN hodd hnp hpp hB g hg Q hQ hQc => ?_⟩
  have h4 : 4 ≤ P.N := le_trans (le_max_right _ _) hN
  haveI : NeZero P.N := ⟨by omega⟩
  obtain ⟨h16, hnum⟩ := hN₀ P hP (le_trans (le_max_left _ _) hN) hodd hnp hpp hB g hg Q.card hQc
    (card_le_card hQ)
  -- hypotheses of Proposition 2.3(2)
  have hQp : ∀ p ∈ Q, p.Prime ∧ p.Coprime P.N := by
    intro p hp
    have := hQ hp
    simp only [Params.rootPrimes, mem_filter] at this
    refine ⟨this.2.1, (Nat.Prime.coprime_iff_not_dvd this.2.1).2 fun h => this.2.2 ?_⟩
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left h 3) _) _
  have hQle : ∀ p ∈ Q, p ≤ P.Q0 := by
    intro p hp
    have := hQ hp
    simp only [Params.rootPrimes, mem_filter, mem_Ioc] at this
    exact this.1.2
  have hsize : ∀ A ⊆ Q, A.card = P.r0 → 4 * (∏ p ∈ A, p) ^ 2 ≤ P.N := by
    intro A hA hAc
    have : ∏ p ∈ A, p ≤ P.Q0 ^ P.r0 := by
      rw [← hAc]
      exact prod_le_pow_card A _ _ fun p hp => hQle p (hA hp)
    calc 4 * (∏ p ∈ A, p) ^ 2 ≤ 4 * (P.Q0 ^ P.r0) ^ 2 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left this 2)
      _ = 4 * P.Q0 ^ (2 * P.r0) := by rw [← pow_mul, mul_comm P.r0 2]
      _ ≤ P.N := P.Q0_spec h4
  have h23 := prop23_2 hodd Q hQp P.r0 h16 hsize 1 (one_mem _)
  have hcpos : (0 : ℝ) < Fintype.card (ZMod P.N)ˣ := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hcpos] at h23
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc L13 P.N (-3.05) * (Fintype.card (ZMod P.N)ˣ : ℝ)
      ≤ _ * (Fintype.card (ZMod P.N)ˣ : ℝ) := mul_le_mul_of_nonneg_right hnum hcpos.le
    _ ≤ _ := h23
    _ ≤ _ := by simp only [one_mul]; exact le_of_eq (by congr)

end IntegerFactorization


namespace IntegerFactorization
open Real Phase

/-- Every `SPLIT` output is a proper divisor of `N`. -/
def SplitOK (N : ℕ) {α : Type} : DOut α → Prop
  | .split d => Proper N d
  | _ => True

def TSplitOK (N : ℕ) {α : Type} : TrialStep α → Prop
  | .split d => Proper N d
  | _ => True

theorem DOut.all_bindD {α β : Type} {N : ℕ} {d : Dist (DOut α)} {f : α → Dist (DOut β)}
    (hd : d.All (SplitOK N)) (hf : ∀ a, (f a).All (SplitOK N)) :
        (DOut.bindD d f).All (SplitOK N) := by
  intro z hz
  unfold DOut.bindD Dist.bind at hz
  simp only [List.mem_flatMap, List.mem_map] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  have := hd x hx
  revert hy this
  cases x.2 with
  | fail => intro hy _; simp [Dist.pure] at hy; subst hy; trivial
  | split g => intro hy h; simp [Dist.pure] at hy; subst hy; exact h
  | ok a => intro hy _; exact hf a y hy

theorem DOut.all_seqList {β γ : Type} {N : ℕ} (l : List γ) {f : γ → Dist (DOut (List β))}
    (hf : ∀ x, (f x).All (SplitOK N)) : (DOut.seqList l f).All (SplitOK N) := by
  induction l with
  | nil => exact Dist.all_pure trivial
  | cons x xs ih =>
    exact DOut.all_bindD (hf x) fun _ => DOut.all_bindD ih fun _ => Dist.all_pure trivial

theorem all_trialLoop {α : Type} {N : ℕ} (T : ℕ) {tr : Dist (TrialStep α)}
    (h : tr.All (TSplitOK N)) : (trialLoop T tr).All (SplitOK N) := by
  induction T with
  | zero => exact Dist.all_pure trivial
  | succ T ih =>
    intro z hz
    unfold trialLoop Dist.bind at hz
    simp only [List.mem_flatMap, List.mem_map] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    have := h x hx
    revert hy this
    cases x.2 with
    | skip => intro hy _; exact ih y hy
    | fail => intro hy _; simp [Dist.pure] at hy; subst hy; trivial
    | split g => intro hy h; simp [Dist.pure] at hy; subst hy; exact h
    | accept a => intro hy _; simp [Dist.pure] at hy; subst hy; trivial

theorem proper_of_gcd {N : ℕ} {g : ℕ} (h : 1 < g ∧ g < N) (hd : g ∣ N) : Proper N g :=
  ⟨h.1, h.2, hd⟩

end IntegerFactorization

namespace IntegerFactorization
open Real Phase

macro "all_step" : tactic => `(tactic| first
  | (apply Dist.all_ite <;> intro _)
  | (apply DOut.all_bindD; rotate_left; intro _)
  | (apply Dist.all_bind; intro _)
  | (apply all_trialLoop)
  | (apply DOut.all_seqList; intro _)
  | (exact Dist.all_map fun b => by cases b <;> trivial)
  | (exact Dist.all_pure trivial)
  | (exact Dist.all_pure (proper_of_gcd ‹_› (Int.ofNat_dvd.1 (Int.gcd_dvd_right _ _))))
  | (exact Dist.all_pure (proper_of_gcd ‹_› (Nat.gcd_dvd_right _ _)))
  | dsimp only)

namespace DescCtx
variable (X : DescCtx)

theorem all_nodeTrial (ι : Side) (j q rq : ℕ) (H : List HEntry) :
    (X.nodeTrial ι j q rq H).All (TSplitOK X.C.N) := by
  classical
  unfold nodeTrial
  repeat all_step

theorem all_rootTrial (q₀ : ℕ) : (X.rootTrial q₀).All (TSplitOK X.C.N) := by
  classical
  unfold rootTrial
  repeat all_step

theorem all_childGate {β : Type} (p : ℕ) (w : ℤ × ℤ) {call : Dist (DOut β)}
    (h : call.All (SplitOK X.C.N)) : (X.childGate p w call).All (SplitOK X.C.N) := by
  classical
  unfold childGate
  repeat all_step
  exact h

theorem all_algNode (fuel : ℕ) : ∀ ι q rq H σ, (X.algNode fuel ι q rq H σ).All (SplitOK X.C.N) := by
  induction fuel with
  | zero => intro _ _ _ _ _; exact Dist.all_pure trivial
  | succ fuel ih =>
    intro ι q rq H σ
    classical
    unfold algNode
    repeat all_step
    all_goals first
      | exact X.all_nodeTrial _ _ _ _ _
      | exact ih _ _ _ _ _
      | exact X.all_childGate _ _ (ih _ _ _ _ _)

theorem all_descentTree (q₀ : ℕ) : (X.descentTree q₀).All (SplitOK X.C.N) := by
  classical
  unfold descentTree
  repeat all_step
  all_goals first
    | exact X.all_rootTrial _
    | exact X.all_algNode _ _ _ _ _ _
    | exact X.all_childGate _ _ (X.all_algNode _ _ _ _ _ _)

end DescCtx
end IntegerFactorization

/-! ### Invariants of accepted descent outputs (the ingredients of relation (6.1))

For a root prime `q₀` and an output `⟨a₀, n_rat, nodes⟩` of `DescentTree(q₀)`:
`a₀ g₁ − b₀ g₀ = q₀ n_rat`, `n_rat > 0` is `B`-smooth, `gcd(a g₁ − b g₀, N) = 1` for the root pair
and for every node pair, and the node signs are `±1`. -/

namespace IntegerFactorization
open Real Phase

namespace DescCtx
variable (X : DescCtx)

/-- `gcd(a g₁ − b g₀, N) = 1`. -/
def NodeG (w : ℤ × ℤ) : Prop := Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) X.C.P.N = 1

/-- What an accepted root trial records (`n_rat = (a g₁ − b g₀)/q₀`, smooth, coprime to `N`). -/
def RootAcc (q₀ : ℕ) (x : (ℤ × ℤ) × ℤ) : Prop :=
  x.1.1 * X.C.g₁ - x.1.2 * X.C.g₀ = q₀ * x.2 ∧ 0 < x.2 ∧
    (∀ p ∈ x.2.natAbs.primeFactors, p ≤ X.C.P.B) ∧ X.NodeG x.1

/-- Invariant of a node list: every node pair is a unit combination and the sign is `±1`. -/
def NodeInv (nd : NodeRec) : Prop := nd.σ = 1 ∨ nd.σ = -1

/-- The invariant of a `DescentTree(q₀)` output. -/
structure TreeInv (q₀ : ℕ) (r : DescRel) : Prop where
  rel : r.a0.1 * X.C.g₁ - r.a0.2 * X.C.g₀ = q₀ * r.nrat
  pos : 0 < r.nrat
  smooth : ∀ p ∈ r.nrat.natAbs.primeFactors, p ≤ X.C.P.B
  unit0 : X.NodeG r.a0
  nodeG : ∀ nd ∈ r.nodes, X.NodeG nd.a
  nodeσ : ∀ nd ∈ r.nodes, nd.σ = 1 ∨ nd.σ = -1

theorem inv_nodeTrial (hN : 0 < X.C.P.N) (ι : Side) (j q rq : ℕ) (H : List HEntry) :
    (X.nodeTrial ι j q rq H).All (TAcc X.NodeG) := by
  classical
  unfold nodeTrial
  dsimp only
  refine Dist.all_guard trivial fun _ => Dist.all_bind_uniform fun w _ => ?_
  try dsimp only
  refine Dist.all_guard trivial fun _ => ?_
  refine Dist.all_guard trivial fun h3 => ?_
  refine Dist.all_guard trivial fun h4 => ?_
  refine Dist.all_guard trivial fun _ => ?_
  refine Dist.all_guard trivial fun _ => ?_
  refine Dist.all_guard trivial fun _ => ?_
  refine Dist.all_guard trivial fun _ => ?_
  exact Dist.all_map fun b => by
    cases b
    · trivial
    · exact int_gcd_eq_one_of hN h3 h4

theorem inv_algNode (hN : 0 < X.C.P.N) (fuel : ℕ) : ∀ ι q rq H σ, (σ = 1 ∨ σ = -1) →
    (X.algNode fuel ι q rq H σ).All
      (OkAll fun l => ∀ nd ∈ l, X.NodeG nd.a ∧ (nd.σ = 1 ∨ nd.σ = -1)) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _; exact Dist.all_pure trivial
  | succ fuel ih =>
    intro ι q rq H σ hσ
    classical
    unfold algNode
    dsimp only
    refine Dist.all_guard trivial fun _ => ?_
    refine Dist.all_guard trivial fun _ => ?_
    refine Dist.all_guard trivial fun _ => ?_
    refine DOut.all_bindD' (Q := X.NodeG)
      (all_trialLoop' _ (X.inv_nodeTrial hN _ _ _ _ _)) fun w hw => ?_
    try dsimp only
    refine Dist.all_ite (fun _ => ?_) fun _ => Dist.all_pure ?_
    · refine DOut.all_bindD'
        (Q := fun r => ∀ y ∈ r, X.NodeG y.a ∧ (y.σ = 1 ∨ y.σ = -1))
        (DOut.all_seqList' _ fun k _ => ?_) fun rs hrs => Dist.all_pure ?_
      · refine X.inv_childGate _ _ (ih _ _ _ _ _ ?_)
        split_ifs <;> omega
      · show ∀ y ∈ (⟨ι, w, σ⟩ :: rs : List NodeRec), X.NodeG y.a ∧ (y.σ = 1 ∨ y.σ = -1)
        intro y hy
        rcases List.mem_cons.1 hy with rfl | h
        · exact ⟨hw, hσ⟩
        · exact hrs y h
    · show ∀ y ∈ ([⟨ι, w, σ⟩] : List NodeRec), X.NodeG y.a ∧ (y.σ = 1 ∨ y.σ = -1)
      intro y hy
      rcases List.mem_singleton.1 hy with rfl
      exact ⟨hw, hσ⟩

theorem rootAcc_of (hN : 0 < X.C.P.N) {q₀ : ℕ} (hq : q₀.Prime) (hg1 : ¬ q₀ ∣ X.C.g₁)
    (hT : ∀ w ∈ X.C.P.Bq q₀,
      2 ^ 100 ≤ (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀ : ℤ) : ℚ) / q₀) X.C.P.J).2 ∧
      10 ≤ (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀ : ℤ) : ℚ) / q₀) X.C.P.J).1 ∧
      (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀ : ℤ) : ℚ) / q₀) X.C.P.J).2 ≤ X.C.P.B)
    {w : ℤ × ℤ} (hw : w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀))
    (h3 : ¬ (1 < Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) X.C.P.N ∧
      Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) X.C.P.N < X.C.P.N))
    (h4 : ¬ Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) X.C.P.N = X.C.P.N)
    {R₁ R₂ : Prop}
    (h5 : ¬ ¬ (1 ≤ (w.1 * X.C.g₁ - w.2 * X.C.g₀) / (q₀ : ℤ) ∧ R₁))
    (h7 : ¬ ¬ (0 < wt (X.C.P.tuned ((((w.1 * X.C.g₁ - w.2 * X.C.g₀) / (q₀ : ℤ) : ℤ) : ℚ))
        X.C.P.J).2 (X.C.P.tuned ((((w.1 * X.C.g₁ - w.2 * X.C.g₀) / (q₀ : ℤ) : ℤ) : ℚ))
        X.C.P.J).1 ((w.1 * X.C.g₁ - w.2 * X.C.g₀) / (q₀ : ℤ)) ∧ R₂)) :
    X.RootAcc q₀ (w, (w.1 * X.C.g₁ - w.2 * X.C.g₀) / (q₀ : ℤ)) := by
  classical
  obtain ⟨hwB, hwL⟩ := Finset.mem_filter.1 hw
  have hq0 : ((q₀ : ℤ)) ≠ 0 := by exact_mod_cast hq.ne_zero
  -- `q₀ ∣ a g₁ − b g₀`
  have hdvd : (q₀ : ℤ) ∣ w.1 * X.C.g₁ - w.2 * X.C.g₀ := by
    haveI : Fact q₀.Prime := ⟨hq⟩
    have hz : ((w.1 - (Params.rrat X.C.g₀ X.C.g₁ q₀ : ℤ) * w.2 : ℤ) : ZMod q₀) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hwL
    have hg1' : (X.C.g₁ : ZMod q₀) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    have e : ((Params.rrat X.C.g₀ X.C.g₁ q₀ : ℕ) : ZMod q₀) * (X.C.g₁ : ZMod q₀) = X.C.g₀ := by
      simp [Params.rrat, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hg1']
    have key : ((w.1 * X.C.g₁ - w.2 * X.C.g₀ : ℤ) : ZMod q₀) = 0 := by
      push_cast at hz ⊢
      linear_combination (X.C.g₁ : ZMod q₀) * hz + (w.2 : ZMod q₀) * e
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 key
  have hrel : w.1 * X.C.g₁ - w.2 * X.C.g₀ =
      (q₀ : ℤ) * ((w.1 * X.C.g₁ - w.2 * X.C.g₀) / (q₀ : ℤ)) := (Int.mul_ediv_cancel' hdvd).symm
  have hpos : 0 < (w.1 * X.C.g₁ - w.2 * X.C.g₀) / (q₀ : ℤ) := by
    have := (not_not.1 h5).1; omega
  have hcast : ((((w.1 * X.C.g₁ - w.2 * X.C.g₀) / (q₀ : ℤ) : ℤ)) : ℚ) =
      ((w.1 * X.C.g₁ - w.2 * X.C.g₀ : ℤ) : ℚ) / q₀ := by
    rw [Int.cast_div hdvd (by exact_mod_cast hq0), Int.cast_natCast]
  obtain ⟨hy1, hu1, hyB⟩ := hT w hwB
  rw [← hcast] at hy1 hu1 hyB
  have hwt := (not_not.1 h7).1
  have hsm := (lemma_3_5_1 _ _ ((w.1 * X.C.g₁ - w.2 * X.C.g₀) / (q₀ : ℤ)).toNat hy1 hu1
    (by rwa [Int.toNat_of_nonneg hpos.le])).1
  unfold RootAcc
  refine ⟨hrel, hpos, fun p hp => ?_, int_gcd_eq_one_of hN h3 h4⟩
  · rw [show ((w.1 * X.C.g₁ - w.2 * X.C.g₀) / (q₀ : ℤ)).natAbs =
        ((w.1 * X.C.g₁ - w.2 * X.C.g₀) / (q₀ : ℤ)).toNat by omega] at hp
    exact (hsm p hp).trans hyB

theorem inv_rootTrial (hN : 0 < X.C.P.N) (q₀ : ℕ) (hq : q₀.Prime) (hg1 : ¬ q₀ ∣ X.C.g₁)
    (hT : ∀ w ∈ X.C.P.Bq q₀,
      2 ^ 100 ≤ (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀ : ℤ) : ℚ) / q₀) X.C.P.J).2 ∧
      10 ≤ (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀ : ℤ) : ℚ) / q₀) X.C.P.J).1 ∧
      (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀ : ℤ) : ℚ) / q₀) X.C.P.J).2 ≤ X.C.P.B) :
    (X.rootTrial q₀).All (TAcc (X.RootAcc q₀)) := by
  classical
  unfold rootTrial
  dsimp only
  refine Dist.all_guard trivial fun _ => Dist.all_bind_uniform fun w hw => ?_
  try dsimp only
  refine Dist.all_guard trivial fun _ => ?_
  refine Dist.all_guard trivial fun h3 => ?_
  refine Dist.all_guard trivial fun h4 => ?_
  refine Dist.all_guard trivial fun h5 => ?_
  refine Dist.all_guard trivial fun _ => ?_
  refine Dist.all_guard trivial fun h7 => ?_
  exact Dist.all_map fun b => by
    cases b
    · trivial
    · exact X.rootAcc_of hN hq hg1 hT hw h3 h4 h5 h7

theorem inv_descentTree (hN : 0 < X.C.P.N) (q₀ : ℕ) (hq : q₀.Prime) (hg1 : ¬ q₀ ∣ X.C.g₁)
    (hT : ∀ w ∈ X.C.P.Bq q₀,
      2 ^ 100 ≤ (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀ : ℤ) : ℚ) / q₀) X.C.P.J).2 ∧
      10 ≤ (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀ : ℤ) : ℚ) / q₀) X.C.P.J).1 ∧
      (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀ : ℤ) : ℚ) / q₀) X.C.P.J).2 ≤ X.C.P.B) :
    (X.descentTree q₀).All (OkAll (X.TreeInv q₀)) := by
  classical
  unfold descentTree
  dsimp only
  refine Dist.all_guard trivial fun _ => ?_
  refine DOut.all_bindD' (Q := X.RootAcc q₀)
    (all_trialLoop' _ (X.inv_rootTrial hN q₀ hq hg1 hT)) fun x hx => ?_
  try dsimp only
  refine DOut.all_bindD'
    (Q := fun r => ∀ y ∈ r, X.NodeG y.a ∧ (y.σ = 1 ∨ y.σ = -1))
    (DOut.all_seqList' _ fun k _ => ?_) fun rs hrs => Dist.all_pure ?_
  · exact X.inv_childGate _ _ (X.inv_algNode hN _ _ _ _ _ _ (Or.inl rfl))
  · obtain ⟨h1, h2, h3, h4⟩ := hx
    show X.TreeInv q₀ ⟨x.1, x.2, rs⟩
    exact ⟨h1, h2, h3, h4, fun nd h => (hrs nd h).1, fun nd h => (hrs nd h).2⟩

end DescCtx

end IntegerFactorization

namespace IntegerFactorization
open Real Phase

/-- **T6.3 step (tuned parameters of the root, Lemma 2.8(4))**: for `q₀ ∈ P₀(g₀, g₁)` and
`(a, b) ∈ B_{q₀}`, the parameters tuned to `(a g₁ − b g₀)/q₀` at level `J` satisfy
`y* ≥ 2^100`, `u₀ ≥ 10`, `y* ≤ Y_J = B`. -/
theorem tuned_root_facts : EvParams fun P => ∀ g₀ g₁ : ℕ, (g₀, g₁) ∈ P.Gbox →
    ∀ q₀ ∈ P.rootPrimes g₀ g₁, ∀ w ∈ P.Bq q₀,
      2 ^ 100 ≤ (P.tuned (((w.1 * g₁ - w.2 * g₀ : ℤ) : ℚ) / q₀) P.J).2 ∧
      10 ≤ (P.tuned (((w.1 * g₁ - w.2 * g₀ : ℤ) : ℚ) / q₀) P.J).1 ∧
      (P.tuned (((w.1 * g₁ - w.2 * g₀ : ℤ) : ℚ) / q₀) P.J).2 ≤ P.B := by
  obtain ⟨N₁, h1⟩ := lemma_2_8_4
  obtain ⟨N₂, h2⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N ∧ 4 ≤ P.J) (by
    filter_upwards [eventually_LargeN] with N hL P hPN hP
    subst hPN
    exact ⟨hL, Params.four_le_J hP hL⟩)
  refine ⟨max N₁ N₂, fun P hP hN g₀ g₁ hg q₀ hq w hw => ?_⟩
  obtain ⟨hL, hJ⟩ := h2 P hP (by omega)
  unfold Params.Gbox at hg
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hg
  obtain ⟨⟨⟨hg0, hg0'⟩, hg1, hg1'⟩, -, -⟩ := hg
  unfold Params.rootPrimes at hq
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
  have hq1 : P.Q0 < 2 * q₀ := by have := hq.1.1; omega
  have hq2 : q₀ ≤ P.Q0 := hq.1.2
  have h4 := (h1 P hP (by omega)).2.2.2 q₀ hq1 hq2 w hw g₀ g₁ hg0 hg0' hg1 hg1'
  have hb := Params.TunedGood.bounds hP hL h4
  obtain ⟨-, -, -, hys, -⟩ := h4
  have hY : P.Y P.J = P.B := by
    unfold Params.Y
    rw [if_neg (by omega), if_neg (lt_irrefl _)]
  exact ⟨hb.1, hb.2, hY ▸ hys⟩

end IntegerFactorization

namespace IntegerFactorization
open Real Phase

theorem side_facts {P : Params} (hP : P.Spec) (hL : LargeN P.N) {g₀ g₁ : ℕ} {A : Finset ℕ}
    (hA : A ⊆ P.rootPrimes g₀ g₁) (hcard : A.card = P.r0) :
    Int.gcd ((∏ p ∈ A, p : ℕ) : ℤ) P.N = 1 ∧ 2 ≤ ((∏ p ∈ A, p : ℕ) : ℤ) ∧
      ((∏ p ∈ A, p : ℕ) : ℤ) ≤ P.sqrtHalf ∧ Squarefree (∏ p ∈ A, p) ∧
      (∏ p ∈ A, p).primeFactors = A := by
  have hmem : ∀ p ∈ A, p.Prime ∧ p ≤ P.Q0 ∧ ¬ p ∣ 3 * P.N * g₀ * g₁ := by
    intro p hp
    have := hA hp
    simp only [Params.rootPrimes, Finset.mem_filter, Finset.mem_Ioc] at this
    exact ⟨this.2.1, this.1.2, this.2.2⟩
  have hprimes : ∀ p ∈ A, p.Prime := fun p hp => (hmem p hp).1
  have hpf : (∏ p ∈ A, p).primeFactors = A := Nat.primeFactors_prod hprimes
  refine ⟨?_, ?_, ?_, ?_, hpf⟩
  · -- coprime to `N`
    have hc : Nat.Coprime (∏ p ∈ A, p) P.N := by
      refine Nat.Coprime.prod_left fun p hp => (Nat.Prime.coprime_iff_not_dvd (hmem p hp).1).2 ?_
      intro h; apply (hmem p hp).2.2
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left h 3) _) _
    rw [Int.gcd_natCast_natCast]; exact hc
  · -- `≥ 2`
    have hr : 1 ≤ P.r0 := by
      have hΥ := abs_le.1 hP.Υh_near
      have hU := hL.U
      have hΥ0 : (0 : ℚ) ≤ P.Υh := by
        have : (0 : ℝ) ≤ P.Υh := by linarith
        exact_mod_cast this
      have := (Params.r0_bounds hΥ0).1
      have : (1 : ℝ) ≤ P.r0 := by linarith
      exact_mod_cast this
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨p0, hp0⟩ := hne
    have h1 : p0 ∣ ∏ p ∈ A, p := Finset.dvd_prod_of_mem _ hp0
    have h2 : 0 < ∏ p ∈ A, p := Finset.prod_pos fun p hp => (hprimes p hp).pos
    have h3 := Nat.le_of_dvd h2 h1
    have h4 := (hprimes p0 hp0).two_le
    exact_mod_cast (show 2 ≤ ∏ p ∈ A, p by omega)
  · -- `≤ ⌊√N⌋/2`
    have hle : ∏ p ∈ A, p ≤ P.Q0 ^ P.r0 := by
      rw [← hcard]; exact Finset.prod_le_pow_card A _ _ fun p hp => (hmem p hp).2.1
    have h4 := Params.Q0_spec (P := P) hP.four_le_N
    have hsq : (2 * ∏ p ∈ A, p) * (2 * ∏ p ∈ A, p) ≤ P.N := by
      calc (2 * ∏ p ∈ A, p) * (2 * ∏ p ∈ A, p) = 4 * (∏ p ∈ A, p) ^ 2 := by ring
        _ ≤ 4 * (P.Q0 ^ P.r0) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle 2)
        _ = 4 * P.Q0 ^ (2 * P.r0) := by rw [← pow_mul, mul_comm P.r0 2]
        _ ≤ P.N := h4
    have : 2 * ∏ p ∈ A, p ≤ Nat.sqrt P.N := Nat.le_sqrt.2 hsq
    unfold Params.sqrtHalf
    exact_mod_cast (show ∏ p ∈ A, p ≤ Nat.sqrt P.N / 2 by omega)
  · have := Nat.squarefree_prod_primeFactors (∏ p ∈ A, p)
    rwa [hpf] at this

end IntegerFactorization


namespace IntegerFactorization

open Real Finset

/-! ### T6.3 for the abstract outer phase (Definition 6.1) -/

namespace Phase

/-! #### Helpers for `step_6_3_setup`: the structure of `setupLaw` -/

/-- The polynomial context of a pair `(g₀, g₁)` and a coefficient vector `h̄` (as in `setupLaw`). -/
abbrev mkC (P : Params) (g₀ g₁ : ℕ) (hb : ℕ → ℕ) : PolyCtx := ⟨P, g₀, g₁, hb⟩

open Classical in
/-- `goodValue Setup.Good` of the outer phase, as a stand-alone function. -/
noncomputable def goodVal (P : Params) : SetupOut (Setup P) → ℝ
  | .early d => if Proper P.N d then 1 else 0
  | .restart => 0
  | .ok σ => if σ.Good then 1 else 0

theorem goodValue_eq (P : Params) [NeZero P.N] (palg : (C : PolyCtx) → Dist C.Vec)
    (hpalg : ∀ C, (palg C).Valid) (fin : Finisher P) :
    (outerPhase P palg hpalg fin).goodValue Setup.Good = goodVal P := by
  funext x
  cases x <;> rfl

theorem goodVal_nonneg (P : Params) (x : SetupOut (Setup P)) : 0 ≤ goodVal P x := by
  rcases x with d | _ | σ
  · simp only [goodVal]; split_ifs <;> norm_num
  · simp [goodVal]
  · simp only [goodVal]; split_ifs <;> norm_num

theorem expect_goodVal_nonneg {P : Params} {d : Dist (SetupOut (Setup P))} (hd : d.Valid) :
    0 ≤ d.expect (goodVal P) :=
  Dist.expect_nonneg hd.1 fun a _ => goodVal_nonneg P a

open Classical in
/-- Steps 1–2 after the draws `c̃⁽¹⁾, c̃⁽²⁾`: the gcd gates, then the characters. -/
noncomputable def innerLaw (P : Params) (g₀ g₁ : ℕ) (hb : ℕ → ℕ)
    (c₁ c₂ : (mkC P g₀ g₁ hb).Vec) : Dist (SetupOut (Setup P)) :=
  match gate P.N (gates (mkC P g₀ g₁ hb) c₁ c₂) with
  | some (.early d) => Dist.pure (.early d)
  | some _ => Dist.pure .restart
  | none =>
    if ¬ (IchV (mkC P g₀ g₁ hb) c₁).Nonempty ∨ ¬ (IchV (mkC P g₀ g₁ hb) c₂).Nonempty then
      Dist.pure .restart else
    Dist.bind (Dist.uniform (Fintype.piFinset fun _ : Fin (Lch P) => IchV (mkC P g₀ g₁ hb) c₁))
      fun ch₁ =>
    Dist.bind (Dist.uniform (Fintype.piFinset fun _ : Fin (Lch P) => IchV (mkC P g₀ g₁ hb) c₂))
      fun ch₂ =>
      Dist.pure (.ok ⟨mkC P g₀ g₁ hb, rfl, c₁, c₂, ch₁, ch₂⟩)

/-- Steps 1–2 after the draw of `(g₀, g₁)` and `h₀`: the two samples `c̃⁽¹⁾, c̃⁽²⁾ ∼ P_alg`. -/
noncomputable def midLaw (P : Params) (palg : (C : PolyCtx) → Dist C.Vec) (g₀ g₁ : ℕ)
    (hb : ℕ → ℕ) : Dist (SetupOut (Setup P)) :=
  Dist.bind (palg (mkC P g₀ g₁ hb)) fun c₁ => Dist.bind (palg (mkC P g₀ g₁ hb)) fun c₂ =>
    innerLaw P g₀ g₁ hb c₁ c₂

open Classical in
/-- Steps 1–2 after the draw of `(g₀, g₁)`: `h₀` uniform among the irreducibles. -/
noncomputable def gLaw (P : Params) (palg : (C : PolyCtx) → Dist C.Vec) (g : ℕ × ℕ) :
    Dist (SetupOut (Setup P)) :=
  if ¬ (irrF3 P.d).Nonempty then Dist.pure .restart else
  Dist.bind (Dist.uniform (irrF3 P.d)) fun h => midLaw P palg g.1 g.2 (hbarOf h)

open Classical in
theorem setupLaw_eq (P : Params) (palg : (C : PolyCtx) → Dist C.Vec) :
    setupLaw P palg = if ¬ P.Gbox.Nonempty then Dist.pure .restart else
      Dist.bind (Dist.uniform P.Gbox) (gLaw P palg) := rfl

theorem valid_innerLaw (P : Params) (g₀ g₁ : ℕ) (hb : ℕ → ℕ) (c₁ c₂ : (mkC P g₀ g₁ hb).Vec) :
    (innerLaw P g₀ g₁ hb c₁ c₂).Valid := by
  classical
  unfold innerLaw
  split
  · exact Dist.valid_pure _
  · exact Dist.valid_pure _
  · apply Dist.valid_ite (fun _ => Dist.valid_pure _)
    intro h
    rw [not_or, not_not, not_not] at h
    exact Dist.valid_bind_all
      (Dist.valid_uniform (Fintype.piFinset_nonempty.2 fun _ => h.1)) fun _ =>
      Dist.valid_bind_all
        (Dist.valid_uniform (Fintype.piFinset_nonempty.2 fun _ => h.2)) fun _ =>
        Dist.valid_pure _

theorem valid_midLaw (P : Params) {palg : (C : PolyCtx) → Dist C.Vec}
    (hpalg : ∀ C, (palg C).Valid) (g₀ g₁ : ℕ) (hb : ℕ → ℕ) : (midLaw P palg g₀ g₁ hb).Valid :=
  Dist.valid_bind_all (hpalg _) fun c₁ => Dist.valid_bind_all (hpalg _) fun c₂ =>
    valid_innerLaw P g₀ g₁ hb c₁ c₂

theorem valid_gLaw (P : Params) {palg : (C : PolyCtx) → Dist C.Vec}
    (hpalg : ∀ C, (palg C).Valid) (g : ℕ × ℕ) : (gLaw P palg g).Valid := by
  classical
  unfold gLaw
  apply Dist.valid_ite (fun _ => Dist.valid_pure _)
  intro h
  exact Dist.valid_bind_all (Dist.valid_uniform (not_not.1 h)) fun _ =>
    valid_midLaw P hpalg _ _ _

/-- A uniform draw from `s`, where `φ ≥ c` on a subset `S` with `|S| ≥ κ |s|` and `φ ≥ 0` on `s`,
has `E φ ≥ c κ`. -/
theorem uniform_expect_lower {α : Type*} (s S : Finset α) (hs : s.Nonempty) (hSs : S ⊆ s)
    (φ : α → ℝ) (c κ : ℝ) (hc : 0 ≤ c) (hφ : ∀ a ∈ S, c ≤ φ a) (hφ0 : ∀ a ∈ s, 0 ≤ φ a)
    (hκ : κ * s.card ≤ S.card) : c * κ ≤ (Dist.uniform s).expect φ := by
  rw [Dist.expect_uniform, le_div_iff₀ (by exact_mod_cast hs.card_pos)]
  calc c * κ * s.card = c * (κ * s.card) := by ring
    _ ≤ c * S.card := mul_le_mul_of_nonneg_left hκ hc
    _ = ∑ _a ∈ S, c := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ a ∈ S, φ a := Finset.sum_le_sum hφ
    _ ≤ ∑ a ∈ s, φ a := Finset.sum_le_sum_of_subset_of_nonneg hSs fun a ha _ => hφ0 a ha

theorem cd_coprime_of_ready {C : PolyCtx} {c₁ c₂ : C.Vec} (hr : C.DescentReady c₁ c₂) :
    Int.gcd (C.cd c₁) C.N = 1 ∧ Int.gcd (C.cd c₂) C.N = 1 := by
  have hc := Int.isCoprime_iff_gcd_eq_one.2 hr.1
  exact ⟨Int.isCoprime_iff_gcd_eq_one.1 hc.of_mul_left_left,
    Int.isCoprime_iff_gcd_eq_one.1 hc.of_mul_left_right⟩

/-- The gcd gates of Step 1 do not fire on a descent-ready pair. -/
theorem gate_none_of_ready {P : Params} {g₀ g₁ : ℕ} {hb : ℕ → ℕ} (c₁ c₂ : (mkC P g₀ g₁ hb).Vec)
    (hr : (mkC P g₀ g₁ hb).DescentReady c₁ c₂) :
    gate P.N (gates (mkC P g₀ g₁ hb) c₁ c₂) = none := by
  obtain ⟨h1, h2, h3, -⟩ := hr
  have hc := Int.isCoprime_iff_gcd_eq_one.2 h1
  have a1 := Int.isCoprime_iff_gcd_eq_one.1 hc.of_mul_left_left
  have a2 := Int.isCoprime_iff_gcd_eq_one.1 hc.of_mul_left_right
  simp [gates, gate, a1, a2, h2, h3]

/-- The characters of Step 2: for a descent-ready pair with a nonempty `I_ch` on both sides, the
probability of a good setup is `≥ 99/100` (Lemma 5.1(3), in the form `hcert`). -/
theorem innerLaw_expect_ge (P : Params) (g₀ g₁ : ℕ) (hb : ℕ → ℕ)
    (c₁ c₂ : (mkC P g₀ g₁ hb).Vec)
    (hHyp : (mkC P g₀ g₁ hb).Hyp) (hg : (g₀, g₁) ∈ P.Gbox)
    (h₁ : c₁ ∈ (mkC P g₀ g₁ hb).LNBt) (h₂ : c₂ ∈ (mkC P g₀ g₁ hb).LNBt)
    (hr : (mkC P g₀ g₁ hb).DescentReady c₁ c₂)
    (ne₁ : (IchV (mkC P g₀ g₁ hb) c₁).Nonempty) (ne₂ : (IchV (mkC P g₀ g₁ hb) c₂).Nonempty)
    (E : (Fin (Lch P) → ℕ × ℕ) × (Fin (Lch P) → ℕ × ℕ) → Prop) [DecidablePred E]
    (hE : ∀ ch₁ ch₂, E (ch₁, ch₂) →
      Setup.CertOK (⟨mkC P g₀ g₁ hb, rfl, c₁, c₂, ch₁, ch₂⟩ : Setup P))
    (hcert : (99 / 100 : ℝ) * (((IchV (mkC P g₀ g₁ hb) c₁).card : ℝ) ^ Lch P *
        ((IchV (mkC P g₀ g₁ hb) c₂).card : ℝ) ^ Lch P) ≤
      ((((Fintype.piFinset fun _ : Fin (Lch P) => IchV (mkC P g₀ g₁ hb) c₁) ×ˢ
        (Fintype.piFinset fun _ : Fin (Lch P) => IchV (mkC P g₀ g₁ hb) c₂)).filter E).card : ℝ)) :
    (99 / 100 : ℝ) ≤ (innerLaw P g₀ g₁ hb c₁ c₂).expect (goodVal P) := by
  classical
  have hgate := gate_none_of_ready (P := P) (g₀ := g₀) (g₁ := g₁) (hb := hb) c₁ c₂ hr
  have hGood : ∀ ch₁ ch₂, (∀ j, ch₁ j ∈ IchV (mkC P g₀ g₁ hb) c₁) →
      (∀ j, ch₂ j ∈ IchV (mkC P g₀ g₁ hb) c₂) → E (ch₁, ch₂) →
      (⟨mkC P g₀ g₁ hb, rfl, c₁, c₂, ch₁, ch₂⟩ : Setup P).Good := by
    intro ch₁ ch₂ hm₁ hm₂ hE'
    unfold Setup.Good
    exact ⟨hHyp, hg, h₁, h₂, hr, hE ch₁ ch₂ hE', hm₁, hm₂⟩
  unfold innerLaw
  simp only [hgate]
  rw [if_neg (fun h => h.elim (fun h => h ne₁) (fun h => h ne₂))]
  simp only [Dist.expect_bind, Dist.expect_uniform, Dist.expect_pure]
  generalize IchV (mkC P g₀ g₁ hb) c₁ = I₁ at ne₁ hcert hGood ⊢
  generalize IchV (mkC P g₀ g₁ hb) c₂ = I₂ at ne₂ hcert hGood ⊢
  have ca₁ : ((Fintype.piFinset fun _ : Fin (Lch P) => I₁).card : ℝ) = (I₁.card : ℝ) ^ Lch P := by
    rw [Fintype.card_piFinset]; simp
  have ca₂ : ((Fintype.piFinset fun _ : Fin (Lch P) => I₂).card : ℝ) = (I₂.card : ℝ) ^ Lch P := by
    rw [Fintype.card_piFinset]; simp
  have hA : (0 : ℝ) < ((Fintype.piFinset fun _ : Fin (Lch P) => I₁).card : ℝ) := by
    rw [ca₁]; exact pow_pos (by exact_mod_cast ne₁.card_pos) _
  have hB : (0 : ℝ) < ((Fintype.piFinset fun _ : Fin (Lch P) => I₂).card : ℝ) := by
    rw [ca₂]; exact pow_pos (by exact_mod_cast ne₂.card_pos) _
  have hpt : ∀ ch₁ ch₂, (∀ j, ch₁ j ∈ I₁) → (∀ j, ch₂ j ∈ I₂) →
      (if E (ch₁, ch₂) then (1 : ℝ) else 0) ≤
      goodVal P (.ok ⟨mkC P g₀ g₁ hb, rfl, c₁, c₂, ch₁, ch₂⟩) := by
    intro ch₁ ch₂ hm₁ hm₂
    by_cases h : E (ch₁, ch₂)
    · rw [if_pos h]; simp only [goodVal]
      exact le_of_eq (if_pos (hGood ch₁ ch₂ hm₁ hm₂ h)).symm
    · rw [if_neg h]; exact goodVal_nonneg P _
  have hsum : ((((Fintype.piFinset fun _ : Fin (Lch P) => I₁) ×ˢ
      (Fintype.piFinset fun _ : Fin (Lch P) => I₂)).filter E).card : ℝ) ≤
      ∑ ch₁ ∈ Fintype.piFinset (fun _ : Fin (Lch P) => I₁),
        ∑ ch₂ ∈ Fintype.piFinset (fun _ : Fin (Lch P) => I₂),
          goodVal P (.ok ⟨mkC P g₀ g₁ hb, rfl, c₁, c₂, ch₁, ch₂⟩) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_product]
    exact Finset.sum_le_sum fun ch₁ h₁' => Finset.sum_le_sum fun ch₂ h₂' =>
      hpt ch₁ ch₂ (Fintype.mem_piFinset.1 h₁') (Fintype.mem_piFinset.1 h₂')
  rw [← Finset.sum_div, div_div, le_div_iff₀ (mul_pos hB hA), ca₁, ca₂]
  linarith

/-- The statement of Lemma 5.1(3) (`lemma_5_1_3_cert`) at the parameters `P`. -/
def CertStmt (P : Params) : Prop :=
  ∀ (F₁ F₂ : FormField) (h₁ : F₁.Hyp) (h₂ : F₂.Hyp), F₁.d = P.d → F₂.d = P.d →
      (∀ i ≤ P.d, |F₁.c i| ≤ 2 * (P.M : ℤ) ∧ |F₂.c i| ≤ 2 * (P.M : ℤ)) →
      Int.gcd F₁.cd P.N = 1 → Int.gcd F₂.cd P.N = 1 →
      let Lch := 4 * ⌈(P.L1h + 1) ^ 2⌉₊ + 40
      let I₁ := F₁.Ich P.N P.xch
      let I₂ := F₂.Ich P.N P.xch
      (99 / 100 : ℝ) * (I₁.card ^ Lch * I₂.card ^ Lch) ≤
        ((Fintype.piFinset fun _ : Fin Lch => I₁) ×ˢ (Fintype.piFinset fun _ : Fin Lch => I₂)
          |>.filter fun ls =>
            Nat.card (F₁.jointKernel h₁ ls.1) * Nat.card (F₂.jointKernel h₂ ls.2) ≤ 4).card

/-- The `FormField` of a coefficient vector `c̃ ∈ L̃_N ∩ B̃` with `gcd(c_d, N) = 1`: `(C, c)` is
matched by a `FormField` satisfying the hypotheses of Lemma 5.1(3), whose `I_ch` is `IchV C c`
(`minpoly θ = f̃`), nonempty. -/
def FormStmt (P : Params) : Prop :=
  ∀ C : PolyCtx, C.P = P → C.Hyp → ∀ c ∈ C.LNBt, Int.gcd (C.cd c) C.N = 1 →
    ∃ (F : FormField) (_ : F.Hyp),
      Matches C c F ∧ CertHyp P F ∧ IchV C c = F.Ich P.N P.xch ∧ (IchV C c).Nonempty

theorem Matches.cd_eq {C : PolyCtx} {c : C.Vec} {F : FormField} (h : Matches C c F) :
    F.cd = C.cd c := by
  obtain ⟨hd, hc, -⟩ := h
  unfold FormField.cd PolyCtx.cd
  rw [hd]; exact hc (Fin.last _)

theorem Matches.ftil_eq {C : PolyCtx} {c : C.Vec} {F : FormField} (h : Matches C c F) :
    F.ftil = C.ftil c := by
  have hcd := h.cd_eq
  obtain ⟨hd, hc, -⟩ := h
  unfold FormField.ftil PolyCtx.ftil
  unfold PolyCtx.cd at hcd
  rw [hcd, hd]
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.coe_castSucc, Fin.is_lt, if_true, Fin.val_last, lt_irrefl, if_false, add_zero]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hc (Fin.castSucc i)
  rw [Fin.coe_castSucc] at this
  rw [this]

/-- The coefficients of `f_{c̃}(X, 1)`. -/
theorem fX_coeff (C : PolyCtx) (c : C.Vec) (j : ℕ) :
    (C.fX c).coeff j = if h : j < C.d + 1 then C.coeff c ⟨j, h⟩ else 0 := by
  unfold PolyCtx.fX
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro i _ hi
      have : j ≠ (i : ℕ) := fun e => hi (Fin.ext e.symm)
      simp [this]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro i _
    have : j ≠ (i : ℕ) := fun e => h (e ▸ i.2)
    simp [this]

/-- `deg f_{c̃} = d` when `c_d ≥ 1`. -/
theorem fX_natDegree (C : PolyCtx) (c : C.Vec) (hcd : 1 ≤ C.cd c) :
    (C.fX c).natDegree = C.d := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
    rw [fX_coeff, dif_neg (show ¬ j < C.d + 1 by omega)]
  · rw [fX_coeff, dif_pos (show C.d < C.d + 1 by omega)]
    have : C.coeff c ⟨C.d, by omega⟩ = C.cd c := rfl
    rw [this]; omega

/-- `f̃(c_d r)` in terms of `c_d r^d + ∑_{i<d} c_i r^i` (`f̃(c_d X) = c_d^{d−1} f(X, 1)`). -/
theorem _root_.IntegerFactorization.FormField.aeval_ftil_scaled (F : FormField) {R : Type*}
    [CommRing R] (hd : 1 ≤ F.d)
    (r : R) :
    Polynomial.aeval ((F.cd : R) * r) F.ftil =
      (F.cd : R) ^ (F.d - 1) *
        ((F.cd : R) * r ^ F.d + ∑ i ∈ Finset.range F.d, (F.c i : R) * r ^ i) := by
  rw [Polynomial.aeval_def, F.ftil_eval₂]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow]
  have hsum : ∑ i ∈ Finset.range F.d,
      (F.c i : R) * (F.cd : R) ^ (F.d - 1 - i) * ((F.cd : R) * r) ^ i =
      (F.cd : R) ^ (F.d - 1) * ∑ i ∈ Finset.range F.d, (F.c i : R) * r ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have : (F.cd : R) ^ (F.d - 1) = (F.cd : R) ^ (F.d - 1 - i) * (F.cd : R) ^ i := by
      rw [← pow_add]; congr 1; omega
    rw [mul_pow, this]; ring
  have hd' : (F.cd : R) ^ F.d = (F.cd : R) ^ (F.d - 1) * (F.cd : R) := by
    rw [← pow_succ]; congr 1; omega
  rw [mul_pow, hd']
  linear_combination hsum

/-- **Generic number-field construction** (T0.7): the coefficient vector `c̃` of a degree-`d`
polynomial `f_{c̃}` irreducible over `ℚ` (`d` odd `≥ 3`, `c_d ≥ 1`) is matched by a `FormField`:
`K = ℚ[X]/(f)`, `α = X`, `θ = c_d α` is integral (root of the monic `f̃(X) = c_d^{d−1} f(X/c_d)`),
`ℚ(θ) = K` has degree `d`, and `minpoly_ℤ θ = f̃` (`minpoly_ℚ θ ∣ f̃` are monic of degree `d`;
Gauss). -/
theorem exists_formField_of_irred (C : PolyCtx) (c : C.Vec)
    (hirr : Irreducible ((C.fX c).map (Int.castRingHom ℚ))) (hodd : Odd C.d) (hd3 : 3 ≤ C.d)
    (hcd : 1 ≤ C.cd c) : ∃ F : FormField, F.Hyp ∧ Matches C c F := by
  classical
  set fQ : Polynomial ℚ := (C.fX c).map (Int.castRingHom ℚ) with hfQ
  haveI : Fact (Irreducible fQ) := ⟨hirr⟩
  have hf0 : fQ ≠ 0 := hirr.ne_zero
  have hdegQ : fQ.natDegree = C.d := by
    rw [hfQ, Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int]
    exact fX_natDegree C c hcd
  -- (`AdjoinRoot`'s `ℚ`-algebra structure and `DivisionRing.toRatAlgebra` are only propositionally
  -- equal; `convert` bridges them with `Subsingleton (Algebra ℚ _)`.)
  haveI hfinite : Module.Finite ℚ (AdjoinRoot fQ) := (AdjoinRoot.powerBasis hf0).finite
  haveI : NumberField (AdjoinRoot fQ) :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot fQ)).injective
      to_finiteDimensional := by convert hfinite }
  set r : AdjoinRoot fQ := AdjoinRoot.root fQ with hr
  -- the coefficient function of the form field
  obtain ⟨cF, hcF, hcF0⟩ : ∃ cF : ℕ → ℤ, (∀ i : Fin (C.d + 1), cF i = C.coeff c i) ∧
      ∀ i, C.d < i → cF i = 0 :=
    ⟨fun i => if h : i < C.d + 1 then C.coeff c ⟨i, h⟩ else 0, fun i => dif_pos i.2,
      fun i hi => dif_neg (by omega)⟩
  have hcFd : cF C.d = C.cd c := hcF (Fin.last _)
  -- `r` is a root of `f_c̃`
  have hr0 : Polynomial.aeval r (C.fX c) = 0 := by
    have h1 : Polynomial.aeval r fQ = 0 := by
      rw [Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root fQ
    have h2 := Polynomial.aeval_map_algebraMap ℚ r (C.fX c)
    rw [← h2, algebraMap_int_eq]
    exact h1
  have hlc : (C.fX c).leadingCoeff = C.cd c := by
    rw [Polynomial.leadingCoeff, fX_natDegree C c hcd, fX_coeff,
      dif_pos (show C.d < C.d + 1 by omega)]
    rfl
  have hint0 : IsIntegral ℤ ((C.fX c).leadingCoeff • r) :=
    isIntegral_leadingCoeff_smul (C.fX c) r hr0
  -- `θ = c_d r`
  let θ : NumberField.RingOfIntegers (AdjoinRoot fQ) := ⟨(C.fX c).leadingCoeff • r, hint0⟩
  have hθK : ((θ : NumberField.RingOfIntegers (AdjoinRoot fQ)) : AdjoinRoot fQ) =
      ((C.cd c : ℤ) : AdjoinRoot fQ) * r := by
    show (C.fX c).leadingCoeff • r = _
    rw [hlc, zsmul_eq_mul]
  have hcd0 : ((C.cd c : ℤ) : AdjoinRoot fQ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  -- generation
  have hadj : Algebra.adjoin ℚ {((θ : NumberField.RingOfIntegers (AdjoinRoot fQ)) :
      AdjoinRoot fQ)} = ⊤ := by
    rw [eq_top_iff]
    refine (AdjoinRoot.adjoinRoot_eq_top (f := fQ)).symm.le.trans ?_
    refine Algebra.adjoin_le ?_
    rw [Set.singleton_subset_iff]
    have hmem : algebraMap ℚ (AdjoinRoot fQ) (((C.cd c : ℤ) : ℚ)⁻¹) *
        ((θ : NumberField.RingOfIntegers (AdjoinRoot fQ)) : AdjoinRoot fQ) ∈
        Algebra.adjoin ℚ {((θ : NumberField.RingOfIntegers (AdjoinRoot fQ)) : AdjoinRoot fQ)} :=
      Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
    have heq : algebraMap ℚ (AdjoinRoot fQ) (((C.cd c : ℤ) : ℚ)⁻¹) *
        ((θ : NumberField.RingOfIntegers (AdjoinRoot fQ)) : AdjoinRoot fQ) = r := by
      rw [hθK, map_inv₀, map_intCast, inv_mul_cancel_left₀ hcd0]
    have hrmem : r ∈ Algebra.adjoin ℚ {((θ : NumberField.RingOfIntegers (AdjoinRoot fQ)) :
        AdjoinRoot fQ)} := by
      rw [← heq]; exact hmem
    exact hrmem
  -- degree
  have hfin : Module.finrank ℚ (AdjoinRoot fQ) = C.d := by
    rw [(AdjoinRoot.powerBasis hf0).finrank, AdjoinRoot.powerBasis_dim hf0, hdegQ]
  -- the monic polynomial `f̃` (of any form field with these coefficients)
  let F0 : FormField := { K := AdjoinRoot fQ, θ := 0, c := cF, d := C.d }
  have hd1 : 1 ≤ F0.d := by show 1 ≤ C.d; omega
  have haeval : Polynomial.aeval r (C.fX c) =
      ∑ i ∈ Finset.range C.d, ((cF i : ℤ) : AdjoinRoot fQ) * r ^ i +
        ((C.cd c : ℤ) : AdjoinRoot fQ) * r ^ C.d := by
    unfold PolyCtx.fX
    rw [map_sum]
    have hterm : ∀ i : Fin (C.d + 1),
        Polynomial.aeval r (Polynomial.C (C.coeff c i) * Polynomial.X ^ (i : ℕ)) =
          ((C.coeff c i : ℤ) : AdjoinRoot fQ) * r ^ (i : ℕ) := fun i => by simp
    simp only [hterm]
    rw [Fin.sum_univ_castSucc, Finset.sum_range]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.coe_castSucc, ← hcF (Fin.castSucc i), Fin.coe_castSucc]
  have h3 : ((C.cd c : ℤ) : AdjoinRoot fQ) * r ^ F0.d +
      ∑ i ∈ Finset.range F0.d, ((F0.c i : ℤ) : AdjoinRoot fQ) * r ^ i = 0 := by
    have := hr0
    rw [haeval] at this
    show ((C.cd c : ℤ) : AdjoinRoot fQ) * r ^ C.d +
      ∑ i ∈ Finset.range C.d, ((cF i : ℤ) : AdjoinRoot fQ) * r ^ i = 0
    linear_combination this
  have key : Polynomial.aeval (((C.cd c : ℤ) : AdjoinRoot fQ) * r) F0.ftil = 0 := by
    have h := F0.aeval_ftil_scaled (R := AdjoinRoot fQ) hd1 r
    have hFcd0 : F0.cd = C.cd c := hcFd
    rw [hFcd0] at h
    refine h.trans ?_
    have h3' : ((C.cd c : ℤ) : AdjoinRoot fQ) * r ^ F0.d +
        ∑ i ∈ Finset.range F0.d, ((F0.c i : ℤ) : AdjoinRoot fQ) * r ^ i = 0 := h3
    rw [h3', mul_zero]
  have hroot : Polynomial.aeval ((θ : NumberField.RingOfIntegers (AdjoinRoot fQ)) :
      AdjoinRoot fQ) F0.ftil = 0 := by
    rw [hθK]; exact key
  -- the minimal polynomial
  have hintQ : IsIntegral ℚ ((θ : NumberField.RingOfIntegers (AdjoinRoot fQ)) :
      AdjoinRoot fQ) := IsIntegral.of_finite ℚ _
  let pb : PowerBasis ℚ (AdjoinRoot fQ) := PowerBasis.ofAdjoinEqTop hintQ hadj
  have hpbdim : pb.dim = C.d := by rw [← pb.finrank]; exact hfin
  have hmQ : (minpoly ℚ ((θ : NumberField.RingOfIntegers (AdjoinRoot fQ)) :
      AdjoinRoot fQ)).natDegree = C.d := by
    have h := PowerBasis.natDegree_minpoly pb
    have hg : pb.gen = ((θ : NumberField.RingOfIntegers (AdjoinRoot fQ)) : AdjoinRoot fQ) := rfl
    rw [hg] at h
    rw [h, hpbdim]
  have hftQ : (F0.ftil.map (algebraMap ℤ ℚ)).Monic := F0.ftil_monic.map _
  have hftQdeg : (F0.ftil.map (algebraMap ℤ ℚ)).natDegree = C.d := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int]
    exact Polynomial.natDegree_eq_of_degree_eq_some F0.ftil_degree
  have hdvd : minpoly ℚ ((θ : NumberField.RingOfIntegers (AdjoinRoot fQ)) : AdjoinRoot fQ) ∣
      F0.ftil.map (algebraMap ℤ ℚ) := by
    apply minpoly.dvd
    rw [Polynomial.aeval_map_algebraMap]
    exact hroot
  have hminQ : minpoly ℚ ((θ : NumberField.RingOfIntegers (AdjoinRoot fQ)) : AdjoinRoot fQ) =
      F0.ftil.map (algebraMap ℤ ℚ) :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hintQ) hftQ hdvd
      (hftQdeg.trans hmQ.symm).le).symm
  have hint' : IsIntegral ℤ ((θ : NumberField.RingOfIntegers (AdjoinRoot fQ)) :
      AdjoinRoot fQ) := NumberField.RingOfIntegers.isIntegral_coe θ
  have h2 : minpoly ℤ ((θ : NumberField.RingOfIntegers (AdjoinRoot fQ)) : AdjoinRoot fQ) =
      minpoly ℤ θ :=
    minpoly.algebraMap_eq (IsFractionRing.injective (NumberField.RingOfIntegers (AdjoinRoot fQ))
      (AdjoinRoot fQ)) θ
  have hmin : minpoly ℤ θ = F0.ftil := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [← hminQ, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint', h2]
  refine ⟨{ K := AdjoinRoot fQ, θ := θ, c := cF, d := C.d },
    ⟨by convert hadj, by convert hfin, hodd, hd3, ?_, hmin⟩, ⟨rfl, hcF, hcF0⟩⟩
  show 1 ≤ cF C.d
  rw [hcFd]; exact hcd

/-- **T6.3 step (form field, existence)** (T0.7; PDF p. 47). For `c̃ ∈ L̃_N ∩ B̃`:
`f_{c̃}` is irreducible over `ℚ` (Lemma 4.2(1)), `d` is odd `≥ 3`, `c_d ≥ M + 1 ≥ 1`. -/
theorem step_6_3_form_exists : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) → ∀ C : PolyCtx, C.P = P → C.Hyp → ∀ c ∈ C.LNBt,
      Int.gcd (C.cd c) C.N = 1 → ∃ F : FormField, F.Hyp ∧ Matches C c F := by
  obtain ⟨N₁, h1⟩ := lemma_4_2_1
  obtain ⟨N₂, h2⟩ := shift_basic
  refine ⟨max N₁ N₂, fun P hP hN hB C hCP hC c hc _ => ?_⟩
  subst hCP
  obtain ⟨-, -, hirr, -, hMcd, -⟩ := h1 C.P hP (by omega) C rfl hC c hc
  obtain ⟨hd2, -, -⟩ := h2 C.P hP (by omega)
  have hodd : Odd C.d := Params.d_odd (P := C.P)
  have hd3 : 3 ≤ C.d := by
    obtain ⟨k, hk⟩ := hodd
    show 3 ≤ C.P.d
    have : C.d = C.P.d := rfl
    omega
  have hcd : 1 ≤ C.cd c := by
    have : (0 : ℤ) ≤ C.P.M := Int.natCast_nonneg _
    unfold PolyCtx.cd; omega
  exact exists_formField_of_irred C c hirr hodd hd3 hcd

/-- **T6.3 step (coefficient bound)** (Lemma 4.2(1), PDF p. 42): the coefficients of
`f_{c̃}` for `c̃ ∈ B̃` satisfy `|c_i| ≤ 2M` (`c_i = c̄_i + 3 c̃_i`, `c̄_i < 3`, `|c̃_i| ≤ W ≪ M`,
`c_d ≤ M(1 + 2/K_ξ)`). -/
theorem step_6_3_form_bounds : EvParams fun P =>
    ∀ C : PolyCtx, C.P = P → C.Hyp → ∀ c ∈ C.LNBt, ∀ i, |C.coeff c i| ≤ 2 * (P.M : ℤ) := by
  refine Params.evLargeN.mono fun P hP hL => ?_
  intro C hCP hC c hc i
  subst hCP
  classical
  have hcB : c ∈ C.Bt := (Finset.mem_filter.1 hc).1
  -- `K_ξ ≥ 2`
  have hK2 : (2 : ℝ) ≤ C.P.Kξ := by
    have hw := (Params.expWin_bounds hP.Kξ_win).1
    have hL2 := abs_le.1 hP.L2h_near
    have hll := hL.loglog
    have hp : (2⁻¹ : ℝ) ^ 25 ≤ 1 := by norm_num
    have h1 : (1 : ℝ) ≤ C.P.L2h := by linarith
    have h30 : 30 ≤ 30 * (C.P.L2h : ℝ) ^ 2 := by nlinarith only [h1]
    have := Real.add_one_le_exp (30 * (C.P.L2h : ℝ) ^ 2)
    linarith
  have hKn : 2 ≤ C.P.Kξ := by exact_mod_cast hK2
  have hW1 : 1 ≤ C.P.W := by
    have h := Params.W_ge hP hL
    obtain ⟨hm, -⟩ := Params.m_facts hP hL
    have : (1 : ℝ) ≤ C.P.W := le_trans (Real.one_le_exp (by linarith)) h
    exact_mod_cast this
  have hM12 : 12 * C.P.W ≤ C.P.M := by
    have h1 : C.P.W * (6 * C.P.Kξ) ≤ C.P.M := Nat.div_mul_le_self _ _
    have h2 : C.P.W * (6 * 2) ≤ C.P.W * (6 * C.P.Kξ) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hKn)
    omega
  have hci : |c i| ≤ (C.P.W : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (C.natAbs_le_linf c i).trans (C.mem_Bt_iff.1 hcB)
  rw [abs_le] at hci ⊢
  by_cases hi : (i : ℕ) < C.d
  · have hco : C.coeff c i = (C.hbar i : ℤ) + 3 * c i := by
      simp [PolyCtx.coeff, PolyCtx.cbar, hi]
    have hb : C.hbar i < 3 := hC.2.2.1 i
    rw [hco]
    constructor <;> omega
  · have hil : i = Fin.last C.d := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
    subst hil
    rw [C.coeff_last c]
    constructor <;> omega

/-- **T6.3 step (form field)** (PDF p. 47): `FormStmt`, from existence, the
coefficient bounds, and the nonemptiness of `I_ch`. -/
theorem step_6_3_setup_form (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) → FormStmt P := by
  obtain ⟨N₁, h1⟩ := step_6_3_form_exists
  obtain ⟨N₂, h2⟩ := step_6_3_form_bounds
  obtain ⟨N₃, h3⟩ := lemma_5_1_3_step_Ich_nonempty hC
  refine ⟨max (max N₁ N₂) N₃, fun P hP hN hB C hCP hHyp c hc hg => ?_⟩
  have hN₁ : N₁ ≤ P.N := by omega
  have hN₂ : N₂ ≤ P.N := by omega
  have hN₃ : N₃ ≤ P.N := by omega
  obtain ⟨F, hF, hm⟩ := h1 P hP hN₁ hB C hCP hHyp c hc hg
  have hbd := h2 P hP hN₂ C hCP hHyp c hc
  have hCH : CertHyp P F := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hm.1, ← hCP]
    · intro i hi
      have hi' : i < C.d + 1 := by
        have : C.d = P.d := by rw [← hCP]
        omega
      have := hm.2.1 ⟨i, hi'⟩
      simp only at this
      rw [this]
      exact hbd _
    · rw [hm.cd_eq]
      subst hCP
      exact hg
  have hdisc : discTilde F.θ = (C.ftil c).discr := by
    unfold discTilde
    rw [hF.2.2.2.2.2, hm.ftil_eq]
  have hI : IchV C c = F.Ich P.N P.xch := by
    subst hCP
    ext ls
    simp only [IchV, FormField.Ich, Finset.mem_filter, hdisc, hm.ftil_eq]
  refine ⟨F, hF, hm, hCH, hI, ?_⟩
  rw [hI]
  exact h3 P hP hN₃ F hF hCH

/-- Characters (Step 2) on a descent-ready pair: `Pr[Good] ≥ 99/100` (Lemma 5.1(3)). -/
theorem innerLaw_ge (P : Params) (hcert : CertStmt P) (hform : FormStmt P) (g₀ g₁ : ℕ)
    (hb : ℕ → ℕ) (hHyp : (mkC P g₀ g₁ hb).Hyp) (hg : (g₀, g₁) ∈ P.Gbox)
    (c₁ c₂ : (mkC P g₀ g₁ hb).Vec)
    (h₁ : c₁ ∈ (mkC P g₀ g₁ hb).LNBt) (h₂ : c₂ ∈ (mkC P g₀ g₁ hb).LNBt)
    (hr : (mkC P g₀ g₁ hb).DescentReady c₁ c₂) :
    (99 / 100 : ℝ) ≤ (innerLaw P g₀ g₁ hb c₁ c₂).expect (goodVal P) := by
  classical
  obtain ⟨F₁, hF₁, m₁, hc₁, hI₁, ne₁⟩ :=
      hform (mkC P g₀ g₁ hb) rfl hHyp c₁ h₁ (cd_coprime_of_ready hr).1
  obtain ⟨F₂, hF₂, m₂, hc₂, hI₂, ne₂⟩ :=
      hform (mkC P g₀ g₁ hb) rfl hHyp c₂ h₂ (cd_coprime_of_ready hr).2
  have h := hcert F₁ F₂ hF₁ hF₂ hc₁.1 hc₂.1
    (fun i hi => ⟨hc₁.2.1 i hi, hc₂.2.1 i hi⟩) hc₁.2.2 hc₂.2.2
  refine innerLaw_expect_ge P g₀ g₁ hb c₁ c₂ hHyp hg h₁ h₂ hr ne₁ ne₂
    (fun ls => Nat.card (F₁.jointKernel hF₁ ls.1) * Nat.card (F₂.jointKernel hF₂ ls.2) ≤ 4)
    (fun ch₁ ch₂ hE' => ?_) ?_
  · unfold Setup.CertOK
    exact ⟨F₁, F₂, hF₁, hF₂, m₁, m₂, hE'⟩
  · rw [hI₁, hI₂]
    exact h

/-- The base data of a good setup: `h₀ ∈ irrF3` and `(g₀, g₁) ∈ G_box` give `C.Hyp`. -/
theorem h0_eq (d : ℕ) (h : Fin d → Fin 3) :
    (Polynomial.X ^ d + ∑ i ∈ Finset.range d,
        Polynomial.C ((hbarOf h i : ℕ) : ZMod 3) * Polynomial.X ^ i) =
      Polynomial.X ^ d + ∑ i : Fin d,
        Polynomial.C (((h i : Fin 3) : ℕ) : ZMod 3) * Polynomial.X ^ (i : ℕ) := by
  rw [Finset.sum_range (fun i => Polynomial.C ((hbarOf h i : ℕ) : ZMod 3) * Polynomial.X ^ i)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hbarOf]

theorem hyp_of_mem {P : Params} (hB : ∀ p, p.Prime → p ∣ P.N → P.B < p) {g : ℕ × ℕ}
    (hg : g ∈ P.Gbox) {h : Fin P.d → Fin 3} (hh : h ∈ irrF3 P.d) :
    (mkC P g.1 g.2 (hbarOf h)).Hyp := by
  classical
  unfold Params.Gbox at hg
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hg
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, hcop, hcop3N⟩ := hg
  have hcN : Nat.Coprime (g.1 * g.2) P.N :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hcop3N
  have hc3 : Nat.Coprime (g.1 * g.2) 3 :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hcop3N
  unfold irrF3 at hh
  rw [Finset.mem_filter] at hh
  unfold PolyCtx.Hyp BaseHyp
  refine ⟨⟨hB, h1, h2, h3, h4, hcop, hcN⟩, hc3, ?_, ?_⟩
  · intro i
    show hbarOf h i < 3
    unfold hbarOf
    split_ifs
    · exact (h _).isLt
    · norm_num
  · show Irreducible (Polynomial.X ^ P.d + ∑ i ∈ Finset.range P.d,
      Polynomial.C ((hbarOf h i : ℕ) : ZMod 3) * Polynomial.X ^ i)
    rw [h0_eq]
    exact hh.2

/-- There is a monic irreducible polynomial of degree `d ≥ 2` over `𝔽₃`. -/
theorem irrF3_nonempty (d : ℕ) (hd : 2 ≤ d) : (irrF3 d).Nonempty := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_many_irreducible d hd
  have hpos : 0 < S.card := by
    by_contra h0
    have h0' : S.card = 0 := by omega
    rw [h0', mul_zero] at hcard
    have : 0 < 3 ^ d := by positivity
    omega
  obtain ⟨f, hf⟩ := Finset.card_pos.1 hpos
  obtain ⟨hmon, hirr, hdeg⟩ := hS f hf
  refine ⟨fun i => ⟨(f.coeff i).val, ZMod.val_lt _⟩, ?_⟩
  unfold irrF3
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have h := hmon.as_sum
  rw [hdeg] at h
  convert hirr using 1
  have e : ∑ i : Fin d, Polynomial.C (f.coeff (i : ℕ)) * Polynomial.X ^ (i : ℕ) =
      ∑ i ∈ Finset.range d, Polynomial.C (f.coeff i) * Polynomial.X ^ i :=
    (Finset.sum_range (fun i => Polynomial.C (f.coeff i) * Polynomial.X ^ i)).symm
  simp only [Fin.val_mk, ZMod.natCast_zmod_val, e]
  exact h.symm

/-- Steps 1–2, one `(g₀, g₁)` and one `h₀`: both samples descent-ready with probability `≥ 9/10`
(Lemma 4.6(2)), then good characters with probability `≥ 99/100` (Lemma 5.1(3)). -/
theorem midLaw_ge (P : Params) (hcert : CertStmt P) (hform : FormStmt P)
    (palg : (C : PolyCtx) → Dist C.Vec) (hpalg : ∀ C, (palg C).Valid) (g₀ g₁ : ℕ)
    (hb : ℕ → ℕ) (hHyp : (mkC P g₀ g₁ hb).Hyp) (hg : (g₀, g₁) ∈ P.Gbox)
    (hS : (mkC P g₀ g₁ hb).SamplerLaw (palg (mkC P g₀ g₁ hb)))
    (hready : (9 / 10 : ℝ) ≤ (palg (mkC P g₀ g₁ hb)).expect fun c₁ =>
      (palg (mkC P g₀ g₁ hb)).prob fun c₂ => (mkC P g₀ g₁ hb).DescentReady c₁ c₂) :
    (99 / 100 : ℝ) * (9 / 10) ≤ (midLaw P palg g₀ g₁ hb).expect (goodVal P) := by
  classical
  have hsupp := hS.2.1
  have hμv := hS.1
  unfold midLaw
  simp only [Dist.expect_bind]
  calc (99 / 100 : ℝ) * (9 / 10)
      ≤ (99 / 100 : ℝ) * (palg (mkC P g₀ g₁ hb)).expect fun c₁ =>
        (palg (mkC P g₀ g₁ hb)).prob fun c₂ => (mkC P g₀ g₁ hb).DescentReady c₁ c₂ :=
        mul_le_mul_of_nonneg_left hready (by norm_num)
    _ = (palg (mkC P g₀ g₁ hb)).expect fun c₁ => (99 / 100 : ℝ) *
        (palg (mkC P g₀ g₁ hb)).prob fun c₂ => (mkC P g₀ g₁ hb).DescentReady c₁ c₂ :=
        (Dist.expect_const_mul _ _ _).symm
    _ ≤ _ := by
      refine Dist.expect_mono hμv.1 fun c₁ hc₁ => ?_
      try dsimp only
      unfold Dist.prob
      rw [← Dist.expect_const_mul]
      refine Dist.expect_mono hμv.1 fun c₂ hc₂ => ?_
      dsimp only
      by_cases hr : (mkC P g₀ g₁ hb).DescentReady c₁ c₂
      · rw [if_pos hr, mul_one]
        exact innerLaw_ge P hcert hform g₀ g₁ hb hHyp hg c₁ c₂ (hsupp c₁ hc₁) (hsupp c₂ hc₂) hr
      · rw [if_neg hr, mul_zero]
        exact expect_goodVal_nonneg (valid_innerLaw P g₀ g₁ hb c₁ c₂)


open Classical in
/-- **T6.3 step (setup)** (PDF p. 47). Steps 1–2 end in a proper early split or a
good setup with probability `≥ (3/4)(98/100)`: Lemma 4.3 (`9/10` over `G_box`), Lemma 4.6(2)
(`9/10` over `P_alg ⊗ P_alg`), Lemma 5.1(3) (`99/100` over the characters, `≥ 98/100` after the
`o(1)` losses), the irreducibility of `h₀` and `f̃_ι` (Lemma 4.2(1)), and the support of `P_alg`. -/
theorem step_6_3_setup (hC : ClassicalInputs) : EvParams fun P =>
    Odd P.N → ¬ P.N.Prime → ¬ IsPrimePow P.N → (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ [NeZero P.N] (palg : (C : PolyCtx) → Dist C.Vec) (hpalg : ∀ C, (palg C).Valid)
      (fin : Finisher P),
      (∀ C : PolyCtx, C.P = P → C.Hyp → C.SamplerLaw (palg C)) →
      (3 / 4 : ℝ) * (98 / 100) ≤
        (outerPhase P palg hpalg fin).setup.expect
            ((outerPhase P palg hpalg fin).goodValue Setup.Good) := by
  classical
  obtain ⟨N₁, h1⟩ := lemma_4_3 hC
  obtain ⟨N₂, h2⟩ := lemma_4_6_2 hC
  obtain ⟨N₃, h3⟩ := shift_basic
  obtain ⟨N₄, h4⟩ := step_6_3_setup_form hC
  obtain ⟨N₅, h5⟩ := lemma_5_1_3_cert hC
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) N₅,
    fun P hP hN hodd hnp hpp hB _ palg hpalg fin hS => ?_⟩
  have hN₁ : N₁ ≤ P.N := by omega
  have hN₂ : N₂ ≤ P.N := by omega
  have hN₃ : N₃ ≤ P.N := by omega
  have hN₄ : N₄ ≤ P.N := by omega
  have hN₅ : N₅ ≤ P.N := by omega
  obtain ⟨hbox, hcnt⟩ := h1 P hP hN₁ hB
  have hready := h2 P hP hN₂
  have hd2 : 2 ≤ P.d := (h3 P hP hN₃).1
  have hform : FormStmt P := h4 P hP hN₄ hB
  have hcert : CertStmt P := h5 P hP hN₅
  have hirr : (irrF3 P.d).Nonempty := irrF3_nonempty P.d hd2
  have hGne : P.Gbox.Nonempty := by
    apply Finset.card_pos.1
    rcases Nat.eq_zero_or_pos P.Gbox.card with h0 | h0
    · exfalso
      have hsq : (0 : ℝ) ≤ ((P.G : ℝ) + 1) ^ 2 := sq_nonneg _
      rw [h0, Nat.cast_zero, mul_zero] at hbox
      linarith
    · exact h0
  show (3 / 4 : ℝ) * (98 / 100) ≤
    (setupLaw P palg).expect ((outerPhase P palg hpalg fin).goodValue Setup.Good)
  rw [goodValue_eq P palg hpalg fin, setupLaw_eq, if_neg (not_not.2 hGne), Dist.expect_bind]
  have hφ : ∀ g ∈ P.Gbox.filter (fun g => (4 : ℝ) / 5 * (P.rootPrimes g.1 g.2).card ≤
      (P.goodRootPrimes g.1 g.2).card),
      99 / 100 * (9 / 10) ≤ (gLaw P palg g).expect (goodVal P) := by
    intro g hgS
    obtain ⟨hgB, hgq⟩ := Finset.mem_filter.1 hgS
    have hQ : 4 * (P.rootPrimes g.1 g.2).card ≤ 5 * (P.goodRootPrimes g.1 g.2).card := by
      have : (4 : ℝ) * (P.rootPrimes g.1 g.2).card ≤ 5 * (P.goodRootPrimes g.1 g.2).card := by
        linarith
      exact_mod_cast this
    have hg' : (g.1, g.2) ∈ P.Gbox := by simpa using hgB
    unfold gLaw
    rw [if_neg (not_not.2 hirr), Dist.expect_bind]
    have := uniform_expect_lower (irrF3 P.d) (irrF3 P.d) hirr subset_rfl
      (fun h => (midLaw P palg g.1 g.2 (hbarOf h)).expect (goodVal P)) (99 / 100 * (9 / 10)) 1
      (by norm_num)
      (fun h hh => by
        have hHyp := hyp_of_mem hB hgB hh
        have hS' := hS (mkC P g.1 g.2 (hbarOf h)) rfl hHyp
        exact midLaw_ge P hcert hform palg hpalg g.1 g.2 (hbarOf h) hHyp hg' hS'
          (hready (mkC P g.1 g.2 (hbarOf h)) rfl hHyp hg' hQ _ hS'))
      (fun h _ => expect_goodVal_nonneg (valid_midLaw P hpalg _ _ _)) (by simp)
    rwa [mul_one] at this
  have key := uniform_expect_lower P.Gbox
    (P.Gbox.filter fun g => (4 : ℝ) / 5 * (P.rootPrimes g.1 g.2).card ≤
      (P.goodRootPrimes g.1 g.2).card) hGne (Finset.filter_subset _ _)
    (fun g => (gLaw P palg g).expect (goodVal P)) (99 / 100 * (9 / 10)) (9 / 10) (by norm_num)
    hφ (fun g _ => expect_goodVal_nonneg (valid_gLaw P hpalg g)) hcnt
  linarith

/-- **T6.3 step (descents)** (PDF p. 48). On a good setup, if `w` gives the splitting
event for `Q_good` (`x₁ = ∏_A q₀`, `y₁ = ∏_B q₀`, `A, B ⊆ Q_good` disjoint `r₀`-sets), the trial
hits (accepts, or returns a verified split) unless one of the `2r₀` descent trees fails: union
bound, `≥ 1 − 2r₀ (ln N)^{−2}`. (The checks of Step 3(b) pass: `r₀ ≥ 1`, `4x₁² ≤ N`, and the
`q₀ ∈ Q_good` are coprime to `N` and to `c_{1,d} c_{2,d}`; descent splits are proper.) -/
theorem step_6_3_descents : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) → ∀ σ : Setup P, σ.Good → ∀ w : ZMod P.N,
      SplitEvent P.N (σ.C.Qgood σ.c₁ σ.c₂) P.r0 w →
      1 - 2 * P.r0 * (log P.N) ^ (-(2 : ℝ)) ≤ (trialLaw σ w).prob TrialOut.IsHit := by
  classical
  refine Params.evLargeN.mono fun P hP hL => ?_
  intro _ σ hσ w hsplit
  obtain ⟨A, B, hA, hB, hAB, hAc, hBc, hlg⟩ := hsplit
  have hsubQ : ∀ q ∈ σ.C.Qgood σ.c₁ σ.c₂, q ∈ P.rootPrimes σ.C.g₀ σ.C.g₁ := by
    intro q hq
    have := (Finset.mem_filter.1 hq).1
    have h2 := (Finset.mem_filter.1 this).1
    rw [σ.hP] at h2; exact h2
  have hA' : A ⊆ P.rootPrimes σ.C.g₀ σ.C.g₁ := fun q hq => hsubQ q (hA hq)
  have hB' : B ⊆ P.rootPrimes σ.C.g₀ σ.C.g₁ := fun q hq => hsubQ q (hB hq)
  obtain ⟨gA, twoA, leA, sqA, pfA⟩ := side_facts hP hL hA' hAc
  obtain ⟨gB, twoB, leB, sqB, pfB⟩ := side_facts hP hL hB' hBc
  unfold trialLaw
  dsimp only
  rw [hlg]
  dsimp only
  rw [gA, gB, if_neg (by omega), if_neg (by omega),
      if_neg (by push Not; exact ⟨twoA, leA, twoB, leB, rfl, rfl⟩)]
  simp only [Int.toNat_natCast, pfA, pfB]
  rw [if_neg]
  swap
  · push Not
    refine ⟨sqA, sqB, hAc, hBc, hA', hB', hAB, fun q hq => ?_⟩
    rcases Finset.mem_union.1 hq with hq | hq
    · exact (Finset.mem_filter.1 (hA hq)).2.1
    · exact (Finset.mem_filter.1 (hB hq)).2.1
  set L := A.sort (· ≤ ·) ++ B.sort (· ≤ ·) with hLdef
  set f : ℕ → Dist (DOut (List (ℕ × DescRel))) := fun q =>
    DOut.bindD (σ.X.descentTree q) fun t => Dist.pure (.ok [(q, t)]) with hfdef
  have hfv : ∀ q, (f q).Valid := fun q =>
    DOut.valid_bindD (σ.X.valid_descentTree q) fun _ => Dist.valid_pure _
  have hSv : (DOut.seqList L f).Valid := DOut.valid_seqList L hfv
  have hN : σ.X.C.N = P.N := by
    show σ.C.P.N = P.N; rw [σ.hP]
  have hall : (DOut.seqList L f).All (SplitOK P.N) := by
    rw [← hN]
    exact DOut.all_seqList L fun q =>
      DOut.all_bindD (σ.X.all_descentTree q) fun _ => Dist.all_pure trivial
  -- the hit probability is `1 − Pr[FAIL]`
  have hprob : (Dist.map (fun r => match r with
      | .fail => TrialOut.reject
      | .split d => if Proper P.N d then .split d else .reject
      | .ok l => TrialOut.accept (⟨A, B, l⟩ : PRel)) (DOut.seqList L f)).prob TrialOut.IsHit =
      1 - DOut.pfail (DOut.seqList L f) := by
    unfold Dist.prob DOut.pfail Dist.prob
    rw [Dist.expect_map, ← Dist.expect_one_sub hSv]
    apply Dist.expect_congr
    intro o ho
    obtain ⟨wt, hw⟩ := ho
    have hok := hall _ hw
    simp only [Function.comp]
    cases o with
    | fail => simp [TrialOut.IsHit, DOut.IsFail]
    | split d =>
      have hd : Proper P.N d := hok
      simp [TrialOut.IsHit, DOut.IsFail, hd]
    | ok l => simp [TrialOut.IsHit, DOut.IsFail]
  refine le_trans ?_ (le_of_eq (Eq.trans hprob.symm (by congr 1)))
  -- union bound
  set ε : ℝ := (log P.N) ^ (-(2 : ℝ)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hq : ∀ q ∈ L, DOut.pfail (f q) ≤ ε := by
    intro q hqL
    have hqAB : q ∈ A ∪ B := by
      rcases List.mem_append.1 hqL with h | h
      · exact Finset.mem_union_left _ ((Finset.mem_sort _).1 h)
      · exact Finset.mem_union_right _ ((Finset.mem_sort _).1 h)
    have hqQ : q ∈ σ.C.Qgood σ.c₁ σ.c₂ := by
      rcases Finset.mem_union.1 hqAB with h | h
      · exact hA h
      · exact hB h
    have hgood := (Finset.mem_filter.1 hqQ).2.2
    have h1 := DOut.pfail_bindD_le (d := σ.X.descentTree q)
      (f := fun t => (Dist.pure (.ok [(q, t)]) : Dist (DOut (List (ℕ × DescRel)))))
      (σ.X.valid_descentTree q) le_rfl (fun _ => by simp [DOut.pfail, Dist.prob, DOut.IsFail])
    rw [pfail_add_notFail] at h1
    have : σ.C.N = P.N := by show σ.C.P.N = P.N; rw [σ.hP]
    rw [this] at hgood
    show DOut.pfail (f q) ≤ ε
    simp only [hfdef]
    have e : σ.X = DescCtx.mk σ.C σ.c₁ σ.c₂ := rfl
    rw [e] at h1 ⊢
    linarith
  have hsum := DOut.pfail_seqList_le L hfv
  have hsum2 : (L.map fun q => DOut.pfail (f q)).sum ≤ L.length * ε := by
    have := List.sum_le_card_nsmul (L.map fun q => DOut.pfail (f q)) ε (by
      intro y hy
      obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hy
      exact hq q hq')
    simpa using this
  have hlen : (L.length : ℝ) = 2 * P.r0 := by
    rw [hLdef, List.length_append, Finset.length_sort, Finset.length_sort, hAc, hBc]; push_cast;
        ring
  rw [hlen] at hsum2
  linarith


/-- **T6.3 step (rate numerics)** (PDF p. 48):
`(1 − 2r₀(ln N)^{−2}) L_N(1/3, −3.05) ≥ (3/4) L_N(1/3, −3.05) ≥ 2 exp(−3.1 Λ̂_{1/3})`. -/
theorem step_6_3_rate_numeric : EvParams fun P =>
    0 ≤ 1 - 2 * P.r0 * (log P.N) ^ (-(2 : ℝ)) ∧
    2 * exp (-(3.1 * P.Λ13h)) ≤ (1 - 2 * P.r0 * (log P.N) ^ (-(2 : ℝ))) * L13 P.N (-3.05) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_Ups_ge 2, eventually_log_ge 100,
    eventually_const_mul_L13_le (8 / 3 * exp 3.1) (a := -3.1) (b := -3.05) (by norm_num)]
    with N hU hL hK P hPN hP
  subst hPN
  set L := log (P.N : ℝ) with hLdef
  have hΥ := abs_le.1 hP.Υh_near
  have hΛ := abs_le.1 hP.Λ13h_near
  have he : exp 1 ≤ L := by have := Real.exp_one_lt_d9; linarith
  have hUl := Ups_le_log he
  have hΥ0 : (0 : ℚ) ≤ P.Υh := by
    have : (0 : ℝ) ≤ P.Υh := by linarith
    exact_mod_cast this
  have hr := (Params.r0_bounds hΥ0).2
  have hL0 : 0 < L := by linarith
  have hrp : L ^ (-(2 : ℝ)) = 1 / L ^ 2 := by
    rw [rpow_neg hL0.le, one_div]; norm_cast
  have ht : 2 * (P.r0 : ℝ) * L ^ (-(2 : ℝ)) ≤ 1 / 4 := by
    rw [hrp, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have ht0 : 0 ≤ 2 * (P.r0 : ℝ) * L ^ (-(2 : ℝ)) := by positivity
  refine ⟨by linarith, ?_⟩
  have h1 : exp (-(3.1 * (P.Λ13h : ℝ))) ≤ exp 3.1 * L13 P.N (-3.1) := by
    unfold L13; rw [← exp_add, exp_le_exp]; linarith
  have hL13 : 0 ≤ L13 P.N (-3.05) := (exp_pos _).le
  calc 2 * exp (-(3.1 * (P.Λ13h : ℝ))) ≤ 3 / 4 * (8 / 3 * exp 3.1 * L13 P.N (-3.1)) := by
        linarith
    _ ≤ 3 / 4 * L13 P.N (-3.05) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hL13

/-! #### Helpers for `step_6_3_finish`: the structure of `finish` (Step 4) -/

section FinishHelpers

variable {P : Params}

/-- The parity matrix `[v_{m₁}, …, v_{m_R}]` of a list of accepted pairs. -/
noncomputable def Vmat (σ : Setup P) (L : List (ZMod P.N × PRel)) :
    Fin L.length → Fin (Drow σ) → ZMod 2 :=
  fun r i => (parity σ (L[r]).2).getD i 0

/-- `x = ∑_s λ_s x⁽ˢ⁾`. -/
def xvec {R : ℕ} (xs : Fin 3 → Fin R → ZMod 2) (lam : Fin 3 → ZMod 2) : Fin R → ZMod 2 :=
  fun r => ∑ s, lam s * xs s r

open Classical in
/-- `T_x = {m_r : x_r = 1}`, as a set of positions. -/
def Tset {R : ℕ} (x : Fin R → ZMod 2) : Finset ℕ :=
  (univ.filter fun r : Fin R => x r = 1).map Fin.valEmbedding

open Classical in
/-- The relations in `T_x`. -/
def rsOf (L : List (ZMod P.N × PRel)) (x : Fin L.length → ZMod 2) : List PRel :=
  (List.finRange L.length).filter (fun r => x r = 1) |>.map fun r => (L[r]).2

open Classical in
/-- The outcome of Step 4 for one `λ`: `(T_x, Y)` if the finisher's square roots give `β̂₁, β̂₂`. -/
noncomputable def candOf (fin : Finisher P) (σ : Setup P) (L : List (ZMod P.N × PRel))
    (xs : Fin 3 → Fin L.length → ZMod 2) (lam : Fin 3 → ZMod 2) :
    Option (Finset ℕ × ZMod P.N) :=
  match fin.sqrt σ .one (pairs (rsOf L (xvec xs lam)) .one),
      fin.sqrt σ .two (pairs (rsOf L (xvec xs lam)) .two) with
  | some β₁, some β₂ =>
    some (Tset (xvec xs lam),
      Yval σ (rsOf L (xvec xs lam)) fun ι => match ι with | .one => β₁ | .two => β₂)
  | _, _ => none

open Classical in
theorem finish_eq (fin : Finisher P) (σ : Setup P) (L : List (ZMod P.N × PRel)) :
    finish fin σ L = match fin.kernel σ (Vmat σ L) with
      | none => none
      | some xs => match (lambdas.filterMap (candOf fin σ L xs)).head? with
        | none => none
        | some (T, Y) =>
          if IsUnit Y ∧ Y ^ 2 = ∏ i ∈ T, (L.map Prod.fst).getD i 1 then some (T, Y) else none := by
  unfold finish candOf Tset rsOf xvec Vmat
  dsimp only
  generalize fin.kernel σ _ = k
  rcases k with _ | xs
  · rfl
  · dsimp only
    rfl

theorem kernel3_spec {σ : Setup P} {R : ℕ} {V : Fin R → Fin (Drow σ) → ZMod 2}
    {xs : Fin 3 → Fin R → ZMod 2} (h : kernel3 σ V = some xs) :
    LinearIndependent (ZMod 2) xs ∧ ∀ s, ∑ r, xs s r • V r = 0 := by
  unfold kernel3 at h
  split_ifs at h with hex
  · obtain rfl := Option.some.inj h
    exact hex.choose_spec

/-- Three independent null vectors exist once `R ≥ D + 3` (`R_tot = D_row + 3`). -/
theorem exists_kernel3 {R D : ℕ} (V : Fin R → Fin D → ZMod 2) (h : D + 3 ≤ R) :
    ∃ x : Fin 3 → Fin R → ZMod 2, LinearIndependent (ZMod 2) x ∧ ∀ s, ∑ r, x s r • V r = 0 := by
  classical
  let f : (Fin R → ZMod 2) →ₗ[ZMod 2] (Fin D → ZMod 2) := Fintype.linearCombination (ZMod 2) V
  have hf : ∀ x, f x = ∑ r, x r • V r := fun x => Fintype.linearCombination_apply _ _ _
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : Module.finrank (ZMod 2) (LinearMap.range f) ≤ D := by
    calc _ ≤ Module.finrank (ZMod 2) (Fin D → ZMod 2) := Submodule.finrank_le _
      _ = D := by simp
  have h3 : Module.finrank (ZMod 2) (Fin R → ZMod 2) = R := by simp
  have h4 : 3 ≤ Module.finrank (ZMod 2) (LinearMap.ker f) := by omega
  let b := Module.finBasis (ZMod 2) (LinearMap.ker f)
  let e : Fin 3 → Fin (Module.finrank (ZMod 2) (LinearMap.ker f)) := Fin.castLE h4
  refine ⟨fun s => ((b (e s) : LinearMap.ker f) : Fin R → ZMod 2), ?_, fun s => ?_⟩
  · have hli : LinearIndependent (ZMod 2) (fun s => b (e s)) :=
      b.linearIndependent.comp e (Fin.castLE_injective h4)
    exact hli.map' (LinearMap.ker f).subtype (Submodule.ker_subtype _)
  · have := LinearMap.mem_ker.1 (b (e s)).2
    rwa [hf] at this

/-- A nonzero `λ` gives a nonzero `x` when the `x⁽ˢ⁾` are independent, so `T_x ≠ ∅`. -/
theorem exists_xvec_eq_one {R : ℕ} {xs : Fin 3 → Fin R → ZMod 2}
    (hli : LinearIndependent (ZMod 2) xs) {lam : Fin 3 → ZMod 2} (hlam : lam ∈ lambdas) :
    ∃ r, xvec xs lam r = 1 := by
  by_contra hcon
  push_neg at hcon
  have h0 : ∀ r, xvec xs lam r = 0 := fun r => by
    have h := hcon r
    generalize xvec xs lam r = a at h ⊢
    revert a; decide
  have hsum : ∑ s, lam s • xs s = 0 := by
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact h0 r
  have hz := Fintype.linearIndependent_iff.1 hli lam hsum
  have hne : ∃ s, lam s ≠ 0 := by
    simp only [lambdas, List.mem_cons, List.not_mem_nil, or_false] at hlam
    rcases hlam with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨s, hs⟩ := hne
  exact hs (hz s)

theorem mem_Tset {R : ℕ} {x : Fin R → ZMod 2} {i : ℕ} :
    i ∈ Tset x ↔ ∃ r : Fin R, x r = 1 ∧ (r : ℕ) = i := by
  classical
  simp [Tset]

theorem candOf_fst {fin : Finisher P} {σ : Setup P} {L : List (ZMod P.N × PRel)}
    {xs : Fin 3 → Fin L.length → ZMod 2} {lam : Fin 3 → ZMod 2} {T : Finset ℕ} {Y : ZMod P.N}
    (h : candOf fin σ L xs lam = some (T, Y)) : T = Tset (xvec xs lam) := by
  classical
  unfold candOf at h
  split at h
  · exact (Prod.mk.inj (Option.some.inj h)).1.symm
  · cases h

/-- Properties of `finish` that follow from its definition (for an admissible finisher). -/
theorem finish_spec_of_some {fin : Finisher P} (hadm : Admissible fin) (σ : Setup P)
    (L : List (ZMod P.N × PRel)) {T : Finset ℕ}
    {Y : ZMod P.N} (h : finish fin σ L = some (T, Y)) :
    T.Nonempty ∧ (∀ i ∈ T, i < L.length) ∧ IsUnit Y ∧
      Y ^ 2 = ∏ i ∈ T, (L.map Prod.fst).getD i 1 := by
  classical
  rw [finish_eq] at h
  split at h
  · cases h
  · rename_i xs hk
    split at h
    · cases h
    · rename_i T' Y' hh
      split_ifs at h with hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨lam, hlam, hcand⟩ := List.mem_filterMap.1 (List.mem_of_mem_head? hh)
      have hT := candOf_fst hcand
      refine ⟨?_, ?_, hc.1, hc.2⟩
      · obtain ⟨r, hr⟩ := exists_xvec_eq_one (hadm.kernel_sound σ _ hk).1 hlam
        exact ⟨r, hT ▸ mem_Tset.2 ⟨r, hr, rfl⟩⟩
      · intro i hi
        obtain ⟨r, -, rfl⟩ := mem_Tset.1 (hT ▸ hi)
        exact r.2

/-- The data of an accepted list: units `w_m` with `accept rel_m` in the support of the trial. -/
def AccList (σ : Setup P) (L : List (ZMod P.N × PRel)) : Prop :=
  ∀ x ∈ L, IsUnit x.1 ∧ (trialLaw σ x.1).Supp (.accept x.2)

end FinishHelpers

end Phase

end IntegerFactorization


/-! ### Relation (6.1): the algebra of accepted descent outputs -/

namespace IntegerFactorization
open Real Phase Finset

section ZpowN

variable {N : ℕ}

theorem zpowN_eq {x : ZMod N} (hx : IsUnit x) (e : ℤ) :
    zpowN x e = ((hx.unit ^ e : (ZMod N)ˣ) : ZMod N) := by
  unfold zpowN
  split_ifs with h
  · have he : e = (e.toNat : ℤ) := (Int.toNat_of_nonneg h).symm
    conv_rhs => rw [he]
    rw [zpow_natCast, Units.val_pow_eq_pow_val, hx.unit_spec]
  · have he : e = -(((-e).toNat : ℕ) : ℤ) := by omega
    conv_rhs => rw [he]
    rw [zpow_neg, zpow_natCast, ← ZMod.inv_coe_unit, Units.val_pow_eq_pow_val, hx.unit_spec]
    obtain ⟨u, rfl⟩ := hx
    rw [← Units.val_pow_eq_pow_val, ZMod.inv_coe_unit, ZMod.inv_coe_unit,
      ← Units.val_pow_eq_pow_val, inv_pow]

theorem isUnit_zpowN {x : ZMod N} (hx : IsUnit x) (e : ℤ) : IsUnit (zpowN x e) := by
  rw [zpowN_eq hx]; exact Units.isUnit _

theorem zpowN_add {x : ZMod N} (hx : IsUnit x) (a b : ℤ) :
    zpowN x (a + b) = zpowN x a * zpowN x b := by
  rw [zpowN_eq hx, zpowN_eq hx, zpowN_eq hx, zpow_add, Units.val_mul]

theorem zpowN_zero {x : ZMod N} (hx : IsUnit x) : zpowN x 0 = 1 := by
  rw [zpowN_eq hx]; simp

theorem zpowN_one {x : ZMod N} (hx : IsUnit x) : zpowN x 1 = x := by
  rw [zpowN_eq hx]; simp [hx.unit_spec]

theorem zpowN_mul_base {x y : ZMod N} (hx : IsUnit x) (hy : IsUnit y) (e : ℤ) :
    zpowN (x * y) e = zpowN x e * zpowN y e := by
  have hxy : (hx.mul hy).unit = hx.unit * hy.unit := Units.ext (by simp [IsUnit.unit_spec])
  rw [zpowN_eq (hx.mul hy), zpowN_eq hx, zpowN_eq hy, hxy, mul_zpow, Units.val_mul]

theorem zpowN_sum {x : ZMod N} (hx : IsUnit x) (l : List ℤ) :
    zpowN x l.sum = (l.map (zpowN x)).prod := by
  induction l with
  | nil => simpa using zpowN_zero hx
  | cons a l ih => rw [List.sum_cons, zpowN_add hx, ih, List.map_cons, List.prod_cons]

theorem zpowN_mul_neg {x : ZMod N} (hx : IsUnit x) (e : ℤ) : zpowN x e * zpowN x (-e) = 1 := by
  rw [← zpowN_add hx, add_neg_cancel, zpowN_zero hx]

theorem zpowN_pow {x : ZMod N} (hx : IsUnit x) (k : ℕ) (e : ℤ) :
    zpowN (x ^ k) e = zpowN x (k * e) := by
  rw [zpowN_eq (hx.pow k), zpowN_eq hx]
  have : (hx.pow k).unit = hx.unit ^ k := Units.ext (by simp [IsUnit.unit_spec])
  rw [this, ← zpow_natCast, ← zpow_mul]

theorem zpowN_list_prod {l : List ℕ} {v : ℕ → ℕ} (hl : ∀ p ∈ l, IsUnit ((p : ℕ) : ZMod N))
    (e : ℤ) :
    zpowN ((l.map fun p => ((p : ℕ) : ZMod N) ^ v p).prod) e =
      (l.map fun p => zpowN ((p : ℕ) : ZMod N) ((v p : ℤ) * e)).prod := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    rw [zpowN_eq isUnit_one]; simp
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    have hl' : ∀ p ∈ l, IsUnit ((p : ℕ) : ZMod N) := fun p hp => hl p (List.mem_cons_of_mem _ hp)
    have hrest : IsUnit ((l.map fun p => ((p : ℕ) : ZMod N) ^ v p).prod) := by
      refine (List.prod_induction IsUnit (fun _ _ => IsUnit.mul) isUnit_one ?_)
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact (hl' p hp).pow _
    rw [List.map_cons, List.prod_cons, zpowN_mul_base (ha.pow _) hrest, zpowN_pow ha, ih hl',
      List.map_cons, List.prod_cons]

end ZpowN

end IntegerFactorization


namespace IntegerFactorization
open Real Phase Finset

section Rel61

variable {P : Params}

/-- The bases inverted/raised in (6.1) and in `Y` are units mod `N`. -/
structure UnitsOK (σ : Setup P) : Prop where
  cd1 : IsUnit ((cdS σ .one : ℤ) : ZMod P.N)
  cd2 : IsUnit ((cdS σ .two : ℤ) : ZMod P.N)
  g1 : IsUnit ((σ.C.g₁ : ℤ) : ZMod P.N)
  primes : ∀ p ∈ primesB (P := P), IsUnit ((p : ℤ) : ZMod P.N)

/-- `φ_ι(γ_ι(a, b)) = c_{ι,d}(a − b m_N)` in `ℤ/N`. -/
def γv (σ : Setup P) (ι : Side) (y : ℤ × ℤ) : ZMod P.N :=
  ((cdS σ ι * (y.1 - y.2 * (σ.C.mN : ℤ)) : ℤ) : ZMod P.N)

/-- The right side of (6.1) for the relation `r`. -/
noncomputable def Rhs (σ : Setup P) (r : PRel) : ZMod P.N :=
  zpowN ((cdS σ .one : ℤ) : ZMod P.N) (expC r .one) *
  zpowN ((cdS σ .two : ℤ) : ZMod P.N) (expC r .two) *
  zpowN ((σ.C.g₁ : ℤ) : ZMod P.N) (expG r) *
  ((primesB (P := P)).map fun p : ℕ => zpowN ((p : ℤ) : ZMod P.N) (expU r p)).prod *
  ([Side.one, Side.two].map fun ι =>
    ((sideList r ι).map fun y => zpowN (γv σ ι y.1) y.2).prod).prod

theorem isUnit_of_gcd_one {N : ℕ} (x : ℤ) (h : Int.gcd x N = 1) : IsUnit ((x : ℤ) : ZMod N) := by
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.2 h
  have := congrArg (Int.cast : ℤ → ZMod N) huv
  push_cast at this
  rw [ZMod.natCast_self, mul_zero, add_zero] at this
  exact IsUnit.of_mul_eq_one (u : ZMod N) (by rw [mul_comm]; exact this)

theorem unitsOK_of_goodF (hB : ∀ p, p.Prime → p ∣ P.N → P.B < p) {σ : Setup P}
    (hσ : σ.GoodF) : UnitsOK σ := by
  obtain ⟨hCH, -, -, -, hr, -⟩ := hσ
  have hc := Int.isCoprime_iff_gcd_eq_one.2 hr.1
  have hc1 := Int.isCoprime_iff_gcd_eq_one.1 hc.of_mul_left_left
  have hc2 := Int.isCoprime_iff_gcd_eq_one.1 hc.of_mul_left_right
  have hN : σ.C.N = P.N := by rw [PolyCtx.N, σ.hP]
  have hcop : Nat.Coprime σ.C.g₁ σ.C.N := by
    have := hCH.1.2.2.2.2.2.2
    exact Nat.Coprime.coprime_dvd_left (dvd_mul_left _ _) this
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isUnit_of_gcd_one _ (by rw [← hN]; exact hc1)
  · exact isUnit_of_gcd_one _ (by rw [← hN]; exact hc2)
  · exact isUnit_of_gcd_one _ (by rw [← hN, Int.gcd_natCast_natCast]; exact hcop)
  · intro p hp
    have hpB : p.Prime ∧ p ≤ P.B := by
      simp only [primesB, Finset.mem_sort, Finset.mem_filter, Finset.mem_range] at hp
      exact ⟨hp.2, by omega⟩
    refine isUnit_of_gcd_one _ ?_
    rw [Int.gcd_natCast_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hpB.1).2 fun h => by have := hB p hpB.1 h; omega

theorem unitsOK_of_good (hB : ∀ p, p.Prime → p ∣ P.N → P.B < p) {σ : Setup P} (hσ : σ.Good) :
    UnitsOK σ :=
  unitsOK_of_goodF hB hσ.toF

theorem expC_cons (A B : Finset ℕ) (x : ℕ × DescRel) (ts : List (ℕ × DescRel)) (ι : Side) :
    expC ⟨A, B, x :: ts⟩ ι = expC ⟨A, B, [x]⟩ ι + expC ⟨A, B, ts⟩ ι := by simp [expC]

theorem expG_cons (A B : Finset ℕ) (x : ℕ × DescRel) (ts : List (ℕ × DescRel)) :
    expG ⟨A, B, x :: ts⟩ = expG ⟨A, B, [x]⟩ + expG ⟨A, B, ts⟩ := by simp [expG]

theorem expU_cons (A B : Finset ℕ) (x : ℕ × DescRel) (ts : List (ℕ × DescRel)) (p : ℕ) :
    expU ⟨A, B, x :: ts⟩ p = expU ⟨A, B, [x]⟩ p + expU ⟨A, B, ts⟩ p := by simp [expU]

theorem sideList_cons (A B : Finset ℕ) (x : ℕ × DescRel) (ts : List (ℕ × DescRel)) (ι : Side) :
    sideList ⟨A, B, x :: ts⟩ ι = sideList ⟨A, B, [x]⟩ ι ++ sideList ⟨A, B, ts⟩ ι := by
  simp [sideList]

theorem rhs_cons (σ : Setup P) (hU : UnitsOK σ) (A B : Finset ℕ) (x : ℕ × DescRel)
    (ts : List (ℕ × DescRel)) :
    Rhs σ ⟨A, B, x :: ts⟩ = Rhs σ ⟨A, B, [x]⟩ * Rhs σ ⟨A, B, ts⟩ := by
  unfold Rhs
  rw [expC_cons A B x ts .one, expC_cons A B x ts .two, expG_cons A B x ts, zpowN_add hU.cd1,
    zpowN_add hU.cd2, zpowN_add hU.g1]
  have hp : ((primesB (P := P)).map fun p : ℕ =>
        zpowN ((p : ℤ) : ZMod P.N) (expU ⟨A, B, x :: ts⟩ p)).prod =
      ((primesB (P := P)).map fun p : ℕ => zpowN ((p : ℤ) : ZMod P.N) (expU ⟨A, B, [x]⟩ p)).prod *
      ((primesB (P := P)).map fun p : ℕ =>
        zpowN ((p : ℤ) : ZMod P.N) (expU ⟨A, B, ts⟩ p)).prod := by
    rw [← List.prod_map_mul]
    refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
    rw [expU_cons, zpowN_add (hU.primes p hp)]
  have hs : ∀ ι, ((sideList ⟨A, B, x :: ts⟩ ι).map fun y => zpowN (γv σ ι y.1) y.2).prod =
      ((sideList ⟨A, B, [x]⟩ ι).map fun y => zpowN (γv σ ι y.1) y.2).prod *
      ((sideList ⟨A, B, ts⟩ ι).map fun y => zpowN (γv σ ι y.1) y.2).prod := by
    intro ι; rw [sideList_cons, List.map_append, List.prod_append]
  rw [hp]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hs]
  ring

/-- `Rhs` of the empty list is `1`. -/
theorem rhs_nil (σ : Setup P) (hU : UnitsOK σ) (A B : Finset ℕ) : Rhs σ ⟨A, B, []⟩ = 1 := by
  unfold Rhs
  have hp : ∀ p ∈ (primesB (P := P)), zpowN ((p : ℤ) : ZMod P.N) 0 = 1 := fun p hp =>
    zpowN_zero (hU.primes p hp)
  have hpr : ((primesB (P := P)).map fun p : ℕ =>
      zpowN ((p : ℤ) : ZMod P.N) (expU ⟨A, B, []⟩ p)).prod
      = 1 := by
    rw [List.prod_eq_one]
    intro x hx
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx
    simpa [expU] using hp p hp'
  have hg : zpowN ((σ.C.g₁ : ℕ) : ZMod P.N) 0 = 1 := zpowN_zero (by simpa using hU.g1)
  rw [hpr]
  simp [expC, expG, sideList, zpowN_zero hU.cd1, zpowN_zero hU.cd2, hg]

end Rel61

end IntegerFactorization


namespace IntegerFactorization
open Real Phase Finset

section Rel61b

variable {P : Params}

theorem prod_primesB {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ((primesB (P := P)).map f).prod =
      ∏ p ∈ (Finset.range (P.B + 1)).filter Nat.Prime, f p := by
  classical
  unfold primesB
  rw [← List.prod_toFinset f (Finset.sort_nodup _ _), Finset.sort_toFinset]

theorem nat_eq_prod_primesB {n : ℕ} (hn : 0 < n) (hs : ∀ p ∈ n.primeFactors, p ≤ P.B) :
    n = ((primesB (P := P)).map fun p => p ^ n.factorization p).prod := by
  rw [prod_primesB]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
  rw [Finsupp.prod_of_support_subset _ (s := (Finset.range (P.B + 1)).filter Nat.Prime) ?_ _
    (fun i _ => pow_zero i)]
  intro p hp
  rw [Nat.support_factorization] at hp
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨by have := hs p hp; omega, Nat.prime_of_mem_primeFactors hp⟩

theorem mN_mul {C : PolyCtx} [NeZero C.P.N] (hg : IsUnit ((C.g₁ : ℕ) : ZMod C.P.N)) :
    ((C.mN : ℕ) : ZMod C.P.N) * ((C.g₁ : ℕ) : ZMod C.P.N) = ((C.g₀ : ℕ) : ZMod C.P.N) := by
  unfold PolyCtx.mN
  rw [ZMod.natCast_zmod_val, mul_assoc, ZMod.inv_mul_of_unit _ hg, mul_one]

/-- `γ_ι(a, b)` is `c_{ι,d}` times `a − b m_N`. -/
theorem γv_eq (σ : Setup P) (ι : Side) (y : ℤ × ℤ) :
    γv σ ι y = ((cdS σ ι : ℤ) : ZMod P.N) * ((y.1 - y.2 * (σ.C.mN : ℤ) : ℤ) : ZMod P.N) := by
  unfold γv; push_cast; ring

/-- The node factors of a tree multiply to `1` (the relation
`1 ≡ c_ι c_ι′⁻¹ φ_ι(γ_ι(a))⁻¹ φ_ι′(γ_ι′(a))`, raised to `σ_par σ₀`). -/
theorem nodes_one (σ : Setup P) (hU : UnitsOK σ) (ε : ℤ) (ns : List NodeRec)
    (hu : ∀ nd ∈ ns, IsUnit ((nd.a.1 - nd.a.2 * (σ.C.mN : ℤ) : ℤ) : ZMod P.N)) :
    zpowN ((cdS σ .one : ℤ) : ZMod P.N)
        (ns.map fun nd => if nd.side = Side.one then ε * nd.σ else -(ε * nd.σ)).sum *
      zpowN ((cdS σ .two : ℤ) : ZMod P.N)
        (ns.map fun nd => if nd.side = Side.two then ε * nd.σ else -(ε * nd.σ)).sum *
      (ns.map fun nd => zpowN (γv σ .one nd.a)
        (if nd.side = Side.one then -(ε * nd.σ) else ε * nd.σ)).prod *
      (ns.map fun nd => zpowN (γv σ .two nd.a)
        (if nd.side = Side.two then -(ε * nd.σ) else ε * nd.σ)).prod = 1 := by
  rw [zpowN_sum hU.cd1, zpowN_sum hU.cd2, List.map_map, List.map_map, ← List.prod_map_mul,
    ← List.prod_map_mul, ← List.prod_map_mul]
  apply List.prod_eq_one
  intro z hz
  obtain ⟨nd, hnd, rfl⟩ := List.mem_map.1 hz
  have hnu := hu nd hnd
  simp only [Function.comp]
  rw [γv_eq, γv_eq, zpowN_mul_base hU.cd1 hnu, zpowN_mul_base hU.cd2 hnu]
  generalize ε * nd.σ = s
  by_cases hs : nd.side = Side.one
  · simp only [hs, if_true, show ¬ (Side.one = Side.two) from by decide, if_false]
    have a := zpowN_mul_neg hU.cd1 s
    have b := zpowN_mul_neg hU.cd2 s
    have c := zpowN_mul_neg hnu s
    have b' : zpowN ((cdS σ .two : ℤ) : ZMod P.N) (-s) * zpowN ((cdS σ .two : ℤ) : ZMod P.N) s
        = 1 := by rw [mul_comm]; exact b
    calc _ = (zpowN ((cdS σ .one : ℤ) : ZMod P.N) s * zpowN ((cdS σ .one : ℤ) : ZMod P.N) (-s)) *
          (zpowN ((cdS σ .two : ℤ) : ZMod P.N) (-s) * zpowN ((cdS σ .two : ℤ) : ZMod P.N) s) *
          (zpowN ((nd.a.1 - nd.a.2 * (σ.C.mN : ℤ) : ℤ) : ZMod P.N) s *
            zpowN ((nd.a.1 - nd.a.2 * (σ.C.mN : ℤ) : ℤ) : ZMod P.N) (-s)) := by ring
      _ = 1 := by rw [a, b', c]; ring
  · have hs2 : nd.side = Side.two := by cases h : nd.side <;> simp_all
    simp only [hs, hs2, if_false, if_true, show ¬ (Side.two = Side.one) from by decide]
    have a := zpowN_mul_neg hU.cd1 s
    have b := zpowN_mul_neg hU.cd2 s
    have c := zpowN_mul_neg hnu s
    have a' : zpowN ((cdS σ .one : ℤ) : ZMod P.N) (-s) * zpowN ((cdS σ .one : ℤ) : ZMod P.N) s
        = 1 := by rw [mul_comm]; exact a
    calc _ = (zpowN ((cdS σ .one : ℤ) : ZMod P.N) (-s) * zpowN ((cdS σ .one : ℤ) : ZMod P.N) s) *
          (zpowN ((cdS σ .two : ℤ) : ZMod P.N) s * zpowN ((cdS σ .two : ℤ) : ZMod P.N) (-s)) *
          (zpowN ((nd.a.1 - nd.a.2 * (σ.C.mN : ℤ) : ℤ) : ZMod P.N) s *
            zpowN ((nd.a.1 - nd.a.2 * (σ.C.mN : ℤ) : ℤ) : ZMod P.N) (-s)) := by ring
      _ = 1 := by rw [a', b, c]; ring

end Rel61b

end IntegerFactorization


namespace IntegerFactorization
open Real Phase Finset

section Rel61c

variable {P : Params}

theorem expC_single (A B : Finset ℕ) (q : ℕ) (t : DescRel) (ι : Side) :
    expC ⟨A, B, [(q, t)]⟩ ι =
      (if ι = Side.one then -(if q ∈ A then (1 : ℤ) else -1) else 0) +
      (t.nodes.map fun nd => if nd.side = ι then (if q ∈ A then (1 : ℤ) else -1) * nd.σ
        else -((if q ∈ A then (1 : ℤ) else -1) * nd.σ)).sum := by
  simp [expC]

theorem expG_single (A B : Finset ℕ) (q : ℕ) (t : DescRel) :
    expG ⟨A, B, [(q, t)]⟩ = if q ∈ A then (1 : ℤ) else -1 := by
  simp [expG]

theorem expU_single (A B : Finset ℕ) (q : ℕ) (t : DescRel) (p : ℕ) :
    expU ⟨A, B, [(q, t)]⟩ p =
      -(if q ∈ A then (1 : ℤ) else -1) * (t.nrat.natAbs.factorization p : ℤ) := by
  simp [expU]

theorem sideList_single (A B : Finset ℕ) (q : ℕ) (t : DescRel) (ι : Side) :
    sideList ⟨A, B, [(q, t)]⟩ ι =
      (if ι = Side.one then [(t.a0, if q ∈ A then (1 : ℤ) else -1)] else []) ++
      t.nodes.map fun nd => (nd.a, if nd.side = ι then -((if q ∈ A then (1 : ℤ) else -1) * nd.σ)
        else (if q ∈ A then (1 : ℤ) else -1) * nd.σ) := by
  simp [sideList]

/-- `a − b m_N` is a unit when `a g₁ − b g₀` is. -/
theorem unit_u {C : PolyCtx} [NeZero C.P.N] (hg : IsUnit ((C.g₁ : ℕ) : ZMod C.P.N)) (y : ℤ × ℤ)
    (h : IsUnit ((y.1 * (C.g₁ : ℤ) - y.2 * (C.g₀ : ℤ) : ℤ) : ZMod C.P.N)) :
    IsUnit ((y.1 - y.2 * (C.mN : ℤ) : ℤ) : ZMod C.P.N) := by
  have hm := mN_mul hg
  have e : ((y.1 * (C.g₁ : ℤ) - y.2 * (C.g₀ : ℤ) : ℤ) : ZMod C.P.N) =
      ((C.g₁ : ℕ) : ZMod C.P.N) * ((y.1 - y.2 * (C.mN : ℤ) : ℤ) : ZMod C.P.N) := by
    push_cast
    linear_combination (y.2 : ZMod C.P.N) * hm
  rw [e] at h
  exact isUnit_of_mul_isUnit_right h

/-- Root algebra: `q n = g u` gives `q^ε = c^{-ε} g^ε n^{-ε} (c u)^ε`. -/
theorem root_alg {N : ℕ} {Q G U Nn C : ZMod N} (hQ : IsUnit Q) (hG : IsUnit G) (hU : IsUnit U)
    (hNn : IsUnit Nn) (hC : IsUnit C) (h : Q * Nn = G * U) (ε : ℤ) :
    zpowN Q ε = zpowN C (-ε) * zpowN G ε * zpowN Nn (-ε) * zpowN (C * U) ε := by
  rw [zpowN_mul_base hC hU, zpowN_eq hQ, zpowN_eq hC, zpowN_eq hG, zpowN_eq hNn, zpowN_eq hU,
    zpowN_eq hC]
  have h' : hQ.unit * hNn.unit = hG.unit * hU.unit := Units.ext (by simpa using h)
  have hq : hQ.unit = hG.unit * hU.unit * hNn.unit⁻¹ := by rw [← h']; group
  rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
  congr 1
  rw [hq, mul_zpow, mul_zpow, inv_zpow, zpow_neg, zpow_neg]
  generalize hG.unit ^ ε = g
  generalize hU.unit ^ ε = u
  generalize hNn.unit ^ ε = n
  generalize hC.unit ^ ε = c
  rw [show c⁻¹ * g * n⁻¹ * (c * u) = (c⁻¹ * c) * (g * u * n⁻¹) by
    simp only [mul_comm, mul_left_comm, mul_assoc]]
  simp

/-- Equation (6.1) for one tree: `q^{σ₀} = Rhs ⟨A, B, [(q, t)]⟩`, where `σ₀ = ±1` is the sign of
`q`. -/
theorem tree_rel61 [NeZero P.N] (σ : Setup P) (hU : UnitsOK σ) (A B : Finset ℕ) (q : ℕ)
    (t : DescRel) (hq : IsUnit ((q : ℕ) : ZMod P.N)) (hI : σ.X.TreeInv q t) :
    zpowN ((q : ℕ) : ZMod P.N) (if q ∈ A then 1 else -1) = Rhs σ ⟨A, B, [(q, t)]⟩ := by
  classical
  obtain ⟨C, hP, c₁, c₂, ch₁, ch₂⟩ := σ
  subst hP
  have hg1 : IsUnit ((C.g₁ : ℕ) : ZMod C.P.N) := by simpa using hU.g1
  have hm := mN_mul hg1
  obtain ⟨hrel, hpos, hsm, hu0, hnG, hnσ⟩ := hI
  have hnum : IsUnit ((t.a0.1 * (C.g₁ : ℤ) - t.a0.2 * (C.g₀ : ℤ) : ℤ) : ZMod C.P.N) :=
    isUnit_of_gcd_one _ hu0
  have hu0' := unit_u hg1 t.a0 hnum
  have hqn : ((q : ℕ) : ZMod C.P.N) * ((t.nrat : ℤ) : ZMod C.P.N) =
      ((C.g₁ : ℕ) : ZMod C.P.N) * ((t.a0.1 - t.a0.2 * (C.mN : ℤ) : ℤ) : ZMod C.P.N) := by
    have := congrArg (Int.cast : ℤ → ZMod C.P.N) hrel
    dsimp only [Setup.X] at this
    push_cast at this ⊢
    linear_combination (-1 : ZMod C.P.N) * this + (t.a0.2 : ZMod C.P.N) * hm
  have hnr : IsUnit ((t.nrat : ℤ) : ZMod C.P.N) := by
    have : IsUnit (((q : ℕ) : ZMod C.P.N) * ((t.nrat : ℤ) : ZMod C.P.N)) := by
      rw [hqn]; exact hg1.mul hu0'
    exact isUnit_of_mul_isUnit_right this
  -- the node factors
  have hnodes := nodes_one ⟨C, rfl, c₁, c₂, ch₁, ch₂⟩ hU (if q ∈ A then (1 : ℤ) else -1) t.nodes
    (fun nd hnd => unit_u hg1 nd.a (isUnit_of_gcd_one _ (hnG nd hnd)))
  -- `n_rat` as a product of primes `≤ B`
  have hnat : (t.nrat : ℤ) = ((t.nrat.natAbs : ℕ) : ℤ) := by omega
  have hpr : ((t.nrat : ℤ) : ZMod C.P.N) =
      ((primesB (P := C.P)).map fun p => ((p : ℕ) : ZMod C.P.N) ^
        (t.nrat.natAbs.factorization p)).prod := by
    rw [hnat, Int.cast_natCast]
    conv_lhs => rw [nat_eq_prod_primesB (P := C.P) (n := t.nrat.natAbs) (by omega) hsm]
    push_cast
    simp [List.map_map, Function.comp_def, Int.natAbs_abs]
  have hpU : ∀ p ∈ primesB (P := C.P), IsUnit ((p : ℕ) : ZMod C.P.N) := fun p hp => by
    simpa using hU.primes p hp
  have hpp : ((primesB (P := C.P)).map fun p : ℕ => zpowN ((p : ℤ) : ZMod C.P.N)
        (-(if q ∈ A then (1 : ℤ) else -1) * (t.nrat.natAbs.factorization p : ℤ))).prod =
      zpowN ((t.nrat : ℤ) : ZMod C.P.N) (-(if q ∈ A then (1 : ℤ) else -1)) := by
    rw [hpr, zpowN_list_prod hpU]
    refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
    rw [Int.cast_natCast, mul_comm]
  have hroot := root_alg (Q := ((q : ℕ) : ZMod C.P.N)) hq hg1 hu0' hnr hU.cd1 hqn
    (if q ∈ A then (1 : ℤ) else -1)
  have hγ : γv ⟨C, rfl, c₁, c₂, ch₁, ch₂⟩ Side.one t.a0 =
      ((cdS ⟨C, rfl, c₁, c₂, ch₁, ch₂⟩ Side.one : ℤ) : ZMod C.P.N) *
        ((t.a0.1 - t.a0.2 * (C.mN : ℤ) : ℤ) : ZMod C.P.N) := γv_eq _ _ _
  unfold Rhs
  simp only [Int.cast_natCast] at hpp ⊢
  simp only [expC_single, expG_single, expU_single, sideList_single]
  simp only [if_true, ite_true, eq_self_iff_true, reduceCtorEq, if_false, ite_false,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.map_append,
    List.prod_append, List.nil_append, zero_add]
  rw [zpowN_add hU.cd1, hpp, hγ, hroot]
  generalize (if q ∈ A then (1 : ℤ) else -1) = ε at hnodes ⊢
  simp only [List.map_map, Function.comp_def]
  linear_combination (-(zpowN ((cdS ⟨C, rfl, c₁, c₂, ch₁, ch₂⟩ Side.one : ℤ) : ZMod C.P.N) (-ε) *
    zpowN ((C.g₁ : ℕ) : ZMod C.P.N) ε * zpowN ((t.nrat : ℤ) : ZMod C.P.N) (-ε) *
    zpowN (((cdS ⟨C, rfl, c₁, c₂, ch₁, ch₂⟩ Side.one : ℤ) : ZMod C.P.N) *
      ((t.a0.1 - t.a0.2 * (C.mN : ℤ) : ℤ) : ZMod C.P.N)) ε)) * hnodes

end Rel61c

end IntegerFactorization


namespace IntegerFactorization
open Real Phase Finset

section Rel61d

variable {P : Params}

theorem rhs_prod [NeZero P.N] (σ : Setup P) (hU : UnitsOK σ) (A B : Finset ℕ)
    (ts : List (ℕ × DescRel))
    (hts : ∀ x ∈ ts, IsUnit ((x.1 : ℕ) : ZMod P.N) ∧ σ.X.TreeInv x.1 x.2) :
    (ts.map fun x => zpowN ((x.1 : ℕ) : ZMod P.N) (if x.1 ∈ A then 1 else -1)).prod =
      Rhs σ ⟨A, B, ts⟩ := by
  induction ts with
  | nil => simp [rhs_nil σ hU A B]
  | cons x ts ih =>
    rw [rhs_cons σ hU, List.map_cons, List.prod_cons,
      ih (fun y hy => hts y (List.mem_cons_of_mem _ hy))]
    congr 1
    obtain ⟨q, t⟩ := x
    exact tree_rel61 σ hU A B q t (hts _ List.mem_cons_self).1 (hts _ List.mem_cons_self).2

/-- The invariant of an accepted relation of the trial `w`. -/
def RelInv (σ : Setup P) (w : ZMod P.N) (r : PRel) : Prop :=
  Disjoint r.A r.B ∧
  (∀ q ∈ r.A ∪ r.B, IsUnit ((q : ℕ) : ZMod P.N)) ∧
  r.trees.map Prod.fst = r.A.sort (· ≤ ·) ++ r.B.sort (· ≤ ·) ∧
  (∀ x ∈ r.trees, σ.X.TreeInv x.1 x.2) ∧
  w * ∏ q ∈ r.B, ((q : ℕ) : ZMod P.N) = ∏ q ∈ r.A, ((q : ℕ) : ZMod P.N)

theorem prod_sort_map {M : Type*} [CommMonoid M] (s : Finset ℕ) (f : ℕ → M) :
    ((s.sort (· ≤ ·)).map f).prod = ∏ q ∈ s, f q := by
  classical
  rw [← List.prod_toFinset f (Finset.sort_nodup _ _), Finset.sort_toFinset]

/-- (6.1): an accepted relation satisfies `w ≡ Rhs`. -/
theorem rel61_of_inv [NeZero P.N] (σ : Setup P) (hU : UnitsOK σ) (w : ZMod P.N) (r : PRel)
    (hI : RelInv σ w r) : w = Rhs σ r := by
  obtain ⟨A, B, ts⟩ := r
  obtain ⟨hdis, hunit, hmap, hts, hw⟩ := hI
  simp only at hdis hunit hmap hts hw
  have hts' : ∀ x ∈ ts, IsUnit ((x.1 : ℕ) : ZMod P.N) ∧ σ.X.TreeInv x.1 x.2 := fun x hx =>
    ⟨hunit x.1 (by
        have : x.1 ∈ ts.map Prod.fst := List.mem_map_of_mem hx
        rw [hmap] at this
        rcases List.mem_append.1 this with h | h
        · exact Finset.mem_union_left _ ((Finset.mem_sort _).1 h)
        · exact Finset.mem_union_right _ ((Finset.mem_sort _).1 h)), hts x hx⟩
  rw [← rhs_prod σ hU A B ts hts']
  set h : ℕ → ZMod P.N := fun q => zpowN ((q : ℕ) : ZMod P.N) (if q ∈ A then 1 else -1) with hh
  have e : (ts.map fun x => zpowN ((x.1 : ℕ) : ZMod P.N) (if x.1 ∈ A then 1 else -1)).prod =
      ((ts.map Prod.fst).map h).prod := by
    rw [List.map_map]; rfl
  have hA : ∏ q ∈ A, h q = ∏ q ∈ A, ((q : ℕ) : ZMod P.N) :=
    Finset.prod_congr rfl fun q hq => by
      simp only [hh, if_pos hq]
      exact zpowN_one (hunit q (Finset.mem_union_left _ hq))
  have hBn : (∏ q ∈ B, h q) * ∏ q ∈ B, ((q : ℕ) : ZMod P.N) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun q hq => ?_
    have hqA : q ∉ A := fun h' => Finset.disjoint_left.1 hdis h' hq
    have hu := hunit q (Finset.mem_union_right _ hq)
    simp only [hh, if_neg hqA]
    calc zpowN ((q : ℕ) : ZMod P.N) (-1) * ((q : ℕ) : ZMod P.N)
        = zpowN ((q : ℕ) : ZMod P.N) (-1) * zpowN ((q : ℕ) : ZMod P.N) 1 := by
          rw [zpowN_one hu]
      _ = zpowN ((q : ℕ) : ZMod P.N) 1 * zpowN ((q : ℕ) : ZMod P.N) (-1) := mul_comm _ _
      _ = 1 := zpowN_mul_neg hu 1
  rw [e, hmap, List.map_append, List.prod_append, prod_sort_map A h, prod_sort_map B h, hA]
  calc w = w * ((∏ q ∈ B, ((q : ℕ) : ZMod P.N)) * ∏ q ∈ B, h q) := by
        rw [mul_comm (∏ q ∈ B, ((q : ℕ) : ZMod P.N)), hBn, mul_one]
    _ = (w * ∏ q ∈ B, ((q : ℕ) : ZMod P.N)) * ∏ q ∈ B, h q := by ring
    _ = _ := by rw [hw]

end Rel61d

end IntegerFactorization


namespace IntegerFactorization
open Real Phase Finset

section Rel61e

variable {P : Params}

theorem all_seqList_trees (X : DescCtx) (L : List ℕ)
    (hL : ∀ q ∈ L, (X.descentTree q).All (OkAll (X.TreeInv q))) :
    (DOut.seqList L fun q => DOut.bindD (X.descentTree q) fun t => Dist.pure (.ok [(q, t)])).All
      (OkAll fun l => l.map Prod.fst = L ∧ ∀ x ∈ l, X.TreeInv x.1 x.2) := by
  induction L with
  | nil =>
    refine Dist.all_pure ?_
    show _ ∧ _
    exact ⟨rfl, fun x hx => absurd hx List.not_mem_nil⟩
  | cons q L ih =>
    refine DOut.all_bindD' (Q := fun r => ∃ t, r = [(q, t)] ∧ X.TreeInv q t) ?_
      fun r hr => DOut.all_bindD'
        (Q := fun l => l.map Prod.fst = L ∧ ∀ x ∈ l, X.TreeInv x.1 x.2)
        (ih fun q' hq' => hL q' (List.mem_cons_of_mem _ hq')) fun rs hrs => Dist.all_pure ?_
    · refine DOut.all_bindD' (Q := X.TreeInv q) (hL q List.mem_cons_self)
        fun t ht => Dist.all_pure ?_
      show ∃ t', [(q, t)] = [(q, t')] ∧ X.TreeInv q t'
      exact ⟨t, rfl, ht⟩
    · obtain ⟨t, rfl, ht⟩ := hr
      show (([(q, t)] ++ rs).map Prod.fst = q :: L) ∧ ∀ x ∈ [(q, t)] ++ rs, X.TreeInv x.1 x.2
      refine ⟨by simp [hrs.1], fun x hx => ?_⟩
      rcases List.mem_append.1 hx with h | h
      · rcases List.mem_singleton.1 h with rfl; exact ht
      · exact hrs.2 x h

theorem w_rel {N : ℕ} [NeZero N] (w : ZMod N) (v : ℤ × ℤ) (hv : InLz N (w.val : ℤ) v)
    (h1 : 0 ≤ v.1) (h2 : 0 ≤ v.2) :
    w * ((v.2.toNat : ℕ) : ZMod N) = ((v.1.toNat : ℕ) : ZMod N) := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hv
  push_cast at hz
  rw [ZMod.natCast_zmod_val] at hz
  have e1 : ((v.1.toNat : ℕ) : ZMod N) = (v.1 : ZMod N) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
  have e2 : ((v.2.toNat : ℕ) : ZMod N) = (v.2 : ZMod N) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h2]
  rw [e1, e2]
  linear_combination (-1 : ZMod N) * hz

theorem lgOut_inLz (N z : ℤ) (hN : 0 < N) : InLz N z (lgOut N z) := by
  have hind : det2 (N, 0) (z, 1) ≠ 0 := by simp [det2]; exact hN.ne'
  obtain ⟨-, hspan, -⟩ := lagrangeGauss_spec (N, 0) (z, 1) hind
  have hv₁L : InLz N z (lagrangeGauss (N, 0) (z, 1)).1 := by
    rw [← inSpan_Lz N z hN.ne', ← hspan]; exact ⟨1, 0, by simp⟩
  unfold lgOut
  dsimp only
  split_ifs
  · unfold InLz at hv₁L ⊢
    have := dvd_neg.2 hv₁L
    convert this using 1
    simp only [Prod.fst_neg, Prod.snd_neg]
    ring
  · exact hv₁L

/-- Elements of `P₀(g₀, g₁)` are units mod `N`. -/
theorem isUnit_of_mem_rootPrimes {g₀ g₁ q : ℕ} (hq : q ∈ P.rootPrimes g₀ g₁) :
    IsUnit ((q : ℕ) : ZMod P.N) ∧ q.Prime ∧ ¬ q ∣ g₁ := by
  unfold Params.rootPrimes at hq
  simp only [Finset.mem_filter] at hq
  obtain ⟨-, hp, hd⟩ := hq
  refine ⟨?_, hp, fun h => hd ?_⟩
  · rw [ZMod.isUnit_iff_coprime]
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hd
      (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left h 3) _) _)
  · exact Dvd.dvd.mul_left h _

end Rel61e

end IntegerFactorization


namespace IntegerFactorization
open Real Phase Finset

section Rel61f

variable {P : Params}

/-- The invariant of the accepted relations of a trial (Step 3(b–c)): the descent outputs satisfy
the tree invariants, the roots are `A ⊔ B`, and `w y₁ = x₁ (mod N)`. -/
theorem inv_trialLaw [NeZero P.N] (hN : 0 < P.N) (σ : Setup P)
    (hGb : (σ.C.g₀, σ.C.g₁) ∈ P.Gbox)
    (hT : ∀ q ∈ P.rootPrimes σ.C.g₀ σ.C.g₁, ∀ w ∈ P.Bq q,
      2 ^ 100 ≤ (P.tuned (((w.1 * σ.C.g₁ - w.2 * σ.C.g₀ : ℤ) : ℚ) / q) P.J).2 ∧
      10 ≤ (P.tuned (((w.1 * σ.C.g₁ - w.2 * σ.C.g₀ : ℤ) : ℚ) / q) P.J).1 ∧
      (P.tuned (((w.1 * σ.C.g₁ - w.2 * σ.C.g₀ : ℤ) : ℚ) / q) P.J).2 ≤ P.B)
    (w : ZMod P.N) : (trialLaw σ w).All (OutAcc (RelInv σ w)) := by
  classical
  obtain ⟨C, hP, c₁, c₂, ch₁, ch₂⟩ := σ
  subst hP
  unfold trialLaw
  dsimp only
  refine Dist.all_guard trivial fun _ => ?_
  refine Dist.all_guard trivial fun _ => ?_
  refine Dist.all_guard trivial fun h3 => ?_
  refine Dist.all_guard trivial fun h4 => ?_
  obtain ⟨hv1, -, hv2, -, -, -⟩ := not_not.1 h3
  obtain ⟨hsq1, hsq2, -, -, hAsub, hBsub, hdis, -⟩ := not_not.1 h4
  have hv := lgOut_inLz (C.P.N : ℤ) (w.val : ℤ) (by exact_mod_cast hN)
  have hrel := w_rel w _ hv (by omega) (by omega)
  refine Dist.all_map_of (R := OkAll fun l =>
      l.map Prod.fst = (lgOut C.P.N (w.val : ℤ)).1.toNat.primeFactors.sort (· ≤ ·) ++
        (lgOut C.P.N (w.val : ℤ)).2.toNat.primeFactors.sort (· ≤ ·) ∧
      ∀ x ∈ l, (DescCtx.mk C c₁ c₂).TreeInv x.1 x.2)
    (all_seqList_trees (DescCtx.mk C c₁ c₂) _ ?_) ?_
  · intro q hq
    have hqm : q ∈ (lgOut C.P.N (w.val : ℤ)).1.toNat.primeFactors ∪
        (lgOut C.P.N (w.val : ℤ)).2.toNat.primeFactors := by
      rcases List.mem_append.1 hq with h | h
      · exact Finset.mem_union_left _ ((Finset.mem_sort _).1 h)
      · exact Finset.mem_union_right _ ((Finset.mem_sort _).1 h)
    have hqr : q ∈ C.P.rootPrimes C.g₀ C.g₁ := by
      rcases Finset.mem_union.1 hqm with h | h
      · exact hAsub h
      · exact hBsub h
    obtain ⟨-, hqp, hqg⟩ := isUnit_of_mem_rootPrimes hqr
    exact (DescCtx.mk C c₁ c₂).inv_descentTree hN q hqp hqg (hT q hqr)
  · intro r hr
    cases r with
    | fail => trivial
    | split d => dsimp only; split_ifs <;> trivial
    | ok l =>
      obtain ⟨hl1, hl2⟩ := hr
      show RelInv ⟨C, rfl, c₁, c₂, ch₁, ch₂⟩ w ⟨_, _, l⟩
      refine ⟨hdis, ?_, hl1, hl2, ?_⟩
      · intro q hq
        rcases Finset.mem_union.1 hq with h | h
        · exact (isUnit_of_mem_rootPrimes (hAsub h)).1
        · exact (isUnit_of_mem_rootPrimes (hBsub h)).1
      · rw [← Nat.cast_prod, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq1,
          Nat.prod_primeFactors_of_squarefree hsq2]
        exact hrel

end Rel61f

end IntegerFactorization


namespace IntegerFactorization
open Real Phase Finset

section YAlg

variable {P : Params}

/-- The aggregate right side of (6.1) for a list of relations (what `Y²` must equal). -/
noncomputable def Agg (σ : Setup P) (rs : List PRel) : ZMod P.N :=
  zpowN ((cdS σ .one : ℤ) : ZMod P.N) ((rs.map fun r => expC r .one).sum) *
  zpowN ((cdS σ .two : ℤ) : ZMod P.N) ((rs.map fun r => expC r .two).sum) *
  zpowN ((σ.C.g₁ : ℤ) : ZMod P.N) ((rs.map expG).sum) *
  ((primesB (P := P)).map fun p : ℕ =>
    zpowN ((p : ℤ) : ZMod P.N) ((rs.map fun r => expU r p).sum)).prod *
  ([Side.one, Side.two].map fun ι =>
    (((rs.flatMap fun r => sideList r ι)).map fun y => zpowN (γv σ ι y.1) y.2).prod).prod

theorem agg_cons (σ : Setup P) (hU : UnitsOK σ) (r : PRel) (rs : List PRel) :
    Agg σ (r :: rs) = Rhs σ r * Agg σ rs := by
  unfold Agg Rhs
  simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.prod_append,
    zpowN_add hU.cd1, zpowN_add hU.cd2, zpowN_add hU.g1, List.prod_cons, List.prod_nil,
    List.map_nil, mul_one]
  have hp : ((primesB (P := P)).map fun p : ℕ => zpowN ((p : ℤ) : ZMod P.N)
        (expU r p + (rs.map fun r => expU r p).sum)).prod =
      ((primesB (P := P)).map fun p : ℕ => zpowN ((p : ℤ) : ZMod P.N) (expU r p)).prod *
      ((primesB (P := P)).map fun p : ℕ =>
        zpowN ((p : ℤ) : ZMod P.N) ((rs.map fun r => expU r p).sum)).prod := by
    rw [← List.prod_map_mul]
    refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
    rw [zpowN_add (hU.primes p hp)]
  rw [hp]
  ring

theorem agg_nil (σ : Setup P) (hU : UnitsOK σ) : Agg σ [] = 1 := by
  have := rhs_nil σ hU ∅ ∅
  unfold Agg
  simp only [List.map_nil, List.sum_nil, List.flatMap_nil, List.prod_nil, List.map_cons,
    List.prod_cons, mul_one, zpowN_zero hU.cd1, zpowN_zero hU.cd2, zpowN_zero hU.g1]
  have hp : ((primesB (P := P)).map fun p : ℕ => zpowN ((p : ℤ) : ZMod P.N) 0).prod = 1 := by
    rw [List.prod_eq_one]
    intro x hx
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx
    exact zpowN_zero (hU.primes p hp')
  rw [hp]; ring

theorem rhs_list_prod (σ : Setup P) (hU : UnitsOK σ) (rs : List PRel) :
    (rs.map (Rhs σ)).prod = Agg σ rs := by
  induction rs with
  | nil => simp [agg_nil σ hU]
  | cons r rs ih => rw [agg_cons σ hU, List.map_cons, List.prod_cons, ih]

/-- `∏ g · (∏_{s = −1} g⁻¹)² = ∏ g^s` for signs `±1` and units `g`. -/
theorem list_sign_sq {N : ℕ} (fl : List ((ℤ × ℤ) × ℤ)) (γ : ℤ × ℤ → ZMod N)
    (hl : ∀ y ∈ fl, IsUnit (γ y.1) ∧ (y.2 = 1 ∨ y.2 = -1)) :
    (fl.map fun y => γ y.1).prod *
      (((fl.filter fun y => y.2 = -1).map fun y => (γ y.1)⁻¹).prod) ^ 2 =
      (fl.map fun y => zpowN (γ y.1) y.2).prod := by
  induction fl with
  | nil => simp
  | cons y fl ih =>
    obtain ⟨hu, hs⟩ := hl y List.mem_cons_self
    have ih' := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
    rcases hs with hs | hs
    · have h1 : ¬ (y.2 = -1) := by omega
      simp only [List.map_cons, List.prod_cons, List.filter_cons, h1, decide_false,
        Bool.false_eq_true, if_false, hs, zpowN_one hu, decide_eq_true_eq,
        show ¬ ((1 : ℤ) = -1) from by decide]
      rw [← ih']; ring
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, hs, decide_true, if_true]
      have hz : zpowN (γ y.1) (-1) = (γ y.1)⁻¹ := by
        rw [zpowN_eq hu]
        simp [← ZMod.inv_coe_unit, hu.unit_spec]
      rw [hz, ← ih']
      have hinv : γ y.1 * (γ y.1)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
      linear_combination (((fl.map fun y => γ y.1).prod) *
        (((fl.filter fun y => y.2 = -1).map fun y => (γ y.1)⁻¹).prod) ^ 2 * (γ y.1)⁻¹) * hinv

end YAlg

end IntegerFactorization


namespace IntegerFactorization
open Real Phase Finset Polynomial

section YAlg2

variable {P : Params}

theorem B_sq {N : ℕ} (b d : ZMod N) (hd : IsUnit d) (fl : List ((ℤ × ℤ) × ℤ)) (γ : ℤ × ℤ → ZMod N)
    (hl : ∀ y ∈ fl, IsUnit (γ y.1) ∧ (y.2 = 1 ∨ y.2 = -1))
    (hb : b ^ 2 = d ^ 2 * (fl.map fun y => γ y.1).prod) :
    (b * d⁻¹ * ((fl.filter fun y => y.2 = -1).map fun y => (γ y.1)⁻¹).prod) ^ 2 =
      (fl.map fun y => zpowN (γ y.1) y.2).prod := by
  rw [← list_sign_sq fl γ hl]
  have hdinv : d * d⁻¹ = 1 := ZMod.mul_inv_of_unit _ hd
  linear_combination (d⁻¹ ^ 2 * (((fl.filter fun y => y.2 = -1).map fun y => (γ y.1)⁻¹).prod) ^ 2)
      * hb +
    ((fl.map fun y => γ y.1).prod * (((fl.filter fun y => y.2 = -1).map fun y =>
      (γ y.1)⁻¹).prod) ^ 2 * (d * d⁻¹ + 1)) * hdinv

/-- Evaluation of `Γ̃_{x,ι}` at `c_{ι,d} m_N`: `f̃′(t)² ∏ φ(γ)`. -/
theorem Γpoly_eval (σ : Setup P) (ι : Side) (rs : List PRel) :
    (((Γpoly σ ι rs).eval (cdS σ ι * (σ.C.mN : ℤ)) : ℤ) : ZMod P.N) =
      (((derivative (σ.C.ftil (σ.X.vec ι))).eval (cdS σ ι * (σ.C.mN : ℤ)) : ℤ) : ZMod P.N) ^ 2 *
        ((rs.flatMap fun r => sideList r ι).map fun y => γv σ ι y.1).prod := by
  have hfold : ∀ fl : List ((ℤ × ℤ) × ℤ),
      (((fl.foldr (fun x acc => (Polynomial.C (cdS σ ι * x.1.1) - Polynomial.C x.1.2 * X) * acc)
        (1 : ℤ[X])).eval (cdS σ ι * (σ.C.mN : ℤ)) : ℤ) : ZMod P.N) =
        (fl.map fun y => γv σ ι y.1).prod := by
    intro fl
    induction fl with
    | nil => simp
    | cons x fl ih =>
      simp only [List.foldr_cons, eval_mul, eval_sub, eval_C, eval_X, List.map_cons,
        List.prod_cons, Int.cast_mul, ih]
      unfold γv
      push_cast
      ring
  unfold Γpoly
  rw [eval_mul, eval_pow, Int.cast_mul, Int.cast_pow, hfold]

theorem Yval_sq [NeZero P.N] (σ : Setup P) (hU : UnitsOK σ) (rs : List PRel)
    (hsign : ∀ r ∈ rs, ∀ ι, ∀ y ∈ sideList r ι, y.2 = 1 ∨ y.2 = -1)
    (hγ : ∀ r ∈ rs, ∀ ι, ∀ y ∈ sideList r ι, IsUnit (γv σ ι y.1))
    (hd : ∀ ι, IsUnit
      (((derivative (σ.C.ftil (σ.X.vec ι))).eval (cdS σ ι * (σ.C.mN : ℤ)) : ℤ) : ZMod P.N))
    (hroot : ∀ ι,
      (((σ.C.ftil (σ.X.vec ι)).eval (cdS σ ι * (σ.C.mN : ℤ)) : ℤ) : ZMod P.N) = 0)
    (hE1 : 2 ∣ (rs.map fun r => expC r .one).sum) (hE2 : 2 ∣ (rs.map fun r => expC r .two).sum)
    (hEg : 2 ∣ (rs.map expG).sum)
    (hEu : ∀ p ∈ primesB (P := P), 2 ∣ (rs.map fun r => expU r p).sum)
    (β : Side → ℤ[X]) (hβ : ∀ ι, σ.C.ftil (σ.X.vec ι) ∣ (β ι) ^ 2 - Γpoly σ ι rs) :
    (Yval σ rs β) ^ 2 = Agg σ rs := by
  have hfl : ∀ ι, ∀ y ∈ rs.flatMap (fun r => sideList r ι),
      IsUnit (γv σ ι y.1) ∧ (y.2 = 1 ∨ y.2 = -1) := by
    intro ι y hy
    obtain ⟨r, hr, hy'⟩ := List.mem_flatMap.1 hy
    exact ⟨hγ r hr ι y hy', hsign r hr ι y hy'⟩
  have hB : ∀ ι, ((((β ι).eval (cdS σ ι * (σ.C.mN : ℤ)) : ℤ) : ZMod P.N) *
      (((derivative (σ.C.ftil (σ.X.vec ι))).eval (cdS σ ι * (σ.C.mN : ℤ)) : ℤ) : ZMod P.N)⁻¹ *
      (((rs.flatMap fun r => sideList r ι).filter fun y => y.2 = -1).map
        fun y => (γv σ ι y.1)⁻¹).prod) ^ 2 =
      ((rs.flatMap fun r => sideList r ι).map fun y => zpowN (γv σ ι y.1) y.2).prod := by
    intro ι
    refine B_sq _ _ (hd ι) _ _ (hfl ι) ?_
    obtain ⟨h, hh⟩ := hβ ι
    have := congrArg (fun p : ℤ[X] => ((p.eval (cdS σ ι * (σ.C.mN : ℤ)) : ℤ) : ZMod P.N)) hh
    simp only [eval_sub, eval_pow, eval_mul, Int.cast_sub, Int.cast_pow, Int.cast_mul] at this
    rw [Γpoly_eval, hroot ι, zero_mul] at this
    linear_combination this
  -- the `A`-part
  have hsq1 : ∀ (c : ZMod P.N) (hc : IsUnit c) (E : ℤ), 2 ∣ E →
      zpowN c (E / 2) * zpowN c (E / 2) = zpowN c E := by
    intro c hc E hE
    rw [← zpowN_add hc]; congr 1; omega
  unfold Yval Agg
  dsimp only
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hP : (((primesB (P := P)).map fun p : ℕ => zpowN ((p : ℤ) : ZMod P.N)
        ((rs.map fun r => expU r p).sum / 2)).prod) ^ 2 =
      ((primesB (P := P)).map fun p : ℕ => zpowN ((p : ℤ) : ZMod P.N)
        ((rs.map fun r => expU r p).sum)).prod := by
    rw [sq, ← List.prod_map_mul]
    refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
    exact hsq1 _ (hU.primes p hp) _ (hEu p hp)
  have h1 := hsq1 _ hU.cd1 _ hE1
  have h2 := hsq1 _ hU.cd2 _ hE2
  have h3 := hsq1 _ hU.g1 _ hEg
  have hb1 := hB Side.one
  have hb2 := hB Side.two
  simp only [γv] at hb1 hb2 ⊢
  rw [← h1, ← h2, ← h3, ← hP, ← hb1, ← hb2]
  ring

end YAlg2

end IntegerFactorization


namespace IntegerFactorization
open Real Phase Finset Polynomial

section FinishY

variable {P : Params}

open Classical in
/-- The selected accepted pairs `(w_m, rel_m)`, `m ∈ T_x`. -/
noncomputable def selL (L : List (ZMod P.N × PRel)) (x : Fin L.length → ZMod 2) :
    List (ZMod P.N × PRel) :=
  ((List.finRange L.length).filter fun r => x r = 1).map fun r => L[r]

theorem rsOf_eq_selL (L : List (ZMod P.N × PRel)) (x : Fin L.length → ZMod 2) :
    rsOf L x = (selL L x).map Prod.snd := by
  classical
  unfold rsOf selL
  rw [List.map_map]; rfl

theorem mem_selL {L : List (ZMod P.N × PRel)} {x : Fin L.length → ZMod 2} {z}
    (hz : z ∈ selL L x) : z ∈ L := by
  classical
  unfold selL at hz
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hz
  exact List.getElem_mem _

/-- The pairs fed to Lemma 5.2 in Step 4 come from the accepted relations. -/
theorem pairOK_rsOf {L : List (ZMod P.N × PRel)}
    (hPL : ∀ z ∈ L, ∀ ι, ∀ y ∈ sideList z.2 ι, PairOK P.N y.1) (x : Fin L.length → ZMod 2)
    (ι : Side) : ∀ w ∈ pairs (rsOf L x) ι, PairOK P.N w := by
  intro w hw
  unfold pairs at hw
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw
  obtain ⟨r, hr, hy⟩ := List.mem_flatMap.1 hy
  rw [rsOf_eq_selL] at hr
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
  exact hPL z (mem_selL hz) ι y hy

theorem prod_filter_finRange {M : Type*} [CommMonoid M] (n : ℕ) (p : Fin n → Prop)
    [DecidablePred p] (g : Fin n → M) :
    ∏ r ∈ Finset.univ.filter p, g r =
      (((List.finRange n).filter fun r => decide (p r)).map g).prod := by
  have key : ∀ l : List (Fin n), ((l.filter fun r => decide (p r)).map g).prod =
      (l.map fun r => if p r then g r else 1).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => by_cases h : p a <;> simp [List.filter_cons, h, ih]
  rw [key, Finset.prod_filter, Fin.prod_univ_def]

/-- `∏_{i ∈ T_x} w_i = ∏ (selected w)`. -/
theorem prod_Tset (L : List (ZMod P.N × PRel)) (x : Fin L.length → ZMod 2) :
    ∏ i ∈ Tset x, (L.map Prod.fst).getD i 1 = ((selL L x).map Prod.fst).prod := by
  classical
  unfold Tset selL
  rw [Finset.prod_map]
  have : ∀ r : Fin L.length, (L.map Prod.fst).getD ((Fin.valEmbedding : Fin L.length ↪ ℕ) r) 1 =
      (L[r]).1 := by
    intro r
    simp [Fin.valEmbedding, List.getD_eq_getElem?_getD]
  simp only [this]
  rw [prod_filter_finRange L.length (fun r => x r = 1) (fun r => (L[r]).1), List.map_map]
  rfl

end FinishY

end IntegerFactorization


namespace IntegerFactorization
open Real Phase Finset Polynomial

section FinishY2

variable {P : Params}

theorem sqrtPoly_spec {σ : Setup P} {ι : Side} {Γ β : ℤ[X]} (h : sqrtPoly σ ι Γ = some β) :
    σ.C.ftil (σ.X.vec ι) ∣ β ^ 2 - Γ := by
  classical
  unfold sqrtPoly at h
  split_ifs at h with hex
  · obtain rfl := Option.some.inj h
    exact hex.choose_spec.2

/-- The fixed-choice `canonicalFinisher` (`kernel3`, `sqrtPoly`) is admissible: a canonical
admissible finisher (the paper's own is `paperFinisher`, Sec6/Finisher.lean). -/
theorem canonicalFinisher_admissible (P : Params) : Admissible (canonicalFinisher P) where
  kernel_sound := by intro σ R V xs hxs; exact Phase.kernel3_spec hxs
  kernel_complete := by
    intro σ R V hex
    exact Option.isSome_iff_exists.2 ⟨hex.choose, by
      show kernel3 σ V = some hex.choose
      unfold kernel3; rw [dif_pos hex]⟩
  sqrt_sound := by intro σ ι _ ab _ β hβ; exact sqrtPoly_spec hβ
  sqrt_complete := by
    intro σ ι _ ab _ hex
    exact Option.isSome_iff_exists.2 ⟨hex.choose, by
      show sqrtPoly σ ι (Γof σ ι ab) = some hex.choose
      unfold sqrtPoly; rw [dif_pos hex]⟩

theorem candOf_spec {fin : Finisher P} (hadm : Admissible fin) {σ : Setup P}
    {L : List (ZMod P.N × PRel)}
    {xs : Fin 3 → Fin L.length → ZMod 2} {lam : Fin 3 → ZMod 2} {T : Finset ℕ} {Y : ZMod P.N}
    (hS : ∀ ι, σ.SqrtHyp ι) (hpr : ∀ ι, ∀ w ∈ pairs (rsOf L (xvec xs lam)) ι, PairOK P.N w)
    (h : candOf fin σ L xs lam = some (T, Y)) :
    ∃ β : Side → ℤ[X],
      (∀ ι, σ.C.ftil (σ.X.vec ι) ∣ (β ι) ^ 2 - Γpoly σ ι (rsOf L (xvec xs lam))) ∧
      T = Tset (xvec xs lam) ∧ Y = Yval σ (rsOf L (xvec xs lam)) β := by
  classical
  unfold candOf at h
  split at h
  · rename_i β₁ β₂ h1 h2
    obtain ⟨hT, hY⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨fun ι => match ι with | .one => β₁ | .two => β₂, ?_, hT.symm, hY.symm⟩
    intro ι
    cases ι
    · rw [Γpoly_eq]; exact hadm.sqrt_sound σ .one (hS _) _ (hpr _) h1
    · rw [Γpoly_eq]; exact hadm.sqrt_sound σ .two (hS _) _ (hpr _) h2
  · cases h

/-- An accepted relation of the trial `w` satisfies the invariant `RelInv`. -/
theorem accepted_inv [NeZero P.N] (hN : 0 < P.N) (σ : Setup P)
    (hGb : (σ.C.g₀, σ.C.g₁) ∈ P.Gbox)
    (hT : ∀ q ∈ P.rootPrimes σ.C.g₀ σ.C.g₁, ∀ w ∈ P.Bq q,
      2 ^ 100 ≤ (P.tuned (((w.1 * σ.C.g₁ - w.2 * σ.C.g₀ : ℤ) : ℚ) / q) P.J).2 ∧
      10 ≤ (P.tuned (((w.1 * σ.C.g₁ - w.2 * σ.C.g₀ : ℤ) : ℚ) / q) P.J).1 ∧
      (P.tuned (((w.1 * σ.C.g₁ - w.2 * σ.C.g₀ : ℤ) : ℚ) / q) P.J).2 ≤ P.B)
    (w : ZMod P.N) (r : PRel) (hs : (trialLaw σ w).Supp (.accept r)) : RelInv σ w r := by
  obtain ⟨wt, hwt⟩ := hs
  exact inv_trialLaw hN σ hGb hT w _ hwt

/-- Signs are `±1` and the pairs of a relation are units. -/
theorem relInv_units_signs [NeZero P.N] (σ : Setup P) (hU : UnitsOK σ) {w : ZMod P.N} {r : PRel}
    (hI : RelInv σ w r) : ∀ ι, ∀ y ∈ sideList r ι, IsUnit (γv σ ι y.1) ∧ (y.2 = 1 ∨ y.2 = -1) := by
  classical
  obtain ⟨C, hP, c₁, c₂, ch₁, ch₂⟩ := σ
  subst hP
  obtain ⟨-, -, -, hts, -⟩ := hI
  have hg1 : IsUnit ((C.g₁ : ℕ) : ZMod C.P.N) := by simpa using hU.g1
  intro ι y hy
  unfold sideList at hy
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
  have hI := hts x hx
  have hcd : IsUnit ((cdS ⟨C, rfl, c₁, c₂, ch₁, ch₂⟩ ι : ℤ) : ZMod C.P.N) := by
    cases ι
    · exact hU.cd1
    · exact hU.cd2
  have hs0 : (if x.1 ∈ r.A then (1 : ℤ) else -1) = 1 ∨ (if x.1 ∈ r.A then (1 : ℤ) else -1) =
      -1 := by
    split_ifs <;> simp
  have hunit : ∀ a : ℤ × ℤ, (DescCtx.mk C c₁ c₂).NodeG a →
      IsUnit (γv ⟨C, rfl, c₁, c₂, ch₁, ch₂⟩ ι a) := fun a hz => by
    rw [γv_eq]
    exact hcd.mul (unit_u hg1 a (isUnit_of_gcd_one _ hz))
  rcases List.mem_append.1 hy with h | h
  · by_cases hι : ι = Side.one
    · rw [if_pos hι] at h
      rcases List.mem_singleton.1 h with rfl
      exact ⟨hunit _ hI.unit0, hs0⟩
    · rw [if_neg hι] at h
      exact absurd h List.not_mem_nil
  · obtain ⟨nd, hnd, rfl⟩ := List.mem_map.1 h
    refine ⟨hunit _ (hI.nodeG nd hnd), ?_⟩
    have hσ := hI.nodeσ nd hnd
    simp only
    split_ifs <;> rcases hs0 with h1 | h1 <;> rcases hσ with h2 | h2 <;> simp [h1, h2]

/-- The derivative values `f̃_ι′(c_{ι,d} m_N)` are units mod `N`. -/
theorem deriv_unit_F (σ : Setup P) (hσ : σ.GoodF) (ι : Side) :
    IsUnit (((derivative (σ.C.ftil (σ.X.vec ι))).eval (cdS σ ι * (σ.C.mN : ℤ)) : ℤ) :
      ZMod P.N) := by
  obtain ⟨C, hP, c₁, c₂, ch₁, ch₂⟩ := σ
  subst hP
  obtain ⟨hCH, -, -, -, ⟨-, hr2, hr3⟩, -⟩ := hσ
  have hcop : Nat.Coprime C.g₁ C.P.N :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_left _ _) hCH.1.2.2.2.2.2.2
  have hg1 : IsUnit ((C.g₁ : ℕ) : ZMod C.P.N) := by
    have h' : IsUnit (((C.g₁ : ℕ) : ℤ) : ZMod C.P.N) :=
      isUnit_of_gcd_one _ (by rw [Int.gcd_natCast_natCast]; exact hcop)
    simpa using h'
  cases ι
  · have := isUnit_of_gcd_one _ hr2
    push_cast at this ⊢
    exact isUnit_of_mul_isUnit_right this
  · have := isUnit_of_gcd_one _ hr3
    push_cast at this ⊢
    exact isUnit_of_mul_isUnit_right this

theorem deriv_unit (σ : Setup P) (hσ : σ.Good) (ι : Side) :
    IsUnit (((derivative (σ.C.ftil (σ.X.vec ι))).eval (cdS σ ι * (σ.C.mN : ℤ)) : ℤ) :
      ZMod P.N) :=
  deriv_unit_F σ hσ.toF ι

end FinishY2

end IntegerFactorization



namespace IntegerFactorization
open Real Phase Finset Polynomial

section ParityEven

variable {P : Params}

theorem getD_append4 {α : Type*} (A f1 f2 c1 c2 : List α) (d : α) (n : ℕ) (h : n < A.length) :
    ((((A ++ f1) ++ f2) ++ c1) ++ c2).getD n d = A.getD n d := by
  rw [List.getD_append, List.getD_append, List.getD_append, List.getD_append _ _ _ _ h]
  all_goals (simp only [List.length_append]; omega)

/-- The first `3 + π(B)` coordinates of the parity vector. -/
theorem parity_getD_pre (σ : Setup P) (r : PRel) (n : ℕ) (hn : n < 3 + (primesB (P := P)).length) :
    (parity σ r).getD n 0 =
      (([(expC r .one : ZMod 2), (expC r .two : ZMod 2), (expG r : ZMod 2)] ++
        (primesB (P := P)).map fun p => (expU r p : ZMod 2)).getD n 0) := by
  unfold parity
  exact getD_append4 _ _ _ _ _ _ _ (by simp only [List.length_append, List.length_cons,
    List.length_nil, List.length_map]; omega)

theorem sum_sel_aux {M : Type*} [AddCommMonoid M] (n : ℕ) (p : Fin n → Prop) [DecidablePred p]
    (g : Fin n → M) (l : List (Fin n)) :
    ((l.filter fun r => decide (p r)).map g).sum = (l.map fun r => if p r then g r else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [List.filter_cons, h, ih]

theorem sum_sel (L : List (ZMod P.N × PRel)) (x : Fin L.length → ZMod 2) (f : PRel → ℤ) :
    ((((rsOf L x).map f).sum : ℤ) : ZMod 2) = ∑ r, x r * ((f (L[r]).2 : ℤ) : ZMod 2) := by
  classical
  unfold rsOf
  rw [List.map_map, Int.cast_list_sum, List.map_map]
  have h1 : (((List.finRange L.length).filter fun r => decide (x r = 1)).map
      ((fun a : ℤ => (a : ZMod 2)) ∘ f ∘ fun r => (L[r]).2)).sum =
      ∑ r : Fin L.length, if x r = 1 then ((f (L[r]).2 : ℤ) : ZMod 2) else 0 := by
    simp only [Function.comp_def]
    rw [sum_sel_aux L.length (fun r => x r = 1) (fun r => ((f (L[r]).2 : ℤ) : ZMod 2)),
      Fin.sum_univ_def]
  rw [h1]
  refine Finset.sum_congr rfl fun r _ => ?_
  have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases this (x r) with h | h <;> simp [h]

theorem parity_even (σ : Setup P) (L : List (ZMod P.N × PRel))
    (xs : Fin 3 → Fin L.length → ZMod 2) (hker : ∀ s, ∑ r, xs s r • Vmat σ L r = 0)
    (lam : Fin 3 → ZMod 2) :
    2 ∣ ((rsOf L (xvec xs lam)).map fun r => expC r .one).sum ∧
    2 ∣ ((rsOf L (xvec xs lam)).map fun r => expC r .two).sum ∧
    2 ∣ ((rsOf L (xvec xs lam)).map expG).sum ∧
    ∀ p ∈ primesB (P := P), 2 ∣ ((rsOf L (xvec xs lam)).map fun r => expU r p).sum := by
  classical
  have hkx : ∀ i : Fin (Drow σ), ∑ r, xvec xs lam r * Vmat σ L r i = 0 := by
    intro i
    have hs : ∀ s, ∑ r, xs s r * Vmat σ L r i = 0 := fun s => by
      have := congrFun (hker s) i
      simpa [Finset.sum_apply] using this
    calc ∑ r, xvec xs lam r * Vmat σ L r i
        = ∑ r, ∑ s, lam s * (xs s r * Vmat σ L r i) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [xvec, Finset.sum_mul, mul_assoc]
      _ = ∑ s, lam s * ∑ r, xs s r * Vmat σ L r i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
      _ = 0 := by simp [hs]
  have key : ∀ (i : Fin (Drow σ)) (f : PRel → ℤ),
      (∀ r : Fin L.length, Vmat σ L r i = ((f (L[r]).2 : ℤ) : ZMod 2)) →
      2 ∣ ((rsOf L (xvec xs lam)).map f).sum := by
    intro i f hV
    have h0 := hkx i
    simp only [hV] at h0
    rw [← sum_sel L (xvec xs lam) f] at h0
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h0
    simpa using this
  have hD : 3 + (primesB (P := P)).length ≤ Drow σ := by unfold Drow; omega
  refine ⟨key ⟨0, by omega⟩ _ fun r => ?_, key ⟨1, by omega⟩ _ fun r => ?_,
    key ⟨2, by omega⟩ expG fun r => ?_, fun p hp => ?_⟩
  · unfold Vmat
    dsimp only
    rw [parity_getD_pre σ _ 0 (by omega)]
    simp
  · unfold Vmat
    dsimp only
    rw [parity_getD_pre σ _ 1 (by omega)]
    simp
  · unfold Vmat
    dsimp only
    rw [parity_getD_pre σ _ 2 (by omega)]
    simp
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
    refine key ⟨3 + k, by omega⟩ _ fun r => ?_
    unfold Vmat
    dsimp only
    rw [parity_getD_pre σ _ (3 + k) (by omega), List.getD_append_right _ _ _ _ (by simp)]
    simp [hk]

end ParityEven

end IntegerFactorization


namespace IntegerFactorization
open Real Phase Finset Polynomial

section FtilRoot

theorem ftil_eval_cast (C : PolyCtx) (c : C.Vec) (hd : 1 ≤ C.d) :
    (((C.ftil c).eval (C.cd c * (C.mN : ℤ)) : ℤ) : ZMod C.P.N) =
      ((C.cd c : ℤ) : ZMod C.P.N) ^ (C.d - 1) *
        ∑ i : Fin (C.d + 1), ((C.coeff c i : ℤ) : ZMod C.P.N) *
          ((C.mN : ℕ) : ZMod C.P.N) ^ (i : ℕ) := by
  unfold PolyCtx.ftil PolyCtx.cd
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, apply_ite (Polynomial.eval _),
    eval_zero, eval_mul, eval_C]
  push_cast
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.coe_castSucc, Fin.is_lt, if_true, Fin.val_last, lt_irrefl, if_false, add_zero]
  set cd : ZMod C.P.N := ((C.coeff c (Fin.last C.d) : ℤ) : ZMod C.P.N) with hcd
  set M : ZMod C.P.N := ((C.mN : ℕ) : ZMod C.P.N) with hM
  have hsum : ∑ i : Fin C.d, ((C.coeff c i.castSucc : ℤ) : ZMod C.P.N) * cd ^ (C.d - 1 - (i : ℕ)) *
      (cd * M) ^ (i : ℕ) = cd ^ (C.d - 1) * ∑ i : Fin C.d,
        ((C.coeff c i.castSucc : ℤ) : ZMod C.P.N) * M ^ (i : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : cd ^ (C.d - 1) = cd ^ (C.d - 1 - (i : ℕ)) * cd ^ (i : ℕ) := by
      rw [← pow_add]; congr 1; have := i.2; omega
    rw [this, mul_pow]; ring
  have hd' : cd ^ C.d = cd ^ (C.d - 1) * cd := by
    rw [← pow_succ]; congr 1 <;> omega
  rw [hsum, mul_pow, hd']
  ring

/-- `f̃_ι(c_{ι,d} m_N) ≡ 0 (mod N)`: `f̃(c_d X) = c_d^{d−1} f(X, 1)` and `f_{c̃}(g₀, g₁) ≡ 0
(mod N)` (Lemma 4.2(1)) with `m_N = g₀ g₁⁻¹`. -/
theorem ftil_root_zmod : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp → ∀ c ∈ C.LNBt,
    (((C.ftil c).eval (C.cd c * (C.mN : ℤ)) : ℤ) : ZMod P.N) = 0 := by
  obtain ⟨N₁, h1⟩ := lemma_4_2_1
  obtain ⟨N₂, h2⟩ := shift_basic
  refine ⟨max N₁ N₂, fun P hP hN C hCP hC c hc => ?_⟩
  subst hCP
  obtain ⟨hd2, hN0, -⟩ := h2 C.P hP (by omega)
  haveI : NeZero C.P.N := ⟨hN0⟩
  haveI : Fact (1 < C.P.N) := ⟨by have := hP.four_le_N; omega⟩
  have hdiv := (h1 C.P hP (by omega) C rfl hC c hc).1
  have hz : ((C.f c C.g₀ C.g₁ : ℤ) : ZMod C.P.N) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdiv
  have hcop : Nat.Coprime C.g₁ C.P.N :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_left _ _) hC.1.2.2.2.2.2.2
  have hg : IsUnit ((C.g₁ : ℕ) : ZMod C.P.N) := by
    rw [ZMod.isUnit_iff_coprime]; exact hcop
  have hm := mN_mul hg
  rw [ftil_eval_cast C c (by have h := hd2; show 1 ≤ C.P.d; omega)]
  -- `f(g₀, g₁) = g₁^d · ∑ c_i m^i`
  have hf : ((C.f c C.g₀ C.g₁ : ℤ) : ZMod C.P.N) = ((C.g₁ : ℕ) : ZMod C.P.N) ^ C.d *
      ∑ i : Fin (C.d + 1), ((C.coeff c i : ℤ) : ZMod C.P.N) *
        ((C.mN : ℕ) : ZMod C.P.N) ^ (i : ℕ) := by
    unfold PolyCtx.f
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hm, mul_pow]
    have : ((C.g₁ : ℕ) : ZMod C.P.N) ^ C.d =
        ((C.g₁ : ℕ) : ZMod C.P.N) ^ (i : ℕ) * ((C.g₁ : ℕ) : ZMod C.P.N) ^ (C.d - i) := by
      rw [← pow_add]; congr 1; have := i.2; omega
    rw [this]; ring
  rw [hf] at hz
  have hS : ∑ i : Fin (C.d + 1), ((C.coeff c i : ℤ) : ZMod C.P.N) *
      ((C.mN : ℕ) : ZMod C.P.N) ^ (i : ℕ) = 0 := by
    exact ((hg.pow _).mul_right_eq_zero).1 hz
  rw [hS, mul_zero]

end FtilRoot

end IntegerFactorization

namespace IntegerFactorization
open Real Phase Finset Polynomial

section FinishY3

variable {P : Params}

/-- The invariants of an accepted list that Step 4 uses (PDF p. 48): every `w_m` a unit, every
relation with `RelInv` (Step 3(b)–(c)'s verification and the trees' `TreeInv`) and `RelInv2` (the
trees' `TreePost`). The exact-draw accepted lists (`AccList.toInv`) and the Comp accepted records
(`AccInvC`) satisfy it. -/
def Phase.AccInv (σ : Setup P) (L : List (ZMod P.N × PRel)) : Prop :=
  ∀ x ∈ L, IsUnit x.1 ∧ RelInv σ x.1 x.2 ∧ RelInv2 σ x.2



/-- **T6.3 step (finish, `Y`)**: the returned `Y` passes the check of Step 4. -/
theorem step_6_3_finish_Y : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ (fin : Finisher P), Admissible fin →
    ∀ σ : Setup P, σ.GoodF → (∀ ι, σ.SqrtHyp ι) →
    ∀ L : List (ZMod P.N × PRel), L.length = Rtot σ → AccInv σ L →
      (∀ z ∈ L, ∀ ι, ∀ y ∈ sideList z.2 ι, PairOK P.N y.1) →
      ∀ xs : Fin 3 → Fin L.length → ZMod 2, LinearIndependent (ZMod 2) xs →
        (∀ s, ∑ r, xs s r • Vmat σ L r = 0) →
        ∀ lam ∈ lambdas, ∀ T Y, candOf fin σ L xs lam = some (T, Y) →
          IsUnit Y ∧ Y ^ 2 = ∏ i ∈ T, (L.map Prod.fst).getD i 1 := by
  obtain ⟨N₁, h1⟩ := tuned_root_facts
  obtain ⟨N₂, h2⟩ := ftil_root_zmod
  refine ⟨max N₁ N₂,
    fun P hP hN hB fin hadm σ hσ hS L hlen hacc hPL xs hli hker lam hlam T Y hcand => ?_⟩
  have hN0 : 0 < P.N := by have := hP.four_le_N; omega
  haveI : NeZero P.N := ⟨by omega⟩
  have hU := unitsOK_of_goodF hB hσ
  have hGb : (σ.C.g₀, σ.C.g₁) ∈ P.Gbox := hσ.2.1
  have hT := h1 P hP (le_trans (le_max_left _ _) hN) σ.C.g₀ σ.C.g₁ hGb
  have hroot1 := h2 P hP (le_trans (le_max_right _ _) hN) σ.C σ.hP hσ.1 σ.c₁ hσ.2.2.1
  have hroot2 := h2 P hP (le_trans (le_max_right _ _) hN) σ.C σ.hP hσ.1 σ.c₂ hσ.2.2.2.1
  obtain ⟨β, hβ, hTeq, hYeq⟩ := candOf_spec hadm hS (pairOK_rsOf hPL _) hcand
  -- every selected relation satisfies the invariant
  have hsel : ∀ z ∈ selL L (xvec xs lam), IsUnit z.1 ∧ RelInv σ z.1 z.2 := fun z hz => by
    exact ⟨(hacc z (mem_selL hz)).1, (hacc z (mem_selL hz)).2.1⟩
  have hrs : ∀ r ∈ rsOf L (xvec xs lam), ∃ z ∈ selL L (xvec xs lam), z.2 = r := by
    intro r hr
    rw [rsOf_eq_selL] at hr
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
    exact ⟨z, hz, rfl⟩
  have hsign : ∀ r ∈ rsOf L (xvec xs lam), ∀ ι, ∀ y ∈ sideList r ι, y.2 = 1 ∨ y.2 = -1 := by
    intro r hr ι y hy
    obtain ⟨z, hz, rfl⟩ := hrs r hr
    exact (relInv_units_signs σ hU (hsel z hz).2 ι y hy).2
  have hγ : ∀ r ∈ rsOf L (xvec xs lam), ∀ ι, ∀ y ∈ sideList r ι, IsUnit (γv σ ι y.1) := by
    intro r hr ι y hy
    obtain ⟨z, hz, rfl⟩ := hrs r hr
    exact (relInv_units_signs σ hU (hsel z hz).2 ι y hy).1
  obtain ⟨hE1, hE2, hEg, hEu⟩ := parity_even σ L xs hker lam
  have hrootι : ∀ ι, (((σ.C.ftil (σ.X.vec ι)).eval (cdS σ ι * (σ.C.mN : ℤ)) : ℤ) : ZMod P.N) =
      0 := by
    intro ι; cases ι
    · exact hroot1
    · exact hroot2
  have hsq := Yval_sq σ hU (rsOf L (xvec xs lam)) hsign hγ (deriv_unit_F σ hσ) hrootι hE1 hE2
    hEg hEu
    β hβ
  -- `Y² = ∏ w`
  have hRhs : ((rsOf L (xvec xs lam)).map (Rhs σ)).prod =
      ((selL L (xvec xs lam)).map Prod.fst).prod := by
    rw [rsOf_eq_selL, List.map_map]
    congr 1
    refine List.map_congr_left fun z hz => ?_
    exact (rel61_of_inv σ hU z.1 z.2 (hsel z hz).2).symm
  have hY2 : Y ^ 2 = ((selL L (xvec xs lam)).map Prod.fst).prod := by
    rw [hYeq, hsq, ← rhs_list_prod σ hU, hRhs]
  have hunitprod : IsUnit ((selL L (xvec xs lam)).map Prod.fst).prod := by
    refine List.prod_induction IsUnit (fun _ _ => IsUnit.mul) isUnit_one ?_
    intro a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    exact (hsel z hz).1
  refine ⟨?_, ?_⟩
  · exact (isUnit_pow_iff (two_ne_zero)).1 (hY2 ▸ hunitprod)
  · rw [hTeq, prod_Tset]; exact hY2

end FinishY3

end IntegerFactorization

namespace IntegerFactorization
open Real Phase Finset Polynomial

section FinishCand

variable {P : Params}

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

theorem add_ne_zero_of_ne (a b : Fin 3 → ZMod 2) (h : a ≠ b) : a + b ≠ 0 := by
  intro h0
  apply h
  funext i
  have key : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide
  exact key _ _ (congrFun h0 i)

theorem mem_lambdas_of_ne_zero (μ : Fin 3 → ZMod 2) (h : μ ≠ 0) : μ ∈ lambdas := by
  have h3 : ∀ a b c : ZMod 2, (![a, b, c] : Fin 3 → ZMod 2) ≠ 0 →
      (![a, b, c] : Fin 3 → ZMod 2) ∈ lambdas := by decide
  have hμ : μ = ![μ 0, μ 1, μ 2] := by
    funext i; fin_cases i <;> rfl
  rw [hμ] at h ⊢
  exact h3 _ _ _ h

theorem xvec_add {R : ℕ} (xs : Fin 3 → Fin R → ZMod 2) (a b : Fin 3 → ZMod 2) :
    xvec xs (a + b) = xvec xs a + xvec xs b := by
  funext r
  simp [xvec, add_mul, Finset.sum_add_distrib]

/-- The componentwise form of the kernel condition for `x = ∑_s λ_s x⁽ˢ⁾`. -/
theorem kernel_xvec (σ : Setup P) (L : List (ZMod P.N × PRel))
    (xs : Fin 3 → Fin L.length → ZMod 2) (hker : ∀ s, ∑ r, xs s r • Vmat σ L r = 0)
    (lam : Fin 3 → ZMod 2) : ∀ i : Fin (Drow σ), ∑ r, xvec xs lam r * Vmat σ L r i = 0 := by
  intro i
  have hs : ∀ s, ∑ r, xs s r * Vmat σ L r i = 0 := fun s => by
    have := congrFun (hker s) i
    simpa [Finset.sum_apply] using this
  calc ∑ r, xvec xs lam r * Vmat σ L r i
      = ∑ r, ∑ s, lam s * (xs s r * Vmat σ L r i) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [xvec, Finset.sum_mul, mul_assoc]
    _ = ∑ s, lam s * ∑ r, xs s r * Vmat σ L r i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
    _ = 0 := by simp [hs]

theorem prod_flatMap_map {α β M : Type*} [CommMonoid M] (l : List α) (f : α → List β)
    (g : β → M) : ((l.flatMap f).map g).prod = (l.map fun a => ((f a).map g).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.prod_append, ih]

/-- `∏_{m ∈ T_x} f(rel_m)` as a product over the selected positions. -/
theorem prod_rsOf {M : Type*} [CommMonoid M] (L : List (ZMod P.N × PRel))
    (x : Fin L.length → ZMod 2) (f : PRel → M) :
    ((rsOf L x).map f).prod = ∏ r ∈ univ.filter (fun r => x r = 1), f (L[r]).2 := by
  classical
  unfold rsOf
  rw [List.map_map]
  convert (prod_filter_finRange L.length (fun r => x r = 1) (fun r => f (L[r]).2)).symm
  all_goals rfl

/-- Symmetric difference of the selected sets: `∏_{S_{x+y}} g · (∏_{S_x ∩ S_y} g)² =
∏_{S_x} g · ∏_{S_y} g`. -/
theorem prod_symm_diff {R : ℕ} {K : Type*} [CommMonoid K] (g : Fin R → K)
    (x y : Fin R → ZMod 2) :
    (∏ r ∈ univ.filter (fun r => (x + y) r = 1), g r) *
        (∏ r ∈ univ.filter (fun r => x r = 1 ∧ y r = 1), g r) ^ 2 =
      (∏ r ∈ univ.filter (fun r => x r = 1), g r) * ∏ r ∈ univ.filter (fun r => y r = 1), g r := by
  classical
  simp only [Finset.prod_filter]
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases (x r) with hx | hx <;> rcases zmod2_cases (y r) with hy | hy <;>
    simp [hx, hy, h11, sq]

/-- `Γ_{m,ι} = ∏_ν γ(a_ν, b_ν)^{σ_ν} ∈ K_ι` of an accepted relation (Step 3(c)). -/
noncomputable def gamR (F : FormField) (r : PRel) (ι : Side) : F.K :=
  ((sideList r ι).map fun y => F.γK y.1.1 y.1.2 ^ y.2).prod

/-- `Γ_{T_x,ι} = ∏_{m ∈ T_x} Γ_{m,ι}`. -/
noncomputable def gamX (F : FormField) (L : List (ZMod P.N × PRel))
    (x : Fin L.length → ZMod 2) (ι : Side) : F.K :=
  ∏ r ∈ univ.filter (fun r => x r = 1), gamR F (L[r]).2 ι

theorem gamX_mul (F : FormField) (L : List (ZMod P.N × PRel)) (x y : Fin L.length → ZMod 2)
    (ι : Side) : ∃ h : F.K, gamX F L (x + y) ι * h ^ 2 = gamX F L x ι * gamX F L y ι :=
  ⟨∏ r ∈ univ.filter (fun r => x r = 1 ∧ y r = 1), gamR F (L[r]).2 ι,
    prod_symm_diff (fun r => gamR F (L[r]).2 ι) x y⟩

theorem gamX_eq_flat (F : FormField) (L : List (ZMod P.N × PRel)) (x : Fin L.length → ZMod 2)
    (ι : Side) : gamX F L x ι =
      (((rsOf L x).flatMap fun r => sideList r ι).map fun e => F.γK e.1.1 e.1.2 ^ e.2).prod := by
  unfold gamX
  rw [← prod_rsOf L x (fun r => gamR F r ι), prod_flatMap_map]
  rfl

/-- If `K` is the quotient `V / (K^×)²`, equal classes differ by a square. -/
theorem sq_of_mk_eq {K : Type} [Field K] (V : Subgroup Kˣ) (g g' : Kˣ) (hg : g ∈ V)
    (hg' : g' ∈ V)
    (h : (QuotientGroup.mk (⟨g, hg⟩ : V) : V ⧸ (sqSub Kˣ).subgroupOf V) =
      QuotientGroup.mk ⟨g', hg'⟩) :
    ∃ u : Kˣ, (g' : K) = (g : K) * (u : K) ^ 2 := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h
  obtain ⟨u, hu⟩ := h
  refine ⟨u, ?_⟩
  have hu' : u ^ 2 = g⁻¹ * g' := by simpa using hu
  have : g' = g * u ^ 2 := by rw [hu']; group
  rw [this]; simp

/-- **Pigeonhole** (`dim(E₁ × E₂) ≤ 2`): if `a ↦ Γ(a)` takes values in `E₁ × E₂ ⊆ H′₁ × H′₂`
(`|E₁||E₂| ≤ 4`) and is multiplicative up to squares, a nonzero `μ ∈ 𝔽₂³` has both `Γ(μ)`
squares. -/
theorem pigeon_sq {K₁ K₂ : Type} [Field K₁] [Field K₂]
    (V₁ : Subgroup K₁ˣ) (V₂ : Subgroup K₂ˣ)
    (E₁ : Set (V₁ ⧸ (sqSub K₁ˣ).subgroupOf V₁)) (E₂ : Set (V₂ ⧸ (sqSub K₂ˣ).subgroupOf V₂))
    (hE₁ : E₁.Finite) (hE₂ : E₂.Finite) (hcard : Nat.card E₁ * Nat.card E₂ ≤ 4)
    (G₁ : (Fin 3 → ZMod 2) → K₁) (G₂ : (Fin 3 → ZMod 2) → K₂)
    (mul₁ : ∀ a b, ∃ h : K₁, G₁ (a + b) * h ^ 2 = G₁ a * G₁ b)
    (mul₂ : ∀ a b, ∃ h : K₂, G₂ (a + b) * h ^ 2 = G₂ a * G₂ b)
    (mem₁ : ∀ a, ∃ (g : K₁ˣ) (hg : g ∈ V₁), (g : K₁) = G₁ a ∧
      (QuotientGroup.mk (⟨g, hg⟩ : V₁) : V₁ ⧸ (sqSub K₁ˣ).subgroupOf V₁) ∈ E₁)
    (mem₂ : ∀ a, ∃ (g : K₂ˣ) (hg : g ∈ V₂), (g : K₂) = G₂ a ∧
      (QuotientGroup.mk (⟨g, hg⟩ : V₂) : V₂ ⧸ (sqSub K₂ˣ).subgroupOf V₂) ∈ E₂) :
    ∃ μ : Fin 3 → ZMod 2, μ ≠ 0 ∧ (∃ y : K₁, y ^ 2 = G₁ μ) ∧ ∃ y : K₂, y ^ 2 = G₂ μ := by
  classical
  choose g₁ hg₁ hgG₁ hmem₁ using mem₁
  choose g₂ hg₂ hgG₂ hmem₂ using mem₂
  let f : (Fin 3 → ZMod 2) → (V₁ ⧸ (sqSub K₁ˣ).subgroupOf V₁) × (V₂ ⧸ (sqSub K₂ˣ).subgroupOf V₂) :=
    fun a => (QuotientGroup.mk ⟨g₁ a, hg₁ a⟩, QuotientGroup.mk ⟨g₂ a, hg₂ a⟩)
  have hcardt : (hE₁.toFinset ×ˢ hE₂.toFinset).card <
      (Finset.univ : Finset (Fin 3 → ZMod 2)).card := by
    rw [Finset.card_product, ← Nat.card_eq_card_finite_toFinset hE₁,
      ← Nat.card_eq_card_finite_toFinset hE₂]
    have h8 : (Finset.univ : Finset (Fin 3 → ZMod 2)).card = 8 := by
      simp [Finset.card_univ, Fintype.card_fun, ZMod.card]
    omega
  obtain ⟨a, -, b, -, hab, hfab⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcardt
    (f := f) (fun a _ => Finset.mem_product.2
      ⟨hE₁.mem_toFinset.2 (hmem₁ a), hE₂.mem_toFinset.2 (hmem₂ a)⟩)
  have h1 : (QuotientGroup.mk ⟨g₁ a, hg₁ a⟩ : V₁ ⧸ (sqSub K₁ˣ).subgroupOf V₁) =
      QuotientGroup.mk ⟨g₁ b, hg₁ b⟩ := congrArg Prod.fst hfab
  have h2 : (QuotientGroup.mk ⟨g₂ a, hg₂ a⟩ : V₂ ⧸ (sqSub K₂ˣ).subgroupOf V₂) =
      QuotientGroup.mk ⟨g₂ b, hg₂ b⟩ := congrArg Prod.snd hfab
  refine ⟨a + b, add_ne_zero_of_ne a b hab, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := sq_of_mk_eq V₁ _ _ (hg₁ a) (hg₁ b) h1
    obtain ⟨h, hh⟩ := mul₁ a b
    have hga : G₁ a ≠ 0 := by rw [← hgG₁ a]; exact (g₁ a).ne_zero
    have hgb0 : G₁ b ≠ 0 := by rw [← hgG₁ b]; exact (g₁ b).ne_zero
    have hgb : G₁ b = G₁ a * (u : K₁) ^ 2 := by rw [← hgG₁ b, ← hgG₁ a]; exact hu
    have hh0 : h ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, mul_zero] at hh
      exact mul_ne_zero hga hgb0 hh.symm
    rw [hgb] at hh
    have hsq : G₁ (a + b) = (G₁ a * u) ^ 2 / h ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hh0)]
      linear_combination hh
    exact ⟨G₁ a * u / h, by rw [hsq, div_pow]⟩
  · obtain ⟨u, hu⟩ := sq_of_mk_eq V₂ _ _ (hg₂ a) (hg₂ b) h2
    obtain ⟨h, hh⟩ := mul₂ a b
    have hga : G₂ a ≠ 0 := by rw [← hgG₂ a]; exact (g₂ a).ne_zero
    have hgb0 : G₂ b ≠ 0 := by rw [← hgG₂ b]; exact (g₂ b).ne_zero
    have hgb : G₂ b = G₂ a * (u : K₂) ^ 2 := by rw [← hgG₂ b, ← hgG₂ a]; exact hu
    have hh0 : h ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, mul_zero] at hh
      exact mul_ne_zero hga hgb0 hh.symm
    rw [hgb] at hh
    have hsq : G₂ (a + b) = (G₂ a * u) ^ 2 / h ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hh0)]
      linear_combination hh
    exact ⟨G₂ a * u / h, by rw [hsq, div_pow]⟩

end FinishCand

end IntegerFactorization

namespace IntegerFactorization
open Real Phase Finset Polynomial

section FinishCand2

variable {P : Params}

theorem γK_eq (F : FormField) (a b : ℤ) :
    F.γK a b = ((F.cd * a : ℤ) : F.K) - (b : F.K) * (F.θ : F.K) := by
  unfold FormField.γK FormField.γ FormField.θA
  simp

theorem aeval_foldr (F : FormField) (t : F.K) (ents : List ((ℤ × ℤ) × ℤ)) :
    Polynomial.aeval t (ents.foldr (fun x acc =>
        (Polynomial.C (F.cd * x.1.1) - Polynomial.C x.1.2 * Polynomial.X) * acc) (1 : ℤ[X])) =
      (ents.map fun e : (ℤ × ℤ) × ℤ => ((F.cd * e.1.1 : ℤ) : F.K) - (e.1.2 : F.K) * t).prod := by
  induction ents with
  | nil => simp
  | cons e es ih =>
    rw [List.foldr_cons, map_mul, ih]
    simp [List.map_cons, List.prod_cons]

/-- A polynomial vanishing at `θ ∈ K` is `0` in `A = ℤ[θ]`. -/
theorem ψ_eq_zero_of_aeval (F : FormField) (q : ℤ[X])
    (h : Polynomial.aeval (F.θ : F.K) q = 0) : F.ψ q = 0 := by
  have h1 : ((F.ψ q : monoOrder F.θ) : NumberField.RingOfIntegers F.K) = aeval F.θ q :=
    (Polynomial.aeval_algHom_apply (monoOrder F.θ).val F.θA q).symm
  have h3 := Polynomial.aeval_algebraMap_apply F.K F.θ q
  have h2 : (aeval F.θ q : NumberField.RingOfIntegers F.K) = 0 := by
    apply (IsFractionRing.injective (NumberField.RingOfIntegers F.K) F.K)
    rw [map_zero]
    exact h3.symm.trans h
  exact Subtype.ext (h1.trans h2)

/-- Splitting off the squares: for `γ_e ≠ 0` and signs `±1`,
`∏ γ_e = (∏ γ_e^{σ_e}) (∏_{σ_e = −1} γ_e)²`. -/
theorem prod_sq_split {K : Type*} [Field K] (ents : List ((ℤ × ℤ) × ℤ))
    (γ : (ℤ × ℤ) × ℤ → K) (hne : ∀ e ∈ ents, γ e ≠ 0) (hs : ∀ e ∈ ents, e.2 = 1 ∨ e.2 = -1) :
    (ents.map γ).prod = (ents.map fun e => γ e ^ e.2).prod *
      ((ents.filter fun e => e.2 = -1).map γ).prod ^ 2 := by
  induction ents with
  | nil => simp
  | cons e es ih =>
    have ih' := ih (fun e he => hne e (List.mem_cons_of_mem _ he))
      (fun e he => hs e (List.mem_cons_of_mem _ he))
    have hne' := hne e List.mem_cons_self
    rcases hs e List.mem_cons_self with h | h
    · have hf : (e :: es).filter (fun e : (ℤ × ℤ) × ℤ => decide (e.2 = -1)) =
          es.filter (fun e : (ℤ × ℤ) × ℤ => decide (e.2 = -1)) := by
        simp [List.filter_cons, h]
      rw [hf]
      simp only [List.map_cons, List.prod_cons, h, zpow_one]
      rw [ih']; ring
    · have hf : (e :: es).filter (fun e : (ℤ × ℤ) × ℤ => decide (e.2 = -1)) =
          e :: es.filter (fun e : (ℤ × ℤ) × ℤ => decide (e.2 = -1)) := by
        simp [List.filter_cons, h]
      rw [hf]
      simp only [List.map_cons, List.prod_cons, h, zpow_neg, zpow_one]
      rw [ih']
      field_simp

theorem natDegree_lt_of_degree_lt' {β : ℤ[X]} {d : ℕ} (hd : 0 < d) (h : β.degree < d) :
    β.natDegree < d := by
  by_cases hb : β = 0
  · subst hb; simpa using hd
  · exact (Polynomial.natDegree_lt_iff_degree_lt hb).2 h

/-- **Lemma 5.2, integrality (algebraic part)**: if `Γ_{T_x,ι} ∈ (K_ι^×)²` (with signs `±1`),
then a reduced square root `β` of `Γ̃` modulo `f̃` exists. Feeds `Admissible.sqrt_complete`. -/
theorem exists_sqrt_of_sq (σ : Setup P) (ι : Side) (F : FormField) (hF : F.Hyp)
    (hM : Matches σ.C (σ.X.vec ι) F) (rs : List PRel)
    (hsign : ∀ r ∈ rs, ∀ y ∈ sideList r ι, y.2 = 1 ∨ y.2 = -1)
    (y₀ : F.K) (hy₀ : y₀ ^ 2 =
      (((rs.flatMap fun r => sideList r ι).map fun e => F.γK e.1.1 e.1.2 ^ e.2).prod)) :
    ∃ β : ℤ[X], β.natDegree < P.d ∧ σ.C.ftil (σ.X.vec ι) ∣ β ^ 2 - Γpoly σ ι rs := by
  classical
  set ents : List ((ℤ × ℤ) × ℤ) := rs.flatMap fun r => sideList r ι with hents
  have hs : ∀ e ∈ ents, e.2 = 1 ∨ e.2 = -1 := by
    intro e he
    obtain ⟨r, hr, he⟩ := List.mem_flatMap.1 he
    exact hsign r hr e he
  obtain ⟨D, hD⟩ : ∃ D : F.K, D =
      ((aeval F.θ (derivative F.ftil) : NumberField.RingOfIntegers F.K) : F.K) := ⟨_, rfl⟩
  have key : ∃ y : F.K, y ^ 2 = D ^ 2 * (ents.map fun e => F.γK e.1.1 e.1.2).prod := by
    by_cases h0 : ∃ e ∈ ents, F.γK e.1.1 e.1.2 = 0
    · refine ⟨0, ?_⟩
      obtain ⟨e, he, he0⟩ := h0
      have : (ents.map fun e => F.γK e.1.1 e.1.2).prod = 0 :=
        List.prod_eq_zero (List.mem_map.2 ⟨e, he, he0⟩)
      rw [this, mul_zero]; simp
    · push_neg at h0
      have hsplit := prod_sq_split ents (fun e => F.γK e.1.1 e.1.2) h0 hs
      refine ⟨D * y₀ * ((ents.filter fun e => e.2 = -1).map fun e => F.γK e.1.1 e.1.2).prod, ?_⟩
      linear_combination
        (D * ((ents.filter fun e => e.2 = -1).map fun e => F.γK e.1.1 e.1.2).prod) ^ 2 * hy₀ -
          D ^ 2 * hsplit
  obtain ⟨y, hy⟩ := key
  have hprod : ∏ ν : Fin ents.length, F.γK (ents.get ν).1.1 (ents.get ν).1.2 =
      (ents.map fun e => F.γK e.1.1 e.1.2).prod := by
    rw [← Fin.prod_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  obtain ⟨g, hg⟩ := F.exists_mem_of_sq hF (fun ν : Fin ents.length => (ents.get ν).1) y
    (by simpa only [hprod, hD] using hy)
  obtain ⟨β, hβdeg, hβ⟩ := F.exists_reduced hF g
  have hβy : Polynomial.aeval (F.θ : F.K) β = y := by
    calc Polynomial.aeval (F.θ : F.K) β
        = ((aeval F.θ β : NumberField.RingOfIntegers F.K) : F.K) :=
          Polynomial.aeval_algebraMap_apply F.K F.θ β
      _ = (((g : NumberField.RingOfIntegers F.K)) : F.K) := by rw [hβ]
      _ = y := hg
  have hDθ : Polynomial.aeval (F.θ : F.K) (derivative F.ftil) = D := by
    rw [hD]; exact Polynomial.aeval_algebraMap_apply F.K F.θ (derivative F.ftil)
  have hdP : F.d = P.d := by
    rw [hM.1]; exact congrArg Params.d σ.hP
  have hd3 : 3 ≤ F.d := hF.2.2.2.1
  have hnat : β.natDegree < P.d := by
    rw [← hdP]
    exact natDegree_lt_of_degree_lt' (by omega) hβdeg
  have hdvd : F.ftil ∣ β ^ 2 - ((derivative F.ftil) ^ 2 * ents.foldr (fun x acc =>
      (Polynomial.C (F.cd * x.1.1) - Polynomial.C x.1.2 * Polynomial.X) * acc) 1) := by
    apply F.ftil_dvd_of_ψ hF
    apply ψ_eq_zero_of_aeval
    have hmap : (ents.map fun e : (ℤ × ℤ) × ℤ =>
        ((F.cd * e.1.1 : ℤ) : F.K) - (e.1.2 : F.K) * (F.θ : F.K)) =
        ents.map fun e => F.γK e.1.1 e.1.2 :=
      List.map_congr_left fun e _ => (γK_eq F _ _).symm
    rw [map_sub, map_pow, map_mul, map_pow, aeval_foldr, hmap, hβy, hDθ, hy, sub_self]
  have hft : σ.C.ftil (σ.X.vec ι) = F.ftil := hM.ftil_eq.symm
  have hcd : cdS σ ι = F.cd := hM.cd_eq.symm
  have hex : ∃ β : ℤ[X], β.natDegree < P.d ∧
      σ.C.ftil (σ.X.vec ι) ∣ β ^ 2 - Γpoly σ ι rs := by
    refine ⟨β, hnat, ?_⟩
    unfold Γpoly
    rw [hft, hcd]
    exact hdvd
  exact hex

theorem Phase.Matches.fab_eq {C : PolyCtx} {c : C.Vec} {F : FormField} (h : Matches C c F)
    (a b : ℤ) : F.fab a b = C.f c a b := by
  obtain ⟨hd, hc, -⟩ := h
  unfold FormField.fab PolyCtx.f
  rw [hd, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc i]

theorem lvF_eq_lv (σ : Setup P) (ι : Side) (F : FormField) (hM : Matches σ.C (σ.X.vec ι) F)
    {p : ℕ} (hp : p.Prime) (t : ℕ) (w : ℤ × ℤ) :
    F.lvF p t w.1 w.2 = σ.X.lv ι p (t : ℤ) w := by
  classical
  have hfab : F.fab w.1 w.2 = σ.X.fs ι w := hM.fab_eq w.1 w.2
  have hcd : F.cd = σ.X.cds ι := hM.cd_eq
  unfold FormField.lvF DescCtx.lv
  rw [hfab, hcd]
  simp only [Int.cast_natCast]
  split_ifs with h
  · unfold padicValInt
    exact (Nat.factorization_def _ hp).symm
  · rfl

theorem lval_eq_lv (σ : Setup P) (ι : Side) (p t : ℕ) (w : ℤ × ℤ) :
    lval σ ι (p, t) w = σ.X.lv ι p (t : ℤ) w := by
  classical
  unfold lval DescCtx.lv
  simp only [Int.cast_natCast]
  rfl

theorem sum_flatMap_map' {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem even_list_sum (l : List ℕ) (h : ∀ x ∈ l, Even x) : Even l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Each accepted relation is balanced at every prime `p > B` (`TreePost`). -/
theorem relation_even [NeZero P.N] (σ : Setup P) {r : PRel} (h : RelInv2 σ r) (ι : Side)
    (p : ℕ) (t : ℤ) (hp : p.Prime) (hpB : P.B < p) (hpc : ¬ (p : ℤ) ∣ σ.X.cds ι) :
    Even (((sideList r ι).map fun y => σ.X.lv ι p t y.1).sum) := by
  obtain ⟨C, hP, c₁, c₂, ch₁, ch₂⟩ := σ
  subst hP
  obtain ⟨A, B, trees⟩ := r
  unfold sideList
  dsimp only
  rw [sum_flatMap_map']
  refine even_list_sum _ fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  have hbal := (h x hx).2.2 ι p t hp hpB hpc
  have : Even ((if ι = .one then (DescCtx.mk C c₁ c₂).lv ι p t x.2.a0 else 0) +
      (x.2.nodes.map fun nd => (DescCtx.mk C c₁ c₂).lv ι p t nd.a).sum) :=
    Nat.even_iff.2 hbal
  by_cases hι : ι = .one
  · simp only [hι, if_true] at this
    simp only [hι, if_true, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, List.map_map, Function.comp_def]
    exact this
  · simp only [hι, if_false, zero_add] at this
    simp only [hι, if_false, List.map_append, List.sum_append, List.map_nil, List.sum_nil,
      zero_add, List.map_map, Function.comp_def]
    exact this

/-- Entries of accepted relations: `gcd(a, b) = 1`, `f_ι(a, b) > 0`. -/
theorem sideList_ok [NeZero P.N] (σ : Setup P) {r : PRel} (h : RelInv2 σ r) (ι : Side) :
    ∀ y ∈ sideList r ι, Int.gcd y.1.1 y.1.2 = 1 ∧ 0 < σ.X.fs ι y.1 := by
  intro y hy
  unfold sideList at hy
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
  obtain ⟨h1, h2, -⟩ := h x hx
  rcases List.mem_append.1 hy with hy | hy
  · by_cases hι : ι = Side.one
    · rw [if_pos hι] at hy
      rcases List.mem_singleton.1 hy with rfl
      subst hι
      exact ⟨h1.cop, h1.pos⟩
    · rw [if_neg hι] at hy
      exact absurd hy List.not_mem_nil
  · obtain ⟨nd, hnd, rfl⟩ := List.mem_map.1 hy
    exact ⟨(h2 nd hnd).cop, (h2 nd hnd).pos ι⟩

theorem sideList_sign (r : PRel) (ι : Side) (hs : ∀ y ∈ sideList r ι, y.2 = 1 ∨ y.2 = -1) :
    ∀ y ∈ sideList r ι, y.2 = 1 ∨ y.2 = -1 := hs

theorem getD_append_k {α : Type*} (A f : List α) (d : α) (k n : ℕ) (hn : n = A.length + k) :
    (A ++ f).getD n d = f.getD k d := by
  subst hn
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- The parity coordinate of a factor-base prime. -/
theorem parity_fb (σ : Setup P) (ι : Side) (k : ℕ) (hk : k < (factorBase σ ι).length) :
    ∃ n : ℕ, n < Drow σ ∧ ∀ r : PRel, (parity σ r).getD n 0 =
      (((sideList r ι).map fun y => (lval σ ι ((factorBase σ ι)[k]) y.1 : ZMod 2)).sum) := by
  cases ι with
  | one =>
    refine ⟨3 + (primesB (P := P)).length + k, ?_, fun r => ?_⟩
    · unfold Drow; omega
    · unfold parity
      rw [List.getD_append, List.getD_append, List.getD_append, getD_append_k (k := k)]
      · simp [List.getD_eq_getElem?_getD, hk]
      all_goals (simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_ofFn]; try omega)
  | two =>
    refine ⟨3 + (primesB (P := P)).length + (factorBase σ .one).length + k, ?_, fun r => ?_⟩
    · unfold Drow; omega
    · unfold parity
      rw [List.getD_append, List.getD_append, getD_append_k (k := k)]
      · simp [List.getD_eq_getElem?_getD, hk]
      all_goals (simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_ofFn]; try omega)

theorem accepted_inv2 [NeZero P.N] (σ : Setup P) (hP : P.Spec) (hL : LargeN P.N)
    (hT : ∀ j q : ℕ, j < P.J → P.InBucket j q → ∀ ab ∈ P.Bq q,
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d / q) (min (j + 2) P.J) 0.96 ∧
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d) (min (j + 2) P.J) 0.96)
    (hTr : ∀ q : ℕ, P.Q0 < 2 * q → q ≤ P.Q0 → ∀ ab ∈ P.Bq q,
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d) 2 0.46)
    (w : ZMod P.N) (r : PRel) (hs : (trialLaw σ w).Supp (.accept r)) : RelInv2 σ r := by
  obtain ⟨wt, hwt⟩ := hs
  exact inv_trialLaw2 σ hP hL hT hTr w _ hwt

/-- The parity of the lengths of `Γ_{T_x,ι}` at a maximal ideal, from the descent invariants and
the factor-base coordinates of the parity vector. -/
theorem finish_VA_core (hC : ClassicalInputs) [NeZero P.N] (hP : P.Spec) (hL : LargeN P.N)
    (hT : ∀ j q : ℕ, j < P.J → P.InBucket j q → ∀ ab ∈ P.Bq q,
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d / q) (min (j + 2) P.J) 0.96 ∧
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d) (min (j + 2) P.J) 0.96)
    (hTr : ∀ q : ℕ, P.Q0 < 2 * q → q ≤ P.Q0 → ∀ ab ∈ P.Bq q,
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d) 2 0.46)
    (σ : Setup P) (L : List (ZMod P.N × PRel))
    (hsel : ∀ z ∈ L, RelInv2 σ z.2 ∧ ∀ ι, ∀ y ∈ sideList z.2 ι, y.2 = 1 ∨ y.2 = -1)
    (ι : Side) (F : FormField) (hF : F.Hyp) (hM : Matches σ.C (σ.X.vec ι) F)
    (x : Fin L.length → ZMod 2) (hx : ∀ i : Fin (Drow σ), ∑ r, x r * Vmat σ L r i = 0) :
    ∃ (g : F.Kˣ), g ∈ F.VA' hF ∧ (g : F.K) = gamX F L x ι := by
  classical
  set ents : List ((ℤ × ℤ) × ℤ) := (rsOf L x).flatMap fun r => sideList r ι with hents
  -- every relation in `T_x` comes from `L`
  have hrs : ∀ r ∈ rsOf L x, ∃ z ∈ L, z.2 = r := by
    intro r hr
    rw [rsOf_eq_selL] at hr
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
    exact ⟨z, mem_selL hz, rfl⟩
  have hent : ∀ e ∈ ents, ∃ z ∈ L, e ∈ sideList z.2 ι := by
    intro e he
    obtain ⟨r, hr, he⟩ := List.mem_flatMap.1 he
    obtain ⟨z, hz, rfl⟩ := hrs r hr
    exact ⟨z, hz, he⟩
  have hcop : ∀ e ∈ ents, Int.gcd e.1.1 e.1.2 = 1 := fun e he => by
    obtain ⟨z, hz, hez⟩ := hent e he
    exact (sideList_ok σ (hsel z hz).1 ι e hez).1
  have hfs : ∀ e ∈ ents, 0 < σ.X.fs ι e.1 := fun e he => by
    obtain ⟨z, hz, hez⟩ := hent e he
    exact (sideList_ok σ (hsel z hz).1 ι e hez).2
  have hpos : ∀ e ∈ ents, 0 < F.fab e.1.1 e.1.2 := fun e he => by
    rw [hM.fab_eq]; exact hfs e he
  have hsg : ∀ e ∈ ents, e.2 = 1 ∨ e.2 = -1 := fun e he => by
    obtain ⟨z, hz, hez⟩ := hent e he
    exact (hsel z hz).2 ι e hez
  -- the product is nonzero
  have hgx : gamX F L x ι = (ents.map fun e => F.γK e.1.1 e.1.2 ^ e.2).prod :=
    gamX_eq_flat F L x ι
  have hne : gamX F L x ι ≠ 0 := by
    rw [hgx]
    apply List.prod_ne_zero
    intro h0
    obtain ⟨e, he, h0'⟩ := List.mem_map.1 h0
    exact zpow_ne_zero _ (F.γK_ne_zero hF _ _ (hpos e he).ne') h0'
  refine ⟨Units.mk0 _ hne, ?_, rfl⟩
  -- membership in `V′_A`
  have hmem : ∀ (𝔭 : Ideal (monoOrder F.θ)) (h𝔭 : 𝔭.IsMaximal),
      (∀ p : ℕ, p.Prime → (p : monoOrder F.θ) ∈ 𝔭 → ¬ p ∣ F.cd.toNat) →
        Even (lenK F.θ 𝔭 h𝔭.isPrime (gamX F L x ι)) := by
    intro 𝔭 h𝔭 hc
    obtain ⟨p, hp, hpm⟩ := exists_prime_mem F.θ 𝔭 h𝔭
    have hcd1 : 1 ≤ F.cd := hF.2.2.2.2.1
    have hpc : ¬ (p : ℤ) ∣ F.cd := by
      intro hd
      apply hc p hp hpm
      have : (p : ℤ) ∣ (F.cd.toNat : ℤ) := by rwa [Int.toNat_of_nonneg (by omega)]
      exact_mod_cast this
    rw [hgx]
    rcases F.lenK_parity hC hF hp hpc 𝔭 h𝔭 hpm ents hcop hpos hsg with hev | ⟨t, htp, htroot, hev⟩
    · exact hev
    · have hsum : Even ((ents.map fun e => F.lvF p t e.1.1 e.1.2).sum) := by
        -- `lvF = lv`
        have hlv : (ents.map fun e => F.lvF p t e.1.1 e.1.2) =
            ents.map fun e => σ.X.lv ι p (t : ℤ) e.1 :=
          List.map_congr_left fun e _ => lvF_eq_lv σ ι F hM hp t e.1
        rw [hlv, hents, sum_flatMap_map']
        by_cases hpB : P.B < p
        · refine even_list_sum _ fun z hz => ?_
          obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hz
          obtain ⟨z', hz', rfl⟩ := hrs r hr
          have hcdι : σ.X.cds ι = F.cd := hM.cd_eq.symm
          have hpc' : ¬ (p : ℤ) ∣ σ.X.cds ι := by rw [hcdι]; exact hpc
          exact relation_even σ (hsel z' hz').1 ι p (t : ℤ) hp hpB hpc'
        · -- a factor-base prime: the parity coordinate
          have hpB' : p ≤ P.B := not_lt.1 hpB
          have hftil : (p : ℤ) ∣ (σ.C.ftil (σ.X.vec ι)).eval (t : ℤ) := by
            rw [← hM.ftil_eq]; exact htroot
          have hmemfb : (p, t) ∈ factorBase σ ι := by
            unfold factorBase
            rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
              Finset.mem_range]
            have hcdι : cdS σ ι = F.cd := hM.cd_eq.symm
            refine ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, hp, ?_, htp, hftil⟩
            rw [hcdι]; exact hpc
          obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.1 hmemfb
          obtain ⟨n, hn, hcoord⟩ := parity_fb σ ι k hk
          have h0 := hx ⟨n, hn⟩
          have hV : ∀ r : Fin L.length, Vmat σ L r ⟨n, hn⟩ =
              (((sideList (L[r]).2 ι).map fun y => (lval σ ι (p, t) y.1 : ZMod 2)).sum) := by
            intro r
            show (parity σ (L[r]).2).getD n 0 = _
            rw [hcoord, hkeq]
          simp only [hV] at h0
          set f : PRel → ℤ := fun r' =>
            (((sideList r' ι).map fun y => lval σ ι (p, t) y.1).sum : ℕ) with hf
          have hfc : ∀ r', ((f r' : ℤ) : ZMod 2) =
              ((sideList r' ι).map fun y => (lval σ ι (p, t) y.1 : ZMod 2)).sum := by
            intro r'
            simp only [hf, Int.cast_natCast]
            push_cast
            try simp [List.map_map, Function.comp_def]
          have h1 := sum_sel L x f
          simp only [hfc] at h1
          rw [h0] at h1
          have h2 : ((((rsOf L x).map f).sum : ℤ) : ZMod 2) = 0 := h1
          have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h2
          have h4 : Even ((((rsOf L x).map fun r' =>
              ((sideList r' ι).map fun y => lval σ ι (p, t) y.1).sum)).sum) := by
            have : (2 : ℤ) ∣ ((((rsOf L x).map fun r' =>
              ((sideList r' ι).map fun y => lval σ ι (p, t) y.1).sum)).sum : ℕ) := by
              have e : ((rsOf L x).map f).sum = (((rsOf L x).map fun r' =>
                ((sideList r' ι).map fun y => lval σ ι (p, t) y.1).sum).sum : ℕ) := by
                simp only [hf, Nat.cast_list_sum, List.map_map, Function.comp_def]
              rw [← e]; exact_mod_cast h3
            exact even_iff_two_dvd.2 (by exact_mod_cast this)
          have hlvl : ∀ r' : PRel, ((sideList r' ι).map fun y => σ.X.lv ι p (t : ℤ) y.1) =
              ((sideList r' ι).map fun y => lval σ ι (p, t) y.1) := fun r' =>
            List.map_congr_left fun y _ => (lval_eq_lv σ ι p t y.1).symm
          simp only [hlvl]
          exact h4
      have hev' : Even (((ents.map fun e => F.lvF p t e.1.1 e.1.2).sum : ℕ) : ℤ) := by
        exact_mod_cast hsum
      have := hev.add hev'
      simpa using this
  show (Units.mk0 _ hne : F.Kˣ) ∈ VA F.θ hF.1 F.cd.toNat
  exact hmem

/-- **T6.3 step (length bookkeeping, Lemma 5.1(1))**, part 1 (PDF p. 48). For a good
setup, accepted relations and a `0/1` vector `x` in the kernel of the parity matrix, the product
`Γ_{T_x,ι} = ∏_{m ∈ T_x} ∏_ν γ_ι(a_ν, b_ν)^{σ_ν}` of side `ι` is a unit of the form field `F`
matched by `c̃⁽ι⁾` and lies in the enlarged group `V′_A`: the lengths at primes of degree `> 1`
vanish and the lengths at the factor-base primes `p ≤ B` are even by the parity coordinates
(Lemma 5.1(1)); at primes `p > B`, `p ∤ c_d`, each spawned child cancels the odd valuation of its
parent (`TreePost`, `Sec6/TreeBal.lean`); the primes dividing `c_d` are excluded from `V′_A`. -/
theorem step_6_3_finish_VA (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ σ : Setup P, σ.GoodF → ∀ L : List (ZMod P.N × PRel), AccInv σ L →
      ∀ (ι : Side) (F : FormField) (hF : F.Hyp), Matches σ.C (σ.X.vec ι) F →
        ∀ x : Fin L.length → ZMod 2, (∀ i : Fin (Drow σ), ∑ r, x r * Vmat σ L r i = 0) →
          ∃ (g : F.Kˣ), g ∈ F.VA' hF ∧ (g : F.K) = gamX F L x ι := by
  classical
  obtain ⟨N₁, h1⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN hP
    subst hPN
    exact hL)
  obtain ⟨N₂, h2⟩ := lemma_2_8_4
  obtain ⟨N₃, h3⟩ := tuned_root_facts
  refine ⟨max (max N₁ N₂) N₃, fun P hP hN hB σ hσ L hacc ι F hF hM x hx => ?_⟩
  have hL : LargeN P.N := h1 P hP (by omega)
  obtain ⟨-, halg, hroot, -⟩ := h2 P hP (by omega)
  have hN0 : 0 < P.N := by have := hP.four_le_N; omega
  haveI : NeZero P.N := ⟨by omega⟩
  have hU := unitsOK_of_goodF hB hσ
  have hGb : (σ.C.g₀, σ.C.g₁) ∈ P.Gbox := hσ.2.1
  have hT3 := h3 P hP (by omega) σ.C.g₀ σ.C.g₁ hGb
  have hsel : ∀ z ∈ L, RelInv2 σ z.2 ∧
      ∀ ι, ∀ y ∈ sideList z.2 ι, y.2 = 1 ∨ y.2 = -1 := by
    intro z hz
    refine ⟨(hacc z hz).2.2, fun ι y hy => ?_⟩
    exact (relInv_units_signs σ hU (hacc z hz).2.1 ι y hy).2
  exact finish_VA_core hC hP hL halg hroot σ L hsel ι F hF hM x hx

theorem parity_ch (σ : Setup P) (ι : Side) (j : Fin (Lch P)) :
    ∃ n : ℕ, n < Drow σ ∧ ∀ r : PRel, (parity σ r).getD n 0 =
      (if charProd σ r ι (chars σ ι j) = -1 then (1 : ZMod 2) else 0) := by
  cases ι with
  | one =>
    refine ⟨3 + (primesB (P := P)).length + (factorBase σ .one).length +
      (factorBase σ .two).length + j, ?_, fun r => ?_⟩
    · unfold Drow; have := j.2; omega
    · unfold parity
      rw [List.getD_append, getD_append_k (k := j)]
      · simp [List.getD_eq_getElem?_getD, chars]
        try congr
      all_goals (simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_ofFn]; try (have := j.2; omega))
  | two =>
    refine ⟨3 + (primesB (P := P)).length + (factorBase σ .one).length +
      (factorBase σ .two).length + Lch P + j, ?_, fun r => ?_⟩
    · unfold Drow; have := j.2; omega
    · unfold parity
      rw [getD_append_k (k := j)]
      · simp [List.getD_eq_getElem?_getD, chars]
        try congr
      all_goals (simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_ofFn]; try (have := j.2; omega))

theorem prod_fin_get {α M : Type*} [CommMonoid M] (l : List α) (f : α → M) :
    ∏ ν : Fin l.length, f (l.get ν) = (l.map f).prod := by
  rw [← Fin.prod_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

theorem prod_tri (l : List ℤ) (h : ∀ x ∈ l, x = 0 ∨ x = 1 ∨ x = -1) :
    l.prod = 0 ∨ l.prod = 1 ∨ l.prod = -1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons]
    rcases h a List.mem_cons_self with ha | ha | ha <;> rcases ih' with hb | hb | hb <;>
      simp [ha, hb]

theorem prod_pm (l : List ℤ) (h : ∀ x ∈ l, x = 1 ∨ x = -1) :
    l.prod = (-1) ^ (l.map fun x => if x = -1 then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons, ih', List.map_cons, List.sum_cons]
    rcases h a List.mem_cons_self with ha | ha
    · simp [ha]
    · simp only [ha, if_true, neg_mul, one_mul]
      rw [add_comm, pow_succ]
      ring

theorem prod_zero_of_mem {l : List ℤ} (h : (0 : ℤ) ∈ l) : l.prod = 0 := List.prod_eq_zero h

/-- `IchV` is `I_ch` of the form field. -/
theorem IchV_sub (C : PolyCtx) (c : C.Vec) (F : FormField) (hF : F.Hyp) (hM : Matches C c F) :
    IchV C c ⊆ F.Ich C.P.N C.P.xch := by
  classical
  intro ls hls
  have hdisc : discTilde F.θ = (C.ftil c).discr := by
    unfold discTilde
    rw [hF.2.2.2.2.2, hM.ftil_eq]
  unfold IchV at hls
  unfold FormField.Ich
  rw [Finset.mem_filter] at hls ⊢
  refine ⟨hls.1, hls.2.1, hls.2.2.1, ?_, ?_⟩
  · rw [hdisc]; exact hls.2.2.2.1
  · rw [hM.ftil_eq]; exact hls.2.2.2.2

theorem ents_mem (L : List (ZMod P.N × PRel)) (x : Fin L.length → ZMod 2) (ι : Side) :
    ∀ e ∈ (rsOf L x).flatMap (fun r => sideList r ι), ∃ z ∈ L, e ∈ sideList z.2 ι := by
  intro e he
  obtain ⟨r, hr, he⟩ := List.mem_flatMap.1 he
  rw [rsOf_eq_selL] at hr
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
  exact ⟨z, mem_selL hz, he⟩

/-- The character condition: the class of `Γ_{T_x,ι}` lies in the joint kernel. -/
theorem finish_char_core (hC : ClassicalInputs) [NeZero P.N] (σ : Setup P) (hσ : σ.GoodF)
    (hxch : P.Q0 < P.xch / 2 ∧ 2 * (P.M : ℤ) < ((P.xch / 2 : ℕ) : ℤ))
    (L : List (ZMod P.N × PRel))
    (hsel : ∀ z ∈ L, RelInv2 σ z.2 ∧ ∀ ι, ∀ y ∈ sideList z.2 ι, y.2 = 1 ∨ y.2 = -1)
    (hsm : ∀ z ∈ L, ∀ ι, ∀ y ∈ sideList z.2 ι,
      ∀ p ∈ (σ.X.fs ι y.1).natAbs.primeFactors, p ≤ P.Q0)
    (ι : Side) (F : FormField) (hF : F.Hyp) (hM : Matches σ.C (σ.X.vec ι) F)
    (hcd2 : F.cd ≤ 2 * (P.M : ℤ))
    (x : Fin L.length → ZMod 2) (hx : ∀ i : Fin (Drow σ), ∑ r, x r * Vmat σ L r i = 0)
    (g : F.Kˣ) (hg : g ∈ F.VA' hF) (hgx : (g : F.K) = gamX F L x ι) :
    (QuotientGroup.mk (⟨g, hg⟩ : F.VA' hF) : modSquares (F.VA' hF)) ∈
      F.jointKernel hF (chars σ ι) := by
  classical
  show ∀ x' : F.VA' hF, (QuotientGroup.mk x' : modSquares (F.VA' hF)) = QuotientGroup.mk ⟨g, hg⟩ →
    ∀ j, F.charVal (chars σ ι j).1 (chars σ ι j).2 ((x' : F.Kˣ) : F.K) = 1
  intro x' hx' j
  -- reduce to `g`
  have hq := QuotientGroup.eq.1 hx'
  rw [Subgroup.mem_subgroupOf] at hq
  have hsq : (((x'⁻¹ * (⟨g, hg⟩ : F.VA' hF) : F.VA' hF)) : F.Kˣ) ∈ sqSub F.Kˣ := hq
  -- the character `(ℓ, s)`
  have hls : (chars σ ι j) ∈ IchV σ.C (σ.X.vec ι) := by
    cases ι
    · exact hσ.2.2.2.2.2.2.1 j
    · exact hσ.2.2.2.2.2.2.2 j
  have hlsF : ((chars σ ι j).1, (chars σ ι j).2) ∈ F.Ich σ.C.P.N σ.C.P.xch :=
    IchV_sub σ.C (σ.X.vec ι) F hF hM hls
  rw [σ.hP] at hlsF
  have hl1 : P.xch / 2 < (chars σ ι j).1 :=
    (Finset.mem_Ioc.1 (Finset.mem_product.1 (Finset.mem_filter.1 hlsF).1).1).1
  have hQℓ : P.Q0 < (chars σ ι j).1 := lt_trans hxch.1 hl1
  have hcdℓ : F.cd < ((chars σ ι j).1 : ℤ) := by
    have : ((P.xch / 2 : ℕ) : ℤ) < ((chars σ ι j).1 : ℤ) := by exact_mod_cast hl1
    linarith [hxch.2]
  obtain ⟨hmul, hpm, hsqc, hprod⟩ :=
    lemma_5_1_3_char hC F hF P.N P.xch P.Q0 (chars σ ι j).1 (chars σ ι j).2 hlsF hQℓ hcdℓ
  -- the entries
  set ents : List ((ℤ × ℤ) × ℤ) := (rsOf L x).flatMap fun r => sideList r ι with hents
  have hgx' : (g : F.K) = (ents.map fun e => F.γK e.1.1 e.1.2 ^ e.2).prod := by
    rw [hgx]; exact gamX_eq_flat F L x ι
  have hfab : ∀ a b : ℤ, F.fab a b = σ.X.fs ι (a, b) := fun a b => hM.fab_eq a b
  have hcdι : cdS σ ι = F.cd := hM.cd_eq.symm
  have hcop' : ∀ ν : Fin ents.length, Int.gcd (ents.get ν).1.1 (ents.get ν).1.2 = 1 := by
    intro ν
    obtain ⟨z, hz, hez⟩ := ents_mem L x ι _ (List.get_mem ents ν)
    exact (sideList_ok σ (hsel z hz).1 ι _ hez).1
  have hsg' : ∀ ν : Fin ents.length, (ents.get ν).2 = 1 ∨ (ents.get ν).2 = -1 := by
    intro ν
    obtain ⟨z, hz, hez⟩ := ents_mem L x ι _ (List.get_mem ents ν)
    exact (hsel z hz).2 ι _ hez
  have hsm' : ∀ ν : Fin ents.length, ∀ p ∈
      (F.fab (ents.get ν).1.1 (ents.get ν).1.2).natAbs.primeFactors,
      p ≤ P.Q0 ∨ (p : ℤ) ∣ F.cd := by
    intro ν p hp
    obtain ⟨z, hz, hez⟩ := ents_mem L x ι _ (List.get_mem ents ν)
    refine Or.inl (hsm z hz ι _ hez p ?_)
    have := hfab (ents.get ν).1.1 (ents.get ν).1.2
    rw [this] at hp
    exact hp
  have h4 := hprod ents.length (fun ν => (ents.get ν).1) (fun ν => (ents.get ν).2) hsg' hcop'
    hsm'
  have e1 : ∏ ν : Fin ents.length, F.γK (ents.get ν).1.1 (ents.get ν).1.2 ^ (ents.get ν).2 =
      (ents.map fun e => F.γK e.1.1 e.1.2 ^ e.2).prod :=
    prod_fin_get ents (fun e => F.γK e.1.1 e.1.2 ^ e.2)
  have e2 : ∏ ν : Fin ents.length, jacobiSym (F.cd * (ents.get ν).1.1 -
      (ents.get ν).1.2 * ((chars σ ι j).2 : ℤ)) (chars σ ι j).1 =
      (ents.map fun e => jacobiSym (F.cd * e.1.1 - e.1.2 * ((chars σ ι j).2 : ℤ))
        (chars σ ι j).1).prod :=
    prod_fin_get ents (fun e => jacobiSym (F.cd * e.1.1 - e.1.2 * ((chars σ ι j).2 : ℤ))
      (chars σ ι j).1)
  beta_reduce at h4
  rw [e1, e2] at h4
  have h5 : F.charVal (chars σ ι j).1 (chars σ ι j).2 (g : F.K) =
      ((rsOf L x).map fun r => charProd σ r ι (chars σ ι j)).prod := by
    rw [hgx', h4, hents, prod_flatMap_map]
    unfold charProd
    rw [hcdι]
  -- each relation contributes `±1`
  have hg1 : F.charVal (chars σ ι j).1 (chars σ ι j).2 (g : F.K) = 1 ∨
      F.charVal (chars σ ι j).1 (chars σ ι j).2 (g : F.K) = -1 := hpm ⟨g, hg⟩
  have hcp : ∀ c ∈ (rsOf L x).map (fun r => charProd σ r ι (chars σ ι j)),
      c = 0 ∨ c = 1 ∨ c = -1 := by
    intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
    unfold charProd
    exact prod_tri _ fun y hy => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
      exact jacobiSym.trichotomy _ _
  have hpm1 : ∀ c ∈ (rsOf L x).map (fun r => charProd σ r ι (chars σ ι j)), c = 1 ∨ c = -1 := by
    intro c hc
    rcases hcp c hc with h0 | h | h
    · exfalso
      have hz' : ((rsOf L x).map fun r => charProd σ r ι (chars σ ι j)).prod = 0 :=
        List.prod_eq_zero (h0 ▸ hc)
      rw [← h5] at hz'
      rcases hg1 with h1 | h1 <;> rw [h1] at hz' <;> simp at hz'
    · exact Or.inl h
    · exact Or.inr h
  -- the parity coordinate of the character
  obtain ⟨n, hn, hcoord⟩ := parity_ch σ ι j
  have h0 := hx ⟨n, hn⟩
  have hV : ∀ r : Fin L.length, Vmat σ L r ⟨n, hn⟩ =
      (if charProd σ (L[r]).2 ι (chars σ ι j) = -1 then (1 : ZMod 2) else 0) := fun r => hcoord _
  simp only [hV] at h0
  set f : PRel → ℤ := fun r' => ((if charProd σ r' ι (chars σ ι j) = -1 then 1 else 0 : ℕ) : ℤ)
    with hf
  have hfc : ∀ r', ((f r' : ℤ) : ZMod 2) =
      (if charProd σ r' ι (chars σ ι j) = -1 then (1 : ZMod 2) else 0) := by
    intro r'
    simp only [hf]
    split_ifs <;> simp
  have h1 := sum_sel L x f
  simp only [hfc] at h1
  rw [h0] at h1
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h1
  have hcnt : Even (((rsOf L x).map fun r' =>
      if charProd σ r' ι (chars σ ι j) = -1 then 1 else 0).sum) := by
    have e : ((rsOf L x).map f).sum = ((((rsOf L x).map fun r' =>
        if charProd σ r' ι (chars σ ι j) = -1 then 1 else 0).sum : ℕ) : ℤ) := by
      simp only [hf, Nat.cast_list_sum, List.map_map, Function.comp_def]
    rw [e] at h3
    exact even_iff_two_dvd.2 (by exact_mod_cast h3)
  -- `charVal g = 1`
  have hcg : F.charVal (chars σ ι j).1 (chars σ ι j).2 (g : F.K) = 1 := by
    rw [h5, prod_pm _ hpm1]
    have : ((((rsOf L x).map fun r => charProd σ r ι (chars σ ι j)).map
        fun c => if c = -1 then 1 else 0).sum) =
        ((rsOf L x).map fun r' => if charProd σ r' ι (chars σ ι j) = -1 then 1 else 0).sum := by
      rw [List.map_map]; rfl
    rw [this]
    exact hcnt.neg_one_pow
  -- transfer to `x'`
  have hprod' : ((x' * (x'⁻¹ * (⟨g, hg⟩ : F.VA' hF)) : F.VA' hF) : F.Kˣ) = g := by
    rw [mul_inv_cancel_left]
  have hm := hmul x' (x'⁻¹ * ⟨g, hg⟩)
  rw [hprod'] at hm
  have hy1 := hsqc _ hsq
  rw [hcg, hy1, mul_one] at hm
  exact hm.symm

/-- **Parameters** (`x_ch` is large): `Q₀ < x_ch/2` and `2M < x_ch/2`, so that every `ℓ ∈ I_ch`
exceeds `Q₀` and `c_d ≤ 2M` (`x_ch = 2^{K_ch}`, `K_ch ≈ L_N(1/3, 8/15)`). Asymptotic arithmetic
on the parameter windows. -/
theorem step_6_3_xch_bounds : EvParams fun P =>
    P.Q0 < P.xch / 2 ∧ 2 * (P.M : ℤ) < ((P.xch / 2 : ℕ) : ℤ) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, polylog_le_L13 1000 1 (δ := 1 / 2) (by norm_num)]
    with N hL h P hPN hP
  subst hPN
  obtain ⟨hm1, -, hm3, -⟩ := Params.m_facts hP hL
  obtain ⟨hQ160, -, hQ⟩ := Params.Q0_facts hP hL
  obtain ⟨-, hM, hM1⟩ := Params.M_log hP hL
  have hlogN := hL.logN
  have hU := hL.U
  have hlam := hL.lam
  have hΛ13 := abs_le.1 hP.Λ13h_near
  set L := log (P.N : ℝ) with hLdef
  set Λ := Lambda23 (P.N : ℝ) with hΛdef
  have hΛL : Λ ≤ L := by
    rw [hm3]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ Ups (P.N : ℝ) - 1 by linarith)
        (show (0 : ℝ) ≤ Λ by linarith)]
  -- `K_ch ≥ 500 L`
  have hK : exp (8 / 15 * (P.Λ13h : ℝ)) / 2 - 1 ≤ P.Kch := (Params.expWin_bounds hP.Kch_win).1
  have hexp : exp (1 / 2 * Lambda13 (P.N : ℝ)) ≤ exp (8 / 15 * (P.Λ13h : ℝ)) :=
    exp_le_exp.2 (by linarith)
  have hKL : 500 * L ≤ P.Kch := by
    simp only [pow_one] at h
    linarith
  -- `x_ch ≥ exp (340 L)`
  have hxch : exp (340 * L) ≤ (P.xch : ℝ) := by
    have h2 : ((P.xch : ℕ) : ℝ) = 2 ^ P.Kch := by unfold Params.xch; push_cast; ring
    have h3 : exp ((P.Kch : ℝ) * log 2) = 2 ^ P.Kch := by
      rw [← Real.log_pow, exp_log (by positivity)]
    rw [h2, ← h3]
    apply exp_le_exp.2
    have := Real.log_two_gt_d9
    nlinarith
  have hE : exp (8 * L + 12) ≤ exp (340 * L) / 100 := by
    have h1 : exp (340 * L) = exp (8 * L + 12) * exp (332 * L - 12) := by
      rw [← exp_add]; ring_nf
    have h2 := add_one_le_exp (332 * L - 12)
    rw [h1]
    have := exp_pos (8 * L + 12)
    nlinarith
  have hE1 : 1 ≤ exp (8 * L + 12) := one_le_exp (by linarith)
  have hdiv := Params.nat_div_gt P.xch 2 (by norm_num)
  have hQr : (P.Q0 : ℝ) ≤ exp (8 * L + 12) := by
    rw [← exp_log (show (0 : ℝ) < P.Q0 by linarith)]
    exact exp_le_exp.2 (by linarith)
  have hMr : (P.M : ℝ) ≤ exp (8 * L + 12) := by
    rw [← exp_log (show (0 : ℝ) < P.M by linarith)]
    exact exp_le_exp.2 (by linarith)
  have hQM : (P.Q0 : ℝ) < ((P.xch / 2 : ℕ) : ℝ) := by nlinarith
  have hMM : 2 * (P.M : ℝ) < ((P.xch / 2 : ℕ) : ℝ) := by nlinarith
  exact ⟨by exact_mod_cast hQM, by exact_mod_cast hMM⟩

theorem sideList_smooth [NeZero P.N] (σ : Setup P) {r : PRel} (h : RelInv2 σ r) (ι : Side) :
    ∀ y ∈ sideList r ι, ∀ p ∈ (σ.X.fs ι y.1).natAbs.primeFactors, p ≤ P.Q0 := by
  obtain ⟨C, hP, c₁, c₂, ch₁, ch₂⟩ := σ
  subst hP
  intro y hy
  unfold sideList at hy
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
  obtain ⟨h1, h2, -⟩ := h x hx
  rcases List.mem_append.1 hy with hy | hy
  · by_cases hι : ι = Side.one
    · rw [if_pos hι] at hy
      rcases List.mem_singleton.1 hy with rfl
      subst hι
      exact h1.smooth
    · rw [if_neg hι] at hy
      exact absurd hy List.not_mem_nil
  · obtain ⟨nd, hnd, rfl⟩ := List.mem_map.1 hy
    exact (h2 nd hnd).smooth ι

/-- **T6.3 step (length bookkeeping, Lemma 5.1(3))**, part 2: the class of `Γ_{T_x,ι}` lies in
the joint kernel `E_ι` of the characters of the setup: `χ̄_{ℓ,s}(Γ_{T_x,ι}) = ∏ ((c_d a − b s)/ℓ)`
(`lemma_5_1_3_char`, with the prime factors of `f_ι(a, b)` below `Q₀ < x_ch/2 < ℓ`, `c_d < ℓ`),
which is `1` by the character coordinates of the parity vector. -/
theorem step_6_3_finish_char (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ σ : Setup P, σ.GoodF → ∀ L : List (ZMod P.N × PRel), AccInv σ L →
      ∀ (ι : Side) (F : FormField) (hF : F.Hyp), Matches σ.C (σ.X.vec ι) F →
        ∀ x : Fin L.length → ZMod 2, (∀ i : Fin (Drow σ), ∑ r, x r * Vmat σ L r i = 0) →
          ∀ (g : F.Kˣ) (hg : g ∈ F.VA' hF), (g : F.K) = gamX F L x ι →
            (QuotientGroup.mk (⟨g, hg⟩ : F.VA' hF) : modSquares (F.VA' hF)) ∈
              F.jointKernel hF (chars σ ι) := by
  classical
  obtain ⟨N₁, h1⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN hP
    subst hPN
    exact hL)
  obtain ⟨N₂, h2⟩ := lemma_2_8_4
  obtain ⟨N₃, h3⟩ := tuned_root_facts
  obtain ⟨N₄, h4⟩ := step_6_3_xch_bounds
  obtain ⟨N₅, h5⟩ := step_6_3_form_bounds
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) N₅,
    fun P hP hN hB σ hσ L hacc ι F hF hM x hx g hg hgx => ?_⟩
  have hL : LargeN P.N := h1 P hP (by omega)
  obtain ⟨-, halg, hroot, -⟩ := h2 P hP (by omega)
  have hN0 : 0 < P.N := by have := hP.four_le_N; omega
  haveI : NeZero P.N := ⟨by omega⟩
  have hU := unitsOK_of_goodF hB hσ
  have hGb : (σ.C.g₀, σ.C.g₁) ∈ P.Gbox := hσ.2.1
  have hT3 := h3 P hP (by omega) σ.C.g₀ σ.C.g₁ hGb
  have hsel : ∀ z ∈ L, RelInv2 σ z.2 ∧
      ∀ ι, ∀ y ∈ sideList z.2 ι, y.2 = 1 ∨ y.2 = -1 := by
    intro z hz
    refine ⟨(hacc z hz).2.2, fun ι y hy => ?_⟩
    exact (relInv_units_signs σ hU (hacc z hz).2.1 ι y hy).2
  have hsm : ∀ z ∈ L, ∀ ι, ∀ y ∈ sideList z.2 ι,
      ∀ p ∈ (σ.X.fs ι y.1).natAbs.primeFactors, p ≤ P.Q0 :=
    fun z hz ι y hy => sideList_smooth σ (hsel z hz).1 ι y hy
  have hcd2 : F.cd ≤ 2 * (P.M : ℤ) := by
    have hb := h5 P hP (by omega) σ.C σ.hP hσ.1
    have hc : σ.X.vec ι ∈ σ.C.LNBt := by
      cases ι
      · exact hσ.2.2.1
      · exact hσ.2.2.2.1
    rw [hM.cd_eq]
    exact (le_abs_self _).trans (hb _ hc (Fin.last _))
  exact finish_char_core hC σ hσ (h4 P hP (by omega)) L hsel hsm ι F hF hM hcd2 x hx g hg hgx

theorem step_6_3_finish_bookkeeping (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ σ : Setup P, σ.GoodF → ∀ L : List (ZMod P.N × PRel), AccInv σ L →
      ∀ (ι : Side) (F : FormField) (hF : F.Hyp), Matches σ.C (σ.X.vec ι) F →
        ∀ x : Fin L.length → ZMod 2, (∀ i : Fin (Drow σ), ∑ r, x r * Vmat σ L r i = 0) →
          ∃ (g : F.Kˣ) (hg : g ∈ F.VA' hF), (g : F.K) = gamX F L x ι ∧
            (QuotientGroup.mk (⟨g, hg⟩ : F.VA' hF) : modSquares (F.VA' hF)) ∈
              F.jointKernel hF (chars σ ι) := by
  obtain ⟨N₁, h1⟩ := step_6_3_finish_VA hC
  obtain ⟨N₂, h2⟩ := step_6_3_finish_char hC
  refine ⟨max N₁ N₂, fun P hP hN hB σ hσ L hacc ι F hF hM x hx => ?_⟩
  obtain ⟨g, hg, hgx⟩ := h1 P hP (le_trans (le_max_left _ _) hN) hB σ hσ L hacc ι F hF hM x hx
  exact ⟨g, hg, hgx, h2 P hP (le_trans (le_max_right _ _) hN) hB σ hσ L hacc ι F hF hM x hx g hg
    hgx⟩

end FinishCand2

end IntegerFactorization

namespace IntegerFactorization
open Real Finset

namespace Phase


/-- **T6.3 step (finish, candidates)** (PDF p. 48). On a good setup and `R_tot`
accepted relations with three independent null vectors `x⁽¹⁾, x⁽²⁾, x⁽³⁾`, some nonzero `λ`
gives `β̂₁, β̂₂`: the parity bookkeeping puts `Γ_{T_x,ι}` in `V′_{A_ι}` (Lemma 5.1(1), the
degree-`>1` ideals contribute `0`, each spawned child cancels the odd valuation), `λ ↦
([Γ_{T_x,1}], [Γ_{T_x,2}])` is `𝔽₂`-linear into `E₁ × E₂` of dimension `≤ 2` (`CertOK`), so some
`λ ≠ 0` has image `0`, `Γ_{T_x,ι} ∈ (K_ι^×)²`, and Lemma 5.2 (`lemma_5_2_bound`) returns `β̂_ι`
(`β̂² ≡ Γ̃ (mod f̃)`, `deg β̂ < d`; the tuned bounds `y_{s,a} ≤ y(j)`, `y_r ≤ B` of Lemma 2.8(4)
enter through `P.Spec`). -/
theorem step_6_3_finish_cand (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ (fin : Finisher P), Admissible fin →
    ∀ σ : Setup P, σ.GoodF → (∀ ι, σ.SqrtHyp ι) →
    ∀ L : List (ZMod P.N × PRel), L.length = Rtot σ → AccInv σ L →
      (∀ z ∈ L, ∀ ι, ∀ y ∈ sideList z.2 ι, PairOK P.N y.1) →
      ∀ xs : Fin 3 → Fin L.length → ZMod 2, LinearIndependent (ZMod 2) xs →
        (∀ s, ∑ r, xs s r • Vmat σ L r = 0) →
        ∃ lam ∈ lambdas, (candOf fin σ L xs lam).isSome := by
  classical
  obtain ⟨N₁, h1⟩ := tuned_root_facts
  obtain ⟨N₂, h2⟩ := step_6_3_finish_bookkeeping hC
  refine ⟨max N₁ N₂, fun P hP hN hB fin hadm σ hσ hS L hlen hacc hPL xs hli hker => ?_⟩
  have hN0 : 0 < P.N := by have := hP.four_le_N; omega
  haveI : NeZero P.N := ⟨by omega⟩
  have hU := unitsOK_of_goodF hB hσ
  have hGb : (σ.C.g₀, σ.C.g₁) ∈ P.Gbox := hσ.2.1
  have hT := h1 P hP (le_trans (le_max_left _ _) hN) σ.C.g₀ σ.C.g₁ hGb
  have hBK := h2 P hP (le_trans (le_max_right _ _) hN) hB σ hσ L hacc
  obtain ⟨F₁, F₂, hF₁, hF₂, hM₁, hM₂, hcard⟩ := hσ.2.2.2.2.2.1
  -- the signs of the entries of the accepted relations are `±1`
  have hsel : ∀ z ∈ L, IsUnit z.1 ∧ RelInv σ z.1 z.2 := fun z hz => by
    exact ⟨(hacc z hz).1, (hacc z hz).2.1⟩
  have hsign : ∀ (x : Fin L.length → ZMod 2), ∀ r ∈ rsOf L x, ∀ ι, ∀ y ∈ sideList r ι,
      y.2 = 1 ∨ y.2 = -1 := by
    intro x r hr ι y hy
    rw [rsOf_eq_selL] at hr
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
    exact (relInv_units_signs σ hU (hsel z (mem_selL hz)).2 ι y hy).2
  -- `Γ_{T_x,ι}`, `x = ∑ λ_s x⁽ˢ⁾`, lies in `V′_A` with class in `E_ι`
  have hmk1 := fun a => hBK .one F₁ hF₁ hM₁ (xvec xs a) (kernel_xvec σ L xs hker a)
  have hmk2 := fun a => hBK .two F₂ hF₂ hM₂ (xvec xs a) (kernel_xvec σ L xs hker a)
  haveI hfin1 := (VA'_card_bound F₁ hF₁).1
  haveI hfin2 := (VA'_card_bound F₂ hF₂).1
  -- pigeonhole: `|E₁||E₂| ≤ 4 < 8 = |𝔽₂³|`
  obtain ⟨μ, hμ0, ⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ := pigeon_sq (F₁.VA' hF₁) (F₂.VA' hF₂)
    (F₁.jointKernel hF₁ σ.ch₁) (F₂.jointKernel hF₂ σ.ch₂)
    (Set.toFinite _) (Set.toFinite _) hcard
    (fun a => gamX F₁ L (xvec xs a) .one) (fun a => gamX F₂ L (xvec xs a) .two)
    (fun a b => by simpa only [xvec_add] using gamX_mul F₁ L (xvec xs a) (xvec xs b) .one)
    (fun a b => by simpa only [xvec_add] using gamX_mul F₂ L (xvec xs a) (xvec xs b) .two)
    hmk1 hmk2
  refine ⟨μ, mem_lambdas_of_ne_zero μ hμ0, ?_⟩
  -- Lemma 5.2: square roots `β̂₁, β̂₂` exist, so the admissible finisher returns them
  have hs1 := hadm.sqrt_complete σ .one (hS _) _ (pairOK_rsOf hPL _ _) (by
    rw [← Γpoly_eq]; exact exists_sqrt_of_sq σ .one F₁ hF₁ hM₁ (rsOf L (xvec xs μ))
      (fun r hr => hsign _ r hr .one) y₁ (hy₁.trans (gamX_eq_flat F₁ L (xvec xs μ) .one)))
  have hs2 := hadm.sqrt_complete σ .two (hS _) _ (pairOK_rsOf hPL _ _) (by
    rw [← Γpoly_eq]; exact exists_sqrt_of_sq σ .two F₂ hF₂ hM₂ (rsOf L (xvec xs μ))
      (fun r hr => hsign _ r hr .two) y₂ (hy₂.trans (gamX_eq_flat F₂ L (xvec xs μ) .two)))
  obtain ⟨β₁, hβ₁⟩ := Option.isSome_iff_exists.1 hs1
  obtain ⟨β₂, hβ₂⟩ := Option.isSome_iff_exists.1 hs2
  simp [candOf, hβ₁, hβ₂]


/-- `f̃_{c̃}` and `f_{c̃}(X, 1)` agree mod 3, since `c_d ≡ 1 (mod 3)` (`c_d = M + 3W + 1 + 3c̃_d`,
`3 ∣ M`). -/
theorem PolyCtx.ftil_map_three (C : PolyCtx) (c : C.Vec) :
    (C.ftil c).map (Int.castRingHom (ZMod 3)) = (C.fX c).map (Int.castRingHom (ZMod 3)) := by
  have hcd : ((C.coeff c (Fin.last C.d) : ℤ) : ZMod 3) = 1 := by
    obtain ⟨k, hk⟩ := C.three_dvd_M
    simp only [PolyCtx.coeff, PolyCtx.cbar, Fin.val_last, lt_irrefl, ite_false]
    rw [hk]
    push_cast
    simp [show (3 : ZMod 3) = 0 by decide]
  unfold PolyCtx.ftil
  rw [C.fX_split c]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, eq_intCast]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last, lt_irrefl, ite_false,
    Polynomial.map_zero, add_zero, Polynomial.map_mul, Polynomial.map_pow,
    eq_intCast, Int.cast_mul, Int.cast_pow, hcd, one_pow, mul_one, Polynomial.C_1, one_mul]
  have hm : ∀ a : ℤ, Polynomial.map (Int.castRingHom (ZMod 3)) (a : Polynomial ℤ) =
      Polynomial.C (a : ZMod 3) := by
    intro a; rw [← Polynomial.C_eq_intCast, Polynomial.map_C]; simp
  simp only [hm, Polynomial.map_X, hcd, Polynomial.C_1, one_pow, mul_one, one_mul]
  rw [add_comm]

/-- **Lemma 5.2's hypotheses hold on good setups** (PDF p. 43 hypotheses, from Lemma 4.2(1),
PDF p. 29): a form field (`CertOK`), `|c_i| ≤ 2M` (`step_6_3_form_bounds`), `M ≥ 1`, and `f̃_ι`
irreducible mod 3 (`f̃_ι ≡ f_ι(X, 1) ≡ h₀`, `h₀` irreducible by Step 1's draw). -/
theorem step_6_3_sqrtHyp : EvParams fun P => ∀ σ : Setup P, σ.GoodF → ∀ ι, σ.SqrtHyp ι := by
  obtain ⟨N₁, h1⟩ := step_6_3_form_bounds
  refine ⟨N₁, fun P hP hN σ hσ ι => ?_⟩
  obtain ⟨F₁, F₂, hF₁, hF₂, hM₁, hM₂, -⟩ := hσ.2.2.2.2.2.1
  have hc : σ.X.vec ι ∈ σ.C.LNBt := by
    cases ι
    · exact hσ.2.2.1
    · exact hσ.2.2.2.1
  have hb := h1 P hP hN σ.C σ.hP hσ.1 _ hc
  obtain ⟨F, hF, hM⟩ : ∃ F : FormField, F.Hyp ∧ Matches σ.C (σ.X.vec ι) F := by
    cases ι
    · exact ⟨F₁, hF₁, hM₁⟩
    · exact ⟨F₂, hF₂, hM₂⟩
  refine ⟨⟨F, hF, hM⟩, ?_, hb, ?_⟩
  · have hcd : 1 ≤ F.cd := hF.2.2.2.2.1
    rw [hM.cd_eq] at hcd
    have := (le_abs_self _).trans (hb (Fin.last _))
    unfold PolyCtx.cd at hcd
    have : (1 : ℤ) ≤ P.M := by omega
    exact_mod_cast this
  · have h' : (σ.C.ftil (σ.X.vec ι)).map (Int.castRingHom (ZMod 3)) = σ.C.h0 :=
      (PolyCtx.ftil_map_three σ.C (σ.X.vec ι)).trans (σ.C.fX_map_three (σ.X.vec ι))
    rw [h']
    exact hσ.1.2.2.2

/-- **Accepted pairs lie in `[1, N]²` and are primitive** (Lemma 5.2's input, PDF p. 43; the
paper leaves this implicit): every pair of an accepted relation was drawn from a box `B_q` with
`q ≤ Q₀` (Definition 4.5) and passed the check `gcd(a, b) = 1`. -/
theorem step_6_3_pairOK : EvParams fun P => ∀ σ : Setup P, ∀ L : List (ZMod P.N × PRel),
    AccInv σ L → ∀ z ∈ L, ∀ ι, ∀ y ∈ sideList z.2 ι, PairOK P.N y.1 := by
  classical
  obtain ⟨N₁, h1⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN hP
    subst hPN
    exact hL)
  obtain ⟨N₂, h2⟩ := lemma_2_8_4
  refine ⟨max N₁ N₂, fun P hP hN σ L hacc z hz ι y hy => ?_⟩
  obtain ⟨C, hCP, c₁, c₂, ch₁, ch₂⟩ := σ
  subst hCP
  have hL : LargeN C.P.N := h1 C.P hP (by omega)
  obtain ⟨-, halg, hroot, -⟩ := h2 C.P hP (by omega)
  have hN0 : 0 < C.P.N := by have := hP.four_le_N; omega
  haveI : NeZero C.P.N := ⟨by omega⟩
  have h := (hacc z hz).2.2
  unfold sideList at hy
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
  obtain ⟨e1, e2, -⟩ := h x hx
  rcases List.mem_append.1 hy with hy | hy
  · by_cases hι : ι = Side.one
    · rw [if_pos hι] at hy
      rcases List.mem_singleton.1 hy with rfl
      exact ⟨e1.inN.1, e1.inN.2.1, e1.inN.2.2.1, e1.inN.2.2.2, e1.cop⟩
    · rw [if_neg hι] at hy
      exact absurd hy List.not_mem_nil
  · obtain ⟨nd, hnd, rfl⟩ := List.mem_map.1 hy
    have e := e2 nd hnd
    exact ⟨e.inN.1, e.inN.2.1, e.inN.2.2.1, e.inN.2.2.2, e.cop⟩

/-- **T6.3 step (Step 4)** (PDF p. 48). On a good setup, Step 4 succeeds on any
`R_tot` accepted relations: the parity bookkeeping puts `Γ_{T_x,ι}` in `V′_{A_ι}` (Lemma 5.1(1)),
`λ ↦ ([Γ_{T_x,1}], [Γ_{T_x,2}])` is `𝔽₂`-linear into `E₁ × E₂` of dimension `≤ 2`, so some `λ`
gives squares; Lemma 5.2 returns `β̂_ι`, and (6.1) gives `Y ∈ G_N` with `Y² = ∏_{T_x} w_m`.
(Needs `P.Spec`: the tuned smoothness bounds `y_{s,a} ≤ y(j)`, `y_r ≤ B` of Lemma 2.8(4).) -/
theorem finish_spec_of_accInv (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ (fin : Finisher P), Admissible fin → ∀ σ : Setup P, σ.GoodF →
    ∀ L : List (ZMod P.N × PRel), L.length = Rtot σ → AccInv σ L →
      ∃ T Y, finish fin σ L = some (T, Y) ∧ T.Nonempty ∧ (∀ i ∈ T, i < Rtot σ) ∧ IsUnit Y ∧
        Y ^ 2 = ∏ i ∈ T, (L.map Prod.fst).getD i 1 := by
  classical
  obtain ⟨N₁, h1⟩ := step_6_3_finish_cand hC
  obtain ⟨N₂, h2⟩ := step_6_3_finish_Y
  obtain ⟨N₃, h3⟩ := step_6_3_sqrtHyp
  obtain ⟨N₄, h4⟩ := step_6_3_pairOK
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun P hP hN hB fin hadm σ hσ L hlen' hacc' => ?_⟩
  have hS := h3 P hP (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN) σ hσ
  have hPL := h4 P hP (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN) σ
  have hc := h1 P hP (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN) hB fin hadm σ
    hσ hS
  have hy := h2 P hP (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN) hB fin hadm σ
    hσ hS
  -- three independent null vectors exist, since `R_tot = D_row + 3`, so the finisher returns some
  have hex := exists_kernel3 (Vmat σ L) (by have h := hlen'.ge; exact h)
  obtain ⟨xs0, hk⟩ := Option.isSome_iff_exists.1 (hadm.kernel_complete σ (Vmat σ L) hex)
  obtain ⟨hli, hker⟩ := hadm.kernel_sound σ _ hk
  -- some `λ` has both square roots
  have hPL' := hPL L hacc'
  obtain ⟨lam, hlam, hsome⟩ := hc L hlen' hacc' hPL' xs0 hli hker
  obtain ⟨⟨T, Y⟩, hTY⟩ := Option.isSome_iff_exists.1 hsome
  have hmem : (T, Y) ∈ lambdas.filterMap (candOf fin σ L xs0) :=
    List.mem_filterMap.2 ⟨lam, hlam, hTY⟩
  -- the first such `λ` is the one `finish` uses
  obtain ⟨⟨T', Y'⟩, hhead⟩ : ∃ c, (lambdas.filterMap (candOf fin σ L xs0)).head? = some c := by
    cases hl : lambdas.filterMap (candOf fin σ L xs0) with
    | nil => rw [hl] at hmem; exact absurd hmem List.not_mem_nil
    | cons c l => exact ⟨c, rfl⟩
  obtain ⟨lam', hlam', hT'⟩ := List.mem_filterMap.1 (List.mem_of_mem_head? hhead)
  have hcheck := hy L hlen' hacc' hPL' xs0 hli hker lam' hlam' T' Y' hT'
  have hfin : finish fin σ L = some (T', Y') := by
    rw [finish_eq fin σ L, hk]
    dsimp only
    rw [hhead]
    dsimp only
    exact if_pos hcheck
  obtain ⟨hne, hlt, hu, hsq⟩ := finish_spec_of_some hadm σ L hfin
  exact ⟨T', Y', hfin, hne, fun i hi => lt_of_lt_of_eq (hlt i hi) hlen', hu, hsq⟩

/-- An exact-draw accepted list satisfies Step 4's invariants (`accepted_inv`, `accepted_inv2`). -/
theorem AccList.toInv {P : Params} [NeZero P.N] (hN : 0 < P.N) {σ : Setup P} (hP : P.Spec)
    (hL : LargeN P.N)
    (hGb : (σ.C.g₀, σ.C.g₁) ∈ P.Gbox)
    (hT : ∀ q ∈ P.rootPrimes σ.C.g₀ σ.C.g₁, ∀ w ∈ P.Bq q,
      2 ^ 100 ≤ (P.tuned (((w.1 * σ.C.g₁ - w.2 * σ.C.g₀ : ℤ) : ℚ) / q) P.J).2 ∧
      10 ≤ (P.tuned (((w.1 * σ.C.g₁ - w.2 * σ.C.g₀ : ℤ) : ℚ) / q) P.J).1 ∧
      (P.tuned (((w.1 * σ.C.g₁ - w.2 * σ.C.g₀ : ℤ) : ℚ) / q) P.J).2 ≤ P.B)
    (halg : ∀ j q : ℕ, j < P.J → P.InBucket j q → ∀ ab ∈ P.Bq q,
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d / q) (min (j + 2) P.J) 0.96 ∧
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d) (min (j + 2) P.J) 0.96)
    (hroot : ∀ q : ℕ, P.Q0 < 2 * q → q ≤ P.Q0 → ∀ ab ∈ P.Bq q,
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d) 2 0.46)
    {L : List (ZMod P.N × PRel)} (h : AccList σ L) : AccInv σ L := fun x hx =>
  ⟨(h x hx).1, accepted_inv hN σ hGb hT x.1 x.2 (h x hx).2,
    accepted_inv2 σ hP hL halg hroot x.1 x.2 (h x hx).2⟩

/-- **T6.3 step (Step 4)** (PDF p. 48). On a good setup, Step 4 succeeds on any
`R_tot` accepted relations: the parity bookkeeping puts `Γ_{T_x,ι}` in `V′_{A_ι}` (Lemma 5.1(1)),
`λ ↦ ([Γ_{T_x,1}], [Γ_{T_x,2}])` is `𝔽₂`-linear into `E₁ × E₂` of dimension `≤ 2`, so some `λ`
gives squares; Lemma 5.2 returns `β̂_ι`, and (6.1) gives `Y ∈ G_N` with `Y² = ∏_{T_x} w_m`
(`finish_spec_of_accInv`). (Needs `P.Spec`: the tuned smoothness bounds `y_{s,a} ≤ y(j)`,
`y_r ≤ B` of Lemma 2.8(4).) -/
theorem step_6_3_finish (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ [NeZero P.N] (palg : (C : PolyCtx) → Dist C.Vec) (hpalg : ∀ C, (palg C).Valid)
      (fin : Finisher P), Admissible fin →
      ∀ (σ : Setup P), σ.Good → ((outerPhase P palg hpalg fin).blind σ).FinishSpec := by
  classical
  obtain ⟨N₁, h1⟩ := finish_spec_of_accInv hC
  obtain ⟨N₂, h2⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN hP
    subst hPN
    exact hL)
  obtain ⟨N₃, h3⟩ := lemma_2_8_4
  obtain ⟨N₄, h4⟩ := tuned_root_facts
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun P hP hN hB _ palg hpalg fin hadm σ hσ => ?_⟩
  have hL : LargeN P.N := h2 P hP (by omega)
  obtain ⟨-, halg, hroot, -⟩ := h3 P hP (by omega)
  have hN0 : 0 < P.N := by have := hP.four_le_N; omega
  have hGb : (σ.C.g₀, σ.C.g₁) ∈ P.Gbox := hσ.2.1
  have hT := h4 P hP (by omega) σ.C.g₀ σ.C.g₁ hGb
  intro L hlen hacc
  have hacc' : AccList σ L := by
    intro x hx
    obtain ⟨hu, ω₁, hω⟩ := hacc x hx
    refine ⟨hu, ((trialLaw σ x.1).atoms[(ω₁ x.1).1]).1, ?_⟩
    have hω' : ((trialLaw σ x.1).atoms[(ω₁ x.1).1]).2 = TrialOut.accept x.2 := hω
    rw [← hω']
    exact List.getElem_mem _
  exact h1 P hP (by omega) hB fin hadm σ hσ.toF L hlen
    (AccList.toInv hN0 hP hL hGb hT halg hroot hacc')

/-- **T6.3 step (verified splits)**: every split returned by a trial is a proper divisor
(`gcd(x₁, N)`, `gcd(y₁, N)` in `(1, N)`, and descent splits are verified). -/
theorem step_6_3_splitsProper {P : Params} [NeZero P.N] (palg : (C : PolyCtx) → Dist C.Vec)
    (hpalg : ∀ C, (palg C).Valid) (fin : Finisher P) (σ : Setup P) :
    ((outerPhase P palg hpalg fin).blind σ).SplitsProper := by
  classical
  have hall : ∀ w, (trialLaw σ w).All fun o => ∀ d, o = .split d → Proper P.N d := by
    intro w
    unfold trialLaw
    dsimp only
    refine Dist.all_ite (fun h => Dist.all_pure ?_) fun _ =>
        Dist.all_ite (fun h => Dist.all_pure ?_)
      fun _ => Dist.all_ite (fun _ => Dist.all_pure ?_) fun _ =>
        Dist.all_ite (fun _ => Dist.all_pure ?_) fun _ => Dist.all_map ?_
    · rintro d ⟨⟩
      refine ⟨h.1, h.2, ?_⟩
      exact Int.ofNat_dvd.1 (Int.gcd_dvd_right _ _)
    · rintro d ⟨⟩
      refine ⟨h.1, h.2, ?_⟩
      exact Int.ofNat_dvd.1 (Int.gcd_dvd_right _ _)
    · rintro d ⟨⟩
    · rintro d ⟨⟩
    · intro r d hd
      split at hd
      · cases hd
      · split_ifs at hd with hp
        · cases hd; exact hp
      · cases hd
  intro ω₁ w d h
  exact hall w _ (List.getElem_mem _) d h

theorem two_le_card_primeFactors {N : ℕ} (h1 : 1 < N) (hpp : ¬ IsPrimePow N) :
    2 ≤ N.primeFactors.card := by
  have hne : N.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 h1
  have h0 := hne.card_pos
  have : N.primeFactors.card ≠ 1 := fun h => hpp (isPrimePow_iff_card_primeFactors_eq_one.2 h)
  omega

/-- **T6.3, abstract, at `0.36`** (PDF pp. 47–48): the same as `step_6_3_abstract`, with the
conclusion read off at `0.36 ≤ success` (`0.99·0.5·0.75·0.98 = 0.3638`) via the generic
`IntegerFactorization.step_6_3_abstract` (`Sec6/PhaseCore.lean`). -/
theorem step_6_3_abstract_036 (hC : ClassicalInputs) : EvParams fun P =>
    Odd P.N → ¬ P.N.Prime → ¬ IsPrimePow P.N → (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ [NeZero P.N] (palg : (C : PolyCtx) → Dist C.Vec) (hpalg : ∀ C, (palg C).Valid)
      (fin : Finisher P), Admissible fin →
      (∀ C : PolyCtx, C.P = P → C.Hyp → C.SamplerLaw (palg C)) →
      (0.36 : ℝ) ≤ (outerPhase P palg hpalg fin).success := by
  classical
  obtain ⟨N₁, h1⟩ := step_6_3_setup hC
  obtain ⟨N₂, h2⟩ := step_6_3_rate_numeric
  obtain ⟨N₃, h3⟩ := step_6_3_smoothRate hC
  obtain ⟨N₄, h4⟩ := step_6_3_descents
  obtain ⟨N₅, h5⟩ := step_6_3_finish hC
  obtain ⟨N₆, h6⟩ := Params.evLargeN
  refine ⟨max (max (max N₁ N₂) (max N₃ 4)) (max (max N₄ N₅) N₆),
    fun P hP hN' hodd hnp hpp hB _ palg hpalg fin hadm hS => ?_⟩
  have hN := le_trans (le_max_left _ _) hN'
  have hY := le_trans (le_max_right _ _) hN'
  have hL : LargeN P.N := h6 P hP (le_trans (le_max_right _ _) hY)
  have hdesc := h4 P hP (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hY)) hB
  have hfin := h5 P hP (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hY)) hB
  have hN4 : 4 ≤ P.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN1 : 1 < P.N := by omega
  have hk := two_le_card_primeFactors hN1 hpp
  have hset := h1 P hP (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN) hodd hnp hpp
    hB palg hpalg fin hS
  obtain ⟨hε0, hεp⟩ := h2 P hP (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have hsm := h3 P hP (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN) hodd hnp hpp hB
  refine _root_.IntegerFactorization.step_6_3_abstract (outerPhase P palg hpalg fin) hodd hN1 hk
    Setup.Good hset ?_
  intro σ hσ
  set p : ℝ := 2 * exp (-(3.1 * P.Λ13h)) with hp
  refine ⟨p, by positivity, ?_, step_6_3_splitsProper palg hpalg fin σ, ?_,
    hfin palg hpalg fin hadm σ hσ, ?_⟩
  · -- `R_tot ≥ 8`
    change 8 ≤ Rtot σ
    simp only [Rtot, Drow, Lch]
    omega
  · -- the trial rate
    change (Blind.ofDist PRel (trialLaw σ) (valid_trialLaw σ) (finish fin σ) (Rtot σ)).TrialRate p
    apply Blind.ofDist_trialRate
    set ε : ℝ := 2 * P.r0 * (log P.N) ^ (-(2 : ℝ))
    have hgood := hσ
    obtain ⟨hCH, hgb, -, -, ⟨-, -, -, hQ⟩, -⟩ := hgood
    obtain ⟨C, hCP, c₁, c₂, ch₁, ch₂⟩ := σ
    subst hCP
    have hQsub : C.Qgood c₁ c₂ ⊆ C.P.rootPrimes C.g₀ C.g₁ := by
      intro q hq
      simp only [PolyCtx.Qgood, Params.goodRootPrimes, Finset.mem_filter] at hq
      exact hq.1.1
    have hrate := hsm (C.g₀, C.g₁) hgb (C.Qgood c₁ c₂) hQsub hQ
    have hper : ∀ t : (ZMod C.P.N)ˣ,
        (1 - ε) * (if SplitEvent C.P.N (C.Qgood c₁ c₂) C.P.r0 ((t ^ 2 : (ZMod C.P.N)ˣ) : ZMod C.P.N)
          then 1 else 0) ≤
        (trialLaw ⟨C, rfl, c₁, c₂, ch₁, ch₂⟩ ((t ^ 2 : (ZMod C.P.N)ˣ) : ZMod C.P.N)).prob
          TrialOut.IsHit := by
      intro t
      split_ifs with hs
      · rw [mul_one]
        exact hdesc _ hσ _ hs
      · rw [mul_zero]
        exact Dist.prob_nonneg (valid_trialLaw _ _).1 _
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hper t
    rw [← Finset.mul_sum, Finset.sum_boole] at hsum
    have hcard : (Nat.card {t : (ZMod C.P.N)ˣ // SplitEvent C.P.N (C.Qgood c₁ c₂) C.P.r0
        ((t ^ 2 : (ZMod C.P.N)ˣ) : ZMod C.P.N)} : ℝ) =
        ((Finset.univ.filter fun t : (ZMod C.P.N)ˣ => SplitEvent C.P.N (C.Qgood c₁ c₂) C.P.r0
          ((t ^ 2 : (ZMod C.P.N)ˣ) : ZMod C.P.N)).card : ℝ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Nat.card_eq_fintype_card, hcard] at hrate
    have hU : (0 : ℝ) ≤ Fintype.card (ZMod C.P.N)ˣ := by positivity
    calc p * Fintype.card (ZMod C.P.N)ˣ
        ≤ (1 - ε) * L13 C.P.N (-3.05) * Fintype.card (ZMod C.P.N)ˣ :=
          mul_le_mul_of_nonneg_right hεp hU
      _ = (1 - ε) * (L13 C.P.N (-3.05) * Fintype.card (ZMod C.P.N)ˣ) := by ring
      _ ≤ (1 - ε) * _ := mul_le_mul_of_nonneg_left hrate hε0
      _ ≤ _ := hsum
  · -- `16 R_tot ≤ M_cap p`
    change 16 * (Rtot σ : ℝ) ≤ (Mcap σ : ℝ) * p
    have hΛ0 : (0 : ℝ) ≤ P.Λ13h := by
      have h1 := (abs_le.1 hP.Λ13h_near).1
      have h2 : (10 : ℝ) ^ 4 ≤ Lambda13 (P.N : ℝ) := hL.lam
      linarith only [h1, h2]
    have hM : 8 * (Rtot σ : ℝ) * exp (3.1 * P.Λ13h) ≤ Mcap σ := Mcap_ge σ hP hΛ0
    have he : exp (3.1 * (P.Λ13h : ℝ)) * exp (-(3.1 * P.Λ13h)) = 1 := by
      rw [← exp_add]; simp
    have hpos : 0 ≤ exp (-(3.1 * (P.Λ13h : ℝ))) := (exp_pos _).le
    calc 16 * (Rtot σ : ℝ) = 8 * (Rtot σ : ℝ) * exp (3.1 * P.Λ13h) * p := by
          rw [hp]; linear_combination (-16 * (Rtot σ : ℝ)) * he
      _ ≤ (Mcap σ : ℝ) * p := mul_le_mul_of_nonneg_right hM (by positivity)

/-- **T6.3, abstract** (PDF pp. 47–48): for large odd composite `N` that is not a prime
power and has no prime factor `≤ B`, one abstract outer phase (Definition 6.1, for any sampler law
satisfying Lemma 4.2(2)) returns a proper divisor with probability `> 1/3`. Derived from
`step_6_3_abstract_036`. -/
theorem step_6_3_abstract (hC : ClassicalInputs) : EvParams fun P =>
    Odd P.N → ¬ P.N.Prime → ¬ IsPrimePow P.N → (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ [NeZero P.N] (palg : (C : PolyCtx) → Dist C.Vec) (hpalg : ∀ C, (palg C).Valid)
      (fin : Finisher P), Admissible fin →
      (∀ C : PolyCtx, C.P = P → C.Hyp → C.SamplerLaw (palg C)) →
      (1 / 3 : ℝ) < (outerPhase P palg hpalg fin).success := by
  obtain ⟨N₀, h⟩ := step_6_3_abstract_036 hC
  exact ⟨N₀, fun P hP hN hodd hnp hpp hB _ palg hpalg fin hadm hS =>
    lt_of_lt_of_le (by norm_num) (h P hP hN hodd hnp hpp hB palg hpalg fin hadm hS)⟩

end Phase

end IntegerFactorization
