import IntegerFactorization.Params.Part2
import IntegerFactorization.Params.Exists

/-!
# Lemma 2.8 (`paper.txt:862–975`) — items L2.8(S,1–4,V) of `PLAN.md`

Definitions (Definition 2.7) are in `Params/Defs.lean`; the toolkit in `Params/Basic.lean`.
-/

namespace IntegerFactorization

open Real Filter

/-! ### Lemma 2.8 -/

/-- **L2.8(S)** Definition 2.7 is satisfiable: for every `N > N_alg` there is an admissible
record. (The algorithmic version, with `(ln N)^{O(1)}` cost, is `lemma_2_8_0` in
`ParamsComp.lean`.) -/
theorem Params.exists_spec (N : ℕ) (hN : Nalg < N) : ∃ P : Params, P.N = N ∧ P.Spec :=
  ⟨Params.stage3 N, rfl, Params.stage3_spec N hN⟩

/-- **L2.8(1)** -/
theorem lemma_2_8_1 : EvParams fun P =>
    9 ≤ P.d ∧ Odd P.d ∧ 10 ≤ P.r0 ∧
    (P.Q0 : ℝ) ^ P.r0 ≤ sqrt P.N / 2 ∧ (P.N : ℝ) / 8 ≤ (P.Q0 : ℝ) ^ (2 * P.r0) := by
  apply EvParams.of_eventually
  filter_upwards [eventually_Ups_ge 40, eventually_Ups_pow_le] with N hU hpow P hPN hP
  subst hPN
  obtain ⟨h1, h2, -, h4, h5⟩ := Params.core_2_8_1 hP hU hpow
  exact ⟨h1, Params.d_odd, h2, h4, h5⟩


/-- **L2.8(1)**, asymptotic part: `d = (½ + o(1))Υ`, `ln Q₀ = (⅓ + o(1))Λ_{2/3}`. -/
theorem lemma_2_8_1_asymp (ε : ℝ) (hε : 0 < ε) : EvParams fun P =>
    |(P.d : ℝ) / Ups P.N - 1 / 2| ≤ ε ∧ |log P.Q0 / Lambda23 P.N - 1 / 3| ≤ ε := by
  apply EvParams.of_eventually
  filter_upwards [eventually_Ups_ge (max 40 (4 / ε)), eventually_Ups_pow_le,
    eventually_log_ge (max (exp 1) (9 / ε))] with N hU hpow hl P hPN hP
  subst hPN
  have hU40 : 40 ≤ Ups (P.N : ℝ) := le_trans (le_max_left _ _) hU
  have hUε : 4 / ε ≤ Ups (P.N : ℝ) := le_trans (le_max_right _ _) hU
  have hle : exp 1 ≤ log (P.N : ℝ) := le_trans (le_max_left _ _) hl
  have hlε : 9 / ε ≤ log (P.N : ℝ) := le_trans (le_max_right _ _) hl
  have hεU : 4 ≤ ε * Ups (P.N : ℝ) := by rwa [div_le_iff₀ hε, mul_comm] at hUε
  have hεl : 9 ≤ ε * log (P.N : ℝ) := by rwa [div_le_iff₀ hε, mul_comm] at hlε
  refine ⟨?_, Params.logQ0_near hP hU40 hpow hle hε hεU hεl⟩
  have hU0 : 0 < Ups (P.N : ℝ) := by linarith
  have hΥ := abs_le.1 hP.Υh_near
  have hΥ0' : (0 : ℚ) ≤ P.Υh := by
    have : (0 : ℝ) ≤ P.Υh := by linarith
    exact_mod_cast this
  obtain ⟨hd1, hd2⟩ := Params.d_bounds hΥ0'
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hU0]; nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hU0]; nlinarith

/-- **L2.8(2)** -/
theorem lemma_2_8_2 : EvParams fun P =>
    P.N < P.G ^ (P.d - P.J - 4) ∧ L23 P.N 7.99 ≤ P.W ∧ L23 P.N 6.99 ≤ P.Wcut ∧
    (16 * (P.d + 1) * ⌈((P.d + 1 : ℝ) * 2 ^ (((P.d : ℝ) + 3) / 2) * P.G)⌉₊ : ℝ) ≤
      L23 P.N 3.01 ∧
    L23 P.N 3.01 ≤ P.Wcut / L23 P.N 3.9 := by
  apply EvParams.of_eventually
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  obtain ⟨hm, -, -, -⟩ := Params.m_facts hP hL
  obtain ⟨hWc, -⟩ := Params.Wcut_bounds hP hL
  have hW := Params.W_ge hP hL
  have h1 : L23 P.N 7.99 ≤ P.W :=
    le_trans (exp_le_exp.2 (by linarith)) hW
  refine ⟨Params.N_lt_G_pow hP hL, h1, hWc, Params.lll_slack hP hL, ?_⟩
  rw [le_div_iff₀ (show 0 < L23 (P.N : ℝ) 3.9 from exp_pos _), L23_mul]
  exact le_trans (exp_le_exp.2 (by nlinarith)) hWc

/-- **L2.8(3)**, ladder part. -/
theorem lemma_2_8_3_ladder : EvParams fun P =>
    4 ≤ P.J ∧ (P.J : ℝ) ≤ 1.2 * log (log P.N) ∧ 2 * P.B - 1 < P.Y (P.J - 1) ∧
    (∀ j, j + 1 < P.J → P.Y (j + 1) < P.Y j) ∧
    (∀ j q, j < P.J → P.InBucket j q →
      P.ycap j ≤ P.Y (j + 1) ∧ P.B ≤ P.ycap j ∧ (P.Efun q : ℝ) ≤ q / L13 P.N 6.9 ∧
      log q / log (P.ycap j) ≤ 16 / 9 + 1 / 1000) ∧
    (∀ j p, j < P.J → P.B < p → p ≤ P.ycap j → ∃ j', j + 2 ≤ j' ∧ j' < P.J ∧ P.InBucket j' p) := by
  apply EvParams.of_eventually
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  refine ⟨Params.four_le_J hP hL, Params.J_le hP hL, Params.two_B_lt hP hL,
    fun j hj => Params.Y_succ_lt hP hL hj, fun j q hj hq => ?_,
    fun j p _ hBp hp => Params.bucket_of_le_ycap hP hL hBp hp⟩
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hq
  exact ⟨Params.ycap_le hP hL hj, Params.B_le_ycap hP hL j, Params.E_le hP hL hBq hqQ,
    Params.log_ratio hP hL hj hq⟩

/-- **L2.8(3)**, descent chains: every chain `p_t ∈ I_{j_t}` with `j_{t+1} ≥ j_t + 2` has length
`≤ ⌈J/2⌉ ≤ 0.65 ln ln N`, `E_{p_t} > 8 E_{p_{t+1}}`, and `∑ ln(2E_{p_t}) ≤ 0.40 Λ_{2/3}`. -/
theorem lemma_2_8_3_chain : EvParams fun P =>
    ∀ (r : ℕ) (p j : ℕ → ℕ), (∀ t < r, j t < P.J ∧ P.InBucket (j t) (p t)) →
      (∀ t, t + 1 < r → j t + 2 ≤ j (t + 1)) →
      r ≤ (P.J + 1) / 2 ∧ ((P.J + 1) / 2 : ℕ) ≤ 0.65 * log (log P.N) ∧
      (∀ t, t + 1 < r → 8 * P.Efun (p (t + 1)) < P.Efun (p t)) ∧
      ∑ t ∈ Finset.range r, log (2 * P.Efun (p t)) ≤
        8 / 7 * log P.Q0 + 0.01 * Lambda23 P.N ∧
      8 / 7 * log P.Q0 + 0.01 * Lambda23 P.N ≤ 0.40 * Lambda23 P.N := by
  apply EvParams.of_eventually
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  exact fun r p j hb hs => Params.chain hP hL r p j hb hs

/-- **L2.8(V)** `ParamsValid(N)` holds and `x_ch` has bit length `K_ch + 1 ≤ L_N(1/3, 3/5)`. -/
theorem lemma_2_8_valid : EvParams fun P => P.Valid ∧ (P.Kch : ℝ) + 1 ≤ L13 P.N (3 / 5) := by
  apply EvParams.of_eventually
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  obtain ⟨hd, hr, -, -, -⟩ := Params.core_2_8_1 hP (le_trans (by norm_num) hL.U) hL.pow
  obtain ⟨hm, -, -, -⟩ := Params.m_facts hP hL
  obtain ⟨hWc, h8⟩ := Params.Wcut_bounds hP hL
  refine ⟨⟨hd, hr, Params.four_le_J hP hL, Params.B_ge hP hL, Params.two_B_lt hP hL,
    fun j hj => Params.Y_succ_lt hP hL hj, (Params.dJ hP hL).1, Params.N_lt_G_pow hP hL, h8,
    ?_⟩, Params.Kch_le hP hL⟩
  refine (Params.lll_slack hP hL).trans (le_trans (exp_le_exp.2 ?_) hWc)
  linarith

/-- The conclusion of Lemma 2.8(4) for one scale `X*` with cap index `k`. -/
def Params.TunedGood (P : Params) (X : ℚ) (k : ℕ) (bound4u : ℝ) : Prop :=
  let u0 := (P.tuned X k).1
  let ys := (P.tuned X k).2
  max 10 (Ups P.N / 30) ≤ u0 ∧ u0 ≤ P.ucap ∧
    (P.Y k : ℝ) ^ (1 - (1 : ℝ) / 1000) ≤ ys ∧ ys ≤ P.Y k ∧
    (P.B : ℝ) ^ (0.99 : ℝ) ≤ ys ∧ ys ≤ P.Q0 ∧
    4 * (u0 : ℝ) ≤ bound4u * Ups P.N ∧
    |4 * u0 * (log ys - κ0) - log X| ≤ 1 / 2 ∧
    (8 * u0 * log ys) ^ u0 ≤ L13 P.N 0.25

/-- **L2.8(4)**: grid size, and the tuned parameters in the algebraic and rational cases. -/
theorem lemma_2_8_4 : EvParams fun P =>
    ((P.J - 1) * (P.Lgrid + 1) : ℝ) ≤ 12 * log P.N * log (log P.N) ∧
    -- algebraic case: `q ∈ I_j`, `(a,b) ∈ B_q`, `X* ∈ {M a^d / q, M a^d}`, `Y_k = y(j)`
    (∀ j q : ℕ, j < P.J → P.InBucket j q → ∀ ab ∈ P.Bq q,
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d / q) (min (j + 2) P.J) 0.96 ∧
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d) (min (j + 2) P.J) 0.96) ∧
    -- root algebraic subcase: `q ∈ (Q₀/2, Q₀]`, `X* = M a^d`, `Y_k = Y₂`
    (∀ q : ℕ, P.Q0 < 2 * q → q ≤ P.Q0 → ∀ ab ∈ P.Bq q,
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d) 2 0.46) ∧
    -- rational case: `q₀ ∈ (Q₀/2, Q₀]`, `(g₀,g₁) ∈ [G,2G]²`, `X* = (a g₁ − b g₀)/q₀`, `Y_k = B`
    (∀ q₀ : ℕ, P.Q0 < 2 * q₀ → q₀ ≤ P.Q0 → ∀ ab ∈ P.Bq q₀, ∀ g₀ g₁ : ℕ,
      P.G ≤ g₀ → g₀ ≤ 2 * P.G → P.G ≤ g₁ → g₁ ≤ 2 * P.G →
      P.TunedGood (((ab.1 * g₁ - ab.2 * g₀ : ℤ) : ℚ) / q₀) P.J 0.16) := by
  sorry

end IntegerFactorization
