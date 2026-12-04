module

public import IntegerFactorization.Params.Part2
public import IntegerFactorization.Params.Exists
public import IntegerFactorization.Params.Cases

@[expose] public section

/-!
# Lemma 2.8 (PDF pp. 13–14)

Definitions (Definition 2.7) are in `Params/Defs.lean`; the toolkit in `Params/Basic.lean`.
-/

namespace IntegerFactorization

open Real Filter

/-! ### Lemma 2.8 -/

/-- The non-asymptotic clauses of Lemma 2.8(1): `d ≥ 9` odd, `r₀ ≥ 10`, `Q₀^{r₀} ≤ ½√N`,
`Q₀^{2r₀} ≥ N/8`. -/
theorem d_odd_r0_Q0_bounds : EvParams fun P =>
    9 ≤ P.d ∧ Odd P.d ∧ 10 ≤ P.r0 ∧
    (P.Q0 : ℝ) ^ P.r0 ≤ sqrt P.N / 2 ∧ (P.N : ℝ) / 8 ≤ (P.Q0 : ℝ) ^ (2 * P.r0) := by
  apply EvParams.of_eventually
  filter_upwards [eventually_Ups_ge 40, eventually_Ups_pow_le] with N hU hpow P hPN hP
  subst hPN
  obtain ⟨h1, h2, -, h4, h5⟩ := Params.d_r0_Q0_bounds_of_Ups_ge hP hU hpow
  exact ⟨h1, Params.d_odd, h2, h4, h5⟩


/-- The asymptotic clauses of Lemma 2.8(1): `d = (½ + o(1))Υ(N)` and
`ln Q₀ = (⅓ + o(1))Λ_{2/3}(N)`, for each `ε > 0` from some threshold on. -/
theorem d_logQ0_asymp (ε : ℝ) (hε : 0 < ε) : EvParams fun P =>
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

/-- **Lemma 2.8(1)** (PDF p. 12, `paper.txt:815-817`): from some threshold on, `d ≥ 9` is odd,
`r₀ ≥ 10`, `Q₀^{r₀} ≤ ½√N` and `Q₀^{2r₀} ≥ N/8`; and `d = (½ + o(1))Υ(N)`,
`ln Q₀ = (⅓ + o(1))Λ_{2/3}(N)` (for each `ε > 0`, `|d/Υ − ½| ≤ ε` and `|ln Q₀/Λ_{2/3} − ⅓| ≤ ε`
from some threshold on). -/
theorem lemma_2_8_1 :
    (EvParams fun P => 9 ≤ P.d ∧ Odd P.d ∧ 10 ≤ P.r0 ∧
      (P.Q0 : ℝ) ^ P.r0 ≤ sqrt P.N / 2 ∧ (P.N : ℝ) / 8 ≤ (P.Q0 : ℝ) ^ (2 * P.r0)) ∧
    ∀ ε : ℝ, 0 < ε → EvParams fun P =>
      |(P.d : ℝ) / Ups P.N - 1 / 2| ≤ ε ∧ |log P.Q0 / Lambda23 P.N - 1 / 3| ≤ ε :=
  ⟨d_odd_r0_Q0_bounds, d_logQ0_asymp⟩

/-- **L2.8(2)** -/
theorem lemma_2_8_2 : EvParams fun P =>
    P.N < P.G ^ (P.d - P.J - 4) ∧ L23 P.N 7.99 ≤ P.W ∧ L23 P.N 6.99 ≤ P.Wcut ∧
    (16 * (P.d + 1) * ⌈((P.d + 1 : ℝ) * 2 ^ (((P.d : ℝ) + 3) / 2) * P.G)⌉₊ : ℝ) ≤
      L23 P.N 3.01 ∧
    L23 P.N 3.01 ≤ P.Wcut / L23 P.N 3.9 := by
  refine Params.evLargeN.mono fun P hP hL => ?_
  obtain ⟨hm, -, -, -⟩ := Params.m_facts hP hL
  obtain ⟨hWc, -⟩ := Params.Wcut_bounds hP hL
  have hW := Params.W_ge hP hL
  have h1 : L23 P.N 7.99 ≤ P.W :=
    le_trans (exp_le_exp.2 (by linarith)) hW
  refine ⟨Params.N_lt_G_pow hP hL, h1, hWc, Params.lll_slack hP hL, ?_⟩
  rw [le_div_iff₀ (show 0 < L23 (P.N : ℝ) 3.9 from exp_pos _), L23_mul]
  exact le_trans (exp_le_exp.2 (by nlinarith)) hWc

/-- The ladder clauses of Lemma 2.8(3). -/
theorem descent_ladder_bounds : EvParams fun P =>
    4 ≤ P.J ∧ (P.J : ℝ) ≤ 1.2 * log (log P.N) ∧ 2 * P.B - 1 < P.Y (P.J - 1) ∧
    (∀ j, j + 1 < P.J → P.Y (j + 1) < P.Y j) ∧
    (∀ j q, j < P.J → P.InBucket j q →
      P.ycap j ≤ P.Y (j + 1) ∧ P.B ≤ P.ycap j ∧ (P.Efun q : ℝ) ≤ q / L13 P.N 6.9 ∧
      log q / log (P.ycap j) ≤ 16 / 9 + 1 / 1000) ∧
    (∀ j p, j < P.J → P.B < p → p ≤ P.ycap j → ∃ j', j + 2 ≤ j' ∧ j' < P.J ∧ P.InBucket j' p) := by
  refine Params.evLargeN.mono fun P hP hL => ?_
  refine ⟨Params.four_le_J hP hL, Params.J_le hP hL, Params.two_B_lt hP hL,
    fun j hj => Params.Y_succ_lt hP hL hj, fun j q hj hq => ?_,
    fun j p _ hBp hp => Params.bucket_of_le_ycap hP hL hBp hp⟩
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hq
  exact ⟨Params.ycap_le hP hL hj, Params.B_le_ycap hP hL j, Params.E_le hP hL hBq hqQ,
    Params.log_ratio hP hL hj hq⟩

/-- The chain clause of Lemma 2.8(3): every chain `p_t ∈ I_{j_t}` with `j_{t+1} ≥ j_t + 2` has
length `≤ ⌈J/2⌉ ≤ 0.65 ln ln N`, `E_{p_t} > 8 E_{p_{t+1}}`, and
`∑ ln(2E_{p_t}) ≤ (8/7) ln Q₀ + 0.01 Λ_{2/3} ≤ 0.40 Λ_{2/3}`. -/
theorem descent_chain_bounds : EvParams fun P =>
    ∀ (r : ℕ) (p j : ℕ → ℕ), (∀ t < r, j t < P.J ∧ P.InBucket (j t) (p t)) →
      (∀ t, t + 1 < r → j t + 2 ≤ j (t + 1)) →
      r ≤ (P.J + 1) / 2 ∧ ((P.J + 1) / 2 : ℕ) ≤ 0.65 * log (log P.N) ∧
      (∀ t, t + 1 < r → 8 * P.Efun (p (t + 1)) < P.Efun (p t)) ∧
      ∑ t ∈ Finset.range r, log (2 * P.Efun (p t)) ≤
        8 / 7 * log P.Q0 + 0.01 * Lambda23 P.N ∧
      8 / 7 * log P.Q0 + 0.01 * Lambda23 P.N ≤ 0.40 * Lambda23 P.N := by
  refine Params.evLargeN.mono fun P hP hL => ?_
  exact fun r p j hb hs => Params.chain hP hL r p j hb hs

/-- The chain clause of Lemma 2.8(3) for one parameter record (the second conjunct of
`lemma_2_8_3`). -/
def Params.DescentChain (P : Params) : Prop :=
  ∀ (r : ℕ) (p j : ℕ → ℕ), (∀ t < r, j t < P.J ∧ P.InBucket (j t) (p t)) →
    (∀ t, t + 1 < r → j t + 2 ≤ j (t + 1)) →
    r ≤ (P.J + 1) / 2 ∧ ((P.J + 1) / 2 : ℕ) ≤ 0.65 * log (log P.N) ∧
    (∀ t, t + 1 < r → 8 * P.Efun (p (t + 1)) < P.Efun (p t)) ∧
    ∑ t ∈ Finset.range r, log (2 * P.Efun (p t)) ≤
      8 / 7 * log P.Q0 + 0.01 * Lambda23 P.N ∧
    8 / 7 * log P.Q0 + 0.01 * Lambda23 P.N ≤ 0.40 * Lambda23 P.N

/-- **Lemma 2.8(3)** (PDF p. 12, `paper.txt:824-834`): from some threshold on, the ladder
clauses (`descent_ladder_bounds`) and the chain clause (`descent_chain_bounds`). -/
theorem lemma_2_8_3 : EvParams fun P =>
    (4 ≤ P.J ∧ (P.J : ℝ) ≤ 1.2 * log (log P.N) ∧ 2 * P.B - 1 < P.Y (P.J - 1) ∧
      (∀ j, j + 1 < P.J → P.Y (j + 1) < P.Y j) ∧
      (∀ j q, j < P.J → P.InBucket j q →
        P.ycap j ≤ P.Y (j + 1) ∧ P.B ≤ P.ycap j ∧ (P.Efun q : ℝ) ≤ q / L13 P.N 6.9 ∧
        log q / log (P.ycap j) ≤ 16 / 9 + 1 / 1000) ∧
      (∀ j p, j < P.J → P.B < p → p ≤ P.ycap j →
        ∃ j', j + 2 ≤ j' ∧ j' < P.J ∧ P.InBucket j' p)) ∧
    ∀ (r : ℕ) (p j : ℕ → ℕ), (∀ t < r, j t < P.J ∧ P.InBucket (j t) (p t)) →
      (∀ t, t + 1 < r → j t + 2 ≤ j (t + 1)) →
      r ≤ (P.J + 1) / 2 ∧ ((P.J + 1) / 2 : ℕ) ≤ 0.65 * log (log P.N) ∧
      (∀ t, t + 1 < r → 8 * P.Efun (p (t + 1)) < P.Efun (p t)) ∧
      ∑ t ∈ Finset.range r, log (2 * P.Efun (p t)) ≤
        8 / 7 * log P.Q0 + 0.01 * Lambda23 P.N ∧
      8 / 7 * log P.Q0 + 0.01 * Lambda23 P.N ≤ 0.40 * Lambda23 P.N :=
  descent_ladder_bounds.and descent_chain_bounds

/-- **Lemma 2.8, "Moreover" clause** `ParamsValid(N)` holds and `x_ch` has bit length
`K_ch + 1 ≤ L_N(1/3, 3/5)`. -/
theorem valid_and_Kch_add_one_le : EvParams fun P => P.Valid ∧ (P.Kch : ℝ) + 1 ≤ L13 P.N (3 / 5) :=
    by
  refine Params.evLargeN.mono fun P hP hL => ?_
  obtain ⟨hd, hr, -, -, -⟩ := Params.d_r0_Q0_bounds_of_Ups_ge hP (le_trans
      (by norm_num) hL.U) hL.pow
  obtain ⟨hm, -, -, -⟩ := Params.m_facts hP hL
  obtain ⟨hWc, h8⟩ := Params.Wcut_bounds hP hL
  refine ⟨⟨hd, hr, Params.four_le_J hP hL, Params.B_ge hP hL, Params.two_B_lt hP hL,
    fun j hj => Params.Y_succ_lt hP hL hj, (Params.dJ hP hL).1, Params.N_lt_G_pow hP hL, h8,
    ?_⟩, Params.Kch_le hP hL⟩
  refine (Params.lll_slack hP hL).trans (le_trans (exp_le_exp.2 ?_) hWc)
  linarith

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
  refine Params.evLargeN.mono fun P hP hL => ?_
  exact ⟨Params.grid_size hP hL,
    fun j q hj hq ab hab => Params.alg_case hP hL hj hq hab,
    fun q h1 h2 ab hab => Params.root_case hP hL h1 h2 hab,
    fun q₀ h1 h2 ab hab g₀ g₁ hg0 hg0' hg1 hg1' =>
      Params.rat_case hP hL h1 h2 hab hg0 hg0' hg1 hg1'⟩

/-- The chain clause of Lemma 2.8(3) holds for every record from `lemma_2_8_3`'s threshold on. -/
theorem eventually_descentChain :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ P : Params, P.N = N → P.Spec → P.DescentChain := by
  obtain ⟨N₀, h⟩ := lemma_2_8_3
  exact Filter.eventually_atTop.2 ⟨N₀, fun N hN P hPN hP => (h P hP (hPN ▸ hN)).2⟩

end IntegerFactorization
