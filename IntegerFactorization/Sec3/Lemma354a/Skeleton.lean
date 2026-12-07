module

public import IntegerFactorization.Sec3.Lemma354a.Basic

@[expose] public section

/-!
# Lemma 3.5(4)(a), part 2: skeleton steps and early helpers.
-/

namespace IntegerFactorization

open Real
open APAsymp

/-! ### Skeleton steps of Lemma 3.5(4)(a) -/

/-- **L3.5(4a) step (parameters)** (PDF p. 21): `m_AP ≥ 1` and `X₀ > 0` (both
because `g_AP ≤ y₁^{3/10}` while `z₀ ≈ y₁^{4u₀}`, and `L_N(1/3,−1/5) < e^{−29(ln ln N)²}`), and
`δ₁ ∈ (0, 1/2]`, `η₁ ∈ (0, 1/8]`, so Lemma 3.1 applies. -/
theorem mAP_X0_pos_and_cutoff_params : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, APAsympHyp P y₁ u₀ z₀ R mAP →
      0 < mAP ∧ 0 < X0 z₀ R mAP ∧ δ1 z₀ R mAP ∈ Set.Ioc 0 (1 / 2) ∧ η1 P ∈ Set.Ioc 0 (1 / 8) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, eventually_exp_loglog_le (a := 30) (η := 1 / 8) (by norm_num)
    (by norm_num), eventually_exp_loglog_le (a := 29) (η := 1 / 2) (by norm_num) (by norm_num)]
    with N hL h30 h29 P hPN hP y₁ u₀ z₀ R mAP hA
  subst hPN
  obtain ⟨⟨hadm, -, -, hz⟩, -, -, hlo, hhi⟩ := hA
  obtain ⟨hBy, -, hu, -, -, -⟩ := hadm
  have hu10 : (10 : ℝ) ≤ u₀ := le_trans (le_max_left _ _) hu
  -- `log y₁ ≥ 1`
  obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
  have hl := hL.lam
  have hy0 : (0 : ℝ) < y₁ := lt_of_lt_of_le (rpow_pos_of_pos hB0 _) hBy
  have hly : 1 ≤ log (y₁ : ℝ) := by
    have h1 : log ((P.B : ℝ) ^ (0.99 : ℝ)) ≤ log y₁ := log_le_log (rpow_pos_of_pos hB0 _) hBy
    rw [log_rpow hB0] at h1
    nlinarith
  have hκ := Params.κ0_bounds
  -- `z₀ > 0`
  have hz0 : (0 : ℝ) < z₀ := by
    rcases Nat.eq_zero_or_pos z₀ with h | h
    · exfalso
      rw [h] at hz
      simp only [Nat.cast_zero, log_zero, sub_zero] at hz
      have := (abs_le.1 hz).2
      nlinarith
    · exact_mod_cast h
  have he29 : 0 < exp (-29 * P.llN ^ 2) := exp_pos _
  have hLpos : 0 < L13 P.N (-1 / 5) := exp_pos _
  have hH0 : 0 ≤ H mAP R := by unfold H; positivity
  -- `X₀ > 0`
  have hX : 0 < X0 z₀ R mAP := by
    by_contra h; push Not at h
    have h1 : H mAP R ≤ 0 := hhi.trans (mul_nonpos_of_nonpos_of_nonneg h he29.le)
    have h2 : (mAP : ℝ) * R = 0 := by unfold H at h1 hH0; linarith
    unfold X0 at h; linarith
  have hHpos : 0 < H mAP R := lt_of_lt_of_le (mul_pos hX hLpos) hlo
  have hm : 0 < mAP := by
    rcases Nat.eq_zero_or_pos mAP with h | h
    · rw [h] at hHpos; unfold H at hHpos; simp at hHpos
    · exact h
  refine ⟨hm, hX, ⟨div_pos hHpos hX, ?_⟩, ⟨exp_pos _, ?_⟩⟩
  · unfold δ1
    rw [div_le_iff₀ hX]
    have : exp (-29 * P.llN ^ 2) ≤ 1 / 2 := by unfold Params.llN; exact h29
    nlinarith
  · unfold η1 Params.llN; exact h30


/-- **L3.5(4a) step (reduction to `m′`)** (PDF p. 21): "Because `g_AP ≤ y₁^{3/10} <
y₁/2`, every representation `n = m₁p₁⋯p_{4u₀−1}` with `g_AP ∣ n` has `gcd(g_AP, p₁⋯p_{4u₀−1}) = 1`,
forcing `g_AP ∣ m₁`", so
`Σ := ∑_{t=−R}^{R} w(z₀ + m_AP t) = ∑_{n′ ≡ z₀′ (m′)} w′(n′) 1_{[1,1+δ₁]}(g_AP n′/X₀)`. -/
theorem F_mul_avgW_eq_Sig : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, APAsympHyp P y₁ u₀ z₀ R mAP →
      F u₀ R * avgW y₁ u₀ z₀ mAP R =
        Sig y₁ u₀ z₀ R mAP ((Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) := by
  refine (mAP_X0_pos_and_cutoff_params.and (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL))).mono fun P hP ⟨hpar, hL⟩ y₁ u₀ z₀ R mAP hA => ?_
  classical
  obtain ⟨hm0, hX0, ⟨hδ0, -⟩, -⟩ := hpar y₁ u₀ z₀ R mAP hA
  obtain ⟨⟨hadm, -, hgy, -⟩, -, -, -, hhi⟩ := hA
  set G := g z₀ mAP with hG
  set M' := m' z₀ mAP with hM'
  set Z' := z' z₀ mAP with hZ'
  have hG0 : 0 < G := Nat.gcd_pos_of_pos_right _ hm0
  have hGM : G * M' = mAP := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hGZ : G * Z' = z₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hcopZ : Nat.Coprime Z' M' := Nat.coprime_div_gcd_div_gcd hG0
  -- `2G < y₁`
  have hy2 : 2 * G < y₁ := by
    obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
    have hl := hL.lam
    have hBy := hadm.1
    have hy : (1024 : ℝ) ≤ y₁ := by
      refine le_trans ?_ hBy
      rw [rpow_def_of_pos hB0]
      have h2 : (1024 : ℝ) ≤ exp 10 := by
        have : exp 10 = exp 1 ^ 10 := by rw [← exp_nat_mul]; norm_num
        rw [this]
        calc (1024 : ℝ) = 2 ^ 10 := by norm_num
          _ ≤ exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) _
      exact h2.trans (exp_le_exp.2 (by linarith))
    have hy0 : (0 : ℝ) ≤ y₁ := by linarith
    have hsplit : (y₁ : ℝ) = (y₁ : ℝ) ^ ((3 : ℝ) / 10) * (y₁ : ℝ) ^ ((7 : ℝ) / 10) := by
      rw [← rpow_add (by linarith)]; norm_num
    have h7 : (128 : ℝ) ≤ (y₁ : ℝ) ^ ((7 : ℝ) / 10) := by
      have : (1024 : ℝ) ^ ((7 : ℝ) / 10) = 128 := by
        rw [show (1024 : ℝ) = 2 ^ (10 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
      rw [← this]; exact rpow_le_rpow (by norm_num) hy (by norm_num)
    have h3 : 0 < (y₁ : ℝ) ^ ((3 : ℝ) / 10) := rpow_pos_of_pos (by linarith) _
    have hGr : (G : ℝ) ≤ (y₁ : ℝ) ^ ((3 : ℝ) / 10) := hgy
    have : (2 * G : ℝ) < y₁ := by nlinarith
    exact_mod_cast this
  -- `X₀ + H = z₀ + m R`, `m R ≤ z₀`
  have hXH : X0 z₀ R mAP + H mAP R = z₀ + mAP * R := by unfold X0 H; ring
  have hmR : (mAP : ℝ) * R ≤ z₀ := by
    have h1 : exp (-29 * P.llN ^ 2) ≤ 1 := by
      rw [exp_le_one_iff]; linarith only [sq_nonneg P.llN]
    have h2 : H mAP R ≤ X0 z₀ R mAP := hhi.trans (mul_le_of_le_one_right hX0.le h1)
    unfold H X0 at h2; linarith
  have hM0 : 0 < M' := by
    rcases Nat.eq_zero_or_pos M' with h | h
    · rw [h, mul_zero] at hGM; omega
    · exact h
  have hX0' : X0 z₀ R mAP = z₀ - mAP * R := rfl
  -- the key identity
  have hkey : ∀ t : ℤ, (G : ℤ) * (Z' + M' * t) = z₀ + mAP * t := by
    intro t
    have e1 : (G : ℤ) * Z' = z₀ := by exact_mod_cast hGZ
    have e2 : (G : ℤ) * M' = mAP := by exact_mod_cast hGM
    rw [mul_add, e1, ← mul_assoc, e2]
  -- positivity on the window
  have hpos : ∀ t ∈ Finset.Icc (-(R : ℤ)) R, X0 z₀ R mAP ≤ ((z₀ + mAP * t : ℤ) : ℝ) ∧
      ((z₀ + mAP * t : ℤ) : ℝ) ≤ X0 z₀ R mAP + H mAP R := by
    intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 ht
    have h1' : -(R : ℝ) ≤ t := by exact_mod_cast h1
    have h2' : (t : ℝ) ≤ R := by exact_mod_cast h2
    have hm' : (0 : ℝ) ≤ mAP := by positivity
    rw [hXH, hX0']; push_cast
    constructor <;> nlinarith
  -- LHS as a sum of weights
  have hLHS : F u₀ R * avgW y₁ u₀ z₀ mAP R =
      ∑ t ∈ Finset.Icc (-(R : ℤ)) R, (weight y₁ u₀ ((z₀ : ℤ) + mAP * t).toNat : ℝ) := by
    unfold F avgW
    have hR : (0 : ℝ) < 2 * R + 1 := by positivity
    rw [show (2 * (R : ℝ) + 1) * (4 * u₀).factorial * (1 / (2 * R + 1) *
        ∑ t ∈ Finset.Icc (-(R : ℤ)) R, (wt y₁ u₀ (z₀ + mAP * t) : ℝ)) =
        ∑ t ∈ Finset.Icc (-(R : ℤ)) R, ((4 * u₀).factorial : ℝ) * (wt y₁ u₀ (z₀ + mAP * t) : ℝ) by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
      field_simp]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hv : (0 : ℤ) < z₀ + mAP * t := by
      have := (hpos t ht).1
      have : (0 : ℝ) < ((z₀ + mAP * t : ℤ) : ℝ) := lt_of_lt_of_le hX0 this
      exact_mod_cast this
    unfold wt; rw [ite_eq_left hv]
    have hF : ((4 * u₀).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  -- RHS as a sum over the window
  set C : ℕ → Prop := fun n => X0 z₀ R mAP ≤ (G : ℝ) * n ∧ (G : ℝ) * n ≤ X0 z₀ R mAP + H mAP R
  have hRHS : Sig y₁ u₀ z₀ R mAP ((Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) =
      ∑ n ∈ ((win z₀).filter fun n => n ≡ Z' [MOD M']).filter C, w' y₁ u₀ z₀ mAP n := by
    unfold Sig
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Set.indicator_apply]
    have hiff : (G : ℝ) * n / X0 z₀ R mAP ∈ Set.Icc 1 (1 + δ1 z₀ R mAP) ↔ C n := by
      simp only [Set.mem_Icc, C, δ1]
      rw [le_div_iff₀ hX0, div_le_iff₀ hX0, one_mul, add_mul, one_mul, div_mul_cancel₀ _ hX0.ne']
    by_cases hc : C n
    · rw [ite_eq_left (hiff.2 hc), ite_eq_left hc]; simp
    · rw [ite_eq_right (fun h => hc (hiff.1 h)), ite_eq_right hc]; simp
  rw [hLHS, hRHS]
  have hMz : (0 : ℤ) < M' := by exact_mod_cast hM0
  have hGz : (0 : ℝ) < G := by exact_mod_cast hG0
  -- `Z' + M' t > 0` on the window
  have hpos' : ∀ t ∈ Finset.Icc (-(R : ℤ)) R, (0 : ℤ) < Z' + M' * t := by
    intro t ht
    have h1 := (hpos t ht).1
    have h2 : (0 : ℝ) < ((G : ℤ) * (Z' + M' * t) : ℤ) := by
      rw [hkey]; exact lt_of_lt_of_le hX0 h1
    have h3 : (0 : ℤ) < (G : ℤ) * (Z' + M' * t) := by exact_mod_cast h2
    exact pos_of_mul_pos_right h3 (by positivity)
  refine Finset.sum_nbij' (fun t => (Z' + M' * t).toNat) (fun n => ((n : ℤ) - Z') / M')
    ?_ ?_ ?_ ?_ ?_
  · -- maps to
    intro t ht
    have hp := hpos' t ht
    have hn : (((Z' + M' * t).toNat : ℕ) : ℤ) = Z' + M' * t := Int.toNat_of_nonneg hp.le
    have hGn : (G : ℝ) * (((Z' + M' * t).toNat : ℕ) : ℝ) = ((z₀ + mAP * t : ℤ) : ℝ) := by
      have : (G : ℤ) * (((Z' + M' * t).toNat : ℕ) : ℤ) = z₀ + mAP * t := by rw [hn]; exact hkey t
      exact_mod_cast this
    simp only [Finset.mem_coe, Finset.mem_filter, win, Finset.mem_Icc, C]
    refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_, ?_⟩
    · -- `n ≤ 2 z₀`
      have h1 := (hpos t ht).2
      rw [hXH] at h1
      have h2 : ((G * (Z' + M' * t).toNat : ℕ) : ℝ) ≤ 2 * z₀ := by push_cast; rw [hGn]; linarith
      have h3 : G * (Z' + M' * t).toNat ≤ 2 * z₀ := by exact_mod_cast h2
      nlinarith
    · -- congruence
      rw [Nat.modEq_iff_dvd]
      rw [hn]; exact ⟨-t, by ring⟩
    · rw [hGn]; exact (hpos t ht).1
    · rw [hGn]; exact (hpos t ht).2
  · -- maps back
    intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, win, Finset.mem_Icc, C] at hn
    obtain ⟨⟨-, hmod⟩, hc1, hc2⟩ := hn
    rw [Nat.modEq_iff_dvd] at hmod
    obtain ⟨k, hk⟩ := hmod
    have hk' : ((n : ℤ) - Z') / M' = -k := by
      rw [show (n : ℤ) - Z' = M' * (-k) by linarith, Int.mul_ediv_cancel_left _ hMz.ne']
    rw [hk']
    have hnk : (n : ℤ) = Z' + M' * (-k) := by linarith
    have hGn : ((G : ℝ) * n) = ((z₀ + mAP * (-k) : ℤ) : ℝ) := by
      rw [← hkey, ← hnk]; push_cast; ring
    push_cast at hGn
    rw [hX0'] at hc1
    rw [hXH] at hc2
    have hm' : (0 : ℝ) < mAP := by exact_mod_cast hm0
    simp only [Finset.mem_coe, Finset.mem_Icc]
    constructor
    · have : (-(R : ℝ)) ≤ (-k : ℤ) := by push_cast; nlinarith
      exact_mod_cast this
    · have : ((-k : ℤ) : ℝ) ≤ R := by push_cast; nlinarith
      exact_mod_cast this
  · intro t ht
    have hp := hpos' t ht
    rw [Int.toNat_of_nonneg hp.le, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hMz.ne']
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter] at hn
    have hmod := hn.1.2
    rw [Nat.modEq_iff_dvd] at hmod
    obtain ⟨k, hk⟩ := hmod
    rw [show (n : ℤ) - Z' = M' * (-k) by linarith, Int.mul_ediv_cancel_left _ hMz.ne']
    rw [show (Z' : ℤ) + M' * (-k) = n by linarith]
    simp
  · intro t ht
    have hp := hpos' t ht
    have hn : (((Z' + M' * t).toNat : ℕ) : ℤ) = Z' + M' * t := Int.toNat_of_nonneg hp.le
    have hcop : Nat.Coprime (Z' + M' * t).toNat M' := by
      have hmod : (Z' + M' * t).toNat ≡ Z' [MOD M'] := by
        rw [Nat.modEq_iff_dvd, hn]; exact ⟨-t, by ring⟩
      unfold Nat.Coprime; rw [Nat.ModEq.gcd_eq hmod]; exact hcopZ
    rw [w'_eq_weight hG0 hy2 hcop]
    congr 2
    have : ((G * (Z' + M' * t).toNat : ℕ) : ℤ) = z₀ + mAP * t := by
      push_cast; rw [hn]; exact hkey t
    rw [← this, Int.toNat_natCast]


/-! ### Early helpers -/

namespace APAsymp

theorem w'_coprime {y₁ u₀ z₀ mAP n : ℕ} (h : w' y₁ u₀ z₀ mAP n ≠ 0) :
    Nat.Coprime n (m' z₀ mAP) := by
  unfold w' at h
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero (by exact_mod_cast h))
  simp only [redReps, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hx
  obtain ⟨⟨-, hp⟩, hc, rfl⟩ := hx
  refine Nat.Coprime.mul_left hc (Nat.Coprime.prod_left fun i _ => ?_)
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 (hp i)
  exact (Nat.Prime.coprime_iff_not_dvd (Weight.mem_primes.1 hp1).1).2 hp2



theorem nubarRed_le_nubar (X₀ H : ℝ) (hH : 0 ≤ H) (y₁ u₀ m : ℕ) :
    nubarRed X₀ H y₁ u₀ m ≤ nubar X₀ H y₁ u₀ := by
  unfold nubarRed nubar
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    unfold redTuples at hp
    unfold primeTuples
    rw [Fintype.mem_piFinset] at hp ⊢
    intro i
    exact (Finset.mem_filter.1 (hp i)).1
  · intro p _ _
    positivity

end APAsymp

/-! ### Counting infrastructure for the tuple sums (principal and heavy terms) -/

namespace APAsymp

/-- `2 g_AP < y₁` (`g_AP ≤ y₁^{3/10}` and `y₁ ≥ 1024`). -/
theorem two_g_lt {P : Params} (hP : P.Spec) (hL : LargeN P.N) {y₁ u₀ z₀ R mAP : ℕ}
    (hA : APAsympHyp P y₁ u₀ z₀ R mAP) : 2 * g z₀ mAP < y₁ := by
  obtain ⟨⟨hadm, -, hgy, -⟩, -, -, -, -⟩ := hA
  obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
  have hl := hL.lam
  have hBy := hadm.1
  have hy : (1024 : ℝ) ≤ y₁ := by
    refine le_trans ?_ hBy
    rw [rpow_def_of_pos hB0]
    have h2 : (1024 : ℝ) ≤ exp 10 := by
      have : exp 10 = exp 1 ^ 10 := by rw [← exp_nat_mul]; norm_num
      rw [this]
      calc (1024 : ℝ) = 2 ^ 10 := by norm_num
        _ ≤ exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) _
    exact h2.trans (exp_le_exp.2 (by linarith))
  have hy0 : (0 : ℝ) ≤ y₁ := by linarith
  have hsplit : (y₁ : ℝ) = (y₁ : ℝ) ^ ((3 : ℝ) / 10) * (y₁ : ℝ) ^ ((7 : ℝ) / 10) := by
    rw [← rpow_add (by linarith)]; norm_num
  have h7 : (128 : ℝ) ≤ (y₁ : ℝ) ^ ((7 : ℝ) / 10) := by
    have : (1024 : ℝ) ^ ((7 : ℝ) / 10) = 128 := by
      rw [show (1024 : ℝ) = 2 ^ (10 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
    rw [← this]; exact rpow_le_rpow (by norm_num) hy (by norm_num)
  have h3 : 0 < (y₁ : ℝ) ^ ((3 : ℝ) / 10) := rpow_pos_of_pos (by linarith) _
  have hGr : (g z₀ mAP : ℝ) ≤ (y₁ : ℝ) ^ ((3 : ℝ) / 10) := hgy
  have : (2 * g z₀ mAP : ℝ) < y₁ := by nlinarith
  exact_mod_cast this

/-- `{k ∈ I′ : gcd(k, m′) = 1, ℓ ≤ k ≤ h}`. -/
noncomputable def Kwin (y₁ g m : ℕ) (ℓ h : ℝ) : Finset ℕ :=
  (redIntsCop y₁ g m).filter fun k => ℓ ≤ (k : ℝ) ∧ (k : ℝ) ≤ h

theorem mem_redIntsCop_iff {y₁ g m k : ℕ} (hg : 0 < g) :
    k ∈ redIntsCop y₁ g m ↔
      (y₁ : ℝ) / (2 * g) < k ∧ (k : ℝ) ≤ (y₁ : ℝ) / g ∧ Nat.Coprime k m := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  simp only [redIntsCop, redInts, Finset.mem_filter, Finset.mem_Icc]
  rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * g), le_div_iff₀ hgR]
  constructor
  · rintro ⟨⟨⟨-, -⟩, h1, h2⟩, h3⟩
    refine ⟨?_, ?_, h3⟩
    · have : (y₁ : ℝ) < 2 * g * k := by exact_mod_cast h1
      linarith
    · have : ((g * k : ℕ) : ℝ) ≤ y₁ := by exact_mod_cast h2
      push_cast at this; linarith
  · rintro ⟨h1, h2, h3⟩
    have h1' : y₁ < 2 * g * k := by
      have : (y₁ : ℝ) < 2 * g * k := by linarith
      exact_mod_cast this
    have h2' : g * k ≤ y₁ := by
      have : ((g * k : ℕ) : ℝ) ≤ y₁ := by push_cast; linarith
      exact_mod_cast this
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at h1'
      · exact h
    refine ⟨⟨⟨hk1, ?_⟩, h1', h2'⟩, h3⟩
    calc k ≤ g * k := Nat.le_mul_of_pos_left k hg
      _ ≤ y₁ := h2'

theorem mem_Kwin_iff {y₁ g m : ℕ} (hg : 0 < g) {ℓ h : ℝ} (k : ℕ) :
    k ∈ Kwin y₁ g m ℓ h ↔ (k : ℤ) ∈ (intsIn (decide ((y₁ : ℝ) / (2 * g) < ℓ))
      (max ℓ ((y₁ : ℝ) / (2 * g))) (min h ((y₁ : ℝ) / g))).filter
        (fun n => Int.gcd n m = 1) := by
  classical
  have hgcd : Int.gcd (k : ℤ) m = 1 ↔ Nat.Coprime k m := by
    rw [Int.gcd_natCast_natCast]
  simp only [Kwin, Finset.mem_filter, mem_redIntsCop_iff hg, mem_intsIn, hgcd, Int.cast_natCast,
    le_min_iff]
  by_cases hc : (y₁ : ℝ) / (2 * g) < ℓ
  · have hd : decide ((y₁ : ℝ) / (2 * g) < ℓ) = true := decide_eq_true hc
    rw [ite_eq_left hd, max_eq_left hc.le]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
      exact ⟨⟨h4, h5, h2⟩, h3⟩
    · rintro ⟨⟨h4, h5, h2⟩, h3⟩
      exact ⟨⟨lt_of_lt_of_le hc h4, h2, h3⟩, h4, h5⟩
  · have hc' : ℓ ≤ (y₁ : ℝ) / (2 * g) := not_lt.1 hc
    have hnc : ¬ (decide ((y₁ : ℝ) / (2 * g) < ℓ) = true) := by simp [hc]
    rw [ite_eq_right hnc, max_eq_right hc']
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
      exact ⟨⟨h1, h5, h2⟩, h3⟩
    · rintro ⟨⟨h1, h5, h2⟩, h3⟩
      exact ⟨⟨h1, h2, h3⟩, le_trans hc' h1.le, h5⟩

/-- Sums over `Kwin` are sums over the integers of Lemma 3.3 (`intsIn`). -/
theorem Kwin_sum {y₁ g m : ℕ} (hg : 0 < g) {ℓ h : ℝ} (F : ℤ → ℂ) :
    ∑ k ∈ Kwin y₁ g m ℓ h, F (k : ℤ) =
      ∑ n ∈ (intsIn (decide ((y₁ : ℝ) / (2 * g) < ℓ)) (max ℓ ((y₁ : ℝ) / (2 * g)))
        (min h ((y₁ : ℝ) / g))).filter (fun n => Int.gcd n m = 1), F n := by
  classical
  have hc0 : (0 : ℝ) ≤ (y₁ : ℝ) / (2 * g) := by positivity
  refine Finset.sum_bij (fun k _ => (k : ℤ)) (fun k hk => (mem_Kwin_iff hg k).1 hk)
    ?_ ?_ ?_
  · intro a _ b _ hab; exact_mod_cast hab
  · intro z hz
    have hz1 := (mem_intsIn _ _ _ z).1 (Finset.mem_filter.1 hz).1
    have hpos : 0 ≤ z := by
      have h1 : (0 : ℝ) ≤ (z : ℝ) := by
        by_cases hcl : decide ((y₁ : ℝ) / (2 * g) < ℓ) = true
        · rw [ite_eq_left hcl] at hz1
          exact le_trans (le_trans hc0 (le_max_right _ _)) hz1.1
        · rw [ite_eq_right hcl] at hz1
          exact le_trans (le_trans hc0 (le_max_right _ _)) hz1.1.le
      exact_mod_cast h1
    refine ⟨z.toNat, ?_, Int.toNat_of_nonneg hpos⟩
    rw [mem_Kwin_iff hg, Int.toNat_of_nonneg hpos]
    exact hz
  · intro k _; rfl

/-- **Lemma 3.3(1) on a window of `I′`** (principal-term count). -/
theorem Kwin_count {y₁ g m : ℕ} (hg : 0 < g) (hm : 1 ≤ m) {ℓ h z : ℝ} {ℓ0 : ℕ} (hℓ : 0 ≤ ℓ)
    (hz : 16 ≤ z) (hℓ0 : 8 * log (log z) ≤ ℓ0) :
    |((Kwin y₁ g m ℓ h).card : ℝ) - (Nat.totient m : ℝ) / m *
        max 0 (min h ((y₁ : ℝ) / g) - max ℓ ((y₁ : ℝ) / (2 * g)))| ≤
      (2 * omega m / z + 2 * exp (-(ℓ0 : ℝ))) *
        max 0 (min h ((y₁ : ℝ) / g) - max ℓ ((y₁ : ℝ) / (2 * g))) + 2 * z ^ (2 * ℓ0) +
          omega m := by
  classical
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hc0 : (0 : ℝ) ≤ (y₁ : ℝ) / (2 * g) := by positivity
  have hα0 : 0 ≤ max ℓ ((y₁ : ℝ) / (2 * g)) := le_trans hℓ (le_max_left _ _)
  have hcard : ((Kwin y₁ g m ℓ h).card : ℝ) =
      (((intsIn (decide ((y₁ : ℝ) / (2 * g) < ℓ)) (max ℓ ((y₁ : ℝ) / (2 * g)))
        (min h ((y₁ : ℝ) / g))).filter (fun n => Int.gcd n m = 1)).card : ℝ) := by
    have := Kwin_sum (y₁ := y₁) (m := m) hg (ℓ := ℓ) (h := h) (fun _ => (1 : ℂ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this
  rcases le_or_gt (max ℓ ((y₁ : ℝ) / (2 * g))) (min h ((y₁ : ℝ) / g)) with hαβ | hαβ
  · have h3 := lemma_3_3_1 z ℓ0 m (decide ((y₁ : ℝ) / (2 * g) < ℓ))
      (max ℓ ((y₁ : ℝ) / (2 * g))) (min h ((y₁ : ℝ) / g)) hz hℓ0 hm hα0 hαβ
    rw [hcard, max_eq_right (sub_nonneg.2 hαβ)]
    exact h3
  · have hempty : (intsIn (decide ((y₁ : ℝ) / (2 * g) < ℓ)) (max ℓ ((y₁ : ℝ) / (2 * g)))
        (min h ((y₁ : ℝ) / g))).filter (fun n => Int.gcd n m = 1) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
      have hn1 := (mem_intsIn _ _ _ n).1 (Finset.mem_filter.1 hn).1
      by_cases hcl : decide ((y₁ : ℝ) / (2 * g) < ℓ) = true
      · rw [ite_eq_left hcl] at hn1; linarith [hn1.1, hn1.2]
      · rw [ite_eq_right hcl] at hn1; linarith [hn1.1, hn1.2]
    have hz0 : (0 : ℝ) < z := by linarith
    have h1 : (0 : ℝ) ≤ z ^ (2 * ℓ0) := pow_nonneg hz0.le _
    have h2 : (0 : ℝ) ≤ (omega m : ℝ) := Nat.cast_nonneg _
    rw [hcard, hempty, max_eq_left (by linarith)]
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
    linarith

/-- **Lemma 3.3(2) on a window of `I′`** (heavy-character count). -/
theorem Kwin_chi (hPV : PolyaVinogradov) {y₁ g m : ℕ} (hg : 0 < g) (hm : 1 ≤ m) {ℓ h z : ℝ}
    {ℓ0 : ℕ} (hℓ : 0 ≤ ℓ) (hz : 16 ≤ z) (hℓ0 : 8 * log (log z) ≤ ℓ0) {r : ℕ}
    (χ : DirichletCharacter ℂ r) (hr : 1 < r) (hχ : χ.IsPrimitive) (hrm : r ∣ m) :
    ‖∑ k ∈ Kwin y₁ g m ℓ h, χ (k : ZMod r)‖ ≤
      (omega m / z + exp (-(ℓ0 : ℝ))) *
        max 0 (min h ((y₁ : ℝ) / g) - max ℓ ((y₁ : ℝ) / (2 * g))) +
        z ^ (2 * ℓ0) * sqrt r * log r + z ^ (2 * ℓ0) + omega m := by
  classical
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hc0 : (0 : ℝ) ≤ (y₁ : ℝ) / (2 * g) := by positivity
  have hα0 : 0 ≤ max ℓ ((y₁ : ℝ) / (2 * g)) := le_trans hℓ (le_max_left _ _)
  have hz0 : (0 : ℝ) < z := by linarith
  have hsum : ∑ k ∈ Kwin y₁ g m ℓ h, χ (k : ZMod r) =
      ∑ n ∈ (intsIn (decide ((y₁ : ℝ) / (2 * g) < ℓ)) (max ℓ ((y₁ : ℝ) / (2 * g)))
        (min h ((y₁ : ℝ) / g))).filter (fun n => Int.gcd n m = 1), χ (n : ZMod r) := by
    have := Kwin_sum (y₁ := y₁) (m := m) hg (ℓ := ℓ) (h := h) (fun n : ℤ => χ (n : ZMod r))
    simpa only [Int.cast_natCast] using this
  rcases le_or_gt (max ℓ ((y₁ : ℝ) / (2 * g))) (min h ((y₁ : ℝ) / g)) with hαβ | hαβ
  · have h3 := lemma_3_3_2 hPV z ℓ0 m (decide ((y₁ : ℝ) / (2 * g) < ℓ))
      (max ℓ ((y₁ : ℝ) / (2 * g))) (min h ((y₁ : ℝ) / g)) hz hℓ0 hm hα0 hαβ r χ hr hχ hrm
    rw [hsum, max_eq_right (sub_nonneg.2 hαβ)]
    exact h3
  · have hempty : (intsIn (decide ((y₁ : ℝ) / (2 * g) < ℓ)) (max ℓ ((y₁ : ℝ) / (2 * g)))
        (min h ((y₁ : ℝ) / g))).filter (fun n => Int.gcd n m = 1) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
      have hn1 := (mem_intsIn _ _ _ n).1 (Finset.mem_filter.1 hn).1
      by_cases hcl : decide ((y₁ : ℝ) / (2 * g) < ℓ) = true
      · rw [ite_eq_left hcl] at hn1; linarith [hn1.1, hn1.2]
      · rw [ite_eq_right hcl] at hn1; linarith [hn1.1, hn1.2]
    rw [hsum, hempty, Finset.sum_empty, norm_zero]
    have hr0 : (0 : ℝ) ≤ log r := Real.log_nonneg (by exact_mod_cast hr.le)
    have h1 : 0 ≤ (omega m / z + exp (-(ℓ0 : ℝ))) *
        max 0 (min h ((y₁ : ℝ) / g) - max ℓ ((y₁ : ℝ) / (2 * g))) :=
      mul_nonneg (add_nonneg (div_nonneg (Nat.cast_nonneg _) hz0.le) (exp_pos _).le)
        (le_max_left _ _)
    have h3 : 0 ≤ z ^ (2 * ℓ0) := pow_nonneg hz0.le _
    have h2 : 0 ≤ z ^ (2 * ℓ0) * sqrt r * log r :=
      mul_nonneg (mul_nonneg h3 (Real.sqrt_nonneg _)) hr0
    have h4 : (0 : ℝ) ≤ omega m := Nat.cast_nonneg _
    linarith

theorem win_iff {g P k : ℕ} {X0' : ℝ} (hX : 0 < X0') (hg : 0 < g) (hP : 0 < P) (lo hi : ℝ) :
    ((g : ℝ) * ((k * P : ℕ) : ℝ) / X0' ∈ Set.Icc lo hi) ↔
      (lo * X0' / (g * P) ≤ (k : ℝ) ∧ (k : ℝ) ≤ hi * X0' / (g * P)) := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hq : (0 : ℝ) < (g : ℝ) * P := mul_pos hgR hPR
  have e : (g : ℝ) * ((k * P : ℕ) : ℝ) = (k : ℝ) * (g * P) := by push_cast; ring
  rw [Set.mem_Icc, e, le_div_iff₀ hX, div_le_iff₀ hX, div_le_iff₀ hq, le_div_iff₀ hq]

/-- The window of `P(y₁)`-tuple counts: `|{k ∈ I′ : lo ≤ g P k / X₀ ≤ hi}|`. -/
theorem sum_indicator_Icc {y₁ g m : ℕ} {X0' : ℝ} (hX : 0 < X0') (hg : 0 < g) {P : ℕ}
    (hP : 0 < P) (lo hi : ℝ) :
    ∑ k ∈ redIntsCop y₁ g m, (Set.Icc lo hi).indicator (1 : ℝ → ℝ)
        ((g : ℝ) * ((k * P : ℕ) : ℝ) / X0') =
      ((Kwin y₁ g m (lo * X0' / (g * P)) (hi * X0' / (g * P))).card : ℝ) := by
  classical
  have hiff : ∀ k : ℕ, ((g : ℝ) * ((k * P : ℕ) : ℝ) / X0' ∈ Set.Icc lo hi) ↔
      (lo * X0' / (g * P) ≤ (k : ℝ) ∧ (k : ℝ) ≤ hi * X0' / (g * P)) := fun k =>
    win_iff hX hg hP lo hi
  calc ∑ k ∈ redIntsCop y₁ g m, (Set.Icc lo hi).indicator (1 : ℝ → ℝ)
        ((g : ℝ) * ((k * P : ℕ) : ℝ) / X0')
      = ∑ k ∈ redIntsCop y₁ g m, (if (lo * X0' / (g * P) ≤ (k : ℝ) ∧
          (k : ℝ) ≤ hi * X0' / (g * P)) then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Set.indicator_apply, Pi.one_apply]
        exact if_congr (hiff k) rfl rfl
    _ = _ := by rw [Finset.sum_boole] <;> rfl

/-- The window length, rescaled: `max 0 (min (b/(gP)) (y₁/g) − max (a/(gP)) (y₁/(2g))) =
max 0 (min b (y₁P) − max a (y₁P/2)) / (gP)`. -/
theorem win_len {y₁ g P : ℕ} (hg : 0 < g) (hP : 0 < P) (a b : ℝ) :
    max 0 (min (b / (g * P)) ((y₁ : ℝ) / g) - max (a / (g * P)) ((y₁ : ℝ) / (2 * g))) =
      max 0 (min b (y₁ * P) - max a (y₁ * P / 2)) / (g * P) := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hq : (0 : ℝ) < (g : ℝ) * P := mul_pos hgR hPR
  have e1 : (y₁ : ℝ) / g = (y₁ * P) / (g * P) := (mul_div_mul_right _ _ hPR.ne').symm
  have e2 : (y₁ : ℝ) / (2 * g) = (y₁ * P / 2) / (g * P) := by
    field_simp
  rw [e1, e2, min_div_div_right hq.le, max_div_div_right hq.le, ← sub_div]
  have := max_div_div_right hq.le 0 (min b (y₁ * P) - max a (y₁ * P / 2))
  rwa [zero_div] at this

/-- `ψ`-sum over `ℕ` as a sum over prime tuples, for `χ = 1` (the principal character). -/
theorem Mψ_eq_tuples (y₁ u₀ z₀ R mAP : ℕ) (hm : 0 < mAP) (hX : 0 < X0 z₀ R mAP)
    (hXz : X0 z₀ R mAP ≤ z₀) (ψ : ℝ → ℝ) (hψ : ∀ u, 0 < u → ψ u ≠ 0 → u ≤ 2) :
    Mψ y₁ u₀ z₀ R mAP ψ =
      ∑ p ∈ redTuples y₁ u₀ (m' z₀ mAP), ∑ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
        ψ ((g z₀ mAP : ℝ) * ((k * ∏ i, p i : ℕ) : ℝ) / X0 z₀ R mAP) := by
  classical
  have hm' : 0 < m' z₀ mAP := m'_pos hm
  haveI : NeZero (m' z₀ mAP) := ⟨hm'.ne'⟩
  have hM : (Mψ y₁ u₀ z₀ R mAP ψ : ℂ) = Sχ y₁ u₀ z₀ R mAP 1 ψ := by
    unfold Mψ Sχ; push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hw : w' y₁ u₀ z₀ mAP n = 0
    · simp [hw]
    · have hun : IsUnit (n : ZMod (m' z₀ mAP)) :=
        (ZMod.isUnit_iff_coprime n (m' z₀ mAP)).2 (w'_coprime hw)
      rw [MulChar.one_apply hun, mul_one]
  have h1 := Sχ_eq_tuples y₁ u₀ z₀ R mAP hm hX hXz 1 ψ hψ
  have hone : ∀ p ∈ redTuples y₁ u₀ (m' z₀ mAP), ∀ k ∈ redIntsCop y₁ (g z₀ mAP) (m' z₀ mAP),
      (1 : DirichletCharacter ℂ (m' z₀ mAP)) ((k * ∏ i, p i : ℕ) : ZMod (m' z₀ mAP)) = 1 := by
    intro p hp k hk
    have hkc : Nat.Coprime k (m' z₀ mAP) := (Finset.mem_filter.1 hk).2
    have hpc : Nat.Coprime (∏ i, p i) (m' z₀ mAP) := by
      refine Nat.Coprime.prod_left fun i _ => ?_
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 (Fintype.mem_piFinset.1 hp i)
      exact (Nat.Prime.coprime_iff_not_dvd (Weight.mem_primes.1 hp1).1).2 hp2
    have hun : IsUnit ((k * ∏ i, p i : ℕ) : ZMod (m' z₀ mAP)) :=
      (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.mul_left hkc hpc)
    exact MulChar.one_apply hun
  apply Complex.ofReal_injective
  rw [hM, h1]
  simp only [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun k hk => ?_
  rw [hone p hp k hk, one_mul]

end APAsymp

/-! ### Numerical and analytic helpers for the principal and heavy steps -/

namespace APAsymp

/-- No primitive character has conductor `2`. -/
theorem prim_ne_two {r : ℕ} (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) (hr : r = 2) :
    False := by
  subst hr
  have h1 : χ = 1 := by
    refine MulChar.ext' fun a => ?_
    by_cases ha : IsUnit a
    · obtain ⟨u, rfl⟩ := ha
      rw [show u = 1 from Subsingleton.elim u 1]
      simp
    · rw [MulChar.map_nonunit χ ha, MulChar.map_nonunit 1 ha]
  have h2 : DirichletCharacter.conductor χ = 1 := by
    rw [h1]; exact DirichletCharacter.conductor_one
  have h3 : DirichletCharacter.conductor χ = 2 := hχ
  omega

theorem exp_two_ge : (4 : ℝ) ≤ exp 2 := by
  have h : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
  rw [h]
  calc (4 : ℝ) ≤ 2.7 ^ 2 := by norm_num
    _ ≤ exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) two_point_seven_le_exp_one 2

theorem exp_seven_ge : (1000 : ℝ) ≤ exp 7 := by
  have h : exp 7 = exp 1 ^ 7 := by rw [← exp_nat_mul]; norm_num
  rw [h]
  calc (1000 : ℝ) ≤ 2.7 ^ 7 := by norm_num
    _ ≤ exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) two_point_seven_le_exp_one 7

theorem exp_four_ge : (41 : ℝ) ≤ exp 4 := by
  have h : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
  rw [h]
  calc (41 : ℝ) ≤ 2.7 ^ 4 := by norm_num
    _ ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) two_point_seven_le_exp_one 4

/-- `4 ln N ≤ e^{5 (ln ln N)²}` and `96 ln N ≤ e^{(ln ln N)²}`. -/
theorem lnN_le_exp {P : Params} (hL : LargeN P.N) :
    4 * log (P.N : ℝ) ≤ exp (5 * P.llN ^ 2) ∧ 1000 * log (P.N : ℝ) ≤ exp (P.llN ^ 2) := by
  have hll := hL.loglog
  have hL0 : 0 < log (P.N : ℝ) := by have := hL.logN; linarith
  have hlogN : log (P.N : ℝ) = exp (log (log (P.N : ℝ))) := (exp_log hL0).symm
  have hsq : log (log (P.N : ℝ)) + 7 ≤ P.llN ^ 2 := by
    unfold Params.llN; nlinarith
  constructor
  · calc 4 * log (P.N : ℝ) = 4 * exp (log (log (P.N : ℝ))) := by rw [← hlogN]
      _ ≤ exp 2 * exp (log (log (P.N : ℝ))) :=
          mul_le_mul_of_nonneg_right exp_two_ge (exp_pos _).le
      _ = exp (2 + log (log (P.N : ℝ))) := (exp_add _ _).symm
      _ ≤ exp (5 * P.llN ^ 2) := exp_le_exp.2 (by nlinarith)
  · calc 1000 * log (P.N : ℝ) = 1000 * exp (log (log (P.N : ℝ))) := by rw [← hlogN]
      _ ≤ exp 7 * exp (log (log (P.N : ℝ))) :=
          mul_le_mul_of_nonneg_right exp_seven_ge (exp_pos _).le
      _ = exp (7 + log (log (P.N : ℝ))) := (exp_add _ _).symm
      _ ≤ exp (P.llN ^ 2) := exp_le_exp.2 (by linarith)

/-- Facts on `z = ⌈e^{40(ln ln N)²}⌉` and `ℓ₀ = ⌈35(ln ln N)²⌉` (PDF p. 22). -/
theorem z_facts {P : Params} (hL : LargeN P.N) :
    16 ≤ ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ∧
    8 * log (log ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ)) ≤ ((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ) ∧
    exp (40 * P.llN ^ 2) ≤ ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ∧
    35 * P.llN ^ 2 ≤ ((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ) := by
  have h1 := one_le_llN_sq hL
  have hz_ge : exp (40 * P.llN ^ 2) ≤ ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hl_ge : 35 * P.llN ^ 2 ≤ ((⌈35 * P.llN ^ 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hz16 : (16 : ℝ) ≤ ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) := by
    have := add_one_le_exp (40 * P.llN ^ 2)
    linarith
  refine ⟨hz16, ?_, hz_ge, hl_ge⟩
  have hzpos : (0 : ℝ) < ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) := by linarith
  have hz_le : ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ≤ exp (41 * P.llN ^ 2) := by
    have := (Nat.ceil_lt_add_one (exp_pos (40 * P.llN ^ 2)).le).le
    have h2 : exp (41 * P.llN ^ 2) = exp (40 * P.llN ^ 2) * exp (P.llN ^ 2) := by
      rw [← exp_add]; congr 1; ring
    have h3 : P.llN ^ 2 + 1 ≤ exp (P.llN ^ 2) := add_one_le_exp _
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left h3 (exp_pos (40 * P.llN ^ 2)).le,
      mul_nonneg (exp_pos (40 * P.llN ^ 2)).le (by linarith : (0 : ℝ) ≤ P.llN ^ 2 - 1)]
  have hlz : log ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ≤ 41 * P.llN ^ 2 := by
    calc log ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ≤ log (exp (41 * P.llN ^ 2)) :=
          Real.log_le_log hzpos hz_le
      _ = 41 * P.llN ^ 2 := Real.log_exp _
  have hlz0 : 0 < log ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) := Real.log_pos (by linarith)
  have h2 : log (log ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ)) ≤ log (41 * P.llN ^ 2) :=
    Real.log_le_log hlz0 hlz
  have h3 : log (41 * P.llN ^ 2) = log 41 + log (P.llN ^ 2) :=
    Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < P.llN ^ 2).ne'
  have h4 : log (41 : ℝ) ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; exact exp_four_ge
  have h5 : log (P.llN ^ 2) ≤ P.llN ^ 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
  linarith

/-- `ω/z ≤ ½ e^{−35(ln ln N)²}` for `ω ≤ 2 ln N` (`z ≥ e^{40(ln ln N)²}`). -/
theorem z_coef {P : Params} (hL : LargeN P.N) {w : ℝ} (hw : w ≤ 2 * log (P.N : ℝ)) :
    w / ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ≤ (1 / 2) * exp (-35 * P.llN ^ 2) := by
  obtain ⟨hz16, -, hz_ge, -⟩ := z_facts hL
  have hz0 : (0 : ℝ) < ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) := by linarith
  have hb := (lnN_le_exp hL).1
  rw [div_le_iff₀ hz0]
  have e : exp (-35 * P.llN ^ 2) * exp (40 * P.llN ^ 2) = exp (5 * P.llN ^ 2) := by
    rw [← exp_add]; congr 1; ring
  have h1 := mul_le_mul_of_nonneg_left hz_ge (exp_pos (-35 * P.llN ^ 2)).le
  nlinarith [h1, e, hb]

/-- `z^{2ℓ₀} ≥ e^{40 (ln ln N)²}`. -/
theorem zc_ge {P : Params} (hL : LargeN P.N) : exp (40 * P.llN ^ 2) ≤ zc P := by
  obtain ⟨hz16, -, hz_ge, -⟩ := z_facts hL
  have hz1 : (1 : ℝ) ≤ ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) := by linarith
  have h2 : 1 ≤ 2 * ⌈35 * P.llN ^ 2⌉₊ := by
    have : 1 ≤ ⌈35 * P.llN ^ 2⌉₊ := by
      rw [Nat.one_le_ceil_iff]; have := one_le_llN_sq hL; linarith
    omega
  unfold zc
  calc exp (40 * P.llN ^ 2) ≤ ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) := hz_ge
    _ = ((⌈exp (40 * P.llN ^ 2)⌉₊ : ℕ) : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ hz1 h2

/-- **Abel summation against a smooth cutoff** with total variation `2`: if the partial sums of
`c'` are bounded by `M` on `[1/2, b]`, then `|∑_k ψ(cc·k) c'_k| ≤ 3M`. -/
theorem abel_psi {ψ : ℝ → ℝ} (hcd : ContDiffOn ℝ 1 ψ (Set.Ioi 0))
    (hr : ∀ u : ℝ, 0 < u → ψ u ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∫ u in Set.Ioi (0 : ℝ), |deriv ψ u| = 2) {cc : ℝ} (hcc : 0 < cc)
    (c' : ℕ → ℂ) (hc0 : c' 0 = 0) {b M : ℝ} (hb : 1 / 2 ≤ b)
    (hM : ∀ t ∈ Set.Icc (1 / 2 : ℝ) b, ‖∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k‖ ≤ M) :
    ‖∑ k ∈ Finset.Ioc 0 ⌊b⌋₊, (ψ (cc * k) : ℂ) * c' k‖ ≤ 3 * M := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM (1 / 2) ⟨le_rfl, hb⟩)
  have hvi : MeasureTheory.IntegrableOn (fun u : ℝ => |deriv ψ u|) (Set.Ioi 0) := by
    by_contra hnot
    have h0 := MeasureTheory.integral_undef hnot
    have : (2 : ℝ) = 0 := hv.symm.trans h0
    norm_num at this
  have hψd : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ ψ x := fun x hx =>
    (hcd.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hx)
  obtain ⟨f, hfe⟩ : ∃ f : ℝ → ℂ, f = fun u : ℝ => ((ψ (cc * u) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hf_cd : ContDiffOn ℝ 1 f (Set.Ioi 0) := by
    have h1 : ContDiffOn ℝ 1 (fun u : ℝ => ψ (cc * u)) (Set.Ioi 0) :=
      hcd.comp (f := fun u : ℝ => cc * u) (contDiffOn_const.mul contDiffOn_id)
        (fun u hu => mul_pos hcc hu)
    rw [hfe]
    refine (Complex.ofRealCLM.contDiff.comp_contDiffOn h1).congr ?_
    intro u _
    simp
  have hf_diff : ∀ t ∈ Set.Icc (1 / 2 : ℝ) b, DifferentiableAt ℝ f t := fun t ht =>
    (hf_cd.differentiableOn one_ne_zero).differentiableAt
      (Ioi_mem_nhds (by linarith [ht.1]))
  have hf_dc : ContinuousOn (deriv f) (Set.Ioi 0) :=
    hf_cd.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc (1 / 2 : ℝ) b) :=
    (hf_dc.mono (fun t ht => show (0 : ℝ) < t by linarith [ht.1])).integrableOn_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c' (f := f) (a := 1 / 2) (b := b)
    (by norm_num) hb hf_diff hf_int
  have hfl : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.2 (by norm_num)
  rw [hfl, Finset.Icc_self, Finset.sum_singleton, hc0, mul_zero, sub_zero] at habel
  have habel' : ∑ k ∈ Finset.Ioc 0 ⌊b⌋₊, (ψ (cc * k) : ℂ) * c' k =
      f b * (∑ k ∈ Finset.Icc 0 ⌊b⌋₊, c' k) -
        ∫ t in Set.Ioc (1 / 2 : ℝ) b, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k := by
    subst hfe
    exact habel
  -- the derivative of `f`
  have hderivnorm : ∀ t : ℝ, 0 < t → ‖deriv f t‖ = cc * |deriv ψ (cc * t)| := by
    intro t ht
    have e1 : deriv (fun u : ℝ => ((ψ (cc * u) : ℝ) : ℂ)) t =
        cc • deriv (fun v : ℝ => ((ψ v : ℝ) : ℂ)) (cc * t) :=
      deriv_comp_mul_left cc (fun v : ℝ => ((ψ v : ℝ) : ℂ)) t
    have e2 : deriv (fun v : ℝ => ((ψ v : ℝ) : ℂ)) (cc * t) = ((deriv ψ (cc * t) : ℝ) : ℂ) :=
      (hψd _ (mul_pos hcc ht)).hasDerivAt.ofReal_comp.deriv
    rw [hfe, e1, e2, norm_smul, Complex.norm_real]
    simp only [Real.norm_eq_abs, abs_of_pos hcc]
  have hTV : ∫ t in Set.Ioc (1 / 2 : ℝ) b, ‖deriv f t‖ ≤ 2 := by
    have e : ∫ t in Set.Ioc (1 / 2 : ℝ) b, ‖deriv f t‖ =
        ∫ t in Set.Ioc (1 / 2 : ℝ) b, cc * |deriv ψ (cc * t)| := by
      refine MeasureTheory.integral_congr_ae ?_
      refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 ?_
      exact Filter.Eventually.of_forall fun t ht => hderivnorm t (by linarith [ht.1])
    have h1 : ∫ t in (1 / 2 : ℝ)..b, cc * |deriv ψ (cc * t)| =
        ∫ v in (cc * (1 / 2))..(cc * b), |deriv ψ v| := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun v => |deriv ψ v|) hcc.ne', smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hcc.ne', one_mul]
    have hle : cc * (1 / 2) ≤ cc * b := mul_le_mul_of_nonneg_left hb hcc.le
    rw [e, ← intervalIntegral.integral_of_le hb, h1, intervalIntegral.integral_of_le hle]
    refine le_trans (MeasureTheory.setIntegral_mono_set hvi ?_ ?_) hv.le
    · exact Filter.Eventually.of_forall fun v => abs_nonneg _
    · refine Filter.Eventually.of_forall fun v (hv' : v ∈ Set.Ioc (cc * (1 / 2)) (cc * b)) => ?_
      show v ∈ Set.Ioi (0 : ℝ)
      exact lt_of_le_of_lt (by linarith : (0 : ℝ) ≤ cc * (1 / 2)) hv'.1
  have h1 : ‖f b * (∑ k ∈ Finset.Icc 0 ⌊b⌋₊, c' k)‖ ≤ M := by
    rw [norm_mul, hfe]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    have hb0 : 0 < b := by linarith
    have := hr (cc * b) (mul_pos hcc hb0)
    rw [abs_of_nonneg this.1]
    calc ψ (cc * b) * ‖∑ k ∈ Finset.Icc 0 ⌊b⌋₊, c' k‖ ≤ 1 * M :=
          mul_le_mul this.2 (hM b ⟨hb, le_rfl⟩) (norm_nonneg _) zero_le_one
      _ = M := one_mul _
  have h2 : ‖∫ t in Set.Ioc (1 / 2 : ℝ) b, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k‖ ≤ 2 * M := by
    have hint2 : MeasureTheory.IntegrableOn (fun t => M * ‖deriv f t‖) (Set.Ioc (1 / 2 : ℝ) b) :=
      ((hf_int.mono_set Set.Ioc_subset_Icc_self).norm).const_mul M
    calc ‖∫ t in Set.Ioc (1 / 2 : ℝ) b, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k‖
        ≤ ∫ t in Set.Ioc (1 / 2 : ℝ) b, M * ‖deriv f t‖ := by
          refine MeasureTheory.norm_integral_le_of_norm_le hint2 ?_
          refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 ?_
          refine Filter.Eventually.of_forall fun t ht => ?_
          rw [norm_mul]
          calc ‖deriv f t‖ * ‖∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k‖ ≤ ‖deriv f t‖ * M :=
                mul_le_mul_of_nonneg_left (hM t ⟨ht.1.le, ht.2⟩) (norm_nonneg _)
            _ = M * ‖deriv f t‖ := mul_comm _ _
      _ = M * ∫ t in Set.Ioc (1 / 2 : ℝ) b, ‖deriv f t‖ := by
          rw [MeasureTheory.integral_const_mul]
      _ ≤ M * 2 := mul_le_mul_of_nonneg_left hTV hM0
      _ = 2 * M := mul_comm _ _
  rw [habel']
  calc _ ≤ ‖f b * (∑ k ∈ Finset.Icc 0 ⌊b⌋₊, c' k)‖ +
        ‖∫ t in Set.Ioc (1 / 2 : ℝ) b, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k‖ :=
        norm_sub_le _ _
    _ ≤ 3 * M := by linarith

/-- A window count (upper bound), from Lemma 3.3(1) (used for the edge intervals):
`|{k ∈ Kwin}| ≤ (φ(m)/m + E₁) · (hi − lo)^+ X₀/(gP) + 2z^{2ℓ₀} + ω(m)`. -/
theorem win_cnt_le {y₁ g m P : ℕ} (hg : 0 < g) (hm : 1 ≤ m) {X0' z : ℝ} {ℓ0 : ℕ}
    (hX : 0 < X0') (hP : 0 < P) {lo hi : ℝ} (hlo : 0 ≤ lo) (hz : 16 ≤ z)
    (hℓ0 : 8 * log (log z) ≤ ℓ0) :
    ((Kwin y₁ g m (lo * X0' / (g * P)) (hi * X0' / (g * P))).card : ℝ) ≤
      ((Nat.totient m : ℝ) / m + (2 * omega m / z + 2 * exp (-(ℓ0 : ℝ)))) *
        max 0 (hi * X0' / (g * P) - lo * X0' / (g * P)) + 2 * z ^ (2 * ℓ0) + omega m := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hq : (0 : ℝ) < (g : ℝ) * P := mul_pos hgR hPR
  have hℓ : 0 ≤ lo * X0' / (g * P) := div_nonneg (mul_nonneg hlo hX.le) hq.le
  have h := Kwin_count (y₁ := y₁) (g := g) (m := m) hg hm (h := hi * X0' / (g * P)) hℓ hz hℓ0
  obtain ⟨h1, h2⟩ := abs_le.1 h
  set Lp := max 0 (min (hi * X0' / (g * P)) ((y₁ : ℝ) / g) -
    max (lo * X0' / (g * P)) ((y₁ : ℝ) / (2 * g))) with hLp
  have hLp0 : 0 ≤ Lp := le_max_left _ _
  have hLp1 : Lp ≤ max 0 (hi * X0' / (g * P) - lo * X0' / (g * P)) := by
    refine max_le_max le_rfl ?_
    exact sub_le_sub (min_le_left _ _) (le_max_left _ _)
  have hφ0 : (0 : ℝ) ≤ (Nat.totient m : ℝ) / m := by positivity
  have hE0 : (0 : ℝ) ≤ 2 * omega m / z + 2 * exp (-(ℓ0 : ℝ)) := by
    have : (0 : ℝ) < z := by linarith
    positivity
  have hC0 : (0 : ℝ) ≤ (Nat.totient m : ℝ) / m + (2 * omega m / z + 2 * exp (-(ℓ0 : ℝ))) := by
    linarith
  have := mul_le_mul_of_nonneg_left hLp1 hC0
  nlinarith [h2, this, hLp0]

end APAsymp

