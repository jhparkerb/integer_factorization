import IntegerFactorization.Sec3.APAsymptotic
import IntegerFactorization.Sec3.Gevrey
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# Lemma 3.5(4)(a) — Siegel-free short-interval AP asymptotic (`paper.txt:1661–1846`), item L3.5(4a)

Depth 1 (D9): `lemma_3_5_4a` is proved from sorried skeleton steps `lemma_3_5_4a_step_*`.

Notation (`paper.txt:1661–1690`): `g = g_AP = gcd(z₀, m_AP)`, `m′ = m_AP/g`, `z₀′ = z₀/g`,
`H = 2m_AP R`, `X₀ = z₀ − m_AP R`, `δ₁ = H/X₀`, `η₁ = e^{−30(ln ln N)²}`; `w′ = c′₀,m′ ∗ c₁,m′^{∗3}`
counts the representations `n′ = m′₁ p₁ ⋯ p_{4u₀−1}` with `m′₁ ∈ I′ = (y₁/2g, y₁/g]`,
`gcd(m′₁, m′) = 1` and `pᵢ ∈ P_{m′}(y₁) = {p ∈ P(y₁) : p ∤ m′}`.

* `step_reduce`: `∑_{|t| ≤ R} w(z₀ + m_AP t) = ∑_{n′ ≡ z₀′ (m′)} w′(n′) 1_{[1,1+δ₁]}(g n′/X₀)`.
* Sandwich `Σ₋ ≤ Σ ≤ Σ₊` with the cutoffs `ψ±` of Lemma 3.1 (proved here: `Sig_mono`).
* `step_orth` (proved): orthogonality mod `m′`, `Σ± = φ(m′)^{−1}(M±_prin + ∑_{χ ≠ χ₀} χ̄(z₀′) S±(χ))`.
* `step_prin`, `step_heavy_each` + `step_heavy_count` + `step_numeric`, `step_rest`: the three
  pieces, each `≤ ¼e^{−27(ln ln N)²} ν(z₀)` after division by `D = (2R+1)(4u₀)! φ(m′)`.
* `step_params`: positivity and the ranges of `δ₁`, `η₁` needed by Lemma 3.1.

The assembly gives `|avgW − ν(z₀)| ≤ ¾ e^{−27(ln ln N)²} ν(z₀)`.
-/

namespace IntegerFactorization

open Real

namespace AP4a

/-! ### Objects of the proof -/

/-- `g_AP = gcd(z₀, m_AP)`. -/
def g (z₀ mAP : ℕ) : ℕ := Nat.gcd z₀ mAP

/-- `m′ = m_AP / g_AP`. -/
def m' (z₀ mAP : ℕ) : ℕ := mAP / g z₀ mAP

/-- `z₀′ = z₀ / g_AP`. -/
def z' (z₀ mAP : ℕ) : ℕ := z₀ / g z₀ mAP

/-- `H = 2 m_AP R`. -/
noncomputable def H (mAP R : ℕ) : ℝ := 2 * mAP * R

/-- `X₀ = z₀ − m_AP R`. -/
noncomputable def X0 (z₀ R mAP : ℕ) : ℝ := (z₀ : ℝ) - mAP * R

/-- `δ₁ = H / X₀`. -/
noncomputable def δ1 (z₀ R mAP : ℕ) : ℝ := H mAP R / X0 z₀ R mAP

/-- `η₁ = e^{−30(ln ln N)²}`. -/
noncomputable def η1 (P : Params) : ℝ := exp (-30 * P.llN ^ 2)

/-- `(2R+1)(4u₀)!`. -/
noncomputable def F (u₀ R : ℕ) : ℝ := (2 * R + 1) * (4 * u₀).factorial

/-- `D = (2R+1)(4u₀)! φ(m′)`. -/
noncomputable def D (u₀ z₀ R mAP : ℕ) : ℝ := F u₀ R * Nat.totient (m' z₀ mAP)

/-- `I′ = (y₁/2g, y₁/g] ∩ ℤ`. -/
def redInts (y₁ g : ℕ) : Finset ℕ :=
  (Finset.Icc 1 y₁).filter fun m => y₁ < 2 * g * m ∧ g * m ≤ y₁

/-- `P_{m′}(y₁) = {p ∈ P(y₁) : p ∤ m′}`. -/
def redPrimes (y₁ m : ℕ) : Finset ℕ := (dyadicPrimes y₁).filter fun p => ¬ p ∣ m

/-- The representations `n′ = m′₁ p₁ ⋯ p_{4u₀−1}` counted by `w′`. -/
def redReps (y₁ u₀ g m n : ℕ) : Finset (ℕ × (Fin (4 * u₀ - 1) → ℕ)) :=
  (redInts y₁ g ×ˢ Fintype.piFinset fun _ => redPrimes y₁ m).filter
    fun x => Nat.Coprime x.1 m ∧ x.1 * ∏ i, x.2 i = n

/-- `w′(n′) = (c′₀,m′ ∗ c₁,m′ ∗ c₁,m′ ∗ c₁,m′)(n′)`. -/
noncomputable def w' (y₁ u₀ z₀ mAP n : ℕ) : ℝ := (redReps y₁ u₀ (g z₀ mAP) (m' z₀ mAP) n).card

/-- The range `n′ ∈ [1, 2z₀]`; it contains the supports of all the sums below (`ψ₊` is
supported in `g n′/X₀ ∈ [1/2, 2]`, and `X₀ ≤ z₀`). -/
def win (z₀ : ℕ) : Finset ℕ := Finset.Icc 1 (2 * z₀)

/-- `Σ_ψ = ∑_{n′ ≡ z₀′ (mod m′)} w′(n′) ψ(g n′/X₀)`. -/
noncomputable def Sig (y₁ u₀ z₀ R mAP : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  ∑ n ∈ (win z₀).filter (fun n => n ≡ z' z₀ mAP [MOD m' z₀ mAP]),
    w' y₁ u₀ z₀ mAP n * ψ (g z₀ mAP * n / X0 z₀ R mAP)

/-- `M_prin^ψ = ∑_{n′} w′(n′) ψ(g n′/X₀)` (the principal character; `w′(n′) ≠ 0` forces
`gcd(n′, m′) = 1`). -/
noncomputable def Mψ (y₁ u₀ z₀ R mAP : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  ∑ n ∈ win z₀, w' y₁ u₀ z₀ mAP n * ψ (g z₀ mAP * n / X0 z₀ R mAP)

/-- `S^ψ(χ) = ∑_{n′} w′(n′) χ(n′) ψ(g n′/X₀)`. -/
noncomputable def Sχ (y₁ u₀ z₀ R mAP : ℕ) (χ : DirichletCharacter ℂ (m' z₀ mAP)) (ψ : ℝ → ℝ) :
    ℂ :=
  ∑ n ∈ win z₀, (w' y₁ u₀ z₀ mAP n : ℂ) * χ (n : ZMod (m' z₀ mAP)) *
    (ψ (g z₀ mAP * n / X0 z₀ R mAP) : ℂ)

/-- The twisted sum `∑_{χ ∈ X} χ(z₀′)^{−1} S^ψ(χ)` over a set `X` of characters mod `m′`. -/
noncomputable def charSum (y₁ u₀ z₀ R mAP : ℕ) (X : Finset (DirichletCharacter ℂ (m' z₀ mAP)))
    (ψ : ℝ → ℝ) : ℂ :=
  ∑ χ ∈ X, χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ * Sχ y₁ u₀ z₀ R mAP χ ψ

open Classical in
/-- The nonprincipal characters mod `m′`. -/
noncomputable def Xall (z₀ mAP : ℕ) : Finset (DirichletCharacter ℂ (m' z₀ mAP)) :=
  Finset.univ.filter fun χ => χ ≠ 1

open Classical in
/-- `X₁`: nonprincipal `χ mod m′` induced by a primitive character in `X_heavy(y₁)`. -/
noncomputable def X1 (N : ℝ) (y₁ z₀ mAP : ℕ) : Finset (DirichletCharacter ℂ (m' z₀ mAP)) :=
  (Xall z₀ mAP).filter fun χ =>
    (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∈ Xheavy N y₁

open Classical in
/-- `X₂`: the remaining nonprincipal characters mod `m′`. -/
noncomputable def X2 (N : ℝ) (y₁ z₀ mAP : ℕ) : Finset (DirichletCharacter ℂ (m' z₀ mAP)) :=
  (Xall z₀ mAP).filter fun χ => χ ∉ X1 N y₁ z₀ mAP

/-- The conclusion of Lemma 3.1 for `(δ₁, η₁)`: a pair of Gevrey cutoffs `ψ₋ ≤ 1_{[1,1+δ₁]} ≤ ψ₊`. -/
def CutoffPair (δ₁ η₁ : ℝ) (ψm ψp : ℝ → ℝ) : Prop :=
  GevreyCutoffCommon δ₁ η₁ ψm ∧ GevreyCutoffCommon δ₁ η₁ ψp ∧
    (∀ u, 0 < u → ψm u ≤ (Set.Icc 1 (1 + δ₁)).indicator 1 u ∧
      (Set.Icc 1 (1 + δ₁)).indicator 1 u ≤ ψp u) ∧
    (∀ u, 0 < u → ψm u ≠ 0 → u ∈ Set.Icc 1 (1 + δ₁)) ∧
    (∀ u, 0 < u → ψp u ≠ 0 →
      u ∈ Set.Icc (exp (-(η₁ * δ₁))) ((1 + δ₁) * exp (η₁ * δ₁))) ∧
    Set.Icc (exp (-(η₁ * δ₁))) ((1 + δ₁) * exp (η₁ * δ₁)) ⊆ Set.Icc (1 / 2) 2 ∧
    (∀ u, 0 < u → 0 ≤ ψp u - ψm u ∧
      ψp u - ψm u ≤ (Set.Icc (exp (-(η₁ * δ₁))) (exp (η₁ * δ₁))).indicator 1 u +
        (Set.Icc ((1 + δ₁) * exp (-(η₁ * δ₁))) ((1 + δ₁) * exp (η₁ * δ₁))).indicator 1 u)

theorem cutoffPair_exists (δ₁ η₁ : ℝ) (hδ : δ₁ ∈ Set.Ioc 0 (1 / 2))
    (hη : η₁ ∈ Set.Ioc 0 (1 / 8)) : ∃ ψm ψp, CutoffPair δ₁ η₁ ψm ψp :=
  lemma_3_1 δ₁ η₁ hδ hη

end AP4a

open AP4a

/-- All hypotheses of Lemma 3.5(4)(a). -/
def AP4aHyp (P : Params) (y₁ u₀ z₀ R mAP : ℕ) : Prop :=
  AP4Hyp P y₁ u₀ z₀ mAP ∧ mAP ≤ QAP y₁ u₀ ∧ (∀ f ∈ Fbad P.N y₁ u₀, ¬ f ∣ mAP) ∧
    X0 z₀ R mAP * L13 P.N (-1 / 5) ≤ H mAP R ∧ H mAP R ≤ X0 z₀ R mAP * exp (-29 * P.llN ^ 2)

theorem changeLevel_eq_of_sigma_eq {R : Type*} [CommMonoidWithZero R] {n a b : ℕ} (ha : a ∣ n)
    (hb : b ∣ n) (ψ : DirichletCharacter R a) (ψ' : DirichletCharacter R b)
    (h : (⟨a, ψ⟩ : Σ r : ℕ, DirichletCharacter R r) = ⟨b, ψ'⟩) :
    DirichletCharacter.changeLevel ha ψ = DirichletCharacter.changeLevel hb ψ' := by
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
  rw [eq_of_heq h2]

theorem dyadicInts_iff {y m : ℕ} : m ∈ dyadicInts y ↔ y < 2 * m ∧ m ≤ y := by
  simp only [dyadicInts, Finset.mem_Ioc]; omega

/-- `w′(n′) = w(g n′)` for `n′` prime to `m′` when `2g < y₁`. -/
theorem w'_eq_weight {y₁ u₀ z₀ mAP n : ℕ} (hg0 : 0 < g z₀ mAP) (hgy : 2 * g z₀ mAP < y₁)
    (hn : Nat.Coprime n (m' z₀ mAP)) :
    w' y₁ u₀ z₀ mAP n = weight y₁ u₀ (g z₀ mAP * n) := by
  classical
  unfold w' weight
  set gg := g z₀ mAP
  norm_cast
  symm
  refine Finset.card_nbij' (fun x => (x.1 / gg, x.2)) (fun x => (gg * x.1, x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, weightReps, redReps, Finset.mem_filter, Finset.mem_product,
      Fintype.mem_piFinset, redInts, redPrimes, Finset.mem_Icc] at hx ⊢
    obtain ⟨⟨hm, hp⟩, hprod⟩ := hx
    rw [dyadicInts_iff] at hm
    -- `g ∣ m₁`
    have hcop : Nat.Coprime gg (∏ i, x.2 i) := by
      refine Nat.Coprime.prod_right fun i _ => ?_
      have hpi := (hp i)
      rw [dyadicPrimes, Finset.mem_filter, dyadicInts_iff] at hpi
      refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpi.2).2 fun hd => ?_)
      have := Nat.le_of_dvd hg0 hd
      omega
    have hgd : gg ∣ x.1 := by
      have : gg ∣ x.1 * ∏ i, x.2 i := ⟨n, by rw [hprod]⟩
      exact hcop.dvd_of_dvd_mul_right this
    obtain ⟨k, hk⟩ := hgd
    have hk' : x.1 / gg = k := by rw [hk, Nat.mul_div_cancel_left _ hg0]
    rw [hk']
    have hkn : k * ∏ i, x.2 i = n := by
      have : gg * (k * ∏ i, x.2 i) = gg * n := by rw [← mul_assoc, ← hk, hprod]
      exact Nat.eq_of_mul_eq_mul_left hg0 this
    have hkd : k ∣ n := ⟨_, hkn.symm⟩
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun i => ⟨hp i, fun hd => ?_⟩⟩, ?_, hkn⟩
    · rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, mul_zero] at hk; omega
      · exact h0
    · nlinarith
    · rw [mul_assoc, ← hk]; exact hm.1
    · rw [← hk]; exact hm.2
    · have hpn : x.2 i ∣ n := ⟨k * ∏ j ∈ Finset.univ.erase i, x.2 j, by
        rw [← hkn, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; ring⟩
      have hpp := (Finset.mem_filter.1 (hp i)).2
      have h1 : x.2 i ∣ Nat.gcd (x.2 i) (m' z₀ mAP) := Nat.dvd_gcd dvd_rfl hd
      rw [Nat.Coprime.coprime_dvd_left hpn hn] at h1
      exact hpp.one_lt.ne' (Nat.dvd_one.1 h1)
    · exact Nat.Coprime.coprime_dvd_left hkd hn
  · intro x hx
    simp only [Finset.mem_coe, weightReps, redReps, Finset.mem_filter, Finset.mem_product,
      Fintype.mem_piFinset, redInts, redPrimes, Finset.mem_Icc] at hx ⊢
    obtain ⟨⟨⟨-, hm1, hm2⟩, hp⟩, -, hprod⟩ := hx
    refine ⟨⟨?_, fun i => (hp i).1⟩, ?_⟩
    · rw [dyadicInts_iff]; constructor
      · rw [← mul_assoc]; exact hm1
      · exact hm2
    · rw [mul_assoc, hprod]
  · intro x hx
    simp only [Finset.mem_coe, weightReps, Finset.mem_filter, Finset.mem_product,
      Fintype.mem_piFinset] at hx
    obtain ⟨⟨hm, hp⟩, hprod⟩ := hx
    have hcop : Nat.Coprime gg (∏ i, x.2 i) := by
      refine Nat.Coprime.prod_right fun i _ => ?_
      have hpi := (hp i)
      rw [dyadicPrimes, Finset.mem_filter, dyadicInts_iff] at hpi
      refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpi.2).2 fun hd => ?_)
      have := Nat.le_of_dvd hg0 hd
      omega
    have hgd : gg ∣ x.1 := by
      have : gg ∣ x.1 * ∏ i, x.2 i := ⟨n, by rw [hprod]⟩
      exact hcop.dvd_of_dvd_mul_right this
    simp only
    rw [Nat.mul_div_cancel' hgd]
  · intro x _
    simp only
    rw [Nat.mul_div_cancel_left _ hg0]

/-! ### Skeleton steps of Lemma 3.5(4)(a) (Pass 1, D9) -/

/-- **L3.5(4a) step (parameters)** (`paper.txt:1661–1690`): `m_AP ≥ 1` and `X₀ > 0` (both
because `g_AP ≤ y₁^{3/10}` while `z₀ ≈ y₁^{4u₀}`, and `L_N(1/3,−1/5) < e^{−29(ln ln N)²}`), and
`δ₁ ∈ (0, 1/2]`, `η₁ ∈ (0, 1/8]`, so Lemma 3.1 applies. -/
theorem lemma_3_5_4a_step_params : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP →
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


/-- **L3.5(4a) step (reduction to `m′`)** (`paper.txt:1662–1680`): "Because `g_AP ≤ y₁^{3/10} <
y₁/2`, every representation `n = m₁p₁⋯p_{4u₀−1}` with `g_AP ∣ n` has `gcd(g_AP, p₁⋯p_{4u₀−1}) = 1`,
forcing `g_AP ∣ m₁`", so
`Σ := ∑_{t=−R}^{R} w(z₀ + m_AP t) = ∑_{n′ ≡ z₀′ (m′)} w′(n′) 1_{[1,1+δ₁]}(g_AP n′/X₀)`. -/
theorem lemma_3_5_4a_step_reduce : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP →
      F u₀ R * avgW y₁ u₀ z₀ mAP R =
        Sig y₁ u₀ z₀ R mAP ((Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) := by
  refine (lemma_3_5_4a_step_params.and (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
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
      rw [exp_le_one_iff]; nlinarith [sq_nonneg P.llN]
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
    unfold wt; rw [if_pos hv]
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
    · rw [if_pos (hiff.2 hc), if_pos hc]; simp
    · rw [if_neg (fun h => hc (hiff.1 h)), if_neg hc]; simp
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


/-- **L3.5(4a) step (principal term)** (`paper.txt:1714–1756`): Lemma 3.3(1) on each
`J_P`, the `φ(m′)` cancellation, restoring tuples with `pᵢ ∣ m′`, part (3) (`ν̄ ≈ ν`) and
Lemma 3.1(1) for `ψ± − 1` give
`|M±_prin/((2R+1)(4u₀)! φ(m′)) − ν(z₀)| ≤ ¼e^{−27(ln ln N)²} ν(z₀)`. -/
theorem lemma_3_5_4a_step_prin (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP → ∀ ψm ψp : ℝ → ℝ,
      CutoffPair (δ1 z₀ R mAP) (η1 P) ψm ψp → ∀ ψ, ψ = ψm ∨ ψ = ψp →
        |Mψ y₁ u₀ z₀ R mAP ψ / D u₀ z₀ R mAP - nu z₀ y₁ u₀| ≤
          (1 / 4) * exp (-27 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  sorry

/-- **L3.5(4a) step (one heavy character)** (`paper.txt:1757–1781`): for `χ ∈ X₁`, partial
summation in `m′₁` against Lemma 3.3(2) (Pólya–Vinogradov, conductor `r ≤ y₁^{3/5}`) gives
`|S±(χ)|/((2R+1)(4u₀)! φ(m′)) ≤ e^{−34(ln ln N)²} ν(z₀)`. -/
theorem lemma_3_5_4a_step_heavy_each (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP → ∀ ψm ψp : ℝ → ℝ,
      CutoffPair (δ1 z₀ R mAP) (η1 P) ψm ψp → ∀ ψ, ψ = ψm ∨ ψ = ψp →
        ∀ χ ∈ X1 P.N y₁ z₀ mAP,
          ‖Sχ y₁ u₀ z₀ R mAP χ ψ‖ / D u₀ z₀ R mAP ≤ exp (-34 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  sorry

/-- **L3.5(4a) step (number of heavy characters)** (`paper.txt:1706–1708`): `|X₁| ≤ (ln N)^83`
by part (2) (a character mod `m′` is determined by its primitive character). -/
theorem lemma_3_5_4a_step_heavy_count (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP →
      ((X1 P.N y₁ z₀ mAP).card : ℝ) ≤ (log P.N) ^ 83 := by
  refine (lemma_3_5_2 hC.largeSieve hC.pnt).mono fun P _ h y₁ u₀ z₀ R mAP hA => ?_
  classical
  refine le_trans ?_ (h y₁ u₀ hA.1.1).1
  have hinj : Set.InjOn (fun χ : DirichletCharacter ℂ (m' z₀ mAP) =>
      (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ r : ℕ, DirichletCharacter ℂ r))
      (X1 P.N y₁ z₀ mAP : Set (DirichletCharacter ℂ (m' z₀ mAP))) := by
    intro χ _ χ' _ he
    rw [← χ.changeLevel_primitiveCharacter, ← χ'.changeLevel_primitiveCharacter]
    exact changeLevel_eq_of_sigma_eq _ _ _ _ he
  have := Finset.card_le_card_of_injOn _ (fun χ hχ => (Finset.mem_filter.1 hχ).2) hinj
  exact_mod_cast this


/-- **L3.5(4a) step (remaining characters)** (`paper.txt:1783–1844`): Mellin inversion
(Lemma 3.1(2)), the tail `|t| > T_Mel`, the pointwise bound `|C₁,m′(χ, it)| ≤ θ_ls|P(y₁)|^{u₀}`
(off `X_heavy` and `F_bad`), the `L²` count of `k`-fold prime products in a residue class, and
part (3) give `|∑_{χ ∈ X₂} χ̄(z₀′)S±(χ)|/((2R+1)(4u₀)! φ(m′)) ≤ L_N(1/3,−0.14) ν(z₀) ≤
¼e^{−27(ln ln N)²} ν(z₀)`. -/
theorem lemma_3_5_4a_step_rest (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4aHyp P y₁ u₀ z₀ R mAP → ∀ ψm ψp : ℝ → ℝ,
      CutoffPair (δ1 z₀ R mAP) (η1 P) ψm ψp → ∀ ψ, ψ = ψm ∨ ψ = ψp →
        ‖charSum y₁ u₀ z₀ R mAP (X2 P.N y₁ z₀ mAP) ψ‖ / D u₀ z₀ R mAP ≤
          (1 / 4) * exp (-27 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  sorry

/-- **L3.5(4a) step (numerics)** (`paper.txt:1781`): `(ln N)^83 e^{−34(ln ln N)²} ≤
¼e^{−27(ln ln N)²}`. -/
theorem lemma_3_5_4a_step_numeric : EvParams fun P =>
    (log P.N) ^ 83 * exp (-34 * P.llN ^ 2) ≤ (1 / 4) * exp (-27 * P.llN ^ 2) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_loglog_ge 20, eventually_log_ge 1] with N h h1 P hPN _
  subst hPN; unfold Params.llN
  set x := log (log (P.N : ℝ))
  have hl : log (P.N : ℝ) = exp x := (exp_log (by linarith)).symm
  rw [hl, ← exp_nat_mul, ← exp_add]
  have h4 : exp (-27 * x ^ 2) * exp (-4) ≤ (1 / 4) * exp (-27 * x ^ 2) := by
    rw [mul_comm]; apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have := add_one_le_exp (4 : ℝ)
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; norm_num; linarith
  refine le_trans ?_ h4
  rw [← exp_add, exp_le_exp]; push_cast; nlinarith

/-! ### Assembly -/

namespace AP4a

theorem nu_nonneg (X₀ : ℝ) (y₁ u₀ : ℕ) : 0 ≤ nu X₀ y₁ u₀ := by
  unfold nu
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => ?_)
  split_ifs <;> positivity

theorem w'_nonneg (y₁ u₀ z₀ mAP n : ℕ) : 0 ≤ w' y₁ u₀ z₀ mAP n := Nat.cast_nonneg _

/-- The sandwich `Σ₋ ≤ Σ ≤ Σ₊` (`paper.txt:1700`): `Σ_ψ` is monotone in `ψ` on `(0, ∞)`. -/
theorem Sig_mono (y₁ u₀ z₀ R mAP : ℕ) (hm : 0 < mAP) (hX : 0 < X0 z₀ R mAP) {ψ₁ ψ₂ : ℝ → ℝ}
    (h : ∀ u, 0 < u → ψ₁ u ≤ ψ₂ u) : Sig y₁ u₀ z₀ R mAP ψ₁ ≤ Sig y₁ u₀ z₀ R mAP ψ₂ := by
  unfold Sig
  refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (h _ ?_) (w'_nonneg _ _ _ _ _)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have : (0 : ℝ) < g z₀ mAP * n := by
    have : (0 : ℝ) < g z₀ mAP := by exact_mod_cast hg
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    positivity
  exact div_pos this hX

theorem norm_charSum_le (y₁ u₀ z₀ R mAP : ℕ) (X : Finset (DirichletCharacter ℂ (m' z₀ mAP)))
    (ψ : ℝ → ℝ) (b : ℝ) (hb : ∀ χ ∈ X, ‖Sχ y₁ u₀ z₀ R mAP χ ψ‖ ≤ b) :
    ‖charSum y₁ u₀ z₀ R mAP X ψ‖ ≤ X.card * b := by
  unfold charSum
  calc _ ≤ ∑ χ ∈ X, ‖χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ * Sχ y₁ u₀ z₀ R mAP χ ψ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _χ ∈ X, b := Finset.sum_le_sum fun χ hχ => by
        rw [norm_mul]
        calc _ ≤ 1 * ‖Sχ y₁ u₀ z₀ R mAP χ ψ‖ :=
              mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
          _ ≤ b := by rw [one_mul]; exact hb χ hχ
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem charSum_split (N : ℝ) (y₁ u₀ z₀ R mAP : ℕ) (ψ : ℝ → ℝ) :
    charSum y₁ u₀ z₀ R mAP (Xall z₀ mAP) ψ =
      charSum y₁ u₀ z₀ R mAP (X1 N y₁ z₀ mAP) ψ + charSum y₁ u₀ z₀ R mAP (X2 N y₁ z₀ mAP) ψ := by
  classical
  have hX2 : X2 N y₁ z₀ mAP = (Xall z₀ mAP).filter fun χ =>
      ¬ (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∈ Xheavy N y₁ := by
    ext χ; simp only [X2, X1, Finset.mem_filter]; tauto
  unfold charSum
  rw [hX2, X1, Finset.sum_filter_add_sum_filter_not]


theorem w'_coprime {y₁ u₀ z₀ mAP n : ℕ} (h : w' y₁ u₀ z₀ mAP n ≠ 0) :
    Nat.Coprime n (m' z₀ mAP) := by
  unfold w' at h
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero (by exact_mod_cast h))
  simp only [redReps, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hx
  obtain ⟨⟨-, hp⟩, hc, rfl⟩ := hx
  refine Nat.Coprime.mul_left hc (Nat.Coprime.prod_left fun i _ => ?_)
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 (hp i)
  exact (Nat.Prime.coprime_iff_not_dvd (Weight.mem_primes.1 hp1).1).2 hp2


end AP4a

/-- **L3.5(4a) step (orthogonality)** (`paper.txt:1700–1709`): "By Dirichlet character
orthogonality modulo `m′`, `Σ± = φ(m′)^{−1}(M±_prin + ∑_{χ ∈ X₁} χ̄(z₀′)S±(χ) +
∑_{χ ∈ X₂} χ̄(z₀′)S±(χ))`" (here for any weight `ψ`, all nonprincipal `χ` at once). -/
theorem lemma_3_5_4a_step_orth (y₁ u₀ z₀ R mAP : ℕ) (hm : 0 < mAP) (ψ : ℝ → ℝ) :
    ((Sig y₁ u₀ z₀ R mAP ψ : ℝ) : ℂ) = (1 / (Nat.totient (m' z₀ mAP) : ℂ)) *
      ((Mψ y₁ u₀ z₀ R mAP ψ : ℂ) + charSum y₁ u₀ z₀ R mAP (Xall z₀ mAP) ψ) := by
  classical
  have hg : 0 < g z₀ mAP := Nat.gcd_pos_of_pos_right _ hm
  have hm' : 0 < m' z₀ mAP := Nat.div_pos (Nat.gcd_le_right _ hm) hg
  have : NeZero (m' z₀ mAP) := ⟨hm'.ne'⟩
  have hcop : Nat.Coprime (z' z₀ mAP) (m' z₀ mAP) := Nat.coprime_div_gcd_div_gcd hg
  set u := ZMod.unitOfCoprime _ hcop with hu
  have hau : ((z' z₀ mAP : ℕ) : ZMod (m' z₀ mAP)) = u := rfl
  have ha : IsUnit ((z' z₀ mAP : ℕ) : ZMod (m' z₀ mAP)) := by rw [hau]; exact u.isUnit
  have hφ : (Nat.totient (m' z₀ mAP) : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hm').ne'
  -- the principal term is `S^ψ(χ₀)`
  have hM : (Mψ y₁ u₀ z₀ R mAP ψ : ℂ) = Sχ y₁ u₀ z₀ R mAP 1 ψ := by
    unfold Mψ Sχ; push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hw : w' y₁ u₀ z₀ mAP n = 0
    · simp [hw]
    · have hun : IsUnit (n : ZMod (m' z₀ mAP)) :=
        (ZMod.unitOfCoprime _ (w'_coprime hw)).isUnit
      rw [MulChar.one_apply hun, mul_one]
  have hall : (Mψ y₁ u₀ z₀ R mAP ψ : ℂ) + charSum y₁ u₀ z₀ R mAP (Xall z₀ mAP) ψ =
      ∑ χ : DirichletCharacter ℂ (m' z₀ mAP),
        χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ * Sχ y₁ u₀ z₀ R mAP χ ψ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1), hM, charSum, Xall]
    congr 1
    · rw [hau, ZMod.inv_coe_unit, MulChar.one_apply (u⁻¹).isUnit, one_mul]
    · exact Finset.sum_congr (by ext χ; simp) fun _ _ => rfl
  rw [hall, one_div, eq_inv_mul_iff_mul_eq₀ hφ]
  unfold Sχ Sig
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ n : ℕ, ∑ χ : DirichletCharacter ℂ (m' z₀ mAP),
      χ ((z' z₀ mAP : ZMod (m' z₀ mAP)))⁻¹ * ((w' y₁ u₀ z₀ mAP n : ℂ) * χ (n : ZMod (m' z₀ mAP)) *
        (ψ (g z₀ mAP * n / X0 z₀ R mAP) : ℂ)) =
      (w' y₁ u₀ z₀ mAP n : ℂ) * (ψ (g z₀ mAP * n / X0 z₀ R mAP) : ℂ) *
        (if ((z' z₀ mAP : ℕ) : ZMod (m' z₀ mAP)) = n then (Nat.totient (m' z₀ mAP) : ℂ) else 0) := by
    intro n
    rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun χ _ => by ring
  rw [Finset.sum_congr rfl fun n _ => hterm n, Finset.sum_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hiff : ((z' z₀ mAP : ℕ) : ZMod (m' z₀ mAP)) = n ↔ n ≡ z' z₀ mAP [MOD m' z₀ mAP] := by
    rw [ZMod.natCast_eq_natCast_iff]; exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
  by_cases hn : n ≡ z' z₀ mAP [MOD m' z₀ mAP]
  · rw [if_pos (hiff.2 hn), if_pos hn]; push_cast; ring
  · rw [if_neg (mt hiff.1 hn), if_neg hn]; simp

/-- **L3.5(4)(a)** Siegel-free short-interval AP asymptotic (statement as in
`Sec3/APAsymptotic.lean` before the move). -/
theorem lemma_3_5_4a (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4Hyp P y₁ u₀ z₀ mAP →
      mAP ≤ QAP y₁ u₀ → (∀ f ∈ Fbad P.N y₁ u₀, ¬ f ∣ mAP) →
      let H : ℝ := 2 * mAP * R
      let X₀ : ℝ := (z₀ : ℝ) - mAP * R
      X₀ * L13 P.N (-1 / 5) ≤ H → H ≤ X₀ * exp (-29 * P.llN ^ 2) →
      |avgW y₁ u₀ z₀ mAP R - nu z₀ y₁ u₀| ≤ exp (-27 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  have HH := ((lemma_3_5_4a_step_params.and lemma_3_5_4a_step_reduce).and
    ((lemma_3_5_4a_step_prin hC).and (lemma_3_5_4a_step_heavy_each hC))).and
    (((lemma_3_5_4a_step_heavy_count hC).and (lemma_3_5_4a_step_rest hC)).and
      lemma_3_5_4a_step_numeric)
  refine HH.mono fun P _ hP => ?_
  obtain ⟨⟨⟨hpar, hred⟩, ⟨hprin, heach⟩⟩, ⟨hcount, hrest⟩, hnum⟩ := hP
  intro y₁ u₀ z₀ R mAP h4 hQ hF H X₀ hlo hhi
  have hA : AP4aHyp P y₁ u₀ z₀ R mAP := ⟨h4, hQ, hF, hlo, hhi⟩
  obtain ⟨hm, hX, hδ, hη⟩ := hpar y₁ u₀ z₀ R mAP hA
  obtain ⟨ψm, ψp, hψ⟩ := cutoffPair_exists _ _ hδ hη
  set ν := nu z₀ y₁ u₀ with hν
  set e := exp (-27 * P.llN ^ 2) with he
  have hν0 : 0 ≤ ν := nu_nonneg _ _ _
  have he0 : 0 ≤ e := (exp_pos _).le
  have hF0 : 0 < F u₀ R := by unfold F; positivity
  have hφ : 0 < (Nat.totient (m' z₀ mAP) : ℝ) := by
    have : 0 < m' z₀ mAP := Nat.div_pos (Nat.gcd_le_right _ hm) (Nat.gcd_pos_of_pos_right _ hm)
    exact_mod_cast Nat.totient_pos.2 this
  have hD : D u₀ z₀ R mAP = F u₀ R * Nat.totient (m' z₀ mAP) := rfl
  have hD0 : 0 < D u₀ z₀ R mAP := by rw [hD]; positivity
  -- the heavy characters, summed
  have hX1 : ∀ ψ, ψ = ψm ∨ ψ = ψp →
      ‖charSum y₁ u₀ z₀ R mAP (X1 P.N y₁ z₀ mAP) ψ‖ ≤ (1 / 4) * e * ν * D u₀ z₀ R mAP := by
    intro ψ hψψ
    have hb : ∀ χ ∈ X1 P.N y₁ z₀ mAP,
        ‖Sχ y₁ u₀ z₀ R mAP χ ψ‖ ≤ exp (-34 * P.llN ^ 2) * ν * D u₀ z₀ R mAP := fun χ hχ => by
      have := heach y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ χ hχ
      rwa [div_le_iff₀ hD0] at this
    have h1 := norm_charSum_le y₁ u₀ z₀ R mAP _ ψ _ hb
    have hc := hcount y₁ u₀ z₀ R mAP hA
    have hνD : 0 ≤ ν * D u₀ z₀ R mAP := mul_nonneg hν0 hD0.le
    calc _ ≤ _ := h1
      _ = ((X1 P.N y₁ z₀ mAP).card : ℝ) * exp (-34 * P.llN ^ 2) * (ν * D u₀ z₀ R mAP) := by ring
      _ ≤ (log P.N) ^ 83 * exp (-34 * P.llN ^ 2) * (ν * D u₀ z₀ R mAP) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc (exp_pos _).le) hνD
      _ ≤ (1 / 4) * e * (ν * D u₀ z₀ R mAP) := mul_le_mul_of_nonneg_right hnum hνD
      _ = _ := by ring
  -- key estimate for `ψ±`: `|Σ±/F − ν| ≤ ¾ e ν`
  have key : ∀ ψ, ψ = ψm ∨ ψ = ψp →
      |Sig y₁ u₀ z₀ R mAP ψ / F u₀ R - ν| ≤ (3 / 4) * e * ν := by
    intro ψ hψψ
    have hp := hprin y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ
    have hr := hrest y₁ u₀ z₀ R mAP hA ψm ψp hψ ψ hψψ
    rw [div_le_iff₀ hD0] at hr
    have h1 := hX1 ψ hψψ
    set S := Sig y₁ u₀ z₀ R mAP ψ
    set M := Mψ y₁ u₀ z₀ R mAP ψ
    set E1 := charSum y₁ u₀ z₀ R mAP (X1 P.N y₁ z₀ mAP) ψ
    set E2 := charSum y₁ u₀ z₀ R mAP (X2 P.N y₁ z₀ mAP) ψ
    have ho := lemma_3_5_4a_step_orth y₁ u₀ z₀ R mAP hm ψ
    rw [charSum_split P.N] at ho
    -- `S φ − M = Re(E1 + E2)`
    have hre : S * Nat.totient (m' z₀ mAP) - M = (E1 + E2).re := by
      have hφc : (Nat.totient (m' z₀ mAP) : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
      have : ((S * Nat.totient (m' z₀ mAP) - M : ℝ) : ℂ) = E1 + E2 := by
        push_cast; rw [ho]; field_simp; ring
      rw [← this, Complex.ofReal_re]
    have hE : |S * Nat.totient (m' z₀ mAP) - M| ≤ (1 / 2) * e * ν * D u₀ z₀ R mAP := by
      rw [hre]
      calc _ ≤ ‖E1 + E2‖ := Complex.abs_re_le_norm _
        _ ≤ ‖E1‖ + ‖E2‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    -- divide by `D`
    have hSD : S / F u₀ R - M / D u₀ z₀ R mAP =
        (S * Nat.totient (m' z₀ mAP) - M) / D u₀ z₀ R mAP := by
      rw [hD]; field_simp
    have hE' : |S / F u₀ R - M / D u₀ z₀ R mAP| ≤ (1 / 2) * e * ν := by
      rw [hSD, abs_div, abs_of_pos hD0, div_le_iff₀ hD0]; exact hE
    calc _ = |(S / F u₀ R - M / D u₀ z₀ R mAP) + (M / D u₀ z₀ R mAP - ν)| := by ring_nf
      _ ≤ |S / F u₀ R - M / D u₀ z₀ R mAP| + |M / D u₀ z₀ R mAP - ν| := abs_add_le _ _
      _ ≤ (1 / 2) * e * ν + (1 / 4) * e * ν := add_le_add hE' hp
      _ = _ := by ring
  -- sandwich
  have hsand := hψ.2.2.1
  have hlow := Sig_mono y₁ u₀ z₀ R mAP hm hX (ψ₁ := ψm)
    (ψ₂ := (Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) fun u hu => (hsand u hu).1
  have hupp := Sig_mono y₁ u₀ z₀ R mAP hm hX (ψ₂ := ψp)
    (ψ₁ := (Set.Icc 1 (1 + δ1 z₀ R mAP)).indicator 1) fun u hu => (hsand u hu).2
  rw [← hred y₁ u₀ z₀ R mAP hA] at hlow hupp
  have kl := abs_le.1 (key ψm (Or.inl rfl))
  have ku := abs_le.1 (key ψp (Or.inr rfl))
  have hAl : Sig y₁ u₀ z₀ R mAP ψm / F u₀ R ≤ avgW y₁ u₀ z₀ mAP R := by
    rw [div_le_iff₀ hF0]; linarith
  have hAu : avgW y₁ u₀ z₀ mAP R ≤ Sig y₁ u₀ z₀ R mAP ψp / F u₀ R := by
    rw [le_div_iff₀ hF0]; linarith
  have : 0 ≤ e * ν := mul_nonneg he0 hν0
  rw [abs_le]; constructor <;> linarith

end IntegerFactorization
