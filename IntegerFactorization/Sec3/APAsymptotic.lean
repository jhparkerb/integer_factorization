import IntegerFactorization.Sec3.Weight
import IntegerFactorization.Sec3.Brun

/-!
# Lemma 3.5(2)–(4) — exceptional conductors, main-term density, and the Siegel-free short-interval
AP asymptotic for `w̃_{y₁,u₀}` (`paper.txt:1353–1936`) — items L3.5(2), L3.5(3), L3.5(4a), L3.5(4b)
-/

namespace IntegerFactorization

open Real

namespace Params

variable (P : Params)

/-- `ln ln N`. -/
noncomputable def llN : ℝ := log (log P.N)

/-- `(y₁, u₀)` is admissible (Lemma 3.5). -/
def Admissible (y₁ u₀ : ℕ) : Prop :=
  (P.B : ℝ) ^ (0.99 : ℝ) ≤ y₁ ∧ y₁ ≤ P.Q0 ∧ max 10 (Ups P.N / 30) ≤ u₀ ∧ u₀ ≤ P.ucap ∧
    4 * (u₀ : ℝ) ≤ 0.96 * Ups P.N ∧ (8 * u₀ * log y₁) ^ u₀ ≤ L13 P.N 0.25

end Params

/-- `x₁ = y₁^{u₀}`. -/
def x1 (y₁ u₀ : ℕ) : ℕ := y₁ ^ u₀

/-- `Q_AP(y₁,u₀) = ⌊x₁^{1/2} y₁^{−1/16}⌋`. -/
noncomputable def QAP (y₁ u₀ : ℕ) : ℕ :=
  ⌊(x1 y₁ u₀ : ℝ) ^ ((1 : ℝ) / 2) * (y₁ : ℝ) ^ (-(1 : ℝ) / 16)⌋₊

/-- `Z_P(y₁) = ∑_{p ∈ P(y₁)} 1/p`. -/
noncomputable def ZP (y₁ : ℕ) : ℝ := ∑ p ∈ dyadicPrimes y₁, (1 : ℝ) / p

/-- `P_{y₁}(χ, it) = ∑_{p ∈ P(y₁)} χ(p) p^{−it}`. -/
noncomputable def Pchi (y₁ : ℕ) {r : ℕ} (χ : DirichletCharacter ℂ r) (t : ℝ) : ℂ :=
  ∑ p ∈ dyadicPrimes y₁, χ (p : ZMod r) * (p : ℂ) ^ (-(Complex.I * t))

open Classical in
/-- `X_heavy(y₁)`: primitive `χ*` of conductor `r ∈ [2, y₁^{3/5}]` with
`sup_{|t| ≤ T_Mel} |P_{y₁}(χ*, it)| > (ln N)^{−20} |P(y₁)|`. -/
noncomputable def Xheavy (N : ℝ) (y₁ : ℕ) : Finset (Σ r : ℕ, DirichletCharacter ℂ r) :=
  (Finset.Icc 2 ⌊(y₁ : ℝ) ^ ((3 : ℝ) / 5)⌋₊).sigma fun r =>
    (primChars r).filter fun χ => ∃ t ∈ Set.Icc (-TMel N) (TMel N),
      (log N) ^ (-(20 : ℝ)) * (dyadicPrimes y₁).card < ‖Pchi y₁ χ t‖

open Classical in
/-- `F_bad(y₁,u₀)`: conductors `r ∈ (y₁^{3/5}, Q_AP]` with some primitive `χ*` and `|t| ≤ T_Mel`
such that `|C₁(χ*, it)| = |P_{y₁}(χ*, it)|^{u₀} > θ_ls |P(y₁)|^{u₀}`. -/
noncomputable def Fbad (N : ℝ) (y₁ u₀ : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊(y₁ : ℝ) ^ ((3 : ℝ) / 5)⌋₊ (QAP y₁ u₀)).filter fun r =>
    ∃ χ ∈ primChars r, ∃ t ∈ Set.Icc (-TMel N) (TMel N),
      θls N * ((dyadicPrimes y₁).card : ℝ) ^ u₀ < ‖Pchi y₁ χ t‖ ^ u₀

/-- The prime tuples `(p₁, …, p_{4u₀−1}) ∈ P(y₁)^{4u₀−1}`. -/
def primeTuples (y₁ u₀ : ℕ) : Finset (Fin (4 * u₀ - 1) → ℕ) :=
  Fintype.piFinset fun _ => dyadicPrimes y₁

open Classical in
/-- The main-term density `ν(X₀; y₁, u₀)`. -/
noncomputable def nu (X₀ : ℝ) (y₁ u₀ : ℕ) : ℝ :=
  1 / (4 * u₀).factorial * ∑ p ∈ primeTuples y₁ u₀,
    if X₀ / y₁ ≤ (∏ i, p i : ℕ) ∧ ((∏ i, p i : ℕ) : ℝ) ≤ 2 * X₀ / y₁ then
      1 / ((∏ i, p i : ℕ) : ℝ) else 0

/-- The window-averaged density `ν̄(X₀, H; y₁, u₀)`. -/
noncomputable def nubar (X₀ H : ℝ) (y₁ u₀ : ℕ) : ℝ :=
  1 / ((4 * u₀).factorial * H) * ∑ p ∈ primeTuples y₁ u₀,
    max 0 (min (X₀ + H) (y₁ * (∏ i, p i : ℕ)) - max X₀ (y₁ * (∏ i, p i : ℕ) / 2)) /
      ((∏ i, p i : ℕ) : ℝ)

/-- `(2R+1)^{−1} ∑_{|t| ≤ R} w̃(z₀ + m_AP t)`. -/
noncomputable def avgW (y₁ u₀ z₀ mAP R : ℕ) : ℝ :=
  1 / (2 * R + 1 : ℝ) * ∑ t ∈ Finset.Icc (-(R : ℤ)) R, (wt y₁ u₀ (z₀ + mAP * t) : ℝ)

/-- **L3.5(2)**, first half (`paper.txt` proof of (2)): `|X_heavy| ≤ (ln N)^83`, via Lemma 3.2
(`LargeSieve`) with `Q = ⌊y₁^{3/5}⌋`, `X = y₁²`, `T = T_Mel`, the fourth-moment bound
`≤ 6000 (ln y₁)³ |P(y₁)|⁴ ≤ (ln N)³ |P(y₁)|⁴`, and Chebyshev. -/
theorem lemma_3_5_2_xheavy (hLS : LargeSieve) (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ → ((Xheavy P.N y₁).card : ℝ) ≤ (log P.N) ^ 83 := by
  sorry

/-- **L3.5(2)**, second half (`paper.txt` proof of (2)): `|F_bad| ≤ L_N(1/3, 1.46)`, via Lemma 3.2
with `Q = Q_AP`, `X = x₁`, second moment `≤ 240 (ln N)(3u₀ ln y₁)^{u₀} |P(y₁)|^{2u₀}`, `θ_ls⁻² =
L_N(1/3,1.20)` and Chebyshev. -/
theorem lemma_3_5_2_fbad (hLS : LargeSieve) (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ → ((Fbad P.N y₁ u₀).card : ℝ) ≤ L13 P.N 1.46 := by
  sorry

/-- **L3.5(2)** `|X_heavy| ≤ (ln N)^83`, `|F_bad| ≤ L_N(1/3, 1.46)`. -/
theorem lemma_3_5_2 (hLS : LargeSieve) (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ →
      ((Xheavy P.N y₁).card : ℝ) ≤ (log P.N) ^ 83 ∧
      ((Fbad P.N y₁ u₀).card : ℝ) ≤ L13 P.N 1.46 :=
  -- UNCHECKED: `.and`/`.mono` assembly never elaborated (binder order of the `fun`).
  ((lemma_3_5_2_xheavy hLS hPNT).and (lemma_3_5_2_fbad hLS hPNT)).mono fun P _ h y₁ u₀ hA =>
    ⟨h.1 y₁ u₀ hA, h.2 y₁ u₀ hA⟩

/-- **L3.5(3)** two-sided local-limit bound `ν ≍ u₀^{-1/2} Z_P^{4u₀-1}/(4u₀)!`
(`paper.txt` "Proof of (3): local limit bounds": tent-function Fourier lower bound, Berry–Esseen
type upper bound; inputs: `PNTWithError`). -/
theorem lemma_3_5_3_sandwich (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ → ∀ X₀ : ℝ, 0 < X₀ →
      |4 * u₀ * (log y₁ - κ0) - log X₀| ≤ 2 →
      1 / (10 * sqrt u₀) * ZP y₁ ^ (4 * u₀ - 1) / (4 * u₀).factorial ≤ nu X₀ y₁ u₀ ∧
      nu X₀ y₁ u₀ ≤ 3 / sqrt u₀ * ZP y₁ ^ (4 * u₀ - 1) / (4 * u₀).factorial := by
  sorry

/-- **L3.5(3)** `L_N(1/3,-0.97) ≤ ½ (5 u₀ ln y₁)^{-4u₀}`. Proof: `y₁ ≤ Q₀` and
`2 r₀ ln Q₀ ≤ ln N`, `2 r₀ ≥ 3Υ − 3` give `5 u₀ ln y₁ ≤ ln N` (using `4u₀ ≤ 0.96 Υ`), hence
`(5 u₀ ln y₁)^{4u₀} ≤ (ln N)^{4u₀} = exp(4u₀ ln ln N) ≤ exp(0.96 Υ ln ln N) = exp(0.96 Λ)`,
and `exp(0.01 Λ) ≥ 2`. (The admissibility hypothesis `(8u₀ ln y₁)^{u₀} ≤ L_N(1/3,0.25)` is not
needed.) -/
theorem lemma_3_5_3_Lbound : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ →
      L13 P.N (-0.97) ≤ (1 / 2) * (5 * u₀ * log y₁) ^ (-(4 * (u₀ : ℝ))) := by
  apply EvParams.of_eventually
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  intro y u hA
  -- UNCHECKED: `unfold` of the `Admissible` def and the `obtain` pattern (6 conjuncts)
  unfold Params.Admissible at hA
  obtain ⟨hB, hyQ, hu10, -, h4u, -⟩ := hA
  have hU : (10 : ℝ) ^ 6 ≤ Ups (P.N : ℝ) := hL.U
  have hlogN : (10 : ℝ) ^ 4 ≤ log (P.N : ℝ) := hL.logN
  have hlam : (10 : ℝ) ^ 4 ≤ Lambda13 (P.N : ℝ) := hL.lam
  have hll0 : 0 ≤ log (log (P.N : ℝ)) := by linarith [hL.loglog]
  have hlogN0 : 0 < log (P.N : ℝ) := by linarith
  have hB2 : (1 : ℝ) < P.B := by
    have h2 : (2 : ℝ) ^ 100 ≤ P.B := by exact_mod_cast Params.B_ge hP hL
    have h1 : (1 : ℝ) < 2 ^ 100 := one_lt_pow₀ (by norm_num) (by norm_num)
    linarith
  have hy1 : (1 : ℝ) < y :=
    lt_of_lt_of_le (Real.one_lt_rpow hB2 (by norm_num)) hB
  have hylog : 0 < log (y : ℝ) := Real.log_pos hy1
  have hyQ' : (y : ℝ) ≤ P.Q0 := by exact_mod_cast hyQ
  -- UNCHECKED: `logQ0_bounds` explicit-arg order / `(by linarith)` for `40 ≤ Ups`
  obtain ⟨hr1, -, hr40, -, -, -, hup⟩ := Params.logQ0_bounds hP (by linarith) hL.pow
  have hlogy : log (y : ℝ) ≤ log (P.Q0 : ℝ) := Real.log_le_log (by linarith) hyQ'
  have e1 : (3 * Ups (P.N : ℝ) - 3) * log (y : ℝ) ≤ 2 * (P.r0 : ℝ) * log (y : ℝ) :=
    mul_le_mul_of_nonneg_right hr1 hylog.le
  have e2 : 2 * (P.r0 : ℝ) * log (y : ℝ) ≤ 2 * (P.r0 : ℝ) * log (P.Q0 : ℝ) :=
    mul_le_mul_of_nonneg_left hlogy (by positivity)
  have hu : (10 : ℝ) ≤ u := le_trans (le_max_left _ _) hu10
  have h5u : 5 * (u : ℝ) ≤ 3 * Ups (P.N : ℝ) - 3 := by linarith
  have e3 : 5 * (u : ℝ) * log (y : ℝ) ≤ (3 * Ups (P.N : ℝ) - 3) * log (y : ℝ) :=
    mul_le_mul_of_nonneg_right h5u hylog.le
  have hx : 5 * (u : ℝ) * log (y : ℝ) ≤ log (P.N : ℝ) := by linarith
  have hx0 : 0 < 5 * (u : ℝ) * log (y : ℝ) := by positivity
  have hz : (5 * (u : ℝ) * log (y : ℝ)) ^ (4 * (u : ℝ)) ≤ (log (P.N : ℝ)) ^ (4 * (u : ℝ)) :=
    Real.rpow_le_rpow hx0.le hx (by positivity)
  have hzpos : 0 < (5 * (u : ℝ) * log (y : ℝ)) ^ (4 * (u : ℝ)) := Real.rpow_pos_of_pos hx0 _
  have hΛ : Ups (P.N : ℝ) * log (log (P.N : ℝ)) = Lambda13 (P.N : ℝ) :=
    Ups_mul_loglog (by linarith)
  have hexp : (log (P.N : ℝ)) ^ (4 * (u : ℝ)) ≤ exp (0.96 * Lambda13 (P.N : ℝ)) := by
    rw [Real.rpow_def_of_pos hlogN0]
    apply Real.exp_le_exp.2
    rw [← hΛ]
    have : 4 * (u : ℝ) ≤ 0.96 * Ups (P.N : ℝ) := h4u
    -- UNCHECKED: nlinarith closes `ℓ*(4u) ≤ Υ*ℓ*0.96`-shaped goal (else use mul_comm + linarith)
    nlinarith [mul_le_mul_of_nonneg_left this hll0]
  have hb : 2 ≤ exp (0.01 * Lambda13 (P.N : ℝ)) := by
    have := Real.add_one_le_exp (0.01 * Lambda13 (P.N : ℝ))
    linarith
  have ha0 : 0 < exp (0.96 * Lambda13 (P.N : ℝ)) := Real.exp_pos _
  have hab : exp (0.97 * Lambda13 (P.N : ℝ)) =
      exp (0.96 * Lambda13 (P.N : ℝ)) * exp (0.01 * Lambda13 (P.N : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2z : 2 * (5 * (u : ℝ) * log (y : ℝ)) ^ (4 * (u : ℝ)) ≤
      exp (0.97 * Lambda13 (P.N : ℝ)) := by
    rw [hab]
    have h1 := mul_le_mul_of_nonneg_right hb ha0.le
    linarith
  -- UNCHECKED: final `rw`/`calc` shape after `unfold L13` and `rpow_neg`
  have hinv := inv_anti₀ (by positivity) h2z
  unfold L13
  rw [Real.rpow_neg hx0.le]
  have : exp (-0.97 * Lambda13 (P.N : ℝ)) = (exp (0.97 * Lambda13 (P.N : ℝ)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [this]
  calc (exp (0.97 * Lambda13 (P.N : ℝ)))⁻¹
      ≤ (2 * (5 * (u : ℝ) * log (y : ℝ)) ^ (4 * (u : ℝ)))⁻¹ := hinv
    _ = 1 / 2 * ((5 * (u : ℝ) * log (y : ℝ)) ^ (4 * (u : ℝ)))⁻¹ := by
        rw [mul_inv]; ring

/-- **L3.5(3)** `ν ≥ ½ (5 u₀ ln y₁)^{-4u₀}` (`paper.txt` local-limit lower bound combined with
`Z_P ≥ 1/(2 ln y₁)`, `(4u₀)! ≤ (4u₀)^{4u₀}`). -/
theorem lemma_3_5_3_lower (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ → ∀ X₀ : ℝ, 0 < X₀ →
      |4 * u₀ * (log y₁ - κ0) - log X₀| ≤ 2 →
      (1 / 2) * (5 * u₀ * log y₁) ^ (-(4 * (u₀ : ℝ))) ≤ nu X₀ y₁ u₀ := by
  sorry

/-- **L3.5(3)** bounds for the universal density `ν`. -/
theorem lemma_3_5_3_bounds (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ → ∀ X₀ : ℝ, 0 < X₀ →
      |4 * u₀ * (log y₁ - κ0) - log X₀| ≤ 2 →
      1 / (10 * sqrt u₀) * ZP y₁ ^ (4 * u₀ - 1) / (4 * u₀).factorial ≤ nu X₀ y₁ u₀ ∧
      nu X₀ y₁ u₀ ≤ 3 / sqrt u₀ * ZP y₁ ^ (4 * u₀ - 1) / (4 * u₀).factorial ∧
      L13 P.N (-0.97) ≤ (1 / 2) * (5 * u₀ * log y₁) ^ (-(4 * (u₀ : ℝ))) ∧
      (1 / 2) * (5 * u₀ * log y₁) ^ (-(4 * (u₀ : ℝ))) ≤ nu X₀ y₁ u₀ :=
  -- UNCHECKED: `.and`/`.mono` assembly never elaborated (`h.1.1`/`h.1.2`/`h.2` projections).
  (((lemma_3_5_3_sandwich hPNT).and lemma_3_5_3_Lbound).and (lemma_3_5_3_lower hPNT)).mono
    fun P _ h y₁ u₀ hA X₀ hX hs =>
      ⟨(h.1.1 y₁ u₀ hA X₀ hX hs).1, (h.1.1 y₁ u₀ hA X₀ hX hs).2, h.1.2 y₁ u₀ hA,
        h.2 y₁ u₀ hA X₀ hX hs⟩

/-- **L3.5(3)** continuity of `ν` (`paper.txt` ~1590–1640: shifting `X₀` by a factor
`1 ± e^{-29 (ln ln N)²}` changes the window `[X₀/y₁, 2X₀/y₁]` only on a set of relative `Q`-mass
`≪ e^{-28.5 (ln ln N)²}` by the local limit bound). -/
theorem lemma_3_5_3_continuity_nu (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ → ∀ X₀ : ℝ, 0 < X₀ →
      |4 * u₀ * (log y₁ - κ0) - log X₀| ≤ 2 →
      ∀ X₀' : ℝ, |X₀' - X₀| ≤ exp (-29 * P.llN ^ 2) * X₀ →
        |nu X₀' y₁ u₀ - nu X₀ y₁ u₀| ≤ exp (-28 * P.llN ^ 2) * nu X₀ y₁ u₀ := by
  sorry

/-- **L3.5(3)** continuity of `ν̄` against `ν` (same argument; `ν̄` is an average of
window-overlap fractions of width `H' ≤ X₀ e^{-29 (ln ln N)²}`). -/
theorem lemma_3_5_3_continuity_nubar (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ → ∀ X₀ : ℝ, 0 < X₀ →
      |4 * u₀ * (log y₁ - κ0) - log X₀| ≤ 2 →
      ∀ X₀' H' : ℝ, |X₀' - X₀| ≤ exp (-29 * P.llN ^ 2) * X₀ → 0 < H' →
        H' ≤ X₀ * exp (-29 * P.llN ^ 2) →
        |nubar X₀' H' y₁ u₀ - nu X₀ y₁ u₀| ≤ exp (-28 * P.llN ^ 2) * nu X₀ y₁ u₀ := by
  sorry

/-- **L3.5(3)** continuity of `ν` and `ν̄`. -/
theorem lemma_3_5_3_continuity (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ → ∀ X₀ : ℝ, 0 < X₀ →
      |4 * u₀ * (log y₁ - κ0) - log X₀| ≤ 2 →
      ∀ X₀' H' : ℝ, |X₀' - X₀| ≤ exp (-29 * P.llN ^ 2) * X₀ → 0 < H' →
        H' ≤ X₀ * exp (-29 * P.llN ^ 2) →
        |nu X₀' y₁ u₀ - nu X₀ y₁ u₀| ≤ exp (-28 * P.llN ^ 2) * nu X₀ y₁ u₀ ∧
        |nubar X₀' H' y₁ u₀ - nu X₀ y₁ u₀| ≤ exp (-28 * P.llN ^ 2) * nu X₀ y₁ u₀ :=
  -- UNCHECKED: `.and`/`.mono` assembly never elaborated (binder order).
  ((lemma_3_5_3_continuity_nu hPNT).and (lemma_3_5_3_continuity_nubar hPNT)).mono
    fun P _ h y₁ u₀ hA X₀ hX hs X₀' H' hX' hH hH' =>
      ⟨h.1 y₁ u₀ hA X₀ hX hs X₀' hX', h.2 y₁ u₀ hA X₀ hX hs X₀' H' hX' hH hH'⟩

/-- **L3.5(3)** comparability of tuned densities: for a fixed cap `Y_k` and two scales
`X*, X*' ∈ [B^40, N]` in the range of Lemma 2.8(4) with `|ln X*' − ln X*| ≤ Υ(N)`,
`ν(X*'; y*', u₀')/ν(X*; y*, u₀) ≤ (ln N)^5`. -/
theorem lemma_3_5_3_comparability (hPNT : PNTWithError) : EvParams fun P =>
    ∀ (k : ℕ) (X X' : ℚ) (b b' : ℝ), 2 ≤ k → k ≤ P.J → b ≤ 0.96 → b' ≤ 0.96 →
      P.TunedGood X k b → P.TunedGood X' k b' →
      (P.B : ℝ) ^ 40 ≤ X → (X : ℝ) ≤ P.N → (P.B : ℝ) ^ 40 ≤ X' → (X' : ℝ) ≤ P.N →
      |log X' - log X| ≤ Ups P.N →
      nu X' (P.tuned X' k).2 (P.tuned X' k).1 ≤
        (log P.N) ^ 5 * nu X (P.tuned X k).2 (P.tuned X k).1 := by
  sorry

/-- Common hypotheses of Lemma 3.5(4). -/
def AP4Hyp (P : Params) (y₁ u₀ z₀ mAP : ℕ) : Prop :=
  P.Admissible y₁ u₀ ∧ (omega mAP : ℝ) ≤ 2 * log P.N ∧
    (Nat.gcd z₀ mAP : ℝ) ≤ (y₁ : ℝ) ^ ((3 : ℝ) / 10) ∧ |4 * u₀ * (log y₁ - κ0) - log z₀| ≤ 2

/- **L3.5(4)(a)** `lemma_3_5_4a` is in `Sec3/Lemma354a.lean`. -/

/-- **L3.5(4)(b)** unconditional upper bound, for every modulus. -/
theorem lemma_3_5_4b (hBT : BrunTitchmarsh) (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP u' : ℕ, AP4Hyp P y₁ u₀ z₀ mAP →
      1 ≤ u' → u' ≤ 2 * u₀ → 1 ≤ R →
      let H : ℝ := 2 * mAP * R
      6 * mAP * (z₀ / H) ≤ ((y₁ : ℝ) / 2) ^ (u' + 1) → H ≤ z₀ / 2 →
      avgW y₁ u₀ z₀ mAP R ≤
        20 * sqrt u₀ * (u' + 1) * (3 * (u' + 1) * log y₁) ^ u' * nu z₀ y₁ u₀ := by
  sorry

end IntegerFactorization
