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

/-- **L3.5(2)** `|X_heavy| ≤ (ln N)^83`, `|F_bad| ≤ L_N(1/3, 1.46)`. -/
theorem lemma_3_5_2 (hLS : LargeSieve) (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ →
      ((Xheavy P.N y₁).card : ℝ) ≤ (log P.N) ^ 83 ∧
      ((Fbad P.N y₁ u₀).card : ℝ) ≤ L13 P.N 1.46 := by
  sorry

/-- **L3.5(3)** bounds for the universal density `ν`. -/
theorem lemma_3_5_3_bounds (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ → ∀ X₀ : ℝ, 0 < X₀ →
      |4 * u₀ * (log y₁ - κ0) - log X₀| ≤ 2 →
      1 / (10 * sqrt u₀) * ZP y₁ ^ (4 * u₀ - 1) / (4 * u₀).factorial ≤ nu X₀ y₁ u₀ ∧
      nu X₀ y₁ u₀ ≤ 3 / sqrt u₀ * ZP y₁ ^ (4 * u₀ - 1) / (4 * u₀).factorial ∧
      L13 P.N (-0.97) ≤ (1 / 2) * (5 * u₀ * log y₁) ^ (-(4 * (u₀ : ℝ))) ∧
      (1 / 2) * (5 * u₀ * log y₁) ^ (-(4 * (u₀ : ℝ))) ≤ nu X₀ y₁ u₀ := by
  sorry

/-- **L3.5(3)** continuity of `ν` and `ν̄`. -/
theorem lemma_3_5_3_continuity (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ → ∀ X₀ : ℝ, 0 < X₀ →
      |4 * u₀ * (log y₁ - κ0) - log X₀| ≤ 2 →
      ∀ X₀' H' : ℝ, |X₀' - X₀| ≤ exp (-29 * P.llN ^ 2) * X₀ → 0 < H' →
        H' ≤ X₀ * exp (-29 * P.llN ^ 2) →
        |nu X₀' y₁ u₀ - nu X₀ y₁ u₀| ≤ exp (-28 * P.llN ^ 2) * nu X₀ y₁ u₀ ∧
        |nubar X₀' H' y₁ u₀ - nu X₀ y₁ u₀| ≤ exp (-28 * P.llN ^ 2) * nu X₀ y₁ u₀ := by
  sorry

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

/-- **L3.5(4)(a)** Siegel-free short-interval AP asymptotic. -/
theorem lemma_3_5_4a (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP : ℕ, AP4Hyp P y₁ u₀ z₀ mAP →
      mAP ≤ QAP y₁ u₀ → (∀ f ∈ Fbad P.N y₁ u₀, ¬ f ∣ mAP) →
      let H : ℝ := 2 * mAP * R
      let X₀ : ℝ := (z₀ : ℝ) - mAP * R
      X₀ * L13 P.N (-1 / 5) ≤ H → H ≤ X₀ * exp (-29 * P.llN ^ 2) →
      |avgW y₁ u₀ z₀ mAP R - nu z₀ y₁ u₀| ≤ exp (-27 * P.llN ^ 2) * nu z₀ y₁ u₀ := by
  sorry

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
