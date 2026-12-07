module

public import IntegerFactorization.Sec6.DescentCostOps
public import IntegerFactorization.Sec6.TunedCoarse

@[expose] public section

/-!
# The parameter facts behind Lemma 4.6(1) for the capped `DescentTree` (PDF pp. 39–40)

The proof of Lemma 4.6(1) (PDF p. 40): "By Lemma 2.8(3), root children lie in
`⊔_{j₁=2}^{J−1} I_{j₁}`, and children of `q ∈ I_j` lie in `(B, y(j)] = ⊔_{j′=j+2}^{J−1} I_{j′}` …
Every evaluated integer obeys `1 ≤ f_ι(a) ≤ 2 M E_{Q₀}^d = N^{δτ/2+o(1)} = N^{1/12+o(1)} ≤
N^{1/10}`, `1 ≤ n_rat ≤ 4E_{Q₀}G/Q₀ ≤ L_N(2/3, 3) ≤ N^{1/10}`, and `1 ≤ Δ_t ≤ E²_{Q₀} ≤
L_N(2/3, 0.35) ≤ N^{1/10}`." `DescCtx.Num X` collects these facts (and the crude size facts
the cost count uses), for the descent context `X` of an outer phase; `num_eventually`
(Sec6/DescentCostNum.lean) proves them for large `N`.

`DescCtx.DescHyp X` is what Steps 1–2 of the outer phase establish about `X = σ.X` and what the
proof uses: `X.C.Hyp` (Definition 4.1's hypotheses: `(g₀, g₁) ∈ G_box`, `N` has no prime factor
`≤ B`, `gcd(g₀ g₁, 3N) = 1`, `h₀` monic irreducible; Lemma 4.3 and Step 1 of Definition 6.1,
PDF pp. 32, 45) and `c̃⁽¹⁾, c̃⁽²⁾ ∈ B̃` (the Lemma 4.2(2) draws lie in `L̃_N ∩ B̃`, PDF p. 29).
-/

namespace IntegerFactorization

open Real

namespace DescCtx

/-- **The hypotheses on the descent context** under which the cost bounds of `DescentTree`
hold. Each is established by Steps 1–2 of the outer phase for `X = σ.X`:
* `X.C.Hyp`: `BaseHyp` (no prime factor of `N` is `≤ B`: Definition 6.1's input; `G ≤ g₀, g₁ ≤ 2G`,
  `gcd(g₀, g₁) = gcd(g₀ g₁, N) = 1`: the `G_box` draw of Step 1, Lemma 4.3, PDF pp. 32, 45),
  `gcd(g₀ g₁, 3) = 1` (the same draw), `h̄ᵢ < 3` and `h₀` irreducible (the `irredF3` draw of
  Step 1, §2.1, PDF p. 8);
* `c̃⁽¹⁾, c̃⁽²⁾ ∈ B̃ = [−W, W]^{d+1}` (the two Lemma 4.2(2) draws of Step 1 return points of
  `L̃_N ∩ B̃`, PDF pp. 29–30, 45). -/
def DescHyp (X : DescCtx) : Prop := X.C.Hyp ∧ X.c₁ ∈ X.C.Bt ∧ X.c₂ ∈ X.C.Bt

/-- **The size hypotheses on the descent context** (enough for the worst-case space, Step 2,
PDF p. 47): `g₀, g₁ ≤ N` (the `G_box` draw, PDF p. 32), `h̄ᵢ < 3` (the `irredF3` draw),
`c̃⁽ι⁾ ∈ B̃` (the accepted lattice points of the Lemma 4.2(2) draws lie in the box `B_R`, every
radius `R_i ≤ W`, PDF p. 30). The space bounds of `DescentTree` read only these. -/
def DescHypBox (X : DescCtx) : Prop :=
  (X.C.g₀ ≤ X.C.N ∧ X.C.g₁ ≤ X.C.N) ∧ (∀ i, X.C.hbar i < 3) ∧
    ∀ ι, X.vec ι ∈ X.C.Bt

/-- **The hypotheses on the descent context that hold on every coin sequence**: those of
`DescHypBox` with `c̃⁽ι⁾ ∈ L̃_N ∩ B̃` (the Lemma 4.2(2) draws return points of `L̃_N ∩ B_R`, every
radius `R_i ≤ W`, PDF p. 30: "`c̃ := c̃₀ + B_lat k ∈ L̃_N`"). Steps 1–2 give these on every coin
sequence (`SetupOKAll`, Sec6/SetupCostC.lean). -/
def DescHypAll (X : DescCtx) : Prop :=
  (X.C.g₀ ≤ X.C.N ∧ X.C.g₁ ≤ X.C.N) ∧ (∀ i, X.C.hbar i < 3) ∧
    ∀ ι, X.vec ι ∈ X.C.LNBt

/-- The every-coin-sequence hypotheses give the size hypotheses (`L̃_N ∩ B̃ ⊆ B̃`). -/
theorem DescHypAll.box {X : DescCtx} (h : X.DescHypAll) : X.DescHypBox :=
  ⟨h.1, h.2.1, fun ι => X.C.LNBt_subset (h.2.2 ι)⟩

/-- The almost-sure hypotheses imply the size hypotheses (with `2G ≤ N`). -/
theorem DescHyp.box {X : DescCtx} (h : X.DescHyp) (hG : 2 * X.C.P.G ≤ X.C.N) : X.DescHypBox := by
  obtain ⟨hC, hc₁, hc₂⟩ := h
  refine ⟨⟨by have := hC.1.2.2.1; omega, by have := hC.1.2.2.2.2.1; omega⟩, hC.2.2.1,
    fun ι => ?_⟩
  cases ι; exacts [hc₁, hc₂]

/-- The size estimates of the proof of Lemma 4.6(1) (PDF p. 40), used only for its range clause
(every integer passed to `Factor` lies in `[2, N^{1/10}]`, `lemma_4_6_1`), which the expected
time uses (Step 4, PDF p. 49): they need the polynomials' coefficient box `c̃ ∈ B̃`, which holds
almost surely. -/
structure Tenth (X : DescCtx) : Prop where
  /-- `1 ≤ f_ι(a) ≤ … ≤ N^{1/10}` (PDF p. 40). -/
  f_le : ∀ q, X.C.P.B < q → q ≤ X.C.P.Q0 → ∀ w ∈ X.C.P.Bq q, ∀ ι,
    (X.fs ι w : ℝ) ≤ (X.C.N : ℝ) ^ ((1 : ℝ) / 10)
  /-- `1 ≤ n_rat ≤ 4 E_{Q₀} G / Q₀ ≤ N^{1/10}` (PDF p. 40). -/
  nrat_le : ∀ q, X.C.P.B < q → q ≤ X.C.P.Q0 → ∀ w ∈ X.C.P.Bq q,
    (((w.1 * (X.C.g₁ : ℤ) - w.2 * (X.C.g₀ : ℤ)) / (q : ℤ) : ℤ) : ℝ) ≤
      (X.C.N : ℝ) ^ ((1 : ℝ) / 10)

/-- The parameter facts the cost of `DescentTree` uses (Lemma 2.8, PDF pp. 12–14; the size
estimates of the proof of Lemma 4.6(1), PDF p. 40). -/
structure Num (X : DescCtx) : Prop where
  four_le_J : 4 ≤ X.C.P.J
  J_le : X.C.P.J + 2 ≤ lg X.C.N
  d_le : X.C.P.d + 3 ≤ lg X.C.N
  Q0_le : 4 * X.C.P.Q0 + 1 ≤ X.C.N
  two_B_le : 2 * X.C.P.B ≤ X.C.P.Q0
  B_ge : 2 ≤ X.C.P.B
  E_rng : ∀ q, X.C.P.B < q → q ≤ X.C.P.Q0 → 8 ≤ X.C.P.Efun q ∧ X.C.P.Efun q ≤ X.C.P.Q0
  G_le : 2 * X.C.P.G ≤ X.C.N
  coef_le : X.C.P.M + 6 * X.C.P.W + 4 ≤ X.C.N
  M_pos : 1 ≤ X.C.P.M
  /-- `Δ_t ≤ E²_{Q₀} ≤ N^{1/10}` (PDF p. 40). -/
  Q0sq : ((X.C.P.Q0 * X.C.P.Q0 : ℕ) : ℝ) ≤ (X.C.N : ℝ) ^ ((1 : ℝ) / 10)
  /-- The tuned pair `(u₀, y*)` (Definition 2.7(3)) has `u₀ ≤ lg N` and `y* ≤ N`. -/
  tuned_le : ∀ (Y : ℚ) (k : ℕ), Y.den ≤ X.C.N →
    (X.C.P.tuned Y k).1 ≤ lg X.C.N ∧ (X.C.P.tuned Y k).2 ≤ X.C.N
  /-- Lemma 2.8(3): the children of a node of bucket `j` lie in buckets `≥ j + 2`. -/
  ladder : ∀ j p, j < X.C.P.J → X.C.P.B < p → p ≤ X.C.P.ycap j →
    ∃ j', j + 2 ≤ j' ∧ j' < X.C.P.J ∧ X.C.P.InBucket j' p
  bucket_eq : ∀ j q, j < X.C.P.J → X.C.P.InBucket j q → X.C.P.bucket q = j
  ycap_le : ∀ j, X.C.P.ycap j ≤ X.C.P.Q0
  Y_anti : ∀ i j, i ≤ j → j < X.C.P.J → X.C.P.Y j ≤ X.C.P.Y i
  H0_le : X.C.P.H0 ≤ X.C.N
  Tel_pos : 1 ≤ X.C.P.Tel
  Tbox_le : X.C.P.Tbox ≤ 10 ^ 6 * lg X.C.N ^ 3
  /-- `L_N(1/3, 2.05) ≤ N`. -/
  L13_le : L13 X.C.N 2.05 ≤ X.C.N
  /-- `T_try ≤ L_N(1/3, 2.05)` (PDF p. 49). -/
  Ttry_le : ∀ q, X.C.P.B < q → q ≤ X.C.P.Q0 → ∀ κ : ℝ, (κ = 2 ∨ κ = 2.75) →
    (X.C.P.Ttry q κ : ℝ) ≤ L13 X.C.N 2.05
  /-- `M_wed ≤ N` (the operand `M_wed` of the product `M_wed Δ_t` in the ancestor check,
  Definition 4.5(2), PDF pp. 38–39). -/
  Mwed_le : X.C.P.Mwed ≤ X.C.N
  /-- `P_log ≤ lg N`, so the precisions of Lemma 2.8 are within the descent's operand bound. -/
  Plog_le_lg : X.C.P.Plog ≤ lg X.C.N
  /-- `10^10 (ln N + 1)^3 ≤ N`: the parameter numerators and denominators are at most `N`. -/
  Nbig : 10 ^ 10 * (log (X.C.N : ℝ) + 1) ^ 3 ≤ (X.C.N : ℝ)
  L1h_pos : 0 < X.C.P.L1h
  Λ13h_pos : 0 < X.C.P.Λ13h
  L1h_le_lg : (X.C.P.L1h : ℝ) ≤ lg X.C.N + 1
  Λ13h_le_lg : (X.C.P.Λ13h : ℝ) ≤ lg X.C.N + 1
  L1h_rat : X.C.P.L1h.num.natAbs ≤ X.C.N ∧ X.C.P.L1h.den ≤ X.C.N
  Λ13h_rat : X.C.P.Λ13h.num.natAbs ≤ X.C.N ∧ X.C.P.Λ13h.den ≤ X.C.N
  /-- `L̂₁` is a multiple of `2^{-30}` (`Spec.dyadic`; the operand bounds of `EqTtry.eqTtryC`). -/
  L1h_dyadic : IsDyadic 30 X.C.P.L1h
  /-- `Λ̂_{1/3}` is a multiple of `2^{-30}`. -/
  Λ13h_dyadic : IsDyadic 30 X.C.P.Λ13h
  /-- The parameter facts of `Tuned.tunedC` (the operand bounds of `Tuned.detB_tunedC_ctx`). -/
  tuned_coarse : Tuned.Coarse X.C.P (lg X.C.N)

end DescCtx

end IntegerFactorization
