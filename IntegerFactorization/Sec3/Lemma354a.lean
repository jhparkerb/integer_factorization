module

public import IntegerFactorization.Sec3.Lemma354a.Assembly

@[expose] public section


/-!
# Lemma 3.5(4)(a) — Siegel-free short-interval AP asymptotic (PDF pp. 21–23), item L3.5(4a)

Depth 1: `lemma_3_5_4a` is proved from skeleton steps, one theorem per step.

Notation (PDF p. 21): `g = g_AP = gcd(z₀, m_AP)`, `m′ = m_AP/g`, `z₀′ = z₀/g`,
`H = 2m_AP R`, `X₀ = z₀ − m_AP R`, `δ₁ = H/X₀`, `η₁ = e^{−30(ln ln N)²}`; `w′ = c′₀,m′ ∗ c₁,m′^{∗3}`
counts the representations `n′ = m′₁ p₁ ⋯ p_{4u₀−1}` with `m′₁ ∈ I′ = (y₁/2g, y₁/g]`,
`gcd(m′₁, m′) = 1` and `pᵢ ∈ P_{m′}(y₁) = {p ∈ P(y₁) : p ∤ m′}`.

* `F_mul_avgW_eq_Sig`:
  `∑_{|t| ≤ R} w(z₀ + m_AP t) = ∑_{n′ ≡ z₀′ (m′)} w′(n′) 1_{[1,1+δ₁]}(g n′/X₀)`.
* Sandwich `Σ₋ ≤ Σ ≤ Σ₊` with the cutoffs `ψ±` of Lemma 3.1 (proved here: `Sig_mono`).
* `Sig_eq_Mψ_add_charSum` (proved): orthogonality mod `m′`,
  `Σ± = φ(m′)^{−1}(M±_prin + ∑_{χ ≠ χ₀} χ̄(z₀′) S±(χ))`.
* `abs_Mψ_div_D_sub_nu_le`, `norm_Sχ_div_D_le` + `card_X1_le` + `log_pow_83_mul_exp_neg34_le`,
  `norm_charSum_X2_div_D_le`: the three
  pieces, each `≤ ¼e^{−27(ln ln N)²} ν(z₀)` after division by `D = (2R+1)(4u₀)! φ(m′)`.
* `mAP_X0_pos_and_cutoff_params`: positivity and the ranges of `δ₁`, `η₁` needed by Lemma 3.1.

Depth 2 (`abs_Mψ_div_D_sub_nu_le`, `norm_Sχ_div_D_le`, `norm_charSum_X2_div_D_le` are proved from
sub-steps):
* `abs_Mψ_div_D_sub_nu_le` from `abs_Mψ_indicator_sub_nubarRed_le` (Lemma 3.3(1) on `J_P`),
  `abs_nubarRed_scaled_sub_nubar_le`, `abs_Mψ_sub_Mψ_indicator_le`
  (Lemma 3.1(1)), `abs_nu_nubar_sub_nu_le` and `principal_err_numeric` (proved).
* `norm_Sχ_div_D_le` from `Sχ_eq_tuples` (proved), `norm_inner_sum_le_heavyBound` (partial summation
  + Lemma 3.3(2))
  and `sum_heavyBound_div_D_le`.
* `norm_charSum_X2_div_D_le` from `norm_charSum_X2_le_mellin`, `norm_Qpoly_pow_le_θls`,
  `sum_norm_Qpoly_pow_le` (combined by the proved
  `sum_tbound`) and `rest_mellin_terms_le`.

The assembly gives `|avgW − ν(z₀)| ≤ ¾ e^{−27(ln ln N)²} ν(z₀)` internally (sandwich), and
`lemma_3_5_4a` states the weaker `|avgW − ν(z₀)| ≤ e^{−27(ln ln N)²} ν(z₀)`.
-/
