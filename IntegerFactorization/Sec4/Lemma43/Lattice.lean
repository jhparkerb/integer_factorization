import IntegerFactorization.Sec4.Lemma43.Far

/-!
# Lemma 4.3, part 4b: uniform comparison along one lattice (`far_lattice`).
-/

namespace IntegerFactorization

open Real
open Classical

open Classical in
/-- **L4.3 depth-3 leaf (one lattice versus all of `B*`)** (PDF pp. 33–34, "To compare
`∑_{a∈Λ_{q₀,r}∩B*} ν_a` against `μ_rat` uniformly in `r ∈ F^ns`"): for `(a, b) ∈ B*` (so
`r = a b⁻¹` is non-skewed),
`∑_{a' ∈ Λ_{q₀,r} ∩ B*} ν_{a'} ≤ (1 + e^{−27(ln ln N)²}) ∑_{B*} ν/q₀ + e^{−27(ln ln N)²} μ_rat`.
Proof (paper): partition `B_{q₀}` into `M_G²` equal sub-boxes `S` of side `≫ M_G^{-1}E ≫ ρ₀E₁`;
Möbius over `gcd` (`e ≤ E₁ = ⌊L_N(1/3,1/2)⌋`, `scaled_count_estimate`/`prim_main_est` with
`q₀` and with `1`) compares `#(Λ ∩ S prim)` with `#(S prim)/q₀` up to `1 + O(L_N(1/3,−0.49))`;
`ν_{a'}` varies by `1 + O(e^{−28(ln ln N)²})` over `S` off the `O(M_G)` sub-boxes meeting a jump
threshold of `u₀(·,B), ℓ_*(·,B)` (`thresholds_card`, `tuned_threshold`, `lemma_3_5_3_continuity`),
which cost `≪ (ln N)^5 M_G^{-1} μ_rat` (`nu_comp`, `nuB_le_avg`); the tail `e > E₁` costs
`(ln N)^5 L_N(1/3,−1/2) μ_rat` (Lemma 3.6(2)); the primitive pairs outside `B*` cost
`(ln N)^5 e^{−28(ln ln N)²} μ_rat` (`mu_card_primskew`, `mu_card_bada_L13`, `mu_card_round`). -/
theorem far_lattice_main (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s,
      ∑ w' ∈ (P.Bstar q s).filter (fun w' : ℤ × ℤ => (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1),
        P.nuB q s w' ≤ (1 + exp (-27 * P.llN ^ 2)) * (∑ w'' ∈ P.Bstar q s, P.nuB q s w'' / q) +
          exp (-27 * P.llN ^ 2) * P.μrat q s := by
  sorry

open Classical in
/-- **L4.3 depth-3 leaf (uniform comparison along one lattice)** (PDF pp. 33–34): for
`(a, b) ∈ B*` (so `r = a b⁻¹` is non-skewed), `∑_{a' ∈ Λ_{q₀,r} ∩ B*} ν_{a'} ≤
(1 + O(e^{−27(ln ln N)²})) μ_rat`: `far_lattice_main` and `far_total_sharp`. -/
theorem far_lattice (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s,
      ∑ w' ∈ (P.Bstar q s).filter (fun w' : ℤ × ℤ => (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1),
        P.nuB q s w' ≤ (1 + exp (-26 * P.llN ^ 2)) * P.μrat q s := by
  classical
  refine (((far_lattice_main hC).and (far_total_sharp hC)).and Params.evLargeN).mono ?_
  rintro P hP ⟨⟨hmain, hsh⟩, hL⟩ q s hs w hw
  have h1 := hmain q s hs w hw
  have h2 := hsh q s hs
  have hqp : q.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hs.2.1).1).2
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have hε1 : ε ≤ 1 / 100000 := exp_le_inv_1e5 (by linarith only [hL.llN_sq])
  have hε26 : ε ≤ exp (-26 * P.llN ^ 2) / 200 := by
    have e1 : exp (-27 * P.llN ^ 2) = exp (-26 * P.llN ^ 2) * exp (-(P.llN ^ 2)) := by
      rw [← exp_add]; congr 1; ring
    have e2 : exp (-(P.llN ^ 2)) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [hL.llN_sq])
    have e3 := mul_le_mul_of_nonneg_left e2 (exp_pos (-26 * P.llN ^ 2)).le
    rw [hε, e1]; linarith
  set S := ∑ w'' ∈ P.Bstar q s, P.nuB q s w'' / q with hS
  set T := ∑ w' ∈ (P.Bstar q s).filter (fun w' : ℤ × ℤ => (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1),
    P.nuB q s w' with hT
  set μ := P.μrat q s with hμ
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun w _ => div_nonneg (P.nuB_nonneg q s w) hq0.le
  have hμ0 : 0 ≤ μ := by
    have : (0 : ℝ) ≤ (1 - 6 * ε) * S := mul_nonneg (by linarith) hS0
    linarith
  have hE0 : 0 < exp (-26 * P.llN ^ 2) := exp_pos _
  -- `(1 - 6ε) T ≤ (1 + 2ε) μ`
  have h3 : (1 - 6 * ε) * T ≤ (1 + 2 * ε) * μ := by
    have a1 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - 6 * ε by linarith)
    have a2 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + ε by linarith)
    have a3 := mul_le_mul_of_nonneg_left hμ0 (show (0 : ℝ) ≤ ε * ε by positivity)
    nlinarith [a1, a2, a3]
  have h4 : (1 - 6 * ε) * T ≤ (1 - 6 * ε) * ((1 + exp (-26 * P.llN ^ 2)) * μ) := by
    have b1 : (1 + 2 * ε) * μ ≤ (1 - 6 * ε) * ((1 + exp (-26 * P.llN ^ 2)) * μ) := by
      have c1 : 1 + 2 * ε ≤ (1 - 6 * ε) * (1 + exp (-26 * P.llN ^ 2)) := by
        nlinarith [mul_pos hε0 hE0, mul_le_mul_of_nonneg_left hε1 hε0.le]
      calc (1 + 2 * ε) * μ ≤ ((1 - 6 * ε) * (1 + exp (-26 * P.llN ^ 2))) * μ :=
            mul_le_mul_of_nonneg_right c1 hμ0
        _ = _ := by ring
    linarith
  exact le_of_mul_le_mul_left h4 (by linarith)

end IntegerFactorization
