module

public import IntegerFactorization.Sec4.Lemma43.LatticeAux

@[expose] public section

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
threshold of `u₀(·,B), ℓ_*(·,B)` (`thresholds_card`, `tuned_threshold`, `abs_nu_nubar_sub_nu_le`),
which cost `≪ (ln N)^5 M_G^{-1} μ_rat` (`nu_comp`, `nuB_le_avg`); the tail `e > E₁` costs
`(ln N)^5 L_N(1/3,−1/2) μ_rat` (Lemma 3.6(2)); the primitive pairs outside `B*` cost
`(ln N)^5 e^{−28(ln ln N)²} μ_rat` (skewed primitive pairs, `B_bad-a`, rounding boundary).
Proof (Lean, `LatticeAux.lean`): `Λ ∩ B* ⊆ Λ ∩ B_{q₀} ∩ prim` (`inLam_of_cross`);
`lat_prim_sum_le` (cells of side `⌊E/(16 M_G)⌋`, `cell_sum_le`, `cell_count_le`,
`nuB_cell_cont`, `bad_cell_card`, `cell_err_total`); `prim_sum_le` (`box_skew_prim_card`,
`mu_card_bada_L13`, `mu_card_round_sharp`, `nuB_le_max`); `μ_rat ≥ 0` from `far_total_sharp`.
The error terms are bounded relative to `∑_{B*} ν/q₀` and `μ_rat`; the statement keeps the
`e^{−27(ln ln N)²} μ_rat` term. -/
theorem far_lattice_main (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s,
      ∑ w' ∈ (P.Bstar q s).filter (fun w' : ℤ × ℤ => (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1),
        P.nuB q s w' ≤ (1 + exp (-27 * P.llN ^ 2)) * (∑ w'' ∈ P.Bstar q s, P.nuB q s w'' / q) +
          exp (-27 * P.llN ^ 2) * P.μrat q s := by
  classical
  refine ((((lat_prim_sum_le hC).and (prim_sum_le hC)).and (far_total_sharp hC)).and
    Params.evLargeN).mono ?_
  rintro P hP ⟨⟨⟨hlat, hprim⟩, hsh⟩, hL⟩ q s hs w hw
  obtain ⟨hqp, -, -, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hwB := (Finset.mem_filter.1 hw).1
  obtain ⟨-, -, hb3, hb4⟩ := Params.box_facts hwB
  have hw2 : ¬ (q : ℤ) ∣ w.2 := by
    intro hd
    have hpos : (0 : ℤ) < w.2 := by
      have : (0 : ℝ) < w.2 := by linarith
      exact_mod_cast this
    have hle := Int.le_of_dvd hpos hd
    have : (q : ℝ) ≤ w.2 := by exact_mod_cast hle
    linarith
  -- `Λ ∩ B* ⊆ Λ ∩ B_q ∩ prim`
  have h1 : ∑ w' ∈ (P.Bstar q s).filter (fun w' : ℤ × ℤ => (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1),
      P.nuB q s w' ≤ ∑ w' ∈ (P.Bq q).filter (fun w' : ℤ × ℤ =>
          Params.InLam q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val w' ∧ Int.gcd w'.1 w'.2 = 1),
        P.nuB q s w' := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => P.nuB_nonneg q s _
    intro w' hw'
    obtain ⟨hw'B, hdvd⟩ := Finset.mem_filter.1 hw'
    obtain ⟨hw'q, hw'g, -⟩ := Finset.mem_filter.1 hw'B
    exact Finset.mem_filter.2 ⟨hw'q, inLam_of_cross hqp hw2 hdvd, hw'g⟩
  have h2 := hlat q s hs w hw
  have h3 := hprim q s hs
  have h4 := hsh q s hs
  set ε := exp (-27 * P.llN ^ 2) with hε
  set δ := exp (-28 * P.llN ^ 2) with hδ
  set SS := ∑ w' ∈ P.Bstar q s, P.nuB q s w' with hSS
  set Pr := ∑ w' ∈ (P.Bq q).filter (fun w' : ℤ × ℤ => Int.gcd w'.1 w'.2 = 1), P.nuB q s w'
    with hPr
  have hε0 : 0 < ε := exp_pos _
  have hε1 : ε ≤ 1 / 100000 := exp_le_inv_1e5 (by linarith only [hL.llN_sq])
  have hδε : δ ≤ ε / 4 := by
    have e1 : exp (-28 * P.llN ^ 2) = exp (-27 * P.llN ^ 2) * exp (-(P.llN ^ 2)) := by
      rw [← exp_add]; congr 1; ring
    have e2 : exp (-(P.llN ^ 2)) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [hL.llN_sq])
    have e3 := mul_le_mul_of_nonneg_left e2 hε0.le
    rw [hδ, e1]; linarith
  have hδ0 : 0 ≤ δ := (exp_pos _).le
  have hSS0 : 0 ≤ SS := Finset.sum_nonneg fun w _ => P.nuB_nonneg q s w
  have hsumdiv : ∑ w'' ∈ P.Bstar q s, P.nuB q s w'' / q = SS / q := by
    rw [hSS, Finset.sum_div]
  rw [hsumdiv] at h4 ⊢
  have hSSq : 0 ≤ SS / q := div_nonneg hSS0 hq0.le
  have hμ0 : 0 ≤ P.μrat q s := le_trans (mul_nonneg (by linarith) hSSq) h4
  have h5 : (1 + δ) / q * Pr ≤ (1 + δ) * (1 + ε / 4) * (SS / q) := by
    have e1 : (1 + δ) / q * Pr = (1 + δ) * (Pr / q) := by ring
    have e2 : (1 + δ) * (1 + ε / 4) * (SS / q) = (1 + δ) * ((1 + ε / 4) * SS / q) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hq0.le) (by linarith)
  have h6 : (1 + δ) * (1 + ε / 4) * (SS / q) + ε / 4 * (SS / q) ≤ (1 + ε) * (SS / q) := by
    have hc : (1 + δ) * (1 + ε / 4) + ε / 4 ≤ 1 + ε := by
      nlinarith [mul_le_mul_of_nonneg_left hδε hε0.le]
    have e : ((1 + δ) * (1 + ε / 4) + ε / 4) * (SS / q) =
        (1 + δ) * (1 + ε / 4) * (SS / q) + ε / 4 * (SS / q) := by ring
    have := mul_le_mul_of_nonneg_right hc hSSq
    linarith
  have h7 := mul_nonneg hε0.le hμ0
  linarith

open Classical in
/-- **L4.3 depth-3 leaf (uniform comparison along one lattice)** (PDF pp. 33–34): for
`(a, b) ∈ B*` (so `r = a b⁻¹` is non-skewed), `∑_{a' ∈ Λ_{q₀,r} ∩ B*} ν_{a'} ≤
(1 + e^{−26(ln ln N)²}) μ_rat` (weaker than the `1 + O(e^{−27(ln ln N)²})` of `far_lattice_main`
and `far_total_sharp`, from which it is derived). -/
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
