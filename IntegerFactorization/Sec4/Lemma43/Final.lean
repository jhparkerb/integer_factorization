module

public import IntegerFactorization.Sec4.Lemma43.Bins
public import Mathlib.Probability.UniformOn

@[expose] public section

/-!
# Lemma 4.3, part 7: slope-bin step, `card_subBlock_fail_le`, `lemma_4_3`.
-/

namespace IntegerFactorization

open Real
open Classical

open Classical in
/-- **L4.3 sub-step (good slope-bin part)** (PDF pp. 34–35): `∑_α N_{α,good}² =
∑_α N_{α,good}(N_{α,good} − 1) + ∑_α N_{α,good}`: the off-diagonal part (`bins_good_off`) and the
diagonal (`bins_good_diag`, absorbed since `M_bins ≤ μ_rat`) give `≤ (ln N)^{14}
M_bins^{-1}μ_rat²`. -/
theorem bins_good (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ g ∈ P.subBlock s, (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, ((P.binGood g.1 g.2 q α : ℕ) : ℝ) ^ 2 else 0) ≤
      (log (P.N : ℝ)) ^ 14 / (P.Mbins : ℝ) * P.μrat q s ^ 2 * (P.subBlock s).card := by
  classical
  have H := (((bins_good_diag hC).and (bins_good_off hC)).and (L13_le_μrat hC)).and
    Params.evLargeN
  refine H.mono fun P hP ⟨⟨⟨hd, ho⟩, hμ⟩, hL⟩ => ?_
  intro q s hs
  have h1 := hd q s hs
  have h2 := ho q s hs
  have hμ3 := hμ q s hs
  obtain ⟨hM1, hM2⟩ := Mbins_bounds hP hL
  have hMpos : (0 : ℝ) < P.Mbins := by linarith
  have hMμ : (P.Mbins : ℝ) ≤ P.μrat q s := by
    refine hM2.trans (le_trans ?_ hμ3)
    unfold L13
    exact exp_le_exp.2 (by nlinarith [hL.lam])
  have hμpos : 0 < P.μrat q s := by linarith
  have ht : (2 : ℝ) ≤ log (P.N : ℝ) := by linarith [hL.logN]
  have hI0 : (0 : ℝ) ≤ (P.subBlock s).card := Nat.cast_nonneg _
  have hpt : ∀ g ∈ P.subBlock s,
      (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, ((P.binGood g.1 g.2 q α : ℕ) : ℝ) ^ 2 else 0) ≤
      (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, (((P.binGood g.1 g.2 q α : ℕ) : ℝ) ^ 2 -
          ((P.binGood g.1 g.2 q α : ℕ) : ℝ)) else 0) +
      (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, ((P.binGood g.1 g.2 q α : ℕ) : ℝ) else 0) := by
    intro g _
    by_cases hc : g ∈ P.Gbox ∧ ¬ P.Eskew q g
    · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, ← Finset.sum_add_distrib]
      exact le_of_eq (Finset.sum_congr rfl fun α _ => by ring)
    · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc]; simp
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add h2 h1).trans ?_
  have ht8 : (0 : ℝ) ≤ (log (P.N : ℝ)) ^ 8 := pow_nonneg (by linarith) 8
  have key1 : (log (P.N : ℝ)) ^ 8 * P.μrat q s ≤
      (log (P.N : ℝ)) ^ 8 / (P.Mbins : ℝ) * P.μrat q s ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hMpos]
    nlinarith [mul_le_mul_of_nonneg_left hMμ (mul_nonneg ht8 hμpos.le)]
  have key2 : (log (P.N : ℝ)) ^ 13 + (log (P.N : ℝ)) ^ 8 ≤ (log (P.N : ℝ)) ^ 14 := by
    have h8 : (log (P.N : ℝ)) ^ 8 ≤ (log (P.N : ℝ)) ^ 13 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    have h14 : (log (P.N : ℝ)) ^ 14 = log (P.N : ℝ) * (log (P.N : ℝ)) ^ 13 := by ring
    have h13 : 0 < (log (P.N : ℝ)) ^ 13 := pow_pos (by linarith) 13
    nlinarith
  calc (log (P.N : ℝ)) ^ 13 / (P.Mbins : ℝ) * P.μrat q s ^ 2 * (P.subBlock s).card +
        (log (P.N : ℝ)) ^ 8 * P.μrat q s * (P.subBlock s).card
      ≤ (log (P.N : ℝ)) ^ 13 / (P.Mbins : ℝ) * P.μrat q s ^ 2 * (P.subBlock s).card +
        (log (P.N : ℝ)) ^ 8 / (P.Mbins : ℝ) * P.μrat q s ^ 2 * (P.subBlock s).card :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right key1 hI0)
    _ = ((log (P.N : ℝ)) ^ 13 + (log (P.N : ℝ)) ^ 8) / (P.Mbins : ℝ) * P.μrat q s ^ 2 *
        (P.subBlock s).card := by ring
    _ ≤ (log (P.N : ℝ)) ^ 14 / (P.Mbins : ℝ) * P.μrat q s ^ 2 * (P.subBlock s).card :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right key2 hMpos.le) (sq_nonneg _)) hI0

theorem bins_numeric : EvParams fun P =>
    6 * (L13 P.N (-8.5) + (log (P.N : ℝ)) ^ 14 / (P.Mbins : ℝ)) ≤ L13 P.N (-0.185) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN,
    eventually_const_mul_L13_le 24 (a := -8.5) (b := -0.185) (by norm_num),
    eventually_polylog_mul_L13_le 192 14 (a := -0.19) (b := -0.185) (by norm_num)]
    with N hL h1 h2 P hPN hP
  subst hPN
  have hlam := hL.lam
  have hlogN := hL.logN
  obtain ⟨hM1, -⟩ := Params.expWin_bounds hP.Mbins_win
  have hΛ := (abs_le.1 hP.Λ13h_near).1
  have e1 : exp (0.19 * Lambda13 (P.N : ℝ)) * exp (-0.19) ≤ exp (19 / 100 * (P.Λ13h : ℝ)) := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  have e2 : (0.81 : ℝ) ≤ exp (-0.19) := by linarith [add_one_le_exp (-0.19 : ℝ)]
  have hE : (100 : ℝ) ≤ exp (0.19 * Lambda13 (P.N : ℝ)) := by
    linarith [add_one_le_exp (0.19 * Lambda13 (P.N : ℝ))]
  have hE0 := exp_pos (0.19 * Lambda13 (P.N : ℝ))
  have hMb : (3 / 10) * exp (0.19 * Lambda13 (P.N : ℝ)) ≤ (P.Mbins : ℝ) := by
    have := mul_le_mul_of_nonneg_left e2 hE0.le
    linarith
  have hMpos : (0 : ℝ) < P.Mbins := by linarith
  have hL19 : L13 P.N (-0.19) * exp (0.19 * Lambda13 (P.N : ℝ)) = 1 := by
    unfold L13; rw [← exp_add]; norm_num
  have hL19pos : 0 < L13 P.N (-0.19) := by unfold L13; exact exp_pos _
  have hlog0 : (0 : ℝ) ≤ (log (P.N : ℝ)) ^ 14 := pow_nonneg (by linarith) 14
  have hdiv : (log (P.N : ℝ)) ^ 14 / (P.Mbins : ℝ) ≤ 10 / 3 * ((log (P.N : ℝ)) ^ 14 *
      L13 P.N (-0.19)) := by
    rw [div_le_iff₀ hMpos]
    have h3 := mul_le_mul_of_nonneg_left hMb hL19pos.le
    have h4 := mul_le_mul_of_nonneg_left h3 hlog0
    have h5 : (log (P.N : ℝ)) ^ 14 * (L13 P.N (-0.19) * exp (0.19 * Lambda13 (P.N : ℝ))) =
        (log (P.N : ℝ)) ^ 14 := by rw [hL19, mul_one]
    linarith
  have hpow : (log (P.N : ℝ)) ^ 14 ≤ (log (P.N : ℝ) + 1) ^ 14 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 14
  have h5b := mul_le_mul_of_nonneg_right hpow hL19pos.le
  have hL185 : 0 < L13 P.N (-0.185) := by unfold L13; exact exp_pos _
  linarith

open Classical in
/-- **L4.3 step (slope bins)** (PDF pp. 34–35): `∑_{|α−β|≤1} N_αN_β ≤ 3∑ N_α²`, split
`N_α` over `B_bad-a`; the bad part has `E_I ≤ L_N(1/3,−8.5)μ_rat²`; the good part, expanded
over the `≤ 16` candidate tuned pairs (diagonal, boundary fibers, interior fibers by
L3.5(4)(b)), gives `E_I[3∑N_α²] ≤ (ln N)^{15}M_bins^{−1}μ_rat² ≤ L_N(1/3,−0.185)μ_rat²`. -/
theorem sum_subBlock_adjSum_le (hC : ClassicalInputs) : EvParams fun P => ∀ q s,
    P.LocalSetting q s →
      ∑ g ∈ P.subBlock s, (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then P.adjSum g.1 g.2 q else 0) ≤
        L13 P.N (-0.185) * P.μrat q s ^ 2 * (P.subBlock s).card := by
  classical
  have H := ((bins_bad hC).and (bins_good hC)).and bins_numeric
  refine H.mono fun P _ ⟨⟨hB, hG⟩, hnum⟩ => ?_
  intro q s hs
  have hb := hB q s hs
  have hg := hG q s hs
  have hpt : ∀ g ∈ P.subBlock s,
      (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then P.adjSum g.1 g.2 q else 0) ≤
      6 * ((if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
          ∑ α ∈ Finset.range P.Mbins, ((P.binBad g.1 g.2 q α : ℕ) : ℝ) ^ 2 else 0) +
        (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
          ∑ α ∈ Finset.range P.Mbins, ((P.binGood g.1 g.2 q α : ℕ) : ℝ) ^ 2 else 0)) := by
    intro g _
    by_cases hc : g ∈ P.Gbox ∧ ¬ P.Eskew q g
    · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]
      refine (P.adjSum_le g.1 g.2 q).trans ?_
      have h1 : ∀ α ∈ Finset.range P.Mbins, ((P.binCount g.1 g.2 q α : ℕ) : ℝ) ^ 2 ≤
          2 * (((P.binBad g.1 g.2 q α : ℕ) : ℝ) ^ 2 + ((P.binGood g.1 g.2 q α : ℕ) : ℝ) ^ 2) := by
        intro α _
        have h' : ((P.binCount g.1 g.2 q α : ℕ) : ℝ) ≤
            ((P.binGood g.1 g.2 q α : ℕ) : ℝ) + ((P.binBad g.1 g.2 q α : ℕ) : ℝ) := by
          exact_mod_cast P.binCount_le g.1 g.2 q α
        have h0 : (0 : ℝ) ≤ ((P.binCount g.1 g.2 q α : ℕ) : ℝ) := Nat.cast_nonneg _
        have h2 := mul_self_le_mul_self h0 h'
        nlinarith [h2, sq_nonneg (((P.binGood g.1 g.2 q α : ℕ) : ℝ) -
          ((P.binBad g.1 g.2 q α : ℕ) : ℝ))]
      have := Finset.sum_le_sum h1
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at this
      linarith
    · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc]; simp
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hX : 0 ≤ P.μrat q s ^ 2 * ((P.subBlock s).card : ℝ) := by positivity
  have h4 := mul_le_mul_of_nonneg_right hnum hX
  nlinarith [h4, hb, hg]

/-- **L4.3 step (numerics)**. -/
theorem card_subBlock_fail_numeric : EvParams fun P =>
    2 * L13 P.N 3.80 ≤ L13 P.N 3.82 ∧ 8 * (log P.N / log 2) ≤ L13 P.N 3.82 ∧
      40000 * L13 P.N (-0.005) ≤ 1 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_const_mul_L13_le 2 (a := 3.80) (b := 3.82) (by norm_num),
    polylog_le_L13 (8 / log 2) 1 (δ := 3.82) (by norm_num),
    eventually_polylog_L13_le 40000 0 (ε := 0.005) (η := 1) (by norm_num) (by norm_num),
    eventually_log_ge 0] with N h1 h2 h3 h4 P hPN _
  subst hPN
  refine ⟨h1, ?_, by simpa using h3⟩
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  calc 8 * (log (P.N : ℝ) / log 2) = 8 / log 2 * log (P.N : ℝ) := by ring
    _ ≤ 8 / log 2 * (log (P.N : ℝ) + 1) ^ 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ L13 P.N 3.82 := h2

/-! ### Assembly -/

namespace Params

variable {P : Params}

theorem adjSum_nonneg (g₀ g₁ q : ℕ) : 0 ≤ P.adjSum g₀ g₁ q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

theorem blockIdx_lt {g : ℕ} (hg : g ∈ Finset.Icc P.G (2 * P.G)) : P.blockIdx g < P.nG := by
  rw [Finset.mem_Icc] at hg
  unfold blockIdx
  rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
  calc (g - P.G) * P.nG < (P.G + 1) * P.nG := Nat.mul_lt_mul_of_pos_right (by omega) nG_pos
    _ = P.nG * (P.G + 1) := mul_comm _ _

theorem G0_filter_block (s : ℕ × ℕ) :
    P.G0.filter (fun g => (P.blockIdx g.1, P.blockIdx g.2) = s) = P.subBlock s := by
  ext ⟨a, b⟩
  simp only [G0, subBlock, block, Finset.mem_filter, Finset.mem_product, Prod.ext_iff]
  tauto

open Classical in
/-- Counting over `G₀` is counting over the sub-blocks. -/
theorem card_G0_filter (p : ℕ × ℕ → Prop) :
    ((P.G0.filter p).card : ℝ) =
      ∑ s ∈ Finset.range P.nG ×ˢ Finset.range P.nG, (((P.subBlock s).filter p).card : ℝ) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g => (P.blockIdx g.1, P.blockIdx g.2))
    (t := Finset.range P.nG ×ˢ Finset.range P.nG)]
  · push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← G0_filter_block, Finset.filter_filter, Finset.filter_filter]
    congr 2
    ext g; simp only [and_comm]
  · intro g hg
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hg).1
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 (blockIdx_lt h1),
      Finset.mem_range.2 (blockIdx_lt h2)⟩

end Params

-- The local assembly (union bound, Chebyshev, three Markov steps) is one long proof.
open Classical in
/-- **L4.3 local statement** (PDF p. 32): for admissible `q₀` and a sub-block `I`,
`Pr_I[(g₀, g₁) ∈ G_box and (q₀ ∣ g₀g₁ or q₀ ∉ Q₀(g₀, g₁))] ≤ 1/300`. -/
theorem card_subBlock_fail_le (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    300 * (((P.subBlock s).filter (P.Fail q)).card : ℝ) ≤ (P.subBlock s).card := by
  have H := ((card_subBlock_eskew_le.and (L13_le_μrat hC)).and
    ((sum_subBlock_Wrat_sq_le hC).and (sum_subBlock_Prune_le hC))).and
    ((Wrat_sub_Prune_le_card_Rq0.and (sum_subBlock_adjSum_le hC)).and card_subBlock_fail_numeric)
  refine H.mono fun P _ ⟨⟨⟨hskew, hmu⟩, hvar, hprune⟩, ⟨hdet, hbins⟩, n1, n2, n3⟩ => ?_
  intro q s hset
  set I := P.subBlock s with hI
  set μ := P.μrat q s with hμ
  set W := P.Wrat q s with hW
  set Lb := L13 P.N (-0.18) with hLb
  have hμL := hmu q s hset
  have hμpos : 0 < μ := lt_of_lt_of_le (exp_pos _) hμL
  have hLbpos : 0 < Lb := exp_pos _
  -- `I` is nonempty, and `∑ W = |I| μ`
  have hIpos : (0 : ℝ) < I.card := by
    rcases Nat.eq_zero_or_pos I.card with h | h
    · exfalso
      have : μ = 0 := by rw [hμ, Params.μrat, ← hI, h]; simp
      linarith
    · exact_mod_cast h
  have hsumW : ∑ g ∈ I, W g = I.card * μ := by
    rw [hμ, Params.μrat, ← hI, ← hW]; field_simp
  -- the four bad events
  set p1 : ℕ × ℕ → Prop := P.Eskew q
  set p2 : ℕ × ℕ → Prop := fun g => W g < 3 / 4 * μ
  set p3 : ℕ × ℕ → Prop := fun g => μ / 8 < P.Prune q s g
  set p4 : ℕ × ℕ → Prop := fun g =>
    (g ∈ P.Gbox ∧ ¬ P.Eskew q g) ∧ Lb * (μ / 2) ^ 2 < P.adjSum g.1 g.2 q
  have hsub : I.filter (P.Fail q) ⊆
      ((I.filter p1 ∪ I.filter p2) ∪ I.filter p3) ∪ I.filter p4 := by
    intro g hg
    obtain ⟨hgI, hF⟩ := Finset.mem_filter.1 hg
    by_cases h1 : p1 g
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hgI, h1⟩)))
    by_cases h2 : p2 g
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hgI, h2⟩)))
    by_cases h3 : p3 g
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hgI, h3⟩))
    by_cases h4 : p4 g
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hgI, h4⟩)
    exfalso
    obtain ⟨hgG, hF⟩ := hF
    have hsk : ¬ P.Eskew q g := h1
    have h2 : 3 / 4 * μ ≤ W g := not_lt.1 h2
    have h3 : (P.Prune q s g : ℝ) ≤ μ / 8 := not_lt.1 h3
    have h4 : P.adjSum g.1 g.2 q ≤ Lb * (μ / 2) ^ 2 := not_lt.1 fun h => h4 ⟨⟨hgG, hsk⟩, h⟩
    have hq1 : ¬ q ∣ g.1 * g.2 := fun h => hsk (Or.inl h)
    have hq2 : P.NonSkewed q (Params.rrat g.1 g.2 q) := by
      by_contra h; exact hsk (Or.inr h)
    have hR := hdet q s hset g hgI hgG hsk
    have hR' : μ / 2 ≤ ((P.Rq0 g.1 g.2 q).card : ℝ) := by
      have : log P.N / log 2 ≤ μ / 8 := by linarith
      linarith
    -- `q` is rationally good
    have hqA := hset.2.1
    unfold Params.admPrimes Params.halfPrimes at hqA
    obtain ⟨hqH, hqexc, hq3N⟩ := Finset.mem_filter.1 hqA
    obtain ⟨hqrange, hqprime⟩ := Finset.mem_filter.1 hqH
    have hroot : q ∈ P.rootPrimes g.1 g.2 := by
      unfold Params.rootPrimes
      refine Finset.mem_filter.2 ⟨hqrange, hqprime, fun hd => ?_⟩
      rw [mul_assoc] at hd
      rcases (Nat.Prime.dvd_mul hqprime).1 hd with h | h
      · exact hq3N h
      · exact hq1 h
    have hgood : q ∈ P.goodRootPrimes g.1 g.2 := by
      unfold Params.goodRootPrimes
      refine Finset.mem_filter.2 ⟨hroot, hq2, hqexc, ?_, ?_⟩
      · linarith
      · have : Lb * (μ / 2) ^ 2 ≤ Lb * ((P.Rq0 g.1 g.2 q).card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hR' 2) hLbpos.le
        exact h4.trans this
    rcases hF with hF | hF
    · exact hq1 hF
    · exact hF hgood
  -- counting bounds
  have hc1 := hskew q s hset
  have hc2 : μ ^ 2 / 16 * ((I.filter p2).card : ℝ) ≤ 1 / 100000 * I.card * μ ^ 2 := by
    have hm := markov_count I p2 (fun g => (W g - μ) ^ 2) (fun _ _ => sq_nonneg _) (μ ^ 2 / 16)
      (fun g _ hg => by
        simp only [p2] at hg
        have : μ / 4 ≤ μ - W g := by linarith
        nlinarith)
    have hexp : ∑ g ∈ I, (W g - μ) ^ 2 = ∑ g ∈ I, W g ^ 2 - I.card * μ ^ 2 := by
      have : ∀ g ∈ I, (W g - μ) ^ 2 = W g ^ 2 + (-2 * μ) * W g + μ ^ 2 := fun g _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsumW, Finset.sum_const, nsmul_eq_mul]
      ring
    have hv := hvar q s hset
    rw [hexp] at hm
    linarith
  have hc3 : μ / 8 * ((I.filter p3).card : ℝ) ≤ 1 / 10 ^ 8 * μ * I.card :=
    (markov_count I p3 (fun g => (P.Prune q s g : ℝ)) (fun _ _ => by positivity) (μ / 8)
      (fun g _ hg => hg.le)).trans (hprune q s hset)
  have hc4 : Lb * (μ / 2) ^ 2 * ((I.filter p4).card : ℝ) ≤
      L13 P.N (-0.185) * μ ^ 2 * I.card :=
    (markov_count I p4 (fun g => if g ∈ P.Gbox ∧ ¬ P.Eskew q g then P.adjSum g.1 g.2 q else 0)
      (fun g _ => by split_ifs <;> simp [Params.adjSum_nonneg])
      (Lb * (μ / 2) ^ 2) (fun g _ hg => by rw [ite_eq_left hg.1]; exact hg.2.le)).trans
      (hbins q s hset)
  -- normalize
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hb2 : ((I.filter p2).card : ℝ) ≤ 16 / 100000 * I.card := by
    have : μ ^ 2 * (((I.filter p2).card : ℝ) - 16 / 100000 * I.card) ≤ 0 := by nlinarith
    nlinarith [mul_nonpos_iff.1 this]
  have hb3 : ((I.filter p3).card : ℝ) ≤ 8 / 10 ^ 8 * I.card := by
    have : μ * (((I.filter p3).card : ℝ) - 8 / 10 ^ 8 * I.card) ≤ 0 := by nlinarith
    nlinarith [mul_nonpos_iff.1 this]
  have hb4 : ((I.filter p4).card : ℝ) ≤ 1 / 10000 * I.card := by
    have hsplit : L13 P.N (-0.185) = Lb * L13 P.N (-0.005) := by
      rw [hLb, L13_mul]; norm_num
    rw [hsplit] at hc4
    have hpos : 0 < Lb * μ ^ 2 := by positivity
    have : Lb * μ ^ 2 * (((I.filter p4).card : ℝ) - 4 * L13 P.N (-0.005) * I.card) ≤ 0 := by
      nlinarith
    have h' : ((I.filter p4).card : ℝ) ≤ 4 * L13 P.N (-0.005) * I.card := by
      nlinarith [mul_nonpos_iff.1 this]
    nlinarith
  have hcard := (Finset.card_le_card hsub).trans
    (((Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)))
  have hcardR : (((I.filter (P.Fail q))).card : ℝ) ≤ (I.filter p1).card + (I.filter p2).card +
      (I.filter p3).card + (I.filter p4).card := by exact_mod_cast hcard
  linarith

-- The global assembly (sum over sub-blocks and primes, Markov) is one long proof.
open Classical in
/-- Lemma 4.3 in counts: at least `9/10` of `G_box` has `|Q₀(g₀, g₁)| ≥ (4/5)|P₀(g₀, g₁)|`;
and `|G_box| > |[G,2G]²|/4`. -/
theorem card_Gbox_good_ge (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ((P.G + 1) ^ 2 : ℝ) < 4 * P.Gbox.card ∧
    (9 / 10 : ℝ) * P.Gbox.card ≤
      (P.Gbox.filter fun g =>
        (4 : ℝ) / 5 * (P.rootPrimes g.1 g.2).card ≤ (P.goodRootPrimes g.1 g.2).card).card := by
  have H := (card_Gbox_gt_quarter.and (card_admPrimes_lt_rootPrimes hC)).and
      (card_subBlock_fail_le hC)
  refine H.mono fun P _ ⟨⟨hbox, hprimes⟩, hloc⟩ => ?_
  intro hN
  have hbox := hbox hN
  refine ⟨hbox, ?_⟩
  set T := P.admPrimes
  set S := P.halfPrimes
  set F : ℕ × ℕ → ℝ := fun g => ((T.filter fun q => P.Fail q g).card : ℝ) with hF
  -- `|G₀| = (G+1)²`
  have hG0 : (P.G0.card : ℝ) = (P.G + 1) ^ 2 := by
    unfold Params.G0
    rw [Finset.card_product, Nat.card_Icc]; push_cast
    rw [show (2 * P.G + 1 - P.G : ℕ) = P.G + 1 by omega]; push_cast; ring
  have hG0s : (P.G0.card : ℝ) =
      ∑ s ∈ Finset.range P.nG ×ˢ Finset.range P.nG, ((P.subBlock s).card : ℝ) := by
    have := Params.card_G0_filter (P := P) (fun _ => True)
    simpa only [Finset.filter_true] using this
  -- `∑_{G₀} F ≤ |T| |G₀| / 300`
  have hsumF : ∑ g ∈ P.G0, F g ≤ T.card * P.G0.card / 300 := by
    have h1 : ∑ g ∈ P.G0, F g = ∑ q ∈ T, ((P.G0.filter (P.Fail q)).card : ℝ) := by
      simp only [hF, Finset.card_filter]
      push_cast
      exact Finset.sum_comm
    have h2 : ∀ q ∈ T, ((P.G0.filter (P.Fail q)).card : ℝ) ≤ P.G0.card / 300 := by
      intro q hq
      rw [Params.card_G0_filter, hG0s, Finset.sum_div]
      refine Finset.sum_le_sum fun s hs => ?_
      obtain ⟨hs1, hs2⟩ := Finset.mem_product.1 hs
      have := hloc q s ⟨hN, hq, Finset.mem_range.1 hs1, Finset.mem_range.1 hs2⟩
      linarith
    rw [h1]
    calc _ ≤ ∑ q ∈ T, (P.G0.card : ℝ) / 300 := Finset.sum_le_sum h2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- the bad set
  set Bd := P.Gbox.filter fun g =>
    ¬ (4 : ℝ) / 5 * (P.rootPrimes g.1 g.2).card ≤ (P.goodRootPrimes g.1 g.2).card
  have hBd : ∀ g ∈ Bd, 2 * (T.card : ℝ) / 15 < F g ∧ F g ≤ T.card := by
    intro g hg
    obtain ⟨hgG, hlt⟩ := Finset.mem_filter.1 hg
    push Not at hlt
    refine ⟨?_, by simp only [hF]; exact_mod_cast Finset.card_filter_le _ _⟩
    have hsub : P.rootPrimes g.1 g.2 \ P.goodRootPrimes g.1 g.2 ⊆
        (S \ T) ∪ T.filter fun q => P.Fail q g := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_sdiff.1 hq
      have hqS : q ∈ S := by
        unfold Params.rootPrimes at hq1
        obtain ⟨hr, hp, _⟩ := Finset.mem_filter.1 hq1
        exact Finset.mem_filter.2 ⟨hr, hp⟩
      by_cases hqT : q ∈ T
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hqT, hgG, Or.inr hq2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hqS, hqT⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hsd := Finset.card_sdiff_add_card_eq_card (s := P.goodRootPrimes g.1 g.2)
      (t := P.rootPrimes g.1 g.2) (Finset.filter_subset _ _)
    have hcR : ((P.rootPrimes g.1 g.2).card : ℝ) ≤ (P.goodRootPrimes g.1 g.2).card +
        (S \ T).card + F g := by
      simp only [hF]; exact_mod_cast (by omega :
        (P.rootPrimes g.1 g.2).card ≤ (P.goodRootPrimes g.1 g.2).card + (S \ T).card +
          (T.filter fun q => P.Fail q g).card)
    have hp := hprimes hN g hgG
    linarith
  -- Markov over `(g₀, g₁)`
  have hBd_le : (Bd.card : ℝ) ≤ P.Gbox.card / 10 := by
    rcases Finset.eq_empty_or_nonempty Bd with h | ⟨g₀, hg₀⟩
    · rw [h]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    have hTpos : (0 : ℝ) < T.card := by
      obtain ⟨h1, h2⟩ := hBd g₀ hg₀; linarith
    have hm : 2 * (T.card : ℝ) / 15 * Bd.card ≤ ∑ g ∈ P.G0, F g := by
      have hsubG : Bd ⊆ P.G0 := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      calc 2 * (T.card : ℝ) / 15 * Bd.card = ∑ g ∈ Bd, 2 * (T.card : ℝ) / 15 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ g ∈ Bd, F g := Finset.sum_le_sum fun g hg => (hBd g hg).1.le
        _ ≤ ∑ g ∈ P.G0, F g := Finset.sum_le_sum_of_subset_of_nonneg hsubG
            fun g _ _ => by simp only [hF]; positivity
    have : 2 * (T.card : ℝ) / 15 * Bd.card ≤ T.card * (4 * P.Gbox.card) / 300 := by
      refine hm.trans (hsumF.trans ?_)
      rw [hG0]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbox.le hTpos.le) (by norm_num)
    have h' : (T.card : ℝ) * (2 / 15 * Bd.card - P.Gbox.card / 75) ≤ 0 := by linarith
    have := (mul_nonpos_iff.1 h')
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · linarith
    · linarith
  have hsplit := Finset.card_filter_add_card_filter_not (s := P.Gbox)
    (fun g => (4 : ℝ) / 5 * (P.rootPrimes g.1 g.2).card ≤ (P.goodRootPrimes g.1 g.2).card)
  have hsplitR : ((P.Gbox.filter fun g =>
      (4 : ℝ) / 5 * (P.rootPrimes g.1 g.2).card ≤ (P.goodRootPrimes g.1 g.2).card).card : ℝ) +
      Bd.card = P.Gbox.card := by exact_mod_cast hsplit
  linarith

open MeasureTheory ProbabilityTheory in
/-- **Lemma 4.3** (level-0 rational base-`(g₀, g₁)` smoothing; PDF p. 32, `paper.txt:2591-2617`).
Let `N ≥ N₀` have no prime factors `≤ B`. For `(g₀, g₁) ∼ Unif(G_box)` (sampled by rejection
from `(ℤ ∩ [G, 2G])²` with acceptance probability `|G_box|/(G+1)² > 1/4`), with probability at
least `9/10` the set `Q₀(g₀, g₁)` of rationally good primes (`goodRootPrimes`) satisfies
`|Q₀(g₀, g₁)| ≥ (4/5)|P₀(g₀, g₁)|`. -/
theorem lemma_4_3 (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    (1 / 4 : ℝ) < P.Gbox.card / ((P.G + 1) ^ 2 : ℝ) ∧
    ENNReal.ofReal (9 / 10) ≤ uniformOn (P.Gbox : Set (ℕ × ℕ))
      {g | (4 : ℝ) / 5 * (P.rootPrimes g.1 g.2).card ≤ (P.goodRootPrimes g.1 g.2).card} := by
  refine (card_Gbox_good_ge hC).mono fun P _ h hB => ?_
  obtain ⟨hbox, hcnt⟩ := h hB
  have hpos : (0 : ℝ) < P.Gbox.card := by
    have : (0 : ℝ) < ((P.G + 1) ^ 2 : ℝ) := by positivity
    linarith
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [← uniformOn_inter_self (Finset.finite_toSet _)]
    have hset : (P.Gbox : Set (ℕ × ℕ)) ∩ {g | (4 : ℝ) / 5 * (P.rootPrimes g.1 g.2).card ≤
        (P.goodRootPrimes g.1 g.2).card} = ((P.Gbox.filter fun g =>
          (4 : ℝ) / 5 * (P.rootPrimes g.1 g.2).card ≤ (P.goodRootPrimes g.1 g.2).card :
            Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      ext g; simp
    rw [hset, uniformOn_apply_finset, Finset.inter_eq_right.2 (Finset.filter_subset _ _),
      ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hpos.ne')) (Or.inl (by simp)),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hcnt

end IntegerFactorization
