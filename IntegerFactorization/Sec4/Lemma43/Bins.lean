import IntegerFactorization.Sec4.Lemma43.Main

/-!
# Lemma 4.3, part 6: the diagonal and off-diagonal of the good slope bins.
-/

namespace IntegerFactorization

open Real
open Classical

namespace Params

variable (P : Params)

open Classical in
/-- The number of base pairs `g ∈ I` (`g ∈ G_box`, off `E_skew`) with `(a, b) ∈ R_{q₀}(g)`. -/
noncomputable def cntR (q : ℕ) (s : ℕ × ℕ) (w : ℤ × ℤ) : ℕ :=
  ((P.subBlock s).filter fun g => (g ∈ P.Gbox ∧ ¬ P.Eskew q g) ∧ w ∈ P.Rq0 g.1 g.2 q).card

open Classical in
/-- The number of base pairs `g ∈ I` (valid as in `cntR`) with `(a₁,b₁), (a₂,b₂) ∈ R_{q₀}(g)`. -/
noncomputable def cnt2 (q : ℕ) (s : ℕ × ℕ) (w₁ w₂ : ℤ × ℤ) : ℕ :=
  ((P.subBlock s).filter fun g =>
    (g ∈ P.Gbox ∧ ¬ P.Eskew q g) ∧ w₁ ∈ P.Rq0 g.1 g.2 q ∧ w₂ ∈ P.Rq0 g.1 g.2 q).card

open Classical in
/-- The rounding-boundary pairs of `B_{q₀}` off `B_{bad-a}`: the tuned pair of `z_{a,b}(g)` is not
constant on `I` (so `(a,b) ∉ B*`; at most `E² e^{−28(ln ln N)²}` of them,
`mu_card_round_sharp`). -/
noncomputable def Rd (q : ℕ) (s : ℕ × ℕ) : Finset (ℤ × ℤ) :=
  (P.Bq q).filter fun w => (¬ ∀ g ∈ P.subBlock s, P.tuned (zrat q g w) P.J = P.tbar q s w) ∧
    ¬ ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1

/-- Ordered pairs of distinct points of one lattice in one slope bin. -/
def binPair (q : ℕ) (w₁ w₂ : ℤ × ℤ) : Prop :=
  w₁ ≠ w₂ ∧ P.slopeBin w₁ = P.slopeBin w₂ ∧ (q : ℤ) ∣ w₁.1 * w₂.2 - w₁.2 * w₂.1

end Params


namespace Params

variable (P : Params)

open Classical in
/-- A good point of `R_{q₀}(g)`, `g` valid, lies in `B*` or in the rounding boundary `Rd`
(`R_{q₀}(g) ⊂ Λ_{q₀,r^{rat}}`, `r^{rat}` non-skewed, so only the last condition of `B*` can
fail). -/
theorem mem_Bstar_or_Rd {q : ℕ} (hq : q.Prime) {s : ℕ × ℕ} {g : ℕ × ℕ}
    (hv : ¬ P.Eskew q g) {w : ℤ × ℤ} (hw : w ∈ P.Rq0 g.1 g.2 q)
    (hf : ¬ ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) : w ∈ P.Bstar q s ∨ w ∈ P.Rd q s := by
  have hFq := Fact.mk hq
  obtain ⟨hwl, -⟩ := Finset.mem_filter.1 hw
  obtain ⟨hwL, hgcd⟩ := Finset.mem_filter.1 hwl
  obtain ⟨hwB, hlam⟩ := Finset.mem_filter.1 hwL
  have hns : P.NonSkewed q (rrat g.1 g.2 q) := by
    by_contra h; exact hv (Or.inr h)
  have hnd : ¬ q ∣ g.1 * g.2 := fun h => hv (Or.inl h)
  have hq2 : ¬ (q : ℤ) ∣ w.2 := by
    intro h2
    have h1 : (q : ℤ) ∣ w.1 := by
      have : (q : ℤ) ∣ w.1 - (rrat g.1 g.2 q : ℤ) * w.2 := hlam
      have h3 : (q : ℤ) ∣ (rrat g.1 g.2 q : ℤ) * w.2 := Dvd.dvd.mul_left h2 _
      have := dvd_add this h3
      simpa using this
    have := Int.dvd_gcd h1 h2
    rw [hgcd] at this
    have h4 : q = 1 := by simpa using this
    exact hq.one_lt.ne' h4
  have hrr : ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val = rrat g.1 g.2 q := by
    have hw2' : (w.2 : ZMod q) ≠ 0 := by
      intro h0; exact hq2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0)
    have h' : (q : ℤ) ∣ w.1 - (rrat g.1 g.2 q : ℤ) * w.2 := hlam
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
    push_cast at h'
    have : (w.1 : ZMod q) * (w.2 : ZMod q)⁻¹ = (rrat g.1 g.2 q : ZMod q) := by
      field_simp
      linear_combination h'
    rw [this, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (by
      unfold rrat; exact ZMod.val_lt _)
  by_cases hc : ∀ g' ∈ P.subBlock s, P.tuned (zrat q g' w) P.J = P.tbar q s w
  · left
    refine Finset.mem_filter.2 ⟨hwB, hgcd, fun f hf' hd => hf ⟨f, hf', hd⟩, ?_, hc⟩
    rw [hrr]; exact hns
  · right
    exact Finset.mem_filter.2 ⟨hwB, hc, hf⟩

open Classical in
/-- `∑_α N_{α,good} ≤ |R_{q₀}(g) ∖ B_{bad-a}|`: the slope bins are disjoint. -/
theorem sum_binGood_le (q : ℕ) (g : ℕ × ℕ) :
    ∑ α ∈ Finset.range P.Mbins, ((P.binGood g.1 g.2 q α : ℕ) : ℝ) ≤
      (((P.Rq0 g.1 g.2 q).filter fun w => ¬ ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1).card : ℝ) := by
  set S := (P.Rq0 g.1 g.2 q).filter fun w => ¬ ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1 with hS
  have h1 : ∀ α, P.binGood g.1 g.2 q α = (S.filter fun w => P.slopeBin w = α).card := by
    intro α; unfold binGood; congr 1; ext w; simp only [hS, Finset.mem_filter]; tauto
  rw [← Nat.cast_sum]
  refine Nat.cast_le.2 ?_
  simp_rw [h1]
  have h2 := Finset.card_eq_sum_card_fiberwise (f := P.slopeBin)
    (s := S.filter fun w => P.slopeBin w ∈ Finset.range P.Mbins) (t := Finset.range P.Mbins)
    (fun w hw => (Finset.mem_filter.1 hw).2)
  have h3 : ∀ α ∈ Finset.range P.Mbins,
      ((S.filter fun w => P.slopeBin w ∈ Finset.range P.Mbins).filter
        fun w => P.slopeBin w = α) = S.filter fun w => P.slopeBin w = α := by
    intro α hα; ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨⟨a, c ▸ hα⟩, c⟩
  rw [← h2.trans (Finset.sum_congr rfl fun α hα => congrArg Finset.card (h3 α hα))]
  exact Finset.card_le_card (Finset.filter_subset _ _)

open Classical in
/-- Swap of sums for `cntR`: the valid `g` for which a good point of `R_{q₀}(g)` lies in `U`. -/
theorem sum_good_le_cntR (s : ℕ × ℕ) (U : Finset (ℤ × ℤ))
    (hU : ∀ g ∈ P.subBlock s, ¬ P.Eskew q g → ∀ w ∈ P.Rq0 g.1 g.2 q,
      (¬ ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) → w ∈ U) :
    ∑ g ∈ P.subBlock s, (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, ((P.binGood g.1 g.2 q α : ℕ) : ℝ) else 0) ≤
      ∑ w ∈ U, (P.cntR q s w : ℝ) := by
  have hc : ∀ w, (P.cntR q s w : ℝ) = ∑ g ∈ P.subBlock s,
      (if (g ∈ P.Gbox ∧ ¬ P.Eskew q g) ∧ w ∈ P.Rq0 g.1 g.2 q then (1 : ℝ) else 0) := by
    intro w; unfold cntR; rw [Finset.card_filter]; push_cast; rfl
  simp_rw [hc]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun g hg => ?_
  split_ifs with hv
  · refine (P.sum_binGood_le q g).trans ?_
    have : ∑ w ∈ U, (if (g ∈ P.Gbox ∧ ¬ P.Eskew q g) ∧ w ∈ P.Rq0 g.1 g.2 q then (1 : ℝ) else 0)
        = ((U.filter fun w => w ∈ P.Rq0 g.1 g.2 q).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun w _ => by simp [hv]
    rw [this]
    exact_mod_cast Finset.card_le_card fun w hw => by
      obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
      exact Finset.mem_filter.2 ⟨hU g hg hv.2 w hw1 hw2, hw1⟩
  · exact Finset.sum_nonneg fun w _ => by split_ifs <;> norm_num

end Params

open Classical in
/-- **Diagonal, reduction** (PDF p. 34): `∑_α N_{α,good} ≤ |R_{q₀}(g) ∖ B_{bad-a}|`, and every
`(a,b) ∈ R_{q₀}(g) ∖ B_{bad-a}` (`g` valid) lies in `B*` or the rounding boundary (`R_{q₀}(g) ⊂
Λ_{q₀,r^{rat}}`, `r^{rat}` non-skewed, so only the last condition of `B*` can fail); swap the
sums over `g ∈ I` and `(a,b)`. -/
theorem bins_diag_reduce : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ g ∈ P.subBlock s, (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, ((P.binGood g.1 g.2 q α : ℕ) : ℝ) else 0) ≤
      ∑ w ∈ P.Bstar q s, (P.cntR q s w : ℝ) + ∑ w ∈ P.Rd q s, (P.cntR q s w : ℝ) := by
  refine ⟨0, fun P _ _ q s hs => ?_⟩
  have hq : q.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hs.2.1).1).2
  refine (P.sum_good_le_cntR s (P.Bstar q s ∪ P.Rd q s) fun g hg hv w hw hf => ?_).trans ?_
  · rcases P.mem_Bstar_or_Rd hq hv hw hf with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h
  · have := Finset.sum_union_inter (s₁ := P.Bstar q s) (s₂ := P.Rd q s)
      (f := fun w => (P.cntR q s w : ℝ))
    have h0 : 0 ≤ ∑ w ∈ P.Bstar q s ∩ P.Rd q s, (P.cntR q s w : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith

open Classical in
/-- **Diagonal, `B*` part** (PDF p. 34): for `(a,b) ∈ B*` and valid `g`, `(a,b) ∈ R_{q₀}(g)` gives
`1 ≤ 4u_cap Y_{a,b}(g)` (Lemma 3.5(1): `w̃ ∈ {1/(4u₀), 1}` on a squarefree argument, `u₀ ≤ u_cap`),
so `cntR ≤ 4u_cap ∑_g Y_{a,b}(g) ≤ 4u_cap(1+8e^{−27t²})|I|ν_{a,b}/q₀` (`rho_total`); sum over `B*`
with `far_total` and `u_cap ≤ 5 ln N`. -/
theorem bins_diag_star (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w ∈ P.Bstar q s, (P.cntR q s w : ℝ) ≤
      (log (P.N : ℝ)) ^ 8 / 2 * P.μrat q s * (P.subBlock s).card := by
  sorry

open Classical in
/-- **Diagonal, rounding-boundary part** (the paper's "`≤ 16` candidate tuned pairs"): for
`(a,b)` whose tuned pair varies over `I`, `1_{R} ≤ 4u_cap ∑_{c ∈ C_a} w̃_c(z_{a,b}(g))` over the
`≤ 4` candidate pairs; each fibre sum is `≪ (ln N)^{9/2}(|I|/q₀)ν` by Lemma 3.5(4)(b) with
`u' = 2`, comparability (3.5(3)) gives `ν ≤ (ln N)^5 ν_{B*}`, `|Rd| ≤ E² e^{−28t²}`
(`mu_card_round_sharp`), `ν E²/100 ≤ (ln N)^5 2q₀μ_rat` (`nuB_le_avg`). -/
theorem bins_diag_round (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w ∈ P.Rd q s, (P.cntR q s w : ℝ) ≤
      (log (P.N : ℝ)) ^ 8 / 2 * P.μrat q s * (P.subBlock s).card := by
  sorry

open Classical in
/-- **L4.3 depth-3 leaf (diagonal of the good bins)** (PDF p. 34): the diagonal
`a₁ = a₂` of `E_I[∑_α N_{α,good}²]` is `E_I[∑_α N_{α,good}] ≤ (ln N)^8 μ_rat` (each `a ∈ R_{q₀}`
satisfies `1 ≤ 4u_cap ∑_{(y,u) ∈ C_a} w̃_{y,u}(z_a)` over the `≤ 16` candidate tuned pairs, and the
`ν`'s agree within `(ln N)^5`). -/
theorem bins_good_diag (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ g ∈ P.subBlock s, (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, ((P.binGood g.1 g.2 q α : ℕ) : ℝ) else 0) ≤
      (log (P.N : ℝ)) ^ 8 * P.μrat q s * (P.subBlock s).card := by
  refine (((bins_diag_reduce.and (bins_diag_star hC)).and (bins_diag_round hC)).and
    Params.evLargeN).mono ?_
  rintro P hP ⟨⟨⟨hr, hs⟩, hd⟩, hL⟩ q s hq
  have h1 := hr q s hq
  have h2 := hs q s hq
  have h3 := hd q s hq
  linarith

/-- `lattice_bin_count` (PDF p. 34, "each slope bin `K_α` contains at most `E²/(q₀M_bins)` points
of `Λ_{q₀,r} ∩ B_{q₀}` for every `r ∈ F^ns`"): the sector `{a/b ∈ [3 + 5α/M, 3 + 5(α+1)/M)}`
has area `≤ 0.12 E²/M_bins`, and the tiling bound `latBox_tile_bounds` on `O(1)` thin strips adds
`O(ρ E)/q₀ ≪ E²/(q₀M_bins)` since `ρ ≤ E L_N(1/3,−1.49)` and `M_bins ≤ e^{Λ_{1/3}}`. -/
theorem lattice_bin_count : EvParams fun P => ∀ q rq : ℕ, q.Prime → P.B < q → q ≤ P.Q0 →
    rq < q → P.NonSkewed q rq → ∀ α : ℕ,
      (((P.latBox q rq).filter fun w => P.slopeBin w = α).card : ℝ) ≤
        (P.Efun q : ℝ) ^ 2 / (q * P.Mbins) := by
  sorry

open Classical in
/-- **Off-diagonal, reduction** (PDF pp. 34–35): `∑_α N_{α,good}(N_{α,good}−1)` counts ordered
pairs of distinct good points of `R_{q₀}(g)` in one bin; swap sums; both points lie in `B*` or in
the rounding boundary `Rd` (as in `bins_diag_reduce`), and `cnt2 = 0` unless `q₀ ∣ ab' − a'b`. -/
theorem bins_off_reduce : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ g ∈ P.subBlock s, (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, (((P.binGood g.1 g.2 q α : ℕ) : ℝ) ^ 2 -
          ((P.binGood g.1 g.2 q α : ℕ) : ℝ)) else 0) ≤
      ∑ w₁ ∈ P.Bstar q s, ∑ w₂ ∈ P.Bstar q s,
        (if P.binPair q w₁ w₂ then (P.cnt2 q s w₁ w₂ : ℝ) else 0) +
      ∑ w₁ ∈ P.Bstar q s ∪ P.Rd q s, ∑ w₂ ∈ P.Bstar q s ∪ P.Rd q s,
        (if P.binPair q w₁ w₂ ∧ (w₁ ∈ P.Rd q s ∨ w₂ ∈ P.Rd q s) then
          (P.cnt2 q s w₁ w₂ : ℝ) else 0) := by
  sorry

open Classical in
/-- **Off-diagonal, `B*` pairs** (PDF p. 35): `1 ≤ (4u_cap)² Y₁Y₂` on `R×R`; boundary fibres
(`g ∈ I_bdry`): `Y₁ ≤ 1` and `bdry_fibre`, partners `≤ E²/(q₀M_bins)` (`lattice_bin_count`,
`inLam_of_cross`), `ν`'s by `nuB_le_avg`, `nuB_sum_le`, `mu_lower_E`: `≪ L_N(1/3,−0.02)M^{-1}μ²`;
interior fibres: `small_pair` (valid for every `D`, `(ln N)^4`) with the same partner count and
`nuB_le_avg`, `nuB_sum_le`: `≪ u_cap²(ln N)^9 M^{-1}μ²`. -/
theorem bins_off_star (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w₁ ∈ P.Bstar q s, ∑ w₂ ∈ P.Bstar q s,
        (if P.binPair q w₁ w₂ then (P.cnt2 q s w₁ w₂ : ℝ) else 0) ≤
      (log (P.N : ℝ)) ^ 13 / (P.Mbins : ℝ) / 2 * P.μrat q s ^ 2 * (P.subBlock s).card := by
  sorry

open Classical in
/-- **Off-diagonal, pairs meeting the rounding boundary** (the paper's `≤ 16` candidate pairs):
as `bins_diag_round` with two candidate sets and Lemma 3.5(4)(b) (`u' = 2`) along the shifted
lines; `≤ (ln N)^{30} e^{−28t²}M^{-1}μ²` using `|Rd| ≤ E²e^{−28t²}` and `lattice_bin_count`. -/
theorem bins_off_round (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w₁ ∈ P.Bstar q s ∪ P.Rd q s, ∑ w₂ ∈ P.Bstar q s ∪ P.Rd q s,
        (if P.binPair q w₁ w₂ ∧ (w₁ ∈ P.Rd q s ∨ w₂ ∈ P.Rd q s) then
          (P.cnt2 q s w₁ w₂ : ℝ) else 0) ≤
      (log (P.N : ℝ)) ^ 13 / (P.Mbins : ℝ) / 2 * P.μrat q s ^ 2 * (P.subBlock s).card := by
  sorry

open Classical in
/-- **L4.3 depth-3 leaf (off-diagonal of the good bins)** (PDF pp. 34–35):
`E_I[∑_α N_{α,good}(N_{α,good} − 1)] ≤ (ln N)^{13} M_bins^{−1} μ_rat²`: ordered pairs of distinct
points of `R_{q₀}(g₀,g₁) ∖ B_{bad-a}` in one slope bin. The paper's bound for the interior
fibres is `(ln N)^{14}`; the exponent `13` holds with the sharper bookkeeping of `bins_off_star`
(`u_cap ≤ 5(ln N)^{1/3}`, one `ν`-comparability). -/
theorem bins_good_off (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ g ∈ P.subBlock s, (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, (((P.binGood g.1 g.2 q α : ℕ) : ℝ) ^ 2 -
          ((P.binGood g.1 g.2 q α : ℕ) : ℝ)) else 0) ≤
      (log (P.N : ℝ)) ^ 13 / (P.Mbins : ℝ) * P.μrat q s ^ 2 * (P.subBlock s).card := by
  refine (((bins_off_reduce.and (bins_off_star hC)).and (bins_off_round hC)).and
    Params.evLargeN).mono ?_
  rintro P hP ⟨⟨⟨hr, hs⟩, hd⟩, hL⟩ q s hq
  have h1 := hr q s hq
  have h2 := hs q s hq
  have h3 := hd q s hq
  linarith

end IntegerFactorization
