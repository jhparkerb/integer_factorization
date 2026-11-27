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
theorem sum_good_le_cntR (q : ℕ) (s : ℕ × ℕ) (U : Finset (ℤ × ℤ))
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

/-- Slope-bin fibres of a finite set have total size at most the size of the set. -/
theorem sum_fibre_card_le {ι : Type*} [DecidableEq ι] (T : Finset ι) (f : ι → ℕ) (M : ℕ) :
    ∑ α ∈ Finset.range M, (T.filter fun x => f x = α).card ≤ T.card := by
  have h2 := Finset.card_eq_sum_card_fiberwise (f := f)
    (s := T.filter fun x => f x ∈ Finset.range M)
    (t := Finset.range M) (fun w hw => (Finset.mem_filter.1 hw).2)
  have h3 : ∀ α ∈ Finset.range M, ((T.filter fun x => f x ∈ Finset.range M).filter
      fun x => f x = α) = T.filter fun x => f x = α := by
    intro α hα; ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨⟨a, c ▸ hα⟩, c⟩
  rw [← h2.trans (Finset.sum_congr rfl fun α hα => congrArg Finset.card (h3 α hα))]
  exact Finset.card_le_card (Finset.filter_subset _ _)

open Classical in
/-- `q₀ ∣ ab' − a'b` for two points of `R_{q₀}(g)` (both lie on `Λ_{q₀,r^{rat}}`). -/
theorem cross_dvd_of_Rq0 {q : ℕ} {g : ℕ × ℕ} {w₁ w₂ : ℤ × ℤ} (h₁ : w₁ ∈ P.Rq0 g.1 g.2 q)
    (h₂ : w₂ ∈ P.Rq0 g.1 g.2 q) : (q : ℤ) ∣ w₁.1 * w₂.2 - w₁.2 * w₂.1 := by
  have l1 : (q : ℤ) ∣ w₁.1 - (rrat g.1 g.2 q : ℤ) * w₁.2 :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 h₁).1).1).2
  have l2 : (q : ℤ) ∣ w₂.1 - (rrat g.1 g.2 q : ℤ) * w₂.2 :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 h₂).1).1).2
  have : w₁.1 * w₂.2 - w₁.2 * w₂.1 = (w₁.1 - (rrat g.1 g.2 q : ℤ) * w₁.2) * w₂.2 -
      (w₂.1 - (rrat g.1 g.2 q : ℤ) * w₂.2) * w₁.2 := by ring
  rw [this]
  exact dvd_sub (Dvd.dvd.mul_right l1 _) (Dvd.dvd.mul_right l2 _)

open Classical in
/-- `∑_α (N_{α,good}² − N_{α,good})` counts ordered pairs of distinct good points of `R_{q₀}(g)`
in one slope bin. -/
theorem sum_binGood_sq_le (q : ℕ) (g : ℕ × ℕ) (U : Finset (ℤ × ℤ))
    (hU : ∀ w ∈ P.Rq0 g.1 g.2 q, (¬ ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) → w ∈ U) :
    ∑ α ∈ Finset.range P.Mbins, (((P.binGood g.1 g.2 q α : ℕ) : ℝ) ^ 2 -
        ((P.binGood g.1 g.2 q α : ℕ) : ℝ)) ≤
      ∑ w₁ ∈ U, ∑ w₂ ∈ U,
        (if P.binPair q w₁ w₂ ∧ w₁ ∈ P.Rq0 g.1 g.2 q ∧ w₂ ∈ P.Rq0 g.1 g.2 q then (1 : ℝ)
          else 0) := by
  set S := (P.Rq0 g.1 g.2 q).filter fun w => ¬ ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1 with hS
  set T := (S ×ˢ S).filter fun x => x.1 ≠ x.2 ∧ P.slopeBin x.1 = P.slopeBin x.2 with hT
  have h1 : ∀ α, (((P.binGood g.1 g.2 q α : ℕ) : ℝ) ^ 2 - ((P.binGood g.1 g.2 q α : ℕ) : ℝ)) =
      ((T.filter fun x => P.slopeBin x.1 = α).card : ℝ) := by
    intro α
    have hF : P.binGood g.1 g.2 q α = (S.filter fun w => P.slopeBin w = α).card := by
      unfold binGood; congr 1; ext w; simp only [hS, Finset.mem_filter]; tauto
    have hO : (T.filter fun x => P.slopeBin x.1 = α) =
        (S.filter fun w => P.slopeBin w = α).offDiag := by
      ext x
      simp only [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨⟨a, b⟩, c, d⟩, e⟩; exact ⟨⟨a, e⟩, ⟨b, d ▸ e⟩, c⟩
      · rintro ⟨⟨a, e⟩, ⟨b, f⟩, c⟩; exact ⟨⟨⟨a, b⟩, c, e.trans f.symm⟩, e⟩
    rw [hO, Finset.offDiag_card, hF, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast; ring
  simp_rw [h1]
  have h3 : ∑ α ∈ Finset.range P.Mbins, (((T.filter fun x => P.slopeBin x.1 = α).card : ℕ) : ℝ)
      ≤ (T.card : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.2 (sum_fibre_card_le T (fun x => P.slopeBin x.1) P.Mbins)
  refine h3.trans ?_
  have h2 : T ⊆ (U ×ˢ U).filter fun x =>
      P.binPair q x.1 x.2 ∧ x.1 ∈ P.Rq0 g.1 g.2 q ∧ x.2 ∈ P.Rq0 g.1 g.2 q := by
    intro x hx
    obtain ⟨hx1, hne, hbin⟩ := Finset.mem_filter.1 hx
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hx1
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hU _ ha1 ha2, hU _ hb1 hb2⟩,
      ⟨hne, hbin, P.cross_dvd_of_Rq0 ha1 hb1⟩, ha1, hb1⟩
  refine (Nat.cast_le.2 (Finset.card_le_card h2)).trans ?_
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
  refine le_of_eq (Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_)
  split_ifs <;> simp
open Classical in
/-- Swap of sums for `cnt2`. -/
theorem sum_good_sq_le_cnt2 (q : ℕ) (s : ℕ × ℕ) (U : Finset (ℤ × ℤ))
    (hU : ∀ g ∈ P.subBlock s, ¬ P.Eskew q g → ∀ w ∈ P.Rq0 g.1 g.2 q,
      (¬ ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1) → w ∈ U) :
    ∑ g ∈ P.subBlock s, (if g ∈ P.Gbox ∧ ¬ P.Eskew q g then
        ∑ α ∈ Finset.range P.Mbins, (((P.binGood g.1 g.2 q α : ℕ) : ℝ) ^ 2 -
          ((P.binGood g.1 g.2 q α : ℕ) : ℝ)) else 0) ≤
      ∑ w₁ ∈ U, ∑ w₂ ∈ U, (if P.binPair q w₁ w₂ then (P.cnt2 q s w₁ w₂ : ℝ) else 0) := by
  have hc : ∀ w₁ w₂, (if P.binPair q w₁ w₂ then (P.cnt2 q s w₁ w₂ : ℝ) else 0) =
      ∑ g ∈ P.subBlock s, (if (g ∈ P.Gbox ∧ ¬ P.Eskew q g) ∧ P.binPair q w₁ w₂ ∧
        w₁ ∈ P.Rq0 g.1 g.2 q ∧ w₂ ∈ P.Rq0 g.1 g.2 q then (1 : ℝ) else 0) := by
    intro w₁ w₂
    unfold cnt2; rw [Finset.card_filter]; push_cast
    by_cases hb : P.binPair q w₁ w₂
    · rw [if_pos hb]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases h : (g ∈ P.Gbox ∧ ¬ P.Eskew q g) <;> by_cases h1 : w₁ ∈ P.Rq0 g.1 g.2 q <;>
        by_cases h2 : w₂ ∈ P.Rq0 g.1 g.2 q <;> simp [h, h1, h2, hb]
    · rw [if_neg hb]; simp [hb]
  simp_rw [hc]
  have e : ∀ F : ℤ × ℤ → ℤ × ℤ → ℕ × ℕ → ℝ, ∑ w₁ ∈ U, ∑ w₂ ∈ U, ∑ g ∈ P.subBlock s, F w₁ w₂ g =
      ∑ g ∈ P.subBlock s, ∑ w₁ ∈ U, ∑ w₂ ∈ U, F w₁ w₂ g := fun F =>
    (Finset.sum_congr rfl fun w₁ _ => Finset.sum_comm).trans Finset.sum_comm
  rw [e]
  refine Finset.sum_le_sum fun g hg => ?_
  split_ifs with hv
  · refine (P.sum_binGood_sq_le q g U fun w hw hf => hU g hg hv.2 w hw hf).trans ?_
    refine le_of_eq (Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_)
    by_cases h : P.binPair q w₁ w₂ ∧ w₁ ∈ P.Rq0 g.1 g.2 q ∧ w₂ ∈ P.Rq0 g.1 g.2 q
    · simp [h, hv]
    · rw [if_neg h, if_neg]; tauto
  · refine Finset.sum_nonneg fun w₁ _ => Finset.sum_nonneg fun w₂ _ => ?_
    split_ifs <;> norm_num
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
  refine (P.sum_good_le_cntR q s (P.Bstar q s ∪ P.Rd q s) fun g hg hv w hw hf => ?_).trans ?_
  · rcases P.mem_Bstar_or_Rd hq hv hw hf with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h
  · have := Finset.sum_union_inter (s₁ := P.Bstar q s) (s₂ := P.Rd q s)
      (f := fun w => (P.cntR q s w : ℝ))
    have h0 : 0 ≤ ∑ w ∈ P.Bstar q s ∩ P.Rd q s, (P.cntR q s w : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith

namespace Params

variable (P : Params)

/-- `u_cap ≤ 5 ln N` (`u_cap = ⌈4Υ⌉`, `Υ ≤ ln N`). -/
theorem ucap_le_log {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    (P.ucap : ℝ) ≤ 5 * log (P.N : ℝ) := by
  have hUle : Ups (P.N : ℝ) ≤ log (P.N : ℝ) := Ups_le_log hL.e_le_log
  have hΥ := abs_le.1 hP.Υh_near
  have hlogN := hL.logN
  have h0 : (0 : ℚ) ≤ 4 * P.Υh := by
    have : (0 : ℝ) ≤ 4 * (P.Υh : ℝ) := by linarith [hL.U]
    exact_mod_cast this
  have h1 := Nat.ceil_lt_add_one h0
  have h2 : ((⌈4 * P.Υh⌉₊ : ℚ) : ℝ) < ((4 * P.Υh + 1 : ℚ) : ℝ) := by exact_mod_cast h1
  unfold Params.ucap
  push_cast at h2 ⊢
  linarith

/-- The tuned `u₀` of a point of `B*` is at most `u_cap`. -/
theorem tbar_u_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bstar q s) :
    (P.tbar q s w).1 ≤ P.ucap := by
  obtain ⟨g', hgs, hg0, hg0', hg1, hg1'⟩ := Params.exists_mem_subBlock hP hL hs
  obtain ⟨-, hadm, -, -⟩ := hs
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, hqp⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  have hw' := Finset.mem_filter.1 hw
  have e := (hw'.2.2.2.2 g' hgs).symm
  have hT := Params.rat_case hP hL hqtop hq2 hw'.1 hg0 hg0' hg1 hg1'
  rw [e]; exact hT.2.1

/-- For `q ∣ a g₁ − b g₀` the integer `z_{a,b}` is the rational `z_{a,b}`. -/
theorem zab_cast {q : ℕ} (hq : q ≠ 0) {g : ℕ × ℕ} {w : ℤ × ℤ}
    (h : (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1) : ((zab g.1 g.2 q w : ℤ) : ℚ) = zrat q g w := by
  unfold zab zrat
  have h2 := Int.ediv_mul_cancel h
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  rw [eq_div_iff hq']
  exact_mod_cast h2

open Classical in
/-- For `(a, b) ∈ B*` and valid `g` with `(a, b) ∈ R_{q₀}(g)`: `1 ≤ 4 u_cap Y_{a,b}(g)`
(Lemma 3.5(1): `w̃ ∈ {1/(4u₀), 1}` on a squarefree argument, `u₀ ≤ u_cap`). -/
theorem one_le_Yab {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bstar q s) {g : ℕ × ℕ}
    (hg : g ∈ P.subBlock s) (hv : ¬ P.Eskew q g) (hR : w ∈ P.Rq0 g.1 g.2 q) :
    1 ≤ 4 * (P.ucap : ℝ) * P.Yab q s w g := by
  have hqp : q.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hs.2.1).1).2
  have hnd : ¬ q ∣ g.1 * g.2 := fun h => hv (Or.inl h)
  have hg2 : ¬ q ∣ g.2 := fun h => hnd (Dvd.dvd.mul_left h _)
  obtain ⟨hlp, hrest⟩ := Finset.mem_filter.1 hR
  have hlam : Params.InLam q (rrat g.1 g.2 q) w :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 hlp).1).2
  have hcr := lam_rrat_dvd hqp hg2 hlam
  have hz := zab_cast hqp.ne_zero hcr
  have htun : P.tuned ((zab g.1 g.2 q w : ℤ) : ℚ) P.J = P.tbar q s w := by
    rw [hz]; exact (Finset.mem_filter.1 hw).2.2.2.2 g hg
  obtain ⟨-, hpos, hsq⟩ := hrest
  simp only [htun] at hpos hsq
  obtain ⟨hy, hu⟩ := tbar_bounds hP hL hs hw
  have hule := tbar_u_le hP hL hs hw
  have hz0 : 0 < zab g.1 g.2 q w := by
    by_contra h
    unfold wt at hpos; rw [if_neg h] at hpos; exact lt_irrefl _ hpos
  have e : zab g.1 g.2 q w = ((zab g.1 g.2 q w).toNat : ℤ) := (Int.toNat_of_nonneg hz0.le).symm
  rw [e] at hpos
  have h35 := lemma_3_5_1 (P.tbar q s w).2 (P.tbar q s w).1 _ hy hu hpos
  rw [← e] at h35 hpos
  have hwt : (1 : ℚ) / (4 * (P.tbar q s w).1) ≤ wt (P.tbar q s w).2 (P.tbar q s w).1
      (zab g.1 g.2 q w) := by
    rcases h35.2.2.2.2.2 hsq with h | h
    · exact h.ge
    · rw [h]
      rw [div_le_one (by positivity)]
      have : (10 : ℚ) ≤ (P.tbar q s w).1 := by exact_mod_cast hu
      linarith
  have hY : P.Yab q s w g = (wt (P.tbar q s w).2 (P.tbar q s w).1 (zab g.1 g.2 q w) : ℝ) := by
    unfold Yab; rw [if_pos ⟨hnd, hcr⟩]
  rw [hY]
  have hwtR : (1 : ℝ) / (4 * (P.tbar q s w).1) ≤
      (wt (P.tbar q s w).2 (P.tbar q s w).1 (zab g.1 g.2 q w) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hwt
    push_cast at this; exact this
  have hu0 : (0 : ℝ) < (P.tbar q s w).1 := by
    have : (10 : ℝ) ≤ (P.tbar q s w).1 := by exact_mod_cast hu
    linarith
  have huc : ((P.tbar q s w).1 : ℝ) ≤ P.ucap := by exact_mod_cast hule
  have h1 : 1 ≤ 4 * ((P.tbar q s w).1 : ℝ) *
      (wt (P.tbar q s w).2 (P.tbar q s w).1 (zab g.1 g.2 q w) : ℝ) := by
    rw [div_le_iff₀ (by positivity)] at hwtR
    linarith
  have hwt0 : (0 : ℝ) ≤ (wt (P.tbar q s w).2 (P.tbar q s w).1 (zab g.1 g.2 q w) : ℝ) :=
    (Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _)
  nlinarith

open Classical in
/-- `cntR ≤ 4u_cap ∑_{g ∈ I} ρ_{a,b}(g)` for `(a, b) ∈ B*`. -/
theorem cntR_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bstar q s) :
    (P.cntR q s w : ℝ) ≤ 4 * (P.ucap : ℝ) * ∑ g ∈ P.subBlock s, P.Rho q s w g := by
  unfold cntR
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun g hg => ?_
  have h0 : 0 ≤ 4 * (P.ucap : ℝ) * P.Rho q s w g :=
    mul_nonneg (by positivity) (P.Rho_nonneg q s w g)
  split_ifs with h
  · have := one_le_Yab hP hL hs hw hg h.1.2 h.2
    have h2 := mul_le_mul_of_nonneg_left (P.Yab_le_Rho q s w g)
      (show (0 : ℝ) ≤ 4 * (P.ucap : ℝ) by positivity)
    push_cast; linarith
  · simpa using h0

end Params

namespace Params

open Classical in
/-- `cnt2 ≤ (4u_cap)² ∑_{g ∈ I} Y₁Y₂`, split into the boundary strips and the interior
(`bdry_fibre` for `Y₂ ≤ 1`, `small_pair`). -/
theorem cnt2_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s)
    (hbd : ∀ w ∈ P.Bstar q s, ∑ g ∈ P.Ibdry q s, P.Yab q s w g ≤
      3 * L13 P.N (-0.19) * (P.subBlock s).card * (P.nuB q s w / q))
    (hsm : ∀ w ∈ P.Bstar q s, ∀ w' ∈ P.Bstar q s, w' ≠ w →
      (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 →
      ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w g * P.Yab q s w' g ≤
        (log (P.N : ℝ)) ^ 4 * (P.subBlock s).card * (P.nuB q s w * P.nuB q s w' / q))
    {w₁ w₂ : ℤ × ℤ} (h₁ : w₁ ∈ P.Bstar q s) (h₂ : w₂ ∈ P.Bstar q s) (hne : w₁ ≠ w₂)
    (hcr : (q : ℤ) ∣ w₁.1 * w₂.2 - w₁.2 * w₂.1) :
    (P.cnt2 q s w₁ w₂ : ℝ) ≤ (4 * (P.ucap : ℝ)) ^ 2 *
      (3 * L13 P.N (-0.19) * (P.subBlock s).card * (P.nuB q s w₁ / q) +
        (log (P.N : ℝ)) ^ 4 * (P.subBlock s).card * (P.nuB q s w₁ * P.nuB q s w₂ / q)) := by
  have h1 : (P.cnt2 q s w₁ w₂ : ℝ) ≤ (4 * (P.ucap : ℝ)) ^ 2 *
      ∑ g ∈ P.subBlock s, P.Yab q s w₁ g * P.Yab q s w₂ g := by
    unfold cnt2
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun g hg => ?_
    have y1 := (P.Yab_mem hP hL hs h₁ g).1
    have y2 := (P.Yab_mem hP hL hs h₂ g).1
    have h0 : 0 ≤ (4 * (P.ucap : ℝ)) ^ 2 * (P.Yab q s w₁ g * P.Yab q s w₂ g) := by positivity
    split_ifs with h
    · have a1 := one_le_Yab hP hL hs h₁ hg h.1.2 h.2.1
      have a2 := one_le_Yab hP hL hs h₂ hg h.1.2 h.2.2
      have := mul_le_mul a1 a2 zero_le_one (by positivity)
      push_cast; nlinarith
    · simpa using h0
  have h2 : ∑ g ∈ P.subBlock s, P.Yab q s w₁ g * P.Yab q s w₂ g =
      ∑ g ∈ P.Ibdry q s, P.Yab q s w₁ g * P.Yab q s w₂ g +
        ∑ g ∈ P.subBlock s \ P.Ibdry q s, P.Yab q s w₁ g * P.Yab q s w₂ g := by
    rw [add_comm]; exact (Finset.sum_sdiff (P.Ibdry_subset q s)).symm
  have h3 : ∑ g ∈ P.Ibdry q s, P.Yab q s w₁ g * P.Yab q s w₂ g ≤
      3 * L13 P.N (-0.19) * (P.subBlock s).card * (P.nuB q s w₁ / q) := by
    refine le_trans (Finset.sum_le_sum fun g _ => ?_) (hbd w₁ h₁)
    have y1 := (P.Yab_mem hP hL hs h₁ g).1
    have y2 := P.Yab_mem hP hL hs h₂ g
    nlinarith [y2.2]
  have h4 := hsm w₁ h₁ w₂ h₂ hne.symm hcr
  have h5 : 0 ≤ (4 * (P.ucap : ℝ)) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left (h2 ▸ add_le_add h3 h4) h5
  linarith

end Params

namespace Params

/-- `μ_rat ≥ 0`. -/
theorem μrat_nonneg {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) : 0 ≤ P.μrat q s := by
  unfold μrat
  refine div_nonneg (Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun w hw => ?_)
    (Nat.cast_nonneg _)
  exact (P.Yab_mem hP hL hs hw g).1

open Classical in
/-- The `B*`-partners of `w ∈ B*` in its slope bin on its lattice: at most `E²/(q₀M_bins)`
(`lattice_bin_count`, `inLam_of_cross`). -/
theorem partner_bin_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s)
    (hlat : ∀ q rq : ℕ, q.Prime → P.B < q → q ≤ P.Q0 →
      rq < q → P.NonSkewed q rq → ∀ α : ℕ,
        (((P.latBox q rq).filter fun w => P.slopeBin w = α).card : ℝ) ≤
          (P.Efun q : ℝ) ^ 2 / (q * P.Mbins))
    {w : ℤ × ℤ} (hw : w ∈ P.Bstar q s) :
    (((P.Bstar q s).filter fun w' => P.binPair q w w').card : ℝ) ≤
      (P.Efun q : ℝ) ^ 2 / (q * P.Mbins) := by
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hFq := Fact.mk hqp
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨-, -, hw2pos, hw2q⟩ := Bq_coord_lt hP hL hs hw'.1
  have hqb : ¬ (q : ℤ) ∣ w.2 := fun h => absurd (Int.le_of_dvd hw2pos h) (not_le.2 hw2q)
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card (t :=
    (P.latBox q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val).filter
      fun w' => P.slopeBin w' = P.slopeBin w) ?_))
    (hlat q _ hqp hBq hq2 (ZMod.val_lt _) hw'.2.2.2.1 (P.slopeBin w))
  intro w' hw'
  obtain ⟨hw'B, hbp⟩ := Finset.mem_filter.1 hw'
  exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw'B).1,
    inLam_of_cross hqp hqb hbp.2.2⟩, hbp.2.1.symm⟩

end Params

open Classical in
/-- **Diagonal, `B*` part** (PDF p. 34): for `(a,b) ∈ B*` and valid `g`, `(a,b) ∈ R_{q₀}(g)` gives
`1 ≤ 4u_cap Y_{a,b}(g)` (Lemma 3.5(1): `w̃ ∈ {1/(4u₀), 1}` on a squarefree argument, `u₀ ≤ u_cap`),
so `cntR ≤ 4u_cap ∑_g Y_{a,b}(g) ≤ 4u_cap(1+8e^{−27t²})|I|ν_{a,b}/q₀` (`rho_total`); sum over `B*`
with `far_total` and `u_cap ≤ 5 ln N`. -/
theorem bins_diag_star (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w ∈ P.Bstar q s, (P.cntR q s w : ℝ) ≤
      (log (P.N : ℝ)) ^ 8 / 2 * P.μrat q s * (P.subBlock s).card := by
  have H := ((rho_total hC).and (far_total hC)).and Params.evLargeN
  refine H.mono fun P hP ⟨⟨hrho, htot⟩, hL⟩ => ?_
  intro q s hs
  have hqp : q.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hs.2.1).1).2
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have hε1 : ε ≤ 1 / 100000 := exp_le_inv_1e5 (by linarith only [hL.llN_sq])
  have hE1 : exp (-26 * P.llN ^ 2) ≤ 1 :=
    exp_le_one_iff.2 (by nlinarith only [sq_nonneg P.llN])
  have hu := Params.ucap_le_log hP hL
  have hlogN := hL.logN
  set L := log (P.N : ℝ) with hLdef
  set S := ∑ w ∈ P.Bstar q s, P.nuB q s w / q with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun w _ => div_nonneg (P.nuB_nonneg q s w) hq0.le
  have hI0 : (0 : ℝ) ≤ (P.subBlock s).card := Nat.cast_nonneg _
  have hmu0 : 0 ≤ P.μrat q s := by
    have := htot q s hs
    have h2 : (0 : ℝ) < 1 + exp (-26 * P.llN ^ 2) := by linarith [exp_pos (-26 * P.llN ^ 2)]
    by_contra h
    have h3 := mul_neg_of_pos_of_neg h2 (not_le.1 h)
    linarith
  have hu0 : (0 : ℝ) ≤ P.ucap := Nat.cast_nonneg _
  have h1 : ∑ w ∈ P.Bstar q s, (P.cntR q s w : ℝ) ≤
      4 * (P.ucap : ℝ) * ((1 + 8 * ε) * (P.subBlock s).card * S) := by
    calc ∑ w ∈ P.Bstar q s, (P.cntR q s w : ℝ)
        ≤ ∑ w ∈ P.Bstar q s, 4 * (P.ucap : ℝ) *
            ((1 + 8 * ε) * (P.subBlock s).card * (P.nuB q s w / q)) := by
          refine Finset.sum_le_sum fun w hw => ?_
          exact (Params.cntR_le hP hL hs hw).trans (mul_le_mul_of_nonneg_left (hrho q s hs w hw)
            (by positivity))
      _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, hS]
  have h2 : (1 + 8 * ε) * (P.subBlock s).card * S ≤
      (1 + 8 * ε) * (P.subBlock s).card * (2 * P.μrat q s) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := htot q s hs
    have h5 := mul_le_mul_of_nonneg_right hE1 hmu0
    linarith
  have h3 : 4 * (P.ucap : ℝ) * (1 + 8 * ε) * 2 ≤ L ^ 8 / 2 := by
    have h4 : 4 * (P.ucap : ℝ) * (1 + 8 * ε) * 2 ≤ 41 * L := by nlinarith
    have h5 : (10000 : ℝ) ^ 7 ≤ L ^ 7 :=
      pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) hlogN) 7
    have h6 : L ^ 8 = L * L ^ 7 := by ring
    nlinarith
  calc ∑ w ∈ P.Bstar q s, (P.cntR q s w : ℝ)
      ≤ 4 * (P.ucap : ℝ) * ((1 + 8 * ε) * (P.subBlock s).card * (2 * P.μrat q s)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (4 * (P.ucap : ℝ) * (1 + 8 * ε) * 2) * P.μrat q s * (P.subBlock s).card := by ring
    _ ≤ L ^ 8 / 2 * P.μrat q s * (P.subBlock s).card := by
        have := mul_le_mul_of_nonneg_right h3 hmu0
        exact mul_le_mul_of_nonneg_right this hI0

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

open Classical in
/-- Lattice points in a real rectangle: `≤ (w + 8ρ)(h + 8ρ)/q` (`latBox_tile_bounds` on an
integer rectangle enlarged to widths `≥ 2ρ`). -/
theorem rect_count_le {q rq : ℕ} (hq : 0 < q) {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂)
    {ρ : ℝ} (hρ1 : 1 ≤ ρ) (hρ : (nsq v₂ : ℝ) ≤ ρ ^ 2) {x₀ x₁ y₀ y₁ : ℝ}
    (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) :
    (((Finset.Icc ⌈x₀⌉ ⌊x₁⌋ ×ˢ Finset.Icc ⌈y₀⌉ ⌊y₁⌋).filter (Params.InLam q rq)).card : ℝ) ≤
      (x₁ - x₀ + 8 * ρ) * (y₁ - y₀ + 8 * ρ) / q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hρ0 : 0 ≤ ρ := by linarith
  set m : ℤ := ⌈2 * ρ⌉ with hm
  have hm1 : 2 * ρ ≤ (m : ℝ) := Int.le_ceil _
  have hm2 : (m : ℝ) < 2 * ρ + 1 := Int.ceil_lt_add_one _
  have e1 := Int.ceil_lt_add_one x₀
  have e2 := Int.le_ceil x₀
  have e3 := Int.floor_le x₁
  have e4 := Int.lt_floor_add_one x₁
  have f1 := Int.ceil_lt_add_one y₀
  have f2 := Int.le_ceil y₀
  have f3 := Int.floor_le y₁
  have f4 := Int.lt_floor_add_one y₁
  have hwa : 2 * ρ ≤ ((⌊x₁⌋ + m : ℤ) : ℝ) - ((⌈x₀⌉ - m : ℤ) : ℝ) := by
    push_cast; linarith
  have hwb : 2 * ρ ≤ ((⌊y₁⌋ + m : ℤ) : ℝ) - ((⌈y₀⌉ - m : ℤ) : ℝ) := by
    push_cast; linarith
  have h := (latBox_tile_bounds hq hb hρ0 hρ hwa hwb).2
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (h.trans ?_)
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    obtain ⟨ha, hb'⟩ := Finset.mem_product.1 hp1
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.1 ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.1 hb'
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩,
      Finset.mem_Icc.2 ⟨?_, ?_⟩⟩, hp2⟩
    · have : (0 : ℤ) ≤ m := by
        have : (0 : ℝ) ≤ m := by linarith
        exact_mod_cast this
      omega
    · have : (0 : ℤ) ≤ m := by
        have : (0 : ℝ) ≤ m := by linarith
        exact_mod_cast this
      omega
    · have : (0 : ℤ) ≤ m := by
        have : (0 : ℝ) ≤ m := by linarith
        exact_mod_cast this
      omega
    · have : (0 : ℤ) ≤ m := by
        have : (0 : ℝ) ≤ m := by linarith
        exact_mod_cast this
      omega
  · push_cast
    have hA : 0 ≤ ((⌊x₁⌋ : ℝ) + m - ((⌈x₀⌉ : ℝ) - m)) + 2 * ρ := by linarith
    have hB : 0 ≤ ((⌊y₁⌋ : ℝ) + m - ((⌈y₀⌉ : ℝ) - m)) + 2 * ρ := by linarith
    refine div_le_div_of_nonneg_right (mul_le_mul ?_ ?_ hB (by linarith)) hq0.le
    · linarith
    · linarith
/-- A point of height `b ∈ [E/8, E/4]` lies in one of the `K` equal horizontal strips. -/
theorem strip_index {E K : ℝ} {n : ℕ} (hn : 0 < n) (hK : K = n) (hE : 0 < E) {b : ℝ}
    (h1 : E / 8 ≤ b) (h2 : b ≤ E / 4) :
    ∃ j : ℕ, j < n ∧ E / 8 + j * (E / (8 * K)) ≤ b ∧ b ≤ E / 8 + (j + 1) * (E / (8 * K)) := by
  have hK0 : 0 < K := by rw [hK]; exact_mod_cast hn
  have hpos : 0 < E / (8 * K) := by positivity
  set hh := E / (8 * K) with hhdef
  have hh0 : 0 < hh := hpos
  have hKh : (n : ℝ) * hh = E / 8 := by rw [hhdef, ← hK]; field_simp
  have h0 : 0 ≤ (b - E / 8) / hh := div_nonneg (by linarith) hh0.le
  set jr := ⌊(b - E / 8) / hh⌋₊ with hjr
  have hj1 : (jr : ℝ) ≤ (b - E / 8) / hh := Nat.floor_le h0
  have hj2 : (b - E / 8) / hh < jr + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hh0] at hj1
  rw [div_lt_iff₀ hh0] at hj2
  by_cases hc : jr < n
  · exact ⟨jr, hc, by linarith, by linarith⟩
  · refine ⟨n - 1, by omega, ?_, ?_⟩
    · have : ((n - 1 : ℕ) : ℝ) ≤ jr := by exact_mod_cast (by omega : n - 1 ≤ jr)
      have := mul_le_mul_of_nonneg_right this hh0.le
      linarith
    · have : ((n - 1 : ℕ) : ℝ) + 1 = n := by
        have : 1 ≤ n := hn
        rw [Nat.cast_sub this]; push_cast; ring
      rw [this]; linarith

/-- Slope-bin membership in real terms: `s b ≤ a < (s + δ) b`. -/
theorem bin_bounds {M : ℕ} (hM : 0 < M) {a b : ℝ} (hb : 0 < b) (h3 : 3 ≤ a / b) {α : ℕ}
    (h : ⌊(a / b - 3) * M / 5⌋₊ = α) :
    (3 + 5 * α / M) * b ≤ a ∧ a < (3 + 5 * α / M + 5 / M) * b := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hx : 0 ≤ (a / b - 3) * M / 5 := by
    have : 0 ≤ a / b - 3 := by linarith
    positivity
  obtain ⟨h1, h2⟩ := (Nat.floor_eq_iff hx).1 h
  have e1 : (α : ℝ) * 5 / M ≤ a / b - 3 := by
    rw [div_le_iff₀ hM0]; linarith
  have e2 : a / b - 3 < ((α : ℝ) + 1) * 5 / M := by
    rw [lt_div_iff₀ hM0]; linarith
  have e3 : 3 + 5 * (α : ℝ) / M ≤ a / b := by
    have : 5 * (α : ℝ) / M = α * 5 / M := by ring
    linarith
  have e4 : a / b < 3 + 5 * (α : ℝ) / M + 5 / M := by
    have : ((α : ℝ) + 1) * 5 / M = 5 * α / M + 5 / M := by ring
    linarith
  constructor
  · have := (le_div_iff₀ hb).1 e3; linarith
  · have := (div_lt_iff₀ hb).1 e4; linarith
/-- The final arithmetic of `sector_count_le`: `50 M (5E/(4M) + 8E/(400M) + 8ρ)(E/(400M) + 8ρ)
≤ E²/M` when `ρ M ≤ E/4901`. -/
theorem sector_arith {E M ρ : ℝ} (hE : 0 < E) (hM : 1 ≤ M) (hρ0 : 0 ≤ ρ)
    (hρM : ρ * M ≤ E / 4901) :
    50 * M * (5 / M * (E / 4) + 8 * (E / (8 * (50 * M))) + 8 * ρ) *
        (E / (8 * (50 * M)) + 8 * ρ) ≤ E ^ 2 / M := by
  have hM0 : 0 < M := by linarith
  set t := ρ * M with ht
  have ht0 : 0 ≤ t := mul_nonneg hρ0 hM0.le
  have e : 50 * M * (5 / M * (E / 4) + 8 * (E / (8 * (50 * M))) + 8 * ρ) *
        (E / (8 * (50 * M)) + 8 * ρ) = 50 * (1.27 * E + 8 * t) * (E / 400 + 8 * t) / M := by
    rw [ht]; field_simp; ring
  rw [e, div_le_div_iff_of_pos_right hM0]
  nlinarith [mul_nonneg ht0 hE.le, mul_nonneg ht0 (sub_nonneg.2 hρM), sq_nonneg E,
    mul_nonneg hE.le (sub_nonneg.2 hρM)]

open Classical in
/-- **Sector count**: the lattice points of `Λ_{q,r}` in the box `B_q` with a given slope bin
(a sector of area `≤ 0.12E²/M`) number at most `E²/(qM)`; covered by `50M` thin horizontal strips
(`rect_count_le`). -/
theorem sector_count_le {q rq : ℕ} (hq : 0 < q) {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂)
    {ρ : ℝ} (hρ1 : 1 ≤ ρ) (hρ : (nsq v₂ : ℝ) ≤ ρ ^ 2) {E : ℝ} (hE : 0 < E) {M : ℕ}
    (hM : 1 ≤ M) (hρM : ρ * M ≤ E / 4901) (T : Finset (ℤ × ℤ)) {α : ℕ}
    (hT : ∀ w ∈ T, Params.InLam q rq w ∧ 3 * E / 4 ≤ w.1 ∧ (w.1 : ℝ) ≤ E ∧ E / 8 ≤ w.2 ∧
      (w.2 : ℝ) ≤ E / 4 ∧ ⌊((w.1 : ℝ) / w.2 - 3) * M / 5⌋₊ = α) :
    (T.card : ℝ) ≤ E ^ 2 / (q * M) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hρ0 : 0 ≤ ρ := by linarith
  rcases T.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  set n : ℕ := 50 * M with hn
  have hn0 : 0 < n := by omega
  set K : ℝ := (n : ℝ) with hK
  have hK0 : 0 < K := by rw [hK]; exact_mod_cast hn0
  set hh : ℝ := E / (8 * K) with hhdef
  have hh0 : 0 < hh := by positivity
  set s : ℝ := 3 + 5 * α / M with hs
  set δ : ℝ := 5 / M with hδ
  have hδ0 : 0 < δ := by positivity
  have hs3 : 3 ≤ s := by
    have : 0 ≤ 5 * (α : ℝ) / M := by positivity
    rw [hs]; linarith
  -- `s ≤ 8` from a point of `T`
  have hs8 : s ≤ 8 := by
    obtain ⟨-, a1, a2, a3, a4, a5⟩ := hT w₀ hw₀
    have hb0 : 0 < (w₀.2 : ℝ) := by linarith
    have h3 : 3 ≤ (w₀.1 : ℝ) / w₀.2 := by
      rw [le_div_iff₀ hb0]; linarith
    have := (bin_bounds hM hb0 h3 a5).1
    nlinarith
  -- strips
  set β : ℕ → ℝ := fun j => E / 8 + j * hh with hβ
  set R : ℕ → Finset (ℤ × ℤ) := fun j =>
    (Finset.Icc ⌈s * β j⌉ ⌊(s + δ) * β (j + 1)⌋ ×ˢ Finset.Icc ⌈β j⌉ ⌊β (j + 1)⌋).filter
      (Params.InLam q rq) with hR
  have hcover : T ⊆ (Finset.range n).biUnion R := by
    intro w hw
    obtain ⟨hl, a1, a2, a3, a4, a5⟩ := hT w hw
    have hb0 : 0 < (w.2 : ℝ) := by linarith
    have h3 : 3 ≤ (w.1 : ℝ) / w.2 := by
      rw [le_div_iff₀ hb0]; linarith
    obtain ⟨c1, c2⟩ := bin_bounds hM hb0 h3 a5
    obtain ⟨j, hj, d1, d2⟩ := strip_index hn0 hK hE a3 a4
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, Finset.mem_filter.2 ⟨?_, hl⟩⟩
    have hβj : β j ≤ w.2 := d1
    have hβj1 : (w.2 : ℝ) ≤ β (j + 1) := by simp only [hβ]; push_cast; exact d2
    have hβ0 : 0 ≤ β j := by simp only [hβ]; positivity
    refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩
    · exact Int.ceil_le.2 (le_trans (mul_le_mul_of_nonneg_left hβj (by linarith)) c1)
    · refine Int.le_floor.2 ?_
      have := mul_le_mul_of_nonneg_left hβj1 (show 0 ≤ s + δ by linarith)
      linarith
    · exact Int.ceil_le.2 hβj
    · exact Int.le_floor.2 hβj1
  have hRb : ∀ j ∈ Finset.range n, ((R j).card : ℝ) ≤
      (5 / M * (E / 4) + 8 * hh + 8 * ρ) * (hh + 8 * ρ) / q := by
    intro j hj
    have hj' : j + 1 ≤ n := Finset.mem_range.1 hj
    have hβj1 : β (j + 1) ≤ E / 4 := by
      have : ((j + 1 : ℕ) : ℝ) ≤ K := by rw [hK]; exact_mod_cast hj'
      have h2 : ((j + 1 : ℕ) : ℝ) * hh ≤ K * hh := mul_le_mul_of_nonneg_right this hh0.le
      have h3 : K * hh = E / 8 := by rw [hhdef]; field_simp
      simp only [hβ]; linarith
    have hβj0 : 0 ≤ β j := by simp only [hβ]; positivity
    have hβstep : β (j + 1) - β j = hh := by simp only [hβ]; push_cast; ring
    have hx : s * β j ≤ (s + δ) * β (j + 1) := by
      have : β j ≤ β (j + 1) := by linarith
      nlinarith
    have hy : β j ≤ β (j + 1) := by linarith
    have h := rect_count_le hq hb hρ1 hρ hx hy
    refine h.trans ?_
    refine div_le_div_of_nonneg_right ?_ hq0.le
    have hβj10 : 0 ≤ β (j + 1) := by linarith
    have w1 : (s + δ) * β (j + 1) - s * β j + 8 * ρ ≤ 5 / M * (E / 4) + 8 * hh + 8 * ρ := by
      have e : (s + δ) * β (j + 1) - s * β j = δ * β (j + 1) + s * hh := by
        rw [← hβstep]; ring
      rw [e]
      have a1 : δ * β (j + 1) ≤ δ * (E / 4) := mul_le_mul_of_nonneg_left hβj1 hδ0.le
      have a2 : s * hh ≤ 8 * hh := mul_le_mul_of_nonneg_right hs8 hh0.le
      rw [hδ] at a1
      linarith
    have w2 : β (j + 1) - β j + 8 * ρ = hh + 8 * ρ := by rw [hβstep]
    rw [w2]
    exact mul_le_mul w1 le_rfl (by positivity) (by positivity)
  calc (T.card : ℝ) ≤ (((Finset.range n).biUnion R).card : ℝ) :=
        Nat.cast_le.2 (Finset.card_le_card hcover)
    _ ≤ ∑ j ∈ Finset.range n, ((R j).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ n * ((5 / M * (E / 4) + 8 * hh + 8 * ρ) * (hh + 8 * ρ) / q) := by
        refine (Finset.sum_le_sum hRb).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ E ^ 2 / (q * M) := by
        have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
        have hnM : (n : ℝ) = 50 * M := by rw [hn]; push_cast; ring
        have hhE : hh = E / (8 * (50 * M)) := by rw [hhdef, hK, hnM]
        have key := sector_arith hE hM1 hρ0 hρM
        rw [hhE, hnM]
        have e : (50 * (M : ℝ)) * ((5 / M * (E / 4) + 8 * (E / (8 * (50 * M))) + 8 * ρ) *
            (E / (8 * (50 * M)) + 8 * ρ) / q) =
            (50 * M * (5 / M * (E / 4) + 8 * (E / (8 * (50 * M))) + 8 * ρ) *
              (E / (8 * (50 * M)) + 8 * ρ)) / q := by ring
        rw [e]
        calc _ ≤ (E ^ 2 / M) / q := div_le_div_of_nonneg_right key hq0.le
          _ = E ^ 2 / (q * M) := by field_simp
/-- `lattice_bin_count` (PDF p. 34, "each slope bin `K_α` contains at most `E²/(q₀M_bins)` points
of `Λ_{q₀,r} ∩ B_{q₀}` for every `r ∈ F^ns`"): the sector `{a/b ∈ [3 + 5α/M, 3 + 5(α+1)/M)}`
has area `≤ 0.12 E²/M_bins`, and the tiling bound `latBox_tile_bounds` on `O(1)` thin strips adds
`O(ρ E)/q₀ ≪ E²/(q₀M_bins)` since `ρ ≤ E L_N(1/3,−1.49)` and `M_bins ≤ e^{Λ_{1/3}}`. -/
theorem lattice_bin_count : EvParams fun P => ∀ q rq : ℕ, q.Prime → P.B < q → q ≤ P.Q0 →
    rq < q → P.NonSkewed q rq → ∀ α : ℕ,
      (((P.latBox q rq).filter fun w => P.slopeBin w = α).card : ℝ) ≤
        (P.Efun q : ℝ) ^ 2 / (q * P.Mbins) := by
  refine Params.evLargeN.mono fun P hP hL => ?_
  intro q rq hqp hBq hqQ hrq hns α
  have hq0' : 0 < q := hqp.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq0'
  obtain ⟨-, -, hE1000⟩ := Params.E_log hP hL hBq hqQ
  have hE0 : (0 : ℝ) < P.Efun q := by
    have : (1000 : ℝ) ≤ P.Efun q := by exact_mod_cast hE1000
    linarith
  obtain ⟨hS1, -⟩ := Sskew_facts hP hL
  have hρE := rho_le_E hP hL hBq hqQ
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 2 * sqrt (q : ℝ) * P.Sskew := ⟨_, rfl⟩
  rw [← hρ] at hρE
  have hsq1 : 1 ≤ sqrt (q : ℝ) := by
    rw [show (1 : ℝ) = sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hq0')
  have hρ1 : 1 ≤ ρ := by rw [hρ]; nlinarith
  obtain ⟨v₁, v₂, hb⟩ := exists_redBasis q rq hq0'
  have hv2 : (nsq v₂ : ℝ) ≤ ρ ^ 2 := by
    have := hb.nsq_v₂_le (P := P) hq0' hS1 hns
    calc (nsq v₂ : ℝ) ≤ 4 * q * (P.Sskew : ℝ) ^ 2 := this
      _ = ρ ^ 2 := by rw [hρ, mul_pow, mul_pow, Real.sq_sqrt hq0.le]; norm_num
  obtain ⟨hM1, hM2⟩ := Mbins_bounds hP hL
  have hl : (10000 : ℝ) ≤ Lambda13 (P.N : ℝ) := le_trans (by norm_num) hL.lam
  have hρM : ρ * P.Mbins ≤ (P.Efun q : ℝ) / 4901 := by
    have h1 : L13 P.N (-1.49) * exp (Lambda13 (P.N : ℝ)) = exp (-(0.49 * Lambda13 (P.N : ℝ))) := by
      unfold L13; rw [← exp_add]; congr 1; ring
    have h2 : (4901 : ℝ) ≤ exp (0.49 * Lambda13 (P.N : ℝ)) := by
      have := Real.add_one_le_exp (0.49 * Lambda13 (P.N : ℝ)); linarith
    have h3 : exp (-(0.49 * Lambda13 (P.N : ℝ))) ≤ 1 / 4901 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h2
    have h4 : ρ * P.Mbins ≤ ((P.Efun q : ℝ) * L13 P.N (-1.49)) * exp (Lambda13 (P.N : ℝ)) :=
      mul_le_mul hρE hM2 (Nat.cast_nonneg _)
        (mul_nonneg hE0.le (exp_pos _).le)
    calc ρ * P.Mbins ≤ ((P.Efun q : ℝ) * L13 P.N (-1.49)) * exp (Lambda13 (P.N : ℝ)) := h4
      _ = (P.Efun q : ℝ) * exp (-(0.49 * Lambda13 (P.N : ℝ))) := by rw [mul_assoc, h1]
      _ ≤ (P.Efun q : ℝ) * (1 / 4901) := mul_le_mul_of_nonneg_left h3 hE0.le
      _ = (P.Efun q : ℝ) / 4901 := by ring
  refine sector_count_le hq0' hb hρ1 hv2 hE0 (by exact_mod_cast hM1) hρM _ (α := α) ?_
  intro w hw
  obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
  obtain ⟨hwB, hlam⟩ := Finset.mem_filter.1 hw1
  obtain ⟨b1, b2, b3, b4⟩ := Params.box_facts hwB
  exact ⟨hlam, b1, b2, b3, b4, hw2⟩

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
  refine ⟨0, fun P _ _ q s hs => ?_⟩
  have hq : q.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hs.2.1).1).2
  have hsub : P.Bstar q s ⊆ P.Bstar q s ∪ P.Rd q s := Finset.subset_union_left
  refine (P.sum_good_sq_le_cnt2 q s (P.Bstar q s ∪ P.Rd q s) fun g hg hv w hw hf => ?_).trans ?_
  · rcases P.mem_Bstar_or_Rd hq hv hw hf with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h
  · set f : ℤ × ℤ → ℤ × ℤ → ℝ := fun w₁ w₂ =>
      if P.binPair q w₁ w₂ then (P.cnt2 q s w₁ w₂ : ℝ) else 0 with hf
    have hf0 : ∀ w₁ w₂, 0 ≤ f w₁ w₂ := fun w₁ w₂ => by
      simp only [hf]; split_ifs <;> norm_num
    have h1 : ∀ w₁ ∈ P.Bstar q s ∪ P.Rd q s, ∑ w₂ ∈ P.Bstar q s ∪ P.Rd q s, f w₁ w₂ ≤
        ∑ w₂ ∈ P.Bstar q s ∪ P.Rd q s, ((if w₁ ∈ P.Bstar q s ∧ w₂ ∈ P.Bstar q s then
          f w₁ w₂ else 0) + (if P.binPair q w₁ w₂ ∧ (w₁ ∈ P.Rd q s ∨ w₂ ∈ P.Rd q s) then
          (P.cnt2 q s w₁ w₂ : ℝ) else 0)) := by
      intro w₁ h₁
      refine Finset.sum_le_sum fun w₂ h₂ => ?_
      by_cases hb : w₁ ∈ P.Bstar q s ∧ w₂ ∈ P.Bstar q s
      · rw [if_pos hb]
        have : 0 ≤ (if P.binPair q w₁ w₂ ∧ (w₁ ∈ P.Rd q s ∨ w₂ ∈ P.Rd q s) then
            (P.cnt2 q s w₁ w₂ : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
      · rw [if_neg hb, zero_add]
        have hR : w₁ ∈ P.Rd q s ∨ w₂ ∈ P.Rd q s := by
          by_cases h : w₁ ∈ P.Bstar q s
          · right
            rcases Finset.mem_union.1 h₂ with h' | h'
            · exact absurd ⟨h, h'⟩ hb
            · exact h'
          · left
            rcases Finset.mem_union.1 h₁ with h' | h'
            · exact absurd h' h
            · exact h'
        simp only [hf]
        by_cases hp : P.binPair q w₁ w₂
        · rw [if_pos hp, if_pos ⟨hp, hR⟩]
        · rw [if_neg hp, if_neg (fun h => hp h.1)]
    refine (Finset.sum_le_sum h1).trans ?_
    simp_rw [Finset.sum_add_distrib]
    refine le_of_eq (congrArg (· + _) ?_)
    have h2 : ∀ w₁, ∑ w₂ ∈ P.Bstar q s ∪ P.Rd q s,
        (if w₁ ∈ P.Bstar q s ∧ w₂ ∈ P.Bstar q s then f w₁ w₂ else 0) =
        if w₁ ∈ P.Bstar q s then ∑ w₂ ∈ P.Bstar q s, f w₁ w₂ else 0 := by
      intro w₁
      by_cases h : w₁ ∈ P.Bstar q s
      · simp only [h, true_and, if_true]
        rw [← Finset.sum_filter]
        congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_union]
        exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩
      · simp [h]
    simp_rw [h2]
    rw [← Finset.sum_filter]
    congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩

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
  have H := (((((bdry_fibre hC).and (small_pair hC)).and (nuB_le_avg hC)).and (nuB_sum_le hC)).and
    ((mu_step_nu hC).and lattice_bin_count)).and Params.evLargeN
  refine H.mono fun P hP hH => ?_
  obtain ⟨⟨⟨⟨⟨hbd, hsm⟩, havg⟩, hsum⟩, ⟨hnu, hlat⟩⟩, hL⟩ := hH
  intro q s hs
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hE2 : (0 : ℝ) < (P.Efun q : ℝ) ^ 2 := by positivity
  have hM1 := (Mbins_bounds hP hL).1
  have hM0 : (0 : ℝ) < P.Mbins := by linarith
  have hμ0 := Params.μrat_nonneg hP hL hs
  have hlogN := hL.logN
  have hL4 : (10000 : ℝ) ≤ log (P.N : ℝ) := le_trans (by norm_num) hlogN
  have hu := Params.ucap_le_log hP hL
  have hI0 : (0 : ℝ) ≤ (P.subBlock s).card := Nat.cast_nonneg _
  have hΛ : (0 : ℝ) ≤ Lambda13 (P.N : ℝ) := by linarith [hL.lam]
  have hL13 : L13 P.N (-0.19) ≤ L13 P.N (-0.17) := by
    unfold L13; exact exp_le_exp.2 (by nlinarith)
  set L := log (P.N : ℝ) with hLdef
  set M : ℝ := (P.Mbins : ℝ) with hMdef
  set μ := P.μrat q s with hμdef
  set I : ℝ := ((P.subBlock s).card : ℝ) with hIdef
  have key : ∀ w₁ ∈ P.Bstar q s, ∑ w₂ ∈ P.Bstar q s,
      (if P.binPair q w₁ w₂ then (P.cnt2 q s w₁ w₂ : ℝ) else 0) ≤
        (4 * (P.ucap : ℝ)) ^ 2 * I * (P.nuB q s w₁ / q) * (800 * L ^ 9 * μ / M) := by
    intro w₁ h₁
    have hν1 := P.nuB_nonneg q s w₁
    rw [← Finset.sum_filter]
    have hpart := Params.partner_bin_le hP hL hs hlat h₁
    have hb1 := havg q s hs w₁ h₁
    have hb2 : ∀ w₂ ∈ P.Bstar q s, P.nuB q s w₂ ≤ 200 * L ^ 5 * q * μ / (P.Efun q : ℝ) ^ 2 := by
      intro w₂ h₂
      rw [le_div_iff₀ hE2]
      have := havg q s hs w₂ h₂
      nlinarith
    set part := (P.Bstar q s).filter fun w₂ => P.binPair q w₁ w₂ with hpartdef
    have ha : ∑ w₂ ∈ part, (P.cnt2 q s w₁ w₂ : ℝ) ≤ ∑ w₂ ∈ part, (4 * (P.ucap : ℝ)) ^ 2 *
        (3 * L13 P.N (-0.19) * I * (P.nuB q s w₁ / q) +
          L ^ 4 * I * (P.nuB q s w₁ * P.nuB q s w₂ / q)) := by
      refine Finset.sum_le_sum fun w₂ hw₂ => ?_
      obtain ⟨h₂, hbp⟩ := Finset.mem_filter.1 hw₂
      exact Params.cnt2_le hP hL hs (hbd q s hs) (hsm q s hs) h₁ h₂ hbp.1 hbp.2.2
    have hν2sum : ∑ w₂ ∈ part, P.nuB q s w₂ ≤ 200 * L ^ 5 * μ / M := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun w₂ hw₂ => hb2 w₂
        (Finset.mem_filter.1 hw₂).1).trans ?_
      rw [nsmul_eq_mul]
      have h0 : 0 ≤ 200 * L ^ 5 * q * μ / (P.Efun q : ℝ) ^ 2 := by positivity
      calc (part.card : ℝ) * (200 * L ^ 5 * q * μ / (P.Efun q : ℝ) ^ 2)
          ≤ ((P.Efun q : ℝ) ^ 2 / (q * M)) * (200 * L ^ 5 * q * μ / (P.Efun q : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hpart h0
        _ = 200 * L ^ 5 * μ / M := by field_simp
    have hnu1 : L13 P.N (-0.19) ≤ P.nuB q s w₁ := hL13.trans (hnu q s hs w₁ h₁)
    have h3 : 3 * L13 P.N (-0.19) * (part.card : ℝ) ≤ 600 * L ^ 5 * μ / M := by
      have e1 : P.nuB q s w₁ * ((P.Efun q : ℝ) ^ 2 / q) ≤ 200 * L ^ 5 * μ := by
        rw [← mul_div_assoc, div_le_iff₀ hq0]
        nlinarith
      have e2 : 3 * L13 P.N (-0.19) * (part.card : ℝ) ≤
          3 * P.nuB q s w₁ * ((P.Efun q : ℝ) ^ 2 / (q * M)) := by
        have := mul_le_mul hnu1 hpart (Nat.cast_nonneg _) hν1
        nlinarith
      have e3 : 3 * P.nuB q s w₁ * ((P.Efun q : ℝ) ^ 2 / (q * M)) =
          3 * (P.nuB q s w₁ * ((P.Efun q : ℝ) ^ 2 / q)) / M := by field_simp
      rw [e3] at e2
      refine e2.trans ?_
      rw [div_le_div_iff_of_pos_right hM0]
      linarith
    have hL5 : L ^ 5 ≤ L ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hcoef : 0 ≤ (4 * (P.ucap : ℝ)) ^ 2 * I * (P.nuB q s w₁ / q) := by positivity
    calc ∑ w₂ ∈ part, (P.cnt2 q s w₁ w₂ : ℝ)
        ≤ ∑ w₂ ∈ part, (4 * (P.ucap : ℝ)) ^ 2 *
          (3 * L13 P.N (-0.19) * I * (P.nuB q s w₁ / q) +
            L ^ 4 * I * (P.nuB q s w₁ * P.nuB q s w₂ / q)) := ha
      _ = (4 * (P.ucap : ℝ)) ^ 2 * I * (P.nuB q s w₁ / q) *
          (3 * L13 P.N (-0.19) * (part.card : ℝ) + L ^ 4 * ∑ w₂ ∈ part, P.nuB q s w₂) := by
        have e : ∀ w₂ ∈ part, (4 * (P.ucap : ℝ)) ^ 2 *
            (3 * L13 P.N (-0.19) * I * (P.nuB q s w₁ / q) +
              L ^ 4 * I * (P.nuB q s w₁ * P.nuB q s w₂ / q)) =
            (4 * (P.ucap : ℝ)) ^ 2 * I * (P.nuB q s w₁ / q) * (3 * L13 P.N (-0.19)) +
              (4 * (P.ucap : ℝ)) ^ 2 * I * (P.nuB q s w₁ / q) * L ^ 4 * P.nuB q s w₂ :=
          fun w₂ _ => by ring
        rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
      _ ≤ (4 * (P.ucap : ℝ)) ^ 2 * I * (P.nuB q s w₁ / q) *
          (600 * L ^ 5 * μ / M + L ^ 4 * (200 * L ^ 5 * μ / M)) := by
        refine mul_le_mul_of_nonneg_left ?_ hcoef
        have := mul_le_mul_of_nonneg_left hν2sum (show (0 : ℝ) ≤ L ^ 4 by positivity)
        linarith
      _ ≤ (4 * (P.ucap : ℝ)) ^ 2 * I * (P.nuB q s w₁ / q) * (800 * L ^ 9 * μ / M) := by
        refine mul_le_mul_of_nonneg_left ?_ hcoef
        have e4 : 600 * L ^ 5 * μ / M + L ^ 4 * (200 * L ^ 5 * μ / M) =
            (600 * L ^ 5 + 200 * L ^ 9) * μ / M := by ring
        rw [e4, div_le_div_iff_of_pos_right hM0]
        have := mul_le_mul_of_nonneg_right hL5 hμ0
        nlinarith
  have hS : ∑ w ∈ P.Bstar q s, P.nuB q s w / q ≤ 2 * μ := by
    rw [← Finset.sum_div, div_le_iff₀ hq0]
    have := hsum q s hs
    linarith
  have hS0 : 0 ≤ ∑ w ∈ P.Bstar q s, P.nuB q s w / q :=
    Finset.sum_nonneg fun w _ => div_nonneg (P.nuB_nonneg q s w) hq0.le
  have hu0 : (0 : ℝ) ≤ P.ucap := Nat.cast_nonneg _
  have hU2 : (4 * (P.ucap : ℝ)) ^ 2 ≤ (20 * L) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hc0 : 0 ≤ (4 * (P.ucap : ℝ)) ^ 2 * I * (800 * L ^ 9 * μ / M) := by positivity
  calc _ ≤ ∑ w ∈ P.Bstar q s, (4 * (P.ucap : ℝ)) ^ 2 * I * (800 * L ^ 9 * μ / M) *
        (P.nuB q s w / q) := Finset.sum_le_sum fun w hw => (key w hw).trans_eq (by ring)
    _ = (4 * (P.ucap : ℝ)) ^ 2 * I * (800 * L ^ 9 * μ / M) *
        ∑ w ∈ P.Bstar q s, P.nuB q s w / q := (Finset.mul_sum _ _ _).symm
    _ ≤ (4 * (P.ucap : ℝ)) ^ 2 * I * (800 * L ^ 9 * μ / M) * (2 * μ) :=
        mul_le_mul_of_nonneg_left hS hc0
    _ ≤ (20 * L) ^ 2 * I * (800 * L ^ 9 * μ / M) * (2 * μ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right hU2 hI0
    _ = (640000 * L ^ 11) / M * μ ^ 2 * I := by ring
    _ ≤ L ^ 13 / M / 2 * μ ^ 2 * I := by
        have h1 : 1280000 * L ^ 11 ≤ L ^ 13 := by
          have : (1280000 : ℝ) ≤ L ^ 2 := by nlinarith
          have h2 := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ L ^ 11 by positivity)
          nlinarith
        have h3 : (640000 * L ^ 11) / M ≤ L ^ 13 / M / 2 := by
          rw [div_div, div_le_div_iff₀ hM0 (by positivity)]
          nlinarith [hM0]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity)) hI0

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
