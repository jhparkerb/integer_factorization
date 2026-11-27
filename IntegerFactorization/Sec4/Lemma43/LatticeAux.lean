import IntegerFactorization.Sec4.Lemma43.Far

/-!
# Lemma 4.3, part 4b (auxiliary): equidistribution of `ν` along one lattice.

The steps of `far_lattice_main` (PDF pp. 33–34, "To compare `∑_{a∈Λ_{q₀,r}∩B*} ν_a` against
`μ_rat` uniformly in `r ∈ F^ns`"). The route: `Λ ∩ B* ⊆ Λ ∩ prim`; partition `B_{q₀}` into
square cells of side `h = ⌊E/(16 M_G)⌋`; on each cell compare the primitive points of `Λ` with
`1/q₀` times all primitive points (Möbius over `gcd`, `rect_prim_est`), weighted by `ν`, which
varies by `1 + O(e^{−28(ln ln N)²})` on a cell where the tuned pair is constant
(`nuB_cell_cont`); the cells meeting a jump threshold of the tuned pair are few
(`bad_cell_card`); finally the primitive pairs outside `B*` are few (`box_skew_prim_card`,
`mu_card_bada_L13`, `mu_card_round_sharp`).
-/

namespace IntegerFactorization

open Real
open Classical

/-! ### Pure counting -/

/-- **Cell summation** (the bookkeeping of PDF p. 34): `X` is cut into cells (the fibres of
`κ`); on a good cell `f` varies by a factor `≤ 1 + δ`; on every cell the `A`-points number at
most `1/q` times the `B`-points plus `err`. Then `∑_{X ∩ A} f ≤ (1+δ)/q ∑_{X ∩ B} f +
(1+δ) F ∑_cells err + (F/q) #{points in bad cells}`, `F` a bound for `f`. -/
theorem cell_sum_le {α ι : Type*} [DecidableEq ι] (X : Finset α) (κ : α → ι)
    (A B : α → Prop) [DecidablePred A] [DecidablePred B] (good : ι → Prop) [DecidablePred good]
    (f : α → ℝ) (F q δ : ℝ) (err : ι → ℝ) (hq : 0 < q) (hδ : 0 ≤ δ) (hF : 0 ≤ F)
    (hf0 : ∀ w ∈ X, 0 ≤ f w) (hfF : ∀ w ∈ X, f w ≤ F) (herr : ∀ i, 0 ≤ err i)
    (hcomp : ∀ w ∈ X, ∀ w' ∈ X, κ w = κ w' → good (κ w) → f w ≤ (1 + δ) * f w')
    (hcnt : ∀ i ∈ X.image κ, (((X.filter fun w => κ w = i).filter A).card : ℝ) ≤
      ((X.filter fun w => κ w = i).filter B).card / q + err i) :
    ∑ w ∈ X.filter A, f w ≤ (1 + δ) / q * ∑ w ∈ X.filter B, f w +
      (1 + δ) * F * ∑ i ∈ X.image κ, err i +
        F / q * ((X.filter fun w => ¬ good (κ w)).card : ℝ) := by
  have hmaps : ∀ (C : α → Prop) [DecidablePred C], ∀ w ∈ X.filter C, κ w ∈ X.image κ :=
    fun C _ w hw => Finset.mem_image_of_mem κ (Finset.mem_filter.1 hw).1
  have hfib : ∀ (C : α → Prop) [DecidablePred C], ∀ i, (X.filter C).filter (fun w => κ w = i) =
      (X.filter fun w => κ w = i).filter C := by
    intro C _ i; ext w; simp only [Finset.mem_filter]; tauto
  have hsplitg : ∀ (C : α → Prop) [DecidablePred C] (g : α → ℝ), ∑ w ∈ X.filter C, g w =
      ∑ i ∈ X.image κ, ∑ w ∈ (X.filter fun w => κ w = i).filter C, g w := by
    intro C _ g
    rw [← Finset.sum_fiberwise_of_maps_to (hmaps C)]
    exact Finset.sum_congr rfl fun i _ => by rw [hfib]
  have hsplitc : ((X.filter fun w => ¬ good (κ w)).card : ℝ) =
      ∑ i ∈ X.image κ, (((X.filter fun w => κ w = i).filter fun w => ¬ good (κ w)).card : ℝ) := by
    rw [Finset.cast_card]
    exact (hsplitg (fun w => ¬ good (κ w)) (fun _ => (1 : ℝ))).trans
      (Finset.sum_congr rfl fun i _ => (Finset.cast_card _).symm)
  have hq' : 0 < 1 / q := by positivity
  have hcell : ∀ i ∈ X.image κ, ∑ w ∈ (X.filter fun w => κ w = i).filter A, f w ≤
      (1 + δ) / q * ∑ w ∈ (X.filter fun w => κ w = i).filter B, f w + (1 + δ) * F * err i +
        F / q * (((X.filter fun w => κ w = i).filter fun w => ¬ good (κ w)).card : ℝ) := by
    intro i hi
    set C := X.filter fun w => κ w = i with hC
    have hCX : ∀ w ∈ C, w ∈ X ∧ κ w = i := fun w hw => Finset.mem_filter.1 hw
    have hBsum0 : 0 ≤ ∑ w ∈ C.filter B, f w :=
      Finset.sum_nonneg fun w hw => hf0 w (hCX w (Finset.mem_filter.1 hw).1).1
    have hcnt' := hcnt i hi
    have hAF : ∑ w ∈ C.filter A, f w ≤ (C.filter A).card * F := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun w hw => hfF w (hCX w (Finset.mem_filter.1 hw).1).1
    have hcard0 : (0 : ℝ) ≤ ((C.filter fun w => ¬ good (κ w)).card : ℝ) := Nat.cast_nonneg _
    have herr' : 0 ≤ (1 + δ) * F * err i := mul_nonneg (mul_nonneg (by linarith) hF) (herr i)
    by_cases hg : good i
    · rcases (C.filter B).eq_empty_or_nonempty with hBe | hBne
      · rw [hBe, Finset.card_empty, Nat.cast_zero, zero_div, zero_add] at hcnt'
        have h1 := mul_le_mul_of_nonneg_right hcnt' hF
        have h2 : F * err i ≤ (1 + δ) * F * err i := by
          have := mul_nonneg hδ (mul_nonneg hF (herr i)); nlinarith
        have h3 := mul_nonneg (div_nonneg hF hq.le) hcard0
        have h4 : 0 ≤ (1 + δ) / q * ∑ w ∈ C.filter B, f w :=
          mul_nonneg (div_nonneg (by linarith) hq.le) hBsum0
        linarith
      · obtain ⟨w₀, hw₀, hmin⟩ := (C.filter B).exists_min_image f hBne
        have hw₀C := (Finset.mem_filter.1 hw₀).1
        obtain ⟨hw₀X, hw₀i⟩ := hCX w₀ hw₀C
        have hf₀ := hf0 w₀ hw₀X
        have hle : ∀ w ∈ C.filter A, f w ≤ (1 + δ) * f w₀ := by
          intro w hw
          obtain ⟨hwX, hwi⟩ := hCX w (Finset.mem_filter.1 hw).1
          exact hcomp w hwX w₀ hw₀X (hwi.trans hw₀i.symm) (by rw [hwi]; exact hg)
        have h1 : ∑ w ∈ C.filter A, f w ≤ (C.filter A).card * ((1 + δ) * f w₀) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum hle
        have h2 := mul_le_mul_of_nonneg_right hcnt' (mul_nonneg (by linarith : 0 ≤ 1 + δ) hf₀)
        have h3 : ((C.filter B).card : ℝ) * f w₀ ≤ ∑ w ∈ C.filter B, f w := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum hmin
        have h4 : (1 + δ) * f w₀ * err i ≤ (1 + δ) * F * err i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hfF w₀ hw₀X) (by linarith))
            (herr i)
        have h5 : ((C.filter B).card / q + err i) * ((1 + δ) * f w₀) =
            (1 + δ) / q * (((C.filter B).card : ℝ) * f w₀) + (1 + δ) * f w₀ * err i := by
          field_simp
        have h6 := mul_le_mul_of_nonneg_left h3 (div_nonneg (by linarith : 0 ≤ 1 + δ) hq.le)
        have h7 := mul_nonneg (div_nonneg hF hq.le) hcard0
        linarith
    · have hCbad : C.filter (fun w => ¬ good (κ w)) = C := by
        refine Finset.filter_true_of_mem fun w hw => ?_
        rw [(hCX w hw).2]; exact hg
      rw [hCbad]
      have hBC : ((C.filter B).card : ℝ) ≤ C.card := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have h1 := mul_le_mul_of_nonneg_right hcnt' hF
      have h2 : ((C.filter B).card : ℝ) / q * F ≤ F / q * C.card := by
        have e : ((C.filter B).card : ℝ) / q * F = F / q * (C.filter B).card := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_left hBC (div_nonneg hF hq.le)
      have h3 : err i * F ≤ (1 + δ) * F * err i := by
        have := mul_nonneg hδ (mul_nonneg hF (herr i)); nlinarith
      have h4 : 0 ≤ (1 + δ) / q * ∑ w ∈ C.filter B, f w :=
        mul_nonneg (div_nonneg (by linarith) hq.le) hBsum0
      nlinarith
  rw [hsplitg A f, hsplitg B f, hsplitc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum hcell

/-- The fibre of `x ↦ ⌊(x − lo)/h⌋` over `i` in `[lo, hi]` is an interval. -/
theorem fibre_Icc (lo hi i : ℤ) {h : ℤ} (hh : 0 < h) :
    (Finset.Icc lo hi).filter (fun x => (x - lo) / h = i) =
      Finset.Icc (max lo (lo + i * h)) (min hi (lo + i * h + h - 1)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff, le_min_iff]
  have key : (x - lo) / h = i ↔ i * h ≤ x - lo ∧ x - lo < i * h + h := by
    rw [← Int.le_ediv_iff_mul_le hh, show i * h + h = (i + 1) * h by ring,
      ← Int.ediv_lt_iff_lt_mul hh]
    omega
  rw [key]
  generalize i * h = m
  omega

/-- `μ`-inversion of the primitive count of a finite set of points in `[1, M] × [1, ∞)`. -/
theorem prim_card_moebius_set (S : Finset (ℤ × ℤ)) (M : ℕ)
    (hbox : ∀ w ∈ S, 1 ≤ w.1 ∧ w.1 ≤ (M : ℤ) ∧ 1 ≤ w.2) :
    (((S.filter fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1).card : ℕ) : ℝ) =
      ∑ e ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius e : ℝ) *
        ((S.filter fun w : ℤ × ℤ => (e : ℤ) ∣ w.1 ∧ (e : ℤ) ∣ w.2).card : ℝ) := by
  classical
  have h1 : ((S.filter fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1).card : ℤ) =
      ∑ w ∈ S, if Int.gcd w.1 w.2 = 1 then (1 : ℤ) else 0 := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have h2 : ∀ w ∈ S, (if Int.gcd w.1 w.2 = 1 then (1 : ℤ) else 0) =
      ∑ e ∈ Finset.Icc 1 M, if e ∣ w.1.natAbs ∧ e ∣ w.2.natAbs then
        ArithmeticFunction.moebius e else 0 := by
    intro w hw
    obtain ⟨hw1, hw2, hw3⟩ := hbox w hw
    have ha : 0 < w.1.natAbs := by omega
    have haM : w.1.natAbs ≤ M := by omega
    rw [BoxCount.moeb_sum M w.1.natAbs w.2.natAbs ha haM]
    have hc : Nat.Coprime w.1.natAbs w.2.natAbs ↔ Int.gcd w.1 w.2 = 1 := Iff.rfl
    simp only [hc]
  have h3 : ((S.filter fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1).card : ℤ) =
      ∑ e ∈ Finset.Icc 1 M, ArithmeticFunction.moebius e *
        ((S.filter fun w : ℤ × ℤ => (e : ℤ) ∣ w.1 ∧ (e : ℤ) ∣ w.2).card : ℤ) := by
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    have hf : S.filter (fun w : ℤ × ℤ => (e : ℤ) ∣ w.1 ∧ (e : ℤ) ∣ w.2) =
        S.filter (fun w : ℤ × ℤ => e ∣ w.1.natAbs ∧ e ∣ w.2.natAbs) :=
      Finset.filter_congr (fun w _ => by rw [Int.natCast_dvd, Int.natCast_dvd])
    rw [hf, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact_mod_cast h3

/-- **Primitive lattice points of a rectangle** (Möbius inversion over `gcd`, as in the proof of
L3.6(2), PDF p. 22, for an arbitrary rectangle `[a₀, a₁] × [b₀, b₁] ⊆ [1, M] × [1, ∞)`). -/
theorem rect_prim_est {q rq M T : ℕ} (hq : 0 < q)
    (hcop : ∀ e : ℕ, 0 < e → e ≤ M → Nat.Coprime e q) {v₁ v₂ : ℤ × ℤ}
    (hb : RedBasis q rq v₁ v₂) {ρ : ℝ} (hρ1 : 1 ≤ ρ) (hρ : (nsq v₂ : ℝ) ≤ ρ ^ 2)
    {a₀ a₁ b₀ b₁ : ℤ} (ha₀ : 1 ≤ a₀) (ha₁ : a₁ ≤ M) (hb₀ : 1 ≤ b₀) (hA : a₀ ≤ a₁)
    (hB : b₀ ≤ b₁) (hT1 : 1 ≤ T) (hTM : T ≤ M)
    (hdead : ∀ e : ℕ, T < e → e ≤ M →
      (((Finset.Icc a₀ a₁ ×ˢ Finset.Icc b₀ b₁).filter (Params.InLam q rq)).filter
        (fun w : ℤ × ℤ => (e : ℤ) ∣ w.1 ∧ (e : ℤ) ∣ w.2)).card = 0) :
    |((((Finset.Icc a₀ a₁ ×ˢ Finset.Icc b₀ b₁).filter (Params.InLam q rq)).filter
        (fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1)).card : ℝ) -
      6 / π ^ 2 * (((a₁ : ℝ) - a₀) * ((b₁ : ℝ) - b₀) / q)| ≤
    (5 * ρ * (((a₁ : ℝ) - a₀) + ((b₁ : ℝ) - b₀)) * (1 + log M) + 25 * ρ ^ 2 * T +
      2 * (((a₁ : ℝ) - a₀) * ((b₁ : ℝ) - b₀)) / T) / q := by
  classical
  set S := (Finset.Icc a₀ a₁ ×ˢ Finset.Icc b₀ b₁).filter (Params.InLam q rq) with hS
  have hbox : ∀ w ∈ S, 1 ≤ w.1 ∧ w.1 ≤ (M : ℤ) ∧ 1 ≤ w.2 := by
    intro w hw
    simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hw
    omega
  have hAr : (0 : ℝ) ≤ (a₁ : ℝ) - a₀ := by
    have : (a₀ : ℝ) ≤ a₁ := by exact_mod_cast hA
    linarith
  have hBr : (0 : ℝ) ≤ (b₁ : ℝ) - b₀ := by
    have : (b₀ : ℝ) ≤ b₁ := by exact_mod_cast hB
    linarith
  refine prim_main_est hT1 hTM (fun e => ((S.filter fun w : ℤ × ℤ =>
      (e : ℤ) ∣ w.1 ∧ (e : ℤ) ∣ w.2).card : ℝ)) _ q _ _ ρ (by exact_mod_cast hq)
    (by linarith) hAr hBr (prim_card_moebius_set S M hbox) ?_ ?_ (moebius_partial T hT1)
  · intro e he hTe
    have := hdead e hTe (Finset.mem_Icc.1 he).2
    exact_mod_cast this
  · intro e he
    obtain ⟨he1, heT⟩ := Finset.mem_Icc.1 he
    exact scaled_count_estimate hq he1 (hcop e he1 (heT.trans hTM)) hb hρ1 hρ hAr hBr

/-! ### The cells of `B_{q₀}` -/

namespace Params

variable (P : Params)

/-- The cell width `h = ⌊E_{q₀}/(16 M_G)⌋` (PDF p. 34: sub-boxes of side `≍ M_G^{-1} E_{q₀}`). -/
noncomputable def cellW (q : ℕ) : ℕ := P.Efun q / (16 * P.nG)

/-- The cell of `(a, b) ∈ B_{q₀}`: `(⌊(a − a₀)/h⌋, ⌊(b − b₀)/h⌋)`, `(a₀, b₀)` the lower-left
corner of `B_{q₀}`. -/
noncomputable def cellIdx (q : ℕ) (w : ℤ × ℤ) : ℤ × ℤ :=
  ((w.1 - bqA0 (P.Efun q)) / (P.cellW q : ℤ), (w.2 - bqB0 (P.Efun q)) / (P.cellW q : ℤ))

/-- The Möbius cut-off `T = min(E, ⌊√(2E²S_skew²/q)⌋)` of L3.6(2) (beyond it `Λ ∩ e B_q = ∅`). -/
noncomputable def cutT (q : ℕ) : ℕ :=
  min (P.Efun q) ⌊sqrt (2 * (P.Efun q : ℝ) ^ 2 * (P.Sskew : ℝ) ^ 2 / q)⌋₊

/-- The per-cell error of `cell_count_le`: the `rect_prim_est` errors for `Λ_{q₀,r}`
(`ρ = 2√q S_skew`, cut-off `T`) and, divided by `q₀`, for `ℤ²` (`ρ₁ = 2 S_skew`, cut-off `E`),
with both side lengths `≤ h`. -/
noncomputable def cellErr (q : ℕ) : ℝ :=
  (10 * (2 * sqrt q * P.Sskew) * P.cellW q * (1 + log (P.Efun q)) +
      25 * (2 * sqrt q * P.Sskew) ^ 2 * P.cutT q + 2 * (P.cellW q : ℝ) ^ 2 / P.cutT q +
    (10 * (2 * (P.Sskew : ℝ)) * P.cellW q * (1 + log (P.Efun q)) +
      25 * (2 * (P.Sskew : ℝ)) ^ 2 * P.Efun q + 2 * (P.cellW q : ℝ) ^ 2 / P.Efun q)) / q

end Params

/-! ### `ν` on `B_{q₀}` -/

/-- **`ν` comparability on all of `B_{q₀}`** (PDF p. 33, Lemma 3.5(3)): for `(a,b), (a',b') ∈
B_{q₀}`, `ν_{a,b} ≤ (ln N)^5 ν_{a',b'}`. The proof of `nu_comp` uses only `(a,b) ∈ B_{q₀}`
(via `zbar_facts`). -/
theorem nu_comp_box (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bq q, ∀ w' ∈ P.Bq q, P.nuB q s w ≤ (log (P.N : ℝ)) ^ 5 * P.nuB q s w' := by
  have H := (lemma_3_5_3_comparability hC.pnt).and Params.evLargeN
  refine H.mono fun P hP ⟨hcomp, hL⟩ => ?_
  intro q s hs w' hw' w hw
  obtain ⟨hT, hBX, hXN, hlow, hup, hnd⟩ := zbar_facts hP hL hs hw
  obtain ⟨hT', hBX', hXN', hlow', hup', hnd'⟩ := zbar_facts hP hL hs hw'
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  have hXpos : (0 : ℝ) < (P.Efun q : ℝ) * P.G / (4 * q) :=
    div_pos (mul_pos hEpos hG0) (mul_pos (by norm_num) hq0)
  have hXp : (0 : ℝ) < ((P.zbar q s w : ℚ) : ℝ) := lt_of_lt_of_le hXpos hlow
  have hXp' : (0 : ℝ) < ((P.zbar q s w' : ℚ) : ℝ) := lt_of_lt_of_le hXpos hlow'
  have e8 : 2 * (P.Efun q : ℝ) * P.G / q = 8 * ((P.Efun q : ℝ) * P.G / (4 * q)) := by
    ring
  have h8 : ((P.zbar q s w' : ℚ) : ℝ) ≤ 8 * ((P.zbar q s w : ℚ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlow (show (0 : ℝ) ≤ 8 by norm_num)
    rw [e8] at hup'; linarith
  have h8' : ((P.zbar q s w : ℚ) : ℝ) ≤ 8 * ((P.zbar q s w' : ℚ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlow' (show (0 : ℝ) ≤ 8 by norm_num)
    rw [e8] at hup; linarith
  have hl8 : log (8 : ℝ) ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num); linarith
  have hU := hL.U
  have hlog : |log ((P.zbar q s w' : ℚ) : ℝ) - log ((P.zbar q s w : ℚ) : ℝ)| ≤ Ups (P.N : ℝ) := by
    have a1 := Real.log_le_log hXp' h8
    have a2 := Real.log_le_log hXp h8'
    rw [Real.log_mul (show (8 : ℝ) ≠ 0 by norm_num) hXp.ne'] at a1
    rw [Real.log_mul (show (8 : ℝ) ≠ 0 by norm_num) hXp'.ne'] at a2
    rw [abs_le]; constructor <;> linarith
  have hJ := Params.four_le_J hP hL
  exact hcomp P.J (P.zbar q s w) (P.zbar q s w') 0.16 0.16 (by omega) le_rfl (by norm_num)
    (by norm_num) hT hT' hBX hXN hBX' hXN' hlog hnd hnd'

/-- `max_{B_{q₀}} ν ≤ (ln N)^5 · 100 ∑_{B*} ν / E²` (PDF p. 34, "`max_{B_{q₀}} ν/min ν ≤
(ln N)^5`"): `nu_comp_box` against every `(a', b') ∈ B*` and `|B*| ≥ E²/100`. -/
theorem nuB_le_max (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bq q, P.nuB q s w * ((P.Efun q : ℝ) ^ 2 / 100) ≤
      (log (P.N : ℝ)) ^ 5 * ∑ w' ∈ P.Bstar q s, P.nuB q s w' := by
  have H := ((nu_comp_box hC).and (mu_step_card hC)).and Params.evLargeN
  refine H.mono fun P hP ⟨⟨hcomp, hcard⟩, hL⟩ => ?_
  intro q s hs w hw
  have h1 : ((P.Bstar q s).card : ℝ) * P.nuB q s w ≤
      (log (P.N : ℝ)) ^ 5 * ∑ w' ∈ P.Bstar q s, P.nuB q s w' := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun w' hw' => hcomp q s hs w hw w' (Finset.mem_filter.1 hw').1
  have h3 : P.nuB q s w * ((P.Efun q : ℝ) ^ 2 / 100) ≤ ((P.Bstar q s).card : ℝ) * P.nuB q s w := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hcard q s hs) (P.nuB_nonneg q s w)
  linarith

/-- **`ν` is nearly constant on a cell** (PDF p. 34, "`ν_a` varies by `1 + O(e^{−28(ln ln N)²})`
across each `S`"): two points of one cell with the same tuned pair have `z̄` within a factor
`1 ± 16h/E ⊆ 1 ± e^{−29(ln ln N)²}`, so `lemma_3_5_3_continuity_nu` applies. -/
theorem nuB_cell_cont (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bq q, ∀ w' ∈ P.Bq q, P.cellIdx q w = P.cellIdx q w' → P.tbar q s w = P.tbar q s w' →
      P.nuB q s w ≤ (1 + exp (-28 * P.llN ^ 2)) * P.nuB q s w' := by
  sorry

/-- **Jump-threshold cells** (PDF p. 34, "off the `O(M_G)` jump-threshold sub-boxes"): the points
of `B_{q₀}` sharing a cell with a point of another tuned pair lie within `11 e^{−29(ln ln N)²}`
(in `ln z̄`) of one of the `≤ e^{5 ln ln N}` thresholds (`tuned_threshold`), hence number at
most `E² e^{−28(ln ln N)²}` (`strip_count_log`, as in `mu_card_round_sharp`). -/
theorem bad_cell_card : EvParams fun P => ∀ q s, P.LocalSetting q s →
    (((P.Bq q).filter fun w : ℤ × ℤ =>
        ∃ w' ∈ P.Bq q, P.cellIdx q w' = P.cellIdx q w ∧ P.tbar q s w' ≠ P.tbar q s w).card : ℝ) ≤
      (P.Efun q : ℝ) ^ 2 * exp (-28 * P.llN ^ 2) := by
  sorry

/-- **Primitive lattice points of one cell** (PDF p. 34, the display "area comparison gives"):
for non-skewed `r`, `#(Λ_{q₀,r} ∩ S, prim) ≤ #(S, prim)/q₀ + cellErr` (`rect_prim_est` for
`Λ_{q₀,r}` and for `ℤ²`). -/
theorem cell_count_le : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ r : ℕ, r < q → P.NonSkewed q r → ∀ i : ℤ × ℤ,
      ((((P.Bq q).filter fun w => P.cellIdx q w = i).filter fun w : ℤ × ℤ =>
          Params.InLam q r w ∧ Int.gcd w.1 w.2 = 1).card : ℝ) ≤
        (((P.Bq q).filter fun w => P.cellIdx q w = i).filter fun w : ℤ × ℤ =>
          Int.gcd w.1 w.2 = 1).card / q + P.cellErr q := by
  sorry

/-- **Total cell error** (PDF p. 34, `O(L_N(1/3,−0.49))` relative error per sub-box): the
`≤ (E/h)²` cells contribute `#cells · cellErr ≤ E² e^{−28(ln ln N)²}/q₀`. -/
theorem cell_err_total : EvParams fun P => ∀ q s, P.LocalSetting q s →
    (((P.Bq q).image (P.cellIdx q)).card : ℝ) * P.cellErr q ≤
      (P.Efun q : ℝ) ^ 2 * exp (-28 * P.llN ^ 2) / q := by
  sorry

/-- **Skewed primitive pairs of the box** (PDF p. 33, "each skewed `r` holds at most
`1 + 20E²/q₀` primitive pairs ... totaling `≤ 84 S_skew^{-2} E²`"): proved here by subtraction,
`#(B_q, prim) ≤ (6/π²)E²/32 (1 + o)` (`rect_prim_est` for `ℤ²`) minus the non-skewed ones
`≥ (q − 9q/S²)(1 − C L_N(1/3,−1/2)) (6/π²)E²/(32q)` (L3.6(2), `skew_card`). -/
theorem box_skew_prim_card : EvParams fun P => ∀ q s, P.LocalSetting q s →
    (((P.Bq q).filter fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1 ∧
        ¬ P.NonSkewed q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val).card : ℝ) ≤
      (P.Efun q : ℝ) ^ 2 * exp (-28 * P.llN ^ 2) := by
  sorry

/-- **One lattice against all primitive pairs** (PDF p. 34): for `(a, b) ∈ B*` and
`r = a b⁻¹ mod q₀`, `∑_{Λ_{q₀,r} ∩ B_{q₀}, prim} ν ≤ (1 + e^{−28(ln ln N)²})/q₀ ∑_{B_{q₀}, prim} ν
+ e^{−27(ln ln N)²}/4 · ∑_{B*} ν/q₀` (`cell_sum_le` with the cells of `B_{q₀}`). -/
theorem lat_prim_sum_le (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s,
      ∑ w' ∈ (P.Bq q).filter (fun w' : ℤ × ℤ =>
          Params.InLam q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val w' ∧ Int.gcd w'.1 w'.2 = 1),
        P.nuB q s w' ≤
      (1 + exp (-28 * P.llN ^ 2)) / q *
          ∑ w' ∈ (P.Bq q).filter (fun w' : ℤ × ℤ => Int.gcd w'.1 w'.2 = 1), P.nuB q s w' +
        exp (-27 * P.llN ^ 2) / 4 * ((∑ w' ∈ P.Bstar q s, P.nuB q s w') / q) := by
  sorry

/-- **Primitive pairs outside `B*`** (PDF p. 33): `∑_{B_{q₀}, prim} ν ≤
(1 + e^{−27(ln ln N)²}/4) ∑_{B*} ν`, as `prim ∖ B* ⊆ skew ∪ B_bad-a ∪ rounding boundary` has at
most `3 E² e^{−28(ln ln N)²}` points, each with `ν ≤ 100 (ln N)^5 ∑_{B*} ν/E²`. -/
theorem prim_sum_le (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w' ∈ (P.Bq q).filter (fun w' : ℤ × ℤ => Int.gcd w'.1 w'.2 = 1), P.nuB q s w' ≤
      (1 + exp (-27 * P.llN ^ 2) / 4) * ∑ w' ∈ P.Bstar q s, P.nuB q s w' := by
  sorry

end IntegerFactorization
