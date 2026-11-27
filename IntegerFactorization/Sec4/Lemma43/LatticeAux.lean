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

/-- The cell width: `1 ≤ h`, `16 h M_G ≤ E ≤ 32 h M_G`. -/
theorem Params.cellW_facts {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) :
    1 ≤ P.cellW q ∧ 16 * (P.cellW q : ℝ) * P.nG ≤ P.Efun q ∧
      (P.Efun q : ℝ) ≤ 32 * (P.cellW q : ℝ) * P.nG := by
  obtain ⟨-, hqp, -, -, -, -, -, -, hE1, -, -, -, hEpos, -⟩ := Params.adm_ctx hP hL hs.2.1
  have hlam2 : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  have ht105 : (105 : ℝ) ≤ P.llN := hL.loglog
  have hEexp : exp (1000 * P.llN ^ 2) ≤ (P.Efun q : ℝ) := by
    rw [← Real.le_log_iff_exp_le hEpos]
    have hlq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hqp.one_lt.le)
    nlinarith only [hlq0, hE1, hlam2, sq_nonneg P.llN, ht105]
  have hnG := Params.nG_le (P := P)
  have hn0 : 0 < P.nG := Params.nG_pos
  have h32 : 32 * (P.nG : ℝ) ≤ P.Efun q := by
    refine le_trans ?_ hEexp
    have h4 : (32 : ℝ) ≤ exp 4 := by
      have := Real.add_one_le_exp (4 : ℝ)
      have h2 : (2 : ℝ) ^ 5 ≤ exp 4 := by
        calc (2 : ℝ) ^ 5 ≤ exp (4 / 5) ^ 5 := by
              refine pow_le_pow_left₀ (by norm_num) ?_ 5
              have := Real.add_one_le_exp (4 / 5 : ℝ)
              have h3 : (2 : ℝ) ≤ 4 / 5 + 1 + (4 / 5) ^ 2 / 2 := by norm_num
              have h5 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 / 5 by norm_num)
              linarith
          _ = exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    calc 32 * (P.nG : ℝ) ≤ exp 4 * exp (30 * P.llN ^ 2 + 1) :=
          mul_le_mul h4 hnG (Nat.cast_nonneg _) (exp_pos _).le
      _ = exp (30 * P.llN ^ 2 + 5) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp (1000 * P.llN ^ 2) := exp_le_exp.2 (by nlinarith)
  have h32n : 2 * (16 * P.nG) ≤ P.Efun q := by
    have : ((2 * (16 * P.nG) : ℕ) : ℝ) ≤ P.Efun q := by push_cast; linarith
    exact_mod_cast this
  have hn : 0 < 16 * P.nG := by omega
  have hW1 : 1 ≤ P.cellW q := (Nat.le_div_iff_mul_le hn).2 (by omega)
  have hW2 : P.cellW q * (16 * P.nG) ≤ P.Efun q := Nat.div_mul_le_self _ _
  have hW3 : P.Efun q < P.cellW q * (16 * P.nG) + 16 * P.nG := Nat.lt_div_mul_add hn
  have hW4 : P.Efun q ≤ 32 * P.cellW q * P.nG := by nlinarith
  refine ⟨hW1, ?_, ?_⟩
  · have : ((P.cellW q * (16 * P.nG) : ℕ) : ℝ) ≤ P.Efun q := by exact_mod_cast hW2
    push_cast at this; linarith
  · have : (P.Efun q : ℝ) ≤ ((32 * P.cellW q * P.nG : ℕ) : ℝ) := by exact_mod_cast hW4
    push_cast at this; linarith

/-- Two points of one cell differ by less than `h` in each coordinate. -/
theorem Params.cell_close {P : Params} {q : ℕ} (hW : 1 ≤ P.cellW q) {w w' : ℤ × ℤ}
    (h : P.cellIdx q w = P.cellIdx q w') :
    |w.1 - w'.1| < (P.cellW q : ℤ) ∧ |w.2 - w'.2| < (P.cellW q : ℤ) := by
  have hW' : (0 : ℤ) < P.cellW q := by exact_mod_cast hW
  have key : ∀ x x' lo : ℤ, (x - lo) / (P.cellW q : ℤ) = (x' - lo) / (P.cellW q : ℤ) →
      |x - x'| < P.cellW q := by
    intro x x' lo hx
    have a1 := Int.ediv_mul_le (x - lo) hW'.ne'
    have a2 := Int.lt_ediv_add_one_mul_self (x - lo) hW'
    have b1 := Int.ediv_mul_le (x' - lo) hW'.ne'
    have b2 := Int.lt_ediv_add_one_mul_self (x' - lo) hW'
    rw [hx] at a1 a2
    have e : ((x' - lo) / (P.cellW q : ℤ) + 1) * (P.cellW q : ℤ) =
        (x' - lo) / (P.cellW q : ℤ) * (P.cellW q : ℤ) + P.cellW q := by ring
    rw [abs_lt]; constructor <;> linarith
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact ⟨key _ _ _ h1, key _ _ _ h2⟩

/-- On a cell, `z̄` moves by at most `e^{−30(ln ln N)²} · E G/(4q)` (`16 h ≤ E/M_G`). -/
theorem Params.zbar_cell_close {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ}
    {s : ℕ × ℕ} (hs : P.LocalSetting q s) {w w' : ℤ × ℤ} (hc : P.cellIdx q w = P.cellIdx q w') :
    |((P.zbar q s w : ℚ) : ℝ) - ((P.zbar q s w' : ℚ) : ℝ)| ≤
      exp (-30 * P.llN ^ 2) * ((P.Efun q : ℝ) * P.G / (4 * q)) := by
  obtain ⟨hNB, hadm, hs1, hs2⟩ := hs
  obtain ⟨hq', hqp, -, -, -, -, -, -, -, -, -, -, hEpos, hq0⟩ := Params.adm_ctx hP hL hadm
  obtain ⟨-, hg0'⟩ := Params.blockStart_range hP hL hq' hs1
  obtain ⟨-, hg1'⟩ := Params.blockStart_range hP hL hq' hs2
  obtain ⟨hW1, hW2, -⟩ := Params.cellW_facts hP hL ⟨hNB, hadm, hs1, hs2⟩
  obtain ⟨c1, c2⟩ := Params.cell_close hW1 hc
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  have hnG := Params.nG_ge (P := P)
  set h := (P.cellW q : ℝ) with hh
  have d1 : |(w.1 : ℝ) - w'.1| ≤ h := by
    have : ((|w.1 - w'.1| : ℤ) : ℝ) ≤ ((P.cellW q : ℤ) : ℝ) := by exact_mod_cast c1.le
    push_cast at this; exact this
  have d2 : |(w.2 : ℝ) - w'.2| ≤ h := by
    have : ((|w.2 - w'.2| : ℤ) : ℝ) ≤ ((P.cellW q : ℤ) : ℝ) := by exact_mod_cast c2.le
    push_cast at this; exact this
  set g0 : ℝ := (P.blockStart s.1 : ℝ) with hg0d
  set g1 : ℝ := (P.blockStart s.2 : ℝ) with hg1d
  have hg0r : g0 ≤ 2 * P.G := by rw [hg0d]; exact_mod_cast hg0'
  have hg1r : g1 ≤ 2 * P.G := by rw [hg1d]; exact_mod_cast hg1'
  have hg00 : 0 ≤ g0 := Nat.cast_nonneg _
  have hg10 : 0 ≤ g1 := Nat.cast_nonneg _
  have hz : ((P.zbar q s w : ℚ) : ℝ) - ((P.zbar q s w' : ℚ) : ℝ) =
      (((w.1 : ℝ) - w'.1) * g1 - ((w.2 : ℝ) - w'.2) * g0) / q := by
    rw [Params.zbar, Params.zbar, Params.zrat_real, Params.zrat_real]
    ring
  have hnum : |((w.1 : ℝ) - w'.1) * g1 - ((w.2 : ℝ) - w'.2) * g0| ≤ 4 * h * P.G := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hg00, abs_of_nonneg hg10]
    have a1 := mul_le_mul d1 hg1r hg10 (by positivity)
    have a2 := mul_le_mul d2 hg0r hg00 (by positivity)
    linarith
  rw [hz, abs_div, abs_of_pos hq0]
  have hW2' : 16 * h * exp (30 * P.llN ^ 2) ≤ P.Efun q :=
    le_trans (mul_le_mul_of_nonneg_left hnG (by positivity)) hW2
  have e1 : exp (-30 * P.llN ^ 2) * exp (30 * P.llN ^ 2) = 1 := by
    rw [← exp_add]; simp
  have hkey : 4 * h * P.G ≤ exp (-30 * P.llN ^ 2) * ((P.Efun q : ℝ) * P.G / 4) := by
    have := mul_le_mul_of_nonneg_left hW2' (mul_nonneg (exp_pos (-30 * P.llN ^ 2)).le hG0.le)
    have e2 : exp (-30 * P.llN ^ 2) * (P.G : ℝ) * (16 * h * exp (30 * P.llN ^ 2)) =
        16 * h * P.G * (exp (-30 * P.llN ^ 2) * exp (30 * P.llN ^ 2)) := by ring
    rw [e2, e1] at this
    nlinarith
  calc |((w.1 : ℝ) - w'.1) * g1 - ((w.2 : ℝ) - w'.2) * g0| / q ≤ 4 * h * P.G / q :=
        div_le_div_of_nonneg_right hnum hq0.le
    _ ≤ exp (-30 * P.llN ^ 2) * ((P.Efun q : ℝ) * P.G / 4) / q :=
        div_le_div_of_nonneg_right hkey hq0.le
    _ = exp (-30 * P.llN ^ 2) * ((P.Efun q : ℝ) * P.G / (4 * q)) := by
        field_simp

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

/-- `1200 (ln N)^5 e^{−28(ln ln N)²} ≤ e^{−27(ln ln N)²}`. -/
theorem polylog5_exp28_le {N : ℕ} (hL : LargeN N) :
    1200 * (log (N : ℝ)) ^ 5 * exp (-28 * log (log (N : ℝ)) ^ 2) ≤
      exp (-27 * log (log (N : ℝ)) ^ 2) := by
  set t := log (log (N : ℝ)) with ht
  have ht105 : (105 : ℝ) ≤ t := hL.loglog
  have hlogN : 0 < log (N : ℝ) := by linarith [hL.logN]
  have e1 : (log (N : ℝ)) ^ 5 = exp (5 * t) := by
    rw [show (5 : ℝ) * t = ((5 : ℕ) : ℝ) * t by norm_num, exp_nat_mul, ht, exp_log hlogN]
  have h1 : 1200 ≤ exp (t ^ 2 - 5 * t) := by
    have := add_one_le_exp (t ^ 2 - 5 * t)
    nlinarith
  have e2 : exp (-27 * t ^ 2) = exp (t ^ 2 - 5 * t) * exp (5 * t) * exp (-28 * t ^ 2) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  rw [e1, e2]
  have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos (exp_pos (5 * t)) (exp_pos (-28 * t ^ 2))).le
  nlinarith [h2]

/-- `max_{B_{q₀}} ν ≤ 100 (ln N)^5 ∑_{B*} ν / E²`, as a pointwise bound. -/
theorem nuB_le_F {P : Params} {q : ℕ} {s : ℕ × ℕ} (hE : (0 : ℝ) < P.Efun q) {w : ℤ × ℤ}
    (h : P.nuB q s w * ((P.Efun q : ℝ) ^ 2 / 100) ≤
      (log (P.N : ℝ)) ^ 5 * ∑ w' ∈ P.Bstar q s, P.nuB q s w') :
    P.nuB q s w ≤ 100 * (log (P.N : ℝ)) ^ 5 * (∑ w' ∈ P.Bstar q s, P.nuB q s w') /
      (P.Efun q : ℝ) ^ 2 := by
  have hE2 : (0 : ℝ) < (P.Efun q : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ hE2]
  linarith

/-- `cellErr ≥ 0`. -/
theorem Params.cellErr_nonneg (P : Params) {q : ℕ} (hE : 1 ≤ (P.Efun q : ℝ)) :
    0 ≤ P.cellErr q := by
  unfold Params.cellErr
  have hl : 0 ≤ 1 + log (P.Efun q : ℝ) := by have := Real.log_nonneg hE; linarith
  positivity

/-- **`ν` is nearly constant on a cell** (PDF p. 34, "`ν_a` varies by `1 + O(e^{−28(ln ln N)²})`
across each `S`"): two points of one cell with the same tuned pair have `z̄` within a factor
`1 ± 16h/E ⊆ 1 ± e^{−29(ln ln N)²}`, so `lemma_3_5_3_continuity_nu` applies. -/
theorem nuB_cell_cont (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bq q, ∀ w' ∈ P.Bq q, P.cellIdx q w = P.cellIdx q w' → P.tbar q s w = P.tbar q s w' →
      P.nuB q s w ≤ (1 + exp (-28 * P.llN ^ 2)) * P.nuB q s w' := by
  have H := (lemma_3_5_3_continuity_nu hC.pnt).and Params.evLargeN
  refine H.mono fun P hP ⟨hcont, hL⟩ => ?_
  intro q s hs w hw w' hw' hc ht
  obtain ⟨hT', -, -, hlow', -, -⟩ := zbar_facts hP hL hs hw'
  obtain ⟨hu1, hu2, -, -, hy3, hy4, hu4, hlog, hpow⟩ := hT'
  have hU := hL.U
  have hu4' : 4 * ((P.tbar q s w').1 : ℝ) ≤ 0.16 * Ups P.N := hu4
  have hAdm : P.Admissible (P.tbar q s w').2 (P.tbar q s w').1 :=
    ⟨hy3, hy4, hu1, hu2, by linarith, hpow⟩
  obtain ⟨hqp, -, -, -, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  have hm : (0 : ℝ) < (P.Efun q : ℝ) * P.G / (4 * q) :=
    div_pos (mul_pos (by linarith) hG0) (by linarith)
  have hX0 : (0 : ℝ) < ((P.zbar q s w' : ℚ) : ℝ) := lt_of_lt_of_le hm hlow'
  have hlog' : |4 * ((P.tbar q s w').1 : ℝ) * (log ((P.tbar q s w').2 : ℝ) - κ0) -
      log ((P.zbar q s w' : ℚ) : ℝ)| ≤ 2 := le_trans hlog (by norm_num)
  have hclose := Params.zbar_cell_close hP hL hs hc
  have h3029 : exp (-30 * P.llN ^ 2) ≤ exp (-29 * P.llN ^ 2) :=
    exp_le_exp.2 (by nlinarith [sq_nonneg P.llN])
  have hclose' : |((P.zbar q s w : ℚ) : ℝ) - ((P.zbar q s w' : ℚ) : ℝ)| ≤
      exp (-29 * P.llN ^ 2) * ((P.zbar q s w' : ℚ) : ℝ) :=
    hclose.trans (mul_le_mul h3029 hlow' hm.le (exp_pos _).le)
  have h := hcont _ _ hAdm _ hX0 hlog' _ hclose'
  have h' := (abs_le.1 h).2
  show nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 ≤
    (1 + exp (-28 * P.llN ^ 2)) * nu ((P.zbar q s w' : ℚ) : ℝ) (P.tbar q s w').2 (P.tbar q s w').1
  rw [ht]
  linarith

/-- **Jump-threshold cells** (PDF p. 34, "off the `O(M_G)` jump-threshold sub-boxes"): the points
of `B_{q₀}` sharing a cell with a point of another tuned pair lie within `11 e^{−29(ln ln N)²}`
(in `ln z̄`) of one of the `≤ e^{5 ln ln N}` thresholds (`tuned_threshold`), hence number at
most `E² e^{−28(ln ln N)²}` (`strip_count_log`, as in `mu_card_round_sharp`). -/
theorem bad_cell_card : EvParams fun P => ∀ q s, P.LocalSetting q s →
    (((P.Bq q).filter fun w : ℤ × ℤ =>
        ∃ w' ∈ P.Bq q, P.cellIdx q w' = P.cellIdx q w ∧ P.tbar q s w' ≠ P.tbar q s w).card : ℝ) ≤
      (P.Efun q : ℝ) ^ 2 * exp (-28 * P.llN ^ 2) := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP q s hs
  subst hPN
  have hs0 := hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hadm).1
  have hqI := Finset.mem_Ioc.1 (Finset.mem_filter.1 hq').1
  have hqp : q.Prime := (Finset.mem_filter.1 hq').2
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hBq, hlq1, hlq2⟩ := Params.top_range hP hL hqtop hqI.2
  obtain ⟨hE1, hE2, hE0⟩ := Params.E_log hP hL hBq hqI.2
  have hEq := Params.Efun_lt hP hL hBq hqI.2
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  obtain ⟨hGlo, hGhi, hG0⟩ := Params.G_log hP hL
  obtain ⟨hB1, hB2, hB0⟩ := Params.B_log hP hL
  have ht105 : (105 : ℝ) ≤ P.llN := hL.loglog
  have hlam2 : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  have hlam := hL.lam
  have hlogN := hL.logN
  have ht2 : (11025 : ℝ) ≤ P.llN ^ 2 := hL.llN_sq
  obtain ⟨hbs0, hbs0'⟩ := Params.blockStart_range hP hL hq' hs1
  obtain ⟨hbs1, hbs1'⟩ := Params.blockStart_range hP hL hq' hs2
  -- the small parameters
  have hε : (2 : ℝ)⁻¹ ^ P.Plog ≤ exp (-29 * P.llN ^ 2) := by
    refine (Params.eta_le_exp P.Plog).trans (exp_le_exp.2 ?_)
    have hPl : (60 : ℝ) * (P.L2h : ℝ) ^ 2 + 40 ≤ P.Plog := by
      have h := Nat.le_ceil (60 * P.L2h ^ 2 + 40)
      have : ((60 * P.L2h ^ 2 + 40 : ℚ) : ℝ) ≤ ((⌈60 * P.L2h ^ 2 + 40⌉₊ : ℚ) : ℝ) := by
        exact_mod_cast h
      push_cast at this; exact this
    have hL2' : P.llN - 1 ≤ P.L2h := by
      have := (abs_le.1 hP.L2h_near).1
      unfold Params.llN; linarith
    have h3 : (P.llN - 1) ^ 2 ≤ (P.L2h : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hL2' 2
    nlinarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 21 * exp (-29 * P.llN ^ 2) := ⟨_, rfl⟩
  have hδhalf : δ ≤ 1 / 2 := by
    have := exp_le_inv_1e5 (show -29 * P.llN ^ 2 ≤ -100000 by nlinarith)
    rw [hδ]; linarith
  have hδ0 : (0 : ℝ) ≤ δ := by rw [hδ]; exact mul_nonneg (by norm_num) (exp_pos _).le
  have hexp3029 : exp (-30 * P.llN ^ 2) ≤ exp (-29 * P.llN ^ 2) :=
    exp_le_exp.2 (by linarith only [sq_nonneg P.llN])
  -- every `ln̂ Y_J` is large
  have hY : (1 / 2 : ℚ) < P.lnh (P.Y P.J) := by
    obtain ⟨hy1, -, hy3, -, -⟩ := Params.Yk_facts hP hL (k := P.J)
    have h4 := Params.eta_le (P := P)
    have hr : (1 / 2 : ℝ) < (P.lnh (P.Y P.J) : ℝ) := by
      have := (abs_le.1 hy3).1
      linarith
    have hr' : ((1 / 2 : ℚ) : ℝ) < (P.lnh (P.Y P.J) : ℝ) := by push_cast; exact hr
    exact Rat.cast_lt.1 hr'
  have hbadthr : ∀ w ∈ P.Bq q,
      (∃ w' ∈ P.Bq q, P.cellIdx q w' = P.cellIdx q w ∧ P.tbar q s w' ≠ P.tbar q s w) →
      ∃ θ ∈ P.thresholds P.J, |(θ : ℝ) - log (((w.1 : ℝ) * P.blockStart s.2 -
        (w.2 : ℝ) * P.blockStart s.1) / q)| ≤ δ := by
    rintro w hwB ⟨w', hw'B, hc, hne⟩
    have hTX : P.TunedGood (zrat q (P.blockStart s.1, P.blockStart s.2) w) P.J 0.16 :=
      Params.rat_case hP hL hqtop hqI.2 hwB hbs0 hbs0' hbs1 hbs1'
    have hTg : P.TunedGood (zrat q (P.blockStart s.1, P.blockStart s.2) w') P.J 0.16 :=
      Params.rat_case hP hL hqtop hqI.2 hw'B hbs0 hbs0' hbs1 hbs1'
    obtain ⟨hux1, hux2, -, -, hyx3, hyx4, -, -, -⟩ := hTX
    obtain ⟨hug1, hug2, -, -, hyg3, hyg4, -, -, -⟩ := hTg
    have hB99 : (0 : ℝ) < (P.B : ℝ) ^ (0.99 : ℝ) := Real.rpow_pos_of_pos hB0 _
    have hpx : 0 < (P.tuned (zrat q (P.blockStart s.1, P.blockStart s.2) w) P.J).2 := by
      have := lt_of_lt_of_le hB99 hyx3; exact_mod_cast this
    have hpg : 0 < (P.tuned (zrat q (P.blockStart s.1, P.blockStart s.2) w') P.J).2 := by
      have := lt_of_lt_of_le hB99 hyg3; exact_mod_cast this
    obtain ⟨θ, hθmem, hθ⟩ := Params.tuned_threshold hY hpx hpg hux2 hug2
      (fun h => hne h.symm)
    refine ⟨θ, hθmem, ?_⟩
    obtain ⟨hlowb, hupb, herrb⟩ := Params.lnh_zrat hP hL hq' hwB (g := (P.blockStart s.1,
        P.blockStart s.2)) hbs0 hbs0' hbs1 hbs1'
    obtain ⟨hlowg, hupg, herrg⟩ := Params.lnh_zrat hP hL hq' hw'B (g := (P.blockStart s.1,
        P.blockStart s.2)) hbs0 hbs0' hbs1 hbs1'
    set gc : ℕ × ℕ := (P.blockStart s.1, P.blockStart s.2) with hgc
    have hθR : |(θ : ℝ) - (P.lnh (zrat q gc w) : ℝ)| ≤
        2 * |(P.lnh (zrat q gc w) : ℝ) - (P.lnh (zrat q gc w') : ℝ)| := by
      exact_mod_cast hθ
    set zb : ℝ := ((zrat q gc w : ℚ) : ℝ) with hzb
    set zg : ℝ := ((zrat q gc w' : ℚ) : ℝ) with hzg
    have hm : (0 : ℝ) < (P.Efun q : ℝ) * P.G / (4 * q) :=
      div_pos (mul_pos hEpos hG0) (by linarith)
    have hzbr : zb = ((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q :=
      Params.zrat_real q gc w
    have hclose : |zb - zg| ≤ exp (-30 * P.llN ^ 2) * ((P.Efun q : ℝ) * P.G / (4 * q)) :=
      Params.zbar_cell_close hP hL hs0 hc.symm
    have hlogd : |Real.log zb - Real.log zg| ≤ 8 * exp (-30 * P.llN ^ 2) := by
      refine (abs_log_sub_le hm hlowb hlowg).trans ?_
      rw [div_le_iff₀ hm]
      have := (exp_pos (-30 * P.llN ^ 2)).le
      nlinarith
    have hz1 := abs_sub_le (θ : ℝ) (P.lnh (zrat q gc w) : ℝ) (Real.log zb)
    have hz2 := abs_sub_le (P.lnh (zrat q gc w) : ℝ) (Real.log zb) (P.lnh (zrat q gc w') : ℝ)
    have hz3 := abs_sub_le (Real.log zb) (Real.log zg) (P.lnh (zrat q gc w') : ℝ)
    have hz4 : |Real.log zg - (P.lnh (zrat q gc w') : ℝ)| =
        |(P.lnh (zrat q gc w') : ℝ) - Real.log zg| := abs_sub_comm _ _
    have hz5 : |(P.lnh (zrat q gc w) : ℝ) - Real.log zb| ≤ (2 : ℝ)⁻¹ ^ P.Plog := herrb
    have hz6 : |(P.lnh (zrat q gc w') : ℝ) - Real.log zg| ≤ (2 : ℝ)⁻¹ ^ P.Plog := herrg
    have hfin : |(θ : ℝ) - Real.log zb| ≤ δ := by
      linarith
    rw [hzbr] at hfin
    exact hfin
  -- the number of thresholds
  have hT := Params.thresholds_card (P := P) P.J
  have hℓN : (0 : ℝ) < log (P.N : ℝ) := by linarith
  have hJ4 : (4 : ℝ) ≤ P.J := by exact_mod_cast Params.four_le_J hP hL
  have hgs : ((P.J : ℝ) - 1) * ((P.Lgrid : ℝ) + 1) ≤ 12 * log (P.N : ℝ) * P.llN :=
    Params.grid_size hP hL
  have hLg : (P.Lgrid : ℝ) + 1 ≤ 4 * log (P.N : ℝ) * P.llN := by
    have h1 := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ (P.J : ℝ) - 1 by linarith)
      (show (0 : ℝ) ≤ (P.Lgrid : ℝ) + 1 by positivity)
    linarith
  obtain ⟨-, hQlo, hQhi⟩ := Params.Q0_facts hP hL
  obtain ⟨hm23, e2, e1, hmU⟩ := Params.m_facts hP hL
  have hucap : (P.ucap : ℝ) ≤ P.Lgrid := by
    have h1 : (6 * (P.ucap : ℚ) * P.ℓQ : ℚ) ≤ (P.Lgrid : ℚ) := Nat.le_ceil _
    have h2 : ((6 * (P.ucap : ℚ) * P.ℓQ : ℚ) : ℝ) ≤ (P.Lgrid : ℝ) := by exact_mod_cast h1
    push_cast at h2
    have hℓQ : (1 : ℝ) ≤ P.ℓQ := by
      have := (abs_le.1 (Params.ℓQ_near hP hL)).1
      linarith
    have h3 := mul_le_mul_of_nonneg_left hℓQ (show (0 : ℝ) ≤ 6 * (P.ucap : ℝ) by positivity)
    have h4 : (0 : ℝ) ≤ P.ucap := Nat.cast_nonneg _
    linarith
  have hTle : ((P.thresholds P.J).card : ℝ) ≤ exp (5 * P.llN) := by
    have h1 : ((P.thresholds P.J).card : ℝ) ≤ (P.ucap : ℝ) * ((P.Lgrid : ℝ) + 2) := by
      exact_mod_cast hT
    have hL0 : (0 : ℝ) ≤ P.Lgrid := Nat.cast_nonneg _
    have h2 : (P.ucap : ℝ) * ((P.Lgrid : ℝ) + 2) ≤ ((P.Lgrid : ℝ) + 2) * ((P.Lgrid : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have e : log (P.N : ℝ) = exp P.llN := (exp_log hℓN).symm
    have hte : P.llN ≤ exp P.llN := by linarith only [add_one_le_exp P.llN]
    have h4 : log (P.N : ℝ) * P.llN ≤ exp (2 * P.llN) := by
      rw [e]
      calc exp P.llN * P.llN ≤ exp P.llN * exp P.llN :=
            mul_le_mul_of_nonneg_left hte (exp_pos _).le
        _ = exp (2 * P.llN) := by rw [← exp_add]; congr 1; ring
    have hlt1 : (0 : ℝ) ≤ log (P.N : ℝ) * P.llN := mul_nonneg hℓN.le (by linarith only [ht105])
    have hlt2 : (1 : ℝ) ≤ log (P.N : ℝ) * P.llN := by
      have h1 : (1 : ℝ) ≤ log (P.N : ℝ) := by linarith
      have := mul_le_mul h1 ht105 (by norm_num) (by linarith)
      linarith only [this]
    have h3 : (P.Lgrid : ℝ) + 2 ≤ 5 * (log (P.N : ℝ) * P.llN) := by
      linarith only [hLg, hlt2]
    have h5 : ((P.Lgrid : ℝ) + 2) * ((P.Lgrid : ℝ) + 2) ≤
        (5 * (log (P.N : ℝ) * P.llN)) * (5 * (log (P.N : ℝ) * P.llN)) :=
      mul_self_le_mul_self (by linarith) h3
    have h6 : (log (P.N : ℝ) * P.llN) * (log (P.N : ℝ) * P.llN) ≤
        exp (2 * P.llN) * exp (2 * P.llN) := mul_self_le_mul_self hlt1 h4
    have h7 : exp (2 * P.llN) * exp (2 * P.llN) = exp (4 * P.llN) := by
      rw [← exp_add]; congr 1; ring
    have h8 : (25 : ℝ) ≤ exp P.llN := by linarith [add_one_le_exp P.llN]
    have h9 : exp (5 * P.llN) = exp P.llN * exp (4 * P.llN) := by
      rw [← exp_add]; congr 1; ring
    have h10 := mul_le_mul_of_nonneg_right h8 (exp_pos (4 * P.llN)).le
    linarith only [h1, h2, h5, h6, h7, h9, h10]
  have hEexp : exp (5 * P.llN + 1000) ≤ (P.Efun q : ℝ) := by
    rw [← Real.le_log_iff_exp_le hEpos]
    have hlq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hqp.one_lt.le)
    nlinarith only [hlq0, hE1, hlam2, sq_nonneg P.llN, ht105, sq_nonneg P.llN, hL.llN_ge,
        hL.lam, hL.lamloglog]
  -- the union bound
  have hEexp2 : exp (1000 * P.llN ^ 2) ≤ (P.Efun q : ℝ) := by
    rw [← Real.le_log_iff_exp_le hEpos]
    have hlq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hqp.one_lt.le)
    nlinarith only [hlq0, hE1, hlam2, sq_nonneg P.llN, ht105]
  have hmain : ∀ Bad : Finset (ℤ × ℤ), Bad ⊆ (P.thresholds P.J).biUnion
      (fun θ : ℚ => (P.Bq q).filter fun w : ℤ × ℤ =>
        |(θ : ℝ) - log (((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q)| ≤ δ) →
      (Bad.card : ℝ) ≤ (P.Efun q : ℝ) ^ 2 * exp (-28 * P.llN ^ 2) := by
    intro Bad hB
    have h1 : (Bad.card : ℝ) ≤ (((P.thresholds P.J).biUnion
      (fun θ : ℚ => (P.Bq q).filter fun w : ℤ × ℤ =>
        |(θ : ℝ) - log (((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q)| ≤
            δ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hB
    have h2 : ((((P.thresholds P.J).biUnion
      (fun θ : ℚ => (P.Bq q).filter fun w : ℤ × ℤ =>
        |(θ : ℝ) - log (((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q)| ≤
            δ)).card : ℕ) : ℝ) ≤
        ∑ θ ∈ P.thresholds P.J, (((P.Bq q).filter fun w : ℤ × ℤ =>
        |(θ : ℝ) - log (((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q)| ≤
            δ).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h3 : ∑ θ ∈ P.thresholds P.J, (((P.Bq q).filter fun w : ℤ × ℤ =>
        |(θ : ℝ) - log (((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q)| ≤
            δ).card : ℝ) ≤
        ∑ _θ ∈ P.thresholds P.J, (((P.Efun q : ℝ) / 8 + 1) * (12 * P.Efun q * δ + 1)) :=
      Finset.sum_le_sum fun θ _ => Params.strip_count_log hqp.pos hEpos hG0 hbs0' hbs1 hbs1'
        (θ : ℝ) δ hδ0 hδhalf
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    refine (h1.trans (h2.trans h3)).trans ?_
    rw [hδ]
    exact mcr_numeric_sharp hE0 (Nat.cast_nonneg _) hTle hEexp2 ht105
  refine hmain _ ?_
  intro w hw
  obtain ⟨hwB, hnot⟩ := Finset.mem_filter.1 hw
  obtain ⟨θ, hθ, hθd⟩ := hbadthr w hwB hnot
  exact Finset.mem_biUnion.2 ⟨θ, hθ, Finset.mem_filter.2 ⟨hwB, hθd⟩⟩

/-- The Möbius cut-off: `K ≤ T ≤ E`, `T √q ≤ 2 E S_skew`, and `e > T` (with `e ≤ E`) forces
`e² q > 2 E² S_skew²` (`K = e^{2Λ̂}/8`). -/
theorem Params.cutT_facts {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) :
    1 ≤ P.cutT q ∧ P.cutT q ≤ P.Efun q ∧
    (∀ e : ℕ, P.cutT q < e → e ≤ P.Efun q →
      2 * (P.Efun q : ℝ) ^ 2 * (P.Sskew : ℝ) ^ 2 < (e : ℝ) ^ 2 * q) ∧
    exp (2 * (P.Λ13h : ℝ)) / 8 ≤ P.cutT q ∧
    (P.cutT q : ℝ) * sqrt q ≤ 2 * P.Efun q * P.Sskew := by
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_lt.le
  obtain ⟨hS1, -⟩ := Sskew_facts hP hL
  obtain ⟨hElo, -⟩ := Params.E_two_sided hP hL hBq hq2
  have hK := Params.K_ge hP hL
  set K := exp (2 * (P.Λ13h : ℝ)) / 8 with hKd
  set E : ℝ := (P.Efun q : ℝ) with hEd
  set S : ℝ := (P.Sskew : ℝ) with hSd
  have hsq0 : 0 < sqrt (q : ℝ) := Real.sqrt_pos.2 hq0
  have hsq1 : 1 ≤ sqrt (q : ℝ) := by
    rw [show (1 : ℝ) = sqrt 1 by simp]; exact Real.sqrt_le_sqrt hq1
  have hsqq : sqrt (q : ℝ) * sqrt (q : ℝ) = q := Real.mul_self_sqrt hq0.le
  set g := sqrt (2 * E ^ 2 * S ^ 2 / q) with hg
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have hg2 : g ^ 2 = 2 * E ^ 2 * S ^ 2 / q := Real.sq_sqrt (by positivity)
  have hT : P.cutT q = min (P.Efun q) ⌊g⌋₊ := rfl
  -- `g ≥ E/√q ≥ 4K − 8`
  have hEK : 4 * K * sqrt (q : ℝ) - 8 ≤ E := by linarith
  have hgE : E / sqrt (q : ℝ) ≤ g := by
    rw [hg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, Real.sq_sqrt hq0.le]
    refine div_le_div_of_nonneg_right ?_ hq0.le
    have hS2 : 1 ≤ S ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hS2 (sq_nonneg E)]
  have hEsq : 4 * K - 8 ≤ E / sqrt (q : ℝ) := by
    rw [le_div_iff₀ hsq0]; nlinarith
  have hgK : K + 1 ≤ g := by linarith
  have hfl : K ≤ (⌊g⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one g; linarith
  have hKE : K ≤ E := by nlinarith
  have hKT : K ≤ (P.cutT q : ℝ) := by
    rw [hT, Nat.cast_min]; exact le_min hKE hfl
  have hT1 : 1 ≤ P.cutT q := by
    have : (1 : ℝ) ≤ P.cutT q := by linarith
    exact_mod_cast this
  refine ⟨hT1, by rw [hT]; exact min_le_left _ _, ?_, hKT, ?_⟩
  · intro e he heE
    rw [hT, min_lt_iff] at he
    rcases he with he | he
    · omega
    · have hge : g < e := (Nat.floor_lt hg0).1 he
      have h2 : g ^ 2 < (e : ℝ) ^ 2 := pow_lt_pow_left₀ hge hg0 (by norm_num)
      rw [hg2, div_lt_iff₀ hq0] at h2
      exact h2
  · have hTg : (P.cutT q : ℝ) ≤ g := by
      rw [hT, Nat.cast_min]; exact (min_le_right _ _).trans (Nat.floor_le hg0)
    have hgq : g * sqrt (q : ℝ) ≤ 2 * E * S := by
      have hES : 0 ≤ 2 * E * S := by positivity
      rw [← Real.sqrt_sq hES, hg, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_mul_cancel₀ _ hq0.ne']
      nlinarith [sq_nonneg (E * S)]
    calc (P.cutT q : ℝ) * sqrt q ≤ g * sqrt q := mul_le_mul_of_nonneg_right hTg hsq0.le
      _ ≤ 2 * E * S := hgq

/-- `Λ_{1,0} = ℤ²` is non-skewed. -/
theorem Params.nonSkewed_one (P : Params) (hS : 1 ≤ (P.Sskew : ℝ)) : P.NonSkewed 1 0 := by
  intro w hw _
  have h1 : (1 : ℤ) ≤ nsq w := by
    have h0 := nsq_nonneg w
    have hne : nsq w ≠ 0 := fun h => hw (nsq_eq_zero.1 h)
    omega
  have h1' : (1 : ℝ) ≤ (nsq w : ℝ) := by exact_mod_cast h1
  have hS2 : 1 ≤ (P.Sskew : ℝ) ^ 2 := by nlinarith
  calc ((1 : ℕ) : ℝ) / (P.Sskew : ℝ) ^ 2 ≤ 1 := by
        rw [Nat.cast_one, div_le_one (by positivity)]; exact hS2
    _ ≤ _ := h1'

/-- The arithmetic of `cell_count_le`: the two `rect_prim_est` bounds give
`#(Λ ∩ S, prim) ≤ #(S, prim)/q + cellErr` when both sides of `S` are `≤ h`. -/
theorem cell_count_arith {PL P1 κ A B h ρ ρ₁ L T E q : ℝ} (hq : 0 < q) (hA0 : 0 ≤ A)
    (hAh : A ≤ h) (hB0 : 0 ≤ B) (hBh : B ≤ h) (hρ : 0 ≤ ρ) (hρ₁ : 0 ≤ ρ₁) (hL : 0 ≤ L)
    (hT : 0 < T) (hE : 0 < E)
    (e1 : |PL - κ * (A * B / q)| ≤ (5 * ρ * (A + B) * L + 25 * ρ ^ 2 * T + 2 * (A * B) / T) / q)
    (e2 : |P1 - κ * (A * B / 1)| ≤
      (5 * ρ₁ * (A + B) * L + 25 * ρ₁ ^ 2 * E + 2 * (A * B) / E) / 1) :
    PL ≤ P1 / q + (10 * ρ * h * L + 25 * ρ ^ 2 * T + 2 * h ^ 2 / T +
      (10 * ρ₁ * h * L + 25 * ρ₁ ^ 2 * E + 2 * h ^ 2 / E)) / q := by
  have f1 := (abs_le.1 e1).2
  have f2 := (abs_le.1 e2).1
  rw [div_one, div_one] at f2
  have hAB : A * B ≤ h ^ 2 := by nlinarith
  have hAB0 : 0 ≤ A * B := mul_nonneg hA0 hB0
  have g1 : 5 * ρ * (A + B) * L ≤ 10 * ρ * h * L := by
    have := mul_le_mul_of_nonneg_left (show A + B ≤ 2 * h by linarith) (mul_nonneg hρ hL)
    nlinarith
  have g2 : 5 * ρ₁ * (A + B) * L ≤ 10 * ρ₁ * h * L := by
    have := mul_le_mul_of_nonneg_left (show A + B ≤ 2 * h by linarith) (mul_nonneg hρ₁ hL)
    nlinarith
  have g3 : 2 * (A * B) / T ≤ 2 * h ^ 2 / T := div_le_div_of_nonneg_right (by linarith) hT.le
  have g4 : 2 * (A * B) / E ≤ 2 * h ^ 2 / E := div_le_div_of_nonneg_right (by linarith) hE.le
  have k1 : κ * (A * B / q) = κ * (A * B) / q := by ring
  have k2 : κ * (A * B) ≤ P1 + (10 * ρ₁ * h * L + 25 * ρ₁ ^ 2 * E + 2 * h ^ 2 / E) := by
    linarith
  have k3 : κ * (A * B) / q ≤ (P1 + (10 * ρ₁ * h * L + 25 * ρ₁ ^ 2 * E + 2 * h ^ 2 / E)) / q :=
    div_le_div_of_nonneg_right k2 hq.le
  have k4 : (5 * ρ * (A + B) * L + 25 * ρ ^ 2 * T + 2 * (A * B) / T) / q ≤
      (10 * ρ * h * L + 25 * ρ ^ 2 * T + 2 * h ^ 2 / T) / q :=
    div_le_div_of_nonneg_right (by linarith) hq.le
  have k5 : (P1 + (10 * ρ₁ * h * L + 25 * ρ₁ ^ 2 * E + 2 * h ^ 2 / E)) / q +
      (10 * ρ * h * L + 25 * ρ ^ 2 * T + 2 * h ^ 2 / T) / q =
      P1 / q + (10 * ρ * h * L + 25 * ρ ^ 2 * T + 2 * h ^ 2 / T +
        (10 * ρ₁ * h * L + 25 * ρ₁ ^ 2 * E + 2 * h ^ 2 / E)) / q := by ring
  linarith

/-- A cell of `B_{q₀}` is a rectangle. -/
theorem Params.cell_eq (P : Params) (q : ℕ) (i : ℤ × ℤ) (hW : 0 < P.cellW q) :
    (P.Bq q).filter (fun w => P.cellIdx q w = i) =
      Finset.Icc (max (bqA0 (P.Efun q)) (bqA0 (P.Efun q) + i.1 * P.cellW q))
          (min (P.Efun q : ℤ) (bqA0 (P.Efun q) + i.1 * P.cellW q + P.cellW q - 1)) ×ˢ
        Finset.Icc (max (bqB0 (P.Efun q)) (bqB0 (P.Efun q) + i.2 * P.cellW q))
          (min (bqB1 (P.Efun q)) (bqB0 (P.Efun q) + i.2 * P.cellW q + P.cellW q - 1)) := by
  have hW' : (0 : ℤ) < P.cellW q := by exact_mod_cast hW
  rw [← fibre_Icc _ _ _ hW', ← fibre_Icc _ _ _ hW']
  rw [show P.Bq q = Finset.Icc (bqA0 (P.Efun q)) (P.Efun q : ℤ) ×ˢ
    Finset.Icc (bqB0 (P.Efun q)) (bqB1 (P.Efun q)) from rfl]
  ext w
  simp only [Params.cellIdx, Finset.mem_filter, Finset.mem_product, Prod.ext_iff]
  tauto

/-- **Primitive lattice points of one cell** (PDF p. 34, the display "area comparison gives"):
for non-skewed `r`, `#(Λ_{q₀,r} ∩ S, prim) ≤ #(S, prim)/q₀ + cellErr` (`rect_prim_est` for
`Λ_{q₀,r}` and for `ℤ²`). -/
theorem cell_count_le : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ r : ℕ, r < q → P.NonSkewed q r → ∀ i : ℤ × ℤ,
      ((((P.Bq q).filter fun w => P.cellIdx q w = i).filter fun w : ℤ × ℤ =>
          Params.InLam q r w ∧ Int.gcd w.1 w.2 = 1).card : ℝ) ≤
        (((P.Bq q).filter fun w => P.cellIdx q w = i).filter fun w : ℤ × ℤ =>
          Int.gcd w.1 w.2 = 1).card / q + P.cellErr q := by
  refine Params.evLargeN.mono fun P hP hL => ?_
  intro q s hs r hr hns i
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  obtain ⟨hW1, -, -⟩ := Params.cellW_facts hP hL hs
  obtain ⟨hT1, hTE, hdead, -, -⟩ := Params.cutT_facts hP hL hs
  obtain ⟨hS1, -⟩ := Sskew_facts hP hL
  have herr0 := P.cellErr_nonneg (q := q) (by linarith)
  have hcell := P.cell_eq q i (by omega)
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := bq_bounds (P.Efun q)
  have hA1 : (1 : ℤ) ≤ bqA0 (P.Efun q) := by
    have : (1 : ℝ) ≤ bqA0 (P.Efun q) := by linarith
    exact_mod_cast this
  have hB1 : (1 : ℤ) ≤ bqB0 (P.Efun q) := by
    have : (1 : ℝ) ≤ bqB0 (P.Efun q) := by linarith
    exact_mod_cast this
  set x₀ := max (bqA0 (P.Efun q)) (bqA0 (P.Efun q) + i.1 * P.cellW q) with hx₀
  set x₁ := min (P.Efun q : ℤ) (bqA0 (P.Efun q) + i.1 * P.cellW q + P.cellW q - 1) with hx₁
  set y₀ := max (bqB0 (P.Efun q)) (bqB0 (P.Efun q) + i.2 * P.cellW q) with hy₀
  set y₁ := min (bqB1 (P.Efun q)) (bqB0 (P.Efun q) + i.2 * P.cellW q + P.cellW q - 1) with hy₁
  set C := (P.Bq q).filter (fun w => P.cellIdx q w = i) with hC
  have hfA : C.filter (fun w : ℤ × ℤ => Params.InLam q r w ∧ Int.gcd w.1 w.2 = 1) =
      ((Finset.Icc x₀ x₁ ×ˢ Finset.Icc y₀ y₁).filter (Params.InLam q r)).filter
        (fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1) := by
    rw [hcell, Finset.filter_filter]
  have hfB : C.filter (fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1) =
      ((Finset.Icc x₀ x₁ ×ˢ Finset.Icc y₀ y₁).filter (Params.InLam 1 0)).filter
        (fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1) := by
    rw [hcell, Finset.filter_true_of_mem (s := Finset.Icc x₀ x₁ ×ˢ Finset.Icc y₀ y₁)
      (fun w _ => (by show (1 : ℤ) ∣ _; exact one_dvd _ : Params.InLam 1 0 w))]
  rw [hfA, hfB]
  have hB0 : (0 : ℝ) ≤ (((((Finset.Icc x₀ x₁ ×ˢ Finset.Icc y₀ y₁).filter
      (Params.InLam 1 0)).filter (fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1)).card : ℝ) / q) :=
    div_nonneg (Nat.cast_nonneg _) hq0.le
  by_cases hne : x₀ ≤ x₁ ∧ y₀ ≤ y₁
  swap
  · have hem : Finset.Icc x₀ x₁ ×ˢ Finset.Icc y₀ y₁ = ∅ := by
      rcases not_and_or.1 hne with h | h
      · rw [Finset.Icc_eq_empty h, Finset.empty_product]
      · rw [Finset.Icc_eq_empty h, Finset.product_empty]
    rw [hem]
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_div, zero_add]
    exact herr0
  obtain ⟨hxx, hyy⟩ := hne
  -- the rectangle lies in `B_q`
  have hsubB : Finset.Icc x₀ x₁ ×ˢ Finset.Icc y₀ y₁ ⊆ P.Bq q := by
    rw [← hcell]; exact Finset.filter_subset _ _
  -- the lattice `Λ_{q,r}`
  obtain ⟨v₁, v₂, hb⟩ := exists_redBasis q r hqp.pos
  have hS1n : 1 ≤ P.Sskew := by exact_mod_cast hS1
  have hsq1 : 1 ≤ sqrt (q : ℝ) := by
    rw [show (1 : ℝ) = sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hqp.pos)
  have hρ1 : 1 ≤ 2 * sqrt (q : ℝ) * P.Sskew := by nlinarith
  have hρ : (nsq v₂ : ℝ) ≤ (2 * sqrt (q : ℝ) * P.Sskew) ^ 2 := by
    have := hb.nsq_v₂_le (P := P) hqp.pos hS1 hns
    calc (nsq v₂ : ℝ) ≤ 4 * q * (P.Sskew : ℝ) ^ 2 := this
      _ = (2 * sqrt (q : ℝ) * P.Sskew) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hcop : ∀ e : ℕ, 0 < e → e ≤ P.Efun q → Nat.Coprime e q := by
    intro e he heE
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 ?_)
    intro hd
    have h1 := Nat.le_of_dvd he hd
    have h2 : (e : ℝ) ≤ P.Efun q := by exact_mod_cast heE
    have h3 : (q : ℝ) ≤ e := by exact_mod_cast h1
    linarith
  have hx1E : x₁ ≤ (P.Efun q : ℤ) := min_le_left _ _
  have hx0 : 1 ≤ x₀ := hA1.trans (le_max_left _ _)
  have hy0 : 1 ≤ y₀ := hB1.trans (le_max_left _ _)
  have hdeadq : ∀ e : ℕ, P.cutT q < e → e ≤ P.Efun q →
      (((Finset.Icc x₀ x₁ ×ˢ Finset.Icc y₀ y₁).filter (Params.InLam q r)).filter
        (fun w : ℤ × ℤ => (e : ℤ) ∣ w.1 ∧ (e : ℤ) ∣ w.2)).card = 0 := by
    intro e he heE
    by_contra hpos
    have hsub : (((Finset.Icc x₀ x₁ ×ˢ Finset.Icc y₀ y₁).filter (Params.InLam q r)).filter
        (fun w : ℤ × ℤ => (e : ℤ) ∣ w.1 ∧ (e : ℤ) ∣ w.2)) ⊆
        (P.latBox q r).filter (fun w : ℤ × ℤ => (e : ℤ) ∣ w.1 ∧ (e : ℤ) ∣ w.2) := by
      intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨Finset.mem_filter.2 ⟨hsubB hw.1.1, hw.1.2⟩, hw.2⟩
    have hpos' := lt_of_lt_of_le (Nat.pos_of_ne_zero hpos) (Finset.card_le_card hsub)
    have he0 : 0 < e := lt_of_le_of_lt (Nat.zero_le _) he
    have h1 := cnt_dead hE0 he0 (hcop e he0 heE) hS1n hns hpos'
    have h2 := hdead e he heE
    linarith
  have eq1 := rect_prim_est hqp.pos hcop hb hρ1 hρ hx0 hx1E hy0 hxx hyy hT1 hTE hdeadq
  -- the lattice `ℤ² = Λ_{1,0}`
  obtain ⟨u₁, u₂, hb₁⟩ := exists_redBasis 1 0 one_pos
  have hρ₁1 : 1 ≤ 2 * (P.Sskew : ℝ) := by linarith
  have hρ₁ : (nsq u₂ : ℝ) ≤ (2 * (P.Sskew : ℝ)) ^ 2 := by
    have := hb₁.nsq_v₂_le (P := P) one_pos hS1 (P.nonSkewed_one hS1)
    calc (nsq u₂ : ℝ) ≤ 4 * ((1 : ℕ) : ℝ) * (P.Sskew : ℝ) ^ 2 := this
      _ = (2 * (P.Sskew : ℝ)) ^ 2 := by push_cast; ring
  have hE1 : 1 ≤ P.Efun q := by
    have : (1 : ℝ) ≤ P.Efun q := by linarith
    exact_mod_cast this
  have eq2 := rect_prim_est (q := 1) (rq := 0) (M := P.Efun q) (T := P.Efun q) one_pos
    (fun e _ _ => Nat.coprime_one_right e) hb₁ hρ₁1 hρ₁ hx0 hx1E hy0 hxx hyy hE1 le_rfl
    (fun e h1 h2 => absurd h2 (not_le.2 h1))
  rw [Nat.cast_one] at eq2
  -- the sizes of the cell
  have hxr : (x₀ : ℝ) ≤ x₁ := by exact_mod_cast hxx
  have hyr : (y₀ : ℝ) ≤ y₁ := by exact_mod_cast hyy
  have hxh : (x₁ : ℝ) - x₀ ≤ P.cellW q := by
    have h1 : x₁ ≤ bqA0 (P.Efun q) + i.1 * P.cellW q + P.cellW q - 1 := min_le_right _ _
    have h2 : bqA0 (P.Efun q) + i.1 * P.cellW q ≤ x₀ := le_max_right _ _
    have : x₁ - x₀ ≤ (P.cellW q : ℤ) := by linarith
    exact_mod_cast this
  have hyh : (y₁ : ℝ) - y₀ ≤ P.cellW q := by
    have h1 : y₁ ≤ bqB0 (P.Efun q) + i.2 * P.cellW q + P.cellW q - 1 := min_le_right _ _
    have h2 : bqB0 (P.Efun q) + i.2 * P.cellW q ≤ y₀ := le_max_right _ _
    have : y₁ - y₀ ≤ (P.cellW q : ℤ) := by linarith
    exact_mod_cast this
  have hL0 : 0 ≤ 1 + log (P.Efun q : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ P.Efun q by linarith); linarith
  have hT0 : (0 : ℝ) < P.cutT q := by exact_mod_cast hT1
  unfold Params.cellErr
  exact cell_count_arith hq0 (by linarith) hxh (by linarith) hyh (by positivity) (by positivity)
    hL0 hT0 (by linarith) eq1 eq2

/-- There are at most `(E/h)²` cells. -/
theorem Params.cell_image_card (P : Params) (q : ℕ) (hW : 0 < P.cellW q)
    (hEh : 16 * (P.cellW q : ℝ) ≤ P.Efun q) :
    (((P.Bq q).image (P.cellIdx q)).card : ℝ) ≤ ((P.Efun q : ℝ) / P.cellW q) ^ 2 := by
  have hW' : (0 : ℤ) < P.cellW q := by exact_mod_cast hW
  have hWr : (0 : ℝ) < P.cellW q := by exact_mod_cast hW
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := bq_bounds (P.Efun q)
  have hE16 : (16 : ℝ) ≤ P.Efun q := by
    have : (1 : ℝ) ≤ P.cellW q := by exact_mod_cast hW
    linarith
  set m₁ := ((P.Efun q : ℤ) - bqA0 (P.Efun q)) / (P.cellW q : ℤ) with hm₁
  set m₂ := (bqB1 (P.Efun q) - bqB0 (P.Efun q)) / (P.cellW q : ℤ) with hm₂
  have hd1 : (0 : ℤ) ≤ (P.Efun q : ℤ) - bqA0 (P.Efun q) := by
    have : (0 : ℝ) ≤ ((P.Efun q : ℤ) : ℝ) - bqA0 (P.Efun q) := by push_cast; linarith
    exact_mod_cast this
  have hd2 : (0 : ℤ) ≤ bqB1 (P.Efun q) - bqB0 (P.Efun q) := by
    have : (0 : ℝ) ≤ (bqB1 (P.Efun q) : ℝ) - bqB0 (P.Efun q) := by linarith
    exact_mod_cast this
  have hm₁0 : 0 ≤ m₁ := Int.ediv_nonneg hd1 hW'.le
  have hm₂0 : 0 ≤ m₂ := Int.ediv_nonneg hd2 hW'.le
  have hsub : (P.Bq q).image (P.cellIdx q) ⊆ Finset.Icc 0 m₁ ×ˢ Finset.Icc 0 m₂ := by
    intro i hi
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hi
    have hw' : w ∈ Finset.Icc (bqA0 (P.Efun q)) (P.Efun q : ℤ) ×ˢ
        Finset.Icc (bqB0 (P.Efun q)) (bqB1 (P.Efun q)) := hw
    simp only [Finset.mem_product, Finset.mem_Icc] at hw'
    simp only [Params.cellIdx, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨Int.ediv_nonneg (by omega) hW'.le, Int.ediv_le_ediv hW' (by omega)⟩,
      ⟨Int.ediv_nonneg (by omega) hW'.le, Int.ediv_le_ediv hW' (by omega)⟩⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at hcard
  have hcr : (((P.Bq q).image (P.cellIdx q)).card : ℝ) ≤ ((m₁ : ℝ) + 1) * ((m₂ : ℝ) + 1) := by
    have h1 : ((m₁ + 1 - 0).toNat : ℝ) = (m₁ : ℝ) + 1 := by
      rw [sub_zero]; exact_mod_cast Int.toNat_of_nonneg (by omega)
    have h2 : ((m₂ + 1 - 0).toNat : ℝ) = (m₂ : ℝ) + 1 := by
      rw [sub_zero]; exact_mod_cast Int.toNat_of_nonneg (by omega)
    have := (Nat.cast_le (α := ℝ)).2 hcard
    push_cast at this
    rw [h1, h2] at this
    exact this
  have hm₁h : (m₁ : ℝ) * P.cellW q ≤ P.Efun q / 4 := by
    have := Int.ediv_mul_le ((P.Efun q : ℤ) - bqA0 (P.Efun q)) hW'.ne'
    have h' : ((m₁ * (P.cellW q : ℤ) : ℤ) : ℝ) ≤ (((P.Efun q : ℤ) - bqA0 (P.Efun q) : ℤ) : ℝ) := by
      exact_mod_cast this
    push_cast at h'
    linarith
  have hm₂h : (m₂ : ℝ) * P.cellW q ≤ P.Efun q / 4 := by
    have := Int.ediv_mul_le (bqB1 (P.Efun q) - bqB0 (P.Efun q)) hW'.ne'
    have h' : ((m₂ * (P.cellW q : ℤ) : ℤ) : ℝ) ≤ ((bqB1 (P.Efun q) - bqB0 (P.Efun q) : ℤ) : ℝ) := by
      exact_mod_cast this
    push_cast at h'
    linarith
  set u := (P.Efun q : ℝ) / P.cellW q with hu
  have hu16 : 16 ≤ u := by rw [hu, le_div_iff₀ hWr]; linarith
  have hm₁u : (m₁ : ℝ) ≤ u / 4 := by
    rw [hu, div_div, le_div_iff₀ (by positivity)]; linarith
  have hm₂u : (m₂ : ℝ) ≤ u / 4 := by
    rw [hu, div_div, le_div_iff₀ (by positivity)]; linarith
  have hm₁0' : (0 : ℝ) ≤ m₁ := by exact_mod_cast hm₁0
  have hm₂0' : (0 : ℝ) ≤ m₂ := by exact_mod_cast hm₂0
  refine hcr.trans ?_
  nlinarith [mul_le_mul hm₁u hm₂u hm₂0' (by linarith)]

/-- The arithmetic of `cell_err_total`: with `u = E/h ≤ 32 M_G`, `2K√q ≤ E`, `K ≤ T, E`,
`T√q ≤ 2ES`, the `(E/h)²` cells cost `≤ 210000 S³ M_G² L E²/K`. -/
theorem cell_err_arith {E h q sq S nG L T K : ℝ} (hh : 0 < h) (hq : sq ^ 2 = q)
    (hsq : 1 ≤ sq) (hS : 1 ≤ S) (hnG : 1 ≤ nG) (hL : 1 ≤ L) (hK : 1 ≤ K) (hKT : K ≤ T)
    (hKE : K ≤ E) (hEh : E ≤ 32 * h * nG) (hTq : T * sq ≤ 2 * E * S) (hEK : 2 * K * sq ≤ E) :
    (E / h) ^ 2 * (10 * (2 * sq * S) * h * L + 25 * (2 * sq * S) ^ 2 * T + 2 * h ^ 2 / T +
      (10 * (2 * S) * h * L + 25 * (2 * S) ^ 2 * E + 2 * h ^ 2 / E)) ≤
      E ^ 2 / K * (210000 * S ^ 3 * nG ^ 2 * L) := by
  have hK0 : 0 < K := by linarith
  have hE0 : 0 < E := by linarith
  have hT0 : 0 < T := by linarith
  set u := E / h with hu
  have hEu : E = u * h := by rw [hu]; field_simp
  have hu0 : 0 < u := div_pos hE0 hh
  have hu32 : u ≤ 32 * nG := by rw [hu, div_le_iff₀ hh]; linarith
  have hS0 : 0 < S := by linarith
  -- `√q ≤ E/(2K)` and `E ≤ E²/K`
  have hsqE : sq ≤ E / (2 * K) := by rw [le_div_iff₀ (by positivity)]; linarith only [hEK]
  have hEE : E ≤ E ^ 2 / K := by
    rw [le_div_iff₀ hK0]; nlinarith only [mul_le_mul_of_nonneg_left hKE hE0.le]
  have hE2K : 0 ≤ E ^ 2 / K := by positivity
  -- (a)
  have ta : u ^ 2 * (10 * (2 * sq * S) * h * L) ≤ E ^ 2 / K * (320 * S * L * nG) := by
    have e : u ^ 2 * (10 * (2 * sq * S) * h * L) = 20 * S * L * u * (sq * E) := by
      rw [hEu]; ring
    have h1 : sq * E ≤ E ^ 2 / (2 * K) := by
      calc sq * E ≤ E / (2 * K) * E := mul_le_mul_of_nonneg_right hsqE hE0.le
        _ = E ^ 2 / (2 * K) := by ring
    have h2 : 20 * S * L * u ≤ 20 * S * L * (32 * nG) :=
      mul_le_mul_of_nonneg_left hu32 (by positivity)
    rw [e]
    calc 20 * S * L * u * (sq * E) ≤ 20 * S * L * (32 * nG) * (E ^ 2 / (2 * K)) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = E ^ 2 / K * (320 * S * L * nG) := by first | (field_simp; done) | (field_simp; ring)
  -- (b)
  have tb : u ^ 2 * (25 * (2 * sq * S) ^ 2 * T) ≤ E ^ 2 / K * (102400 * nG ^ 2 * S ^ 3) := by
    have e : u ^ 2 * (25 * (2 * sq * S) ^ 2 * T) = 100 * S ^ 2 * u ^ 2 * (sq * (T * sq)) := by
      ring
    have h1 : sq * (T * sq) ≤ E ^ 2 / K * S := by
      calc sq * (T * sq) ≤ E / (2 * K) * (2 * E * S) :=
            mul_le_mul hsqE hTq (by positivity) (by positivity)
        _ = E ^ 2 / K * S := by first | (field_simp; done) | (field_simp; ring)
    have h2 : u ^ 2 ≤ (32 * nG) ^ 2 := pow_le_pow_left₀ hu0.le hu32 2
    rw [e]
    calc 100 * S ^ 2 * u ^ 2 * (sq * (T * sq)) ≤ 100 * S ^ 2 * (32 * nG) ^ 2 * (E ^ 2 / K * S) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h1 (by positivity)
            (by positivity)
      _ = E ^ 2 / K * (102400 * nG ^ 2 * S ^ 3) := by ring
  -- (c)
  have tc : u ^ 2 * (2 * h ^ 2 / T) ≤ E ^ 2 / K * 2 := by
    have e : u ^ 2 * (2 * h ^ 2 / T) = 2 * E ^ 2 / T := by rw [hEu]; field_simp
    rw [e]
    calc 2 * E ^ 2 / T ≤ 2 * E ^ 2 / K := div_le_div_of_nonneg_left (by positivity) hK0 hKT
      _ = E ^ 2 / K * 2 := by ring
  -- (d)
  have td : u ^ 2 * (10 * (2 * S) * h * L) ≤ E ^ 2 / K * (640 * S * L * nG) := by
    have e : u ^ 2 * (10 * (2 * S) * h * L) = 20 * S * L * u * E := by rw [hEu]; ring
    have h2 : 20 * S * L * u ≤ 20 * S * L * (32 * nG) :=
      mul_le_mul_of_nonneg_left hu32 (by positivity)
    rw [e]
    calc 20 * S * L * u * E ≤ 20 * S * L * (32 * nG) * (E ^ 2 / K) :=
          mul_le_mul h2 hEE hE0.le (by positivity)
      _ = E ^ 2 / K * (640 * S * L * nG) := by ring
  -- (e)
  have te : u ^ 2 * (25 * (2 * S) ^ 2 * E) ≤ E ^ 2 / K * (102400 * nG ^ 2 * S ^ 2) := by
    have h2 : u ^ 2 ≤ (32 * nG) ^ 2 := pow_le_pow_left₀ hu0.le hu32 2
    calc u ^ 2 * (25 * (2 * S) ^ 2 * E) = 100 * S ^ 2 * u ^ 2 * E := by ring
      _ ≤ 100 * S ^ 2 * (32 * nG) ^ 2 * (E ^ 2 / K) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) hEE hE0.le (by positivity)
      _ = E ^ 2 / K * (102400 * nG ^ 2 * S ^ 2) := by ring
  -- (f)
  have tf : u ^ 2 * (2 * h ^ 2 / E) ≤ E ^ 2 / K * 2 := by
    have e : u ^ 2 * (2 * h ^ 2 / E) = 2 * E := by rw [hEu]; field_simp
    rw [e]; linarith only [hEE]
  -- total
  have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS
  have a1 : S ≤ S ^ 3 := by nlinarith only [hS2, hS]
  have hS3 : S ^ 2 ≤ S ^ 3 := by nlinarith only [hS, hS2]
  have hn2 : nG ≤ nG ^ 2 := by nlinarith only [hnG]
  have k1 : S * L * nG ≤ S ^ 3 * nG ^ 2 * L := by
    have a2 := mul_le_mul a1 hn2 (by linarith) (by positivity)
    have a3 := mul_le_mul_of_nonneg_right a2 (by linarith : (0 : ℝ) ≤ L)
    linarith only [a3]
  have k4 : S ^ 3 * nG ^ 2 ≤ S ^ 3 * nG ^ 2 * L := le_mul_of_one_le_right (by positivity) hL
  have k2 : nG ^ 2 * S ^ 2 ≤ S ^ 3 * nG ^ 2 * L := by
    have a4 : nG ^ 2 * S ^ 2 ≤ nG ^ 2 * S ^ 3 := mul_le_mul_of_nonneg_left hS3 (by positivity)
    linarith only [a4, k4]
  have k3 : (1 : ℝ) ≤ S ^ 3 * nG ^ 2 * L := by
    have b1 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ hS
    have b2 : (1 : ℝ) ≤ nG ^ 2 := one_le_pow₀ hnG
    have b3 := mul_le_mul b1 b2 (by norm_num) (by positivity)
    linarith only [b3, k4]
  have hsum : 320 * S * L * nG + 102400 * nG ^ 2 * S ^ 3 + 2 + 640 * S * L * nG +
      102400 * nG ^ 2 * S ^ 2 + 2 ≤ 210000 * S ^ 3 * nG ^ 2 * L := by
    linarith only [k1, k2, k3, k4]
  have hfin := mul_le_mul_of_nonneg_left hsum hE2K
  rw [mul_add, mul_add, mul_add, mul_add, mul_add]
  linarith only [ta, tb, tc, td, te, tf, hfin]

/-- The numerics of `cell_err_total`: `210000 S³ M_G² L ≤ e^{−28(ln ln N)²} K`. -/
theorem cell_err_numeric {S nG L Λ Λh t : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ exp (Λh / 2 + 2))
    (hn0 : 0 ≤ nG) (hnG : nG ≤ exp (30 * t ^ 2 + 1)) (hL0 : 0 ≤ L) (hL : L ≤ exp (0.01 * Λ))
    (hΛh : Λ - 1 ≤ Λh) (hΛ : 10 ^ 5 * (t + 1) ^ 2 ≤ Λ) (ht : 105 ≤ t) :
    210000 * S ^ 3 * nG ^ 2 * L ≤ exp (-28 * t ^ 2) * (exp (2 * Λh) / 8) := by
  have h1 : S ^ 3 ≤ exp (3 * (Λh / 2 + 2)) := by
    rw [show (3 : ℝ) * (Λh / 2 + 2) = ((3 : ℕ) : ℝ) * (Λh / 2 + 2) by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ hS0 hS 3
  have h2 : nG ^ 2 ≤ exp (2 * (30 * t ^ 2 + 1)) := by
    rw [show (2 : ℝ) * (30 * t ^ 2 + 1) = ((2 : ℕ) : ℝ) * (30 * t ^ 2 + 1) by norm_num,
      exp_nat_mul]
    exact pow_le_pow_left₀ hn0 hnG 2
  have he := Real.exp_one_gt_d9
  have h13 : (210000 : ℝ) ≤ exp 13 := by
    have h2' : exp 1 ^ 13 = exp 13 := by rw [← exp_nat_mul]; norm_num
    have h3 : (2.7 : ℝ) ^ 13 ≤ exp 1 ^ 13 := pow_le_pow_left₀ (by norm_num) (by linarith) 13
    have h4 : (210000 : ℝ) ≤ 2.7 ^ 13 := by norm_num
    linarith
  have h8 : (8 : ℝ) ≤ exp 3 := by
    have h2' : exp 1 ^ 3 = exp 3 := by rw [← exp_nat_mul]; norm_num
    have h3 : (2.7 : ℝ) ^ 3 ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have h4 : (8 : ℝ) ≤ 2.7 ^ 3 := by norm_num
    linarith
  have hA : 210000 * S ^ 3 * nG ^ 2 * L ≤
      exp 13 * exp (3 * (Λh / 2 + 2)) * exp (2 * (30 * t ^ 2 + 1)) * exp (0.01 * Λ) := by
    have b1 := mul_le_mul h13 h1 (by positivity) (exp_pos _).le
    have b2 := mul_le_mul b1 h2 (by positivity) (by positivity)
    exact mul_le_mul b2 hL hL0 (by positivity)
  have e1 : exp 13 * exp (3 * (Λh / 2 + 2)) * exp (2 * (30 * t ^ 2 + 1)) * exp (0.01 * Λ) =
      exp (1.5 * Λh + 60 * t ^ 2 + 0.01 * Λ + 21) := by
    rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
  have e2 : exp (-28 * t ^ 2) * (exp (2 * Λh) / 8) = exp (-28 * t ^ 2 + 2 * Λh) / 8 := by
    rw [exp_add]; ring
  rw [e1] at hA
  rw [e2, le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
  have hB : exp (1.5 * Λh + 60 * t ^ 2 + 0.01 * Λ + 21) * exp 3 ≤ exp (-28 * t ^ 2 + 2 * Λh) := by
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    nlinarith
  have hC := mul_le_mul_of_nonneg_left h8 (exp_pos (1.5 * Λh + 60 * t ^ 2 + 0.01 * Λ + 21)).le
  nlinarith

/-- **Total cell error** (PDF p. 34, `O(L_N(1/3,−0.49))` relative error per sub-box): the
`≤ (E/h)²` cells contribute `#cells · cellErr ≤ E² e^{−28(ln ln N)²}/q₀`. -/
theorem cell_err_total : EvParams fun P => ∀ q s, P.LocalSetting q s →
    (((P.Bq q).image (P.cellIdx q)).card : ℝ) * P.cellErr q ≤
      (P.Efun q : ℝ) ^ 2 * exp (-28 * P.llN ^ 2) / q := by
  have H : EvParams fun P : Params =>
      LargeN P.N ∧ (log (P.N : ℝ) + 1) ^ 1 ≤ exp (0.01 * Lambda13 P.N) := by
    apply EvParams.of_eventually
    filter_upwards [eventually_LargeN, polylog_le_L13 1 1 (show (0 : ℝ) < 0.01 by norm_num)]
      with N hL hpoly P hPN _
    subst hPN
    rw [one_mul] at hpoly
    exact ⟨hL, hpoly⟩
  refine H.mono fun P hP ⟨hL, hpoly⟩ => ?_
  intro q s hs
  rw [pow_one] at hpoly
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_lt.le
  obtain ⟨hW1, hW2, hW3⟩ := Params.cellW_facts hP hL hs
  obtain ⟨hT1, hTE, -, hKT, hTq⟩ := Params.cutT_facts hP hL hs
  obtain ⟨hElo, -⟩ := Params.E_two_sided hP hL hBq hq2
  have hK := Params.K_ge hP hL
  obtain ⟨hS1, hSlog⟩ := Sskew_facts hP hL
  obtain ⟨hΛ1, hΛ2⟩ := abs_le.1 hP.Λ13h_near
  have hWr : (1 : ℝ) ≤ P.cellW q := by exact_mod_cast hW1
  have hnG1 : (1 : ℝ) ≤ P.nG := by exact_mod_cast Params.nG_pos (P := P)
  have hsq1 : 1 ≤ sqrt (q : ℝ) := by
    rw [show (1 : ℝ) = sqrt 1 by simp]; exact Real.sqrt_le_sqrt hq1
  have hsq2 : sqrt (q : ℝ) ^ 2 = q := Real.sq_sqrt hq0.le
  have hTEr : (P.cutT q : ℝ) ≤ P.Efun q := by exact_mod_cast hTE
  have hlogE : 0 ≤ log (P.Efun q : ℝ) := Real.log_nonneg (by linarith)
  have hEK : 2 * (exp (2 * (P.Λ13h : ℝ)) / 8) * sqrt (q : ℝ) ≤ P.Efun q := by nlinarith
  have hEh : 16 * (P.cellW q : ℝ) ≤ P.Efun q := by nlinarith
  have hI := P.cell_image_card q (by omega) hEh
  have harith := cell_err_arith (E := (P.Efun q : ℝ)) (h := (P.cellW q : ℝ)) (q := (q : ℝ))
    (sq := sqrt (q : ℝ)) (S := (P.Sskew : ℝ)) (nG := (P.nG : ℝ)) (L := 1 + log (P.Efun q : ℝ))
    (T := (P.cutT q : ℝ)) (K := exp (2 * (P.Λ13h : ℝ)) / 8) (by linarith) hsq2 hsq1 hS1 hnG1
    (by linarith) (by linarith) hKT (hKT.trans hTEr) hW3 hTq hEK
  -- `L ≤ e^{0.01 Λ}`
  have hEN : (P.Efun q : ℝ) ≤ P.N := by
    have : (q : ℝ) ≤ P.N := by exact_mod_cast hq2.trans (Params.Q0_le_N (P := P))
    linarith
  have hLb : 1 + log (P.Efun q : ℝ) ≤ exp (0.01 * Lambda13 P.N) := by
    have := Real.log_le_log (by linarith) hEN
    linarith
  have hS0 : (0 : ℝ) < P.Sskew := by linarith
  have hSexp : (P.Sskew : ℝ) ≤ exp ((P.Λ13h : ℝ) / 2 + 2) := by
    calc (P.Sskew : ℝ) = exp (log (P.Sskew : ℝ)) := (Real.exp_log hS0).symm
      _ ≤ _ := Real.exp_le_exp.2 hSlog
  have hnum := cell_err_numeric hS0.le hSexp (by linarith) (Params.nG_le (P := P)) (by linarith)
    hLb (by linarith) hL.lamloglog hL.loglog
  have herr0 := P.cellErr_nonneg (q := q) (by linarith)
  unfold Params.cellErr at herr0 ⊢
  set X := 10 * (2 * sqrt q * P.Sskew) * P.cellW q * (1 + log (P.Efun q)) +
      25 * (2 * sqrt q * P.Sskew) ^ 2 * P.cutT q + 2 * (P.cellW q : ℝ) ^ 2 / P.cutT q +
    (10 * (2 * (P.Sskew : ℝ)) * P.cellW q * (1 + log (P.Efun q)) +
      25 * (2 * (P.Sskew : ℝ)) ^ 2 * P.Efun q + 2 * (P.cellW q : ℝ) ^ 2 / P.Efun q) with hX
  have hX0 : 0 ≤ X := by
    have := mul_nonneg herr0 hq0.le
    rwa [div_mul_cancel₀ _ hq0.ne'] at this
  have hE2K : 0 ≤ (P.Efun q : ℝ) ^ 2 / (exp (2 * (P.Λ13h : ℝ)) / 8) := by positivity
  have k1 : (((P.Bq q).image (P.cellIdx q)).card : ℝ) * X ≤
      ((P.Efun q : ℝ) / P.cellW q) ^ 2 * X := mul_le_mul_of_nonneg_right hI hX0
  have k2 : ((P.Efun q : ℝ) / P.cellW q) ^ 2 * X ≤ (P.Efun q : ℝ) ^ 2 * exp (-28 * P.llN ^ 2) := by
    refine harith.trans ?_
    have := mul_le_mul_of_nonneg_left hnum hE2K
    have e : (P.Efun q : ℝ) ^ 2 / (exp (2 * (P.Λ13h : ℝ)) / 8) *
        (exp (-28 * P.llN ^ 2) * (exp (2 * (P.Λ13h : ℝ)) / 8)) =
        (P.Efun q : ℝ) ^ 2 * exp (-28 * P.llN ^ 2) := by
      field_simp
    linarith
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (k1.trans k2) hq0.le

/-- The arithmetic of `box_prim_upper`. -/
theorem box_prim_arith {Pt κ A B E S L : ℝ} (hκ : 0 ≤ κ) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hAl : A ≤ E / 4) (hBl : B ≤ E / 8) (hE : 1 ≤ E) (hS : 1 ≤ S) (hL : 1 ≤ L)
    (f1 : Pt - κ * (A * B) ≤ 5 * (2 * S) * (A + B) * L + 25 * (2 * S) ^ 2 * E +
      2 * (A * B) / E) :
    Pt ≤ κ * (E ^ 2 / 32) + 120 * S ^ 2 * L * E := by
  have hAB : A * B ≤ E ^ 2 / 32 := by
    have := mul_le_mul hAl hBl hB0 (by linarith)
    linarith only [this]
  have k1 := mul_le_mul_of_nonneg_left hAB hκ
  have hSS : S ≤ S ^ 2 := by nlinarith only [hS]
  have hS2 : 1 ≤ S ^ 2 := by nlinarith only [hS]
  have k2 : S * (A + B) * L ≤ S ^ 2 * L * E := by
    have a1 := mul_le_mul hSS (show A + B ≤ E by linarith) (by linarith) (by linarith)
    have a2 := mul_le_mul_of_nonneg_right a1 (by linarith : (0 : ℝ) ≤ L)
    linarith only [a2]
  have k3 : S ^ 2 * E ≤ S ^ 2 * L * E := by
    have := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ S ^ 2 * E)
    linarith only [this]
  have k4 : 2 * (A * B) / E ≤ S ^ 2 * L * E := by
    rw [div_le_iff₀ (by linarith)]
    have a1 : 1 ≤ S ^ 2 * L := by nlinarith only [hS2, hL]
    have a2 := mul_le_mul_of_nonneg_right a1 (by positivity : (0 : ℝ) ≤ E * E)
    nlinarith only [hAB, a2, hE]
  have e1 : 25 * (2 * S) ^ 2 * E = 100 * (S ^ 2 * E) := by ring
  have e2 : 5 * (2 * S) * (A + B) * L = 10 * (S * (A + B) * L) := by ring
  rw [e1, e2] at f1
  have hW : 0 ≤ S ^ 2 * L * E := by positivity
  linarith only [f1, k1, k2, k3, k4, hW]

/-- All primitive pairs of `B_{q₀}`: at most `(6/π²) E²/32 + 120 S_skew² (1 + ln E) E`
(`rect_prim_est` for `ℤ² = Λ_{1,0}` on the whole box). -/
theorem Params.box_prim_upper {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ}
    {s : ℕ × ℕ} (hs : P.LocalSetting q s) :
    (((P.Bq q).filter fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1).card : ℝ) ≤
      6 / π ^ 2 * ((P.Efun q : ℝ) ^ 2 / 32) +
        120 * (P.Sskew : ℝ) ^ 2 * (1 + log (P.Efun q : ℝ)) * P.Efun q := by
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  obtain ⟨hS1, -⟩ := Sskew_facts hP hL
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := bq_bounds (P.Efun q)
  set E : ℕ := P.Efun q with hEd
  have hA1 : (1 : ℤ) ≤ bqA0 E := by
    have : (1 : ℝ) ≤ bqA0 E := by linarith
    exact_mod_cast this
  have hB1 : (1 : ℤ) ≤ bqB0 E := by
    have : (1 : ℝ) ≤ bqB0 E := by linarith
    exact_mod_cast this
  have hAE : bqA0 E ≤ (E : ℤ) := by
    have : (bqA0 E : ℝ) ≤ ((E : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hBB : bqB0 E ≤ bqB1 E := by
    have : (bqB0 E : ℝ) ≤ bqB1 E := by linarith
    exact_mod_cast this
  have hE1 : 1 ≤ E := by
    have : (1 : ℝ) ≤ E := by linarith
    exact_mod_cast this
  obtain ⟨u₁, u₂, hb₁⟩ := exists_redBasis 1 0 one_pos
  have hρ₁1 : 1 ≤ 2 * (P.Sskew : ℝ) := by linarith
  have hρ₁ : (nsq u₂ : ℝ) ≤ (2 * (P.Sskew : ℝ)) ^ 2 := by
    have := hb₁.nsq_v₂_le (P := P) one_pos hS1 (P.nonSkewed_one hS1)
    calc (nsq u₂ : ℝ) ≤ 4 * ((1 : ℕ) : ℝ) * (P.Sskew : ℝ) ^ 2 := this
      _ = (2 * (P.Sskew : ℝ)) ^ 2 := by push_cast; ring
  have est := rect_prim_est (q := 1) (rq := 0) (M := E) (T := E) one_pos
    (fun e _ _ => Nat.coprime_one_right e) hb₁ hρ₁1 hρ₁ hA1 le_rfl hB1 hAE hBB hE1 le_rfl
    (fun e h1 h2 => absurd h2 (not_le.2 h1))
  have hfB : (P.Bq q).filter (fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1) =
      ((Finset.Icc (bqA0 E) (E : ℤ) ×ˢ Finset.Icc (bqB0 E) (bqB1 E)).filter
        (Params.InLam 1 0)).filter (fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1) := by
    rw [Finset.filter_true_of_mem (s := Finset.Icc (bqA0 E) (E : ℤ) ×ˢ
      Finset.Icc (bqB0 E) (bqB1 E))
      (fun w _ => (by show (1 : ℤ) ∣ _; exact one_dvd _ : Params.InLam 1 0 w))]
    rfl
  rw [hfB]
  rw [Nat.cast_one, div_one, div_one] at est
  have f1 := (abs_le.1 est).2
  set A : ℝ := ((E : ℤ) : ℝ) - bqA0 E with hA
  set B : ℝ := (bqB1 E : ℝ) - bqB0 E with hB
  have hA0 : 0 ≤ A := by rw [hA]; push_cast; linarith
  have hB0 : 0 ≤ B := by rw [hB]; linarith
  have hAl : A ≤ E / 4 := by rw [hA]; push_cast; linarith
  have hBl : B ≤ E / 8 := by rw [hB]; linarith
  have hEr : (1 : ℝ) ≤ E := by exact_mod_cast hE1
  have hL0 : 0 ≤ log (E : ℝ) := Real.log_nonneg hEr
  exact box_prim_arith (by positivity) hA0 hB0 hAl hBl hEr hS1 (by linarith) (by linarith)

/-- The numerics of `box_skew_prim_card`. -/
theorem skew_numeric {E S2 L c Λ Λh t κ : ℝ} (hE : exp (2 * Λh) / 4 ≤ E)
    (hS2lo : exp (Λh - 4) ≤ S2) (hS2hi : S2 ≤ exp (Λh + 4)) (hL0 : 0 ≤ L)
    (hL : L ≤ exp (0.01 * Λ)) (hc0 : 0 ≤ c) (hc : c ≤ exp (-29 * t ^ 2)) (hΛh : Λ - 1 ≤ Λh)
    (hΛ : 10 ^ 5 * (t + 1) ^ 2 ≤ Λ) (ht : 105 ≤ t) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1) :
    κ * (E ^ 2 / 32) * (9 / S2 + c) + 120 * S2 * L * E ≤ E ^ 2 * exp (-28 * t ^ 2) := by
  have he := Real.exp_one_gt_d9
  have h9 : (9 : ℝ) ≤ exp 3 := by
    have h2' : exp 1 ^ 3 = exp 3 := by rw [← exp_nat_mul]; norm_num
    have h3 : (2.7 : ℝ) ^ 3 ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have h4 : (9 : ℝ) ≤ 2.7 ^ 3 := by norm_num
    linarith
  have h960 : (960 : ℝ) ≤ exp 7 := by
    have h2' : exp 1 ^ 7 = exp 7 := by rw [← exp_nat_mul]; norm_num
    have h3 : (2.7 : ℝ) ^ 7 ≤ exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith) 7
    have h4 : (960 : ℝ) ≤ 2.7 ^ 7 := by norm_num
    linarith
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hlt : t ^ 2 ≤ (t + 1) ^ 2 := by nlinarith only [ht]
  have hx := exp_pos (-28 * t ^ 2)
  have hS2 : 0 < S2 := lt_of_lt_of_le (exp_pos _) hS2lo
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) hE
  -- `9/S² ≤ e^{−28 t²}`
  have ha : 9 / S2 ≤ exp (-28 * t ^ 2) := by
    rw [div_le_iff₀ hS2]
    have b1 : exp 3 ≤ exp (-28 * t ^ 2) * exp (Λh - 4) := by
      rw [← exp_add]
      exact exp_le_exp.2 (by nlinarith only [hΛh, hΛ, hlt, ht2])
    have b2 := mul_le_mul_of_nonneg_left hS2lo hx.le
    linarith only [h9, b1, b2]
  have hb : c ≤ exp (-28 * t ^ 2) := hc.trans (exp_le_exp.2 (by nlinarith only [ht2]))
  have hsum : κ * (E ^ 2 / 32) * (9 / S2 + c) ≤ E ^ 2 * exp (-28 * t ^ 2) / 16 := by
    have c0 : 0 ≤ 9 / S2 + c := by positivity
    have c1 : 9 / S2 + c ≤ 2 * exp (-28 * t ^ 2) := by linarith only [ha, hb]
    have c2 : κ * (E ^ 2 / 32) ≤ E ^ 2 / 32 := by
      have := mul_le_mul_of_nonneg_right hκ (by positivity : (0 : ℝ) ≤ E ^ 2 / 32)
      linarith only [this]
    have c3 := mul_le_mul c2 c1 c0 (by positivity)
    linarith only [c3]
  -- `120 S² L E ≤ E² e^{−28 t²}/2`
  have hc2 : 120 * S2 * L * E ≤ E ^ 2 * exp (-28 * t ^ 2) / 2 := by
    have d1 : S2 * L ≤ exp (Λh + 4) * exp (0.01 * Λ) :=
      mul_le_mul hS2hi hL hL0 (exp_pos _).le
    have d2 : 240 * (exp (Λh + 4) * exp (0.01 * Λ)) ≤ exp (2 * Λh) / 4 * exp (-28 * t ^ 2) := by
      have e1 : exp (Λh + 4) * exp (0.01 * Λ) * exp 7 * 4 ≤ exp (2 * Λh) * exp (-28 * t ^ 2) := by
        rw [← exp_add, ← exp_add, ← exp_add]
        have e4 : (4 : ℝ) ≤ exp 2 := by
          have h2' : exp 1 ^ 2 = exp 2 := by rw [← exp_nat_mul]; norm_num
          have h3 : (2.7 : ℝ) ^ 2 ≤ exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
          have h4 : (4 : ℝ) ≤ 2.7 ^ 2 := by norm_num
          linarith
        have e5 := mul_le_mul_of_nonneg_left e4
          (exp_pos (Λh + 4 + 0.01 * Λ + 7)).le
        rw [← exp_add] at e5
        refine e5.trans (exp_le_exp.2 ?_)
        nlinarith only [hΛh, hΛ, hlt, ht2]
      have e2 := mul_le_mul_of_nonneg_left h960 (by positivity :
        (0 : ℝ) ≤ exp (Λh + 4) * exp (0.01 * Λ))
      have e3 : 0 ≤ exp (2 * Λh) * exp (-28 * t ^ 2) := by positivity
      linarith only [e1, e2, e3]
    have d3 : 240 * (S2 * L) ≤ E * exp (-28 * t ^ 2) := by
      have := mul_le_mul_of_nonneg_right hE hx.le
      nlinarith only [d1, d2, this]
    have d4 := mul_le_mul_of_nonneg_left d3 hE0.le
    nlinarith only [d4]
  linarith only [hsum, hc2, mul_pos (pow_pos hE0 2) hx]

/-- The final arithmetic of `box_skew_prim_card`. -/
theorem skew_assemble {Pns Psk Ptot κE W Sm NSc Sk q Y c a R : ℝ} (hpart : Pns + Psk = Ptot)
    (hup : Ptot ≤ κE + W) (hT : Sm ≤ Pns) (hs : NSc * ((1 - c) * Y) ≤ Sm)
    (hc : NSc + Sk = q) (hsk : Sk ≤ q * a) (hqY : q * Y = κE) (hc0 : 0 ≤ c) (hc1 : 0 ≤ 1 - c)
    (ha0 : 0 ≤ a) (hY : 0 ≤ Y) (hκE : 0 ≤ κE) (hnum : κE * (a + c) + W ≤ R) : Psk ≤ R := by
  have h1 : (q - q * a) * ((1 - c) * Y) ≤ NSc * ((1 - c) * Y) :=
    mul_le_mul_of_nonneg_right (by linarith only [hc, hsk]) (mul_nonneg hc1 hY)
  have e1 : (q - q * a) * ((1 - c) * Y) = κE * (1 - a) * (1 - c) := by
    rw [← hqY]; ring
  have h2 : κE * (1 - (a + c)) ≤ κE * (1 - a) * (1 - c) := by
    have e2 : κE * (1 - a) * (1 - c) = κE * (1 - (a + c)) + κE * (a * c) := by ring
    rw [e2]
    have := mul_nonneg hκE (mul_nonneg ha0 hc0)
    linarith only [this]
  have e3 : κE * (1 - (a + c)) = κE - κE * (a + c) := by ring
  linarith only [h1, e1, h2, e3, hpart, hup, hT, hs, hnum]

/-- **Skewed primitive pairs of the box** (PDF p. 33, "each skewed `r` holds at most
`1 + 20E²/q₀` primitive pairs ... totaling `≤ 84 S_skew^{-2} E²`"): proved here by subtraction,
`#(B_q, prim) ≤ (6/π²)E²/32 (1 + o)` (`rect_prim_est` for `ℤ²`) minus the non-skewed ones
`≥ (q − 9q/S²)(1 − C L_N(1/3,−1/2)) (6/π²)E²/(32q)` (L3.6(2), `skew_card`). -/
theorem box_skew_prim_card : EvParams fun P => ∀ q s, P.LocalSetting q s →
    (((P.Bq q).filter fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1 ∧
        ¬ P.NonSkewed q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val).card : ℝ) ≤
      (P.Efun q : ℝ) ^ 2 * exp (-28 * P.llN ^ 2) := by
  obtain ⟨C, N₁, h1⟩ := lemma_3_6_2
  obtain ⟨N₂, h2⟩ := EvParams.of_eventually
    (Φ := fun P => LargeN P.N ∧ C * L13 P.N (-1 / 2) ≤ exp (-29 * P.llN ^ 2) ∧
      (log (P.N : ℝ) + 1) ^ 1 ≤ exp (0.01 * Lambda13 P.N)) (by
    filter_upwards [eventually_LargeN,
      eventually_polylog_L13_le_exp_loglog C 0 29 (ε := 1 / 2) (by norm_num),
      polylog_le_L13 1 1 (show (0 : ℝ) < 0.01 by norm_num)]
      with N hL hC hpoly P hPN _
    subst hPN
    refine ⟨hL, ?_, by rw [one_mul] at hpoly; exact hpoly⟩
    have e : (-1 / 2 : ℝ) = -(1 / 2) := by norm_num
    rw [e]; unfold Params.llN; simpa using hC)
  refine ⟨max N₁ N₂, fun P hP hN q s hs => ?_⟩
  obtain ⟨hL, hC, hpoly⟩ := h2 P hP (le_trans (le_max_right _ _) hN)
  rw [pow_one] at hpoly
  have hs0 := hs
  obtain ⟨-, hadm, -, -⟩ := hs
  obtain ⟨hq', hqp, hq1, hq2, hqtop, hBq, -, -, -, -, hE0, hEq, hEpos,
      hq0⟩ := Params.adm_ctx hP hL hadm
  obtain ⟨hS, -, -⟩ := Params.skew_numerics hP hL hq'
  haveI : Fact q.Prime := ⟨hqp⟩
  set c := max (C * L13 P.N (-1 / 2)) 0 with hcd
  have hc0 : 0 ≤ c := le_max_right _ _
  have hcη : c ≤ exp (-29 * P.llN ^ 2) := max_le hC (exp_pos _).le
  -- the non-skewed residues
  set NS := (Finset.range q).filter fun r => P.NonSkewed q r with hNS
  have hval : ∀ r : ℕ, r < q → ∀ w ∈ P.latBoxPrim q r,
      w ∈ P.Bq q ∧ Int.gcd w.1 w.2 = 1 ∧ ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val = r := by
    intro r hr w hw
    simp only [Params.latBoxPrim, Params.latBox, Finset.mem_filter] at hw
    obtain ⟨⟨hwB, hlam⟩, hg⟩ := hw
    obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hwB
    have hb0 : (0 : ℤ) < w.2 := by
      have : (0 : ℝ) < w.2 := by linarith
      exact_mod_cast this
    have hbq : w.2 < (q : ℤ) := by
      have : (w.2 : ℝ) < q := by linarith
      exact_mod_cast this
    have hb : (w.2 : ZMod q) ≠ 0 := by
      intro h
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd w.2 q).1 h
      exact absurd (Int.le_of_dvd hb0 this) (not_le.2 hbq)
    have ha : (w.1 : ZMod q) = (r : ZMod q) * (w.2 : ZMod q) := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (w.1 - (r : ℤ) * w.2) q).2 hlam
      push_cast at this
      exact sub_eq_zero.1 this
    refine ⟨hwB, hg, ?_⟩
    rw [ha, mul_inv_cancel_right₀ hb]
    exact ZMod.val_natCast_of_lt hr
  set Y : ℝ := 6 / π ^ 2 * (P.Efun q : ℝ) ^ 2 / (32 * q) with hY
  have hYpos : 0 < Y := by
    rw [hY]
    exact div_pos (mul_pos (div_pos (by norm_num) (by positivity)) (pow_pos hEpos 2))
      (mul_pos (by norm_num) hq0)
  have hr : ∀ r ∈ NS, (1 - c) * Y ≤ ((P.latBoxPrim q r).card : ℝ) := by
    intro r hrm
    obtain ⟨hrr, hns⟩ := Finset.mem_filter.1 hrm
    have hrq : r < q := Finset.mem_range.1 hrr
    obtain ⟨-, -, h⟩ := h1 P hP (le_trans (le_max_left _ _) hN) q r hqp hBq hq2 hrq hns
    have h' : -(C * L13 (P.N : ℝ) (-1 / 2)) ≤ ((P.latBoxPrim q r).card : ℝ) / Y - 1 :=
      (abs_le.1 h).1
    have hdiv : 1 - c ≤ ((P.latBoxPrim q r).card : ℝ) / Y := by
      have := le_max_left (C * L13 P.N (-1 / 2)) 0
      linarith
    rwa [le_div_iff₀ hYpos] at hdiv
  have hdisj : (NS : Set ℕ).PairwiseDisjoint (fun r => P.latBoxPrim q r) := by
    intro r hrm r' hrm' hne
    refine Finset.disjoint_left.2 fun w h1 h2 => hne ?_
    have hrq := Finset.mem_range.1 (Finset.mem_filter.1 hrm).1
    have hrq' := Finset.mem_range.1 (Finset.mem_filter.1 hrm').1
    exact (hval r hrq w h1).2.2.symm.trans (hval r' hrq' w h2).2.2
  have hsub : NS.biUnion (fun r => P.latBoxPrim q r) ⊆
      (P.Bq q).filter fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1 ∧
        P.NonSkewed q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val := by
    intro w hw
    obtain ⟨r, hrm, hwr⟩ := Finset.mem_biUnion.1 hw
    obtain ⟨hrr, hns⟩ := Finset.mem_filter.1 hrm
    obtain ⟨hwB, hg, hv⟩ := hval r (Finset.mem_range.1 hrr) w hwr
    exact Finset.mem_filter.2 ⟨hwB, hg, by rw [hv]; exact hns⟩
  have hcardU : (NS.biUnion (fun r => P.latBoxPrim q r)).card =
      ∑ r ∈ NS, (P.latBoxPrim q r).card := Finset.card_biUnion hdisj
  have hsum : (NS.card : ℝ) * ((1 - c) * Y) ≤ ∑ r ∈ NS, ((P.latBoxPrim q r).card : ℝ) := by
    have := Finset.card_nsmul_le_sum NS (fun r => ((P.latBoxPrim q r).card : ℝ)) ((1 - c) * Y) hr
    rwa [nsmul_eq_mul] at this
  have hsk := Params.skew_card (P := P) (q := q) (by omega) hqp
  have hcnt : NS.card + ((Finset.range q).filter fun r => ¬ P.NonSkewed q r).card = q := by
    rw [hNS, Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hcnt' : (NS.card : ℝ) + (((Finset.range q).filter fun r => ¬ P.NonSkewed q r).card : ℝ)
      = q := by exact_mod_cast hcnt
  have hTcard : ((NS.biUnion (fun r => P.latBoxPrim q r)).card : ℝ) ≤
      (((P.Bq q).filter fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1 ∧
        P.NonSkewed q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  rw [hcardU] at hTcard
  push_cast at hTcard
  -- the partition of the primitive pairs
  have hpart : (((P.Bq q).filter fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1 ∧
        P.NonSkewed q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val).card : ℝ) +
      (((P.Bq q).filter fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1 ∧
        ¬ P.NonSkewed q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val).card : ℝ) =
      (((P.Bq q).filter fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1).card : ℝ) := by
    have := Finset.card_filter_add_card_filter_not
      (s := (P.Bq q).filter fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1)
      (fun w : ℤ × ℤ => P.NonSkewed q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val)
    rw [Finset.filter_filter, Finset.filter_filter] at this
    exact_mod_cast this
  have hup := Params.box_prim_upper hP hL hs0
  -- numerics
  obtain ⟨hS1, hSlog⟩ := Sskew_facts hP hL
  have hS2lo := Sskew_sq_ge hP hL
  have hS0 : (0 : ℝ) < P.Sskew := by linarith
  have hS2hi : (P.Sskew : ℝ) ^ 2 ≤ exp ((P.Λ13h : ℝ) + 4) := by
    have : (P.Sskew : ℝ) ≤ exp ((P.Λ13h : ℝ) / 2 + 2) := by
      calc (P.Sskew : ℝ) = exp (log (P.Sskew : ℝ)) := (Real.exp_log hS0).symm
        _ ≤ _ := Real.exp_le_exp.2 hSlog
    calc (P.Sskew : ℝ) ^ 2 ≤ exp ((P.Λ13h : ℝ) / 2 + 2) ^ 2 := pow_le_pow_left₀ hS0.le this 2
      _ = exp ((P.Λ13h : ℝ) + 4) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨hΛ1, hΛ2⟩ := abs_le.1 hP.Λ13h_near
  have hlogE : 0 ≤ log (P.Efun q : ℝ) := Real.log_nonneg (by linarith)
  have hEN : (P.Efun q : ℝ) ≤ P.N := by
    have : (q : ℝ) ≤ P.N := by exact_mod_cast hq2.trans (Params.Q0_le_N (P := P))
    linarith
  have hLb : 1 + log (P.Efun q : ℝ) ≤ exp (0.01 * Lambda13 P.N) := by
    have := Real.log_le_log (by linarith) hEN
    linarith
  obtain ⟨hElo, -⟩ := Params.E_two_sided hP hL hBq hq2
  have hK := Params.K_ge hP hL
  have hsq1 : 1 ≤ sqrt (q : ℝ) := by
    rw [show (1 : ℝ) = sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hqp.pos)
  have hElow : exp (2 * (P.Λ13h : ℝ)) / 4 ≤ P.Efun q := by
    have hKs := mul_le_mul_of_nonneg_left hsq1 (by linarith : (0 : ℝ) ≤ exp (2 * (P.Λ13h : ℝ)) / 8)
    linarith only [hElo, hKs, hK]
  have hpi : 9 < π ^ 2 := by
    have := pi_gt_three
    nlinarith only [this]
  have hκ : 6 / π ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hnum := skew_numeric (κ := 6 / π ^ 2) hElow hS2lo hS2hi (by linarith) hLb hc0 hcη
    (by linarith) hL.lamloglog hL.loglog (by positivity) hκ
  -- assemble
  have hqY : (q : ℝ) * Y = 6 / π ^ 2 * ((P.Efun q : ℝ) ^ 2 / 32) := by
    rw [hY]; field_simp
  have hSk' : (((Finset.range q).filter fun r => ¬ P.NonSkewed q r).card : ℝ) ≤
      q * (9 / (P.Sskew : ℝ) ^ 2) := by
    calc _ ≤ 9 * ((q : ℝ) / (P.Sskew : ℝ) ^ 2) := hsk
      _ = q * (9 / (P.Sskew : ℝ) ^ 2) := by ring
  have ht0 : 0 ≤ P.llN ^ 2 := sq_nonneg _
  have hc1 : 0 ≤ 1 - c := by
    have : exp (-29 * P.llN ^ 2) ≤ 1 := exp_le_one_iff.2 (by linarith only [ht0])
    linarith only [this, hcη]
  exact skew_assemble hpart hup hTcard hsum hcnt' hSk' hqY hc0 hc1 (by positivity) hYpos.le
    (by positivity) hnum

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
  classical
  have H := (((((nuB_le_max hC).and (nuB_cell_cont hC)).and bad_cell_card).and
    cell_count_le).and cell_err_total).and Params.evLargeN
  refine H.mono fun P hP ⟨⟨⟨⟨⟨hmax, hcont⟩, hbad⟩, hcnt⟩, herr⟩, hL⟩ => ?_
  intro q s hs w hw
  obtain ⟨hqp, -, -, -, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  haveI : Fact q.Prime := ⟨hqp⟩
  set r := ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val with hr
  have hrq : r < q := ZMod.val_lt _
  have hns : P.NonSkewed q r := (Finset.mem_filter.1 hw).2.2.2.1
  set SS := ∑ w' ∈ P.Bstar q s, P.nuB q s w' with hSS
  set F := 100 * (log (P.N : ℝ)) ^ 5 * SS / (P.Efun q : ℝ) ^ 2 with hF
  set δ := exp (-28 * P.llN ^ 2) with hδ
  have hδ0 : 0 ≤ δ := (exp_pos _).le
  have hδ1 : δ ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg P.llN])
  have hSS0 : 0 ≤ SS := Finset.sum_nonneg fun w _ => P.nuB_nonneg q s w
  have hlogN : 0 ≤ (log (P.N : ℝ)) ^ 5 := pow_nonneg (by linarith [hL.logN]) 5
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hfF : ∀ w' ∈ P.Bq q, P.nuB q s w' ≤ F := fun w' hw' => nuB_le_F hEpos (hmax q s hs w' hw')
  have hcomp : ∀ w₁ ∈ P.Bq q, ∀ w₂ ∈ P.Bq q, P.cellIdx q w₁ = P.cellIdx q w₂ →
      (fun i : ℤ × ℤ => ∀ x ∈ P.Bq q, P.cellIdx q x = i → ∀ y ∈ P.Bq q, P.cellIdx q y = i →
        P.tbar q s x = P.tbar q s y) (P.cellIdx q w₁) →
      P.nuB q s w₁ ≤ (1 + δ) * P.nuB q s w₂ := by
    intro w₁ hw₁ w₂ hw₂ hc hg
    exact hcont q s hs w₁ hw₁ w₂ hw₂ hc (hg w₁ hw₁ rfl w₂ hw₂ hc.symm)
  have key := cell_sum_le (P.Bq q) (P.cellIdx q)
    (fun w' : ℤ × ℤ => Params.InLam q r w' ∧ Int.gcd w'.1 w'.2 = 1)
    (fun w' : ℤ × ℤ => Int.gcd w'.1 w'.2 = 1)
    (fun i : ℤ × ℤ => ∀ x ∈ P.Bq q, P.cellIdx q x = i → ∀ y ∈ P.Bq q, P.cellIdx q y = i →
        P.tbar q s x = P.tbar q s y)
    (P.nuB q s) F q δ (fun _ => P.cellErr q) hq0 hδ0 hF0 (fun w' _ => P.nuB_nonneg q s w') hfF
    (fun _ => P.cellErr_nonneg (by linarith)) hcomp
    (fun i _ => hcnt q s hs r hrq hns i)
  -- the error sums
  have hsumerr : ∑ i ∈ (P.Bq q).image (P.cellIdx q), P.cellErr q ≤
      (P.Efun q : ℝ) ^ 2 * exp (-28 * P.llN ^ 2) / q := by
    rw [Finset.sum_const, nsmul_eq_mul]; exact herr q s hs
  have hbadsub : (P.Bq q).filter (fun w' => ¬ (∀ x ∈ P.Bq q, P.cellIdx q x = P.cellIdx q w' →
      ∀ y ∈ P.Bq q, P.cellIdx q y = P.cellIdx q w' → P.tbar q s x = P.tbar q s y)) ⊆
      (P.Bq q).filter fun w : ℤ × ℤ =>
        ∃ w' ∈ P.Bq q, P.cellIdx q w' = P.cellIdx q w ∧ P.tbar q s w' ≠ P.tbar q s w := by
    intro x hx
    obtain ⟨hxB, hxn⟩ := Finset.mem_filter.1 hx
    refine Finset.mem_filter.2 ⟨hxB, ?_⟩
    push_neg at hxn
    obtain ⟨x1, hx1, hc1, x2, hx2, hc2, hne⟩ := hxn
    by_cases h : P.tbar q s x1 = P.tbar q s x
    · exact ⟨x2, hx2, hc2, fun h2 => hne (h.trans h2.symm)⟩
    · exact ⟨x1, hx1, hc1, h⟩
  have hbadc : (((P.Bq q).filter (fun w' => ¬ (∀ x ∈ P.Bq q, P.cellIdx q x = P.cellIdx q w' →
      ∀ y ∈ P.Bq q, P.cellIdx q y = P.cellIdx q w' → P.tbar q s x = P.tbar q s y))).card : ℝ) ≤
      (P.Efun q : ℝ) ^ 2 * exp (-28 * P.llN ^ 2) :=
    le_trans (by exact_mod_cast Finset.card_le_card hbadsub) (hbad q s hs)
  -- numerics
  have hnum := polylog5_exp28_le hL
  have hfin : (1 + δ) * F * ((P.Efun q : ℝ) ^ 2 * δ / q) +
      F / q * ((P.Efun q : ℝ) ^ 2 * δ) ≤ exp (-27 * P.llN ^ 2) / 4 * (SS / q) := by
    have e : (1 + δ) * F * ((P.Efun q : ℝ) ^ 2 * δ / q) + F / q * ((P.Efun q : ℝ) ^ 2 * δ) =
        (2 + δ) * (100 * (log (P.N : ℝ)) ^ 5 * δ) * (SS / q) := by
      rw [hF]; field_simp; ring
    rw [e]
    have h1 : (2 + δ) * (100 * (log (P.N : ℝ)) ^ 5 * δ) ≤ exp (-27 * P.llN ^ 2) / 4 := by
      have h2 : 300 * (log (P.N : ℝ)) ^ 5 * δ ≤ exp (-27 * P.llN ^ 2) / 4 := by
        rw [hδ]; unfold Params.llN; linarith
      have h3 : 0 ≤ (log (P.N : ℝ)) ^ 5 * δ := mul_nonneg hlogN hδ0
      nlinarith
    exact mul_le_mul_of_nonneg_right h1 (div_nonneg hSS0 hq0.le)
  have t1 := mul_le_mul_of_nonneg_left hsumerr (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + δ) hF0)
  have t2 := mul_le_mul_of_nonneg_left hbadc (div_nonneg hF0 hq0.le)
  linarith

/-- **Primitive pairs outside `B*`** (PDF p. 33): `∑_{B_{q₀}, prim} ν ≤
(1 + e^{−27(ln ln N)²}/4) ∑_{B*} ν`, as `prim ∖ B* ⊆ skew ∪ B_bad-a ∪ rounding boundary` has at
most `3 E² e^{−28(ln ln N)²}` points, each with `ν ≤ 100 (ln N)^5 ∑_{B*} ν/E²`. -/
theorem prim_sum_le (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w' ∈ (P.Bq q).filter (fun w' : ℤ × ℤ => Int.gcd w'.1 w'.2 = 1), P.nuB q s w' ≤
      (1 + exp (-27 * P.llN ^ 2) / 4) * ∑ w' ∈ P.Bstar q s, P.nuB q s w' := by
  classical
  have H := ((((nuB_le_max hC).and box_skew_prim_card).and (mu_card_bada_L13 hC)).and
    mu_card_round_sharp).and Params.evLargeN
  refine H.mono fun P hP ⟨⟨⟨⟨hmax, hskew⟩, hbada⟩, hround⟩, hL⟩ => ?_
  intro q s hs
  obtain ⟨hqp, -, -, -, hE0⟩ := localSetting_facts hP hL hs
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hsub : P.Bstar q s ⊆ (P.Bq q).filter (fun w' : ℤ × ℤ => Int.gcd w'.1 w'.2 = 1) := by
    intro w hw
    obtain ⟨hwB, hg, -⟩ := Finset.mem_filter.1 hw
    exact Finset.mem_filter.2 ⟨hwB, hg⟩
  have hsplit := Finset.sum_sdiff hsub (f := P.nuB q s)
  obtain ⟨A1, hA1⟩ : ∃ A1 : Finset (ℤ × ℤ), A1 = (P.Bq q).filter fun w : ℤ × ℤ =>
      Int.gcd w.1 w.2 = 1 ∧ ¬ P.NonSkewed q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2 : Finset (ℤ × ℤ), A2 = (P.Bq q).filter fun w : ℤ × ℤ =>
      ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1 := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ A3 : Finset (ℤ × ℤ), A3 = (P.Bq q).filter fun w : ℤ × ℤ =>
      ¬ ∀ g ∈ P.subBlock s, P.tuned (zrat q g w) P.J = P.tbar q s w := ⟨_, rfl⟩
  have hUsub : (P.Bq q).filter (fun w' : ℤ × ℤ => Int.gcd w'.1 w'.2 = 1) \ P.Bstar q s ⊆
      A1 ∪ A2 ∪ A3 := by
    intro w hw
    obtain ⟨hwP, hwn⟩ := Finset.mem_sdiff.1 hw
    obtain ⟨hwB, hg⟩ := Finset.mem_filter.1 hwP
    by_cases h1 : P.NonSkewed q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val
    · by_cases h2 : ∃ f ∈ P.Sbad, (f : ℤ) ∣ w.1
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
          (by rw [hA2]; exact Finset.mem_filter.2 ⟨hwB, h2⟩))))
      · by_cases h3 : ∀ g ∈ P.subBlock s, P.tuned (zrat q g w) P.J = P.tbar q s w
        · exact absurd (Finset.mem_filter.2 ⟨hwB, hg, fun f hf hd => h2 ⟨f, hf, hd⟩, h1, h3⟩)
            hwn
        · exact Finset.mem_union.2 (Or.inr (by rw [hA3]; exact Finset.mem_filter.2 ⟨hwB, h3⟩))
    · exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
        (by rw [hA1]; exact Finset.mem_filter.2 ⟨hwB, hg, h1⟩))))
  have hUcard : ((A1 ∪ A2 ∪ A3).card : ℝ) ≤
      3 * ((P.Efun q : ℝ) ^ 2 * exp (-28 * P.llN ^ 2)) := by
    have c1 := (Nat.cast_le (α := ℝ)).2 (Finset.card_union_le (A1 ∪ A2) A3)
    have c2 := (Nat.cast_le (α := ℝ)).2 (Finset.card_union_le A1 A2)
    push_cast at c1 c2
    have hs1 := hskew q s hs
    have hs2 := hbada q s hs
    have hs3 := hround q s hs
    rw [← hA1] at hs1
    rw [← hA2] at hs2
    rw [← hA3] at hs3
    have hL91 : L13 P.N (-9.1) ≤ exp (-28 * P.llN ^ 2) := by
      unfold L13
      refine exp_le_exp.2 ?_
      have hlam2 : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
      have ht105 : (105 : ℝ) ≤ P.llN := hL.loglog
      have ht : P.llN ^ 2 ≤ (P.llN + 1) ^ 2 := by nlinarith [ht105]
      linarith [sq_nonneg P.llN]
    have hs2' := hs2.trans (mul_le_mul_of_nonneg_right hL91 (sq_nonneg (P.Efun q : ℝ)))
    have e : exp (-28 * P.llN ^ 2) * (P.Efun q : ℝ) ^ 2 =
        (P.Efun q : ℝ) ^ 2 * exp (-28 * P.llN ^ 2) := mul_comm _ _
    linarith
  set SS := ∑ w' ∈ P.Bstar q s, P.nuB q s w' with hSS
  set F := 100 * (log (P.N : ℝ)) ^ 5 * SS / (P.Efun q : ℝ) ^ 2 with hF
  have hfF : ∀ w ∈ (P.Bq q).filter (fun w' : ℤ × ℤ => Int.gcd w'.1 w'.2 = 1) \ P.Bstar q s,
      P.nuB q s w ≤ F := fun w hw =>
    nuB_le_F hEpos (hmax q s hs w (Finset.mem_filter.1 (Finset.mem_sdiff.1 hw).1).1)
  have hsum1 : ∑ w ∈ (P.Bq q).filter (fun w' : ℤ × ℤ => Int.gcd w'.1 w'.2 = 1) \ P.Bstar q s,
      P.nuB q s w ≤ (((P.Bq q).filter (fun w' : ℤ × ℤ => Int.gcd w'.1 w'.2 = 1) \
        P.Bstar q s).card : ℝ) * F := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hfF
  have hcardU : (((P.Bq q).filter (fun w' : ℤ × ℤ => Int.gcd w'.1 w'.2 = 1) \
      P.Bstar q s).card : ℝ) ≤ (A1 ∪ A2 ∪ A3).card := by exact_mod_cast Finset.card_le_card hUsub
  have hSS0 : 0 ≤ SS := Finset.sum_nonneg fun w _ => P.nuB_nonneg q s w
  have hlogN : 0 ≤ (log (P.N : ℝ)) ^ 5 := pow_nonneg (by linarith [hL.logN]) 5
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hnum := polylog5_exp28_le hL
  have hfin : 3 * ((P.Efun q : ℝ) ^ 2 * exp (-28 * P.llN ^ 2)) * F ≤
      exp (-27 * P.llN ^ 2) / 4 * SS := by
    have e : 3 * ((P.Efun q : ℝ) ^ 2 * exp (-28 * P.llN ^ 2)) * F =
        300 * (log (P.N : ℝ)) ^ 5 * exp (-28 * P.llN ^ 2) * SS := by
      rw [hF]; field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hnum hSS0
    unfold Params.llN
    nlinarith [this]
  have h4 := mul_le_mul_of_nonneg_right (hcardU.trans hUcard) hF0
  rw [← hsplit]
  linarith

end IntegerFactorization
