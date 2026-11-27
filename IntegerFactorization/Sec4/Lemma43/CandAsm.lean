import IntegerFactorization.Sec4.Lemma43.Bins
import IntegerFactorization.Sec4.Lemma43.CandSpec

/-!
# Lemma 4.3: elementary facts about the candidate pairs `candSet`

The tuned pair at every point of the sub-block is `TunedGood` (rational case), so the candidate
pairs are admissible, `u₀ ≤ u_cap`, and lie on the grid `{10..u_cap} × {y_{J,ℓ}}`; this bounds
their number by `20 (ln N)³`.  For `g` valid with `(a, b) ∈ R_{q₀}(g)` one has
`1 ≤ 4u_cap ∑_{c ∈ C_{a,b}} ρ^{c}_{a,b}(g)` (PDF p. 34, the paper's "`≤ 16` candidate pairs").
-/

namespace IntegerFactorization

open Real
open Classical

/-- Final algebra of `bins_off_round`. -/
theorem off_alg {L E2 q M μ I ν0 ε ℓ13 u R : ℝ}
    (hL : 10000 ≤ L) (hE2 : 0 < E2) (hq : 0 < q) (hM : 0 < M) (hI : 0 ≤ I)
    (hν0 : 0 ≤ ν0) (hε : 0 < ε) (hℓ0 : 0 ≤ ℓ13) (hu : u ≤ 5 * L) (hu0 : 0 ≤ u)
    (hR : R ≤ E2 * ε) (hAν : ν0 * E2 ≤ 200 * L ^ 5 * q * μ) (hℓν : ℓ13 ≤ ν0)
    (hpoly : 25600000000000 * L ^ 23 * ε ≤ 1) :
    2 * (R * (E2 / (q * M)) * ((4 * u) ^ 2 * (20 * L ^ 3) ^ 2 *
      (L ^ 4 * (3 * ℓ13) * I * (30 * L ^ 5 * ν0 / q) +
        L ^ 8 * I * (30 * L ^ 5 * ν0 * (30 * L ^ 5 * ν0) / q)))) ≤ L ^ 13 / M / 2 * μ ^ 2 * I := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set r := E2 / q with hr
  have hr0 : 0 < r := div_pos hE2 hq
  have hE2r : E2 = r * q := by rw [hr]; field_simp
  set b := ν0 * r with hb
  have hb0 : 0 ≤ b := mul_nonneg hν0 hr0.le
  have hbμ : b ≤ 200 * L ^ 5 * μ := by
    rw [hb, hr, ← mul_div_assoc, div_le_iff₀ hq]
    nlinarith
  set c := (4 * u) ^ 2 * (20 * L ^ 3) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hcle : c ≤ 160000 * L ^ 8 := by
    have h1 : (4 * u) ^ 2 ≤ (20 * L) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : c ≤ (20 * L) ^ 2 * (20 * L ^ 3) ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have e : (20 * L) ^ 2 * (20 * L ^ 3) ^ 2 = 160000 * L ^ 8 := by ring
    linarith
  set T := 3 * L ^ 4 * ℓ13 * (30 * L ^ 5 * ν0) +
    L ^ 8 * (30 * L ^ 5 * ν0 * (30 * L ^ 5 * ν0)) with hT
  have hT0 : 0 ≤ T := by positivity
  have hTle : T ≤ 990 * L ^ 18 * ν0 ^ 2 := by
    have h1 : ℓ13 * ν0 ≤ ν0 * ν0 := mul_le_mul_of_nonneg_right hℓν hν0
    have h2 : L ^ 9 ≤ L ^ 18 := pow_le_pow_right₀ hL1 (by norm_num)
    have e : T = 90 * L ^ 9 * (ℓ13 * ν0) + 900 * L ^ 18 * (ν0 * ν0) := by rw [hT]; ring
    rw [e]
    have h3 : 90 * L ^ 9 * (ℓ13 * ν0) ≤ 90 * L ^ 18 * (ν0 * ν0) := by
      calc 90 * L ^ 9 * (ℓ13 * ν0) ≤ 90 * L ^ 9 * (ν0 * ν0) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 90 * L ^ 18 * (ν0 * ν0) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity)
    nlinarith [sq_nonneg ν0]
  have e1 : (L ^ 4 * (3 * ℓ13) * I * (30 * L ^ 5 * ν0 / q) +
        L ^ 8 * I * (30 * L ^ 5 * ν0 * (30 * L ^ 5 * ν0) / q)) = I * T / q := by
    rw [hT]; field_simp
  rw [e1]
  have e2 : 2 * (R * (E2 / (q * M)) * (c * (I * T / q))) =
      2 * (R * E2 / (q * q)) * (c * I * T) / M := by
    field_simp
  rw [e2]
  have hs2 : R * E2 / (q * q) ≤ ε * r ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : R * E2 ≤ E2 * ε * E2 := mul_le_mul_of_nonneg_right hR hE2.le
    have e : ε * r ^ 2 * (q * q) = ε * E2 ^ 2 := by rw [hE2r]; ring
    rw [e]; nlinarith
  have hr2T : r ^ 2 * T ≤ 990 * L ^ 18 * b ^ 2 := by
    have := mul_le_mul_of_nonneg_left hTle (sq_nonneg r)
    have e : r ^ 2 * (990 * L ^ 18 * ν0 ^ 2) = 990 * L ^ 18 * b ^ 2 := by rw [hb]; ring
    linarith
  have hb2 : b ^ 2 ≤ 40000 * L ^ 10 * μ ^ 2 := by
    have := pow_le_pow_left₀ hb0 hbμ 2
    have e : (200 * L ^ 5 * μ) ^ 2 = 40000 * L ^ 10 * μ ^ 2 := by ring
    linarith
  have hfin : 2 * (R * E2 / (q * q)) * (c * I * T) ≤
      2 * (ε * r ^ 2) * (c * I * T) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have h3 : 2 * (ε * r ^ 2) * (c * I * T) = 2 * ε * c * I * (r ^ 2 * T) := by ring
  have h4 : 2 * ε * c * I * (r ^ 2 * T) ≤
      2 * ε * (160000 * L ^ 8) * I * (990 * L ^ 18 * (40000 * L ^ 10 * μ ^ 2)) := by
    have h5 : r ^ 2 * T ≤ 990 * L ^ 18 * (40000 * L ^ 10 * μ ^ 2) :=
      hr2T.trans (mul_le_mul_of_nonneg_left hb2 (by positivity))
    have h6 : 0 ≤ r ^ 2 * T := by positivity
    calc 2 * ε * c * I * (r ^ 2 * T) ≤
          2 * ε * c * I * (990 * L ^ 18 * (40000 * L ^ 10 * μ ^ 2)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ _ := by
          have h7 : 2 * ε * c * I ≤ 2 * ε * (160000 * L ^ 8) * I := by
            have := mul_le_mul_of_nonneg_left hcle (show (0 : ℝ) ≤ 2 * ε by positivity)
            exact mul_le_mul_of_nonneg_right this hI
          exact mul_le_mul_of_nonneg_right h7 (by positivity)
  have h7 : 2 * ε * (160000 * L ^ 8) * I * (990 * L ^ 18 * (40000 * L ^ 10 * μ ^ 2)) =
      (12672000000000 * L ^ 23 * ε) * (L ^ 13 * μ ^ 2 * I) := by ring
  have h8 : (12672000000000 * L ^ 23 * ε) ≤ 1 / 2 := by linarith
  have h9 : (12672000000000 * L ^ 23 * ε) * (L ^ 13 * μ ^ 2 * I) ≤
      1 / 2 * (L ^ 13 * μ ^ 2 * I) :=
    mul_le_mul_of_nonneg_right h8 (by positivity)
  calc 2 * (R * E2 / (q * q)) * (c * I * T) / M ≤ 2 * (ε * r ^ 2) * (c * I * T) / M :=
        div_le_div_of_nonneg_right hfin hM.le
    _ = 2 * ε * c * I * (r ^ 2 * T) / M := by rw [h3]
    _ ≤ (1 / 2 * (L ^ 13 * μ ^ 2 * I)) / M := by
        apply div_le_div_of_nonneg_right _ hM.le
        linarith
    _ = L ^ 13 / M / 2 * μ ^ 2 * I := by field_simp
namespace Params

variable {P : Params}

/-- `TunedGood` for the rational case at every point `g` of the sub-block, for `(a,b) ∈ B_q`. -/
theorem tunedGood_subBlock (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {g : ℕ × ℕ}
    (hg : g ∈ P.subBlock s) : P.TunedGood (zrat q g w) P.J 0.16 := by
  obtain ⟨-, hadm, -, -⟩ := hs
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, hqp⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  obtain ⟨hg0m, hg1m⟩ := Finset.mem_product.1 hg
  obtain ⟨hg0, hg0'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg0m).1
  obtain ⟨hg1, hg1'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg1m).1
  exact Params.rat_case hP hL hqtop hq2 hw hg0 hg0' hg1 hg1'

/-- Bounds on a candidate pair `c = (u, y)`: `2^100 ≤ y ≤ Q₀`, `10 ≤ u ≤ u_cap`, and it is the
tuned pair of a `TunedGood` point of the sub-block. -/
theorem candSet_facts (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {c : ℕ × ℕ}
    (hc : c ∈ P.candSet q s w) :
    2 ^ 100 ≤ c.2 ∧ 10 ≤ c.1 ∧ c.1 ≤ P.ucap ∧ c.2 ≤ P.Q0 ∧
      ∃ g ∈ P.subBlock s, P.tuned (zrat q g w) P.J = c ∧
        P.TunedGood (zrat q g w) P.J 0.16 := by
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hc
  have hT := tunedGood_subBlock hP hL hs hw hg
  have hb := hT.bounds hP hL
  obtain ⟨hu1, hu2, -, -, -, hy4, -⟩ := hT
  exact ⟨hb.1, hb.2, hu2, hy4, g, hg, rfl, tunedGood_subBlock hP hL hs hw hg⟩


/-- Every candidate pair is on the grid `{10, …, u_cap} × {y_{J,ℓ} : ℓ ≤ L_grid}`. -/
theorem candSet_subset_grid (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) :
    P.candSet q s w ⊆ Finset.Icc 10 P.ucap ×ˢ
      (Finset.range (P.Lgrid + 1)).image (P.ygrid P.J) := by
  intro c hc
  obtain ⟨hy, hu, hule, hyQ, g, hg, hcg, -⟩ := candSet_facts hP hL hs hw hc
  have hpos : 0 < (P.tuned (zrat q g w) P.J).2 := by
    rw [hcg]; exact lt_of_lt_of_le (by positivity) hy
  obtain ⟨ℓ, hℓ, -, -, hyg⟩ := Params.tuned_spec hpos
  rw [hcg] at hyg
  exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hu, hule⟩,
    Finset.mem_image.2 ⟨ℓ, Finset.mem_range.2 (by omega), hyg.symm⟩⟩

/-- At most `20 (ln N)³` candidate pairs. -/
theorem candSet_card_le (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) :
    ((P.candSet q s w).card : ℝ) ≤ 20 * (log (P.N : ℝ)) ^ 3 := by
  have h1 := Finset.card_le_card (candSet_subset_grid hP hL hs hw)
  rw [Finset.card_product, Nat.card_Icc] at h1
  have h2 := Finset.card_image_le (s := Finset.range (P.Lgrid + 1)) (f := P.ygrid P.J)
  rw [Finset.card_range] at h2
  have h3 : (P.candSet q s w).card ≤ P.ucap * (P.Lgrid + 1) :=
    h1.trans (Nat.mul_le_mul (by omega) h2)
  have hu := Params.ucap_le_log hP hL
  have hgrid := Params.grid_size hP hL
  have hJ4 : (4 : ℝ) ≤ P.J := by exact_mod_cast Params.four_le_J hP hL
  have hlogN := hL.logN
  have hll : log (log (P.N : ℝ)) ≤ log (P.N : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show 0 < log (P.N : ℝ) by linarith)
    linarith
  have hL0 : (0 : ℝ) ≤ P.Lgrid + 1 := by positivity
  have h4 : (P.Lgrid : ℝ) + 1 ≤ 4 * log (P.N : ℝ) * log (log (P.N : ℝ)) := by
    have : 3 * ((P.Lgrid : ℝ) + 1) ≤ ((P.J : ℝ) - 1) * ((P.Lgrid : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hL0
    nlinarith
  have h5 : ((P.candSet q s w).card : ℝ) ≤ (P.ucap : ℝ) * ((P.Lgrid : ℝ) + 1) := by
    exact_mod_cast h3
  have hl0 : (0 : ℝ) ≤ log (P.N : ℝ) := by linarith
  have hu0 : (0 : ℝ) ≤ P.ucap := Nat.cast_nonneg _
  have h6 : (P.ucap : ℝ) * ((P.Lgrid : ℝ) + 1) ≤
      (5 * log (P.N : ℝ)) * (4 * log (P.N : ℝ) * log (log (P.N : ℝ))) :=
    mul_le_mul hu h4 hL0 (by positivity)
  have h7 : log (P.N : ℝ) * log (P.N : ℝ) * log (log (P.N : ℝ)) ≤
      log (P.N : ℝ) * log (P.N : ℝ) * log (P.N : ℝ) :=
    mul_le_mul_of_nonneg_left hll (by positivity)
  nlinarith

open Classical in
/-- **The paper's "`≤ 16` candidate pairs"** (PDF p. 34): for `(a,b) ∈ B_q` and `g ∈ I` valid with
`(a,b) ∈ R_{q₀}(g)`, `1 ≤ 4u_cap ∑_{c ∈ C_{a,b}} ρ^{c}_{a,b}(g)` (Lemma 3.5(1): `w̃ ∈ {1/(4u₀), 1}`
on a squarefree argument, `u₀ ≤ u_cap`; the tuned pair of `z_{a,b}(g)` is in `C_{a,b}`). -/
theorem one_le_cand (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {g : ℕ × ℕ}
    (hg : g ∈ P.subBlock s) (hv : ¬ P.Eskew q g) (hR : w ∈ P.Rq0 g.1 g.2 q) :
    1 ≤ 4 * (P.ucap : ℝ) * ∑ c ∈ P.candSet q s w, Rc q w c g := by
  have hqp : q.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hs.2.1).1).2
  have hnd : ¬ q ∣ g.1 * g.2 := fun h => hv (Or.inl h)
  have hg2 : ¬ q ∣ g.2 := fun h => hnd (Dvd.dvd.mul_left h _)
  obtain ⟨hlp, hrest⟩ := Finset.mem_filter.1 hR
  have hlam : Params.InLam q (rrat g.1 g.2 q) w :=
    (Finset.mem_filter.1 (Finset.mem_filter.1 hlp).1).2
  have hcr := lam_rrat_dvd hqp hg2 hlam
  have hz := zab_cast hqp.ne_zero hcr
  set c0 := P.tuned (zrat q g w) P.J with hc0
  have hc0mem : c0 ∈ P.candSet q s w := Finset.mem_image.2 ⟨g, hg, rfl⟩
  obtain ⟨hy, hu, hule, -⟩ := candSet_facts hP hL hs hw hc0mem
  have htun : P.tuned ((Params.zab g.1 g.2 q w : ℤ) : ℚ) P.J = c0 := by rw [hz]
  obtain ⟨-, hpos, hsq⟩ := hrest
  simp only [htun] at hpos hsq
  have hz0 : 0 < Params.zab g.1 g.2 q w := by
    by_contra h
    unfold wt at hpos; rw [if_neg h] at hpos; exact lt_irrefl _ hpos
  have e : Params.zab g.1 g.2 q w = ((Params.zab g.1 g.2 q w).toNat : ℤ) :=
    (Int.toNat_of_nonneg hz0.le).symm
  rw [e] at hpos
  have h35 := lemma_3_5_1 c0.2 c0.1 _ hy hu hpos
  rw [← e] at h35 hpos
  have hwt : (1 : ℚ) / (4 * c0.1) ≤ wt c0.2 c0.1 (Params.zab g.1 g.2 q w) := by
    rcases h35.2.2.2.2.2 hsq with h | h
    · exact h.ge
    · rw [h]
      rw [div_le_one (by positivity)]
      have : (10 : ℚ) ≤ c0.1 := by exact_mod_cast hu
      linarith
  have hRc : Rc q w c0 g = (wt c0.2 c0.1 (Params.zab g.1 g.2 q w) : ℝ) := by
    unfold Rc; rw [if_pos hcr]
  have hwtR : (1 : ℝ) / (4 * c0.1) ≤ (wt c0.2 c0.1 (Params.zab g.1 g.2 q w) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hwt
    push_cast at this; exact this
  have hu0 : (0 : ℝ) < c0.1 := by
    have : (10 : ℝ) ≤ c0.1 := by exact_mod_cast hu
    linarith
  have huc : (c0.1 : ℝ) ≤ P.ucap := by exact_mod_cast hule
  have h1 : 1 ≤ 4 * (c0.1 : ℝ) * (wt c0.2 c0.1 (Params.zab g.1 g.2 q w) : ℝ) := by
    rw [div_le_iff₀ (by positivity)] at hwtR
    linarith
  have hsum : Rc q w c0 g ≤ ∑ c ∈ P.candSet q s w, Rc q w c g :=
    Finset.single_le_sum (f := fun c => Rc q w c g) (fun c _ => Rc_nonneg q w c g) hc0mem
  have hwt0 : (0 : ℝ) ≤ Rc q w c0 g := Rc_nonneg q w c0 g
  rw [hRc] at hsum hwt0
  nlinarith

/-- Two points of a sub-block give `z_{a,b}` values within a factor `1/2` of the corner value
`z̄_{a,b}`: `|z_{a,b}(g) − z̄_{a,b}| ≤ z̄_{a,b}/2`. -/
theorem zrat_zbar_close (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {g : ℕ × ℕ}
    (hg : g ∈ P.subBlock s) :
    |((zrat q g w : ℚ) : ℝ) - ((P.zbar q s w : ℚ) : ℝ)| ≤ ((P.zbar q s w : ℚ) : ℝ) / 2 := by
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw
  obtain ⟨-, -, -, hzlow, -, -⟩ := zbar_facts hP hL hs hw
  obtain ⟨hg1, hg2⟩ := Finset.mem_product.1 hg
  have a1 := P.blockStart_le_of_mem hg1
  have a2 := P.blockStart_le_of_mem hg2
  have hnG20 : (20 : ℝ) ≤ P.nG := by
    have h1 := Params.nG_ge (P := P)
    have h2 : (20 : ℝ) ≤ exp (30 * P.llN ^ 2) := by
      have := add_one_le_exp (30 * P.llN ^ 2)
      nlinarith [hL.llN_sq]
    linarith
  set d := (P.G + 1) / P.nG with hd
  have hdn : (d : ℝ) * P.nG ≤ P.G + 1 := by exact_mod_cast Nat.div_mul_le_self _ _
  have hG1 : (1 : ℝ) ≤ P.G := by
    have hqD : q ≤ (P.G + 1) / P.nG := (Params.skew_numerics hP hL
      (Finset.mem_filter.1 hs.2.1).1).2.2
    have : 1 ≤ P.G := by
      have h1 := Nat.div_le_self (P.G + 1) P.nG
      have := hqp.two_le
      omega
    exact_mod_cast this
  have hd20 : 20 * (d : ℝ) ≤ P.G + 1 := by
    have h0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    nlinarith
  have hzr := zrat_real q g w
  have ezb : ((P.zbar q s w : ℚ) : ℝ) =
      ((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q := by
    unfold Params.zbar; rw [zrat_real]
  have hdiff : ((zrat q g w : ℚ) : ℝ) - ((P.zbar q s w : ℚ) : ℝ) =
      ((w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) -
        (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1)) / q := by
    rw [hzr, ezb]; ring
  have hg1r : (P.blockStart s.1 : ℝ) ≤ g.1 ∧ (g.1 : ℝ) ≤ P.blockStart s.1 + d :=
    ⟨by exact_mod_cast a1.1, by exact_mod_cast a1.2⟩
  have hg2r : (P.blockStart s.2 : ℝ) ≤ g.2 ∧ (g.2 : ℝ) ≤ P.blockStart s.2 + d :=
    ⟨by exact_mod_cast a2.1, by exact_mod_cast a2.2⟩
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h1 : (w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) ≤ P.Efun q * d :=
    mul_le_mul hb2 (by linarith [hg2r.2]) (by linarith [hg2r.1]) (by linarith)
  have h2 : (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1) ≤ P.Efun q * d :=
    mul_le_mul (by linarith) (by linarith [hg1r.2]) (by linarith [hg1r.1]) (by linarith)
  have h3 : 0 ≤ (w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) :=
    mul_nonneg (by linarith) (by linarith [hg2r.1])
  have h4 : 0 ≤ (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1) :=
    mul_nonneg (by linarith) (by linarith [hg1r.1])
  have h5 : |((zrat q g w : ℚ) : ℝ) - ((P.zbar q s w : ℚ) : ℝ)| ≤ P.Efun q * d / q := by
    rw [hdiff, abs_div, abs_of_pos hq0]
    refine div_le_div_of_nonneg_right ?_ hq0.le
    rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4]
  refine h5.trans ?_
  have h6 : (P.Efun q : ℝ) * d / q ≤ (P.Efun q : ℝ) * P.G / (4 * q) / 2 := by
    rw [div_le_iff₀ hq0]
    have e : (P.Efun q : ℝ) * P.G / (4 * q) / 2 * q = (P.Efun q : ℝ) * P.G / 8 := by
      field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hd20 hEpos.le
    nlinarith
  linarith

/-- A candidate pair is admissible. -/
theorem cand_admissible (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {c : ℕ × ℕ}
    (hc : c ∈ P.candSet q s w) : P.Admissible c.2 c.1 := by
  obtain ⟨-, -, -, -, g, hg, hcg, hT⟩ := candSet_facts hP hL hs hw hc
  have hU0 : 0 ≤ Ups (P.N : ℝ) := by linarith [hL.U]
  have hG96 := Params.TunedGood.mono hT (show (0.16 : ℝ) ≤ 0.96 by norm_num) hU0
  obtain ⟨hu10, hucap, hY1, hY2, hyB, hyQ, h4u, hX, hpow⟩ := hG96
  rw [hcg] at hu10 hucap hyB hyQ h4u hpow
  exact ⟨hyB, hyQ, hu10, hucap, h4u, hpow⟩

/-- The logarithmic window of a candidate pair at `z̄_{a,b}`:
`|4u(ln y − κ₀) − ln z̄_{a,b}| ≤ 2`. -/
theorem cand_window (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {c : ℕ × ℕ}
    (hc : c ∈ P.candSet q s w) :
    |4 * (c.1 : ℝ) * (log (c.2 : ℝ) - κ0) - log ((P.zbar q s w : ℚ) : ℝ)| ≤ 2 := by
  obtain ⟨-, -, -, -, g, hg, hcg, hT⟩ := candSet_facts hP hL hs hw hc
  obtain ⟨-, -, -, -, -, -, -, hlog, -⟩ := hT
  rw [hcg] at hlog
  have hcl := zrat_zbar_close hP hL hs hw hg
  obtain ⟨-, -, -, hzlow, -, -⟩ := zbar_facts hP hL hs hw
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  have hzb0 : (0 : ℝ) < ((P.zbar q s w : ℚ) : ℝ) :=
    lt_of_lt_of_le (div_pos (mul_pos hEpos hG0) (mul_pos (by norm_num) hq0)) hzlow
  obtain ⟨hc1, hc2⟩ := abs_le.1 hcl
  have hX0 : (0 : ℝ) < ((zrat q g w : ℚ) : ℝ) := by linarith
  have hr1 : log ((zrat q g w : ℚ) : ℝ) ≤ log ((P.zbar q s w : ℚ) : ℝ) + 1 := by
    have : ((zrat q g w : ℚ) : ℝ) ≤ 2 * ((P.zbar q s w : ℚ) : ℝ) := by linarith
    have h := Real.log_le_log hX0 this
    rw [Real.log_mul (by norm_num) hzb0.ne'] at h
    have := Real.log_two_lt_d9
    linarith
  have hr2 : log ((P.zbar q s w : ℚ) : ℝ) ≤ log ((zrat q g w : ℚ) : ℝ) + 1 := by
    have : ((P.zbar q s w : ℚ) : ℝ) ≤ 2 * ((zrat q g w : ℚ) : ℝ) := by linarith
    have h := Real.log_le_log hzb0 this
    rw [Real.log_mul (by norm_num) hX0.ne'] at h
    have := Real.log_two_lt_d9
    linarith
  obtain ⟨h1, h2⟩ := abs_le.1 hlog
  rw [abs_le]
  constructor <;> linarith

/-- `B⁴⁰ ≤ z_{a,b}(g) ≤ N` for `g` in the sub-block (as for `zbar_facts`). -/
theorem zrat_B40 (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {g : ℕ × ℕ}
    (hg : g ∈ P.subBlock s) :
    (P.B : ℝ) ^ 40 ≤ ((zrat q g w : ℚ) : ℝ) ∧ ((zrat q g w : ℚ) : ℝ) ≤ P.N := by
  have hT := tunedGood_subBlock hP hL hs hw hg
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hs.2.1).1
  obtain ⟨hg1, hg2⟩ := Finset.mem_product.1 hg
  obtain ⟨hg0, hg0'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg1).1
  obtain ⟨hg1', hg1''⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg2).1
  obtain ⟨hlow, hup, h2, -, -, -⟩ := zrat_facts hP hL hq' hw hg0 hg0' hg1' hg1''
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  have hXpos : (0 : ℝ) < ((zrat q g w : ℚ) : ℝ) :=
    lt_of_lt_of_le (div_pos (mul_pos hEpos hG0) (mul_pos (by norm_num) hq0)) hlow
  have h2G : (2 * (P.G : ℝ) + 1) ≤ P.N := by
    have h := Params.two_G_le hP hL
    have hl := hL.logN
    have : log (2 * (P.G : ℝ) + 1) ≤ log (P.N : ℝ) := by linarith
    exact (Real.log_le_log_iff (by positivity) hL.N_pos).1 this
  have hXN : ((zrat q g w : ℚ) : ℝ) ≤ P.N := by
    refine hup.trans ?_
    rw [div_le_iff₀ hq0]
    have h1 := mul_le_mul_of_nonneg_right hEq.le (show (0 : ℝ) ≤ 2 * P.G by linarith)
    have h2 := mul_le_mul_of_nonneg_left (show 2 * (P.G : ℝ) ≤ P.N by linarith) hq0.le
    linarith only [h1, h2]
  refine ⟨?_, hXN⟩
  obtain ⟨hBl1, -, hB0⟩ := Params.B_log hP hL
  have hl := hL.lam
  have hU := hL.U
  obtain ⟨hu, -, -, -, hyB, -, -, hz, -⟩ := hT
  have hlogB : (100000 : ℝ) ≤ log (P.B : ℝ) := by linarith
  have hys : 0.99 * log (P.B : ℝ) ≤ log (((P.tuned (zrat q g w) P.J).2 : ℕ) : ℝ) := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hB0 _) hyB
    rwa [Real.log_rpow hB0] at this
  have hκ := Params.κ0_bounds.2
  have hu11 : (11 : ℝ) ≤ ((P.tuned (zrat q g w) P.J).1 : ℝ) := by
    have := le_trans (le_max_right _ _) hu
    linarith
  have ht : 0.98 * log (P.B : ℝ) ≤
      log (((P.tuned (zrat q g w) P.J).2 : ℕ) : ℝ) - κ0 := by linarith
  have ht0 : (0 : ℝ) ≤ log (((P.tuned (zrat q g w) P.J).2 : ℕ) : ℝ) - κ0 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hu11 ht0
  have hz' := (abs_le.1 hz).2
  have hlogX : 40 * log (P.B : ℝ) ≤ log ((zrat q g w : ℚ) : ℝ) := by
    linarith
  refine (Real.log_le_log_iff (pow_pos hB0 _) hXpos).1 ?_
  rw [Real.log_pow]
  push_cast
  exact hlogX

/-- **Candidate `ν` versus `B*`**: for a candidate `c` of `(a, b) ∈ B_q` and any `(a', b') ∈ B*`,
`ν_{a,b}(c) ≤ 30 (ln N)⁵ ν_{a',b'}` (the sandwich bound of Lemma 3.5(3), and comparability at
the realising point `g'`: PDF p. 34 "all `ν(z̄_a; y, u)` agree within `(ln N)⁵`"). -/
theorem cand_nu_le (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bq q, ∀ c ∈ P.candSet q s w, ∀ w' ∈ P.Bstar q s,
      P.nuC q s w c ≤ 30 * (log (P.N : ℝ)) ^ 5 * P.nuB q s w' := by
  have H := ((lemma_3_5_3_comparability hC.pnt).and (lemma_3_5_3_sandwich hC.pnt)).and
    Params.evLargeN
  refine H.mono fun P hP ⟨⟨hcomp, hsand⟩, hL⟩ => ?_
  intro q s hs w hw c hc w' hw'
  obtain ⟨hy, hu, hule, hyQ, g, hg, hcg, hT⟩ := candSet_facts hP hL hs hw hc
  have hAdm := cand_admissible hP hL hs hw hc
  have hwin := cand_window hP hL hs hw hc
  have hzb := zbar_facts hP hL hs (Finset.mem_filter.1 hw').1
  obtain ⟨hT', hBX', hXN', hlow', hup', hnd'⟩ := hzb
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hs.2.1).1
  obtain ⟨hg1, hg2⟩ := Finset.mem_product.1 hg
  obtain ⟨hg0, hg0'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg1).1
  obtain ⟨hg1', hg1''⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg2).1
  obtain ⟨hlow, hup, -⟩ := Params.lnh_zrat hP hL hq' hw hg0 hg0' hg1' hg1''
  have hnd := Params.zrat_numden hP hL hq' hw hg0 hg0' hg1' hg1''
  obtain ⟨hBX, hXN⟩ := zrat_B40 hP hL hs hw hg
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  have hXpos : (0 : ℝ) < (P.Efun q : ℝ) * P.G / (4 * q) :=
    div_pos (mul_pos hEpos hG0) (mul_pos (by norm_num) hq0)
  have hXp : (0 : ℝ) < ((zrat q g w : ℚ) : ℝ) := lt_of_lt_of_le hXpos hlow
  have hXp' : (0 : ℝ) < ((P.zbar q s w' : ℚ) : ℝ) := lt_of_lt_of_le hXpos hlow'
  have e8 : 2 * (P.Efun q : ℝ) * P.G / q = 8 * ((P.Efun q : ℝ) * P.G / (4 * q)) := by ring
  have h8 : ((zrat q g w : ℚ) : ℝ) ≤ 8 * ((P.zbar q s w' : ℚ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlow' (show (0 : ℝ) ≤ 8 by norm_num)
    rw [e8] at hup; linarith
  have h8' : ((P.zbar q s w' : ℚ) : ℝ) ≤ 8 * ((zrat q g w : ℚ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlow (show (0 : ℝ) ≤ 8 by norm_num)
    rw [e8] at hup'; linarith
  have hl8 : log (8 : ℝ) ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num); linarith
  have hU := hL.U
  have hlog : |log ((zrat q g w : ℚ) : ℝ) - log ((P.zbar q s w' : ℚ) : ℝ)| ≤ Ups (P.N : ℝ) := by
    have a1 := Real.log_le_log hXp h8
    have a2 := Real.log_le_log hXp' h8'
    rw [Real.log_mul (show (8 : ℝ) ≠ 0 by norm_num) hXp'.ne'] at a1
    rw [Real.log_mul (show (8 : ℝ) ≠ 0 by norm_num) hXp.ne'] at a2
    rw [abs_le]; constructor <;> linarith
  have hJ := Params.four_le_J hP hL
  have hc1 := hcomp P.J (P.zbar q s w') (zrat q g w) 0.16 0.16 (by omega) le_rfl (by norm_num)
    (by norm_num) hT' hT hBX' hXN' hBX hXN hlog hnd' hnd
  rw [hcg] at hc1
  -- sandwich at `z̄_{a,b}` and at `z(g)`
  have hX0 : (0 : ℝ) < ((P.zbar q s w : ℚ) : ℝ) := by
    obtain ⟨-, -, -, hzl, -, -⟩ := zbar_facts hP hL hs hw
    exact lt_of_lt_of_le hXpos hzl
  obtain ⟨-, -, -, -, -, -, -, hlg, -⟩ := hT
  rw [hcg] at hlg
  have hs1 := (hsand c.2 c.1 hAdm _ hX0 hwin).2
  have hs2 := (hsand c.2 c.1 hAdm _ hXp (by
    obtain ⟨a, b⟩ := abs_le.1 hlg
    rw [abs_le]; constructor <;> linarith)).1
  have hν : P.nuC q s w c ≤ 30 * nu ((zrat q g w : ℚ) : ℝ) c.2 c.1 := by
    unfold Params.nuC
    have hu0 : (0 : ℝ) < c.1 := by
      have : (10 : ℝ) ≤ c.1 := by exact_mod_cast hu
      linarith
    have e : 3 / Real.sqrt (c.1 : ℝ) * ZP c.2 ^ (4 * c.1 - 1) / ((4 * c.1).factorial : ℝ) =
        30 * (1 / (10 * Real.sqrt (c.1 : ℝ)) * ZP c.2 ^ (4 * c.1 - 1) /
          ((4 * c.1).factorial : ℝ)) := by
      field_simp; ring
    linarith
  have hlogN : 0 ≤ log (P.N : ℝ) := by linarith [hL.logN]
  have hnb : P.nuB q s w' = nu ((P.zbar q s w' : ℚ) : ℝ) (P.tbar q s w').2 (P.tbar q s w').1 :=
    rfl
  have hfin : nu ((zrat q g w : ℚ) : ℝ) c.2 c.1 ≤ (log (P.N : ℝ)) ^ 5 * P.nuB q s w' := by
    rw [hnb]
    exact hc1
  have := mul_le_mul_of_nonneg_left hfin (show (0 : ℝ) ≤ 30 by norm_num)
  nlinarith

end Params

/-- `(ln N)^k = exp (k ln ln N)`. -/
theorem logN_pow_eq {N : ℕ} (hL : LargeN N) (k : ℕ) :
    (log (N : ℝ)) ^ k = exp ((k : ℝ) * log (log (N : ℝ))) := by
  have hlogN : 0 < log (N : ℝ) := by linarith [hL.logN]
  rw [Real.exp_nat_mul, Real.exp_log hlogN]

/-- Polylogarithms are killed by `e^{-28 (ln ln N)²}`: `c (ln N)^k e^{-28 t²} ≤ 1` for
`c ≤ e^{100}`, `k ≤ 100`. -/
theorem polylog_mul_exp_le {N : ℕ} (hL : LargeN N) {c : ℝ} (hc : c ≤ exp 100) {k : ℕ}
    (hk : k ≤ 100) : c * (log (N : ℝ)) ^ k * exp (-28 * log (log (N : ℝ)) ^ 2) ≤ 1 := by
  have ht := hL.loglog
  rw [logN_pow_eq hL k]
  set t := log (log (N : ℝ)) with htdef
  have hk' : (k : ℝ) ≤ 100 := by exact_mod_cast hk
  have h1 : c * exp ((k : ℝ) * t) * exp (-28 * t ^ 2) ≤
      exp 100 * exp ((k : ℝ) * t) * exp (-28 * t ^ 2) := by
    have := mul_le_mul_of_nonneg_right hc (exp_pos ((k : ℝ) * t)).le
    exact mul_le_mul_of_nonneg_right this (exp_pos _).le
  refine h1.trans ?_
  rw [← exp_add, ← exp_add]
  have : (100 : ℝ) + k * t + -28 * t ^ 2 ≤ 0 := by nlinarith
  calc _ ≤ exp 0 := exp_le_exp.2 this
    _ = 1 := exp_zero

namespace Params

variable {P : Params}

open Classical in
/-- **Diagonal, rounding-boundary part** (proof via the candidate pairs; see `one_le_cand`). -/
theorem bins_diag_round' (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w ∈ P.Rd q s, (P.cntR q s w : ℝ) ≤
      (log (P.N : ℝ)) ^ 8 / 2 * P.μrat q s * (P.subBlock s).card := by
  have H := (((((cand_rho_total hC).and (Params.cand_nu_le hC)).and (nuB_le_avg hC)).and
    (mu_step_card hC)).and mu_card_round_sharp).and Params.evLargeN
  refine H.mono fun P hP hH => ?_
  obtain ⟨⟨⟨⟨⟨htot, hnu⟩, havg⟩, hcard⟩, hrd⟩, hL⟩ := hH
  intro q s hs
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hE2 : (0 : ℝ) < (P.Efun q : ℝ) ^ 2 := by positivity
  have hμ0 := Params.μrat_nonneg hP hL hs
  have hlogN := hL.logN
  have hL4 : (10000 : ℝ) ≤ log (P.N : ℝ) := le_trans (by norm_num) hlogN
  have hu := Params.ucap_le_log hP hL
  have hu0 : (0 : ℝ) ≤ P.ucap := Nat.cast_nonneg _
  have hpoly : 4800000 * (log (P.N : ℝ)) ^ 10 * exp (-28 * P.llN ^ 2) ≤ 1 :=
    polylog_mul_exp_le hL (c := 4800000) (by
      have h : (11 : ℝ) ≤ exp 10 := by linarith [add_one_le_exp (10 : ℝ)]
      calc (4800000 : ℝ) ≤ 11 ^ 10 := by norm_num
        _ ≤ (exp 10) ^ 10 := pow_le_pow_left₀ (by norm_num) h 10
        _ = exp 100 := by rw [← Real.exp_nat_mul]; norm_num) (k := 10) (by norm_num)
  have hexp0 := exp_pos (-28 * P.llN ^ 2)
  set L := log (P.N : ℝ) with hLdef
  set μ := P.μrat q s with hμdef
  set I : ℝ := ((P.subBlock s).card : ℝ) with hIdef
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg _
  have hL0 : 0 < L := by linarith
  -- a point of `B*`
  have hBpos : 0 < (P.Bstar q s).card := by
    have := hcard q s hs
    have h2 : (0 : ℝ) < ((P.Bstar q s).card : ℝ) := lt_of_lt_of_le (by positivity) this
    exact_mod_cast h2
  obtain ⟨w0, hw0⟩ := Finset.card_pos.1 hBpos
  have hν0 := havg q s hs w0 hw0
  have hν00 := P.nuB_nonneg q s w0
  set ν0 := P.nuB q s w0 with hν0def
  have hX : ν0 / q ≤ 200 * L ^ 5 * μ / (P.Efun q : ℝ) ^ 2 := by
    rw [div_le_iff₀ hq0, div_mul_eq_mul_div, le_div_iff₀ hE2]
    nlinarith
  have key : ∀ w ∈ P.Rd q s,
      (P.cntR q s w : ℝ) ≤ 2400000 * L ^ 18 * I * μ / (P.Efun q : ℝ) ^ 2 := by
    intro w hw
    have hw' := Finset.mem_filter.1 hw
    have hwB : w ∈ P.Bq q := hw'.1
    have hnb : ∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w.1 := fun f hf hd => hw'.2.2 ⟨f, hf, hd⟩
    have hpos : 0 ≤ 2400000 * L ^ 18 * I * μ / (P.Efun q : ℝ) ^ 2 := by positivity
    by_cases hg1 : Int.gcd w.1 w.2 = 1
    · have hS1 : (P.cntR q s w : ℝ) ≤
          4 * (P.ucap : ℝ) * ∑ c ∈ P.candSet q s w, ∑ g ∈ P.subBlock s, Rc q w c g := by
        unfold cntR
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun g hg => ?_
        split_ifs with h
        · rw [Nat.cast_one]
          exact one_le_cand hP hL hs hwB hg h.1.2 h.2
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => Rc_nonneg q w c g)
      have hS2 : ∑ c ∈ P.candSet q s w, ∑ g ∈ P.subBlock s, Rc q w c g ≤
          (20 * L ^ 3) * (L ^ 4 * I * (30 * L ^ 5 * (ν0 / q))) := by
        have hb : ∀ c ∈ P.candSet q s w, ∑ g ∈ P.subBlock s, Rc q w c g ≤
            L ^ 4 * I * (30 * L ^ 5 * (ν0 / q)) := by
          intro c hc
          refine (htot q s hs w hwB hg1 hnb c hc).trans ?_
          have := hnu q s hs w hwB c hc w0 hw0
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right this hq0.le
        refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (candSet_card_le hP hL hs hwB) (by positivity)
      calc (P.cntR q s w : ℝ)
          ≤ 4 * (P.ucap : ℝ) * ((20 * L ^ 3) * (L ^ 4 * I * (30 * L ^ 5 * (ν0 / q)))) :=
            hS1.trans (mul_le_mul_of_nonneg_left hS2 (by positivity))
        _ ≤ 4 * (5 * L) * ((20 * L ^ 3) * (L ^ 4 * I *
            (30 * L ^ 5 * (200 * L ^ 5 * μ / (P.Efun q : ℝ) ^ 2)))) := by gcongr
        _ = 2400000 * L ^ 18 * I * μ / (P.Efun q : ℝ) ^ 2 := by ring
    · have : P.cntR q s w = 0 := by
        unfold cntR
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro g _ ⟨_, hR⟩
        exact hg1 (Finset.mem_filter.1 (Finset.mem_filter.1 hR).1).2
      rw [this]; simpa using hpos
  have hRd : ((P.Rd q s).card : ℝ) ≤ (P.Efun q : ℝ) ^ 2 * exp (-28 * P.llN ^ 2) := by
    refine le_trans ?_ (hrd q s hs)
    have hsub : P.Rd q s ⊆ (P.Bq q).filter fun w : ℤ × ℤ =>
        ¬ ∀ g ∈ P.subBlock s, P.tuned (zrat q g w) P.J = P.tbar q s w := by
      intro w hw
      have h := Finset.mem_filter.1 hw
      exact Finset.mem_filter.2 ⟨h.1, h.2.1⟩
    exact_mod_cast Finset.card_le_card hsub
  calc ∑ w ∈ P.Rd q s, (P.cntR q s w : ℝ)
      ≤ ∑ w ∈ P.Rd q s, 2400000 * L ^ 18 * I * μ / (P.Efun q : ℝ) ^ 2 :=
        Finset.sum_le_sum key
    _ = ((P.Rd q s).card : ℝ) * (2400000 * L ^ 18 * I * μ / (P.Efun q : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((P.Efun q : ℝ) ^ 2 * exp (-28 * P.llN ^ 2)) *
          (2400000 * L ^ 18 * I * μ / (P.Efun q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hRd (by positivity)
    _ = (2400000 * L ^ 18 * exp (-28 * P.llN ^ 2)) * (I * μ) := by field_simp
    _ ≤ (L ^ 8 / 2) * (I * μ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 := mul_le_mul_of_nonneg_left hpoly (show (0 : ℝ) ≤ L ^ 8 / 2 by positivity)
        have e : L ^ 8 / 2 * (4800000 * L ^ 10 * exp (-28 * P.llN ^ 2)) =
            2400000 * L ^ 18 * exp (-28 * P.llN ^ 2) := by ring
        linarith
    _ = L ^ 8 / 2 * μ * I := by ring

/-- `ρ^{c}_{a,b} ≤ 1` for a candidate pair. -/
theorem Rc_le_one (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {c : ℕ × ℕ}
    (hc : c ∈ P.candSet q s w) (g : ℕ × ℕ) : Rc q w c g ≤ 1 := by
  obtain ⟨hy, hu, -⟩ := candSet_facts hP hL hs hw hc
  unfold Rc
  split_ifs
  · exact ((Rat.cast_le (K := ℝ)).2 (wt_le_one hy hu _)).trans_eq Rat.cast_one
  · exact zero_le_one

open Classical in
/-- **Pair count by candidates**: for distinct `(a,b), (a',b')` of `B_q` on one lattice,
`cnt₂ ≤ (4u_cap)² (20 (ln N)³)² [ (ln N)⁴ 3L_N(1/3,−0.19) |I| Y/q + (ln N)⁸ |I| Y²/q ]` whenever
every candidate `ν` is `≤ Y` (boundary strip: `ρ₂ ≤ 1` and `cand_bdry`; interior:
`cand_pair_interior`). -/
theorem cnt2_round_le (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s)
    (hbd : ∀ w ∈ P.Bq q, Int.gcd w.1 w.2 = 1 → (∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w.1) →
      ∀ c ∈ P.candSet q s w, ∑ g ∈ P.Ibdry q s, Rc q w c g ≤
        (log (P.N : ℝ)) ^ 4 * (3 * L13 P.N (-0.19)) * (P.subBlock s).card *
          (P.nuC q s w c / q))
    (hpair : ∀ w ∈ P.Bq q, ∀ w' ∈ P.Bq q, Int.gcd w.1 w.2 = 1 → Int.gcd w'.1 w'.2 = 1 →
      (∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w.1) → (∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w'.1) →
      w' ≠ w → (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 →
      ∀ c₁ ∈ P.candSet q s w, ∀ c₂ ∈ P.candSet q s w',
        ∑ g ∈ P.subBlock s, Rc q w' c₂ g ≤
          (log (P.N : ℝ)) ^ 4 * (P.subBlock s).card * (P.nuC q s w' c₂ / q) →
        ∑ g ∈ P.subBlock s \ P.Ibdry q s, Rc q w c₁ g * Rc q w' c₂ g ≤
          (log (P.N : ℝ)) ^ 8 * (P.subBlock s).card *
            (P.nuC q s w c₁ * P.nuC q s w' c₂ / q))
    (htot : ∀ w ∈ P.Bq q, Int.gcd w.1 w.2 = 1 → (∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w.1) →
      ∀ c ∈ P.candSet q s w, ∑ g ∈ P.subBlock s, Rc q w c g ≤
        (log (P.N : ℝ)) ^ 4 * (P.subBlock s).card * (P.nuC q s w c / q))
    {w₁ w₂ : ℤ × ℤ} (h₁ : w₁ ∈ P.Bq q) (h₂ : w₂ ∈ P.Bq q)
    (hg₁ : Int.gcd w₁.1 w₁.2 = 1) (hg₂ : Int.gcd w₂.1 w₂.2 = 1)
    (hb₁ : ∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w₁.1) (hb₂ : ∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w₂.1)
    (hne : w₂ ≠ w₁) (hcr : (q : ℤ) ∣ w₁.1 * w₂.2 - w₁.2 * w₂.1) {Y : ℝ} (hY0 : 0 ≤ Y)
    (hY₁ : ∀ c ∈ P.candSet q s w₁, P.nuC q s w₁ c ≤ Y)
    (hY₂ : ∀ c ∈ P.candSet q s w₂, P.nuC q s w₂ c ≤ Y) :
    (P.cnt2 q s w₁ w₂ : ℝ) ≤ (4 * (P.ucap : ℝ)) ^ 2 * (20 * (log (P.N : ℝ)) ^ 3) ^ 2 *
      ((log (P.N : ℝ)) ^ 4 * (3 * L13 P.N (-0.19)) * (P.subBlock s).card * (Y / q) +
        (log (P.N : ℝ)) ^ 8 * (P.subBlock s).card * (Y * Y / q)) := by
  have hqp : q.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hs.2.1).1).2
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  set L := log (P.N : ℝ) with hLdef
  set I : ℝ := ((P.subBlock s).card : ℝ) with hIdef
  set C1 := P.candSet q s w₁ with hC1
  set C2 := P.candSet q s w₂ with hC2
  have hu0 : (0 : ℝ) ≤ P.ucap := Nat.cast_nonneg _
  have hlogN := hL.logN
  have hL0 : 0 ≤ L := by linarith
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg _
  have hL13 : 0 ≤ L13 P.N (-0.19) := by unfold L13; positivity
  -- `cnt₂ ≤ (4u_cap)² ∑∑∑ ρρ`
  have hS1 : (P.cnt2 q s w₁ w₂ : ℝ) ≤ (4 * (P.ucap : ℝ)) ^ 2 *
      ∑ c₁ ∈ C1, ∑ c₂ ∈ C2, ∑ g ∈ P.subBlock s, Rc q w₁ c₁ g * Rc q w₂ c₂ g := by
    unfold cnt2
    rw [Finset.card_filter, Nat.cast_sum]
    have e2 : ∑ c₁ ∈ C1, ∑ c₂ ∈ C2, ∑ g ∈ P.subBlock s, Rc q w₁ c₁ g * Rc q w₂ c₂ g =
        ∑ g ∈ P.subBlock s, (∑ c₁ ∈ C1, Rc q w₁ c₁ g) * ∑ c₂ ∈ C2, Rc q w₂ c₂ g := by
      rw [Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_mul_sum]
    rw [e2, Finset.mul_sum]
    refine Finset.sum_le_sum fun g hg => ?_
    have h0 : 0 ≤ (4 * (P.ucap : ℝ)) ^ 2 *
        ((∑ c₁ ∈ C1, Rc q w₁ c₁ g) * ∑ c₂ ∈ C2, Rc q w₂ c₂ g) :=
      mul_nonneg (by positivity) (mul_nonneg (Finset.sum_nonneg fun c _ => Rc_nonneg q w₁ c g)
        (Finset.sum_nonneg fun c _ => Rc_nonneg q w₂ c g))
    split_ifs with h
    · have a1 := one_le_cand hP hL hs h₁ hg h.1.2 h.2.1
      have a2 := one_le_cand hP hL hs h₂ hg h.1.2 h.2.2
      have := mul_le_mul a1 a2 zero_le_one (by positivity)
      push_cast; nlinarith
    · simpa using h0
  -- bounds for each `(c₁, c₂)`
  have hbound : ∀ c₁ ∈ C1, ∀ c₂ ∈ C2, ∑ g ∈ P.subBlock s, Rc q w₁ c₁ g * Rc q w₂ c₂ g ≤
      L ^ 4 * (3 * L13 P.N (-0.19)) * I * (Y / q) + L ^ 8 * I * (Y * Y / q) := by
    intro c₁ hc₁ c₂ hc₂
    have hν1 := hY₁ c₁ hc₁
    have hν2 := hY₂ c₂ hc₂
    have hν10 := P.nuC_nonneg q s w₁ c₁
    have hν20 := P.nuC_nonneg q s w₂ c₂
    have hsplit : ∑ g ∈ P.subBlock s, Rc q w₁ c₁ g * Rc q w₂ c₂ g =
        ∑ g ∈ P.Ibdry q s, Rc q w₁ c₁ g * Rc q w₂ c₂ g +
          ∑ g ∈ P.subBlock s \ P.Ibdry q s, Rc q w₁ c₁ g * Rc q w₂ c₂ g := by
      rw [add_comm]; exact (Finset.sum_sdiff (P.Ibdry_subset q s)).symm
    have t1 : ∑ g ∈ P.Ibdry q s, Rc q w₁ c₁ g * Rc q w₂ c₂ g ≤
        L ^ 4 * (3 * L13 P.N (-0.19)) * I * (Y / q) := by
      refine le_trans (Finset.sum_le_sum fun g _ => ?_)
        ((hbd w₁ h₁ hg₁ hb₁ c₁ hc₁).trans ?_)
      · have := Rc_le_one hP hL hs h₂ hc₂ g
        have h0 := Rc_nonneg q w₁ c₁ g
        nlinarith
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact div_le_div_of_nonneg_right hν1 hq0.le
    have t2 : ∑ g ∈ P.subBlock s \ P.Ibdry q s, Rc q w₁ c₁ g * Rc q w₂ c₂ g ≤
        L ^ 8 * I * (Y * Y / q) := by
      refine (hpair w₁ h₁ w₂ h₂ hg₁ hg₂ hb₁ hb₂ hne hcr c₁ hc₁ c₂ hc₂
        (htot w₂ h₂ hg₂ hb₂ c₂ hc₂)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div_of_nonneg_right (mul_le_mul hν1 hν2 hν20 hY0) hq0.le
    rw [hsplit]; linarith
  have hcard1 := candSet_card_le hP hL hs h₁
  have hcard2 := candSet_card_le hP hL hs h₂
  have hK0 : 0 ≤ L ^ 4 * (3 * L13 P.N (-0.19)) * I * (Y / q) + L ^ 8 * I * (Y * Y / q) := by
    positivity
  have hS2 : ∑ c₁ ∈ C1, ∑ c₂ ∈ C2, ∑ g ∈ P.subBlock s, Rc q w₁ c₁ g * Rc q w₂ c₂ g ≤
      (20 * L ^ 3) * ((20 * L ^ 3) *
        (L ^ 4 * (3 * L13 P.N (-0.19)) * I * (Y / q) + L ^ 8 * I * (Y * Y / q))) := by
    have hin : ∀ c₁ ∈ C1, ∑ c₂ ∈ C2, ∑ g ∈ P.subBlock s, Rc q w₁ c₁ g * Rc q w₂ c₂ g ≤
        (20 * L ^ 3) *
          (L ^ 4 * (3 * L13 P.N (-0.19)) * I * (Y / q) + L ^ 8 * I * (Y * Y / q)) := by
      intro c₁ hc₁
      refine (Finset.sum_le_card_nsmul _ _ _ fun c₂ hc₂ => hbound c₁ hc₁ c₂ hc₂).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard2 hK0
    refine (Finset.sum_le_card_nsmul _ _ _ hin).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard1 (by positivity)
  calc (P.cnt2 q s w₁ w₂ : ℝ) ≤ (4 * (P.ucap : ℝ)) ^ 2 * _ := hS1
    _ ≤ (4 * (P.ucap : ℝ)) ^ 2 * ((20 * L ^ 3) * ((20 * L ^ 3) *
        (L ^ 4 * (3 * L13 P.N (-0.19)) * I * (Y / q) + L ^ 8 * I * (Y * Y / q)))) :=
      mul_le_mul_of_nonneg_left hS2 (by positivity)
    _ = _ := by ring

/-- If `(a, b)` lies on `Λ_{q, r^{rat}(g)}` for a valid `g` (`q ∤ g₀g₁`, `r^{rat}` non-skewed) then
`a b⁻¹ mod q = r^{rat}(g)` is non-skewed. -/
theorem nonSkewed_of_valid {q : ℕ} (hqp : q.Prime) {g : ℕ × ℕ} (hv : ¬ P.Eskew q g)
    {w : ℤ × ℤ} (hb : ¬ (q : ℤ) ∣ w.2) (hcr : (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1) :
    P.NonSkewed q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val := by
  have := Fact.mk hqp
  have hns : P.NonSkewed q (rrat g.1 g.2 q) := by
    by_contra h; exact hv (Or.inr h)
  have hnd : ¬ q ∣ g.1 * g.2 := fun h => hv (Or.inl h)
  have hg2 : ¬ q ∣ g.2 := fun h => hnd (Dvd.dvd.mul_left h _)
  have hw2 : (w.2 : ZMod q) ≠ 0 := by
    intro h0; exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0)
  have hg2' : (g.2 : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hg2
  have h1 : (w.1 : ZMod q) * g.2 = w.2 * g.1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hcr
    push_cast at this
    linear_combination this
  have e : (w.1 : ZMod q) * (w.2 : ZMod q)⁻¹ = (g.1 : ZMod q) * (g.2 : ZMod q)⁻¹ := by
    field_simp
    linear_combination h1
  rw [e]
  exact hns

open Classical in
/-- **Partners of one point with a common valid fibre**: the points `w₂ ∈ T ⊆ B_q` in the same
slope bin and on the same lattice as `w₁`, with `cnt₂(w₁, w₂) > 0`, number at most
`E²/(q M_bins)` (`lattice_bin_count`: the lattice of `w₁` is `Λ_{q, r^{rat}(g)}`, non-skewed). -/
theorem partner_cnt2_le (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s)
    (hlat : ∀ q rq : ℕ, q.Prime → P.B < q → q ≤ P.Q0 →
      rq < q → P.NonSkewed q rq → ∀ α : ℕ,
        (((P.latBox q rq).filter fun w => P.slopeBin w = α).card : ℝ) ≤
          (P.Efun q : ℝ) ^ 2 / (q * P.Mbins))
    {w₁ : ℤ × ℤ} (h₁ : w₁ ∈ P.Bq q) {T : Finset (ℤ × ℤ)} (hT : T ⊆ P.Bq q) :
    ((T.filter fun w₂ => P.binPair q w₁ w₂ ∧ 0 < P.cnt2 q s w₁ w₂).card : ℝ) ≤
      (P.Efun q : ℝ) ^ 2 / (q * P.Mbins) := by
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hFq := Fact.mk hqp
  obtain ⟨-, -, hw2pos, hw2q⟩ := Bq_coord_lt hP hL hs h₁
  have hqb : ¬ (q : ℤ) ∣ w₁.2 := fun h => absurd (Int.le_of_dvd hw2pos h) (not_le.2 hw2q)
  set S := T.filter fun w₂ => P.binPair q w₁ w₂ ∧ 0 < P.cnt2 q s w₁ w₂ with hSdef
  rcases S.eq_empty_or_nonempty with hSe | ⟨w₂, hw₂⟩
  · rw [hSe, Finset.card_empty, Nat.cast_zero]
    have hM := (Mbins_bounds hP hL).1
    have : (0 : ℝ) < P.Mbins := by linarith
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
    positivity
  · have hc2 : 0 < P.cnt2 q s w₁ w₂ := (Finset.mem_filter.1 hw₂).2.2
    unfold cnt2 at hc2
    obtain ⟨g, hg⟩ := Finset.card_pos.1 hc2
    obtain ⟨hgs, ⟨hgv, hR1, -⟩⟩ := Finset.mem_filter.1 hg
    have hlam := (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hR1).1).1).2
    have hnd : ¬ q ∣ g.1 * g.2 := fun h => hgv.2 (Or.inl h)
    have hg2 : ¬ q ∣ g.2 := fun h => hnd (Dvd.dvd.mul_left h _)
    have hcr := lam_rrat_dvd hqp hg2 hlam
    have hns := nonSkewed_of_valid hqp hgv.2 hqb hcr
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card (t :=
      (P.latBox q ((w₁.1 : ZMod q) * (w₁.2 : ZMod q)⁻¹).val).filter
        fun w' => P.slopeBin w' = P.slopeBin w₁) ?_))
      (hlat q _ hqp hBq hq2 (ZMod.val_lt _) hns (P.slopeBin w₁))
    intro w' hw'
    obtain ⟨hw'T, hbp, -⟩ := Finset.mem_filter.1 hw'
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hT hw'T, inLam_of_cross hqp hqb hbp.2.2⟩,
      hbp.2.1.symm⟩

theorem binPair_symm {q : ℕ} {w₁ w₂ : ℤ × ℤ} : P.binPair q w₁ w₂ → P.binPair q w₂ w₁ := by
  rintro ⟨h1, h2, h3⟩
  refine ⟨h1.symm, h2.symm, ?_⟩
  have e : w₂.1 * w₁.2 - w₂.2 * w₁.1 = -(w₁.1 * w₂.2 - w₁.2 * w₂.1) := by ring
  rw [e]; exact (dvd_neg).2 h3

open Classical in
theorem cnt2_symm (q : ℕ) (s : ℕ × ℕ) (w₁ w₂ : ℤ × ℤ) : P.cnt2 q s w₁ w₂ = P.cnt2 q s w₂ w₁ := by
  unfold cnt2
  congr 1
  apply Finset.filter_congr
  intro g _
  tauto

open Classical in
/-- A pair with `cnt₂ > 0` consists of primitive points. -/
theorem cnt2_pos_gcd {q : ℕ} {s : ℕ × ℕ} {w₁ w₂ : ℤ × ℤ} (h : 0 < P.cnt2 q s w₁ w₂) :
    Int.gcd w₁.1 w₁.2 = 1 ∧ Int.gcd w₂.1 w₂.2 = 1 := by
  unfold cnt2 at h
  obtain ⟨g, hg⟩ := Finset.card_pos.1 h
  obtain ⟨-, ⟨-, hR1, hR2⟩⟩ := Finset.mem_filter.1 hg
  exact ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hR1).1).2,
    (Finset.mem_filter.1 (Finset.mem_filter.1 hR2).1).2⟩

open Classical in
/-- **Off-diagonal, pairs meeting the rounding boundary** (the paper's `≤ 16` candidate pairs). -/
theorem bins_off_round' (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∑ w₁ ∈ P.Bstar q s ∪ P.Rd q s, ∑ w₂ ∈ P.Bstar q s ∪ P.Rd q s,
        (if P.binPair q w₁ w₂ ∧ (w₁ ∈ P.Rd q s ∨ w₂ ∈ P.Rd q s) then
          (P.cnt2 q s w₁ w₂ : ℝ) else 0) ≤
      (log (P.N : ℝ)) ^ 13 / (P.Mbins : ℝ) / 2 * P.μrat q s ^ 2 * (P.subBlock s).card := by
  have H := (((((((cand_bdry hC).and (cand_pair_interior hC)).and (cand_rho_total hC)).and
    (Params.cand_nu_le hC)).and (nuB_le_avg hC)).and ((mu_step_card hC).and (mu_step_nu hC))).and
    (mu_card_round_sharp.and lattice_bin_count)).and Params.evLargeN
  refine H.mono fun P hP hH => ?_
  obtain ⟨⟨⟨⟨⟨⟨⟨hbd, hpair⟩, htot⟩, hnu⟩, havg⟩, ⟨hcard, hnu0⟩⟩, ⟨hrd, hlat⟩⟩, hL⟩ := hH
  intro q s hs
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hE2 : (0 : ℝ) < (P.Efun q : ℝ) ^ 2 := by positivity
  have hM1 := (Mbins_bounds hP hL).1
  have hM0 : (0 : ℝ) < P.Mbins := by linarith
  have hlogN := hL.logN
  have hL4 : (10000 : ℝ) ≤ log (P.N : ℝ) := le_trans (by norm_num) hlogN
  have hu := Params.ucap_le_log hP hL
  have hu0 : (0 : ℝ) ≤ P.ucap := Nat.cast_nonneg _
  have hpoly : 25600000000000 * (log (P.N : ℝ)) ^ 23 * exp (-28 * P.llN ^ 2) ≤ 1 :=
    polylog_mul_exp_le hL (c := 25600000000000) (by
      calc (25600000000000 : ℝ) ≤ (2.7 : ℝ) ^ 100 := by norm_num
        _ ≤ (exp 1) ^ 100 := pow_le_pow_left₀ (by norm_num) e_ge_27 100
        _ = exp 100 := by rw [← Real.exp_nat_mul]; norm_num) (k := 23) (by norm_num)
  have hexp0 := exp_pos (-28 * P.llN ^ 2)
  set L := log (P.N : ℝ) with hLdef
  set μ := P.μrat q s with hμdef
  set I : ℝ := ((P.subBlock s).card : ℝ) with hIdef
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg _
  have hL0 : 0 < L := by linarith
  -- a point of `B*`
  have hBpos : 0 < (P.Bstar q s).card := by
    have := hcard q s hs
    have h2 : (0 : ℝ) < ((P.Bstar q s).card : ℝ) := lt_of_lt_of_le (by positivity) this
    exact_mod_cast h2
  obtain ⟨w0, hw0⟩ := Finset.card_pos.1 hBpos
  have hν0 := havg q s hs w0 hw0
  have hν00 := P.nuB_nonneg q s w0
  have hν0low := hnu0 q s hs w0 hw0
  set ν0 := P.nuB q s w0 with hν0def
  -- the set `U = B* ∪ Rd`
  set U := P.Bstar q s ∪ P.Rd q s with hUdef
  have hBsub : P.Bstar q s ⊆ P.Bq q := fun w hw => (Finset.mem_filter.1 hw).1
  have hRsub : P.Rd q s ⊆ P.Bq q := fun w hw => (Finset.mem_filter.1 hw).1
  have hUsub : U ⊆ P.Bq q := Finset.union_subset hBsub hRsub
  have hRU : P.Rd q s ⊆ U := Finset.subset_union_right
  have hnobad : ∀ w ∈ U, ∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w.1 := by
    intro w hw f hf hd
    rcases Finset.mem_union.1 hw with h | h
    · exact (Finset.mem_filter.1 h).2.2.1 f hf hd
    · exact (Finset.mem_filter.1 h).2.2 ⟨f, hf, hd⟩
  set Y : ℝ := 30 * L ^ 5 * ν0 with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have hY : ∀ w ∈ U, ∀ c ∈ P.candSet q s w, P.nuC q s w c ≤ Y := fun w hw c hc =>
    hnu q s hs w (hUsub hw) c hc w0 hw0
  have hℓ : L13 P.N (-0.19) ≤ ν0 := by
    have : L13 P.N (-0.19) ≤ L13 P.N (-0.17) := by
      unfold L13; exact exp_le_exp.2 (by nlinarith [hL.lam])
    exact this.trans hν0low
  have hℓ0 : 0 ≤ L13 P.N (-0.19) := by unfold L13; positivity
  set K : ℝ := (4 * (P.ucap : ℝ)) ^ 2 * (20 * L ^ 3) ^ 2 *
      (L ^ 4 * (3 * L13 P.N (-0.19)) * I * (Y / q) + L ^ 8 * I * (Y * Y / q)) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  -- the bound for each pair with `cnt₂ > 0`
  have hpairK : ∀ w₁ ∈ U, ∀ w₂ ∈ U, P.binPair q w₁ w₂ → 0 < P.cnt2 q s w₁ w₂ →
      (P.cnt2 q s w₁ w₂ : ℝ) ≤ K := by
    intro w₁ h₁ w₂ h₂ hbp hc
    obtain ⟨hg1, hg2⟩ := cnt2_pos_gcd hc
    exact cnt2_round_le hP hL hs (hbd q s hs) (hpair q s hs) (htot q s hs) (hUsub h₁)
      (hUsub h₂) hg1 hg2 (hnobad w₁ h₁)
      (hnobad w₂ h₂) hbp.1.symm hbp.2.2 hY0 (hY w₁ h₁) (hY w₂ h₂)
  -- one point of `Rd`: its partners
  set g : ℤ × ℤ → ℤ × ℤ → ℝ := fun w₁ w₂ =>
    if P.binPair q w₁ w₂ then (P.cnt2 q s w₁ w₂ : ℝ) else 0 with hgdef
  have hg0 : ∀ w₁ w₂, 0 ≤ g w₁ w₂ := fun w₁ w₂ => by
    simp only [hgdef]; split_ifs <;> positivity
  have hgsymm : ∀ w₁ w₂, g w₁ w₂ = g w₂ w₁ := by
    intro w₁ w₂
    simp only [hgdef]
    by_cases h : P.binPair q w₁ w₂
    · rw [if_pos h, if_pos (binPair_symm h), cnt2_symm]
    · have h' : ¬ P.binPair q w₂ w₁ := fun h' => h (binPair_symm h')
      rw [if_neg h, if_neg h']
  have hone : ∀ w₁ ∈ P.Rd q s, ∑ w₂ ∈ U, g w₁ w₂ ≤
      (P.Efun q : ℝ) ^ 2 / (q * P.Mbins) * K := by
    intro w₁ h₁
    have h1 : ∀ w₂ ∈ U, g w₁ w₂ ≤ if (P.binPair q w₁ w₂ ∧ 0 < P.cnt2 q s w₁ w₂) then K else 0 := by
      intro w₂ h₂
      simp only [hgdef]
      by_cases hbp : P.binPair q w₁ w₂
      · by_cases hc : 0 < P.cnt2 q s w₁ w₂
        · rw [if_pos hbp, if_pos ⟨hbp, hc⟩]
          exact hpairK w₁ (hRU h₁) w₂ h₂ hbp hc
        · have : P.cnt2 q s w₁ w₂ = 0 := by omega
          rw [if_pos hbp, if_neg (fun h => hc h.2), this]; simp
      · rw [if_neg hbp, if_neg (fun h => hbp h.1)]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (partner_cnt2_le hP hL hs hlat (hUsub (hRU h₁)) hUsub) hK0
  -- reduce to the points of `Rd`
  have hf : ∀ w₁ ∈ U, ∀ w₂ ∈ U,
      (if P.binPair q w₁ w₂ ∧ (w₁ ∈ P.Rd q s ∨ w₂ ∈ P.Rd q s) then
        (P.cnt2 q s w₁ w₂ : ℝ) else 0) ≤
      (if w₁ ∈ P.Rd q s then g w₁ w₂ else 0) + (if w₂ ∈ P.Rd q s then g w₁ w₂ else 0) := by
    intro w₁ _ w₂ _
    have h0 := hg0 w₁ w₂
    by_cases hb : P.binPair q w₁ w₂ ∧ (w₁ ∈ P.Rd q s ∨ w₂ ∈ P.Rd q s)
    · rw [if_pos hb]
      have hgv : g w₁ w₂ = (P.cnt2 q s w₁ w₂ : ℝ) := by simp only [hgdef]; rw [if_pos hb.1]
      rcases hb.2 with h | h
      · rw [if_pos h, ← hgv]; split_ifs <;> linarith
      · rw [if_pos h, ← hgv]; split_ifs <;> linarith
    · rw [if_neg hb]
      have a1 : 0 ≤ (if w₁ ∈ P.Rd q s then g w₁ w₂ else 0) := by split_ifs <;> linarith
      have a2 : 0 ≤ (if w₂ ∈ P.Rd q s then g w₁ w₂ else 0) := by split_ifs <;> linarith
      linarith
  have hsumf := Finset.sum_le_sum fun w₁ (h₁ : w₁ ∈ U) =>
    Finset.sum_le_sum fun w₂ (h₂ : w₂ ∈ U) => hf w₁ h₁ w₂ h₂
  simp_rw [Finset.sum_add_distrib] at hsumf
  have hA : ∑ w₁ ∈ U, ∑ w₂ ∈ U, (if w₁ ∈ P.Rd q s then g w₁ w₂ else 0) =
      ∑ w₁ ∈ P.Rd q s, ∑ w₂ ∈ U, g w₁ w₂ := by
    have e : ∀ w₁ ∈ U, ∑ w₂ ∈ U, (if w₁ ∈ P.Rd q s then g w₁ w₂ else 0) =
        if w₁ ∈ P.Rd q s then ∑ w₂ ∈ U, g w₁ w₂ else 0 := by
      intro w₁ _; split_ifs <;> simp
    rw [Finset.sum_congr rfl e, Finset.sum_ite_mem, Finset.inter_eq_right.2 hRU]
  have hB : ∑ w₁ ∈ U, ∑ w₂ ∈ U, (if w₂ ∈ P.Rd q s then g w₁ w₂ else 0) =
      ∑ w₁ ∈ P.Rd q s, ∑ w₂ ∈ U, g w₁ w₂ := by
    rw [Finset.sum_comm]
    have e : ∀ w₂ ∈ U, ∑ w₁ ∈ U, (if w₂ ∈ P.Rd q s then g w₁ w₂ else 0) =
        if w₂ ∈ P.Rd q s then ∑ w₁ ∈ U, g w₂ w₁ else 0 := by
      intro w₂ _
      split_ifs
      · exact Finset.sum_congr rfl fun w₁ _ => hgsymm w₁ w₂
      · simp
    rw [Finset.sum_congr rfl e, Finset.sum_ite_mem, Finset.inter_eq_right.2 hRU]
  rw [hA, hB] at hsumf
  have hS : ∑ w₁ ∈ P.Rd q s, ∑ w₂ ∈ U, g w₁ w₂ ≤
      ((P.Rd q s).card : ℝ) * ((P.Efun q : ℝ) ^ 2 / (q * P.Mbins) * K) := by
    refine (Finset.sum_le_sum hone).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hRd : ((P.Rd q s).card : ℝ) ≤ (P.Efun q : ℝ) ^ 2 * exp (-28 * P.llN ^ 2) := by
    refine le_trans ?_ (hrd q s hs)
    have hsub : P.Rd q s ⊆ (P.Bq q).filter fun w : ℤ × ℤ =>
        ¬ ∀ g ∈ P.subBlock s, P.tuned (zrat q g w) P.J = P.tbar q s w := by
      intro w hw
      have h := Finset.mem_filter.1 hw
      exact Finset.mem_filter.2 ⟨h.1, h.2.1⟩
    exact_mod_cast Finset.card_le_card hsub
  have hfin := off_alg (L := L) (E2 := (P.Efun q : ℝ) ^ 2) (q := (q : ℝ)) (M := (P.Mbins : ℝ))
    (μ := μ) (I := I) (ν0 := ν0) (ε := exp (-28 * P.llN ^ 2)) (ℓ13 := L13 P.N (-0.19))
    (u := (P.ucap : ℝ)) (R := ((P.Rd q s).card : ℝ)) hL4 hE2 hq0 hM0 hI0 hν00 hexp0 hℓ0 hu hu0
    hRd (by linarith) hℓ hpoly
  rw [← hYdef] at hfin
  have hfin' : 2 * (((P.Rd q s).card : ℝ) * ((P.Efun q : ℝ) ^ 2 / (q * P.Mbins) * K)) ≤
      L ^ 13 / (P.Mbins : ℝ) / 2 * μ ^ 2 * I := by
    rw [hK]; linarith [hfin]
  linarith

end Params

end IntegerFactorization
