module

public import IntegerFactorization.Sec4.Lemma43.CandDefs

@[expose] public section

/-!
# Lemma 4.3: the interior pair estimate for candidate tuned pairs

`cand_pair_interior`: the analogue of `small_pair` (`Far.lean`)
for arbitrary candidate tuned pairs `c₁ ∈ C_{a,b}`, `c₂ ∈ C_{a',b'}` (PDF p. 33: Lemma 3.5(4)(b)
with `u' = 2` along the lines `g − t σ (a', b')`, then shift averaging).

* `cp_cand_facts`: a candidate `c = tuned(z_{a,b}(g'), B)`, `g' ∈ I`, is admissible, satisfies the
  logarithmic condition `|4u(ln y − κ₀) − ln z̄_{a,b}| ≤ 1` at the corner `z̄_{a,b}` (L2.8(4) at
  `g'` and `|z_{a,b}(g') − z̄_{a,b}| ≤ 2 e^{−30(ln ln N)²} E G/q₀`).
* `cp_AP_small`: `pair_AP_small` with the candidate in place of `(ū_{a,b}, ȳ_{a,b})`.
* `cp_pair_of_AP`: `pair_of_AP` for `ρ^{c}`, with the two halves bounded crudely by the total
  mass (no overlap estimate).
-/

namespace IntegerFactorization

open Real
open Classical

/-- The block width `d = ⌊(G+1)/M_G⌋ ≤ 2 G e^{−30 (ln ln N)²}`. -/
theorem cp_d_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    (((P.G + 1) / P.nG : ℕ) : ℝ) ≤ 2 * P.G * exp (-30 * P.llN ^ 2) := by
  set d := (P.G + 1) / P.nG with hd
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  have hdn : d * P.nG ≤ P.G + 1 := Nat.div_mul_le_self _ _
  have hdr : (d : ℝ) * P.nG ≤ P.G + 1 := by exact_mod_cast hdn
  have hG1 : (1 : ℝ) ≤ P.G := by
    have : 0 < P.G := by exact_mod_cast hG0
    exact_mod_cast this
  have hnGa : exp (30 * P.llN ^ 2) ≤ (P.nG : ℝ) := Params.nG_ge
  have h1 : (d : ℝ) * exp (30 * P.llN ^ 2) ≤ P.G + 1 :=
    le_trans (mul_le_mul_of_nonneg_left hnGa (Nat.cast_nonneg _)) hdr
  have e : exp (-30 * P.llN ^ 2) * exp (30 * P.llN ^ 2) = 1 := by rw [← exp_add]; norm_num
  have h2 : (d : ℝ) ≤ (P.G + 1) * exp (-30 * P.llN ^ 2) := by
    have e2 : exp (-30 * P.llN ^ 2) * ((d : ℝ) * exp (30 * P.llN ^ 2)) = d := by
      rw [mul_left_comm, e, mul_one]
    have := mul_le_mul_of_nonneg_left h1 (exp_pos (-30 * P.llN ^ 2)).le
    rw [e2] at this
    linarith
  linarith only [h2, mul_le_mul_of_nonneg_right (show (P.G : ℝ) + 1 ≤ 2 * P.G by linarith)
    (exp_pos (-30 * P.llN ^ 2)).le]

/-- For `g ∈ I`, `|z_{a,b}(g) − z̄_{a,b}| ≤ 2 e^{−30 (ln ln N)²} E G/q₀` (PDF p. 33: the values of
`z_{a,b}` on `I` are within relative distance `≪ e^{−30(ln ln N)²}` of each other). -/
theorem cp_zrat_close {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {g : ℕ × ℕ}
    (hg : g ∈ P.subBlock s) :
    |((zrat q g w : ℚ) : ℝ) - ((P.zbar q s w : ℚ) : ℝ)| ≤
      2 * ((P.Efun q : ℝ) * P.G / q) * exp (-30 * P.llN ^ 2) := by
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  obtain ⟨ha1, ha2, hb1, hb2⟩ := Params.box_facts hw
  set d := (P.G + 1) / P.nG with hd
  have hdup : (d : ℝ) ≤ 2 * P.G * exp (-30 * P.llN ^ 2) := cp_d_le hP hL
  obtain ⟨hg1, hg2⟩ := Finset.mem_product.1 hg
  have hg1b : P.blockStart s.1 ≤ g.1 ∧ g.1 ≤ P.blockStart s.1 + d := P.blockStart_le_of_mem hg1
  have hg2b : P.blockStart s.2 ≤ g.2 ∧ g.2 ≤ P.blockStart s.2 + d := P.blockStart_le_of_mem hg2
  have ez : ((zrat q g w : ℚ) : ℝ) = ((w.1 : ℝ) * g.2 - (w.2 : ℝ) * g.1) / q := by
    unfold zrat
    first | (push_cast; done) | (push_cast; ring)
  have ezb : ((P.zbar q s w : ℚ) : ℝ) =
      ((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q := by
    unfold Params.zbar zrat
    first | (push_cast; done) | (push_cast; ring)
  have hg1r : (P.blockStart s.1 : ℝ) ≤ g.1 ∧ (g.1 : ℝ) ≤ P.blockStart s.1 + d := by
    exact ⟨by exact_mod_cast hg1b.1, by exact_mod_cast hg1b.2⟩
  have hg2r : (P.blockStart s.2 : ℝ) ≤ g.2 ∧ (g.2 : ℝ) ≤ P.blockStart s.2 + d := by
    exact ⟨by exact_mod_cast hg2b.1, by exact_mod_cast hg2b.2⟩
  have hq' : (q : ℝ) * (((zrat q g w : ℚ) : ℝ) - ((P.zbar q s w : ℚ) : ℝ)) =
      (w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) - (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1) := by
    rw [ez, ezb]; field_simp; ring
  have h1 : (w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) ≤ P.Efun q * d :=
    mul_le_mul ha2 (by linarith [hg2r.2]) (by linarith [hg2r.1]) (by linarith)
  have h2 : (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1) ≤ P.Efun q * d :=
    mul_le_mul (by linarith) (by linarith [hg1r.2]) (by linarith [hg1r.1]) (by linarith)
  have h3 : 0 ≤ (w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) :=
    mul_nonneg (by linarith) (by linarith [hg2r.1])
  have h4 : 0 ≤ (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1) :=
    mul_nonneg (by linarith) (by linarith [hg1r.1])
  have h5 : |(q : ℝ) * (((zrat q g w : ℚ) : ℝ) - ((P.zbar q s w : ℚ) : ℝ))| ≤ P.Efun q * d := by
    rw [hq', abs_le]; constructor <;> linarith only [h1, h2, h3, h4]
  rw [abs_mul, abs_of_pos hq0] at h5
  have h6 : (P.Efun q : ℝ) * d ≤ (P.Efun q : ℝ) * (2 * P.G * exp (-30 * P.llN ^ 2)) :=
    mul_le_mul_of_nonneg_left hdup hEpos.le
  have h7 : (q : ℝ) * (2 * ((P.Efun q : ℝ) * P.G / q) * exp (-30 * P.llN ^ 2)) =
      (P.Efun q : ℝ) * (2 * P.G * exp (-30 * P.llN ^ 2)) := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hq0
  rw [h7]; linarith

/-- **Candidate facts** (L2.8(4) at a point of `I`, PDF p. 33): for `(a, b) ∈ B_{q₀}` and a
candidate `c = (u, y) ∈ C_{a,b}`, `(y, u)` is admissible, `y ≥ 2¹⁰⁰`, `u ≥ 10`,
`4u ≤ 0.16 Υ`, and `|4u(ln y − κ₀) − ln z̄_{a,b}| ≤ 1`. -/
theorem cp_cand_facts {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {c : ℕ × ℕ}
    (hc : c ∈ P.candSet q s w) :
    P.Admissible c.2 c.1 ∧ 2 ^ 100 ≤ c.2 ∧ 10 ≤ c.1 ∧ 4 * (c.1 : ℝ) ≤ 0.16 * Ups P.N ∧
      |4 * (c.1 : ℝ) * (Real.log c.2 - κ0) - Real.log ((P.zbar q s w : ℚ) : ℝ)| ≤ 1 := by
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hqtop : P.Q0 < 2 * q := by
    obtain ⟨-, hadm, -, -⟩ := hs
    simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
    omega
  obtain ⟨hg0m, hg1m⟩ := Finset.mem_product.1 hg
  obtain ⟨hg0, hg0'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg0m).1
  obtain ⟨hg1, hg1'⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hg1m).1
  have hT : P.TunedGood (zrat q g w) P.J 0.16 :=
    Params.rat_case hP hL hqtop hq2 hw hg0 hg0' hg1 hg1'
  have hb := hT.bounds hP hL
  obtain ⟨hu1, hu2, -, -, hy3, hy4, hu4, hlog, hpow⟩ := hT
  have hU := hL.U
  refine ⟨⟨hy3, hy4, hu1, hu2, by linarith, hpow⟩, hb.1, hb.2, hu4, ?_⟩
  have hq' : q ∈ P.halfPrimes := (Finset.mem_filter.1 hs.2.1).1
  obtain ⟨hzl, -, -⟩ := Params.lnh_zrat hP hL hq' hw hg0 hg0' hg1 hg1'
  obtain ⟨-, -, -, hzbl, -, -⟩ := zbar_facts hP hL hs hw
  have hcl := cp_zrat_close hP hL hs hw hg
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  set X : ℝ := (P.Efun q : ℝ) * P.G / q with hX
  have hXpos : 0 < X := by positivity
  have hX4 : (P.Efun q : ℝ) * P.G / (4 * q) = X / 4 := by rw [hX]; field_simp
  rw [hX4] at hzl hzbl
  have h1 := abs_log_sub_le (by positivity : (0 : ℝ) < X / 4) hzl hzbl
  have he : exp (-30 * P.llN ^ 2) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [hL.llN_sq])
  have h2 : |((zrat q g w : ℚ) : ℝ) - ((P.zbar q s w : ℚ) : ℝ)| / (X / 4) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 2 * X)
    linarith only [hcl, this, hXpos]
  have h3 := h1.trans h2
  obtain ⟨a1, a2⟩ := abs_le.1 hlog
  obtain ⟨b1, b2⟩ := abs_le.1 h3
  rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2]

/-- The cross determinant of distinct primitive `(a,b), (a',b') ∈ B_{q₀}`: if
`a b' − a' b = q₀ δ` then `δ ≠ 0` and `|δ| q₀ ≤ E²/4`. -/
theorem cp_cross {P : Params} {q : ℕ} (hq0 : (0 : ℝ) < q) (hE : (0 : ℝ) < P.Efun q)
    {w w' : ℤ × ℤ} (hw : w ∈ P.Bq q)
    (hw' : w' ∈ P.Bq q) (hgc : Int.gcd w.1 w.2 = 1) (hgc' : Int.gcd w'.1 w'.2 = 1)
    (hne : w' ≠ w) {δ : ℤ} (hδ : w.1 * w'.2 - w.2 * w'.1 = q * δ) :
    δ ≠ 0 ∧ (δ.natAbs : ℝ) * q ≤ (P.Efun q : ℝ) ^ 2 / 4 := by
  obtain ⟨ha1, ha2, hb1, hb2⟩ := Params.box_facts hw
  obtain ⟨ha1', ha2', hb1', hb2'⟩ := Params.box_facts hw'
  have hE0 : (0 : ℝ) ≤ P.Efun q := hE.le
  refine ⟨?_, ?_⟩
  · intro h0
    apply hne
    have hc0 : w.1 * w'.2 - w.2 * w'.1 = 0 := by rw [hδ, h0]; ring
    have hcop1 : IsCoprime w.1 w.2 := Int.isCoprime_iff_gcd_eq_one.2 hgc
    have hcop2 : IsCoprime w'.1 w'.2 := Int.isCoprime_iff_gcd_eq_one.2 hgc'
    have n1 : 0 ≤ w.1 := by
      have : (0 : ℝ) ≤ (w.1 : ℝ) := by linarith
      exact_mod_cast this
    have n2 : 0 ≤ w'.1 := by
      have : (0 : ℝ) ≤ (w'.1 : ℝ) := by linarith
      exact_mod_cast this
    have hd1 : w.1 ∣ w'.1 := by
      have : w.1 ∣ w'.1 * w.2 := ⟨w'.2, by linarith⟩
      exact hcop1.dvd_of_dvd_mul_right this
    have hd2 : w'.1 ∣ w.1 := by
      have : w'.1 ∣ w.1 * w'.2 := ⟨w.2, by linarith⟩
      exact hcop2.dvd_of_dvd_mul_right this
    have hae : w.1 = w'.1 := Int.dvd_antisymm n1 n2 hd1 hd2
    have hpos : 0 < w'.1 := by
      have : (0 : ℝ) < (w'.1 : ℝ) := by linarith
      exact_mod_cast this
    have hbe : w.2 = w'.2 := by
      have : w'.1 * w.2 = w'.1 * w'.2 := by
        have h := hc0
        rw [hae] at h
        linarith
      exact mul_left_cancel₀ hpos.ne' this
    exact Prod.ext hae.symm hbe.symm
  · have e1 : ((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ) = q * δ := by rw [hδ]; push_cast; ring
    push_cast at e1
    have p1 : (w.1 : ℝ) * w'.2 ≤ (P.Efun q : ℝ) * (P.Efun q / 4) :=
      mul_le_mul ha2 hb2' (by linarith) hE0
    have p2 : (w.2 : ℝ) * w'.1 ≤ (P.Efun q / 4 : ℝ) * (P.Efun q) :=
      mul_le_mul hb2 ha2' (by linarith) (by linarith)
    have p3 : 0 ≤ (w.1 : ℝ) * w'.2 := mul_nonneg (by linarith) (by linarith)
    have p4 : 0 ≤ (w.2 : ℝ) * w'.1 := mul_nonneg (by linarith) (by linarith)
    have : |(q : ℝ) * δ| ≤ (P.Efun q : ℝ) ^ 2 / 4 := by
      rw [← e1, abs_le]; constructor <;> nlinarith only [p1, p2, p3, p4]
    rw [abs_mul, abs_of_pos hq0] at this
    have hDr : ((δ.natAbs : ℕ) : ℝ) = |(δ : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [hDr]; linarith

/-- Size facts on `T_min` (PDF p. 33): for `D q₀ ≤ E²/4`, with `X = E G/q₀`:
`T_min ≥ 4`, `D T_min ≤ e^{−29(ln ln N)²} X/64` and `⌊T_min/2⌋ D ≤ e^{−29(ln ln N)²} X/128`. -/
theorem cp_Tmin_facts {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {D : ℕ} (hDup : (D : ℝ) * q ≤ (P.Efun q : ℝ) ^ 2 / 4) :
    (4 : ℝ) ≤ P.Tmin q ∧
    (D : ℝ) * P.Tmin q ≤ exp (-29 * P.llN ^ 2) * ((P.Efun q : ℝ) * P.G / q) / 64 ∧
    ((P.Tmin q / 2 : ℕ) : ℝ) * D ≤ exp (-29 * P.llN ^ 2) * ((P.Efun q : ℝ) * P.G / q) / 128 := by
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  have hlam2 : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  have ht105 : (105 : ℝ) ≤ P.llN := hL.loglog
  obtain ⟨hqB, hq2e⟩ := Params.q_ge_exp hP hL hBq
  set d := (P.G + 1) / P.nG with hd
  have hQ3 : P.Q0 ^ 3 ≤ d := Params.Q0_cube_le hP hL
  have hqd3 : q * q * q ≤ d :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2) (le_trans (le_of_eq (by ring)) hQ3)
  have hdn : d * P.nG ≤ P.G + 1 := Nat.div_mul_le_self _ _
  have hG1 : (1 : ℝ) ≤ P.G := by
    have : 0 < P.G := by exact_mod_cast hG0
    exact_mod_cast this
  set e29 := exp (-29 * P.llN ^ 2) with he29
  have he29p : 0 < e29 := exp_pos _
  have ht2 : (11025 : ℝ) ≤ P.llN ^ 2 := hL.llN_sq
  have hL190 : L13 P.N (-0.19) ≤ e29 / 64 := by
    unfold L13
    have h : exp (-0.19 * Lambda13 (P.N : ℝ)) * 64 ≤ e29 := by
      have h2 : (64 : ℝ) ≤ exp (-29 * P.llN ^ 2 + 0.19 * Lambda13 (P.N : ℝ)) := by
        have := add_one_le_exp (-29 * P.llN ^ 2 + 0.19 * Lambda13 (P.N : ℝ))
        nlinarith only [this, sq_nonneg P.llN, hL.lamll, hL.llN_ge, hL.lam]
      have e : exp (-0.19 * Lambda13 (P.N : ℝ)) * exp (-29 * P.llN ^ 2 + 0.19 *
          Lambda13 (P.N : ℝ)) =
          e29 := by rw [he29, ← exp_add]; congr 1; ring
      have := mul_le_mul_of_nonneg_left h2 (exp_pos (-0.19 * Lambda13 (P.N : ℝ))).le
      linarith only [this, e]
    linarith only [h]
  have hL19pos : 0 < L13 P.N (-0.19) := by unfold L13; positivity
  set X : ℝ := (P.Efun q : ℝ) * P.G / q with hX
  have hXpos : 0 < X := by positivity
  have hEq' : (P.Efun q : ℝ) * P.G = X * q := by rw [hX]; field_simp
  -- `E ≤ e29 G / 1000`
  have hEG : 1000 * (P.Efun q : ℝ) ≤ e29 * P.G := by
    have h1 : exp 2001 ≤ exp (-29 * P.llN ^ 2 + (36 * Lambda13 (P.N : ℝ) - 40)) :=
      exp_le_exp.2 (by linarith only [hlam2, ht105, sq_nonneg P.llN])
    have h2 : (2001 : ℝ) ≤ exp 2001 := by
      have := add_one_le_exp (2001 : ℝ); linarith
    rw [exp_add, ← he29] at h1
    have h3 : 2001 ≤ e29 * ((q : ℝ) * q) :=
      h2.trans (h1.trans (mul_le_mul_of_nonneg_left hq2e he29p.le))
    have hGq : (q : ℝ) * q * q ≤ P.G + 1 := by
      have : q * q * q ≤ P.G + 1 := hqd3.trans (le_trans (Nat.le_mul_of_pos_right _ P.nG_pos) hdn)
      exact_mod_cast this
    have h4 : (q : ℝ) ≤ q * q := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_lt.le
      exact le_mul_of_one_le_left hq0.le this
    have h5 := mul_le_mul_of_nonneg_right h3 hq0.le
    have h6 := mul_le_mul_of_nonneg_left hGq he29p.le
    have h7 : (P.Efun q : ℝ) ≤ q := hEq.le
    have he1 : e29 ≤ 1 := by rw [he29]; exact exp_le_one_iff.2 (by nlinarith only [sq_nonneg P.llN])
    have h8 := mul_le_mul_of_nonneg_left hG1 he29p.le
    linarith only [h5, h6, h7, h8]
  have hTr1 : (P.Tmin q : ℝ) ≤ L13 P.N (-0.19) * d / P.Efun q + 1 := by
    unfold Params.Tmin Params.LG
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hTr0 : L13 P.N (-0.19) * d / P.Efun q ≤ (P.Tmin q : ℝ) := by
    unfold Params.Tmin Params.LG
    exact Nat.le_ceil _
  have hd2G : (d : ℝ) ≤ 2 * P.G := by
    have : (d : ℝ) ≤ P.G + 1 := by
      have h1 : d ≤ P.G + 1 := le_trans (Nat.le_mul_of_pos_right _ P.nG_pos) hdn
      exact_mod_cast h1
    linarith
  have hLq : 8 ≤ L13 P.N (-0.19) * exp (36 * Lambda13 (P.N : ℝ) - 40) := by
    unfold L13; rw [← exp_add]
    have := add_one_le_exp (-0.19 * Lambda13 (P.N : ℝ) + (36 * Lambda13 (P.N : ℝ) - 40))
    linarith only [this, hL.lam]
  have hLG : 4 * (P.Efun q : ℝ) ≤ L13 P.N (-0.19) * d := by
    have hqdr : (q : ℝ) * q * q ≤ d := by exact_mod_cast hqd3
    have h1 := mul_le_mul_of_nonneg_left hqdr hL19pos.le
    have h3 : 8 ≤ L13 P.N (-0.19) * ((q : ℝ) * q) :=
      hLq.trans (mul_le_mul_of_nonneg_left hq2e hL19pos.le)
    have h4 := mul_le_mul_of_nonneg_right h3 hq0.le
    have h7 : (P.Efun q : ℝ) ≤ q := hEq.le
    linarith only [h1, h4, h7, hq0]
  have hT4 : (4 : ℝ) ≤ L13 P.N (-0.19) * d / P.Efun q := by
    rw [le_div_iff₀ hEpos]; linarith only [hLG]
  have hTmin4 : (4 : ℝ) ≤ P.Tmin q := hT4.trans hTr0
  have hDT : (D : ℝ) * P.Tmin q ≤ e29 * X / 64 := by
    have h1 : (D : ℝ) * P.Tmin q * q ≤
        ((P.Efun q : ℝ) ^ 2 / 4) * (L13 P.N (-0.19) * d / P.Efun q + 1) := by
      have := mul_le_mul hDup hTr1 (Nat.cast_nonneg _) (by positivity)
      calc (D : ℝ) * P.Tmin q * q = (D * q) * P.Tmin q := by ring
        _ ≤ _ := this
    have h3 : ((P.Efun q : ℝ) ^ 2 / 4) * (L13 P.N (-0.19) * d / P.Efun q + 1) =
        L13 P.N (-0.19) * d * P.Efun q / 4 + (P.Efun q : ℝ) ^ 2 / 4 := by field_simp
    have h4 : L13 P.N (-0.19) * d * P.Efun q / 4 ≤ e29 / 64 * (2 * P.G) * P.Efun q / 4 := by
      have h0 : L13 P.N (-0.19) * d ≤ e29 / 64 * (2 * P.G) :=
        mul_le_mul hL190 hd2G (Nat.cast_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_right h0 hEpos.le
      linarith only [this]
    have h5 : (P.Efun q : ℝ) ^ 2 / 4 ≤ (P.Efun q : ℝ) * (e29 * P.G) / 4000 := by
      have := mul_le_mul_of_nonneg_left hEG hEpos.le
      linarith only [this]
    have h6 : (D : ℝ) * P.Tmin q * q ≤ e29 * X / 64 * q := by
      have h7 : e29 * ((P.Efun q : ℝ) * P.G) = e29 * (X * q) := by rw [hEq']
      linarith only [h1, h3, h4, h5, h7, mul_nonneg he29p.le (mul_nonneg hEpos.le hG0.le)]
    exact le_of_mul_le_mul_right h6 hq0
  refine ⟨hTmin4, hDT, ?_⟩
  set R := P.Tmin q / 2 with hR
  have hRle : (R : ℝ) ≤ (P.Tmin q : ℝ) / 2 := by
    have := Nat.cast_div_le (α := ℝ) (m := P.Tmin q) (n := 2)
    simpa [hR] using this
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right hRle hD0
  linarith only [this, hDT]

/-- `D ≤ y^{3/10}`, `D ≤ N` and `9 E G/q₀ ≤ y ⌊T_min/2⌋` for `D q₀ ≤ E²/4` and `y ≥ B^{0.99}`
(PDF p. 33: the hypotheses `gcd(z₀, D) ≤ y^{3/10}` and `6 D z₀/H ≤ (y/2)³` of Lemma 3.5(4)(b)). -/
theorem cp_y_facts {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {D : ℕ} (hDup : (D : ℝ) * q ≤ (P.Efun q : ℝ) ^ 2 / 4) {y : ℕ}
    (hy3 : (P.B : ℝ) ^ (0.99 : ℝ) ≤ y) :
    (D : ℝ) ≤ (y : ℝ) ^ ((3 : ℝ) / 10) ∧ D ≤ P.N ∧
      9 * ((P.Efun q : ℝ) * P.G / q) ≤ y * ((P.Tmin q / 2 : ℕ) : ℝ) := by
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  obtain ⟨hBl1, -, hB0⟩ := Params.B_log hP hL
  obtain ⟨-, hE2', -⟩ := Params.E_log hP hL hBq hq2
  have hTmin4 := (cp_Tmin_facts hP hL hs hDup).1
  have hDN : D ≤ P.N := by
    have h1 : (D : ℝ) ≤ q := by
      have h7 : (P.Efun q : ℝ) ≤ q := hEq.le
      have h8 := pow_le_pow_left₀ hEpos.le h7 2
      refine le_of_mul_le_mul_right ?_ hq0
      linarith only [hDup, h8, sq_nonneg (q : ℝ)]
    have h2 : D ≤ q := by exact_mod_cast h1
    exact h2.trans (hq2.trans Params.Q0_le_N)
  -- `E²/q ≤ e^{4Λ+4}`
  have hE2q : (P.Efun q : ℝ) ^ 2 ≤ q * exp (4 * Lambda13 (P.N : ℝ) + 4) := by
    have hEle : (P.Efun q : ℝ) ≤ exp (Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2) :=
      calc (P.Efun q : ℝ) = exp (Real.log (P.Efun q : ℝ)) := (exp_log hEpos).symm
        _ ≤ _ := exp_le_exp.2 hE2'
    have h1 := pow_le_pow_left₀ hEpos.le hEle 2
    have h2 : exp (Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2) ^ 2 =
        q * exp (4 * Lambda13 (P.N : ℝ) + 4) := by
      rw [sq, ← exp_add]
      have : Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2 + (Real.log q / 2 + 2 *
          Lambda13 (P.N : ℝ) + 2)
          = Real.log q + (4 * Lambda13 (P.N : ℝ) + 4) := by ring
      rw [this, exp_add, exp_log hq0]
    linarith only [h1, h2]
  have hDexp : (D : ℝ) ≤ exp (4 * Lambda13 (P.N : ℝ) + 4) := by
    have h3 : (D : ℝ) * q ≤ q * exp (4 * Lambda13 (P.N : ℝ) + 4) := by
      linarith only [hDup, hE2q, mul_pos hq0 (exp_pos (4 * Lambda13 (P.N : ℝ) + 4))]
    have h4 : (D : ℝ) * q ≤ exp (4 * Lambda13 (P.N : ℝ) + 4) * q := by linarith only [h3]
    exact le_of_mul_le_mul_right h4 hq0
  have hqBe : exp (18 * Lambda13 (P.N : ℝ) - 20) ≤ (P.B : ℝ) :=
    (exp_le_exp.2 hBl1).trans (le_of_eq (exp_log hB0))
  have hDy : (D : ℝ) ≤ (y : ℝ) ^ ((3 : ℝ) / 10) := by
    refine hDexp.trans ?_
    calc exp (4 * Lambda13 (P.N : ℝ) + 4)
        ≤ exp ((18 * Lambda13 (P.N : ℝ) - 20) * (0.99 * (3 / 10))) :=
          exp_le_exp.2 (by linarith only [hL.lam])
      _ = (exp (18 * Lambda13 (P.N : ℝ) - 20)) ^ (0.99 * (3 / 10) : ℝ) := by
          rw [← Real.exp_mul]
      _ ≤ (P.B : ℝ) ^ (0.99 * (3 / 10) : ℝ) :=
          Real.rpow_le_rpow (exp_pos _).le hqBe (by norm_num)
      _ = ((P.B : ℝ) ^ (0.99 : ℝ)) ^ ((3 : ℝ) / 10) := by
          rw [← Real.rpow_mul hB0.le]
      _ ≤ (y : ℝ) ^ ((3 : ℝ) / 10) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hy3 (by norm_num)
  refine ⟨hDy, hDN, ?_⟩
  -- `9 X ≤ y R`
  set d := (P.G + 1) / P.nG with hd
  have hdn : d * P.nG ≤ P.G + 1 := Nat.div_mul_le_self _ _
  have hQ3 : P.Q0 ^ 3 ≤ d := Params.Q0_cube_le hP hL
  have hqd3 : q * q * q ≤ d :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2) (le_trans (le_of_eq (by ring)) hQ3)
  have hL19pos : 0 < L13 P.N (-0.19) := by unfold L13; positivity
  have hnGb : (P.nG : ℝ) ≤ exp (30 * P.llN ^ 2 + 1) := Params.nG_le
  set X : ℝ := (P.Efun q : ℝ) * P.G / q with hX
  have hGnd : (P.G : ℝ) ≤ 2 * P.nG * d := by
    have h1 : (P.G : ℝ) + 1 < P.nG * (d + 1) := by
      have : P.G + 1 < P.nG * (d + 1) := Nat.lt_mul_div_succ _ P.nG_pos
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ d := by
      have : 1 ≤ d := by
        have h1' : 1 ≤ q * q * q := Nat.one_le_iff_ne_zero.2 (by have := hqp.pos; positivity)
        omega
      exact_mod_cast this
    have h3 : (0 : ℝ) ≤ P.nG := Nat.cast_nonneg _
    linarith only [h1, mul_le_mul_of_nonneg_left h2 h3]
  have hTr0 : L13 P.N (-0.19) * d / P.Efun q ≤ (P.Tmin q : ℝ) := by
    unfold Params.Tmin Params.LG
    exact Nat.le_ceil _
  set R := P.Tmin q / 2 with hR
  have hRge : (P.Tmin q : ℝ) - 1 ≤ 2 * R := by
    have : P.Tmin q ≤ 2 * (P.Tmin q / 2) + 1 := by omega
    have h' : (P.Tmin q : ℝ) ≤ 2 * R + 1 := by exact_mod_cast this
    linarith
  have hRT : (P.Tmin q : ℝ) / 4 ≤ R := by linarith only [hRge, hTmin4]
  have hy17 : exp (17 * Lambda13 (P.N : ℝ)) ≤ (y : ℝ) := by
    calc exp (17 * Lambda13 (P.N : ℝ)) ≤ exp ((18 * Lambda13 (P.N : ℝ) - 20) * 0.99) :=
          exp_le_exp.2 (by linarith only [hL.lam])
      _ = (exp (18 * Lambda13 (P.N : ℝ) - 20)) ^ (0.99 : ℝ) := by rw [← Real.exp_mul]
      _ ≤ (P.B : ℝ) ^ (0.99 : ℝ) := Real.rpow_le_rpow (exp_pos _).le hqBe (by norm_num)
      _ ≤ (y : ℝ) := hy3
  have hbigA : 72 * ((P.nG : ℝ) * exp (4 * Lambda13 (P.N : ℝ) + 4)) ≤
      (y : ℝ) * L13 P.N (-0.19) := by
    have h1 : (72 : ℝ) ≤ exp 100 := by have := add_one_le_exp (100 : ℝ); linarith
    have h2 : exp 100 * exp (30 * P.llN ^ 2 + 1) * exp (4 * Lambda13 (P.N : ℝ) + 4) ≤
        exp (17 * Lambda13 (P.N : ℝ)) * L13 P.N (-0.19) := by
      unfold L13
      rw [← exp_add, ← exp_add, ← exp_add]
      exact exp_le_exp.2 (by linarith only [sq_nonneg P.llN, hL.lam, hL.lamll,
                               hL.llN_ge])
    have h3 := mul_le_mul h1 hnGb (Nat.cast_nonneg _) (exp_pos _).le
    have h4 := mul_le_mul_of_nonneg_right h3 (exp_pos (4 * Lambda13 (P.N : ℝ) + 4)).le
    have h5 := mul_le_mul_of_nonneg_right hy17 hL19pos.le
    linarith only [h2, h4, h5]
  have hEE : (P.Efun q : ℝ) * R ≥ L13 P.N (-0.19) * d / 4 := by
    have h1 : L13 P.N (-0.19) * d ≤ P.Tmin q * P.Efun q := by
      have := mul_le_mul_of_nonneg_right hTr0 hEpos.le
      have e : L13 P.N (-0.19) * d / P.Efun q * P.Efun q = L13 P.N (-0.19) * d := by field_simp
      linarith only [this, e, hTr0]
    have := mul_le_mul_of_nonneg_left hRT hEpos.le
    linarith only [h1, this]
  have h2 : 9 * X * P.Efun q ≤ y * R * P.Efun q := by
    have h5 : 9 * X * P.Efun q ≤ 18 * P.nG * d * (P.Efun q ^ 2 / q) := by
      have hXE : X * P.Efun q = (P.Efun q : ℝ) ^ 2 * P.G / q := by rw [hX]; ring
      have : (P.Efun q : ℝ) ^ 2 * P.G / q ≤ 2 * P.nG * d * ((P.Efun q : ℝ) ^ 2 / q) := by
        rw [← mul_div_assoc, div_le_div_iff_of_pos_right hq0]
        have := mul_le_mul_of_nonneg_left hGnd (sq_nonneg (P.Efun q : ℝ))
        linarith only [this]
      linarith only [hXE, this]
    have h6 : (P.Efun q : ℝ) ^ 2 / q ≤ exp (4 * Lambda13 (P.N : ℝ) + 4) := by
      rw [div_le_iff₀ hq0]; linarith only [hE2q]
    have h7 : 18 * (P.nG : ℝ) * d * ((P.Efun q : ℝ) ^ 2 / q) ≤
        18 * P.nG * d * exp (4 * Lambda13 (P.N : ℝ) + 4) :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    have h8 : 18 * (P.nG : ℝ) * d * exp (4 * Lambda13 (P.N : ℝ) + 4) ≤
        y * (L13 P.N (-0.19) * d / 4) := by
      have := mul_le_mul_of_nonneg_right hbigA (Nat.cast_nonneg (α := ℝ) d)
      linarith only [this]
    have h9 : (y : ℝ) * (L13 P.N (-0.19) * d / 4) ≤ y * (R * P.Efun q) := by
      have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_left (by linarith only [hEE]) hy0
    linarith only [h5, h7, h8, h9]
  exact le_of_mul_le_mul_right h2 hEpos

open Classical in
/-- **Short interior fibre for a candidate, one line** (`pair_AP_small` with an arbitrary
candidate `c = (u, y) ∈ C_{a,b}` in place of `(ū_{a,b}, ȳ_{a,b})`; PDF p. 33): for distinct
primitive `(a,b), (a',b') ∈ B_{q₀}` on one lattice and a valid `g ∈ I`, the `w̃_{y,u}`-sum of
`z_{a,b}` along `T = 2⌊T_min/2⌋+1` points `g − t σ (a', b')` is `≤ 2·20√u·3·(9 ln y)² T ν_{a,b}(c)`
(Lemma 3.5(4)(b) with `u' = 2` and modulus `D = |ab' − a'b|/q₀`, and the continuity of `ν`). -/
theorem cp_AP_small (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bq q, ∀ w' ∈ P.Bq q, Int.gcd w.1 w.2 = 1 → Int.gcd w'.1 w'.2 = 1 →
      (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 → w' ≠ w → ∀ c ∈ P.candSet q s w,
      ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      ∀ g ∈ P.subBlock s, (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 →
      ∑ t ∈ Finset.range (2 * (P.Tmin q / 2) + 1),
          (wt c.2 c.1
            ((w.1 * ((g.2 : ℤ) - t * (σ * w'.2)) - w.2 * ((g.1 : ℤ) - t * (σ * w'.1))) / q) : ℝ) ≤
        (2 * (20 * Real.sqrt (c.1 : ℝ) * 3 * (9 * Real.log (c.2 : ℝ)) ^ 2)) *
          ((2 * (P.Tmin q / 2) + 1 : ℕ) : ℝ) * P.nuCand q s w c := by
  classical
  obtain ⟨N₁, h1⟩ := lemma_3_5_4b hC.pnt hC.brunTitchmarsh
  obtain ⟨N₂, h2⟩ := abs_nu_sub_nu_le hC.pnt hC.brunTitchmarsh
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ (max N₂ N₃),
    fun P hP hN q s hs w hw w' hw' hgc hgc' hcr hne c hc σ hσ g hg hv => ?_⟩
  have hL := h3 P hP (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hap := h1 P hP (le_trans (le_max_left _ _) hN)
  have hcont := h2 P hP (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  obtain ⟨-, -, -, hzlow, hzup, -⟩ := zbar_facts hP hL hs hw
  obtain ⟨hAdm, hybd, hubd, -, hlog⟩ := cp_cand_facts hP hL hs hw hc
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  -- the cross determinant
  obtain ⟨δ, hδ⟩ := hcr
  have hqne : (q : ℤ) ≠ 0 := by exact_mod_cast hqp.ne_zero
  obtain ⟨hDne, hDup⟩ := cp_cross hq0 hEpos hw hw' hgc hgc' hne hδ
  set D : ℕ := δ.natAbs with hDdef
  have hDpos : 0 < D := Int.natAbs_pos.2 hDne
  have hDposr : (0 : ℝ) < D := by exact_mod_cast hDpos
  set y := c.2 with hy
  set u := c.1 with hu
  have hy3 : (P.B : ℝ) ^ (0.99 : ℝ) ≤ y := hAdm.1
  obtain ⟨hTmin4, hDT, hRD⟩ := cp_Tmin_facts hP hL hs hDup
  obtain ⟨hDy, hDN, h9X⟩ := cp_y_facts hP hL hs hDup hy3
  set e29 := exp (-29 * P.llN ^ 2) with he29
  have he29p : 0 < e29 := exp_pos _
  have he1 : e29 ≤ 1 := by rw [he29]; exact exp_le_one_iff.2 (by nlinarith only [sq_nonneg P.llN])
  have he30 : exp (-30 * P.llN ^ 2) ≤ e29 / 512 := by
    have ht2 : (11025 : ℝ) ≤ P.llN ^ 2 := hL.llN_sq
    have h : exp (-30 * P.llN ^ 2) * 512 ≤ e29 := by
      have h2 : (512 : ℝ) ≤ exp (P.llN ^ 2) := by
        have := add_one_le_exp (P.llN ^ 2); linarith only [this, ht2]
      have e : exp (-30 * P.llN ^ 2) * exp (P.llN ^ 2) = e29 := by
        rw [he29, ← exp_add]; congr 1; ring
      have := mul_le_mul_of_nonneg_left h2 (exp_pos (-30 * P.llN ^ 2)).le
      linarith only [this, e]
    linarith only [h]
  -- `X = E G / q`
  set X : ℝ := (P.Efun q : ℝ) * P.G / q with hX
  have hXpos : 0 < X := by positivity
  have hzlow' : X / 4 ≤ ((P.zbar q s w : ℚ) : ℝ) := by
    have : (P.Efun q : ℝ) * P.G / (4 * q) = X / 4 := by rw [hX]; field_simp
    linarith
  have hzup' : ((P.zbar q s w : ℚ) : ℝ) ≤ 2 * X := by
    have : 2 * (P.Efun q : ℝ) * P.G / q = 2 * X := by rw [hX]; ring
    linarith
  -- the point `g` and the value `z`
  obtain ⟨z, hz⟩ := hv
  have hzq : ((zrat q g w : ℚ) : ℝ) = z := by
    unfold zrat
    rw [hz]; push_cast
    field_simp
  have hzz : |(z : ℝ) - ((P.zbar q s w : ℚ) : ℝ)| ≤ 2 * X * exp (-30 * P.llN ^ 2) := by
    rw [← hzq]; exact cp_zrat_close hP hL hs hw hg
  set zb : ℝ := ((P.zbar q s w : ℚ) : ℝ) with hzb
  -- the progression
  set R := P.Tmin q / 2 with hR
  set δ' : ℤ := σ * δ with hδ'
  have hδ'abs : δ'.natAbs = D := by
    rw [hδ', Int.natAbs_mul]
    rcases hσ with h | h <;> simp [h, hDdef]
  have hRle : (R : ℝ) ≤ (P.Tmin q : ℝ) / 2 := by
    have := Nat.cast_div_le (α := ℝ) (m := P.Tmin q) (n := 2)
    simpa [hR] using this
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  -- the centre `z_c`
  set zcZ : ℤ := z - R * δ' with hzcZ
  have hzcR : ((zcZ : ℤ) : ℝ) = (z : ℝ) - R * (δ' : ℝ) := by rw [hzcZ]; push_cast; ring
  have hδ'D : |(δ' : ℝ)| = D := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, hδ'abs]
  have hzcz : |((zcZ : ℤ) : ℝ) - z| ≤ R * D := by
    rw [hzcR]
    have : (z : ℝ) - R * δ' - z = -(R * δ') := by ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg hR0, hδ'D]
  have hzcb : |((zcZ : ℤ) : ℝ) - zb| ≤ e29 * X / 64 := by
    have h1 := abs_sub_le (((zcZ : ℤ) : ℝ)) (z : ℝ) zb
    have h2 : 2 * X * exp (-30 * P.llN ^ 2) ≤ e29 * X / 256 := by
      linarith only [mul_le_mul_of_nonneg_left he30 hXpos.le]
    linarith only [h1, hzcz, hzz, hRD, h2, mul_pos he29p hXpos]
  obtain ⟨hzc1, hzc2⟩ := abs_le.1 hzcb
  have hzcpos : X / 8 ≤ ((zcZ : ℤ) : ℝ) := by
    linarith only [hzc1, hzlow', mul_le_mul_of_nonneg_right he1 hXpos.le, hXpos]
  have hzcup : ((zcZ : ℤ) : ℝ) ≤ 3 * X := by
    linarith only [hzc2, hzup', mul_le_mul_of_nonneg_right he1 hXpos.le, hXpos]
  have hzc0 : 0 ≤ zcZ := by
    have : (0 : ℝ) ≤ ((zcZ : ℤ) : ℝ) := by linarith only [hzcpos, hXpos]
    exact_mod_cast this
  set z0 : ℕ := zcZ.toNat with hz0
  have hz0Z : (z0 : ℤ) = zcZ := Int.toNat_of_nonneg hzc0
  have hz0R : (z0 : ℝ) = ((zcZ : ℤ) : ℝ) := by rw [← hz0Z]; simp
  have hz0pos : (0 : ℝ) < z0 := by rw [hz0R]; linarith only [hzcpos, hXpos]
  have hdist : |zb - z0| ≤ e29 * z0 := by
    rw [hz0R, abs_sub_comm]
    have : e29 * X / 64 ≤ e29 * ((zcZ : ℤ) : ℝ) := by
      linarith only [mul_le_mul_of_nonneg_left hzcpos he29p.le, mul_pos he29p hXpos]
    linarith only [hzcb, this]
  -- the tuned pair
  have hy1 : (1 : ℝ) ≤ y := by
    have : 1 ≤ y := le_trans (Nat.one_le_two_pow) hybd
    exact_mod_cast this
  -- logarithmic condition at the centre
  have hlogc : |4 * (u : ℝ) * (Real.log y - κ0) - Real.log z0| ≤ 3 / 2 := by
    have hzbX : X / 8 ≤ zb := by linarith only [hzlow', hXpos]
    have hz0X : X / 8 ≤ (z0 : ℝ) := by rw [hz0R]; exact hzcpos
    have h1 := abs_log_sub_le (by positivity : (0 : ℝ) < X / 8) hzbX hz0X
    have h2 : |zb - (z0 : ℝ)| ≤ e29 * X / 64 := by rw [hz0R, abs_sub_comm]; exact hzcb
    have h3 : |zb - (z0 : ℝ)| / (X / 8) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : e29 * X / 64 ≤ 1 / 2 * (X / 8) := by
        linarith only [mul_le_mul_of_nonneg_right he1 hXpos.le, hXpos]
      linarith only [h2, this]
    have h4 : |4 * (u : ℝ) * (Real.log y - κ0) - Real.log z0| ≤
        |4 * (u : ℝ) * (Real.log y - κ0) - Real.log zb| + |Real.log zb - Real.log z0| := by
      have := abs_add_le (4 * (u : ℝ) * (Real.log y - κ0) - Real.log zb)
        (Real.log zb - Real.log z0)
      have e : 4 * (u : ℝ) * (Real.log y - κ0) - Real.log zb + (Real.log zb - Real.log z0) =
          4 * (u : ℝ) * (Real.log y - κ0) - Real.log z0 := by ring
      rwa [e] at this
    linarith only [h4, hlog, h1, h3]
  -- `D` is small
  have hωD : (omega D : ℝ) ≤ 2 * Real.log P.N := omega_le_two_log hDpos hDN
  have hgcd : (Nat.gcd z0 D : ℝ) ≤ (y : ℝ) ^ ((3 : ℝ) / 10) :=
    le_trans (by exact_mod_cast Nat.le_of_dvd hDpos (Nat.gcd_dvd_right z0 D)) hDy
  -- the window
  have hTminN : 4 ≤ P.Tmin q := by exact_mod_cast hTmin4
  have hR1 : 1 ≤ R := by omega
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
  have hHz : 2 * (D : ℝ) * R ≤ (z0 : ℝ) / 2 := by
    have h1 : 2 * (D : ℝ) * R ≤ D * P.Tmin q := by
      have := mul_le_mul_of_nonneg_left hRle hDposr.le
      linarith only [this]
    have h2 : (z0 : ℝ) ≥ X / 8 := by rw [hz0R]; exact hzcpos
    linarith only [h1, hDT, h2, mul_le_mul_of_nonneg_right he1 hXpos.le, hXpos]
  have h3z : 3 * (z0 : ℝ) ≤ y * R := by
    have hz3 : (z0 : ℝ) ≤ 3 * X := by rw [hz0R]; exact hzcup
    linarith only [hz3, h9X]
  have hy3' : (y : ℝ) ≤ ((y : ℝ) / 2) ^ (2 + 1) := by
    have hy100 : (2 : ℝ) ^ 100 ≤ y := by exact_mod_cast hybd
    have h8 : (8 : ℝ) ≤ y := le_trans (by norm_num) hy100
    have : (8 : ℝ) ≤ (y : ℝ) ^ 2 := by nlinarith only [h8]
    have e : ((y : ℝ) / 2) ^ (2 + 1) = (y : ℝ) * ((y : ℝ) ^ 2 / 8) := by ring
    have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left this hy0
    rw [e]; linarith only [this]
  have h6c : 6 * (D : ℝ) * ((z0 : ℝ) / (2 * D * R)) ≤ ((y : ℝ) / 2) ^ (2 + 1) := by
    have e : 6 * (D : ℝ) * ((z0 : ℝ) / (2 * D * R)) = 3 * z0 / R := by
      field_simp; ring
    rw [e, div_le_iff₀ hRpos]
    have := mul_le_mul_of_nonneg_right hy3' hRpos.le
    linarith only [h3z, this]
  -- Lemma 3.5(4)(b)
  have hAP4 : APHyp P y u z0 D := ⟨hAdm, hωD, hgcd, le_trans hlogc (by norm_num)⟩
  have hbk := hap y u z0 R D 2 hAP4 (by norm_num) (by omega) hR1
  have key : avgW y u z0 D R ≤ 20 * Real.sqrt u * (((2 : ℕ) : ℝ) + 1) *
      (3 * (((2 : ℕ) : ℝ) + 1) * Real.log y) ^ 2 * nu (z0 : ℝ) y u := hbk h6c hHz
  have hK4 : 20 * Real.sqrt u * (((2 : ℕ) : ℝ) + 1) *
      (3 * (((2 : ℕ) : ℝ) + 1) * Real.log y) ^ 2 = 20 * Real.sqrt u * 3 * (9 * Real.log y) ^ 2 := by
    push_cast; ring
  rw [hK4] at key
  have hcn := hcont y u hAdm (z0 : ℝ) hz0pos (le_trans hlogc (by norm_num)) zb hdist
  have e28 : exp (-28 * P.llN ^ 2) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [hL.llN_sq])
  have hν0 : 0 ≤ nu (z0 : ℝ) y u := nu_nonneg _ _ _
  have hνb : 0 ≤ nu zb y u := nu_nonneg _ _ _
  obtain ⟨hc1, hc2⟩ := abs_le.1 hcn
  have f2 := mul_le_mul_of_nonneg_right e28 hν0
  have hν0le : nu (z0 : ℝ) y u ≤ 2 * nu zb y u := by linarith only [hc1, hc2, f2, hν0, hνb]
  have hK40 : 0 ≤ 20 * Real.sqrt u * 3 * (9 * Real.log y) ^ 2 := by positivity
  have hS : ∑ t ∈ Finset.Icc (-(R : ℤ)) R, (wt y u ((z0 : ℤ) + D * t) : ℝ) =
      (2 * (R : ℝ) + 1) * avgW y u z0 D R := by
    unfold avgW
    have hne : (2 * (R : ℝ) + 1) ≠ 0 := by positivity
    rw [← mul_assoc, mul_one_div_cancel hne, one_mul]
  have hR1' : (0 : ℝ) < 2 * R + 1 := by positivity
  have hterm : ∀ t : ℕ, (w.1 * ((g.2 : ℤ) - t * (σ * w'.2)) - w.2 * ((g.1 : ℤ) - t * (σ * w'.1))) /
      q =
      z - t * δ' := by
    intro t
    have e : w.1 * ((g.2 : ℤ) - t * (σ * w'.2)) - w.2 * ((g.1 : ℤ) - t * (σ * w'.1)) =
        q * (z - t * δ') := by
      rw [hδ']; linear_combination hz - (t : ℤ) * σ * hδ
    rw [e]; exact Int.mul_ediv_cancel_left _ hqne
  have hsum : ∑ t ∈ Finset.range (2 * R + 1),
      (wt y u ((w.1 * ((g.2 : ℤ) - t * (σ * w'.2)) - w.2 * ((g.1 : ℤ) - t * (σ * w'.1))) / q) : ℝ) =
      ∑ t ∈ Finset.Icc (-(R : ℤ)) R, (wt y u ((z0 : ℤ) + D * t) : ℝ) := by
    simp only [hterm]
    have := sum_range_AP (fun x : ℤ => (wt y u x : ℝ)) z δ' R
    rw [this, hδ'abs, hz0Z, hzcZ]
  have hnu : P.nuCand q s w c = nu zb y u := rfl
  have hcast : ((2 * (P.Tmin q / 2) + 1 : ℕ) : ℝ) = 2 * (R : ℝ) + 1 := by push_cast; ring
  show ∑ t ∈ Finset.range (2 * R + 1), _ ≤ _
  rw [hsum, hcast, hnu, hS]
  calc (2 * (R : ℝ) + 1) * avgW y u z0 D R
      ≤ (2 * (R : ℝ) + 1) * (20 * Real.sqrt u * 3 * (9 * Real.log y) ^ 2 * nu (z0 : ℝ) y u) :=
        mul_le_mul_of_nonneg_left key hR1'.le
    _ ≤ (2 * (R : ℝ) + 1) * (20 * Real.sqrt u * 3 * (9 * Real.log y) ^ 2 * (2 * nu zb y u)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hν0le hK40) hR1'.le
    _ = _ := by ring

open Classical in
/-- **Shift averaging for candidates** (`pair_of_AP` with `ρ^{c₁}_{a,b}`, `ρ^{c₂}_{a',b'}`; PDF
p. 33): if the `w̃_{c₁}`-sums of `z_{a,b}` along the progressions `g − t σ (a', b')` are at
most `C T ν` and the total mass of `ρ^{c₂}_{a',b'}` over `I` is `≤ M`, then the
`ρ^{c₁}ρ^{c₂}` sum over `I ∖ I_bdry` is at most `C ν · 2M` (each half of the shift averaging is
bounded by the total mass). -/
theorem cp_pair_of_AP {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) {w' : ℤ × ℤ}
    (hw' : w' ∈ P.Bq q) (hcr : (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1) (c₁ c₂ : ℕ × ℕ)
    (ν M C : ℝ) (hν0 : 0 ≤ ν) (hC0 : 0 ≤ C)
    (hAP : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ g ∈ P.subBlock s, (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 →
      ∑ t ∈ Finset.range (2 * (P.Tmin q / 2) + 1),
          (wt c₁.2 c₁.1
            ((w.1 * ((g.2 : ℤ) - t * (σ * w'.2)) - w.2 * ((g.1 : ℤ) - t * (σ * w'.1))) / q) : ℝ) ≤
        C * ((2 * (P.Tmin q / 2) + 1 : ℕ) : ℝ) * ν)
    (hrho : ∑ g ∈ P.subBlock s, Rc q w' c₂ g ≤ M) :
    ∑ g ∈ P.subBlock s \ P.Ibdry q s, Rc q w c₁ g * Rc q w' c₂ g ≤ C * ν * (2 * M) := by
  classical
  have hs0 := hs
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hwB := hw
  have hwB' := hw'
  obtain ⟨ha1, ha2, hb1, hb2⟩ := Params.box_facts hwB
  obtain ⟨ha1', ha2', hb1', hb2'⟩ := Params.box_facts hwB'
  -- integer facts on `w'`
  have hEz : ((P.Efun q : ℕ) : ℝ) = (P.Efun q : ℝ) := rfl
  have hw1p : 0 ≤ w'.1 := by
    have : (0 : ℝ) ≤ (w'.1 : ℝ) := by linarith
    exact_mod_cast this
  have hw2p : 0 ≤ w'.2 := by
    have : (0 : ℝ) ≤ (w'.2 : ℝ) := by linarith
    exact_mod_cast this
  have hw1E : w'.1 ≤ (P.Efun q : ℤ) := by exact_mod_cast ha2'
  have hw2E : w'.2 ≤ (P.Efun q : ℤ) := by
    have : (w'.2 : ℝ) ≤ P.Efun q := by linarith
    exact_mod_cast this
  have hw1q : w'.1 < (q : ℤ) := by
    have : (w'.1 : ℝ) < q := by linarith
    exact_mod_cast this
  have hw1pos : 0 < w'.1 := by
    have : (0 : ℝ) < (w'.1 : ℝ) := by linarith
    exact_mod_cast this
  have hqa' : ¬ (q : ℤ) ∣ w'.1 := fun h => absurd (Int.le_of_dvd hw1pos h) (not_le.2 hw1q)
  -- validity for `w'` implies validity for `w`
  have hvalid : ∀ g0 g1 : ℤ, (q : ℤ) ∣ w'.1 * g1 - w'.2 * g0 → (q : ℤ) ∣ w.1 * g1 - w.2 * g0 := by
    intro g0 g1 hv
    have e : w'.1 * (w.1 * g1 - w.2 * g0) =
        w.1 * (w'.1 * g1 - w'.2 * g0) + g0 * (w.1 * w'.2 - w.2 * w'.1) := by ring
    have hd : (q : ℤ) ∣ w'.1 * (w.1 * g1 - w.2 * g0) := by
      rw [e]; exact dvd_add (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right hcr _)
    have hqz := Nat.prime_iff_prime_int.1 hqp
    rcases hqz.dvd_or_dvd hd with h | h
    · exact absurd h hqa'
    · exact h
  -- the shift data
  set ET : ℕ := P.Efun q * P.Tmin q with hET
  have hETd : 2 * ET + 1 ≤ P.LG := ET_lt_LG hP hL hs0
  set R : ℕ := P.Tmin q / 2 with hR
  set T : ℕ := 2 * R + 1 with hTdef
  have hTpos : 0 < T := by omega
  have hTmin : ∀ t : ℕ, t < T → t ≤ P.Tmin q := by intro t ht; omega
  have hshift : ∀ t : ℕ, t < T → ((t : ℤ) * w'.1 ≤ ET ∧ (t : ℤ) * w'.2 ≤ ET) := by
    intro t ht
    have h1 : (t : ℤ) ≤ P.Tmin q := by exact_mod_cast hTmin t ht
    have hET' : (ET : ℤ) = (P.Efun q : ℤ) * (P.Tmin q : ℤ) := by rw [hET]; push_cast; ring
    have ht0 : (0 : ℤ) ≤ t := Nat.cast_nonneg _
    have hE0' : (0 : ℤ) ≤ (P.Efun q : ℤ) := Nat.cast_nonneg _
    constructor
    · rw [hET']; nlinarith
    · rw [hET']; nlinarith
  -- block endpoints
  set st1 := P.blockStart s.1 with hst1
  set st1' := P.blockStart (s.1 + 1) with hst1'
  set st2 := P.blockStart s.2 with hst2
  set st2' := P.blockStart (s.2 + 1) with hst2'
  have hgap1 : st1 + P.LG ≤ st1' := Params.blockStart_succ_ge (P := P) s.1
  have hgap2 : st2 + P.LG ≤ st2' := Params.blockStart_succ_ge (P := P) s.2
  set mid : ℕ := (st2 + st2') / 2 with hmid
  -- the cast
  set ι : ℕ × ℕ → ℤ × ℤ := fun g => ((g.1 : ℤ), (g.2 : ℤ)) with hι
  have hιinj : Function.Injective ι := by
    intro a b h
    simp only [hι, Prod.mk.injEq] at h
    exact Prod.ext (by exact_mod_cast h.1) (by exact_mod_cast h.2)
  set Iz := (P.subBlock s).image ι with hIz
  have hIz_mem : ∀ h : ℤ × ℤ, (st1 : ℤ) ≤ h.1 → h.1 < st1' → (st2 : ℤ) ≤ h.2 → h.2 < st2' →
      h ∈ Iz := by
    intro h h1 h2 h3 h4
    have n1 : 0 ≤ h.1 := le_trans (Int.natCast_nonneg _) h1
    have n2 : 0 ≤ h.2 := le_trans (Int.natCast_nonneg _) h3
    refine Finset.mem_image.2 ⟨(h.1.toNat, h.2.toNat), ?_, ?_⟩
    · exact Finset.mem_product.2
        ⟨Params.block_mem_of_between hs1 (by omega) (by omega),
         Params.block_mem_of_between hs2 (by omega) (by omega)⟩
    · simp only [hι]
      exact Prod.ext (Int.toNat_of_nonneg n1) (Int.toNat_of_nonneg n2)
  have hIz_bd : ∀ h ∈ Iz, (st1 : ℤ) ≤ h.1 ∧ h.1 < st1' ∧ (st2 : ℤ) ≤ h.2 ∧ h.2 < st2' := by
    intro h hh
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hh
    obtain ⟨hg1, hg2⟩ := Finset.mem_product.1 hg
    have a1 := (P.blockStart_le_of_mem hg1).1
    have a2 := Params.block_lt_of_mem hg1
    have a3 := (P.blockStart_le_of_mem hg2).1
    have a4 := Params.block_lt_of_mem hg2
    simp only [hι]
    refine ⟨by exact_mod_cast a1, by exact_mod_cast a2, by exact_mod_cast a3, by exact_mod_cast a4⟩
  -- the functions along the line
  obtain ⟨fz, hfz⟩ : ∃ f : ℤ × ℤ → ℝ, ∀ h, f h =
      (wt c₁.2 c₁.1 ((w.1 * h.2 - w.2 * h.1) / q) : ℝ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ρz, hρz⟩ : ∃ f : ℤ × ℤ → ℝ, ∀ h, f h =
      if (q : ℤ) ∣ w'.1 * h.2 - w'.2 * h.1 then
        (wt c₂.2 c₂.1 ((w'.1 * h.2 - w'.2 * h.1) / q) : ℝ) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hfz0 : ∀ h, 0 ≤ fz h := fun h => by
    rw [hfz]; exact (Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _)
  have hρ0 : ∀ h, 0 ≤ ρz h := by
    intro h; rw [hρz]
    split_ifs
    · exact (Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _)
    · exact le_rfl
  have hYf : ∀ g : ℕ × ℕ, Rc q w c₁ g ≤ fz (ι g) := by
    intro g
    rw [hfz]
    unfold Rc
    split_ifs with h
    · exact le_of_eq rfl
    · exact (Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _)
  have hRhoρ : ∀ g : ℕ × ℕ, Rc q w' c₂ g = ρz (ι g) := by
    intro g; rw [hρz]; unfold Rc; rfl
  -- step 1
  set S0 := P.subBlock s \ P.Ibdry q s with hS0
  set S := S0.image ι with hSdef
  have hstep1 : ∑ g ∈ S0, Rc q w c₁ g * Rc q w' c₂ g ≤ ∑ h ∈ S, ρz h * fz h := by
    calc ∑ g ∈ S0, Rc q w c₁ g * Rc q w' c₂ g
        ≤ ∑ g ∈ S0, ρz (ι g) * fz (ι g) := by
          refine Finset.sum_le_sum fun g _ => ?_
          calc Rc q w c₁ g * Rc q w' c₂ g = Rc q w' c₂ g * Rc q w c₁ g := mul_comm _ _
            _ ≤ ρz (ι g) * fz (ι g) :=
              mul_le_mul (le_of_eq (hRhoρ g)) (hYf g) (Rc_nonneg _ _ _ _) (hρ0 _)
      _ = ∑ h ∈ S, ρz h * fz h := (Finset.sum_image (f := fun h => ρz h *
          fz h) (fun x _ y _ h => hιinj h)).symm
  -- the data for `pair_shift`
  set v : ℤ × ℤ := (w'.1, w'.2) with hv
  have hρm : ∀ h : ℤ × ℤ, ∀ t : ℕ, t < T → ρz (h - t • v) = ρz h := by
    intro h t _
    have e : w'.1 * (h - t • v).2 - w'.2 * (h - t • v).1 = w'.1 * h.2 - w'.2 * h.1 := by
      simp [hv, nsmul_eq_mul]; ring
    rw [hρz, hρz, e]
  have hρp : ∀ h : ℤ × ℤ, ∀ t : ℕ, t < T → ρz (h + t • v) = ρz h := by
    intro h t _
    have e : w'.1 * (h + t • v).2 - w'.2 * (h + t • v).1 = w'.1 * h.2 - w'.2 * h.1 := by
      simp [hv, nsmul_eq_mul]; ring
    rw [hρz, hρz, e]
  have hmidET : mid + ET + 1 ≤ st2' := by omega
  have hmidlow : st2 + ET ≤ mid := by omega
  set Slow := S.filter (fun h => h.2 < (mid : ℤ)) with hSlow
  set Shigh := S.filter (fun h => (mid : ℤ) ≤ h.2) with hShigh
  set Elow := Iz.filter (fun h => h.2 < (mid : ℤ) + ET) with hElow
  set Ehigh := Iz.filter (fun h => (mid : ℤ) - ET ≤ h.2) with hEhigh
  have hSsub : S ⊆ Slow ∪ Shigh := by
    intro h hh
    by_cases hc : h.2 < (mid : ℤ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hh, hc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hh, not_lt.1 hc⟩)
  -- data of a point of `S0`
  have hS0data : ∀ g0 ∈ S0, g0 ∈ P.subBlock s ∧ st1 + ET ≤ g0.1 ∧ g0.1 + ET < st1' ∧
      st1 ≤ g0.1 ∧ st2 ≤ g0.2 ∧ g0.2 < st2' := by
    intro g0 hg0
    obtain ⟨hsb, hnb⟩ := Finset.mem_sdiff.1 hg0
    have hnb' : ¬ (g0.1 < st1 + ET ∨ st1' ≤ g0.1 + ET) := fun h =>
      hnb (Finset.mem_filter.2 ⟨hsb, h⟩)
    obtain ⟨hg1, hg2⟩ := Finset.mem_product.1 hsb
    have a1 := (P.blockStart_le_of_mem hg1).1
    have a3 := (P.blockStart_le_of_mem hg2).1
    have a4 := Params.block_lt_of_mem hg2
    push Not at hnb'
    exact ⟨hsb, hnb'.1, hnb'.2, a1, a3, a4⟩
  have hlow : ∀ g ∈ Slow, ∀ t : ℕ, t < T → g + t • v ∈ Elow := by
    intro g hg t ht
    obtain ⟨hgS, hglt⟩ := Finset.mem_filter.1 hg
    obtain ⟨g0, hg0S, rfl⟩ := Finset.mem_image.1 hgS
    obtain ⟨hsb, n1, n2, a1, a3, a4⟩ := hS0data g0 hg0S
    have hglt' : (g0.2 : ℤ) < mid := hglt
    obtain ⟨hs1', hs2'⟩ := hshift t ht
    have p1 : 0 ≤ (t : ℤ) * w'.1 := mul_nonneg (Nat.cast_nonneg _) hw1p
    have p2 : 0 ≤ (t : ℤ) * w'.2 := mul_nonneg (Nat.cast_nonneg _) hw2p
    have e1 : (ι g0 + t • v).1 = (g0.1 : ℤ) + t * w'.1 := by simp [hι, hv, nsmul_eq_mul]
    have e2 : (ι g0 + t • v).2 = (g0.2 : ℤ) + t * w'.2 := by simp [hι, hv, nsmul_eq_mul]
    refine Finset.mem_filter.2 ⟨hIz_mem _ ?_ ?_ ?_ ?_, ?_⟩
    · rw [e1]; omega
    · rw [e1]; omega
    · rw [e2]; omega
    · rw [e2]; omega
    · rw [e2]; omega
  have hhigh : ∀ g ∈ Shigh, ∀ t : ℕ, t < T → g - t • v ∈ Ehigh := by
    intro g hg t ht
    obtain ⟨hgS, hglt⟩ := Finset.mem_filter.1 hg
    obtain ⟨g0, hg0S, rfl⟩ := Finset.mem_image.1 hgS
    obtain ⟨hsb, n1, n2, a1, a3, a4⟩ := hS0data g0 hg0S
    have hglt' : (mid : ℤ) ≤ g0.2 := hglt
    obtain ⟨hs1', hs2'⟩ := hshift t ht
    have p1 : 0 ≤ (t : ℤ) * w'.1 := mul_nonneg (Nat.cast_nonneg _) hw1p
    have p2 : 0 ≤ (t : ℤ) * w'.2 := mul_nonneg (Nat.cast_nonneg _) hw2p
    have e1 : (ι g0 - t • v).1 = (g0.1 : ℤ) - t * w'.1 := by simp [hι, hv, nsmul_eq_mul]
    have e2 : (ι g0 - t • v).2 = (g0.2 : ℤ) - t * w'.2 := by simp [hι, hv, nsmul_eq_mul]
    refine Finset.mem_filter.2 ⟨hIz_mem _ ?_ ?_ ?_ ?_, ?_⟩
    · rw [e1]; omega
    · rw [e1]; omega
    · rw [e2]; omega
    · rw [e2]; omega
    · rw [e2]; omega
  -- the line sums (from `pair_AP`)
  have hfm : ∀ (g' : ℕ × ℕ) (t : ℕ), fz (ι g' - t • v) =
      (wt c₁.2 c₁.1
        ((w.1 * ((g'.2 : ℤ) - t * ((1 : ℤ) * w'.2)) - w.2 * ((g'.1 : ℤ) - t * ((1 : ℤ) * w'.1))) /
            q) :
        ℝ) := by
    intro g' t
    rw [hfz]
    have e : w.1 * (ι g' - t • v).2 - w.2 * (ι g' - t • v).1 =
        w.1 * ((g'.2 : ℤ) - t * ((1 : ℤ) * w'.2)) - w.2 * ((g'.1 : ℤ) - t * ((1 : ℤ) * w'.1)) := by
      simp [hι, hv, nsmul_eq_mul]
    rw [e]
  have hfp : ∀ (g' : ℕ × ℕ) (t : ℕ), fz (ι g' + t • v) =
      (wt c₁.2 c₁.1
        ((w.1 * ((g'.2 : ℤ) - t * ((-1 : ℤ) * w'.2)) - w.2 * ((g'.1 : ℤ) - t * ((-1 : ℤ) *
            w'.1))) / q) :
        ℝ) := by
    intro g' t
    rw [hfz]
    have e : w.1 * (ι g' + t • v).2 - w.2 * (ι g' + t • v).1 =
        w.1 * ((g'.2 : ℤ) - t * ((-1 : ℤ) * w'.2)) - w.2 * ((g'.1 : ℤ) - t * ((-1 : ℤ) * w'.1)) :=
            by
      simp [hι, hv, nsmul_eq_mul]
    rw [e]
  have hε0 : 0 < exp (-27 * P.llN ^ 2) := exp_pos _
  have hpt : ∀ h ∈ Elow ∪ Ehigh, ∃ g' ∈ P.subBlock s, h = ι g' := by
    intro h hh
    have : h ∈ Iz := by
      rcases Finset.mem_union.1 hh with h1 | h1 <;> exact (Finset.mem_filter.1 h1).1
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 this
    exact ⟨g', hg', rfl⟩
  have hAPlow : ∀ h ∈ Elow, ρz h ≠ 0 →
      ∑ t ∈ Finset.range T, fz (h - t • v) ≤ C * (T : ℝ) * ν := by
    intro h hh hne0
    obtain ⟨g', hg', rfl⟩ := hpt h (Finset.mem_union_left _ hh)
    have hv' : (q : ℤ) ∣ w'.1 * (ι g').2 - w'.2 * (ι g').1 := by
      by_contra hn; exact hne0 (by rw [hρz, ite_eq_right hn])
    have hvw := hvalid _ _ hv'
    have h1 := hAP 1 (Or.inl rfl) g' hg' hvw
    calc ∑ t ∈ Finset.range T, fz (ι g' - t • v)
        = ∑ t ∈ Finset.range (2 * (P.Tmin q / 2) + 1),
          (wt c₁.2 c₁.1
            ((w.1 * ((g'.2 : ℤ) - t * ((1 : ℤ) * w'.2)) -
              w.2 * ((g'.1 : ℤ) - t * ((1 : ℤ) * w'.1))) / q) : ℝ) :=
          Finset.sum_congr rfl fun t _ => hfm g' t
      _ ≤ _ := h1
  have hAPhigh : ∀ h ∈ Ehigh, ρz h ≠ 0 →
      ∑ t ∈ Finset.range T, fz (h + t • v) ≤ C * (T : ℝ) * ν := by
    intro h hh hne0
    obtain ⟨g', hg', rfl⟩ := hpt h (Finset.mem_union_right _ hh)
    have hv' : (q : ℤ) ∣ w'.1 * (ι g').2 - w'.2 * (ι g').1 := by
      by_contra hn; exact hne0 (by rw [hρz, ite_eq_right hn])
    have hvw := hvalid _ _ hv'
    have h1 := hAP (-1) (Or.inr rfl) g' hg' hvw
    calc ∑ t ∈ Finset.range T, fz (ι g' + t • v)
        = ∑ t ∈ Finset.range (2 * (P.Tmin q / 2) + 1),
          (wt c₁.2 c₁.1
            ((w.1 * ((g'.2 : ℤ) - t * ((-1 : ℤ) * w'.2)) -
              w.2 * ((g'.1 : ℤ) - t * ((-1 : ℤ) * w'.1))) / q) : ℝ) :=
          Finset.sum_congr rfl fun t _ => hfp g' t
      _ ≤ _ := h1
  have hmain := pair_shift S Slow Shigh Elow Ehigh v T hTpos ρz fz hρm hρp hρ0 hfz0 hSsub hlow
    hhigh C ν hC0 hν0 hAPlow hAPhigh
  -- the two halves (crude: each is at most the total mass)
  have hIzsum : ∑ h ∈ Iz, ρz h = ∑ g ∈ P.subBlock s, Rc q w' c₂ g := by
    rw [hIz, Finset.sum_image (fun x _ y _ h => hιinj h)]
    exact Finset.sum_congr rfl fun g _ => (hRhoρ g).symm
  have hlowsub : ∑ h ∈ Elow, ρz h ≤ ∑ h ∈ Iz, ρz h :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun h _ _ => hρ0 h
  have hhighsub : ∑ h ∈ Ehigh, ρz h ≤ ∑ h ∈ Iz, ρz h :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun h _ _ => hρ0 h
  have hR : ∑ h ∈ Elow, ρz h + ∑ h ∈ Ehigh, ρz h ≤ 2 * M := by
    rw [hIzsum] at hlowsub hhighsub; linarith
  refine hstep1.trans (hmain.trans ?_)
  exact mul_le_mul_of_nonneg_left hR (mul_nonneg hC0 hν0)

open Classical in
/-- **Candidate interior pair** (analogue of `small_pair`, PDF p. 33: Lemma 3.5(4)(b) with
`u' = 2` along the lines `g + t(a', b')`, then shift averaging): for distinct primitive
`(a,b), (a',b') ∈ B_{q₀}` off `B_{bad-a}` on one lattice, and candidates `c₁ ∈ C_{a,b}`,
`c₂ ∈ C_{a',b'}`, if the total mass of `ρ^{c₂}_{a',b'}` is `≤ (ln N)⁴|I|ν_{a',b'}(c₂)/q₀` then
`∑_{g ∈ I∖I_bdry} ρ^{c₁}_{a,b}ρ^{c₂}_{a',b'} ≤ (ln N)⁸ |I| ν_{a,b}(c₁)ν_{a',b'}(c₂)/q₀`. -/
theorem cand_pair_interior (hC : ClassicalInputs) : EvParams fun P => ∀ q s,
    P.LocalSetting q s →
    ∀ w ∈ P.Bq q, ∀ w' ∈ P.Bq q, Int.gcd w.1 w.2 = 1 → Int.gcd w'.1 w'.2 = 1 →
    (∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w.1) → (∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w'.1) →
    w' ≠ w → (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 →
    ∀ c₁ ∈ P.candSet q s w, ∀ c₂ ∈ P.candSet q s w',
      ∑ g ∈ P.subBlock s, Rc q w' c₂ g ≤
        (log (P.N : ℝ)) ^ 4 * (P.subBlock s).card * (P.nuCand q s w' c₂ / q) →
      ∑ g ∈ P.subBlock s \ P.Ibdry q s, Rc q w c₁ g * Rc q w' c₂ g ≤
        (log (P.N : ℝ)) ^ 8 * (P.subBlock s).card *
          (P.nuCand q s w c₁ * P.nuCand q s w' c₂ / q) := by
  classical
  have H := (cp_AP_small hC).and Params.evLargeN
  refine H.mono fun P hP hH => ?_
  obtain ⟨hAP, hL⟩ := hH
  intro q s hs w hw w' hw' hgc hgc' _ _ hne hcr c₁ hc₁ c₂ hc₂ hrho
  obtain ⟨hqp, -, -, -, -⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  set C : ℝ := 2 * (20 * Real.sqrt (c₁.1 : ℝ) * 3 * (9 * Real.log (c₁.2 : ℝ)) ^ 2) with hC'
  have hC0 : 0 ≤ C := by rw [hC']; positivity
  set ν : ℝ := P.nuCand q s w c₁ with hν
  have hν0 : 0 ≤ ν := P.nuCand_nonneg q s w c₁
  set ν' : ℝ := P.nuCand q s w' c₂ with hν'
  have hν'0 : 0 ≤ ν' := P.nuCand_nonneg q s w' c₂
  set Lg := Real.log (P.N : ℝ) with hLg
  have hSfin := cp_pair_of_AP hP hL hs hw hw' hcr c₁ c₂ ν
    (Lg ^ 4 * (P.subBlock s).card * (ν' / q)) C hν0 hC0
    (fun σ hσ g hg hv => hAP q s hs w hw w' hw' hgc hgc' hcr hne c₁ hc₁ σ hσ g hg hv) hrho
  refine hSfin.trans ?_
  have hIr : (0 : ℝ) ≤ (P.subBlock s).card := Nat.cast_nonneg _
  have hX : 0 ≤ ν * ((P.subBlock s).card * (ν' / q)) :=
    mul_nonneg hν0 (mul_nonneg hIr (div_nonneg hν'0 hq0.le))
  -- the constant `2 C (ln N)⁴ ≤ (ln N)⁸`
  obtain ⟨hAdm, hybd, -, hu4, -⟩ := cp_cand_facts hP hL hs hw hc₁
  have hy4 : c₁.2 ≤ P.Q0 := hAdm.2.1
  have hUps : (10 : ℝ) ^ 6 ≤ Ups (P.N : ℝ) := hL.U
  have hlogN := hL.logN
  have hUc : Ups (P.N : ℝ) ^ 3 ≤ Lg :=
    Ups_cube_le (le_trans (by linarith [Real.exp_one_lt_d9]) hlogN)
  have hU0 : (0 : ℝ) ≤ Ups (P.N : ℝ) := by linarith
  have hU1 : (1 : ℝ) ≤ Ups (P.N : ℝ) ^ 2 := by have := hL.U; nlinarith only [this]
  have hUU : Ups (P.N : ℝ) ≤ Ups (P.N : ℝ) ^ 3 := by
    linarith only [mul_le_mul_of_nonneg_left hU1 hU0]
  have hu_log : ((c₁.1 : ℕ) : ℝ) ≤ Lg := by linarith
  have hy0 : (0 : ℝ) < ((c₁.2 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((c₁.2 : ℕ) : ℝ) := by
      have : 1 ≤ c₁.2 := le_trans Nat.one_le_two_pow hybd
      exact_mod_cast this
    linarith
  have hy_log : Real.log ((c₁.2 : ℕ) : ℝ) ≤ Lg := by
    refine Real.log_le_log hy0 ?_
    have : c₁.2 ≤ P.N := hy4.trans Params.Q0_le_N
    exact_mod_cast this
  have hylog0 : 0 ≤ Real.log ((c₁.2 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast le_trans Nat.one_le_two_pow hybd)
  set r := Real.sqrt Lg with hrdef
  have hr : (100 : ℝ) ≤ r := by
    have h1 : Real.sqrt (100 ^ 2) ≤ Real.sqrt Lg :=
        Real.sqrt_le_sqrt (by norm_num; linarith only [hlogN])
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hsq : r * r = Lg := Real.mul_self_sqrt (by linarith)
  have hsu : Real.sqrt ((c₁.1 : ℕ) : ℝ) ≤ r := Real.sqrt_le_sqrt hu_log
  have hlog2 : Real.log ((c₁.2 : ℕ) : ℝ) ^ 2 ≤ Lg ^ 2 :=
    pow_le_pow_left₀ hylog0 hy_log 2
  have hCle : C ≤ 9720 * r * Lg ^ 2 := by
    rw [hC']
    have h1 : 2 * (20 * Real.sqrt ((c₁.1 : ℕ) : ℝ) * 3 *
        (9 * Real.log ((c₁.2 : ℕ) : ℝ)) ^ 2) =
        9720 * (Real.sqrt ((c₁.1 : ℕ) : ℝ) * Real.log ((c₁.2 : ℕ) : ℝ) ^ 2) := by
      ring
    rw [h1]
    have h2 := mul_le_mul hsu hlog2 (sq_nonneg _) (Real.sqrt_nonneg _)
    linarith only [h2]
  have hcoef : 2 * C ≤ Lg ^ 4 := by
    have hr0 : 0 ≤ r := by linarith
    have a : (100 : ℝ) * 100 ≤ r * r := mul_le_mul hr hr (by norm_num) hr0
    have b : (100 : ℝ) * 100 * 100 ≤ r * r * r := mul_le_mul a hr (by norm_num) (by positivity)
    have hr3 : (10 : ℝ) ^ 6 ≤ r * r * r := by norm_num at b ⊢; linarith
    have h3 : 19440 * r * Lg ^ 2 ≤ Lg ^ 4 := by
      have hL0 : 0 ≤ Lg ^ 2 := sq_nonneg _
      have e : Lg ^ 4 = Lg ^ 2 * (r * (r * r * r)) := by
        have : Lg = r * r := hsq.symm
        rw [this]; ring
      rw [e]
      nlinarith only [mul_nonneg hL0 hr0, mul_le_mul_of_nonneg_left hr3 (mul_nonneg hL0 hr0)]
    linarith
  have hL4 : 0 ≤ Lg ^ 4 := by positivity
  have hcoef8 : 2 * C * Lg ^ 4 ≤ Lg ^ 8 := by
    have := mul_le_mul_of_nonneg_right hcoef hL4
    have e : Lg ^ 4 * Lg ^ 4 = Lg ^ 8 := by ring
    linarith
  have e5 : C * ν * (2 * (Lg ^ 4 * (P.subBlock s).card * (ν' / q))) =
      (2 * C * Lg ^ 4) * (ν * ((P.subBlock s).card * (ν' / q))) := by ring
  have e6 : Lg ^ 8 * (P.subBlock s).card * (ν * ν' / q) =
      Lg ^ 8 * (ν * ((P.subBlock s).card * (ν' / q))) := by ring
  rw [e5, e6]
  exact mul_le_mul_of_nonneg_right hcoef8 hX

end IntegerFactorization
