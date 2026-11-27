import IntegerFactorization.Sec3.LatticeBox

/-!
# Lemma 3.6(4) — composite bad-conductor avoidance on `Λ_{q,r_q} ∩ B_q`
(`paper.txt:1996–2032, 2123–2277`), item L3.6(4)

Depth 1 (D9): `lemma_3_6_4` is proved from sorried skeleton steps `lemma_3_6_4_step_*`, one per
claim of the paper's proof.

* **Pruning to `A⁰_clean`** (`lemma_3_6_4_A0clean`, proved): `A₀ \ A⁰_clean` is covered by the
  five deletions of the paper (coprimality to `N`, (i), (iii′), (ii) on points obeying (iii′),
  and `A_alg \ A⁰_clean`), so `|A₀ \ A⁰_clean| ≤ e^{−35(ln ln N)²}|A₀|` with `|A₀| ≥ L_N(1/3,3.99)`.
* **The `f♭` dichotomy** (`lemma_3_6_4_flat_small`, proved): for `f ∈ S_bad` dividing
  `m_AP(a₁, a₂)` on `A⁰_clean`, `f'' := f/gcd(f,3)` obeys `f'' ≥ L_N(1/3,10.6)` (`step_fpp_lower`)
  and `f'' ≤ f♭ K₀^r E_gcd^r L_N(1/3,4.01)` (`step_fpp_upper`, the classes (a)–(c)); so
  `f♭ > H₀`, and the pairs with `f♭ > H₀` are few (`step_flat_large`).
* **Final pruning** (`lemma_3_6_4`, proved): `A_clean` is the set of `a₁ ∈ A⁰_clean` with at most
  `¼|A⁰_clean|` partners `a₂` failing the `S_bad` condition; Markov's inequality (by double
  counting the ordered pairs) bounds `|A⁰_clean \ A_clean| ≤ 4L_N(1/3,1.50)`, and the partner count
  uses the wedge bound `step_wedge`.
-/

namespace IntegerFactorization

open Real

/-- Markov's inequality in counting form. -/
theorem markov_count {α : Type*} (I : Finset α) (p : α → Prop) [DecidablePred p] (f : α → ℝ)
    (hf : ∀ x ∈ I, 0 ≤ f x) (t : ℝ) (ht : ∀ x ∈ I, p x → t ≤ f x) :
    t * ((I.filter p).card : ℝ) ≤ ∑ x ∈ I, f x := by
  calc t * ((I.filter p).card : ℝ) = ∑ x ∈ I.filter p, t := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ I.filter p, f x :=
        Finset.sum_le_sum fun x hx => ht x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
    _ ≤ ∑ x ∈ I, f x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun x hx _ => hf x hx

namespace Params

variable (P : Params)

/-! ### Objects of the proof -/

/-- `gcd(a g₁ − b g₀, N) = 1`. -/
def CondN (g₀ g₁ : ℕ) (w : ℤ × ℤ) : Prop := Int.gcd (w.1 * g₁ - w.2 * g₀) P.N = 1

/-- Condition (i) at `t`: `M_wed Δ_t(a) ≥ a*_t E_q`. -/
def CondI (D : AncestorData) (t : Fin D.r) (w : ℤ × ℤ) : Prop :=
  (D.astar t).1 * P.Efun D.q ≤ P.Mwed * D.Δ t w

/-- Condition (ii) at `t`. -/
def CondII (D : AncestorData) (t : Fin D.r) (w : ℤ × ℤ) : Prop :=
  Nat.gcd (D.Δ' t w) (D.ystar t) ≤ P.Egcd ∧
    (∏ p ∈ (Nat.gcd (D.Δ' t w) D.Ranc).primeFactors, p) ≤ P.Egcd

/-- Condition (iii′) at `t`. -/
def CondIII (D : AncestorData) (t : Fin D.r) (w : ℤ × ℤ) : Prop :=
  (∏ p ∈ (D.Δ' t w).primeFactors.filter
      (fun p => p ^ 2 ≤ P.H0 ∧ 2 ≤ (D.Δ' t w).factorization p),
    p ^ min ((D.Δ' t w).factorization p) (P.eH0 p)) ≤ P.K0

/-- `f'' = f / gcd(f, 3)`. -/
def fpp (f : ℕ) : ℕ := f / Nat.gcd f 3

/-- `f♭ = ∏_{p^α ∥ f''} p^{⌈α/V⌉}`. -/
def fflat (V f : ℕ) : ℕ :=
  ∏ p ∈ (fpp f).primeFactors, p ^ (((fpp f).factorization p + V - 1) / V)

open Classical in
/-- The number of `a₂ ∈ A⁰_clean \ {a₁}` such that some `f ∈ S_bad` divides `m_AP(a₁, a₂)`. -/
noncomputable def badCount (g₀ g₁ : ℕ) (D : AncestorData) (w₁ : ℤ × ℤ) : ℕ :=
  ((P.A0clean g₀ g₁ D).filter fun w₂ => w₂ ≠ w₁ ∧ ∃ f ∈ P.Sbad, f ∣ mAP D w₁ w₂).card

open Classical in
/-- `A_clean`: the `a₁ ∈ A⁰_clean` with `badCount(a₁) ≤ ¼|A⁰_clean|`. -/
noncomputable def AcleanSet (g₀ g₁ : ℕ) (D : AncestorData) : Finset (ℤ × ℤ) :=
  (P.A0clean g₀ g₁ D).filter fun w => 4 * P.badCount g₀ g₁ D w ≤ (P.A0clean g₀ g₁ D).card

end Params

/-! ### The sublattice bound (3.2), second half -/

namespace Params

variable {P : Params}

/-- Box bound: for `w, w' ∈ B_q`, `32 |b'a − a'b| ≤ 5 E_q²`. -/
theorem Bq_det_bound {q : ℕ} {w w' : ℤ × ℤ} (hw : w ∈ P.Bq q) (hw' : w' ∈ P.Bq q) :
    32 * |w'.2 * w.1 - w.2 * w'.1| ≤ 5 * (P.Efun q : ℤ) ^ 2 := by
  simp only [Bq, Finset.mem_product, Finset.mem_Icc, Int.ceil_le, Int.le_floor] at hw hw'
  obtain ⟨⟨ha1, ha2⟩, hb1, hb2⟩ := hw
  obtain ⟨⟨ha1', ha2'⟩, hb1', hb2'⟩ := hw'
  have qa1 : 3 * (P.Efun q : ℚ) ≤ 4 * (w.1 : ℚ) := by linarith
  have qa1' : 3 * (P.Efun q : ℚ) ≤ 4 * (w'.1 : ℚ) := by linarith
  have qb1 : (P.Efun q : ℚ) ≤ 8 * (w.2 : ℚ) := by linarith
  have qb1' : (P.Efun q : ℚ) ≤ 8 * (w'.2 : ℚ) := by linarith
  have qb2 : 4 * (w.2 : ℚ) ≤ (P.Efun q : ℚ) := by linarith
  have qb2' : 4 * (w'.2 : ℚ) ≤ (P.Efun q : ℚ) := by linarith
  have za1 : 3 * (P.Efun q : ℤ) ≤ 4 * w.1 := by exact_mod_cast qa1
  have za1' : 3 * (P.Efun q : ℤ) ≤ 4 * w'.1 := by exact_mod_cast qa1'
  have zb1 : (P.Efun q : ℤ) ≤ 8 * w.2 := by exact_mod_cast qb1
  have zb1' : (P.Efun q : ℤ) ≤ 8 * w'.2 := by exact_mod_cast qb1'
  have zb2 : 4 * w.2 ≤ (P.Efun q : ℤ) := by exact_mod_cast qb2
  have zb2' : 4 * w'.2 ≤ (P.Efun q : ℤ) := by exact_mod_cast qb2'
  have hE : (0 : ℤ) ≤ (P.Efun q : ℤ) := by positivity
  rw [show (32 : ℤ) * |w'.2 * w.1 - w.2 * w'.1| = |32 * (w'.2 * w.1 - w.2 * w'.1)| by
    rw [abs_mul]; norm_num, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left ha2 (show 0 ≤ 4 * w'.2 by linarith),
    mul_le_mul_of_nonneg_left ha2' (show 0 ≤ 4 * w.2 by linarith)]

theorem Bq_nonneg {q : ℕ} {w : ℤ × ℤ} (hw : w ∈ P.Bq q) : 0 ≤ w.1 ∧ 0 ≤ w.2 := by
  simp only [Bq, Finset.mem_product, Finset.mem_Icc] at hw
  exact ⟨le_trans (Int.ceil_nonneg (by positivity)) hw.1.1,
    le_trans (Int.ceil_nonneg (by positivity)) hw.2.1⟩

/-- Primitive nonnegative proportional pairs are equal. -/
theorem eq_of_cross_eq_zero {w w' : ℤ × ℤ} (h1 : 0 ≤ w.1) (h2 : 0 ≤ w.2) (h1' : 0 ≤ w'.1)
    (h2' : 0 ≤ w'.2) (hp : Int.gcd w.1 w.2 = 1) (hp' : Int.gcd w'.1 w'.2 = 1)
    (h : w'.2 * w.1 - w.2 * w'.1 = 0) : w = w' := by
  have hc : IsCoprime w.1 w.2 := Int.isCoprime_iff_gcd_eq_one.2 hp
  have hc' : IsCoprime w'.1 w'.2 := Int.isCoprime_iff_gcd_eq_one.2 hp'
  have e : w'.2 * w.1 = w.2 * w'.1 := by linarith
  have d1 : w.1 ∣ w'.1 := hc.dvd_of_dvd_mul_left ⟨w'.2, by linarith⟩
  have d2 : w'.1 ∣ w.1 := hc'.dvd_of_dvd_mul_left ⟨w.2, by linarith⟩
  have ha : w.1 = w'.1 := Int.dvd_antisymm h1 h1' d1 d2
  rcases eq_or_ne w.1 0 with h0 | h0
  · have hb : w.2 = 1 := by
      rw [h0, Int.gcd_zero_left] at hp; omega
    have hb' : w'.2 = 1 := by
      rw [← ha, h0, Int.gcd_zero_left] at hp'; omega
    exact Prod.ext ha (hb.trans hb'.symm)
  · rw [ha] at e
    have : w'.2 = w.2 := by
      have h0' : w'.1 ≠ 0 := ha ▸ h0
      exact mul_right_cancel₀ h0' (by linarith)
    exact Prod.ext ha this.symm

/-- Two primitive points of `Λ_{q,r_q} ∩ B_q` on the line `m ∣ a g₁ − b g₀` coincide when
`32 · qm > 5E_q²` (the second half of (3.2)). -/
theorem latBoxPrim_eq_of_dvd {q rq g₀ g₁ m : ℕ} {w w' : ℤ × ℤ}
    (hw : w ∈ P.latBoxPrim q rq) (hw' : w' ∈ P.latBoxPrim q rq)
    (hmq : Nat.Coprime m q) (hmg : Nat.Coprime m g₁)
    (hd : (m : ℤ) ∣ w.1 * g₁ - w.2 * g₀) (hd' : (m : ℤ) ∣ w'.1 * g₁ - w'.2 * g₀)
    (hbig : 5 * (P.Efun q : ℤ) ^ 2 < 32 * (q * m : ℕ)) : w = w' := by
  simp only [latBoxPrim, latBox, Finset.mem_filter] at hw hw'
  obtain ⟨⟨hB, hL⟩, hp⟩ := hw
  obtain ⟨⟨hB', hL'⟩, hp'⟩ := hw'
  have hdet := Bq_det_bound hB hB'
  set δ := w'.2 * w.1 - w.2 * w'.1 with hδ
  -- `q ∣ δ`
  have hq : (q : ℤ) ∣ δ := by
    obtain ⟨k, hk⟩ := hL; obtain ⟨k', hk'⟩ := hL'
    exact ⟨w'.2 * k - w.2 * k', by rw [hδ]; linear_combination w'.2 * hk - w.2 * hk'⟩
  -- `m ∣ δ`
  have hm : (m : ℤ) ∣ δ := by
    have h1 : (m : ℤ) ∣ g₁ * δ := by
      have : (g₁ : ℤ) * δ = w'.2 * (w.1 * g₁ - w.2 * g₀) - w.2 * (w'.1 * g₁ - w'.2 * g₀) := by
        rw [hδ]; ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hd' _)
    exact (Int.isCoprime_iff_gcd_eq_one.2 (by simpa using hmg)).dvd_of_dvd_mul_left h1
  have hqm : ((q * m : ℕ) : ℤ) ∣ δ := by
    push_cast
    exact (Int.isCoprime_iff_gcd_eq_one.2 (by simpa using hmq.symm)).mul_dvd hq hm
  have hδ0 : δ = 0 := by
    by_contra h0
    have := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hqm)
    linarith
  -- primitive, positive, proportional ⇒ equal
  exact eq_of_cross_eq_zero (Bq_nonneg hB).1 (Bq_nonneg hB).2 (Bq_nonneg hB').1
    (Bq_nonneg hB').2 hp hp' hδ0

/-- (3.2) with a general line `m ∣ u a − v b`, `gcd(u, v) = 1`. -/
theorem latBoxPrim_eq_of_dvd' {q rq m : ℕ} {u v : ℤ} {w w' : ℤ × ℤ}
    (hw : w ∈ P.latBoxPrim q rq) (hw' : w' ∈ P.latBoxPrim q rq)
    (hmq : Nat.Coprime m q) (huv : IsCoprime u v)
    (hd : (m : ℤ) ∣ u * w.1 - v * w.2) (hd' : (m : ℤ) ∣ u * w'.1 - v * w'.2)
    (hbig : 5 * (P.Efun q : ℤ) ^ 2 < 32 * (q * m : ℕ)) : w = w' := by
  simp only [latBoxPrim, latBox, Finset.mem_filter] at hw hw'
  obtain ⟨⟨hB, hL⟩, hp⟩ := hw
  obtain ⟨⟨hB', hL'⟩, hp'⟩ := hw'
  have hdet := Bq_det_bound hB hB'
  set δ := w'.2 * w.1 - w.2 * w'.1 with hδ
  have hq : (q : ℤ) ∣ δ := by
    obtain ⟨k, hk⟩ := hL; obtain ⟨k', hk'⟩ := hL'
    exact ⟨w'.2 * k - w.2 * k', by rw [hδ]; linear_combination w'.2 * hk - w.2 * hk'⟩
  have hm : (m : ℤ) ∣ δ := by
    have hu : (m : ℤ) ∣ u * δ := by
      have : u * δ = w'.2 * (u * w.1 - v * w.2) - w.2 * (u * w'.1 - v * w'.2) := by
        rw [hδ]; ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hd' _)
    have hv : (m : ℤ) ∣ v * δ := by
      have : v * δ = w'.1 * (u * w.1 - v * w.2) - w.1 * (u * w'.1 - v * w'.2) := by
        rw [hδ]; ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hd' _)
    obtain ⟨x, y, hxy⟩ := huv
    have : δ = x * (u * δ) + y * (v * δ) := by
      calc δ = (x * u + y * v) * δ := by rw [hxy, one_mul]
        _ = _ := by ring
    rw [this]; exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)
  have hqm : ((q * m : ℕ) : ℤ) ∣ δ := by
    push_cast
    exact (Int.isCoprime_iff_gcd_eq_one.2 (by simpa using hmq.symm)).mul_dvd hq hm
  have hδ0 : δ = 0 := by
    by_contra h0
    have := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hqm)
    linarith
  exact eq_of_cross_eq_zero (Bq_nonneg hB).1 (Bq_nonneg hB).2 (Bq_nonneg hB').1
    (Bq_nonneg hB').2 hp hp' hδ0

/-- `5E_q² < 32 q m` once `m ≥ e^{4Λ̂}`. -/
theorem five_Efun_sq_lt (hP : P.Spec) (hL1 : 1 ≤ (P.Λ13h : ℝ)) {q m : ℕ} (hq : q.Prime)
    (hBq : P.B < q) (hqQ : q ≤ P.Q0) (hm : exp (4 * (P.Λ13h : ℝ)) ≤ m) :
    5 * (P.Efun q : ℤ) ^ 2 < 32 * (q * m : ℕ) := by
  set L := (P.Λ13h : ℝ) with hLdef
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hE := (Params.expWin_bounds (hP.E_win q hBq hqQ)).2
  have hsq : exp (log (sqrt q / 8) + 2 * L) = sqrt q / 8 * exp (2 * L) := by
    rw [exp_add, exp_log (by positivity)]
  rw [hsq] at hE
  have hsq2 : sqrt (q : ℝ) ^ 2 = q := sq_sqrt hq0.le
  have hE0 : (0 : ℝ) ≤ P.Efun q := by positivity
  have he4 : exp (2 * L) ^ 2 = exp (4 * L) := by rw [← exp_nat_mul]; ring_nf
  have hEsq : ((P.Efun q : ℝ)) ^ 2 ≤ 2 * (q * exp (4 * L) / 16) + 2 := by
    have := pow_le_pow_left₀ hE0 hE 2
    nlinarith [sq_nonneg (sqrt q / 8 * exp (2 * L) * 2 - 1)]
  have h1 : (1 : ℝ) ≤ q * exp (4 * L) := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
    nlinarith [one_le_exp (show 0 ≤ 4 * L by linarith)]
  have : (5 : ℝ) * (P.Efun q : ℝ) ^ 2 < 32 * (q * m) := by
    have : q * exp (4 * L) ≤ (q : ℝ) * m := mul_le_mul_of_nonneg_left hm hq0.le
    nlinarith
  exact_mod_cast this

end Params

/-- `ω(f) ≤ 5(ln N + 1)²/ln 2` for `f ∈ S_bad`. -/
theorem Params.omega_Sbad_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    ∀ f ∈ P.Sbad, (f.primeFactors.card : ℝ) ≤ 5 * (log P.N + 1) ^ 2 / log 2 := by
  intro f hf
  simp only [Params.Sbad, Finset.mem_biUnion, Finset.mem_filter, Fbad, Finset.mem_Ioc] at hf
  obtain ⟨k, -, ℓ, -, u₀, ⟨-, hadm⟩, ⟨hlo, hhi⟩, -⟩ := hf
  set y := P.ygrid k ℓ
  obtain ⟨hBy, hyQ, -, hucap, -, -⟩ := hadm
  have hlogN := hL.logN
  have hB1 : (1 : ℝ) ≤ P.B := by
    have := Params.B_ge hP hL
    have : (1 : ℕ) ≤ P.B := le_trans (by norm_num) this
    exact_mod_cast this
  have hy1 : (1 : ℝ) ≤ y := le_trans (one_le_rpow hB1 (by norm_num)) hBy
  have hf1 : 1 ≤ f := by omega
  -- `f ≤ x₁ = y^{u₀}`
  have hx1 : (1 : ℝ) ≤ (x1 y u₀ : ℝ) := by
    unfold x1; push_cast; exact one_le_pow₀ hy1
  have hfx : (f : ℝ) ≤ (x1 y u₀ : ℝ) := by
    have h1 : (f : ℝ) ≤ (QAP y u₀ : ℝ) := by exact_mod_cast hhi
    have h2 : (QAP y u₀ : ℝ) ≤ (x1 y u₀ : ℝ) ^ ((1 : ℝ) / 2) * (y : ℝ) ^ (-(1 : ℝ) / 16) :=
      Nat.floor_le (by positivity)
    have h3 : (y : ℝ) ^ (-(1 : ℝ) / 16) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hy1 (by norm_num)
    have h4 : (x1 y u₀ : ℝ) ^ ((1 : ℝ) / 2) ≤ (x1 y u₀ : ℝ) := by
      calc (x1 y u₀ : ℝ) ^ ((1 : ℝ) / 2) ≤ (x1 y u₀ : ℝ) ^ (1 : ℝ) :=
            rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = _ := rpow_one _
    have h5 : 0 ≤ (x1 y u₀ : ℝ) ^ ((1 : ℝ) / 2) := by positivity
    nlinarith
  have hω := card_primeFactors_mul_log_two_le f
  have hlogf : log (f : ℝ) ≤ u₀ * log (P.N : ℝ) := by
    have h1 : log (f : ℝ) ≤ log (x1 y u₀ : ℝ) :=
      log_le_log (by exact_mod_cast hf1) hfx
    have h2 : log (x1 y u₀ : ℝ) = u₀ * log (y : ℝ) := by unfold x1; push_cast; rw [log_pow]
    have hyN : (y : ℝ) ≤ P.N := by
      have : y ≤ P.N := hyQ.trans Params.Q0_le_N
      exact_mod_cast this
    have h3 : log (y : ℝ) ≤ log (P.N : ℝ) := log_le_log (by linarith) hyN
    have : (0 : ℝ) ≤ u₀ := by positivity
    nlinarith
  -- `u₀ ≤ u_cap ≤ 4 ln N + 5`
  have hΥ := abs_le.1 hP.Υh_near
  have hUl := Ups_le_log (le_trans (by linarith [Real.exp_one_lt_d9]) hlogN)
  have hU0 := hL.U
  have hucap : (u₀ : ℝ) ≤ 4 * log (P.N : ℝ) + 5 := by
    have h0 : (0 : ℚ) ≤ 4 * P.Υh := by
      have : (0 : ℝ) ≤ 4 * (P.Υh : ℝ) := by linarith
      exact_mod_cast this
    have h1 := Nat.ceil_lt_add_one h0
    have h2 : ((⌈4 * P.Υh⌉₊ : ℚ) : ℝ) < ((4 * P.Υh + 1 : ℚ) : ℝ) := by exact_mod_cast h1
    have h3 : (u₀ : ℝ) ≤ P.ucap := by exact_mod_cast hucap
    unfold Params.ucap at h3
    push_cast at h2 h3
    linarith
  have hl2 : (1 / 2 : ℝ) < log 2 := by have := log_two_gt_d9; linarith
  rw [le_div_iff₀ (by linarith)]
  have hl0 : 0 ≤ log (P.N : ℝ) := by linarith
  have : (u₀ : ℝ) * log (P.N : ℝ) ≤ (4 * log (P.N : ℝ) + 5) * log (P.N : ℝ) :=
    mul_le_mul_of_nonneg_right hucap hl0
  nlinarith

/-! ### Skeleton steps of Lemma 3.6(4) (Pass 1, D9) -/

/-- `|Λ_{q,r_q} ∩ B_q|_{prim} ≥ L_N(1/3, 3.99)` for non-skewed `(q, r_q)` (from L3.6(2)). -/
theorem Params.latBoxPrim_card_ge : EvParams fun P => ∀ q rq : ℕ, q.Prime → P.B < q →
    q ≤ P.Q0 → rq < q → P.NonSkewed q rq → L13 P.N 3.99 ≤ (P.latBoxPrim q rq).card := by
  obtain ⟨C, N₁, h1⟩ := lemma_3_6_2
  obtain ⟨N₂, h2⟩ := EvParams.of_eventually (Φ := fun P => 100 ≤ Lambda13 P.N ∧
      C * L13 P.N (-1 / 2) ≤ 1 / 2 ∧ 10 ^ 7 * exp 4 * L13 P.N 3.99 ≤ L13 P.N 4) (by
    filter_upwards [eventually_Lambda13_ge 100,
      eventually_polylog_L13_le C 0 (ε := 1 / 2) (η := 1 / 2) (by norm_num) (by norm_num),
      eventually_const_mul_L13_le (10 ^ 7 * exp 4) (a := 3.99) (b := 4) (by norm_num)]
      with N hΛ hC hK P hPN _
    subst hPN
    refine ⟨hΛ, ?_, hK⟩
    have e : (-1 / 2 : ℝ) = -(1 / 2) := by norm_num
    rw [e]; simpa using hC)
  refine ⟨max N₁ N₂, fun P hP hN q rq hqp hBq hqQ hrq hns => ?_⟩
  obtain ⟨hΛ, hC, hK⟩ := h2 P hP (le_trans (le_max_right _ _) hN)
  obtain ⟨-, -, h⟩ := h1 P hP (le_trans (le_max_left _ _) hN) q rq hqp hBq hqQ hrq hns
  have hΛh := abs_le.1 hP.Λ13h_near
  set L := (P.Λ13h : ℝ)
  set E := (P.Efun q : ℝ)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  -- `E ≥ √q e^{2L}/32`
  have hE := (Params.expWin_bounds (hP.E_win q hBq hqQ)).1
  have hsq : exp (log (sqrt q / 8) + 2 * L) = sqrt q / 8 * exp (2 * L) := by
    rw [exp_add, exp_log (by positivity)]
  rw [hsq] at hE
  have hsq1 : 1 ≤ sqrt (q : ℝ) := by
    rw [show (1 : ℝ) = sqrt 1 by simp]
    exact sqrt_le_sqrt (by exact_mod_cast hqp.one_lt.le)
  have he2 : 32 ≤ exp (2 * L) := by
    linarith [add_one_le_exp (2 * L)]
  have hE' : sqrt q * exp (2 * L) / 32 ≤ E := by nlinarith
  have hEsq : q * exp (4 * L) / 1024 ≤ E ^ 2 := by
    have h0 : 0 ≤ sqrt q * exp (2 * L) / 32 := by positivity
    have := pow_le_pow_left₀ h0 hE' 2
    have e1 : (sqrt q * exp (2 * L) / 32) ^ 2 = q * exp (4 * L) / 1024 := by
      rw [div_pow, mul_pow, sq_sqrt hq0.le, ← exp_nat_mul]; ring_nf
    linarith
  -- the count
  set A := ((P.latBoxPrim q rq).card : ℝ)
  set Y := 6 / π ^ 2 * E ^ 2 / (32 * q)
  have hY : 0 < Y := by
    have : 0 < E ^ 2 := lt_of_lt_of_le (by positivity) hEsq
    positivity
  have hAY : Y / 2 ≤ A := by
    have h' := (abs_le.1 h).1
    rw [le_sub_iff_add_le, le_div_iff₀ hY] at h'
    nlinarith
  have hpi : π ^ 2 < 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hY' : 3 * exp (4 * L) / (160 * 1024) ≤ Y := by
    have hpi0 : 0 < π ^ 2 := by positivity
    have e : Y = (6 * E ^ 2) / (π ^ 2 * (32 * q)) := by
      simp only [Y]; field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have : 3 * exp (4 * L) / (160 * 1024) * (π ^ 2 * (32 * q)) ≤
        3 * exp (4 * L) / (160 * 1024) * (10 * (32 * q)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith
  have hL4 : exp (-4) * L13 P.N 4 ≤ exp (4 * L) := by
    unfold L13; rw [← exp_add, exp_le_exp]; linarith
  have he4 : 0 < exp (4 : ℝ) := exp_pos _
  have hK' : 10 ^ 7 * L13 P.N 3.99 ≤ exp (-4) * L13 P.N 4 := by
    rw [exp_neg, ← div_eq_inv_mul, le_div_iff₀ he4]; linarith
  have hL0 : 0 ≤ L13 P.N 3.99 := (exp_pos _).le
  nlinarith


/-- **L3.6(4) step (size of `A₀`)** (`paper.txt:2128`): by (2), `|A₀| ≥ E_q²/(60q) ≥
L_N(1/3,3.99)`. -/
theorem lemma_3_6_4_step_A0 : EvParams fun P => ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
    L13 P.N 3.99 ≤ (P.latBoxPrim D.q D.rq).card :=
  Params.latBoxPrim_card_ge.mono fun _ _ h _ _ _ hD =>
    h _ _ hD.2.1 hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2.2.1 hD.2.2.2.2.2.2.1

open Classical in
/-- **L3.6(4) step (coprimality to `N`)** (`paper.txt:2145–2146`): each prime `p ∣ N` has
`p > B > H₀ > E_q²/q`, so by (3.2) it deletes at most one point; `ω(N) ≤ log₂ N`. -/
theorem lemma_3_6_4_step_N : EvParams fun P => ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
    (((P.latBoxPrim D.q D.rq).filter fun w => ¬ P.CondN g₀ g₁ w).card : ℝ) ≤
      log P.N / log 2 := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_Lambda13_ge 10] with N hΛ P hPN hP g₀ g₁ D hD
  subst hPN
  obtain ⟨hbase, hqp, hBq, hqQ, hqexc, -, -⟩ := hD
  obtain ⟨hbase_nodiv, -, -, -, -, -, hcopN⟩ := hbase
  have hΛh := abs_le.1 hP.Λ13h_near
  set L := (P.Λ13h : ℝ) with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hN0 : P.N ≠ 0 := by have := hP.four_le_N; omega
  -- `q ∤ N`
  have hqN : ¬ D.q ∣ P.N := by
    intro h; apply hqexc
    simp only [Params.Qexc, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hBq, hqQ⟩, hqp, Or.inl h⟩
  -- size: `5E² < 32 q p` for every prime `p > B`
  have hq0 : (0 : ℝ) < D.q := by exact_mod_cast hqp.pos
  have hE := (Params.expWin_bounds (hP.E_win D.q hBq hqQ)).2
  have hBw := (Params.expWin_bounds hP.B_win).1
  have hsq : exp (log (sqrt D.q / 8) + 2 * L) = sqrt D.q / 8 * exp (2 * L) := by
    rw [exp_add, exp_log (by positivity)]
  rw [hsq] at hE
  have hbig : ∀ p : ℕ, P.B < p → 5 * (P.Efun D.q : ℤ) ^ 2 < 32 * (D.q * p : ℕ) := by
    intro p hp
    have hpB : (P.B : ℝ) + 1 ≤ p := by exact_mod_cast hp
    have e4 : exp (4 * L) ≤ (P.B : ℝ) := by
      have : exp (4 * L) * 2 + 2 ≤ exp (18 * L) := by
        have h14 : exp (18 * L) = exp (4 * L) * exp (14 * L) := by rw [← exp_add]; ring_nf
        have : 4 ≤ exp (14 * L) := by linarith [add_one_le_exp (14 * L)]
        have : 1 ≤ exp (4 * L) := one_le_exp (by linarith)
        nlinarith
      linarith
    have hsq2 : sqrt (D.q : ℝ) ^ 2 = D.q := sq_sqrt hq0.le
    have hE0 : (0 : ℝ) ≤ P.Efun D.q := by positivity
    have he4 : exp (2 * L) ^ 2 = exp (4 * L) := by rw [← exp_nat_mul]; ring_nf
    have hEsq : ((P.Efun D.q : ℝ)) ^ 2 ≤ 2 * (D.q * exp (4 * L) / 16) + 2 := by
      have := pow_le_pow_left₀ hE0 hE 2
      nlinarith [sq_nonneg (sqrt D.q / 8 * exp (2 * L) * 2 - 1)]
    have h1 : (1 : ℝ) ≤ D.q * exp (4 * L) := by
      have : (1 : ℝ) ≤ D.q := by exact_mod_cast hqp.one_lt.le
      nlinarith [one_le_exp (show 0 ≤ 4 * L by linarith)]
    have : (5 : ℝ) * (P.Efun D.q : ℝ) ^ 2 < 32 * (D.q * p) := by
      have : D.q * exp (4 * L) ≤ (D.q : ℝ) * p := by
        apply mul_le_mul_of_nonneg_left _ hq0.le; linarith
      nlinarith
    exact_mod_cast this
  -- injection into the prime factors of `N`
  set F := (P.latBoxPrim D.q D.rq).filter fun w => ¬ P.CondN g₀ g₁ w
  have hpick : ∀ w ∈ F, ∃ p ∈ P.N.primeFactors, (p : ℤ) ∣ w.1 * g₁ - w.2 * g₀ := by
    intro w hw
    have hg := (Finset.mem_filter.1 hw).2
    simp only [Params.CondN] at hg
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
    have hpz : (p : ℤ) ∣ ((Int.gcd (w.1 * g₁ - w.2 * g₀) P.N : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 hpg
    have h1 : (p : ℤ) ∣ w.1 * g₁ - w.2 * g₀ := hpz.trans (Int.gcd_dvd_left _ _)
    have h2 : p ∣ P.N := Int.natCast_dvd_natCast.1 (hpz.trans (Int.gcd_dvd_right _ _))
    exact ⟨p, Nat.mem_primeFactors.2 ⟨hp, h2, hN0⟩, h1⟩
  choose! pk hpk using hpick
  have hinj : Set.InjOn pk F := by
    intro w hw w' hw' heq
    have hw0 := (Finset.mem_filter.1 hw).1
    have hw0' := (Finset.mem_filter.1 hw').1
    obtain ⟨hpm, hpd⟩ := hpk w hw
    obtain ⟨hpm', hpd'⟩ := hpk w' hw'
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hpN := Nat.dvd_of_mem_primeFactors hpm
    have hpB : P.B < pk w := hbase_nodiv _ hpp hpN
    have hmq : Nat.Coprime (pk w) D.q :=
      (Nat.coprime_primes hpp hqp).2 (fun h => hqN (h ▸ hpN))
    have hmg : Nat.Coprime (pk w) g₁ := by
      refine (Nat.Prime.coprime_iff_not_dvd hpp).2 fun h => ?_
      have h1 : pk w ∣ Nat.gcd (g₀ * g₁) P.N := Nat.dvd_gcd (dvd_mul_of_dvd_right h g₀) hpN
      rw [hcopN] at h1
      exact hpp.one_lt.ne' (Nat.dvd_one.1 h1)
    rw [heq] at hpd
    rw [← heq] at hpd'
    exact Params.latBoxPrim_eq_of_dvd hw0 hw0' hmq hmg (by rwa [heq]) hpd' (hbig _ hpB)
  have hcard : F.card ≤ P.N.primeFactors.card :=
    Finset.card_le_card_of_injOn pk (fun w hw => (hpk w hw).1) hinj
  have hω := card_primeFactors_mul_log_two_le P.N
  have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  rw [le_div_iff₀ hl2]
  have : (F.card : ℝ) ≤ P.N.primeFactors.card := by exact_mod_cast hcard
  nlinarith


/-! ### Slope-separation counting (first half of (3.2), strips and wedges) -/

/-- Separated reals in an interval: at most `1 + len/δ` of them. -/
theorem sep_card_le {α : Type*} (S : Finset α) (t : α → ℝ) (lo len δ : ℝ) (hlen : 0 ≤ len)
    (hδ : 0 < δ) (hmem : ∀ x ∈ S, lo ≤ t x ∧ t x ≤ lo + len)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |t x - t y|) :
    (S.card : ℝ) ≤ 1 + len / δ := by
  classical
  have hmaps : ∀ x ∈ S, ⌊(t x - lo) / δ⌋₊ ∈ Finset.range (⌊len / δ⌋₊ + 1) := by
    intro x hx
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    have := (hmem x hx).2
    exact div_le_div_of_nonneg_right (by linarith) hδ.le
  have hinj : Set.InjOn (fun x => ⌊(t x - lo) / δ⌋₊) (S : Set α) := by
    intro x hx y hy hxy
    by_contra hne
    have hxy' : ⌊(t x - lo) / δ⌋₊ = ⌊(t y - lo) / δ⌋₊ := hxy
    have hs := hsep x hx y hy hne
    have hx0 : 0 ≤ (t x - lo) / δ := div_nonneg (by linarith [(hmem x hx).1]) hδ.le
    have hy0 : 0 ≤ (t y - lo) / δ := div_nonneg (by linarith [(hmem y hy).1]) hδ.le
    have h1 := Nat.floor_le hx0
    have h2 := Nat.lt_floor_add_one ((t x - lo) / δ)
    have h3 := Nat.floor_le hy0
    have h4 := Nat.lt_floor_add_one ((t y - lo) / δ)
    rw [hxy'] at h1 h2
    have h5 : |(t x - lo) / δ - (t y - lo) / δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have h6 : (t x - lo) / δ - (t y - lo) / δ = (t x - t y) / δ := by ring
    rw [h6, abs_div, abs_of_pos hδ, div_lt_one hδ] at h5
    linarith
  have hc := Finset.card_le_card_of_injOn (fun x => ⌊(t x - lo) / δ⌋₊)
    (fun x hx => hmaps x hx) hinj
  rw [Finset.card_range] at hc
  have hfl : (⌊len / δ⌋₊ : ℝ) ≤ len / δ := Nat.floor_le (div_nonneg hlen hδ.le)
  have : (S.card : ℝ) ≤ ⌊len / δ⌋₊ + 1 := by exact_mod_cast hc
  linarith

namespace Params

variable {P : Params}

theorem Bq_bounds {q : ℕ} {w : ℤ × ℤ} (hw : w ∈ P.Bq q) :
    3 * (P.Efun q : ℤ) ≤ 4 * w.1 ∧ w.1 ≤ (P.Efun q : ℤ) ∧ (P.Efun q : ℤ) ≤ 8 * w.2 ∧
      4 * w.2 ≤ (P.Efun q : ℤ) := by
  simp only [Bq, Finset.mem_product, Finset.mem_Icc, Int.ceil_le, Int.le_floor] at hw
  obtain ⟨⟨ha1, ha2⟩, hb1, hb2⟩ := hw
  have qa1 : 3 * (P.Efun q : ℚ) ≤ 4 * (w.1 : ℚ) := by linarith
  have qb1 : (P.Efun q : ℚ) ≤ 8 * (w.2 : ℚ) := by linarith
  have qb2 : 4 * (w.2 : ℚ) ≤ (P.Efun q : ℚ) := by linarith
  exact ⟨by exact_mod_cast qa1, ha2, by exact_mod_cast qb1, by exact_mod_cast qb2⟩

theorem Bq_bounds_real {q : ℕ} {w : ℤ × ℤ} (hw : w ∈ P.Bq q) :
    3 * (P.Efun q : ℝ) ≤ 4 * (w.1 : ℝ) ∧ (w.1 : ℝ) ≤ (P.Efun q : ℝ) ∧
      (P.Efun q : ℝ) ≤ 8 * (w.2 : ℝ) ∧ 4 * (w.2 : ℝ) ≤ (P.Efun q : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := Bq_bounds hw
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩

theorem mem_latBoxPrim {q rq : ℕ} {w : ℤ × ℤ} (h : w ∈ P.latBoxPrim q rq) :
    w ∈ P.Bq q ∧ InLam q rq w ∧ Int.gcd w.1 w.2 = 1 := by
  simp only [latBoxPrim, latBox, Finset.mem_filter] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem Efun_pos_of_mem {q rq : ℕ} {w : ℤ × ℤ} (hw : w ∈ P.latBoxPrim q rq) : 0 < P.Efun q := by
  obtain ⟨hB, -, hg⟩ := mem_latBoxPrim hw
  obtain ⟨h1, h2, h3, h4⟩ := Bq_bounds hB
  obtain ⟨n1, n2⟩ := Bq_nonneg hB
  by_contra h0
  have hE : P.Efun q = 0 := Nat.eq_zero_of_not_pos h0
  have e1 : w.1 = 0 := by omega
  have e2 : w.2 = 0 := by omega
  rw [e1, e2] at hg
  simp at hg

/-- `q ∣ b'a − ba'` for two points of `Λ_{q,r_q}`. -/
theorem q_dvd_cross {q rq : ℕ} {w w' : ℤ × ℤ} (hw : w ∈ P.latBoxPrim q rq)
    (hw' : w' ∈ P.latBoxPrim q rq) : (q : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1 := by
  obtain ⟨-, ⟨k, hk⟩, -⟩ := mem_latBoxPrim hw
  obtain ⟨-, ⟨k', hk'⟩, -⟩ := mem_latBoxPrim hw'
  exact ⟨w'.2 * k - w.2 * k', by linear_combination w'.2 * hk - w.2 * hk'⟩

/-- Distinct primitive points of the box are not proportional. -/
theorem cross_ne_zero {q rq : ℕ} {w w' : ℤ × ℤ} (hw : w ∈ P.latBoxPrim q rq)
    (hw' : w' ∈ P.latBoxPrim q rq) (hne : w ≠ w') : w'.2 * w.1 - w.2 * w'.1 ≠ 0 := by
  intro h
  obtain ⟨hB, -, hp⟩ := mem_latBoxPrim hw
  obtain ⟨hB', -, hp'⟩ := mem_latBoxPrim hw'
  exact hne (eq_of_cross_eq_zero (Bq_nonneg hB).1 (Bq_nonneg hB).2 (Bq_nonneg hB').1
    (Bq_nonneg hB').2 hp hp' h)

theorem cross_real_ge {q rq : ℕ} {w w' : ℤ × ℤ} (hw : w ∈ P.latBoxPrim q rq)
    (hw' : w' ∈ P.latBoxPrim q rq) (hne : w ≠ w') (D : ℕ)
    (hd : (D : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1) :
    (D : ℝ) ≤ |(w'.2 : ℝ) * w.1 - w.2 * w'.1| := by
  have hc := cross_ne_zero hw hw' hne
  have hle : (D : ℤ) ≤ |w'.2 * w.1 - w.2 * w'.1| :=
    Int.le_of_dvd (abs_pos.2 hc) ((dvd_abs _ _).2 hd)
  have : ((D : ℤ) : ℝ) ≤ ((|w'.2 * w.1 - w.2 * w'.1| : ℤ) : ℝ) := by exact_mod_cast hle
  simpa [Int.cast_abs] using this

/-- (3.2), first half, in the form used here: a set of primitive points of `Λ_{q,r_q} ∩ B_q`
whose pairwise determinants are divisible by `D` has at most `1 + 5E_q²/(24 D)` elements. -/
theorem box_count_dvd {q rq : ℕ} (S : Finset (ℤ × ℤ)) (hS : S ⊆ P.latBoxPrim q rq) (D : ℕ)
    (hD : 0 < D) (hdv : ∀ w ∈ S, ∀ w' ∈ S, (D : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1) :
    (S.card : ℝ) ≤ 1 + 5 / 24 * (P.Efun q : ℝ) ^ 2 / D := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨w0, hw0⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ 5 / 24 * (P.Efun q : ℝ) ^ 2 / D := by positivity
    linarith
  have hE : (0 : ℝ) < (P.Efun q : ℝ) := by exact_mod_cast Efun_pos_of_mem (hS hw0)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hbd : ∀ w ∈ S, 3 * (P.Efun q : ℝ) ≤ 4 * (w.1 : ℝ) ∧ (w.1 : ℝ) ≤ (P.Efun q : ℝ) ∧
      (P.Efun q : ℝ) ≤ 8 * (w.2 : ℝ) ∧ 4 * (w.2 : ℝ) ≤ (P.Efun q : ℝ) :=
    fun w hw => Bq_bounds_real (mem_latBoxPrim (hS hw)).1
  have hpos : ∀ w ∈ S, (0 : ℝ) < w.1 := fun w hw => by linarith [(hbd w hw).1]
  have hE2 : (0 : ℝ) < (P.Efun q : ℝ) ^ 2 := pow_pos hE 2
  refine le_trans (sep_card_le S (fun w => (w.2 : ℝ) / w.1) (1 / 8) (5 / 24)
    ((D : ℝ) / (P.Efun q : ℝ) ^ 2) (by norm_num) (div_pos hD' hE2) ?_ ?_)
    (le_of_eq (by rw [div_div_eq_mul_div]))
  · intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := hbd w hw
    have ha := hpos w hw
    constructor
    · show 1 / 8 ≤ (w.2 : ℝ) / w.1
      rw [le_div_iff₀ ha]; linarith
    · show (w.2 : ℝ) / w.1 ≤ 1 / 8 + 5 / 24
      rw [div_le_iff₀ ha]; linarith
  · intro w hw w' hw' hne
    show (D : ℝ) / (P.Efun q : ℝ) ^ 2 ≤ |(w.2 : ℝ) / w.1 - (w'.2 : ℝ) / w'.1|
    obtain ⟨h1, h2, h3, h4⟩ := hbd w hw
    obtain ⟨h1', h2', h3', h4'⟩ := hbd w' hw'
    have ha := hpos w hw
    have ha' := hpos w' hw'
    have hc := cross_real_ge (hS hw) (hS hw') hne D (hdv w hw w' hw')
    have e : (w.2 : ℝ) / w.1 - (w'.2 : ℝ) / w'.1 =
        -((w'.2 : ℝ) * w.1 - w.2 * w'.1) / (w.1 * w'.1) := by
      rw [div_sub_div _ _ ha.ne' ha'.ne']; ring
    rw [e, abs_div, abs_neg, abs_of_pos (mul_pos ha ha'), le_div_iff₀ (mul_pos ha ha')]
    have hmm : (w.1 : ℝ) * w'.1 ≤ (P.Efun q : ℝ) ^ 2 := by
      calc (w.1 : ℝ) * w'.1 ≤ (P.Efun q : ℝ) * (P.Efun q : ℝ) := mul_le_mul h2 h2' ha'.le hE.le
        _ = (P.Efun q : ℝ) ^ 2 := (sq _).symm
    calc (D : ℝ) / (P.Efun q : ℝ) ^ 2 * (w.1 * w'.1)
        ≤ (D : ℝ) / (P.Efun q : ℝ) ^ 2 * (P.Efun q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hmm (div_pos hD' hE2).le
      _ = D := div_mul_cancel₀ _ hE2.ne'
      _ ≤ _ := hc

/-- Points of `Λ_{q,r_q} ∩ B_q` in a strip `|a − c b| < δ₀`: at most `1 + δ₀E_q/q`. -/
theorem strip_count {q rq : ℕ} (hq : 0 < q) (S : Finset (ℤ × ℤ)) (hS : S ⊆ P.latBoxPrim q rq)
    (c δ0 : ℝ) (hδ0 : 0 ≤ δ0) (hstrip : ∀ w ∈ S, |(w.1 : ℝ) - c * w.2| < δ0) :
    (S.card : ℝ) ≤ 1 + δ0 * (P.Efun q : ℝ) / q := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨w0, hw0⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ δ0 * (P.Efun q : ℝ) / q :=
      div_nonneg (mul_nonneg hδ0 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    linarith
  have hE : (0 : ℝ) < (P.Efun q : ℝ) := by exact_mod_cast Efun_pos_of_mem (hS hw0)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hbd : ∀ w ∈ S, 3 * (P.Efun q : ℝ) ≤ 4 * (w.1 : ℝ) ∧ (w.1 : ℝ) ≤ (P.Efun q : ℝ) ∧
      (P.Efun q : ℝ) ≤ 8 * (w.2 : ℝ) ∧ 4 * (w.2 : ℝ) ≤ (P.Efun q : ℝ) :=
    fun w hw => Bq_bounds_real (mem_latBoxPrim (hS hw)).1
  have hpos : ∀ w ∈ S, (0 : ℝ) < w.2 := fun w hw => by linarith [(hbd w hw).2.2.1]
  have hE2 : (0 : ℝ) < (P.Efun q : ℝ) ^ 2 := pow_pos hE 2
  refine le_trans (sep_card_le S (fun w => (w.1 : ℝ) / w.2) (c - 8 * δ0 / (P.Efun q : ℝ))
    (16 * δ0 / (P.Efun q : ℝ)) (16 * q / (P.Efun q : ℝ) ^ 2)
    (div_nonneg (mul_nonneg (by norm_num) hδ0) hE.le) (div_pos (mul_pos (by norm_num) hq') hE2)
    ?_ ?_) (le_of_eq ?_)
  · intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := hbd w hw
    have hb := hpos w hw
    have hs := abs_lt.1 (hstrip w hw)
    have hk : δ0 ≤ 8 * δ0 * (w.2 : ℝ) / (P.Efun q : ℝ) := by
      rw [le_div_iff₀ hE]
      nlinarith [mul_nonneg hδ0 (sub_nonneg.2 h3)]
    have e1 : (c - 8 * δ0 / (P.Efun q : ℝ)) * (w.2 : ℝ) =
        c * w.2 - 8 * δ0 * (w.2 : ℝ) / (P.Efun q : ℝ) := by ring
    have e2 : (c - 8 * δ0 / (P.Efun q : ℝ) + 16 * δ0 / (P.Efun q : ℝ)) * (w.2 : ℝ) =
        c * w.2 + 8 * δ0 * (w.2 : ℝ) / (P.Efun q : ℝ) := by ring
    constructor
    · show c - 8 * δ0 / (P.Efun q : ℝ) ≤ (w.1 : ℝ) / w.2
      rw [le_div_iff₀ hb, e1]; linarith
    · show (w.1 : ℝ) / w.2 ≤ c - 8 * δ0 / (P.Efun q : ℝ) + 16 * δ0 / (P.Efun q : ℝ)
      rw [div_le_iff₀ hb, e2]; linarith
  · intro w hw w' hw' hne
    show 16 * (q : ℝ) / (P.Efun q : ℝ) ^ 2 ≤ |(w.1 : ℝ) / w.2 - (w'.1 : ℝ) / w'.2|
    obtain ⟨h1, h2, h3, h4⟩ := hbd w hw
    obtain ⟨h1', h2', h3', h4'⟩ := hbd w' hw'
    have hb := hpos w hw
    have hb' := hpos w' hw'
    have hc := cross_real_ge (hS hw) (hS hw') hne q (q_dvd_cross (hS hw) (hS hw'))
    have e : (w.1 : ℝ) / w.2 - (w'.1 : ℝ) / w'.2 =
        ((w'.2 : ℝ) * w.1 - w.2 * w'.1) / (w.2 * w'.2) := by
      rw [div_sub_div _ _ hb.ne' hb'.ne']; ring
    rw [e, abs_div, abs_of_pos (mul_pos hb hb'), le_div_iff₀ (mul_pos hb hb')]
    have hmm : 16 * ((w.2 : ℝ) * w'.2) ≤ (P.Efun q : ℝ) ^ 2 := by
      have := mul_le_mul h4 h4' (by linarith) hE.le
      nlinarith
    calc 16 * (q : ℝ) / (P.Efun q : ℝ) ^ 2 * (w.2 * w'.2)
        = (q : ℝ) / (P.Efun q : ℝ) ^ 2 * (16 * ((w.2 : ℝ) * w'.2)) := by ring
      _ ≤ (q : ℝ) / (P.Efun q : ℝ) ^ 2 * (P.Efun q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hmm (div_pos hq' hE2).le
      _ = q := div_mul_cancel₀ _ hE2.ne'
      _ ≤ _ := hc
  · have h1 : (P.Efun q : ℝ) ≠ 0 := hE.ne'
    have h2 : (q : ℝ) ≠ 0 := hq'.ne'
    first | (field_simp; done) | (field_simp; ring)

/-- Points `w₁` of the box with `|b₂a₁ − a₂b₁| < η` for a fixed `w₂`: at most `1 + 32η/(9q)`. -/
theorem wedge_count {q rq : ℕ} (hq : 0 < q) (S : Finset (ℤ × ℤ)) (hS : S ⊆ P.latBoxPrim q rq)
    {w2 : ℤ × ℤ} (hw2 : w2 ∈ P.latBoxPrim q rq) (η : ℝ) (hη : 0 ≤ η)
    (hsm : ∀ w ∈ S, |(w2.2 : ℝ) * w.1 - w.2 * w2.1| < η) :
    (S.card : ℝ) ≤ 1 + 32 * η / (9 * q) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨w0, hw0⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ 32 * η / (9 * (q : ℝ)) := by positivity
    linarith
  have hE : (0 : ℝ) < (P.Efun q : ℝ) := by exact_mod_cast Efun_pos_of_mem (hS hw0)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hbd : ∀ w ∈ insert w2 S, 3 * (P.Efun q : ℝ) ≤ 4 * (w.1 : ℝ) ∧
      (w.1 : ℝ) ≤ (P.Efun q : ℝ) ∧
      (P.Efun q : ℝ) ≤ 8 * (w.2 : ℝ) ∧ 4 * (w.2 : ℝ) ≤ (P.Efun q : ℝ) := by
    intro w hw
    rcases Finset.mem_insert.1 hw with h | hw
    · rw [h]; exact Bq_bounds_real (mem_latBoxPrim hw2).1
    · exact Bq_bounds_real (mem_latBoxPrim (hS hw)).1
  have hE2 : (0 : ℝ) < (P.Efun q : ℝ) ^ 2 := pow_pos hE 2
  have hpos : ∀ w ∈ insert w2 S, (0 : ℝ) < w.1 := fun w hw => by linarith [(hbd w hw).1]
  have hw2m : w2 ∈ insert w2 S := Finset.mem_insert_self _ _
  have ha2 := hpos w2 hw2m
  refine le_trans (sep_card_le S (fun w => (w.2 : ℝ) / w.1)
    ((w2.2 : ℝ) / w2.1 - 16 * η / (9 * (P.Efun q : ℝ) ^ 2))
    (32 * η / (9 * (P.Efun q : ℝ) ^ 2)) ((q : ℝ) / (P.Efun q : ℝ) ^ 2)
    (div_nonneg (mul_nonneg (by norm_num) hη) (by positivity)) (div_pos hq' hE2) ?_ ?_)
    (le_of_eq ?_)
  · intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := hbd w (Finset.mem_insert_of_mem hw)
    obtain ⟨g1, g2, g3, g4⟩ := hbd w2 hw2m
    have ha := hpos w (Finset.mem_insert_of_mem hw)
    have hs := hsm w hw
    have e : (w.2 : ℝ) / w.1 - (w2.2 : ℝ) / w2.1 =
        -((w2.2 : ℝ) * w.1 - w.2 * w2.1) / (w.1 * w2.1) := by
      rw [div_sub_div _ _ ha.ne' ha2.ne']; ring
    have hprod : 9 * (P.Efun q : ℝ) ^ 2 ≤ 16 * ((w.1 : ℝ) * w2.1) := by
      have := mul_le_mul h1 g1 (by linarith) (by linarith)
      nlinarith
    have hη' : η ≤ 16 * η / (9 * (P.Efun q : ℝ) ^ 2) * ((w.1 : ℝ) * w2.1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hprod hη]
    have hbound : |(w.2 : ℝ) / w.1 - (w2.2 : ℝ) / w2.1| ≤ 16 * η / (9 * (P.Efun q : ℝ) ^ 2) := by
      rw [e, abs_div, abs_neg, abs_of_pos (mul_pos ha ha2), div_le_iff₀ (mul_pos ha ha2)]
      linarith
    have hb := abs_le.1 hbound
    constructor
    · show (w2.2 : ℝ) / w2.1 - 16 * η / (9 * (P.Efun q : ℝ) ^ 2) ≤ (w.2 : ℝ) / w.1
      linarith
    · show (w.2 : ℝ) / w.1 ≤ (w2.2 : ℝ) / w2.1 - 16 * η / (9 * (P.Efun q : ℝ) ^ 2) +
        32 * η / (9 * (P.Efun q : ℝ) ^ 2)
      have : (w2.2 : ℝ) / w2.1 - 16 * η / (9 * (P.Efun q : ℝ) ^ 2) +
          32 * η / (9 * (P.Efun q : ℝ) ^ 2) =
          (w2.2 : ℝ) / w2.1 + 16 * η / (9 * (P.Efun q : ℝ) ^ 2) := by ring
      rw [this]; linarith
  · intro w hw w' hw' hne
    show (q : ℝ) / (P.Efun q : ℝ) ^ 2 ≤ |(w.2 : ℝ) / w.1 - (w'.2 : ℝ) / w'.1|
    obtain ⟨h1, h2, h3, h4⟩ := hbd w (Finset.mem_insert_of_mem hw)
    obtain ⟨h1', h2', h3', h4'⟩ := hbd w' (Finset.mem_insert_of_mem hw')
    have ha := hpos w (Finset.mem_insert_of_mem hw)
    have ha' := hpos w' (Finset.mem_insert_of_mem hw')
    have hc := cross_real_ge (hS hw) (hS hw') hne q (q_dvd_cross (hS hw) (hS hw'))
    have e : (w.2 : ℝ) / w.1 - (w'.2 : ℝ) / w'.1 =
        -((w'.2 : ℝ) * w.1 - w.2 * w'.1) / (w.1 * w'.1) := by
      rw [div_sub_div _ _ ha.ne' ha'.ne']; ring
    rw [e, abs_div, abs_neg, abs_of_pos (mul_pos ha ha'), le_div_iff₀ (mul_pos ha ha')]
    have hmm : (w.1 : ℝ) * w'.1 ≤ (P.Efun q : ℝ) ^ 2 := by
      calc (w.1 : ℝ) * w'.1 ≤ (P.Efun q : ℝ) * (P.Efun q : ℝ) := mul_le_mul h2 h2' ha'.le hE.le
        _ = (P.Efun q : ℝ) ^ 2 := (sq _).symm
    calc (q : ℝ) / (P.Efun q : ℝ) ^ 2 * (w.1 * w'.1)
        ≤ (q : ℝ) / (P.Efun q : ℝ) ^ 2 * (P.Efun q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hmm (div_pos hq' hE2).le
      _ = q := div_mul_cancel₀ _ hE2.ne'
      _ ≤ _ := hc
  · have h1 : (P.Efun q : ℝ) ≠ 0 := hE.ne'
    have h2 : (q : ℝ) ≠ 0 := hq'.ne'
    first | (field_simp; done) | (field_simp; ring)

end Params
/-! ### Numerical inputs for the point-deletion steps -/

/-- `8000 x ≤ e^{x²/2}` for `x ≥ 105`. -/
theorem eight_thousand_le_exp {x : ℝ} (hx : 105 ≤ x) : 8000 * x ≤ exp ((1 / 2) * x ^ 2) := by
  have h := Real.pow_div_factorial_le_exp ((1 / 2) * x ^ 2) (by positivity) 2
  have h3 : (105 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
  have hx0 : 0 ≤ x := by linarith
  have e : ((1 / 2) * x ^ 2) ^ 2 / (Nat.factorial 2 : ℝ) = x * x ^ 3 / 8 := by
    rw [Nat.factorial_two]; push_cast; ring
  rw [e] at h
  have : 8000 * x ≤ x * x ^ 3 / 8 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith [mul_le_mul_of_nonneg_left h3 hx0]
  linarith

/-- `M_wed ≥ e^{44.5 (ln ln N)²}/4`. -/
theorem Params.Mwed_ge {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    exp ((89 / 2) * log (log (P.N : ℝ)) ^ 2) / 4 ≤ P.Mwed := by
  have hw := (Params.expWin_bounds hP.Mwed_win).1
  have hx := hL.loglog
  have herr := abs_le.1 hP.L2h_err
  have hε : (2 : ℝ)⁻¹ ^ 25 ≤ 1 / 10 ^ 7 := by norm_num
  have hy1 : log (log (P.N : ℝ)) - 1 / 10 ^ 7 ≤ (P.L2h : ℝ) := by linarith [herr.1]
  have h0 : 0 ≤ log (log (P.N : ℝ)) - 1 / 10 ^ 7 := by linarith
  have hy2 : (log (log (P.N : ℝ)) - 1 / 10 ^ 7) ^ 2 ≤ (P.L2h : ℝ) ^ 2 :=
    pow_le_pow_left₀ h0 hy1 2
  have hy3 : (99 / 100) * log (log (P.N : ℝ)) ^ 2 ≤ (P.L2h : ℝ) ^ 2 := by nlinarith
  have h45 : (89 / 2) * log (log (P.N : ℝ)) ^ 2 ≤ 45 * (P.L2h : ℝ) ^ 2 := by nlinarith
  have he : exp ((89 / 2) * log (log (P.N : ℝ)) ^ 2) ≤ exp (45 * (P.L2h : ℝ) ^ 2) :=
    exp_le_exp.2 h45
  have hx2 : (105 : ℝ) ^ 2 ≤ log (log (P.N : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
  have h1 : (4 : ℝ) ≤ exp ((89 / 2) * log (log (P.N : ℝ)) ^ 2) := by
    nlinarith [add_one_le_exp ((89 / 2) * log (log (P.N : ℝ)) ^ 2)]
  linarith

/-- `|Λ_{q,r_q} ∩ B_q|_{prim} ≥ E_q²/(110 q)` for non-skewed `(q, r_q)` (from L3.6(2)). -/
theorem Params.latBoxPrim_card_ge_E : EvParams fun P => ∀ q rq : ℕ, q.Prime → P.B < q →
    q ≤ P.Q0 → rq < q → P.NonSkewed q rq →
    (P.Efun q : ℝ) ^ 2 / (110 * q) ≤ (P.latBoxPrim q rq).card := by
  obtain ⟨C, N₁, h1⟩ := lemma_3_6_2
  obtain ⟨N₂, h2⟩ := EvParams.of_eventually (Φ := fun P => C * L13 P.N (-1 / 2) ≤ 1 / 2) (by
    filter_upwards [eventually_polylog_L13_le C 0 (ε := 1 / 2) (η := 1 / 2) (by norm_num)
      (by norm_num)] with N hC P hPN _
    subst hPN
    have e : (-1 / 2 : ℝ) = -(1 / 2) := by norm_num
    rw [e]; simpa using hC)
  refine ⟨max N₁ N₂, fun P hP hN q rq hqp hBq hqQ hrq hns => ?_⟩
  have hC := h2 P hP (le_trans (le_max_right _ _) hN)
  obtain ⟨-, -, h⟩ := h1 P hP (le_trans (le_max_left _ _) hN) q rq hqp hBq hqQ hrq hns
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hE0 : (0 : ℝ) ≤ (P.Efun q : ℝ) := Nat.cast_nonneg _
  have hpi : π ^ 2 < 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hpi0 : π ≠ 0 := pi_ne_zero
  rcases hE0.eq_or_lt with hE | hE
  · rw [← hE]
    calc (0 : ℝ) ^ 2 / (110 * q) = 0 := by simp
      _ ≤ _ := Nat.cast_nonneg _
  · set Y := 6 / π ^ 2 * (P.Efun q : ℝ) ^ 2 / (32 * q) with hYdef
    have hY : 0 < Y := by positivity
    have h' := (abs_le.1 h).1
    have h'' : 1 / 2 ≤ ((P.latBoxPrim q rq).card : ℝ) / Y := by linarith
    rw [le_div_iff₀ hY] at h''
    have hu : 0 ≤ (P.Efun q : ℝ) ^ 2 / q := by positivity
    have hY2 : 3 / 160 * ((P.Efun q : ℝ) ^ 2 / q) ≤ Y := by
      have e : Y = 6 / π ^ 2 / 32 * ((P.Efun q : ℝ) ^ 2 / q) := by
        simp only [hYdef]; field_simp
      rw [e]
      have h6 : 6 / 10 ≤ 6 / π ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hpi.le
      have : 3 / 160 ≤ 6 / π ^ 2 / 32 := by linarith
      exact mul_le_mul_of_nonneg_right this hu
    have e2 : (P.Efun q : ℝ) ^ 2 / (110 * q) = 1 / 110 * ((P.Efun q : ℝ) ^ 2 / q) := by
      field_simp
    rw [e2]
    linarith

/-- Pure real core of the `(i)` count. -/
theorem stepI_real {r E2 q M u A : ℝ} (hq : 0 < q) (hM : 0 < M) (hu : 0 < u) (hr : 0 ≤ r)
    (hE2 : E2 ≤ 110 * A * q) (hA : 2 * r * u ≤ A) (hMu : 2000 * r * u ≤ M) :
    r * (1 + 9 * E2 / (q * M)) ≤ u⁻¹ * A := by
  have hru : 0 ≤ r * u := mul_nonneg hr hu.le
  have hA0 : 0 ≤ A := by linarith
  rw [← div_eq_inv_mul, le_div_iff₀ hu]
  have hM0 : M ≠ 0 := hM.ne'
  have h1 : 9 * E2 / (q * M) ≤ 990 * A / M := by
    rw [div_le_iff₀ (mul_pos hq hM)]
    have : 990 * A / M * (q * M) = 990 * A * q := by field_simp
    rw [this]; nlinarith
  have h2 : r * u / M ≤ 1 / 2000 := by
    rw [div_le_iff₀ hM]; linarith
  have h3 : r * u * (990 * A / M) ≤ 1 / 2000 * (990 * A) := by
    calc r * u * (990 * A / M) = (r * u / M) * (990 * A) := by ring
      _ ≤ 1 / 2000 * (990 * A) := mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 hru]

theorem Params.stepI_num : EvParams fun P => LargeN P.N ∧
    2 * log (log (P.N : ℝ)) * exp (44 * log (log (P.N : ℝ)) ^ 2) ≤ L13 P.N 3.99 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, eventually_exp_loglog_sq_le_L13 45 (δ := 3.99)
    (by norm_num)] with N hL h P hPN hP
  subst hPN
  refine ⟨hL, ?_⟩
  have hx := hL.loglog
  have h1 : 2 * log (log (P.N : ℝ)) ≤ exp (log (log (P.N : ℝ)) ^ 2) := by
    nlinarith [add_one_le_exp (log (log (P.N : ℝ)) ^ 2), sq_nonneg (log (log (P.N : ℝ)) - 1)]
  calc 2 * log (log (P.N : ℝ)) * exp (44 * log (log (P.N : ℝ)) ^ 2)
      ≤ exp (log (log (P.N : ℝ)) ^ 2) * exp (44 * log (log (P.N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = exp (45 * log (log (P.N : ℝ)) ^ 2) := by rw [← exp_add]; congr 1; ring
    _ ≤ L13 P.N 3.99 := h

namespace Params

variable {P : Params}

open Classical in
/-- Condition (i) fails at `t` for at most `1 + 9E_q²/(q M_wed)` points of `A₀`. -/
theorem condI_fail_card {D : AncestorData} (t : Fin D.r) (hq : 0 < D.q) (hM : 72 ≤ P.Mwed)
    (ha1 : 1 ≤ (D.astar t).1) (hb1 : 1 ≤ (D.astar t).2) :
    ((((P.latBoxPrim D.q D.rq).filter fun w => ¬ P.CondI D t w).card : ℕ) : ℝ) ≤
      1 + 9 * (P.Efun D.q : ℝ) ^ 2 / (D.q * P.Mwed) := by
  have hq' : (0 : ℝ) < D.q := by exact_mod_cast hq
  have h72 : (72 : ℝ) ≤ P.Mwed := by exact_mod_cast hM
  have hMp : (0 : ℝ) < P.Mwed := by linarith
  by_cases hcase : 9 * (D.astar t).2 ≤ (D.astar t).1
  · have hF : (P.latBoxPrim D.q D.rq).filter (fun w => ¬ P.CondI D t w) = ∅ := by
      apply Finset.filter_false_of_mem
      intro w hw hnot
      obtain ⟨hB, -, -⟩ := mem_latBoxPrim hw
      obtain ⟨h1, h2, h3, h4⟩ := Bq_bounds hB
      obtain ⟨n1, n2⟩ := Bq_nonneg hB
      apply hnot
      unfold Params.CondI AncestorData.Δ
      rw [Int.natCast_natAbs]
      have hy : (D.astar t).1 * w.2 - (D.astar t).2 * w.1 ≤
          |(D.astar t).2 * w.1 - (D.astar t).1 * w.2| := by
        have := neg_le_abs ((D.astar t).2 * w.1 - (D.astar t).1 * w.2); linarith
      have hMw : (72 : ℤ) ≤ P.Mwed := by exact_mod_cast hM
      have ha0 : 0 ≤ (D.astar t).1 := by linarith
      have P1 := mul_nonneg ha0 (sub_nonneg.2 h3)
      have P2 := mul_nonneg n1 (sub_nonneg.2 hcase)
      have P3 := mul_nonneg ha0 (sub_nonneg.2 h2)
      have hkey : (D.astar t).1 * (P.Efun D.q : ℤ) ≤
          72 * ((D.astar t).1 * w.2 - (D.astar t).2 * w.1) := by nlinarith
      calc (D.astar t).1 * (P.Efun D.q : ℤ)
          ≤ 72 * |(D.astar t).2 * w.1 - (D.astar t).1 * w.2| := by linarith
        _ ≤ (P.Mwed : ℤ) * |(D.astar t).2 * w.1 - (D.astar t).1 * w.2| :=
          mul_le_mul_of_nonneg_right hMw (abs_nonneg _)
    rw [hF, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ 9 * (P.Efun D.q : ℝ) ^ 2 / (D.q * P.Mwed) := by positivity
    linarith
  · have hlt : (D.astar t).1 < 9 * (D.astar t).2 := not_le.1 hcase
    have hb' : (0 : ℝ) < ((D.astar t).2 : ℝ) := by
      have : (0 : ℤ) < (D.astar t).2 := by omega
      exact_mod_cast this
    have hb0 : ((D.astar t).2 : ℝ) ≠ 0 := hb'.ne'
    refine le_trans (strip_count hq _ (Finset.filter_subset _ _)
      (((D.astar t).1 : ℝ) / (D.astar t).2) (9 * (P.Efun D.q : ℝ) / P.Mwed) (by positivity)
      ?_) (le_of_eq (by ring))
    intro w hw
    obtain ⟨hwA, hnot⟩ := Finset.mem_filter.1 hw
    have hnot' : (P.Mwed : ℤ) * |(D.astar t).2 * w.1 - (D.astar t).1 * w.2| <
        (D.astar t).1 * (P.Efun D.q : ℤ) := by
      unfold Params.CondI AncestorData.Δ at hnot
      rw [Int.natCast_natAbs] at hnot
      exact not_le.1 hnot
    have hr : (P.Mwed : ℝ) * |((D.astar t).2 : ℝ) * w.1 - ((D.astar t).1 : ℝ) * w.2| <
        ((D.astar t).1 : ℝ) * (P.Efun D.q : ℝ) := by
      exact_mod_cast hnot'
    have e : (w.1 : ℝ) - ((D.astar t).1 : ℝ) / (D.astar t).2 * w.2 =
        (((D.astar t).2 : ℝ) * w.1 - ((D.astar t).1 : ℝ) * w.2) / (D.astar t).2 := by
      field_simp
    rw [e, abs_div, abs_of_pos hb', div_lt_iff₀ hb', div_mul_eq_mul_div, lt_div_iff₀ hMp]
    have hlt' : ((D.astar t).1 : ℝ) < 9 * ((D.astar t).2 : ℝ) := by exact_mod_cast hlt
    have hE0 : (0 : ℝ) ≤ P.Efun D.q := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hlt'.le hE0]

end Params

/-! ### Union bounds over `t < r` -/

/-- Union bound: `#{w ∈ A : ∃ t, p t w} ≤ r · c` if each `t` deletes at most `c`. -/
theorem card_filter_exists_le {α : Type*} [DecidableEq α] (A : Finset α) (r : ℕ)
    (p : Fin r → α → Prop) [∀ t, DecidablePred (p t)] [DecidablePred fun w => ∃ t, p t w]
    (c : ℝ) (h : ∀ t, (((A.filter (p t)).card : ℕ) : ℝ) ≤ c) :
    (((A.filter fun w => ∃ t, p t w).card : ℕ) : ℝ) ≤ r * c := by
  have hsub : A.filter (fun w => ∃ t, p t w) ⊆ Finset.univ.biUnion (fun t : Fin r => A.filter (p t)) := by
    intro w hw
    obtain ⟨hwA, t, ht⟩ := Finset.mem_filter.1 hw
    exact Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_filter.2 ⟨hwA, ht⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h1' : (((A.filter fun w => ∃ t, p t w).card : ℕ) : ℝ) ≤
      ∑ t : Fin r, (((A.filter (p t)).card : ℕ) : ℝ) := by exact_mod_cast h1
  calc _ ≤ ∑ t : Fin r, (((A.filter (p t)).card : ℕ) : ℝ) := h1'
    _ ≤ ∑ t : Fin r, c := Finset.sum_le_sum fun t _ => h t
    _ = r * c := by simp

/-- Guarded union bound: `#{w ∈ A : g w ∧ ∃ t, p t w} ≤ r · c`. -/
theorem card_filter_guard_exists_le {α : Type*} [DecidableEq α] (A : Finset α) (r : ℕ)
    (g : α → Prop) (p : Fin r → α → Prop) [DecidablePred g] [∀ t, DecidablePred (p t)]
    [DecidablePred fun w => g w ∧ ∃ t, p t w] [∀ t, DecidablePred fun w => g w ∧ p t w]
    (c : ℝ) (h : ∀ t, (((A.filter fun w => g w ∧ p t w).card : ℕ) : ℝ) ≤ c) :
    (((A.filter fun w => g w ∧ ∃ t, p t w).card : ℕ) : ℝ) ≤ r * c := by
  have hsub : A.filter (fun w => g w ∧ ∃ t, p t w) ⊆
      Finset.univ.biUnion (fun t : Fin r => A.filter fun w => g w ∧ p t w) := by
    intro w hw
    obtain ⟨hwA, hg, t, ht⟩ := Finset.mem_filter.1 hw
    exact Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_filter.2 ⟨hwA, hg, ht⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h1' : (((A.filter fun w => g w ∧ ∃ t, p t w).card : ℕ) : ℝ) ≤
      ∑ t : Fin r, (((A.filter fun w => g w ∧ p t w).card : ℕ) : ℝ) := by exact_mod_cast h1
  calc _ ≤ ∑ t : Fin r, (((A.filter fun w => g w ∧ p t w).card : ℕ) : ℝ) := h1'
    _ ≤ ∑ t : Fin r, c := Finset.sum_le_sum fun t _ => h t
    _ = r * c := by simp

theorem cast_natAbs_real (x : ℤ) : ((x.natAbs : ℕ) : ℝ) = |(x : ℝ)| := by
  have h : ((x.natAbs : ℕ) : ℤ) = |x| := Int.natCast_natAbs x
  have := congrArg (fun z : ℤ => (z : ℝ)) h
  simpa using this

/-! ### Skeleton sub-lemmas for steps (iii), (ii), `f♭`, and `f''` (Pass 2) -/

theorem Params.evLargeN : EvParams fun P => LargeN P.N :=
  EvParams.of_eventually (by
    filter_upwards [eventually_LargeN] with N h P hPN _
    subst hPN; exact h)

/-- Union bound over a finite index set: `#{w ∈ A : ∃ f ∈ I, p f w} ≤ |I| · c`. -/
theorem card_filter_exists_mem_le {α β : Type*} [DecidableEq α] (A : Finset α) (I : Finset β)
    (p : β → α → Prop) [∀ f, DecidablePred (p f)] [DecidablePred fun w => ∃ f ∈ I, p f w]
    (c : ℝ) (h : ∀ f ∈ I, (((A.filter (p f)).card : ℕ) : ℝ) ≤ c) :
    (((A.filter fun w => ∃ f ∈ I, p f w).card : ℕ) : ℝ) ≤ I.card * c := by
  have hsub : A.filter (fun w => ∃ f ∈ I, p f w) ⊆ I.biUnion (fun f => A.filter (p f)) := by
    intro w hw
    obtain ⟨hwA, f, hf, hp⟩ := Finset.mem_filter.1 hw
    exact Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_filter.2 ⟨hwA, hp⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h1' : (((A.filter fun w => ∃ f ∈ I, p f w).card : ℕ) : ℝ) ≤
      ∑ f ∈ I, (((A.filter (p f)).card : ℕ) : ℝ) := by exact_mod_cast h1
  calc _ ≤ _ := h1'
    _ ≤ ∑ f ∈ I, c := Finset.sum_le_sum h
    _ = I.card * c := by simp

/-- `E_q²/q ≤ 110 |A₀|` from the lower bound on `|A₀|`. -/
theorem Eq_div_q_le {E q A : ℝ} (hq : 0 < q) (hAE : E ^ 2 / (110 * q) ≤ A) :
    E ^ 2 / q ≤ 110 * A := by
  rw [div_le_iff₀ (mul_pos (by norm_num) hq)] at hAE
  rw [div_le_iff₀ hq]
  nlinarith

/-- `s` is powerful: every prime dividing `s` divides it at least twice. -/
def PowerfulNat (s : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ s → p ^ 2 ∣ s

/-- Every powerful `s > 0` is `a³c²`. -/
theorem powerful_decomp {s : ℕ} (hs : 0 < s) (h : PowerfulNat s) :
    ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ s = a ^ 3 * c ^ 2 := by
  obtain ⟨a, b, hab, hsqf⟩ := Nat.sq_mul_squarefree s
  have ha : a ≠ 0 := by rintro rfl; simp at hab; omega
  have hb : b ≠ 0 := by rintro rfl; simp at hab; omega
  have hpb : ∀ p, p.Prime → p ∣ a → p ∣ b := by
    intro p hp hpa
    by_contra hpb
    have hps : p ∣ s := by rw [← hab]; exact Dvd.dvd.mul_left hpa _
    have hp2 : p ^ 2 ∣ s := h p hp hps
    rw [← hab] at hp2
    have hcop : Nat.Coprime (p ^ 2) (b ^ 2) :=
      Nat.Coprime.pow 2 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpb)
    have hpa2 : p ^ 2 ∣ a := hcop.dvd_of_dvd_mul_left hp2
    have hu : IsUnit p := hsqf p (by rw [← sq]; exact hpa2)
    exact hp.one_lt.ne' (Nat.isUnit_iff.1 hu)
  have hadvb : a ∣ b := by
    rw [← Nat.factorization_le_iff_dvd ha hb]
    refine Finsupp.le_def.2 fun p => ?_
    by_cases hp : p.Prime
    · by_cases hpa : p ∣ a
      · exact le_trans (hsqf.natFactorization_le_one p)
          (hp.factorization_pos_of_dvd hb (hpb p hp hpa))
      · rw [Nat.factorization_eq_zero_of_not_dvd hpa]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
  obtain ⟨c, hc⟩ := hadvb
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hb hc
  exact ⟨a, c, Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hc0, by rw [← hab, hc]; ring⟩

theorem key_ineq {x y : ℝ} (hx : 0 < x) (hxy : x < y) (h : y ^ 2 = x ^ 2 + 1) :
    1 / (y ^ 2 * y) ≤ 2 / x - 2 / y := by
  have hy : 0 < y := lt_trans hx hxy
  have e : 2 / x - 2 / y - 1 / (y ^ 2 * y) = (2 * y ^ 3 - 2 * x * y ^ 2 - x) / (x * y ^ 3) := by
    field_simp
  have h1 : (2 * y ^ 3 - 2 * x * y ^ 2 - x) * (x + y) = 2 * y ^ 2 - x ^ 2 - x * y := by
    linear_combination (2 * y ^ 2) * h
  have h2 : 0 ≤ 2 * y ^ 2 - x ^ 2 - x * y := by
    nlinarith [mul_nonneg (sub_nonneg.2 hxy.le) (by linarith : (0 : ℝ) ≤ 2 * y + x)]
  have hnum : 0 ≤ 2 * y ^ 3 - 2 * x * y ^ 2 - x := by
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_neg_of_pos hneg (by linarith : (0 : ℝ) < x + y)
    linarith
  have : 0 ≤ (2 * y ^ 3 - 2 * x * y ^ 2 - x) / (x * y ^ 3) :=
    div_nonneg hnum (by positivity)
  linarith

theorem sum_inv_pow32_le (n : ℕ) :
    ∑ a ∈ Finset.Icc 1 (n + 1), 1 / ((a : ℝ) * Real.sqrt a) ≤
      3 - 2 / Real.sqrt ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have e1 : (((n + 1 + 1 : ℕ) : ℝ)) = (n : ℝ) + 2 := by push_cast; ring
    have e2 : (((n + 1 : ℕ) : ℝ)) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [e1, e2]
    have hx : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hxy : Real.sqrt ((n : ℝ) + 1) < Real.sqrt ((n : ℝ) + 2) :=
      Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hy2 : Real.sqrt ((n : ℝ) + 2) ^ 2 = Real.sqrt ((n : ℝ) + 1) ^ 2 + 1 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have key := key_ineq hx hxy hy2
    rw [Real.sq_sqrt (by positivity)] at key
    linarith

open Classical in
/-- `#{s ≤ X powerful} ≤ 3 √X` (`paper.txt:2160`: every powerful integer is `u²v³`, so the count is
at most `ζ(3/2) X^{1/2}`). -/
theorem powerful_card_le (X : ℕ) :
    ((((Finset.Icc 1 X).filter PowerfulNat).card : ℕ) : ℝ) ≤ 3 * Real.sqrt X := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp
  obtain ⟨n, rfl⟩ : ∃ n, X = n + 1 := ⟨X - 1, by omega⟩
  have hsub : (Finset.Icc 1 (n + 1)).filter PowerfulNat ⊆
      (Finset.Icc 1 (n + 1)).biUnion (fun a =>
        (((Finset.Icc 1 (n + 1)).filter fun c => a ^ 3 * c ^ 2 ≤ n + 1)).image
          (fun c => a ^ 3 * c ^ 2)) := by
    intro s hs
    obtain ⟨hsI, hpow⟩ := Finset.mem_filter.1 hs
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hsI
    obtain ⟨a, c, ha, hc, hsac⟩ := powerful_decomp (by omega) hpow
    have hA : a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
    have hA3 : a ^ 3 ≤ s := by
      rw [hsac]
      calc a ^ 3 = a ^ 3 * 1 := (mul_one _).symm
        _ ≤ a ^ 3 * c ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hc)
    have hC : c ≤ c ^ 2 := Nat.le_self_pow (by norm_num) c
    have hC2 : c ^ 2 ≤ s := by
      rw [hsac]
      calc c ^ 2 = 1 * c ^ 2 := (one_mul _).symm
        _ ≤ a ^ 3 * c ^ 2 := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ ha)
    exact Finset.mem_biUnion.2 ⟨a, Finset.mem_Icc.2 ⟨ha, by omega⟩,
      Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hc, by omega⟩,
        by rw [← hsac]; exact h2⟩, hsac.symm⟩⟩
  have hXr : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hper : ∀ a ∈ Finset.Icc 1 (n + 1),
      ((((Finset.Icc 1 (n + 1)).filter fun c => a ^ 3 * c ^ 2 ≤ n + 1)).card : ℝ) ≤
        Real.sqrt ((n + 1 : ℕ) : ℝ) * (1 / ((a : ℝ) * Real.sqrt a)) := by
    intro a ha
    have ha1 := (Finset.mem_Icc.1 ha).1
    have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
    have hsa : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.2 hapos
    have hq : 0 < (a : ℝ) * Real.sqrt a := mul_pos hapos hsa
    have hmem : ∀ c ∈ (Finset.Icc 1 (n + 1)).filter (fun c => a ^ 3 * c ^ 2 ≤ n + 1),
        c ∈ Finset.Icc 1 ⌊Real.sqrt ((n + 1 : ℕ) : ℝ) / ((a : ℝ) * Real.sqrt a)⌋₊ := by
      intro c hc
      obtain ⟨hcI, hcle⟩ := Finset.mem_filter.1 hc
      have hc1 := (Finset.mem_Icc.1 hcI).1
      refine Finset.mem_Icc.2 ⟨hc1, Nat.le_floor ?_⟩
      rw [le_div_iff₀ hq]
      have hsq : ((c : ℝ) * ((a : ℝ) * Real.sqrt a)) ^ 2 = (a : ℝ) ^ 3 * (c : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hapos.le]; ring
      have hle : (a : ℝ) ^ 3 * (c : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hcle
      have h0 : 0 ≤ (c : ℝ) * ((a : ℝ) * Real.sqrt a) := by positivity
      have := Real.sqrt_le_sqrt (show ((c : ℝ) * ((a : ℝ) * Real.sqrt a)) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) by
        rw [hsq]; exact hle)
      rwa [Real.sqrt_sq h0] at this
    have hc1 := Finset.card_le_card (fun c hc => hmem c hc)
    rw [Nat.card_Icc] at hc1
    have hfl := Nat.floor_le (div_nonneg (Real.sqrt_nonneg ((n + 1 : ℕ) : ℝ)) hq.le)
    have : (((Finset.Icc 1 (n + 1)).filter fun c => a ^ 3 * c ^ 2 ≤ n + 1).card : ℝ) ≤
        ⌊Real.sqrt ((n + 1 : ℕ) : ℝ) / ((a : ℝ) * Real.sqrt a)⌋₊ := by
      exact_mod_cast (by simpa using hc1)
    calc _ ≤ _ := this
      _ ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) / ((a : ℝ) * Real.sqrt a) := hfl
      _ = _ := by rw [mul_one_div]
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ((((Finset.Icc 1 (n + 1)).filter PowerfulNat).card : ℕ) : ℝ) ≤
      ∑ a ∈ Finset.Icc 1 (n + 1), (((((Finset.Icc 1 (n + 1)).filter fun c =>
        a ^ 3 * c ^ 2 ≤ n + 1)).image (fun c => a ^ 3 * c ^ 2)).card : ℝ) := by
    exact_mod_cast h1
  have h3 : ∑ a ∈ Finset.Icc 1 (n + 1), (((((Finset.Icc 1 (n + 1)).filter fun c =>
        a ^ 3 * c ^ 2 ≤ n + 1)).image (fun c => a ^ 3 * c ^ 2)).card : ℝ) ≤
      ∑ a ∈ Finset.Icc 1 (n + 1), Real.sqrt ((n + 1 : ℕ) : ℝ) * (1 / ((a : ℝ) * Real.sqrt a)) :=
    Finset.sum_le_sum fun a ha =>
      le_trans (by exact_mod_cast Finset.card_image_le) (hper a ha)
  rw [← Finset.mul_sum] at h3
  have hB := sum_inv_pow32_le n
  have hpos : 0 ≤ 2 / Real.sqrt ((n : ℝ) + 1) := by positivity
  have hs : 0 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
  have := mul_le_mul_of_nonneg_left (show ∑ a ∈ Finset.Icc 1 (n + 1), 1 / ((a : ℝ) * Real.sqrt a) ≤ 3
    by linarith) hs
  linarith

theorem sum_inv_sq_tail (M : ℕ) (hM : 1 ≤ M) (N : ℕ) :
    ∑ c ∈ Finset.Icc M N, 1 / ((c : ℝ) ^ 2) ≤ 2 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  rcases lt_or_ge N M with hN | hN
  · rw [Finset.Icc_eq_empty (by omega)]
    simp only [Finset.sum_empty]
    positivity
  · have key : ∀ N, M ≤ N →
        ∑ c ∈ Finset.Icc M N, 1 / ((c : ℝ) ^ 2) ≤ 2 / (M : ℝ) - 1 / (N : ℝ) := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton]
        have h1 : 1 / (M : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
          apply one_div_le_one_div_of_le hMpos
          have : (1 : ℝ) ≤ M := by exact_mod_cast hM
          nlinarith
        have e : 2 / (M : ℝ) - 1 / (M : ℝ) = 1 / (M : ℝ) := by ring
        linarith
      | succ N hN ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        push_cast
        have e : 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) = 1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
          first | (field_simp; done) | (field_simp; ring)
        have h1 : 1 / (((N : ℝ) + 1) ^ 2) ≤ 1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
          apply one_div_le_one_div_of_le (mul_pos hNpos (by linarith))
          nlinarith
        linarith
    have h2 := key N hN
    have : 0 ≤ 1 / (N : ℝ) := by positivity
    linarith

open Classical in
/-- The term `1/(a³c²)` if `a³c² > K`, else `0`. -/
noncomputable def invTerm (K : ℕ) (p : ℕ × ℕ) : ℝ :=
  if K < p.1 ^ 3 * p.2 ^ 2 then 1 / (((p.1 ^ 3 * p.2 ^ 2 : ℕ)) : ℝ) else 0

theorem invTerm_nonneg (K : ℕ) (p : ℕ × ℕ) : 0 ≤ invTerm K p := by
  unfold invTerm
  split_ifs <;> positivity

/-- The inner tail sum for fixed `a`: `∑_{c, a³c² > K} 1/(a³c²) ≤ 2/(√K · a√a)`. -/
theorem inner_tail_le (K X a : ℕ) (hK : 1 ≤ K) (ha : 1 ≤ a) :
    ∑ c ∈ Finset.Icc 1 X, invTerm K (a, c) ≤ 2 / (Real.sqrt K * ((a : ℝ) * Real.sqrt a)) := by
  classical
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have hsa : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.2 hapos
  have hq : 0 < (a : ℝ) * Real.sqrt a := mul_pos hapos hsa
  have hsK : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.2 hKr
  have hq2 : ((a : ℝ) * Real.sqrt a) ^ 2 = (a : ℝ) ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hapos.le]; ring
  have hτpos : 0 < Real.sqrt (K : ℝ) / ((a : ℝ) * Real.sqrt a) := div_pos hsK hq
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = Real.sqrt (K : ℝ) / ((a : ℝ) * Real.sqrt a) := ⟨_, rfl⟩
  rw [← hτ] at hτpos
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊τ⌋₊ + 1 := ⟨_, rfl⟩
  have hMτ : τ < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one τ
  have hM1 : 1 ≤ M := by omega
  have hterm : ∀ c, invTerm K (a, c) =
      if K < a ^ 3 * c ^ 2 then 1 / (((a ^ 3 * c ^ 2 : ℕ)) : ℝ) else 0 := fun c => rfl
  simp only [hterm]
  rw [← Finset.sum_filter]
  have hsub : (Finset.Icc 1 X).filter (fun c => K < a ^ 3 * c ^ 2) ⊆ Finset.Icc M X := by
    intro c hc
    obtain ⟨hcI, hcK⟩ := Finset.mem_filter.1 hc
    obtain ⟨hc1, hcX⟩ := Finset.mem_Icc.1 hcI
    refine Finset.mem_Icc.2 ⟨?_, hcX⟩
    have hcr : (0 : ℝ) < c := by exact_mod_cast hc1
    have hlt : (K : ℝ) < (a : ℝ) ^ 3 * (c : ℝ) ^ 2 := by exact_mod_cast hcK
    have hsq : ((c : ℝ) * ((a : ℝ) * Real.sqrt a)) ^ 2 = (a : ℝ) ^ 3 * (c : ℝ) ^ 2 := by
      rw [mul_pow, hq2]; ring
    have h1 : Real.sqrt K < (c : ℝ) * ((a : ℝ) * Real.sqrt a) := by
      have := Real.sqrt_lt_sqrt hKr.le hlt
      rwa [← hsq, Real.sqrt_sq (by positivity)] at this
    have h2 : τ < c := by rw [hτ, div_lt_iff₀ hq]; exact h1
    have h3 : ⌊τ⌋₊ < c := (Nat.floor_lt hτpos.le).2 h2
    omega
  calc _ ≤ ∑ c ∈ Finset.Icc M X, 1 / (((a ^ 3 * c ^ 2 : ℕ)) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (1 / (a : ℝ) ^ 3) * ∑ c ∈ Finset.Icc M X, 1 / ((c : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        push_cast; ring
    _ ≤ (1 / (a : ℝ) ^ 3) * (2 / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_tail M hM1 X) (by positivity)
    _ ≤ (1 / (a : ℝ) ^ 3) * (2 / τ) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hτpos hMτ.le)
          (by positivity)
    _ = 2 / (Real.sqrt K * ((a : ℝ) * Real.sqrt a)) := by
        rw [hτ, ← hq2]
        have h1 := hq.ne'
        have h2 := hsK.ne'
        first | (field_simp; done) | (field_simp; ring)

open Classical in
/-- `∑_{s > K powerful} 1/s ≤ 6 K^{-1/2}` (via `s = a³c²`, tail sums in `c`, and
`∑ a^{-3/2} ≤ 3`). -/
theorem powerful_inv_sum_le (K X : ℕ) (hK : 1 ≤ K) :
    ∑ s ∈ (Finset.Ioc K X).filter PowerfulNat, (1 / (s : ℝ)) ≤ 6 / Real.sqrt K := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hsK : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.2 hKr
  suffices h : ∀ n : ℕ, ∑ s ∈ (Finset.Ioc K (n + 1)).filter PowerfulNat, (1 / (s : ℝ)) ≤
      6 / Real.sqrt K by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (h X)
    intro s hs
    obtain ⟨hI, hp⟩ := Finset.mem_filter.1 hs
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hI
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨h1, by omega⟩, hp⟩
  intro n
  have hdec : ∀ s ∈ (Finset.Ioc K (n + 1)).filter PowerfulNat,
      ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ s = a ^ 3 * c ^ 2 := by
    intro s hs
    obtain ⟨hI, hp⟩ := Finset.mem_filter.1 hs
    exact powerful_decomp (by have := (Finset.mem_Ioc.1 hI).1; omega) hp
  choose! a c ha hc hsac using hdec
  have hinj : Set.InjOn (fun s => (a s, c s))
      (((Finset.Ioc K (n + 1)).filter PowerfulNat : Finset ℕ) : Set ℕ) := by
    intro s hs s' hs' h
    simp only [Prod.mk.injEq] at h
    rw [hsac s hs, hsac s' hs', h.1, h.2]
  have hmap : ∀ s ∈ (Finset.Ioc K (n + 1)).filter PowerfulNat,
      (a s, c s) ∈ Finset.Icc 1 (n + 1) ×ˢ Finset.Icc 1 (n + 1) := by
    intro s hs
    obtain ⟨hI, -⟩ := Finset.mem_filter.1 hs
    have hle := (Finset.mem_Ioc.1 hI).2
    have ha' := ha s hs
    have hc' := hc s hs
    have hA : a s ≤ a s ^ 3 * c s ^ 2 := by
      calc a s ≤ a s ^ 3 := Nat.le_self_pow (by norm_num) _
        _ = a s ^ 3 * 1 := (mul_one _).symm
        _ ≤ a s ^ 3 * c s ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hc')
    have hC : c s ≤ a s ^ 3 * c s ^ 2 := by
      calc c s ≤ c s ^ 2 := Nat.le_self_pow (by norm_num) _
        _ = 1 * c s ^ 2 := (one_mul _).symm
        _ ≤ a s ^ 3 * c s ^ 2 := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ ha')
    rw [← hsac s hs] at hA hC
    exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨ha', by omega⟩, Finset.mem_Icc.2 ⟨hc', by omega⟩⟩
  have e1 : ∑ s ∈ (Finset.Ioc K (n + 1)).filter PowerfulNat, (1 / (s : ℝ)) =
      ∑ s ∈ (Finset.Ioc K (n + 1)).filter PowerfulNat, invTerm K (a s, c s) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hK' : K < s := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hs).1).1
    unfold invTerm
    dsimp only
    rw [if_pos (by rw [← hsac s hs]; exact hK'), ← hsac s hs]
  rw [e1, ← Finset.sum_image hinj]
  have e2 : ∑ p ∈ Finset.Icc 1 (n + 1) ×ˢ Finset.Icc 1 (n + 1), invTerm K p =
      ∑ a' ∈ Finset.Icc 1 (n + 1), ∑ c' ∈ Finset.Icc 1 (n + 1), invTerm K (a', c') :=
    Finset.sum_product _ _ _
  have h3 : ∑ a' ∈ Finset.Icc 1 (n + 1), ∑ c' ∈ Finset.Icc 1 (n + 1), invTerm K (a', c') ≤
      ∑ a' ∈ Finset.Icc 1 (n + 1),
        2 / Real.sqrt K * (1 / ((a' : ℝ) * Real.sqrt a')) := by
    refine Finset.sum_le_sum fun a' ha' => ?_
    refine le_trans (inner_tail_le K (n + 1) a' hK (Finset.mem_Icc.1 ha').1) (le_of_eq ?_)
    have h1 : ((a' : ℝ) * Real.sqrt a') ≠ 0 := by
      have : (0 : ℝ) < a' := by exact_mod_cast (Finset.mem_Icc.1 ha').1
      positivity
    have h2 := hsK.ne'
    first | (field_simp; done) | (field_simp; ring)
  rw [← Finset.mul_sum] at h3
  have hB := sum_inv_pow32_le n
  have hpos : 0 ≤ 2 / Real.sqrt ((n : ℝ) + 1) := by positivity
  have h4 : ∑ a' ∈ Finset.Icc 1 (n + 1), 1 / ((a' : ℝ) * Real.sqrt a') ≤ 3 := by linarith
  calc _ ≤ ∑ p ∈ Finset.Icc 1 (n + 1) ×ˢ Finset.Icc 1 (n + 1), invTerm K p :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => by
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hp
            exact hmap s hs) (fun p _ _ => invTerm_nonneg K p)
    _ ≤ _ := by rw [e2]; exact h3.trans (by
        have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 / Real.sqrt (K : ℝ) by positivity)
        have e : 2 / Real.sqrt (K : ℝ) * 3 = 6 / Real.sqrt K := by ring
        linarith)

/-- Choosing a prefix of a product: if `∏ w > K ≥ 1` and every `w i ≤ W`, some sub-product lies
in `(K, K W]`. -/
theorem exists_prefix_prod_gt {ι : Type*} [DecidableEq ι] (T : Finset ι) (w : ι → ℕ) (K W : ℕ)
    (hK : 1 ≤ K) (hw : ∀ i ∈ T, w i ≤ W) (h : K < ∏ i ∈ T, w i) :
    ∃ U ⊆ T, K < ∏ i ∈ U, w i ∧ ∏ i ∈ U, w i ≤ K * W := by
  induction T using Finset.induction_on with
  | empty => simp at h; omega
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    by_cases hs : K < ∏ i ∈ s, w i
    · obtain ⟨U, hU, h1, h2⟩ := ih (fun i hi => hw i (Finset.mem_insert_of_mem hi)) hs
      exact ⟨U, hU.trans (Finset.subset_insert _ _), h1, h2⟩
    · push_neg at hs
      refine ⟨insert a s, Finset.Subset.refl _, ?_, ?_⟩
      · rw [Finset.prod_insert ha]; exact h
      · rw [Finset.prod_insert ha]
        calc w a * ∏ i ∈ s, w i ≤ W * K :=
              Nat.mul_le_mul (hw a (Finset.mem_insert_self _ _)) hs
          _ = K * W := mul_comm _ _

theorem Params.L2h_sq_bounds {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    (999 / 1000) * log (log (P.N : ℝ)) ^ 2 ≤ (P.L2h : ℝ) ^ 2 ∧
      (P.L2h : ℝ) ^ 2 ≤ (1001 / 1000) * log (log (P.N : ℝ)) ^ 2 := by
  have hx := hL.loglog
  have herr := abs_le.1 hP.L2h_err
  have hε : (2 : ℝ)⁻¹ ^ 25 ≤ 1 / 10 ^ 7 := by norm_num
  have hy1 : log (log (P.N : ℝ)) - 1 / 10 ^ 7 ≤ (P.L2h : ℝ) := by linarith [herr.1]
  have hy2 : (P.L2h : ℝ) ≤ log (log (P.N : ℝ)) + 1 / 10 ^ 7 := by linarith [herr.2]
  have h0 : 0 ≤ log (log (P.N : ℝ)) - 1 / 10 ^ 7 := by linarith
  have h0' : 0 ≤ (P.L2h : ℝ) := by linarith
  constructor
  · have := pow_le_pow_left₀ h0 hy1 2
    nlinarith
  · have := pow_le_pow_left₀ h0' hy2 2
    nlinarith

theorem Params.K0_bounds {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    exp (159 * log (log (P.N : ℝ)) ^ 2) / 4 ≤ P.K0 ∧
      (P.K0 : ℝ) ≤ exp (161 * log (log (P.N : ℝ)) ^ 2) := by
  obtain ⟨hlo, hhi⟩ := Params.expWin_bounds hP.K0_win
  obtain ⟨hs1, hs2⟩ := Params.L2h_sq_bounds hP hL
  have hx := hL.loglog
  have hx2 : (105 : ℝ) ^ 2 ≤ log (log (P.N : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
  set x2 := log (log (P.N : ℝ)) ^ 2 with hx2def
  have hb : 4 ≤ exp ((84 / 100) * x2) := by
    nlinarith [add_one_le_exp ((84 / 100) * x2)]
  have e1 : exp (159 * x2) * exp ((84 / 100) * x2) = exp ((15984 / 100) * x2) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp ((16016 / 100) * x2) * exp ((84 / 100) * x2) = exp (161 * x2) := by
    rw [← exp_add]; congr 1; ring
  have m1 : exp ((15984 / 100) * x2) ≤ exp (160 * (P.L2h : ℝ) ^ 2) :=
    exp_le_exp.2 (by linarith)
  have m2 : exp (160 * (P.L2h : ℝ) ^ 2) ≤ exp ((16016 / 100) * x2) :=
    exp_le_exp.2 (by linarith)
  have p1 : 1 ≤ exp (159 * x2) := one_le_exp (by linarith)
  have p2 : 1 ≤ exp ((16016 / 100) * x2) := one_le_exp (by linarith)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hb (exp_pos (159 * x2)).le]
  · nlinarith [mul_le_mul_of_nonneg_left hb (exp_pos ((16016 / 100) * x2)).le]

theorem Params.H0_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    (P.H0 : ℝ) ≤ 625 * L13 P.N 2.1 ^ 2 := by
  have hH := (Params.expWin_bounds hP.H0_win).2
  have hΛh := abs_le.1 hP.Λ13h_near
  have hsq : L13 P.N 2.1 ^ 2 = exp (21 / 5 * Lambda13 (P.N : ℝ)) := by
    unfold L13; rw [← exp_nat_mul]; congr 1; push_cast; linarith
  have he5 : exp (21 / 5 : ℝ) ≤ 150 := by
    have h5 : exp (21 / 5 : ℝ) ≤ exp 5 := exp_le_exp.2 (by norm_num)
    have h6 : exp (5 : ℝ) = exp 1 ^ 5 := by rw [← exp_nat_mul]; norm_num
    have h7 : exp (1 : ℝ) ^ 5 ≤ (2.7182818286 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 5
    have h8 : (2.7182818286 : ℝ) ^ 5 ≤ 150 := by norm_num
    linarith
  have h1 : exp (21 / 5 * (P.Λ13h : ℝ)) ≤
      exp (21 / 5 : ℝ) * exp (21 / 5 * Lambda13 (P.N : ℝ)) := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  have h2 : 1 ≤ exp (21 / 5 * Lambda13 (P.N : ℝ)) := one_le_exp (by linarith [hL.lam])
  have h3 := mul_le_mul_of_nonneg_right he5 (exp_pos (21 / 5 * Lambda13 (P.N : ℝ))).le
  rw [hsq]; nlinarith

/-- Pure real core of step (iii′). -/
theorem stepIII_real {r u A Q K H S T : ℝ} (hu : 0 < u) (hr : 0 ≤ r) (hA : 0 ≤ A) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ 110 * A) (hS : 275 * r * u ≤ S) (hSK : S ≤ Real.sqrt K) (hs : 0 < Real.sqrt K)
    (hT : Real.sqrt (K * H) ≤ T) (hAT : 6 * r * u * T ≤ A) :
    r * (3 * Real.sqrt (K * H) + 5 / 4 * Q / Real.sqrt K) ≤ u⁻¹ * A := by
  rw [← div_eq_inv_mul, le_div_iff₀ hu]
  have hru : 0 ≤ r * u := mul_nonneg hr hu.le
  have h1 : 3 * (r * u) * Real.sqrt (K * H) ≤ 3 * (r * u) * T :=
    mul_le_mul_of_nonneg_left hT (mul_nonneg (by norm_num) hru)
  have hρ : r * u / Real.sqrt K ≤ 1 / 275 := by
    rw [div_le_iff₀ hs]; linarith
  have hρ0 : 0 ≤ r * u / Real.sqrt K := div_nonneg hru hs.le
  have h2 : r * u * (5 / 4 * Q / Real.sqrt K) = 5 / 4 * (r * u / Real.sqrt K) * Q := by ring
  have h3 : 5 / 4 * (r * u / Real.sqrt K) * Q ≤ 5 / 4 * (1 / 275) * (110 * A) := by
    have := mul_le_mul hρ hQ hQ0 (by norm_num : (0 : ℝ) ≤ 1 / 275)
    nlinarith
  nlinarith

/-- Numerics of step (iii′): `r (3 √(K₀H₀) + (5/4) Q/√K₀) ≤ e^{−78(ln ln N)²}|A₀|` when
`0 ≤ Q ≤ 110|A₀|` and `|A₀| ≥ L_N(1/3,3.99)`. -/
theorem Params.stepIII_numeric : EvParams fun P => ∀ r : ℕ, r ≤ (P.J + 1) / 2 →
    ∀ A Q : ℝ, L13 P.N 3.99 ≤ A → 0 ≤ Q → Q ≤ 110 * A →
      (r : ℝ) * (3 * Real.sqrt ((P.K0 : ℝ) * P.H0) + 5 / 4 * Q / Real.sqrt P.K0) ≤
        exp (-78 * P.llN ^ 2) * A := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN,
    eventually_exp_loglog_sq_le_L13 159 (δ := 1.8) (by norm_num),
    eventually_L13_mono (show (1.8 + 2.1 : ℝ) ≤ 3.99 by norm_num)]
    with N hL h159 hmono P hPN hP
  subst hPN
  intro r hr A Q hA hQ0 hQ
  have hx := hL.loglog
  have hJ := Params.J_le hP hL
  have hrx : (r : ℝ) ≤ log (log (P.N : ℝ)) := by
    have h1 : 2 * r ≤ P.J + 1 := by omega
    have h1' : (2 * r : ℝ) ≤ P.J + 1 := by exact_mod_cast h1
    linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  obtain ⟨hK0lo, hK0hi⟩ := Params.K0_bounds hP hL
  have hH0 := Params.H0_le hP hL
  have h8 := eight_thousand_le_exp hx
  have hL15 : 0 < L13 P.N 3.99 := exp_pos _
  have hA0 : 0 ≤ A := by linarith
  unfold Params.llN
  set x := log (log (P.N : ℝ)) with hxdef
  have hx2 : (0 : ℝ) ≤ x ^ 2 := sq_nonneg x
  have hu : 0 < exp (78 * x ^ 2) := exp_pos _
  -- `275 r u ≤ S`
  have hexp15 : 550 * (r : ℝ) ≤ exp ((3 / 2) * x ^ 2) := by
    have h1 : exp ((1 / 2) * x ^ 2) ≤ exp ((3 / 2) * x ^ 2) := exp_le_exp.2 (by linarith)
    linarith
  have hS : 275 * (r : ℝ) * exp (78 * x ^ 2) ≤ exp ((159 / 2) * x ^ 2) / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hexp15 hu.le
    have e : exp ((3 / 2) * x ^ 2) * exp (78 * x ^ 2) = exp ((159 / 2) * x ^ 2) := by
      rw [← exp_add]; congr 1; ring
    rw [e] at h1
    linarith
  -- `S ≤ √K₀`
  have hSpos : 0 < exp ((159 / 2) * x ^ 2) / 2 := by positivity
  have hS2 : (exp ((159 / 2) * x ^ 2) / 2) ^ 2 = exp (159 * x ^ 2) / 4 := by
    have e : exp ((159 / 2) * x ^ 2) ^ 2 = exp (159 * x ^ 2) := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [div_pow, e]; norm_num
  have hSK : exp ((159 / 2) * x ^ 2) / 2 ≤ Real.sqrt (P.K0 : ℝ) := by
    have := Real.sqrt_le_sqrt (show (exp ((159 / 2) * x ^ 2) / 2) ^ 2 ≤ (P.K0 : ℝ) by
      rw [hS2]; exact hK0lo)
    rwa [Real.sqrt_sq hSpos.le] at this
  have hs : 0 < Real.sqrt (P.K0 : ℝ) := lt_of_lt_of_le hSpos hSK
  -- `√(K₀H₀) ≤ T`
  have hLpos : 0 < L13 P.N 2.1 := exp_pos _
  have hT : Real.sqrt ((P.K0 : ℝ) * P.H0) ≤ exp ((161 / 2) * x ^ 2) * (25 * L13 P.N 2.1) := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (exp_pos _).le (mul_nonneg (by norm_num) hLpos.le), ?_⟩
    have e : exp ((161 / 2) * x ^ 2) ^ 2 = exp (161 * x ^ 2) := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    have hK : (P.K0 : ℝ) ≤ exp ((161 / 2) * x ^ 2) ^ 2 := by rw [e]; exact hK0hi
    have hH : (P.H0 : ℝ) ≤ (25 * L13 P.N 2.1) ^ 2 := by
      calc (P.H0 : ℝ) ≤ 625 * L13 P.N 2.1 ^ 2 := hH0
        _ = (25 * L13 P.N 2.1) ^ 2 := by ring
    calc (P.K0 : ℝ) * P.H0 ≤ exp ((161 / 2) * x ^ 2) ^ 2 * (25 * L13 P.N 2.1) ^ 2 :=
          mul_le_mul hK hH (Nat.cast_nonneg _) (sq_nonneg _)
      _ = (exp ((161 / 2) * x ^ 2) * (25 * L13 P.N 2.1)) ^ 2 := by ring
  -- `6 r u T ≤ A`
  have hexp1 : 150 * (r : ℝ) ≤ exp ((1 / 2) * x ^ 2) := by linarith
  have hAT : 6 * (r : ℝ) * exp (78 * x ^ 2) * (exp ((161 / 2) * x ^ 2) * (25 * L13 P.N 2.1)) ≤ A := by
    have hE : 0 ≤ exp (78 * x ^ 2) * exp ((161 / 2) * x ^ 2) := by positivity
    have e : exp ((1 / 2) * x ^ 2) * (exp (78 * x ^ 2) * exp ((161 / 2) * x ^ 2)) =
        exp (159 * x ^ 2) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp1 hE) hLpos.le
    have h2 : exp (159 * x ^ 2) * L13 P.N 2.1 ≤ L13 P.N 1.8 * L13 P.N 2.1 :=
      mul_le_mul_of_nonneg_right h159 hLpos.le
    have h3 : L13 P.N 1.8 * L13 P.N 2.1 = L13 P.N (1.8 + 2.1) := L13_mul _ _ _
    rw [e] at h1
    nlinarith [h1, h2, h3, hmono, hA]
  have hexpn : exp (-78 * x ^ 2) = (exp (78 * x ^ 2))⁻¹ := by
    rw [← exp_neg]; congr 1; ring
  rw [hexpn]
  exact stepIII_real hu hr0 hA0 hQ0 hQ hS hSK hs hT hAT

theorem Params.H0_lt_B {P : Params} (hP : P.Spec) (hL : LargeN P.N) : P.H0 < P.B := by
  have hH := (Params.expWin_bounds hP.H0_win).2
  have hB := (Params.expWin_bounds hP.B_win).1
  have hΛh := abs_le.1 hP.Λ13h_near
  have hlam := hL.lam
  have e : exp (18 * (P.Λ13h : ℝ)) =
      exp (21 / 5 * (P.Λ13h : ℝ)) * exp (69 / 5 * (P.Λ13h : ℝ)) := by
    rw [← exp_add]; congr 1; ring
  have h1 : 1 ≤ exp (21 / 5 * (P.Λ13h : ℝ)) := one_le_exp (by linarith)
  have h2 : 100 ≤ exp (69 / 5 * (P.Λ13h : ℝ)) := by
    nlinarith [add_one_le_exp (69 / 5 * (P.Λ13h : ℝ))]
  have : (P.H0 : ℝ) < P.B := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one h1)]
  exact_mod_cast this

theorem prod_primePow_dvd (n : ℕ) (e : ℕ → ℕ) (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime)
    (h : ∀ p ∈ U, p ^ e p ∣ n) : ∏ p ∈ U, p ^ e p ∣ n := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro p hp
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hU a (Finset.mem_insert_self _ _))
        (hU p (Finset.mem_insert_of_mem hp))).2 (fun h' => ha (by rw [h']; exact hp)))
    · exact h a (Finset.mem_insert_self _ _)
    · exact ih (fun p hp => hU p (Finset.mem_insert_of_mem hp))
        (fun p hp => h p (Finset.mem_insert_of_mem hp))

open Classical in
/-- **L3.6(4) step (iii′), extraction** (`paper.txt:2157–2160`): if the product for `t` exceeds
`K₀`, its shortest prime-power prefix (`exists_prefix_prod_gt`, ordered by primes) is a powerful
`s ∈ (K₀, K₀H₀]` dividing `Δ'_t(a)` (the exponents are `min(v_p, e_{H₀}(p)) ≥ 2` and each
`p^{e_{H₀}(p)} ≤ H₀`), all of whose prime factors are `≤ H₀ < B < q`. -/
theorem condIII_prefix : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ t : Fin D.r, ∀ w : ℤ × ℤ, ¬ P.CondIII D t w →
      ∃ s : ℕ, P.K0 < s ∧ s ≤ P.K0 * P.H0 ∧ PowerfulNat s ∧ Nat.Coprime s D.q ∧
        s ∣ D.Δ' t w := by
  refine Params.evLargeN.mono fun P hP hL => ?_
  intro g₀ g₁ D hD t w hnot
  obtain ⟨hbase, hqp, hBq, -⟩ := hD
  have hHB := Params.H0_lt_B hP hL
  have hK1 : 1 ≤ P.K0 := by
    obtain ⟨hlo, -⟩ := Params.K0_bounds hP hL
    have hx := hL.loglog
    have hx2 : (105 : ℝ) ^ 2 ≤ log (log (P.N : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
    have h1 := add_one_le_exp (159 * log (log (P.N : ℝ)) ^ 2)
    have : (1 : ℝ) ≤ P.K0 := by nlinarith
    exact_mod_cast this
  unfold Params.CondIII at hnot
  push_neg at hnot
  have hTmem : ∀ p ∈ (D.Δ' t w).primeFactors.filter
      (fun p => p ^ 2 ≤ P.H0 ∧ 2 ≤ (D.Δ' t w).factorization p),
      p.Prime ∧ p ^ 2 ≤ P.H0 ∧ 2 ≤ (D.Δ' t w).factorization p := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hp
    exact ⟨Nat.prime_of_mem_primeFactors h1, h2, h3⟩
  have he2 : ∀ p ∈ (D.Δ' t w).primeFactors.filter
      (fun p => p ^ 2 ≤ P.H0 ∧ 2 ≤ (D.Δ' t w).factorization p), 2 ≤ P.eH0 p := by
    intro p hp
    obtain ⟨hpp, h2, h3⟩ := hTmem p hp
    have hH2 : 2 ≤ P.H0 := le_trans (by have := hpp.two_le; nlinarith) h2
    unfold Params.eH0
    exact Nat.le_findGreatest hH2 h2
  have hw : ∀ p ∈ (D.Δ' t w).primeFactors.filter
      (fun p => p ^ 2 ≤ P.H0 ∧ 2 ≤ (D.Δ' t w).factorization p),
      p ^ min ((D.Δ' t w).factorization p) (P.eH0 p) ≤ P.H0 := by
    intro p hp
    obtain ⟨hpp, h2, h3⟩ := hTmem p hp
    have hH2 : 2 ≤ P.H0 := le_trans (by have := hpp.two_le; nlinarith) h2
    have hspec : (fun e => p ^ e ≤ P.H0) (Nat.findGreatest (fun e => p ^ e ≤ P.H0) P.H0) :=
      Nat.findGreatest_spec (P := fun e => p ^ e ≤ P.H0) hH2 h2
    have h4 : p ^ P.eH0 p ≤ P.H0 := by unfold Params.eH0; exact hspec
    exact le_trans (Nat.pow_le_pow_right hpp.pos (min_le_right _ _)) h4
  obtain ⟨U, hUT, hU1, hU2⟩ := exists_prefix_prod_gt _
    (fun p => p ^ min ((D.Δ' t w).factorization p) (P.eH0 p)) P.K0 P.H0 hK1 hw hnot
  refine ⟨∏ p ∈ U, p ^ min ((D.Δ' t w).factorization p) (P.eH0 p), hU1, hU2, ?_, ?_, ?_⟩
  · intro l hl hdvd
    obtain ⟨p, hpU, hlp⟩ := (Prime.dvd_finsetProd_iff hl.prime _).1 hdvd
    obtain ⟨hpp, h2, h3⟩ := hTmem p (hUT hpU)
    have hlp' : l ∣ p := hl.dvd_of_dvd_pow hlp
    have hl_eq : l = p := (Nat.prime_dvd_prime_iff_eq hl hpp).1 hlp'
    subst hl_eq
    have hm : 2 ≤ min ((D.Δ' t w).factorization l) (P.eH0 l) := le_min h3 (he2 l (hUT hpU))
    exact (pow_dvd_pow l hm).trans
      (Finset.dvd_prod_of_mem (fun p => p ^ min ((D.Δ' t w).factorization p) (P.eH0 p)) hpU)
  · apply Nat.Coprime.prod_left
    intro p hpU
    obtain ⟨hpp, h2, h3⟩ := hTmem p (hUT hpU)
    have hle : p ≤ P.H0 := le_trans (Nat.le_self_pow two_ne_zero p) h2
    have hne : p ≠ D.q := by omega
    exact Nat.Coprime.pow_left _ ((Nat.coprime_primes hpp hqp).2 hne)
  · apply prod_primePow_dvd
    · intro p hp; exact (hTmem p (hUT hp)).1
    · intro p hp
      exact (pow_dvd_pow p (min_le_left _ _)).trans (Nat.ordProj_dvd _ _)

open Classical in
/-- **L3.6(4) step (iii′), one index `t`** (`paper.txt:2157–2165`): by `condIII_prefix` a failing
point has a powerful `s ∈ (K₀, K₀H₀]` with `s ∣ Δ'_t(a)`, `gcd(s, q) = 1`; (3.2)
(`box_count_dvd` with `D = q s`) bounds the points per `s` by `1 + 5E_q²/(24 q s)`, and
`powerful_card_le`, `powerful_inv_sum_le` sum over `s`. -/
theorem condIII_fail_card_le : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ t : Fin D.r,
      (((P.latBoxPrim D.q D.rq).filter fun w => ¬ P.CondIII D t w).card : ℝ) ≤
        3 * Real.sqrt ((P.K0 : ℝ) * P.H0) +
          5 / 4 * ((P.Efun D.q : ℝ) ^ 2 / D.q) / Real.sqrt P.K0 := by
  have H := condIII_prefix.and Params.evLargeN
  refine H.mono fun P hP ⟨hpre, hL⟩ => ?_
  intro g₀ g₁ D hD t
  have hpre' := hpre g₀ g₁ D hD t
  obtain ⟨hbase, hqp, hBq, hqQ, hqexc, hrq, hns, hrJ, -, hast, -⟩ := hD
  have hq : 0 < D.q := hqp.pos
  have hq' : (0 : ℝ) < D.q := by exact_mod_cast hq
  have hK1 : 1 ≤ P.K0 := by
    obtain ⟨hlo, -⟩ := Params.K0_bounds hP hL
    have hx := hL.loglog
    have hx2 : (105 : ℝ) ^ 2 ≤ log (log (P.N : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
    have h1 := add_one_le_exp (159 * log (log (P.N : ℝ)) ^ 2)
    have : (1 : ℝ) ≤ P.K0 := by nlinarith
    exact_mod_cast this
  set A0 := P.latBoxPrim D.q D.rq with hA0
  set S : Finset ℕ := (Finset.Ioc P.K0 (P.K0 * P.H0)).filter
    (fun s => PowerfulNat s ∧ Nat.Coprime s D.q) with hS
  have hsub : A0.filter (fun w => ¬ P.CondIII D t w) ⊆
      S.biUnion (fun s => A0.filter fun w => s ∣ D.Δ' t w) := by
    intro w hw
    obtain ⟨hwA, hnot⟩ := Finset.mem_filter.1 hw
    obtain ⟨s, h1, h2, h3, h4, h5⟩ := hpre' w hnot
    refine Finset.mem_biUnion.2 ⟨s, ?_, Finset.mem_filter.2 ⟨hwA, h5⟩⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨h1, h2⟩, h3, h4⟩
  have hG : ∀ s ∈ S, (((A0.filter fun w => s ∣ D.Δ' t w).card : ℕ) : ℝ) ≤
      1 + 5 / 24 * (P.Efun D.q : ℝ) ^ 2 / ((D.q * s : ℕ) : ℝ) := by
    intro s hs
    obtain ⟨hsI, hspow, hscop⟩ := Finset.mem_filter.1 hs
    have hs0 : 0 < s := by have := (Finset.mem_Ioc.1 hsI).1; omega
    refine Params.box_count_dvd _ (Finset.filter_subset _ _) (D.q * s) (Nat.mul_pos hq hs0) ?_
    intro w hw w' hw'
    obtain ⟨hwA, hsw⟩ := Finset.mem_filter.1 hw
    obtain ⟨hwA', hsw'⟩ := Finset.mem_filter.1 hw'
    have hqd := Params.q_dvd_cross hwA hwA'
    have hdv : ∀ v : ℤ × ℤ, s ∣ D.Δ' t v →
        (s : ℤ) ∣ (D.astar t).2 * v.1 - (D.astar t).1 * v.2 := by
      intro v hv
      apply Int.natCast_dvd.2
      exact hv.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ _))
    have huv : IsCoprime (D.astar t).2 (D.astar t).1 :=
      (Int.isCoprime_iff_gcd_eq_one.2 (hast t).2.2.2.2.1).symm
    have h1 := hdv w hsw
    have h2 := hdv w' hsw'
    have hsδ : (s : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1 := by
      have hu : (s : ℤ) ∣ (D.astar t).2 * (w'.2 * w.1 - w.2 * w'.1) := by
        have : (D.astar t).2 * (w'.2 * w.1 - w.2 * w'.1) =
            w'.2 * ((D.astar t).2 * w.1 - (D.astar t).1 * w.2) -
              w.2 * ((D.astar t).2 * w'.1 - (D.astar t).1 * w'.2) := by ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
      have hv : (s : ℤ) ∣ (D.astar t).1 * (w'.2 * w.1 - w.2 * w'.1) := by
        have : (D.astar t).1 * (w'.2 * w.1 - w.2 * w'.1) =
            w'.1 * ((D.astar t).2 * w.1 - (D.astar t).1 * w.2) -
              w.1 * ((D.astar t).2 * w'.1 - (D.astar t).1 * w'.2) := by ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
      obtain ⟨x, y, hxy⟩ := huv
      have : w'.2 * w.1 - w.2 * w'.1 =
          x * ((D.astar t).2 * (w'.2 * w.1 - w.2 * w'.1)) +
            y * ((D.astar t).1 * (w'.2 * w.1 - w.2 * w'.1)) := by
        calc w'.2 * w.1 - w.2 * w'.1
            = (x * (D.astar t).2 + y * (D.astar t).1) * (w'.2 * w.1 - w.2 * w'.1) := by
              rw [hxy, one_mul]
          _ = _ := by ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)
    have hcop : IsCoprime (D.q : ℤ) (s : ℤ) := Nat.isCoprime_iff_coprime.2 hscop.symm
    have := hcop.mul_dvd hqd hsδ
    push_cast
    exact this
  have hF : (((A0.filter fun w => ¬ P.CondIII D t w).card : ℕ) : ℝ) ≤
      ∑ s ∈ S, (1 + 5 / 24 * (P.Efun D.q : ℝ) ^ 2 / ((D.q * s : ℕ) : ℝ)) := by
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h1' : (((A0.filter fun w => ¬ P.CondIII D t w).card : ℕ) : ℝ) ≤
        ∑ s ∈ S, (((A0.filter fun w => s ∣ D.Δ' t w).card : ℕ) : ℝ) := by exact_mod_cast h1
    exact h1'.trans (Finset.sum_le_sum hG)
  have hSc : (S.card : ℝ) ≤ 3 * Real.sqrt ((P.K0 : ℝ) * P.H0) := by
    have := powerful_card_le (P.K0 * P.H0)
    push_cast at this
    refine le_trans ?_ this
    have hSsub : S ⊆ (Finset.Icc 1 (P.K0 * P.H0)).filter PowerfulNat := by
      intro s hs
      obtain ⟨hsI, hspow, -⟩ := Finset.mem_filter.1 hs
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hsI
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, h2⟩, hspow⟩
    exact_mod_cast Finset.card_le_card hSsub
  have hSum : ∑ s ∈ S, (1 / (s : ℝ)) ≤ 6 / Real.sqrt P.K0 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun s _ _ => by positivity)) (powerful_inv_sum_le P.K0 (P.K0 * P.H0) hK1)
    intro s hs
    obtain ⟨hsI, hspow, -⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2 ⟨hsI, hspow⟩
  have hE : ∑ s ∈ S, (1 + 5 / 24 * (P.Efun D.q : ℝ) ^ 2 / ((D.q * s : ℕ) : ℝ)) =
      S.card + 5 / 24 * ((P.Efun D.q : ℝ) ^ 2 / D.q) * ∑ s ∈ S, (1 / (s : ℝ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    push_cast; ring
  have hfinal : 5 / 24 * ((P.Efun D.q : ℝ) ^ 2 / D.q) * ∑ s ∈ S, (1 / (s : ℝ)) ≤
      5 / 4 * ((P.Efun D.q : ℝ) ^ 2 / D.q) / Real.sqrt P.K0 := by
    have h0 : 0 ≤ (P.Efun D.q : ℝ) ^ 2 / D.q := by positivity
    calc _ ≤ 5 / 24 * ((P.Efun D.q : ℝ) ^ 2 / D.q) * (6 / Real.sqrt P.K0) :=
          mul_le_mul_of_nonneg_left hSum (by positivity)
      _ = 5 / 4 * ((P.Efun D.q : ℝ) ^ 2 / D.q) / Real.sqrt P.K0 := by ring
  rw [hE] at hF
  linarith

open Classical in
/-- **L3.6(4) step (iii′)**. -/
theorem lemma_3_6_4_step_iii_proof : EvParams fun P => ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
    (((P.latBoxPrim D.q D.rq).filter fun w => ∃ t, ¬ P.CondIII D t w).card : ℝ) ≤
      exp (-78 * P.llN ^ 2) * (P.latBoxPrim D.q D.rq).card := by
  have H := condIII_fail_card_le.and (Params.stepIII_numeric.and
    (Params.latBoxPrim_card_ge_E.and lemma_3_6_4_step_A0))
  refine H.mono fun P hP ⟨hc, hnum, hE, hA0⟩ => ?_
  intro g₀ g₁ D hD
  have hA0' := hA0 g₀ g₁ D hD
  have hc' := hc g₀ g₁ D hD
  obtain ⟨hbase, hqp, hBq, hqQ, hqexc, hrq, hns, hrJ, -, hast, -⟩ := hD
  have hAE := hE D.q D.rq hqp hBq hqQ hrq hns
  have hq' : (0 : ℝ) < D.q := by exact_mod_cast hqp.pos
  have hQ := Eq_div_q_le hq' hAE
  have hcnt := card_filter_exists_le (P.latBoxPrim D.q D.rq) D.r (fun t w => ¬ P.CondIII D t w) _ hc'
  exact hcnt.trans (hnum D.r hrJ _ _ hA0' (by positivity) hQ)

namespace Params

variable {P : Params}

open Classical

theorem mem_Aalg {g₀ g₁ : ℕ} {D : AncestorData} {w : ℤ × ℤ} :
    w ∈ P.Aalg g₀ g₁ D ↔ w ∈ P.latBoxPrim D.q D.rq ∧ P.CondN g₀ g₁ w ∧
      ∀ t, P.CondI D t w ∧ P.CondII D t w ∧ P.CondIII D t w := by
  unfold Aalg CondN CondI CondII CondIII
  simp only [Finset.mem_filter, and_assoc]

theorem Aalg_subset (g₀ g₁ : ℕ) (D : AncestorData) :
    P.Aalg g₀ g₁ D ⊆ P.latBoxPrim D.q D.rq := Finset.filter_subset _ _

theorem A0clean_subset_Aalg (g₀ g₁ : ℕ) (D : AncestorData) :
    P.A0clean g₀ g₁ D ⊆ P.Aalg g₀ g₁ D := Finset.filter_subset _ _

theorem A0clean_subset (g₀ g₁ : ℕ) (D : AncestorData) :
    P.A0clean g₀ g₁ D ⊆ P.latBoxPrim D.q D.rq :=
  (A0clean_subset_Aalg g₀ g₁ D).trans (Aalg_subset g₀ g₁ D)

theorem AcleanSet_subset (g₀ g₁ : ℕ) (D : AncestorData) :
    P.AcleanSet g₀ g₁ D ⊆ P.A0clean g₀ g₁ D := Finset.filter_subset _ _

theorem natAbs_wedge_comm (w₁ w₂ : ℤ × ℤ) :
    (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs = (w₁.2 * w₂.1 - w₂.2 * w₁.1).natAbs := by
  rw [← Int.natAbs_neg]; ring_nf

end Params

/-- Two points of `Λ_{q,r_q} ∩ B_q` on the same line mod `m`, for a primitive direction,
have `m ∣ b'a − ba'`. -/
theorem cross_dvd_of_line {m : ℕ} {u v : ℤ} {w w' : ℤ × ℤ} (huv : IsCoprime u v)
    (hd : (m : ℤ) ∣ u * w.1 - v * w.2) (hd' : (m : ℤ) ∣ u * w'.1 - v * w'.2) :
    (m : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1 := by
  have hu : (m : ℤ) ∣ u * (w'.2 * w.1 - w.2 * w'.1) := by
    have : u * (w'.2 * w.1 - w.2 * w'.1) =
        w'.2 * (u * w.1 - v * w.2) - w.2 * (u * w'.1 - v * w'.2) := by ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hd' _)
  have hv : (m : ℤ) ∣ v * (w'.2 * w.1 - w.2 * w'.1) := by
    have : v * (w'.2 * w.1 - w.2 * w'.1) =
        w'.1 * (u * w.1 - v * w.2) - w.1 * (u * w'.1 - v * w'.2) := by ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hd' _)
  obtain ⟨x, y, hxy⟩ := huv
  have : w'.2 * w.1 - w.2 * w'.1 =
      x * (u * (w'.2 * w.1 - w.2 * w'.1)) + y * (v * (w'.2 * w.1 - w.2 * w'.1)) := by
    calc w'.2 * w.1 - w.2 * w'.1 = (x * u + y * v) * (w'.2 * w.1 - w.2 * w'.1) := by
          rw [hxy, one_mul]
      _ = _ := by ring
  rw [this]; exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)

/-! ### Condition (ii): counting lemmas (`paper.txt:2166–2195`) -/

/-- `∏_{p ∈ s} p^r = (∏_{p ∈ s} p)^r` for real exponents. -/
theorem prod_cast_rpow (s : Finset ℕ) (r : ℝ) :
    ∏ p ∈ s, (p : ℝ) ^ r = (((∏ p ∈ s, p : ℕ)) : ℝ) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

/-- `∑_{p ∈ PY} 1/p ≤ ln W + 2` for a set of at most `W` primes. -/
theorem sum_inv_prime_le (PY : Finset ℕ) (hPYp : ∀ p ∈ PY, p.Prime) {W : ℕ} (hW1 : 1 ≤ W)
    (hPYW : PY.card ≤ W) : ∑ p ∈ PY, (1 : ℝ) / p ≤ Real.log W + 2 := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not PY (fun p => p ≤ W) (fun p => (1 : ℝ) / p)
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW1
  have h1 : ∑ p ∈ PY.filter (fun p => p ≤ W), (1 : ℝ) / p ≤
      ∑ p ∈ Finset.Icc 1 W, (1 : ℝ) / p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_Icc.2 ⟨(hPYp p hp1).one_lt.le, hp2⟩
    · intro p _ _; positivity
  have h2 : ∑ p ∈ PY.filter (fun p => ¬ p ≤ W), (1 : ℝ) / p ≤ 1 := by
    have h2a : ∑ p ∈ PY.filter (fun p => ¬ p ≤ W), (1 : ℝ) / p ≤
        ∑ p ∈ PY.filter (fun p => ¬ p ≤ W), (1 : ℝ) / W := by
      apply Finset.sum_le_sum
      intro p hp
      have hpW : W < p := not_le.1 (Finset.mem_filter.1 hp).2
      have : (W : ℝ) ≤ p := by exact_mod_cast hpW.le
      exact one_div_le_one_div_of_le hW0 this
    rw [Finset.sum_const, nsmul_eq_mul] at h2a
    have h2b : ((PY.filter (fun p => ¬ p ≤ W)).card : ℝ) ≤ W := by
      exact_mod_cast (Finset.card_filter_le _ _).trans hPYW
    have h2c : ((PY.filter (fun p => ¬ p ≤ W)).card : ℝ) * (1 / W) ≤ W * (1 / W) :=
      mul_le_mul_of_nonneg_right h2b (by positivity)
    have h2d : (W : ℝ) * (1 / W) = 1 := by field_simp
    linarith
  have h3 : ∑ p ∈ Finset.Icc 1 W, (1 : ℝ) / p ≤ 1 + Real.log W := by
    have := harmonic_le_one_add_log W
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  linarith

/-- Rankin's trick: for `QQ ⊆ 𝒫(PY)` with `∏Q > Kth` for `Q ∈ QQ`,
`∑_Q 1/∏Q ≤ Kth^{-θ} ∏_{p ∈ PY}(1 + p^{θ−1}) ≤ Kth^{-θ} e^{e(ln W + 2)}`, `θ = 1/ln K₀`. -/
theorem rankin_sum (PY : Finset ℕ) (hPYp : ∀ p ∈ PY, p.Prime) {K0 W Kth : ℕ}
    (hPYK : ∀ p ∈ PY, p ≤ K0) (hK0 : 3 ≤ K0) (hW1 : 1 ≤ W) (hPYW : PY.card ≤ W)
    (hKth : 1 ≤ Kth) (QQ : Finset (Finset ℕ)) (hQQ : QQ ⊆ PY.powerset)
    (hbig : ∀ Q ∈ QQ, Kth < ∏ p ∈ Q, p) :
    ∑ Q ∈ QQ, (1 : ℝ) / ((∏ p ∈ Q, p : ℕ) : ℝ) ≤
      (Kth : ℝ) ^ (-(1 / Real.log K0)) * Real.exp (Real.exp 1 * (Real.log W + 2)) := by
  classical
  have hK03 : (3 : ℝ) ≤ K0 := by exact_mod_cast hK0
  have hlog1 : 1 < Real.log K0 := by
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    exact lt_of_lt_of_le h3 (Real.log_le_log (by norm_num) hK03)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / Real.log K0 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; exact one_div_pos.2 (by linarith)
  have hKth0 : (0 : ℝ) < Kth := by exact_mod_cast hKth
  rw [← hθ]
  -- termwise bound
  have hterm : ∀ Q ∈ QQ, (1 : ℝ) / ((∏ p ∈ Q, p : ℕ) : ℝ) ≤
      (Kth : ℝ) ^ (-θ) * ∏ p ∈ Q, (p : ℝ) ^ (θ - 1) := by
    intro Q hQ
    have hs : (Kth : ℝ) < ((∏ p ∈ Q, p : ℕ) : ℝ) := by exact_mod_cast hbig Q hQ
    have hs0 : (0 : ℝ) < ((∏ p ∈ Q, p : ℕ) : ℝ) := lt_trans hKth0 hs
    rw [prod_cast_rpow, Real.rpow_sub_one hs0.ne', Real.rpow_neg hKth0.le]
    have h1 : (Kth : ℝ) ^ θ ≤ ((∏ p ∈ Q, p : ℕ) : ℝ) ^ θ :=
      Real.rpow_le_rpow hKth0.le hs.le hθ0.le
    have h2 : (0 : ℝ) < (Kth : ℝ) ^ θ := Real.rpow_pos_of_pos hKth0 _
    have h3 : 1 ≤ ((Kth : ℝ) ^ θ)⁻¹ * ((∏ p ∈ Q, p : ℕ) : ℝ) ^ θ := by
      rw [inv_mul_eq_div, le_div_iff₀ h2]; linarith
    calc (1 : ℝ) / ((∏ p ∈ Q, p : ℕ) : ℝ)
        ≤ (((Kth : ℝ) ^ θ)⁻¹ * ((∏ p ∈ Q, p : ℕ) : ℝ) ^ θ) / ((∏ p ∈ Q, p : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right h3 hs0.le
      _ = ((Kth : ℝ) ^ θ)⁻¹ * (((∏ p ∈ Q, p : ℕ) : ℝ) ^ θ / ((∏ p ∈ Q, p : ℕ) : ℝ)) :=
          mul_div_assoc _ _ _
  have hnn : ∀ Q ∈ PY.powerset, 0 ≤ (Kth : ℝ) ^ (-θ) * ∏ p ∈ Q, (p : ℝ) ^ (θ - 1) :=
    fun Q _ => by positivity
  have hA : ∑ Q ∈ QQ, (1 : ℝ) / ((∏ p ∈ Q, p : ℕ) : ℝ) ≤
      ∑ Q ∈ PY.powerset, (Kth : ℝ) ^ (-θ) * ∏ p ∈ Q, (p : ℝ) ^ (θ - 1) :=
    (Finset.sum_le_sum hterm).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hQQ (fun Q hQ _ => hnn Q hQ))
  rw [← Finset.mul_sum, ← Finset.prod_one_add] at hA
  have hf : ∀ p ∈ PY, (p : ℝ) ^ (θ - 1) ≤ Real.exp 1 * (1 / p) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPYp p hp).pos
    rw [Real.rpow_sub_one hp0.ne']
    have h1 : (p : ℝ) ^ θ ≤ (K0 : ℝ) ^ θ :=
      Real.rpow_le_rpow hp0.le (by exact_mod_cast hPYK p hp) hθ0.le
    have h2 : (K0 : ℝ) ^ θ = Real.exp 1 := by
      rw [Real.rpow_def_of_pos (by linarith), hθ, mul_one_div_cancel (by linarith)]
    rw [h2] at h1
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right h1 hp0.le
  have hprod : ∏ p ∈ PY, (1 + (p : ℝ) ^ (θ - 1)) ≤
      Real.exp (Real.exp 1 * (Real.log W + 2)) := by
    calc ∏ p ∈ PY, (1 + (p : ℝ) ^ (θ - 1)) ≤ ∏ p ∈ PY, Real.exp ((p : ℝ) ^ (θ - 1)) := by
          apply Finset.prod_le_prod₀ (fun p _ => by positivity)
          intro p _
          have := Real.add_one_le_exp ((p : ℝ) ^ (θ - 1))
          linarith
      _ = Real.exp (∑ p ∈ PY, (p : ℝ) ^ (θ - 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (Real.exp 1 * (Real.log W + 2)) := by
          apply Real.exp_le_exp.2
          calc ∑ p ∈ PY, (p : ℝ) ^ (θ - 1) ≤ ∑ p ∈ PY, Real.exp 1 * (1 / (p : ℝ)) :=
                Finset.sum_le_sum hf
            _ = Real.exp 1 * ∑ p ∈ PY, (1 : ℝ) / p := by rw [Finset.mul_sum]
            _ ≤ Real.exp 1 * (Real.log W + 2) :=
                mul_le_mul_of_nonneg_left (sum_inv_prime_le PY hPYp hW1 hPYW)
                  (Real.exp_pos 1).le
  have hK0nn : (0 : ℝ) ≤ (Kth : ℝ) ^ (-θ) := by positivity
  exact hA.trans (mul_le_mul_of_nonneg_left hprod hK0nn)

open Classical in
/-- The number of points of `A` with `s ∣ δ` (3.2). -/
theorem count_dvd_delta {P : Params} {q rq : ℕ} (hq : q.Prime) (A : Finset (ℤ × ℤ))
    (hA : A ⊆ P.latBoxPrim q rq) (δ : ℤ × ℤ → ℕ)
    (H1 : ∀ s : ℕ, Nat.Coprime s q → ∀ w ∈ A, ∀ w' ∈ A, s ∣ δ w → s ∣ δ w' →
      (s : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1)
    (H3 : ∀ w ∈ A, ¬ q ∣ δ w) (s : ℕ) (hs : 0 < s) :
    (((A.filter fun w => s ∣ δ w).card : ℕ) : ℝ) ≤
      1 + 5 / 24 * (P.Efun q : ℝ) ^ 2 / ((q * s : ℕ) : ℝ) := by
  by_cases hqs : q ∣ s
  · have h0 : (A.filter fun w => s ∣ δ w) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro w hw hsw
      exact H3 w hw (hqs.trans hsw)
    rw [h0, Finset.card_empty, Nat.cast_zero]
    have : (0 : ℝ) ≤ 5 / 24 * (P.Efun q : ℝ) ^ 2 / ((q * s : ℕ) : ℝ) := by positivity
    linarith
  · have hcop : Nat.Coprime s q := ((Nat.Prime.coprime_iff_not_dvd hq).2 hqs).symm
    refine Params.box_count_dvd _
      ((Finset.filter_subset (fun w => s ∣ δ w) A).trans hA) (q * s) (Nat.mul_pos hq.pos hs) ?_
    intro w hw w' hw'
    obtain ⟨hwA, hsw⟩ := Finset.mem_filter.1 hw
    obtain ⟨hwA', hsw'⟩ := Finset.mem_filter.1 hw'
    have hqd := Params.q_dvd_cross (hA hwA) (hA hwA')
    have hcopZ : IsCoprime (q : ℤ) (s : ℤ) := Nat.isCoprime_iff_coprime.2 hcop.symm
    push_cast
    exact hcopZ.mul_dvd hqd (H1 s hcop w hwA w' hwA' hsw hsw')

open Classical in
/-- (E1): a prime `p > K₀` dividing `Y` and `Δ'_t(a)`; `≤ ω(Y)(1 + 5E²/(24 q K₀))` points. -/
theorem condII_E1 {P : Params} {q rq : ℕ} (hq : q.Prime) (A : Finset (ℤ × ℤ))
    (hA : A ⊆ P.latBoxPrim q rq) (δ : ℤ × ℤ → ℕ)
    (H1 : ∀ s : ℕ, Nat.Coprime s q → ∀ w ∈ A, ∀ w' ∈ A, s ∣ δ w → s ∣ δ w' →
      (s : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1)
    (H3 : ∀ w ∈ A, ¬ q ∣ δ w) (Y K0 W : ℕ) (hY : Y ≠ 0) (hK0 : 0 < K0)
    (hW : Y.primeFactors.card ≤ W) :
    (((A.filter fun w => ∃ p, p.Prime ∧ p ∣ Y ∧ K0 < p ∧ p ∣ δ w).card : ℕ) : ℝ) ≤
      W * (1 + 5 / 24 * (P.Efun q : ℝ) ^ 2 / ((q * K0 : ℕ) : ℝ)) := by
  have hqpos : 0 < q := hq.pos
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = Y.primeFactors.filter (fun p => K0 < p) := ⟨_, rfl⟩
  have hsub : (A.filter fun w => ∃ p, p.Prime ∧ p ∣ Y ∧ K0 < p ∧ p ∣ δ w) ⊆
      T.biUnion (fun p => A.filter fun w => p ∣ δ w) := by
    intro w hw
    obtain ⟨hwA, p, hp, hpY, hKp, hpd⟩ := Finset.mem_filter.1 hw
    refine Finset.mem_biUnion.2 ⟨p, ?_, Finset.mem_filter.2 ⟨hwA, hpd⟩⟩
    rw [hT]
    exact Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, hpY, hY⟩, hKp⟩
  have hterm : ∀ p ∈ T, (((A.filter fun w => p ∣ δ w).card : ℕ) : ℝ) ≤
      1 + 5 / 24 * (P.Efun q : ℝ) ^ 2 / ((q * K0 : ℕ) : ℝ) := by
    intro p hp
    rw [hT] at hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hp1).pos
    refine (count_dvd_delta hq A hA δ H1 H3 p hp0).trans ?_
    have hle : ((q * K0 : ℕ) : ℝ) ≤ ((q * p : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left q hp2.le
    have hpos : (0 : ℝ) < ((q * K0 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hqpos hK0
    have h5 : (0 : ℝ) ≤ 5 / 24 * (P.Efun q : ℝ) ^ 2 := by positivity
    have := div_le_div_of_nonneg_left h5 hpos hle
    linarith
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h1' : (((A.filter fun w => ∃ p, p.Prime ∧ p ∣ Y ∧ K0 < p ∧ p ∣ δ w).card : ℕ) : ℝ) ≤
      ∑ p ∈ T, (((A.filter fun w => p ∣ δ w).card : ℕ) : ℝ) := by exact_mod_cast h1
  have h2 := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have hTW : (T.card : ℝ) ≤ W := by
    rw [hT]; exact_mod_cast (Finset.card_filter_le _ _).trans hW
  have hnn : 0 ≤ 1 + 5 / 24 * (P.Efun q : ℝ) ^ 2 / ((q * K0 : ℕ) : ℝ) := by positivity
  exact h1'.trans (h2.trans (mul_le_mul_of_nonneg_right hTW hnn))

open Classical in
/-- (E2): a prime `p ≤ K₀` with `p^{e_{H₀}(p)+1} ∣ Δ'_t(a)`; `≤ K₀ + 1` points (3.2 second half). -/
theorem condII_E2 {P : Params} {q rq : ℕ} (hq : q.Prime) (A : Finset (ℤ × ℤ))
    (δ : ℤ × ℤ → ℕ)
    (H2 : ∀ s : ℕ, Nat.Coprime s q → 5 * (P.Efun q : ℤ) ^ 2 < 32 * (q * s : ℕ) →
      ∀ w ∈ A, ∀ w' ∈ A, s ∣ δ w → s ∣ δ w' → w = w')
    (H3 : ∀ w ∈ A, ¬ q ∣ δ w) (Y K0 : ℕ) (eH : ℕ → ℕ)
    (hbig : ∀ p, p.Prime → 5 * (P.Efun q : ℤ) ^ 2 < 32 * (q * p ^ (eH p + 1) : ℕ)) :
    (A.filter fun w => ∃ p, p.Prime ∧ p ∣ Y ∧ p ≤ K0 ∧ p ^ (eH p + 1) ∣ δ w).card ≤ K0 + 1 := by
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Finset.range (K0 + 1)).filter Nat.Prime := ⟨_, rfl⟩
  have hsub : (A.filter fun w => ∃ p, p.Prime ∧ p ∣ Y ∧ p ≤ K0 ∧ p ^ (eH p + 1) ∣ δ w) ⊆
      T.biUnion (fun p => A.filter fun w => p ^ (eH p + 1) ∣ δ w) := by
    intro w hw
    obtain ⟨hwA, p, hp, hpY, hKp, hpd⟩ := Finset.mem_filter.1 hw
    refine Finset.mem_biUnion.2 ⟨p, ?_, Finset.mem_filter.2 ⟨hwA, hpd⟩⟩
    rw [hT]
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hKp), hp⟩
  have hterm : ∀ p ∈ T, (A.filter fun w => p ^ (eH p + 1) ∣ δ w).card ≤ 1 := by
    intro p hp
    rw [hT] at hp
    have hpp : p.Prime := (Finset.mem_filter.1 hp).2
    apply Finset.card_le_one.2
    intro a ha b hb
    obtain ⟨haA, had⟩ := Finset.mem_filter.1 ha
    obtain ⟨hbA, hbd⟩ := Finset.mem_filter.1 hb
    have hcop : Nat.Coprime (p ^ (eH p + 1)) q :=
      ((Nat.Prime.coprime_iff_not_dvd hq).2 (fun h => H3 a haA (h.trans had))).symm
    exact H2 _ hcop (hbig p hpp) a haA b hbA had hbd
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ p ∈ T, (A.filter fun w => p ^ (eH p + 1) ∣ δ w).card ≤ T.card := by
    calc ∑ p ∈ T, (A.filter fun w => p ^ (eH p + 1) ∣ δ w).card ≤ ∑ _p ∈ T, 1 :=
          Finset.sum_le_sum hterm
      _ = T.card := by simp
  have h3 : T.card ≤ K0 + 1 := by
    rw [hT]; exact (Finset.card_filter_le _ _).trans (by simp)
  exact h1.trans (h2.trans h3)

open Classical in
/-- (E3): the product of the primes of `PY` dividing `Δ'_t(a)` exceeds `Kth`; by Rankin's trick
`≤ Kth·K₀ + (5E²/(24q)) Kth^{-θ} e^{e(ln W+2)}` points (`paper.txt:2178–2195`). -/
theorem condII_E3 {P : Params} {q rq : ℕ} (hq : q.Prime) (A : Finset (ℤ × ℤ))
    (hA : A ⊆ P.latBoxPrim q rq) (δ : ℤ × ℤ → ℕ)
    (H1 : ∀ s : ℕ, Nat.Coprime s q → ∀ w ∈ A, ∀ w' ∈ A, s ∣ δ w → s ∣ δ w' →
      (s : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1)
    (H3 : ∀ w ∈ A, ¬ q ∣ δ w) (K0 Kth W : ℕ) (hK0 : 3 ≤ K0) (hKth : 1 ≤ Kth) (hW1 : 1 ≤ W)
    (PY : Finset ℕ) (hPYp : ∀ p ∈ PY, p.Prime) (hPYK : ∀ p ∈ PY, p ≤ K0)
    (hPYW : PY.card ≤ W) :
    (((A.filter fun w => Kth < ∏ p ∈ PY.filter (fun p => p ∣ δ w), p).card : ℕ) : ℝ) ≤
      ((Kth * K0 : ℕ) : ℝ) + 5 / 24 * (P.Efun q : ℝ) ^ 2 / q *
        ((Kth : ℝ) ^ (-(1 / Real.log K0)) * Real.exp (Real.exp 1 * (Real.log W + 2))) := by
  obtain ⟨QQ, hQQ⟩ : ∃ QQ : Finset (Finset ℕ), QQ = PY.powerset.filter
      (fun Q => Kth < ∏ p ∈ Q, p ∧ ∏ p ∈ Q, p ≤ Kth * K0) := ⟨_, rfl⟩
  have hQQsub : QQ ⊆ PY.powerset := by rw [hQQ]; exact Finset.filter_subset _ _
  have hQQbig : ∀ Q ∈ QQ, Kth < ∏ p ∈ Q, p := by
    intro Q hQ; rw [hQQ] at hQ; exact (Finset.mem_filter.1 hQ).2.1
  have hQQle : ∀ Q ∈ QQ, ∏ p ∈ Q, p ≤ Kth * K0 := by
    intro Q hQ; rw [hQQ] at hQ; exact (Finset.mem_filter.1 hQ).2.2
  have hsub : (A.filter fun w => Kth < ∏ p ∈ PY.filter (fun p => p ∣ δ w), p) ⊆
      QQ.biUnion (fun Q => A.filter fun w => ∏ p ∈ Q, p ∣ δ w) := by
    intro w hw
    obtain ⟨hwA, hgt⟩ := Finset.mem_filter.1 hw
    obtain ⟨U, hUT, hU1, hU2⟩ := exists_prefix_prod_gt (PY.filter (fun p => p ∣ δ w))
      (fun p => p) Kth K0 hKth (fun p hp => hPYK p (Finset.mem_filter.1 hp).1) hgt
    refine Finset.mem_biUnion.2 ⟨U, ?_, Finset.mem_filter.2 ⟨hwA, ?_⟩⟩
    · rw [hQQ]
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hUT.trans (Finset.filter_subset _ _)),
        hU1, hU2⟩
    · exact Finset.prod_primes_dvd (δ w)
        (fun p hp => (hPYp p (Finset.filter_subset _ _ (hUT hp))).prime)
        (fun p hp => (Finset.mem_filter.1 (hUT hp)).2)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hcardQ : ∀ Q ∈ QQ, (((A.filter fun w => ∏ p ∈ Q, p ∣ δ w).card : ℕ) : ℝ) ≤
      1 + 5 / 24 * (P.Efun q : ℝ) ^ 2 / q * (1 / ((∏ p ∈ Q, p : ℕ) : ℝ)) := by
    intro Q hQ
    have hs : 0 < ∏ p ∈ Q, p := by have := hQQbig Q hQ; omega
    refine (count_dvd_delta hq A hA δ H1 H3 _ hs).trans (le_of_eq ?_)
    push_cast
    rw [mul_one_div, div_div]
  -- the number of subsets
  have hQQcard : QQ.card ≤ Kth * K0 := by
    have hmaps : Set.MapsTo (fun Q : Finset ℕ => ∏ p ∈ Q, p) (QQ : Set (Finset ℕ))
        ((Finset.Icc 1 (Kth * K0) : Finset ℕ) : Set ℕ) := by
      intro Q hQ
      have hQ' : Q ∈ QQ := hQ
      have h1 := hQQbig Q hQ'
      have h2 := hQQle Q hQ'
      exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by show 1 ≤ ∏ p ∈ Q, p; omega, h2⟩)
    have hinj : Set.InjOn (fun Q : Finset ℕ => ∏ p ∈ Q, p) (QQ : Set (Finset ℕ)) := by
      intro Q₁ h₁ Q₂ h₂ heq
      have h₁' : Q₁ ∈ QQ := h₁
      have h₂' : Q₂ ∈ QQ := h₂
      have hp₁ : ∀ p ∈ Q₁, p.Prime := fun p hp => hPYp p (Finset.mem_powerset.1 (hQQsub h₁') hp)
      have hp₂ : ∀ p ∈ Q₂, p.Prime := fun p hp => hPYp p (Finset.mem_powerset.1 (hQQsub h₂') hp)
      calc Q₁ = (∏ p ∈ Q₁, p).primeFactors := (Nat.primeFactors_prod hp₁).symm
        _ = (∏ p ∈ Q₂, p).primeFactors := by
          rw [show ∏ p ∈ Q₁, p = ∏ p ∈ Q₂, p from heq]
        _ = Q₂ := Nat.primeFactors_prod hp₂
    have := Finset.card_le_card_of_injOn _ hmaps hinj
    simpa using this
  have hrank := rankin_sum PY hPYp hPYK hK0 hW1 hPYW hKth QQ hQQsub hQQbig
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h1' : (((A.filter fun w => Kth < ∏ p ∈ PY.filter (fun p => p ∣ δ w), p).card : ℕ) : ℝ) ≤
      ∑ Q ∈ QQ, (((A.filter fun w => ∏ p ∈ Q, p ∣ δ w).card : ℕ) : ℝ) := by exact_mod_cast h1
  have h2 := Finset.sum_le_sum hcardQ
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at h2
  have hnn : 0 ≤ 5 / 24 * (P.Efun q : ℝ) ^ 2 / q := by positivity
  have h3 : (QQ.card : ℝ) ≤ ((Kth * K0 : ℕ) : ℝ) := by exact_mod_cast hQQcard
  have h4 := mul_le_mul_of_nonneg_left hrank hnn
  linarith

/-- Pure number theory for condition (ii) (`paper.txt:2189–2195`): if `n = Δ'_t(a)` has no prime
`> K₀` dividing `Y`, no `p^{e(p)+1} ∣ n` for `p ∣ Y`, obeys (iii′), and the product `M` of the
primes `≤ K₀` of `Y` dividing `n` is `≤ Kth`, then `gcd(n, Y) ≤ K₀ Kth` and `rad gcd(n, Y) ≤ Kth`. -/
theorem condII_small_part (n Y K0 H0 Kth : ℕ) (eH : ℕ → ℕ) (hn : n ≠ 0)
    (hspec : ∀ p, p.Prime → p ^ eH p ≤ H0)
    (h1 : ∀ p, p.Prime → p ∣ Y → p ∣ n → p ≤ K0)
    (h2 : ∀ p, p.Prime → p ∣ Y → p ≤ K0 → ¬ p ^ (eH p + 1) ∣ n)
    (hIII : ∏ p ∈ n.primeFactors.filter (fun p => p ^ 2 ≤ H0 ∧ 2 ≤ n.factorization p),
        p ^ min (n.factorization p) (eH p) ≤ K0)
    (hM : ∏ p ∈ ((Finset.range (K0 + 1)).filter fun p => p.Prime ∧ p ∣ Y).filter
        (fun p => p ∣ n), p ≤ Kth) :
    Nat.gcd n Y ≤ K0 * Kth ∧ ∏ p ∈ (Nat.gcd n Y).primeFactors, p ≤ Kth := by
  classical
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd n Y := ⟨_, rfl⟩
  rw [← hg]
  have hg0 : g ≠ 0 := by rw [hg]; exact (Nat.gcd_pos_of_pos_left _ hnpos).ne'
  have hgn : g ∣ n := by rw [hg]; exact Nat.gcd_dvd_left _ _
  have hgY : g ∣ Y := by rw [hg]; exact Nat.gcd_dvd_right _ _
  obtain ⟨M, hMdef⟩ : ∃ M : Finset ℕ, M = ((Finset.range (K0 + 1)).filter
      fun p => p.Prime ∧ p ∣ Y).filter (fun p => p ∣ n) := ⟨_, rfl⟩
  rw [← hMdef] at hM
  have hpf : ∀ p ∈ g.primeFactors, p.Prime ∧ p ∈ M ∧ g.factorization p ≤ n.factorization p ∧
      n.factorization p ≤ eH p := by
    intro p hp
    obtain ⟨hpp, hpg, -⟩ := Nat.mem_primeFactors.1 hp
    have hpn : p ∣ n := hpg.trans hgn
    have hpY : p ∣ Y := hpg.trans hgY
    have hpK : p ≤ K0 := h1 p hpp hpY hpn
    refine ⟨hpp, ?_, ?_, ?_⟩
    · rw [hMdef]
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hpK), hpp, hpY⟩, hpn⟩
    · have hd : p ^ g.factorization p ∣ n := (Nat.ordProj_dvd g p).trans hgn
      exact (hpp.pow_dvd_iff_le_factorization hn).1 hd
    · by_contra hlt
      push_neg at hlt
      exact h2 p hpp hpY hpK ((hpp.pow_dvd_iff_le_factorization hn).2 hlt)
  have hsplit : g = (∏ p ∈ g.primeFactors.filter (fun p => 2 ≤ g.factorization p),
      p ^ g.factorization p) *
      ∏ p ∈ g.primeFactors.filter (fun p => ¬ 2 ≤ g.factorization p), p ^ g.factorization p := by
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_primeFactors_pow_factorization hg0
  have hMn : ∀ p ∈ M, p ∣ n := by
    intro p hp; rw [hMdef] at hp; exact (Finset.mem_filter.1 hp).2
  have hMpos : 0 < ∏ p ∈ M, p := by
    apply Finset.prod_pos
    intro p hp
    rw [hMdef] at hp
    exact (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.1.pos
  -- the powerful part is at most `K₀`
  have hA : ∏ p ∈ g.primeFactors.filter (fun p => 2 ≤ g.factorization p),
      p ^ g.factorization p ≤ K0 := by
    refine le_trans (Nat.le_of_dvd ?_ ?_) hIII
    · apply Finset.prod_pos
      intro p hp
      exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos _
    · have h1' : ∏ p ∈ g.primeFactors.filter (fun p => 2 ≤ g.factorization p),
          p ^ g.factorization p ∣ ∏ p ∈ g.primeFactors.filter (fun p => 2 ≤ g.factorization p),
            p ^ min (n.factorization p) (eH p) := by
        apply Finset.prod_dvd_prod_of_dvd
        intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
        obtain ⟨-, -, hle, hle2⟩ := hpf p hp1
        exact pow_dvd_pow p (le_min hle (hle.trans hle2))
      have h2' : ∏ p ∈ g.primeFactors.filter (fun p => 2 ≤ g.factorization p),
          p ^ min (n.factorization p) (eH p) ∣
          ∏ p ∈ n.primeFactors.filter (fun p => p ^ 2 ≤ H0 ∧ 2 ≤ n.factorization p),
            p ^ min (n.factorization p) (eH p) := by
        apply Finset.prod_dvd_prod_of_subset
        intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
        obtain ⟨hpp, hpM, hle, hle2⟩ := hpf p hp1
        have hpn : p ∣ n := hMn p hpM
        have hv2 : 2 ≤ n.factorization p := hp2.trans hle
        refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hpp, hpn, hn⟩, ?_, hv2⟩
        exact (pow_le_pow_right₀ hpp.one_lt.le (hv2.trans hle2)).trans (hspec p hpp)
      exact h1'.trans h2'
  -- the squarefree part divides the product over `M`
  have hB : ∏ p ∈ g.primeFactors.filter (fun p => ¬ 2 ≤ g.factorization p),
      p ^ g.factorization p ≤ Kth := by
    refine le_trans (Nat.le_of_dvd hMpos ?_) hM
    have e : ∏ p ∈ g.primeFactors.filter (fun p => ¬ 2 ≤ g.factorization p),
        p ^ g.factorization p = ∏ p ∈ g.primeFactors.filter (fun p => ¬ 2 ≤ g.factorization p), p := by
      apply Finset.prod_congr rfl
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpp, hpg, -⟩ := Nat.mem_primeFactors.1 hp1
      have h0 : 0 < g.factorization p := hpp.factorization_pos_of_dvd hg0 hpg
      have : g.factorization p = 1 := by omega
      rw [this, pow_one]
    rw [e]
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    exact (hpf p (Finset.mem_filter.1 hp).1).2.1
  have hrad : ∏ p ∈ g.primeFactors, p ≤ Kth := by
    refine le_trans (Nat.le_of_dvd hMpos ?_) hM
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    exact (hpf p hp).2.1
  refine ⟨?_, hrad⟩
  rw [hsplit]
  exact Nat.mul_le_mul hA hB

namespace Params

variable {P : Params}

/-- `Δ_t(a) ≠ 0` for `a ∈ Λ_{q,r_q} ∩ B_q` (`a ≤ E_q < a*_t`, `paper.txt:2123`). -/
theorem Delta_ne_zero {D : AncestorData} {w : ℤ × ℤ} (hw : w ∈ P.latBoxPrim D.q D.rq)
    (t : Fin D.r) (h1 : 1 ≤ (D.astar t).1) (h2 : 1 ≤ (D.astar t).2)
    (hg : Int.gcd (D.astar t).1 (D.astar t).2 = 1) (h4 : 4 * (P.Efun D.q : ℤ) < (D.astar t).1) :
    D.Δ t w ≠ 0 := by
  intro h0
  have hz : (D.astar t).2 * w.1 - (D.astar t).1 * w.2 = 0 := Int.natAbs_eq_zero.1 h0
  obtain ⟨hB, -, hp⟩ := mem_latBoxPrim hw
  obtain ⟨b1, b2, b3, b4⟩ := Bq_bounds hB
  obtain ⟨n1, n2⟩ := Bq_nonneg hB
  have heq := eq_of_cross_eq_zero (w := D.astar t) (w' := w) (by linarith) (by linarith) n1 n2
    hg hp (by linarith)
  have h5 : (D.astar t).1 = w.1 := by rw [heq]
  have hE : (0 : ℤ) ≤ (P.Efun D.q : ℤ) := by positivity
  linarith

/-- `R_anc ≠ 0` (`a*_t` are pairwise distinct primitive points). -/
theorem Ranc_ne_zero (D : AncestorData) (hinj : Function.Injective D.astar)
    (hast : ∀ t, 1 ≤ (D.astar t).1 ∧ 1 ≤ (D.astar t).2 ∧
      Int.gcd (D.astar t).1 (D.astar t).2 = 1) : D.Ranc ≠ 0 := by
  unfold AncestorData.Ranc
  refine Finset.prod_ne_zero_iff.2 fun t₁ _ => Finset.prod_ne_zero_iff.2 fun t₂ _ => ?_
  by_cases h : t₁ < t₂
  · rw [if_pos h]
    intro h0
    have hz := Int.natAbs_eq_zero.1 h0
    obtain ⟨a1, a2, a3⟩ := hast t₁
    obtain ⟨b1, b2, b3⟩ := hast t₂
    have heq := eq_of_cross_eq_zero (w := D.astar t₁) (w' := D.astar t₂) (by linarith)
      (by linarith) (by linarith) (by linarith) a3 b3 (by linarith)
    exact (ne_of_lt h) (hinj heq)
  · rw [if_neg h]; exact one_ne_zero

end Params

/-- `R_anc ≤ (N²)^{r²}` (each `|b*_{t₁} a*_{t₂} − a*_{t₁} b*_{t₂}| ≤ N²`). -/
theorem AncestorData.Ranc_le (D : AncestorData) (N : ℕ)
    (hast : ∀ t, 1 ≤ (D.astar t).1 ∧ (D.astar t).1 ≤ N ∧ 1 ≤ (D.astar t).2 ∧
      (D.astar t).2 ≤ N) : D.Ranc ≤ (N ^ 2) ^ (D.r * D.r) := by
  unfold AncestorData.Ranc
  have hterm : ∀ t₁ t₂ : Fin D.r, (if t₁ < t₂ then ((D.astar t₁).2 * (D.astar t₂).1 -
      (D.astar t₁).1 * (D.astar t₂).2).natAbs else 1) ≤ N ^ 2 := by
    intro t₁ t₂
    obtain ⟨a1, a2, a3, a4⟩ := hast t₁
    obtain ⟨b1, b2, b3, b4⟩ := hast t₂
    have hN : 1 ≤ N := by omega
    split_ifs
    · have e1 : (D.astar t₁).2 * (D.astar t₂).1 ≤ (N : ℤ) ^ 2 := by nlinarith
      have e2 : (D.astar t₁).1 * (D.astar t₂).2 ≤ (N : ℤ) ^ 2 := by nlinarith
      have e3 : 0 ≤ (D.astar t₁).2 * (D.astar t₂).1 := by nlinarith
      have e4 : 0 ≤ (D.astar t₁).1 * (D.astar t₂).2 := by nlinarith
      have h : (((D.astar t₁).2 * (D.astar t₂).1 -
          (D.astar t₁).1 * (D.astar t₂).2).natAbs : ℤ) ≤ (N : ℤ) ^ 2 := by
        rw [Int.natCast_natAbs]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      exact_mod_cast h
    · exact Nat.one_le_pow _ _ (by omega)
  have hinner : ∀ t₁ : Fin D.r, (∏ t₂ : Fin D.r, if t₁ < t₂ then ((D.astar t₁).2 *
      (D.astar t₂).1 - (D.astar t₁).1 * (D.astar t₂).2).natAbs else 1) ≤ (N ^ 2) ^ D.r := by
    intro t₁
    have := Finset.prod_le_pow_card (Finset.univ : Finset (Fin D.r))
      (fun t₂ => if t₁ < t₂ then ((D.astar t₁).2 * (D.astar t₂).1 -
        (D.astar t₁).1 * (D.astar t₂).2).natAbs else 1) (N ^ 2) (fun t₂ _ => hterm t₁ t₂)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have := Finset.prod_le_pow_card (Finset.univ : Finset (Fin D.r))
    (fun t₁ => ∏ t₂ : Fin D.r, if t₁ < t₂ then ((D.astar t₁).2 * (D.astar t₂).1 -
      (D.astar t₁).1 * (D.astar t₂).2).natAbs else 1) ((N ^ 2) ^ D.r) (fun t₁ _ => hinner t₁)
  rw [Finset.card_univ, Fintype.card_fin, ← pow_mul] at this
  exact this

set_option maxHeartbeats 1600000 in
/-- Numerics of step (ii) (`paper.txt:2189–2195`), with `K_th = ⌊E_gcd / K₀⌋` and
`W = ⌈(ln N)²⌉` (a bound for `ω(y*_t)`, `ω(R_anc)`): every one of the six exceptional sets is
`≤ ½ e^{−39(ln ln N)²}|A₀|`. -/
theorem condII_numeric : EvParams fun P =>
    3 ≤ P.K0 ∧ 1 ≤ P.Egcd / P.K0 ∧ 1 ≤ ⌈(log (P.N : ℝ)) ^ 2⌉₊ ∧
    ∀ a Qv : ℝ, L13 P.N 3.99 ≤ a → 0 ≤ Qv → Qv ≤ 110 * a →
      ((⌈(log (P.N : ℝ)) ^ 2⌉₊ : ℝ) * (1 + 5 / 24 * Qv / P.K0) ≤
          exp (-39 * P.llN ^ 2) / 2 * a) ∧
      ((P.K0 : ℝ) + 1 ≤ exp (-39 * P.llN ^ 2) / 2 * a) ∧
      (((P.Egcd / P.K0 * P.K0 : ℕ) : ℝ) + 5 / 24 * Qv *
          (((P.Egcd / P.K0 : ℕ) : ℝ) ^ (-(1 / log (P.K0 : ℝ))) *
            exp (exp 1 * (log (⌈(log (P.N : ℝ)) ^ 2⌉₊ : ℝ) + 2))) ≤
        exp (-39 * P.llN ^ 2) / 2 * a) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, eventually_loglog_ge ((10 : ℝ) ^ 10),
    eventually_loglog_cube_mul_log_quarter_le 165 (by norm_num)]
    with N hL hx0 hcube P hPN hP
  subst hPN
  unfold Params.llN
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = log (log (P.N : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = Lambda13 (P.N : ℝ) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (log (P.N : ℝ) + 1) ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  rw [← hx, ← hΛ, ← hE] at hcube
  rw [← hx] at hx0 ⊢
  have hlam2 : 10 ^ 5 * (x + 1) ^ 2 ≤ Λ := by rw [hΛ, hx]; exact hL.lamloglog
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlogN4 := hL.logN
  have hlogpos : (0 : ℝ) < log (P.N : ℝ) := by linarith
  have hlogN : log (P.N : ℝ) = exp x := by rw [hx, exp_log hlogpos]
  have hL13 : L13 P.N 3.99 = exp (3.99 * Λ) := by rw [hΛ]; rfl
  have hε0 : 0 < exp (-39 * x ^ 2) := exp_pos _
  -- constants
  have hx2 : (10 : ℝ) ^ 20 ≤ x ^ 2 := by nlinarith
  have hx4 : x ^ 2 ≤ x ^ 4 := by
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 (show (1 : ℝ) ≤ x ^ 2 by linarith))]
  have hexp1000 : (1001 : ℝ) ≤ exp 1000 := by linarith [add_one_le_exp (1000 : ℝ)]
  have hexp7 : (8 : ℝ) ≤ exp 7 := by linarith [add_one_le_exp (7 : ℝ)]
  have hexp3 : (4 : ℝ) ≤ exp 3 := by linarith [add_one_le_exp (3 : ℝ)]
  have hexpm1000 : exp (-1000) ≤ 1 / 1001 := by
    rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp1000
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by positivity) hlam2
  have hlamsq : 10 ^ 5 * x ^ 2 ≤ Λ := by
    have e : (10 : ℝ) ^ 5 * (x + 1) ^ 2 = 10 ^ 5 * x ^ 2 + 10 ^ 5 * (2 * x + 1) := by ring
    linarith
  have hxsq : x ≤ x ^ 2 := by
    rw [sq]
    calc x = x * 1 := (mul_one x).symm
      _ ≤ x * x := mul_le_mul_of_nonneg_left hx1 (by linarith)
  have hxxl : 10 ^ 10 * x ≤ x ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hx0 (by linarith)
  -- `K₀`
  obtain ⟨hK0lo, hK0hi⟩ := Params.K0_bounds hP hL
  rw [← hx] at hK0lo hK0hi
  have hK0ge3 : (3 : ℝ) ≤ P.K0 := by nlinarith [add_one_le_exp (159 * x ^ 2)]
  have hK0one : (1 : ℝ) ≤ P.K0 := by linarith
  have hK0nat : 3 ≤ P.K0 := by exact_mod_cast hK0ge3
  have hlogK0 : Real.log (P.K0 : ℝ) ≤ 161 * x ^ 2 := by
    have := Real.log_le_log (by linarith) hK0hi
    rwa [Real.log_exp] at this
  have hlogK0pos : 0 < Real.log (P.K0 : ℝ) := Real.log_pos (by linarith)
  -- `E_gcd` from above
  have hEg := (Params.expWin_bounds hP.Egcd_win).2
  have hLq := abs_le.1 hP.L1qh_err
  have hL1 := abs_le.1 hP.L1h_near
  have hη : (2 : ℝ)⁻¹ ^ 20 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hL1h0 : (0 : ℝ) ≤ P.L1h := by linarith
  have hq : (P.L1h : ℝ) ^ ((1 : ℝ) / 4) ≤ E := by
    rw [hE]; exact rpow_le_rpow hL1h0 (by linarith) (by norm_num)
  have hq0 : (1 : ℝ) ≤ (P.L1h : ℝ) ^ ((1 : ℝ) / 4) :=
    one_le_rpow (by linarith) (by norm_num)
  have hEg' : (P.Egcd : ℝ) ≤ exp (E + 3) := by
    refine hEg.trans ((two_exp_add_one_le ?_).trans (exp_le_exp.2 ?_))
    · linarith
    · linarith
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hEΛ : E + 3 ≤ Λ := by
    have h3 : 1 ≤ (x + 2) ^ 3 := one_le_pow₀ (by linarith)
    have h4 : 165 * (E + 1) ≤ 165 * (x + 2) ^ 3 * (E + 1) := by
      nlinarith [mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ E + 1 by linarith)]
    have hΛ3 : (3 : ℝ) ≤ Λ := by nlinarith [hlam2, hx2]
    linarith
  have hEgΛ : (P.Egcd : ℝ) ≤ exp Λ := hEg'.trans (exp_le_exp.2 hEΛ)
  -- `E_gcd` from below
  have hEglo := (Params.expWin_bounds hP.Egcd_win).1
  have hexp5 : x ^ 5 / 122880 ≤ exp (x / 4) := by
    have h := Real.pow_div_factorial_le_exp (x / 4) (show 0 ≤ x / 4 by linarith) 5
    have e : (((5 : ℕ).factorial : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [e] at h
    have e2 : (x / 4) ^ 5 / 120 = x ^ 5 / 122880 := by ring
    linarith
  have hY : 26000 * x ^ 4 ≤ exp (x / 4) := by
    have h5 : x ^ 5 = x * x ^ 4 := by ring
    have h6 := mul_le_mul_of_nonneg_right hx0 (show (0 : ℝ) ≤ x ^ 4 by positivity)
    nlinarith
  have hLqlo : exp (x / 4) / 2 - 1 ≤ (P.L1qh : ℝ) := by
    have h1 : log (P.N : ℝ) / 2 ≤ (P.L1h : ℝ) := by linarith
    have h2 : (log (P.N : ℝ) / 2) ^ ((1 : ℝ) / 4) ≤ (P.L1h : ℝ) ^ ((1 : ℝ) / 4) :=
      rpow_le_rpow (by linarith) h1 (by norm_num)
    have h3 : (log (P.N : ℝ) / 2) ^ ((1 : ℝ) / 4) =
        log (P.N : ℝ) ^ ((1 : ℝ) / 4) / (2 : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.div_rpow hlogpos.le (by norm_num) _
    have h4 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := rpow_one 2
    have h5 : log (P.N : ℝ) ^ ((1 : ℝ) / 4) = exp (x / 4) := by
      rw [rpow_def_of_pos hlogpos, hx]; congr 1; ring
    have h6 : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 4) := rpow_pos_of_pos (by norm_num) _
    have h7 : exp (x / 4) / 2 ≤ log (P.N : ℝ) ^ ((1 : ℝ) / 4) / (2 : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [h5]; exact div_le_div_of_nonneg_left (exp_pos _).le h6 h4
    linarith
  have hEgexp : exp (exp (x / 4) / 2 - 4) ≤ (P.Egcd : ℝ) := by
    have h1 : exp (exp (x / 4) / 2 - 1 - 3) ≤ exp ((P.L1qh : ℝ) - 3) :=
      exp_le_exp.2 (by linarith)
    have h2 : exp ((P.L1qh : ℝ) - 3) ≤ exp (P.L1qh : ℝ) / 4 := by
      rw [sub_eq_add_neg, exp_add]
      have h' : exp (-3 : ℝ) ≤ 1 / 4 := by
        rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp3
      have := mul_le_mul_of_nonneg_left h' (exp_pos (P.L1qh : ℝ)).le
      linarith
    have h3 : exp (P.L1qh : ℝ) / 4 ≤ exp (P.L1qh : ℝ) / 2 - 1 := by
      have h4e : (4 : ℝ) ≤ exp (P.L1qh : ℝ) :=
        hexp3.trans (exp_le_exp.2 (show (3 : ℝ) ≤ P.L1qh by linarith [hLqlo, hY, hx4, hx2]))
      have key : ∀ e : ℝ, 4 ≤ e → e / 4 ≤ e / 2 - 1 := fun e he => by linarith
      exact key _ h4e
    have h4 : exp (exp (x / 4) / 2 - 4) = exp (exp (x / 4) / 2 - 1 - 3) := by
      congr 1; ring
    rw [h4]
    exact h1.trans (h2.trans (h3.trans hEglo))
  -- `K_th = E_gcd / K₀`
  have hEgK : (P.K0 : ℝ) ≤ P.Egcd := by
    have h1 : exp (161 * x ^ 2) ≤ exp (exp (x / 4) / 2 - 4) :=
      exp_le_exp.2 (by linarith [hY, hx4, hx2])
    linarith
  have hKth1 : 1 ≤ P.Egcd / P.K0 :=
    Nat.div_pos (by exact_mod_cast hEgK) (by omega)
  obtain ⟨Kth, hKth⟩ : ∃ Kth : ℕ, Kth = P.Egcd / P.K0 := ⟨_, rfl⟩
  rw [← hKth] at hKth1 ⊢
  have hKthlo : exp (exp (x / 4) / 4) ≤ (Kth : ℝ) := by
    have h1 : (P.Egcd : ℝ) ≤ P.K0 * (Kth + 1) := by
      have := Nat.lt_mul_div_succ P.Egcd (show 0 < P.K0 by omega)
      rw [← hKth] at this
      exact_mod_cast this.le
    have h2 : (1 : ℝ) ≤ Kth := by exact_mod_cast hKth1
    have h3 : (P.Egcd : ℝ) ≤ P.K0 * (2 * Kth) := by
      have := mul_le_mul_of_nonneg_left (show (Kth : ℝ) + 1 ≤ 2 * Kth by linarith)
        (Nat.cast_nonneg P.K0)
      linarith
    have h4 : exp (exp (x / 4) / 2 - 4) ≤ exp (161 * x ^ 2) * (2 * Kth) := by
      calc exp (exp (x / 4) / 2 - 4) ≤ P.Egcd := hEgexp
        _ ≤ P.K0 * (2 * Kth) := h3
        _ ≤ exp (161 * x ^ 2) * (2 * Kth) := by
          apply mul_le_mul_of_nonneg_right hK0hi; positivity
    have h5 : exp (exp (x / 4) / 4) * (exp (161 * x ^ 2) * 2) ≤ exp (exp (x / 4) / 2 - 4) := by
      rw [← mul_assoc, ← exp_add]
      have : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      have h6 : exp (exp (x / 4) / 4 + 161 * x ^ 2) * 2 ≤
          exp (exp (x / 4) / 4 + 161 * x ^ 2) * exp 1 :=
        mul_le_mul_of_nonneg_left this (exp_pos _).le
      rw [← exp_add] at h6
      refine h6.trans (exp_le_exp.2 ?_)
      linarith [hY, hx4, hx2]
    have h7 : 0 < exp (161 * x ^ 2) * 2 := by positivity
    refine le_of_mul_le_mul_right ?_ h7
    linarith
  -- the key bound on `Kth^{-θ}`
  have hW1 : (1 : ℝ) ≤ (log (P.N : ℝ)) ^ 2 := by nlinarith
  have hWle : (⌈(log (P.N : ℝ)) ^ 2⌉₊ : ℝ) ≤ 2 * exp (2 * x) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (log (P.N : ℝ)) ^ 2 by positivity)
    have h2 : (log (P.N : ℝ)) ^ 2 = exp (2 * x) := by
      rw [hlogN, ← exp_nat_mul]; congr 1
    have h3 : 1 ≤ exp (2 * x) := one_le_exp (by linarith)
    linarith
  have hWge1 : (1 : ℝ) ≤ (⌈(log (P.N : ℝ)) ^ 2⌉₊ : ℝ) := by
    have := Nat.le_ceil ((log (P.N : ℝ)) ^ 2)
    linarith
  have hlogW : Real.log (⌈(log (P.N : ℝ)) ^ 2⌉₊ : ℝ) ≤ 2 * x + 1 := by
    have h1 := Real.log_le_log (by linarith) hWle
    rw [Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp] at h1
    have : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have hlogW0 : 0 ≤ Real.log (⌈(log (P.N : ℝ)) ^ 2⌉₊ : ℝ) := Real.log_nonneg hWge1
  have hKthpow : (Kth : ℝ) ^ (-(1 / Real.log (P.K0 : ℝ))) ≤ exp (-(40 * x ^ 2)) := by
    have hKpos : (0 : ℝ) < Kth := by exact_mod_cast hKth1
    rw [rpow_def_of_pos hKpos]
    apply exp_le_exp.2
    have h1 : exp (x / 4) / 4 ≤ Real.log (Kth : ℝ) := by
      have := Real.log_le_log (exp_pos _) hKthlo
      rwa [Real.log_exp] at this
    have h2 : 40 * x ^ 2 * Real.log (P.K0 : ℝ) ≤ Real.log (Kth : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlogK0 (show (0 : ℝ) ≤ 40 * x ^ 2 by positivity)
      nlinarith
    rw [show Real.log (Kth : ℝ) * (-(1 / Real.log (P.K0 : ℝ))) =
        -(Real.log (Kth : ℝ) / Real.log (P.K0 : ℝ)) by ring, neg_le_neg_iff,
      le_div_iff₀ hlogK0pos]
    linarith
  -- assemble
  refine ⟨hK0nat, hKth1, by exact_mod_cast hWge1, ?_⟩
  intro a Qv ha hQ0 hQa
  rw [hL13] at ha
  obtain ⟨Wr, hWr⟩ : ∃ Wr : ℝ, Wr = (⌈(log (P.N : ℝ)) ^ 2⌉₊ : ℝ) := ⟨_, rfl⟩
  rw [← hWr] at hWle hWge1 hlogW hlogW0 ⊢
  have ha0 : 0 < a := lt_of_lt_of_le (exp_pos _) ha
  have hε : exp (-39 * x ^ 2) * exp (39 * x ^ 2) = 1 := by
    rw [← exp_add]; simp
  have hεa : exp (-39 * x ^ 2) * exp (3.99 * Λ) ≤ exp (-39 * x ^ 2) * a :=
    mul_le_mul_of_nonneg_left ha hε0.le
  have hεapos : 0 < exp (-39 * x ^ 2) * a := mul_pos hε0 ha0
  have hbig : ∀ c : ℝ, c + 39 * x ^ 2 + 7 ≤ 3.99 * Λ →
      8 * exp c ≤ exp (-39 * x ^ 2) * exp (3.99 * Λ) := by
    intro c hc
    have h1 : exp c * exp (39 * x ^ 2) * exp 7 ≤ exp (3.99 * Λ) := by
      rw [← exp_add, ← exp_add]; exact exp_le_exp.2 hc
    have h2 : exp c * exp (39 * x ^ 2) * 8 ≤ exp c * exp (39 * x ^ 2) * exp 7 :=
      mul_le_mul_of_nonneg_left hexp7 (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hε0.le
    have h4 : exp (-39 * x ^ 2) * (exp c * exp (39 * x ^ 2) * 8) = 8 * exp c := by
      have : exp (-39 * x ^ 2) * (exp c * exp (39 * x ^ 2) * 8) =
          (exp (-39 * x ^ 2) * exp (39 * x ^ 2)) * (exp c * 8) := by ring
      rw [this, hε]; ring
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- B1
    have hK0inv : 1 / (P.K0 : ℝ) ≤ 4 * exp (-(159 * x ^ 2)) := by
      rw [div_le_iff₀ (by linarith)]
      have e : exp (-(159 * x ^ 2)) * exp (159 * x ^ 2) = 1 := by rw [← exp_add]; simp
      have := mul_le_mul_of_nonneg_left hK0lo (exp_pos (-(159 * x ^ 2))).le
      nlinarith
    have h1 : Wr ≤ exp (-39 * x ^ 2) / 4 * a := by
      have := hbig (2 * x) (by linarith [hlamsq, hxsq, hx2])
      linarith
    have h2 : Wr * (5 / 24 * Qv / P.K0) ≤ exp (-39 * x ^ 2) / 4 * a := by
      have e1 : 5 / 24 * Qv / (P.K0 : ℝ) = 5 / 24 * Qv * (1 / P.K0) := by ring
      have e2 : 5 / 24 * Qv ≤ 23 * a := by linarith
      have e3 : 5 / 24 * Qv * (1 / (P.K0 : ℝ)) ≤ 23 * a * (4 * exp (-(159 * x ^ 2))) :=
        mul_le_mul e2 hK0inv (by positivity) (by positivity)
      have e4 : Wr * (5 / 24 * Qv / P.K0) ≤
          2 * exp (2 * x) * (23 * a * (4 * exp (-(159 * x ^ 2)))) := by
        rw [e1]; exact mul_le_mul hWle e3 (by positivity) (by positivity)
      have e5 : 2 * exp (2 * x) * (23 * a * (4 * exp (-(159 * x ^ 2)))) =
          184 * a * exp (2 * x - 159 * x ^ 2) := by
        rw [sub_eq_add_neg, exp_add]; ring
      have e6 : exp (2 * x - 159 * x ^ 2) =
          exp (-39 * x ^ 2) * exp (2 * x - 120 * x ^ 2) := by
        rw [← exp_add]; congr 1; ring
      have e7 : exp (2 * x - 120 * x ^ 2) ≤ 1 / 1001 := by
        refine le_trans (exp_le_exp.2 ?_) hexpm1000; linarith [hxxl, hx2]
      calc Wr * (5 / 24 * Qv / P.K0) ≤ 184 * a * exp (2 * x - 159 * x ^ 2) :=
            e4.trans (le_of_eq e5)
        _ = 184 * a * (exp (-39 * x ^ 2) * exp (2 * x - 120 * x ^ 2)) := by rw [e6]
        _ ≤ 184 * a * (exp (-39 * x ^ 2) * (1 / 1001)) := by gcongr
        _ ≤ exp (-39 * x ^ 2) / 4 * a := by linarith [hεapos]
    have e : Wr * (1 + 5 / 24 * Qv / P.K0) = Wr + Wr * (5 / 24 * Qv / P.K0) := by ring
    rw [e]
    linarith
  · -- B2
    have hc := hbig (161 * x ^ 2) (by linarith [hlamsq, hxsq, hx2])
    have h1 : (P.K0 : ℝ) + 1 ≤ 2 * exp (161 * x ^ 2) := by
      have := one_le_exp (show (0 : ℝ) ≤ 161 * x ^ 2 by positivity)
      linarith
    linarith
  · -- B3
    have hnat : ((Kth * P.K0 : ℕ) : ℝ) ≤ P.Egcd := by
      have : Kth * P.K0 ≤ P.Egcd := by rw [hKth]; exact Nat.div_mul_le_self _ _
      exact_mod_cast this
    have hA : exp Λ ≤ exp (-39 * x ^ 2) / 4 * a := by
      have := hbig Λ (by linarith [hlamsq, hxsq, hx2])
      linarith
    have hT : (Kth : ℝ) ^ (-(1 / Real.log (P.K0 : ℝ))) *
        exp (exp 1 * (Real.log Wr + 2)) ≤ exp (-39 * x ^ 2) / 1001 := by
      have h1 : exp 1 * (Real.log Wr + 2) ≤ 3 * (2 * x + 3) :=
        mul_le_mul (by linarith [exp_one_lt_d9]) (by linarith) (by linarith) (by norm_num)
      have h2 : exp (exp 1 * (Real.log Wr + 2)) ≤ exp (6 * x + 9) :=
        exp_le_exp.2 (by linarith)
      have h3 := mul_le_mul hKthpow h2 (exp_pos _).le (exp_pos _).le
      have h4 : exp (-(40 * x ^ 2)) * exp (6 * x + 9) =
          exp (-39 * x ^ 2) * exp (-(x ^ 2) + 6 * x + 9) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      have h5 : exp (-(x ^ 2) + 6 * x + 9) ≤ 1 / 1001 := by
        refine le_trans (exp_le_exp.2 ?_) hexpm1000; linarith [hxxl, hx2]
      have h6 := mul_le_mul_of_nonneg_left h5 hε0.le
      calc _ ≤ exp (-(40 * x ^ 2)) * exp (6 * x + 9) := h3
        _ = exp (-39 * x ^ 2) * exp (-(x ^ 2) + 6 * x + 9) := h4
        _ ≤ exp (-39 * x ^ 2) * (1 / 1001) := h6
        _ = exp (-39 * x ^ 2) / 1001 := by ring
    have hB : 5 / 24 * Qv * ((Kth : ℝ) ^ (-(1 / Real.log (P.K0 : ℝ))) *
        exp (exp 1 * (Real.log Wr + 2))) ≤ exp (-39 * x ^ 2) / 4 * a := by
      have e2 : 5 / 24 * Qv ≤ 23 * a := by linarith
      have := mul_le_mul e2 hT (by positivity) (by positivity)
      linarith [hεapos]
    linarith [hnat, hEgΛ, hA, hB]

open Classical in
/-- **L3.6(4) step (ii), one index `t`** (`paper.txt:2166–2195`): for `Y ∈ {y*_t, R_anc}`,
large prime factors and high prime powers delete `≤ e^{−150(ln ln N)²}|A₀|` points each; on the
remaining points obeying (iii′), the product of the small primes of `Y` dividing `Δ'_t(a)` is
bounded (Rankin's trick in place of the paper's `m`-th moment). -/
theorem condII_fail_card_le : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ t : Fin D.r,
      (((P.latBoxPrim D.q D.rq).filter fun w =>
          (∀ t', P.CondIII D t' w) ∧ ¬ P.CondII D t w).card : ℝ) ≤
        4 * exp (-39 * P.llN ^ 2) * (P.latBoxPrim D.q D.rq).card := by
  have H := Params.latBoxPrim_card_ge.and (Params.latBoxPrim_card_ge_E.and
    (condII_numeric.and Params.evLargeN))
  refine H.mono fun P hP ⟨hge, hE, ⟨hK3, hKth1, hW1, hnum⟩, hL⟩ => ?_
  intro g₀ g₁ D hD t
  have hD' := hD
  obtain ⟨hbase, hqp, hBq, hqQ, hqexc, hrq, hns, hrJ, hinj, hast, hy⟩ := hD
  have hq0 : 0 < D.q := hqp.pos
  have hge' := hge D.q D.rq hqp hBq hqQ hrq hns
  have hE' := hE D.q D.rq hqp hBq hqQ hrq hns
  obtain ⟨A, hA⟩ : ∃ A : Finset (ℤ × ℤ), A = P.latBoxPrim D.q D.rq := ⟨_, rfl⟩
  rw [← hA] at hge' hE' ⊢
  have hAsub : A ⊆ P.latBoxPrim D.q D.rq := by subst hA; exact Finset.Subset.refl _
  have hΛh := abs_le.1 hP.Λ13h_near
  have hlam := hL.lam
  have hL1 : (1 : ℝ) ≤ P.Λ13h := by linarith
  have hH0 : exp (4 * (P.Λ13h : ℝ)) ≤ P.H0 := by
    have := (Params.expWin_bounds hP.H0_win).1
    have h1 : exp (21 / 5 * (P.Λ13h : ℝ)) =
        exp (4 * (P.Λ13h : ℝ)) * exp (1 / 5 * (P.Λ13h : ℝ)) := by
      rw [← exp_add]; ring_nf
    have h2 : 4 ≤ exp (1 / 5 * (P.Λ13h : ℝ)) := by
      have : (3 : ℝ) ≤ 1 / 5 * (P.Λ13h : ℝ) := by linarith
      linarith [add_one_le_exp (1 / 5 * (P.Λ13h : ℝ))]
    have h3 : 1 ≤ exp (4 * (P.Λ13h : ℝ)) := one_le_exp (by linarith)
    nlinarith
  have hH01 : 1 ≤ P.H0 := by
    have : (1 : ℝ) ≤ P.H0 := le_trans (one_le_exp (by linarith)) hH0
    exact_mod_cast this
  have hspec : ∀ p, p.Prime → p ^ P.eH0 p ≤ P.H0 := by
    intro p hp
    have := Nat.findGreatest_spec (P := fun e => p ^ e ≤ P.H0) (Nat.zero_le P.H0)
      (by rw [pow_zero]; exact hH01)
    exact this
  have hbigH : ∀ p, p.Prime →
      5 * (P.Efun D.q : ℤ) ^ 2 < 32 * (D.q * p ^ (P.eH0 p + 1) : ℕ) := by
    intro p hp
    have hlt : P.H0 < p ^ (P.eH0 p + 1) := by
      by_contra hle
      push_neg at hle
      have h1 : P.eH0 p + 1 ≤ P.H0 := le_trans (Nat.lt_pow_self hp.one_lt).le hle
      have h2 : P.eH0 p + 1 ≤ P.eH0 p := by
        show P.eH0 p + 1 ≤ Nat.findGreatest (fun e => p ^ e ≤ P.H0) P.H0
        exact Nat.le_findGreatest h1 hle
      omega
    exact Params.five_Efun_sq_lt hP hL1 hqp hBq hqQ (m := p ^ (P.eH0 p + 1))
      (le_trans hH0 (by exact_mod_cast hlt.le))
  -- geometry of `Δ'_t`
  have hΔne : ∀ w ∈ A, D.Δ t w ≠ 0 := by
    intro w hw
    rw [hA] at hw
    exact Params.Delta_ne_zero hw t (hast t).1 (hast t).2.2.1 (hast t).2.2.2.2.1
      (hast t).2.2.2.2.2
  have hΔ'ne : ∀ w ∈ A, D.Δ' t w ≠ 0 := fun w hw =>
    (Nat.ordCompl_pos D.q (hΔne w hw)).ne'
  have huv : IsCoprime (D.astar t).2 (D.astar t).1 :=
    (Int.isCoprime_iff_gcd_eq_one.2 (hast t).2.2.2.2.1).symm
  have hdv : ∀ (s : ℕ) (v : ℤ × ℤ), s ∣ D.Δ' t v →
      (s : ℤ) ∣ (D.astar t).2 * v.1 - (D.astar t).1 * v.2 := by
    intro s v hv
    exact Int.natCast_dvd.2 (hv.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ _)))
  have H3 : ∀ w ∈ A, ¬ D.q ∣ D.Δ' t w := fun w hw => Nat.not_dvd_ordCompl hqp (hΔne w hw)
  have H1 : ∀ s : ℕ, Nat.Coprime s D.q → ∀ w ∈ A, ∀ w' ∈ A, s ∣ D.Δ' t w → s ∣ D.Δ' t w' →
      (s : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1 := by
    intro s _ w _ w' _ h h'
    exact cross_dvd_of_line huv (hdv s w h) (hdv s w' h')
  have H2 : ∀ s : ℕ, Nat.Coprime s D.q → 5 * (P.Efun D.q : ℤ) ^ 2 < 32 * (D.q * s : ℕ) →
      ∀ w ∈ A, ∀ w' ∈ A, s ∣ D.Δ' t w → s ∣ D.Δ' t w' → w = w' := by
    intro s hs hbig w hw w' hw' h h'
    rw [hA] at hw hw'
    exact Params.latBoxPrim_eq_of_dvd' hw hw' hs huv (hdv s w h) (hdv s w' h') hbig
  -- the bounds `ω(Y) ≤ W`
  obtain ⟨Kth, hKth⟩ : ∃ Kth, Kth = P.Egcd / P.K0 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ⌈(log (P.N : ℝ)) ^ 2⌉₊ := ⟨_, rfl⟩
  rw [← hKth] at hKth1
  rw [← hW] at hW1
  have hlogN := hL.logN
  have hWge : (log (P.N : ℝ)) ^ 2 ≤ W := by rw [hW]; exact Nat.le_ceil _
  have hy1 := hy t
  have hRanc0 : D.Ranc ≠ 0 := Params.Ranc_ne_zero D hinj
    (fun t => ⟨(hast t).1, (hast t).2.2.1, (hast t).2.2.2.2.1⟩)
  have hWy : (D.ystar t).primeFactors.card ≤ W := by
    have h1 := omega_le_two_log (n := D.ystar t) (N := P.N ^ 2) hy1.1 hy1.2
    push_cast at h1
    rw [Real.log_pow] at h1
    have h2 : ((D.ystar t).primeFactors.card : ℝ) ≤ W := by
      push_cast at h1
      nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ log (P.N : ℝ) by linarith)
        (show (0 : ℝ) ≤ log (P.N : ℝ) by linarith)]
    exact_mod_cast h2
  have hr : (D.r : ℝ) ≤ log (log (P.N : ℝ)) := by
    have hJ := Params.J_le hP hL
    have hl := hL.loglog
    have h1 : 2 * D.r ≤ P.J + 1 := by omega
    have h1' : (2 * D.r : ℝ) ≤ P.J + 1 := by exact_mod_cast h1
    linarith
  have hWR : D.Ranc.primeFactors.card ≤ W := by
    have hRle := D.Ranc_le P.N (fun t => ⟨(hast t).1, (hast t).2.1, (hast t).2.2.1,
      (hast t).2.2.2.1⟩)
    have h1 := omega_le_two_log (n := D.Ranc) (N := (P.N ^ 2) ^ (D.r * D.r))
      (Nat.pos_of_ne_zero hRanc0) hRle
    push_cast at h1
    rw [Real.log_pow, Real.log_pow] at h1
    have hl := hL.loglog
    -- `4 r² ≤ ln N`
    have h4 : 4 * (D.r : ℝ) ^ 2 ≤ log (P.N : ℝ) := by
      have hx : 0 < log (log (P.N : ℝ)) := by linarith
      have h3 := Real.pow_div_factorial_le_exp _ hx.le 3
      rw [Real.exp_log (by linarith)] at h3
      have hr0 : (0 : ℝ) ≤ D.r := Nat.cast_nonneg _
      have hr2 : (D.r : ℝ) ^ 2 ≤ log (log (P.N : ℝ)) ^ 2 := pow_le_pow_left₀ hr0 hr 2
      norm_num [Nat.factorial] at h3
      nlinarith [mul_nonneg (sq_nonneg (log (log (P.N : ℝ))))
        (show (0 : ℝ) ≤ log (log (P.N : ℝ)) - 24 by linarith)]
    have h2 : (D.Ranc.primeFactors.card : ℝ) ≤ W := by
      push_cast at h1
      have hr2 : (0 : ℝ) ≤ (D.r : ℝ) * D.r := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ log (P.N : ℝ) by linarith)]
    exact_mod_cast h2
  -- the six exceptional sets
  obtain ⟨S1, hS1⟩ : ∃ S : Finset (ℤ × ℤ), S = A.filter fun w =>
      ∃ p, p.Prime ∧ p ∣ D.ystar t ∧ P.K0 < p ∧ p ∣ D.Δ' t w := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S : Finset (ℤ × ℤ), S = A.filter fun w =>
      ∃ p, p.Prime ∧ p ∣ D.ystar t ∧ p ≤ P.K0 ∧ p ^ (P.eH0 p + 1) ∣ D.Δ' t w := ⟨_, rfl⟩
  obtain ⟨S3, hS3⟩ : ∃ S : Finset (ℤ × ℤ), S = A.filter fun w =>
      Kth < ∏ p ∈ ((Finset.range (P.K0 + 1)).filter
        fun p => p.Prime ∧ p ∣ D.ystar t).filter (fun p => p ∣ D.Δ' t w), p := ⟨_, rfl⟩
  obtain ⟨S4, hS4⟩ : ∃ S : Finset (ℤ × ℤ), S = A.filter fun w =>
      ∃ p, p.Prime ∧ p ∣ D.Ranc ∧ P.K0 < p ∧ p ∣ D.Δ' t w := ⟨_, rfl⟩
  obtain ⟨S5, hS5⟩ : ∃ S : Finset (ℤ × ℤ), S = A.filter fun w =>
      ∃ p, p.Prime ∧ p ∣ D.Ranc ∧ p ≤ P.K0 ∧ p ^ (P.eH0 p + 1) ∣ D.Δ' t w := ⟨_, rfl⟩
  obtain ⟨S6, hS6⟩ : ∃ S : Finset (ℤ × ℤ), S = A.filter fun w =>
      Kth < ∏ p ∈ ((Finset.range (P.K0 + 1)).filter
        fun p => p.Prime ∧ p ∣ D.Ranc).filter (fun p => p ∣ D.Δ' t w), p := ⟨_, rfl⟩
  have hsub : (A.filter fun w => (∀ t', P.CondIII D t' w) ∧ ¬ P.CondII D t w) ⊆
      S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 := by
    intro w hw
    obtain ⟨hwA, hIIIall, hnII⟩ := Finset.mem_filter.1 hw
    by_contra hnot
    simp only [hS1, hS2, hS3, hS4, hS5, hS6, Finset.mem_union, Finset.mem_filter,
      not_or] at hnot
    obtain ⟨⟨⟨⟨⟨h1y, h2y⟩, h3y⟩, h1r⟩, h2r⟩, h3r⟩ := hnot
    have hIIIt : P.CondIII D t w := hIIIall t
    have hcons : ∀ Y : ℕ, (¬ ∃ p, p.Prime ∧ p ∣ Y ∧ P.K0 < p ∧ p ∣ D.Δ' t w) →
        (¬ ∃ p, p.Prime ∧ p ∣ Y ∧ p ≤ P.K0 ∧ p ^ (P.eH0 p + 1) ∣ D.Δ' t w) →
        ∏ p ∈ ((Finset.range (P.K0 + 1)).filter fun p => p.Prime ∧ p ∣ Y).filter
          (fun p => p ∣ D.Δ' t w), p ≤ Kth →
        Nat.gcd (D.Δ' t w) Y ≤ P.K0 * Kth ∧
          ∏ p ∈ (Nat.gcd (D.Δ' t w) Y).primeFactors, p ≤ Kth := by
      intro Y hE1 hE2 hM
      refine condII_small_part (D.Δ' t w) Y P.K0 P.H0 Kth P.eH0 (hΔ'ne w hwA) hspec ?_ ?_
        hIIIt hM
      · intro p hp hpY hpn
        by_contra hlt
        push_neg at hlt
        exact hE1 ⟨p, hp, hpY, hlt, hpn⟩
      · intro p hp hpY hpK hdvd
        exact hE2 ⟨p, hp, hpY, hpK, hdvd⟩
    obtain ⟨g1, -⟩ := hcons (D.ystar t) (fun h => h1y ⟨hwA, h⟩) (fun h => h2y ⟨hwA, h⟩)
      (not_lt.1 (fun h => h3y ⟨hwA, h⟩))
    obtain ⟨-, g2⟩ := hcons D.Ranc (fun h => h1r ⟨hwA, h⟩) (fun h => h2r ⟨hwA, h⟩)
      (not_lt.1 (fun h => h3r ⟨hwA, h⟩))
    have hKE : P.K0 * Kth ≤ P.Egcd := by rw [hKth]; exact Nat.mul_div_le _ _
    have hK0pos : 0 < P.K0 := by omega
    apply hnII
    unfold Params.CondII
    exact ⟨g1.trans hKE, g2.trans ((Nat.le_mul_of_pos_left Kth hK0pos).trans hKE)⟩
  -- counting
  have hcardle := Finset.card_le_card hsub
  have a1 := Finset.card_union_le S1 S2
  have a2 := Finset.card_union_le (S1 ∪ S2) S3
  have a3 := Finset.card_union_le (S1 ∪ S2 ∪ S3) S4
  have a4 := Finset.card_union_le (S1 ∪ S2 ∪ S3 ∪ S4) S5
  have a5 := Finset.card_union_le (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) S6
  have hcard6nat : (A.filter fun w => (∀ t', P.CondIII D t' w) ∧ ¬ P.CondII D t w).card ≤
      S1.card + S2.card + S3.card + S4.card + S5.card + S6.card := by omega
  have hcard6 : ((A.filter fun w => (∀ t', P.CondIII D t' w) ∧ ¬ P.CondII D t w).card : ℝ) ≤
      (S1.card : ℝ) + S2.card + S3.card + S4.card + S5.card + S6.card := by
    exact_mod_cast hcard6nat
  -- the numerics
  have hq' : (0 : ℝ) < D.q := by exact_mod_cast hq0
  have hAE := Eq_div_q_le hq' hE'
  obtain ⟨hn1, hn2, hn3⟩ := hnum (A.card : ℝ) ((P.Efun D.q : ℝ) ^ 2 / D.q) hge'
    (by positivity) hAE
  have hK0r : (0 : ℝ) < P.K0 := by exact_mod_cast (by omega : 0 < P.K0)
  have hconv : 5 / 24 * (P.Efun D.q : ℝ) ^ 2 / ((D.q * P.K0 : ℕ) : ℝ) =
      5 / 24 * ((P.Efun D.q : ℝ) ^ 2 / D.q) / P.K0 := by
    push_cast
    field_simp
  have hPYsub : ∀ Y : ℕ, Y ≠ 0 → (((Finset.range (P.K0 + 1)).filter
      fun p => p.Prime ∧ p ∣ Y)).card ≤ Y.primeFactors.card := by
    intro Y hY
    apply Finset.card_le_card
    intro p hp
    obtain ⟨-, hp2, hp3⟩ := Finset.mem_filter.1 hp
    exact Nat.mem_primeFactors.2 ⟨hp2, hp3, hY⟩
  have hy0 : D.ystar t ≠ 0 := by have := hy1.1; omega
  -- `ystar`
  have e1y := condII_E1 hqp A hAsub (fun w => D.Δ' t w) H1 H3 (D.ystar t) P.K0 W hy0
    (by omega) hWy
  have e2y := condII_E2 (rq := D.rq) hqp A (fun w => D.Δ' t w) H2 H3 (D.ystar t) P.K0 P.eH0 hbigH
  have e3y := condII_E3 hqp A hAsub (fun w => D.Δ' t w) H1 H3 P.K0 Kth W hK3 hKth1 hW1
    ((Finset.range (P.K0 + 1)).filter fun p => p.Prime ∧ p ∣ D.ystar t)
    (fun p hp => (Finset.mem_filter.1 hp).2.1)
    (fun p hp => Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hp).1))
    ((hPYsub _ hy0).trans hWy)
  -- `Ranc`
  have e1r := condII_E1 hqp A hAsub (fun w => D.Δ' t w) H1 H3 D.Ranc P.K0 W hRanc0
    (by omega) hWR
  have e2r := condII_E2 (rq := D.rq) hqp A (fun w => D.Δ' t w) H2 H3 D.Ranc P.K0 P.eH0 hbigH
  have e3r := condII_E3 hqp A hAsub (fun w => D.Δ' t w) H1 H3 P.K0 Kth W hK3 hKth1 hW1
    ((Finset.range (P.K0 + 1)).filter fun p => p.Prime ∧ p ∣ D.Ranc)
    (fun p hp => (Finset.mem_filter.1 hp).2.1)
    (fun p hp => Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hp).1))
    ((hPYsub _ hRanc0).trans hWR)
  rw [hconv] at e1y e1r
  have e1y' : (S1.card : ℝ) ≤ (W : ℝ) * (1 + 5 / 24 * ((P.Efun D.q : ℝ) ^ 2 / D.q) / P.K0) := by
    rw [hS1]; exact e1y
  have e1r' : (S4.card : ℝ) ≤ (W : ℝ) * (1 + 5 / 24 * ((P.Efun D.q : ℝ) ^ 2 / D.q) / P.K0) := by
    rw [hS4]; exact e1r
  have e2y' : (S2.card : ℝ) ≤ (P.K0 : ℝ) + 1 := by rw [hS2]; exact_mod_cast e2y
  have e2r' : (S5.card : ℝ) ≤ (P.K0 : ℝ) + 1 := by rw [hS5]; exact_mod_cast e2r
  have hmul : 5 / 24 * (P.Efun D.q : ℝ) ^ 2 / D.q = 5 / 24 * ((P.Efun D.q : ℝ) ^ 2 / D.q) :=
    mul_div_assoc _ _ _
  have e3y' : (S3.card : ℝ) ≤ ((Kth * P.K0 : ℕ) : ℝ) + 5 / 24 * ((P.Efun D.q : ℝ) ^ 2 / D.q) *
      ((Kth : ℝ) ^ (-(1 / log (P.K0 : ℝ))) * exp (exp 1 * (log (W : ℝ) + 2))) := by
    rw [hS3, ← hmul]; exact e3y
  have e3r' : (S6.card : ℝ) ≤ ((Kth * P.K0 : ℕ) : ℝ) + 5 / 24 * ((P.Efun D.q : ℝ) ^ 2 / D.q) *
      ((Kth : ℝ) ^ (-(1 / log (P.K0 : ℝ))) * exp (exp 1 * (log (W : ℝ) + 2))) := by
    rw [hS6, ← hmul]; exact e3r
  rw [hKth] at e3y' e3r'
  rw [hW] at e1y' e1r' e3y' e3r'
  have hε : (0 : ℝ) ≤ exp (-39 * P.llN ^ 2) * (A.card : ℝ) := by positivity
  linarith [hn1, hn2, hn3]
open Classical in
/-- **L3.6(4) step (ii)** from the per-index bound: the union over `t < r`, `4 r ≤ e^{(ln ln N)²}`. -/
theorem lemma_3_6_4_step_ii_proof : EvParams fun P => ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
    (((P.latBoxPrim D.q D.rq).filter fun w =>
        (∀ t, P.CondIII D t w) ∧ ∃ t, ¬ P.CondII D t w).card : ℝ) ≤
      exp (-38 * P.llN ^ 2) * (P.latBoxPrim D.q D.rq).card := by
  have H := condII_fail_card_le.and Params.evLargeN
  refine H.mono fun P hP ⟨hc, hL⟩ => ?_
  intro g₀ g₁ D hD
  have hc' := hc g₀ g₁ D hD
  have hrJ := hD.2.2.2.2.2.2.2.1
  have hJ := Params.J_le hP hL
  have hl := hL.loglog
  have hr : (D.r : ℝ) ≤ log (log (P.N : ℝ)) := by
    have h1 : 2 * D.r ≤ P.J + 1 := by omega
    have h1' : (2 * D.r : ℝ) ≤ P.J + 1 := by exact_mod_cast h1
    linarith
  have hcnt := card_filter_guard_exists_le (P.latBoxPrim D.q D.rq) D.r
    (fun w => ∀ t, P.CondIII D t w) (fun t w => ¬ P.CondII D t w) _ hc'
  have h8 := eight_thousand_le_exp hl
  have hx2 : (1 / 2) * log (log (P.N : ℝ)) ^ 2 ≤ log (log (P.N : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (log (log (P.N : ℝ)))]
  have h4r : 4 * (D.r : ℝ) ≤ exp (log (log (P.N : ℝ)) ^ 2) := by
    have := exp_le_exp.2 hx2
    linarith
  have hA : (0 : ℝ) ≤ (P.latBoxPrim D.q D.rq).card := Nat.cast_nonneg _
  have he : exp (-38 * P.llN ^ 2) =
      exp (log (log (P.N : ℝ)) ^ 2) * exp (-39 * P.llN ^ 2) := by
    rw [← exp_add]; unfold Params.llN; congr 1; ring
  refine hcnt.trans ?_
  rw [he]
  have h39 : 0 ≤ exp (-39 * P.llN ^ 2) * (P.latBoxPrim D.q D.rq).card :=
    mul_nonneg (exp_pos _).le hA
  nlinarith [mul_le_mul_of_nonneg_right h4r h39]

/-- `gcd(k, m n) ∣ gcd(k, m) gcd(k, n)` for naturals. -/
theorem nat_gcd_mul_dvd (k m n : ℕ) : Nat.gcd k (m * n) ∣ Nat.gcd k m * Nat.gcd k n := by
  have h := gcd_mul_dvd_mul_gcd k m n
  first
    | exact h
    | simpa only [gcd_eq_nat_gcd] using h

/-- `gcd(n, ∏ x_i) ∣ ∏ gcd(n, x_i)`. -/
theorem gcd_prod_dvd_prod_gcd {ι : Type*} (s : Finset ι) (n : ℕ) (x : ι → ℕ) :
    Nat.gcd n (∏ i ∈ s, x i) ∣ ∏ i ∈ s, Nat.gcd n (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (nat_gcd_mul_dvd n (x a) (∏ i ∈ s, x i)).trans (mul_dvd_mul_left _ ih)

/-- Two indices `t₁ < t₂` with a prime `p` dividing both `Δ_{t₁}(a)` and `Δ_{t₂}(a)` for a
primitive `a`: `p ∣ b*_{t₁} a*_{t₂} − a*_{t₁} b*_{t₂}`, hence `p ∣ R_anc`
(`paper.txt:2230–2234`). -/
theorem AncestorData.dvd_Ranc_aux (D : AncestorData) {w : ℤ × ℤ} (hw : Int.gcd w.1 w.2 = 1)
    {t₁ t₂ : Fin D.r} (hlt : t₁ < t₂) {p : ℕ} (hp : p.Prime)
    (h₁ : p ∣ D.Δ t₁ w) (h₂ : p ∣ D.Δ t₂ w) : p ∣ D.Ranc := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have h₁' : p ∣ ((D.astar t₁).2 * w.1 - (D.astar t₁).1 * w.2).natAbs := h₁
  have h₂' : p ∣ ((D.astar t₂).2 * w.1 - (D.astar t₂).1 * w.2).natAbs := h₂
  have d1 : (p : ℤ) ∣ (D.astar t₁).2 * w.1 - (D.astar t₁).1 * w.2 := Int.natCast_dvd.2 h₁'
  have d2 : (p : ℤ) ∣ (D.astar t₂).2 * w.1 - (D.astar t₂).1 * w.2 := Int.natCast_dvd.2 h₂'
  have hX : (p : ℤ) ∣
      (D.astar t₁).2 * (D.astar t₂).1 - (D.astar t₁).1 * (D.astar t₂).2 := by
    by_contra hX
    have e1 : (p : ℤ) ∣ w.1 *
        ((D.astar t₁).2 * (D.astar t₂).1 - (D.astar t₁).1 * (D.astar t₂).2) := by
      have : w.1 * ((D.astar t₁).2 * (D.astar t₂).1 - (D.astar t₁).1 * (D.astar t₂).2) =
          (D.astar t₂).1 * ((D.astar t₁).2 * w.1 - (D.astar t₁).1 * w.2) -
            (D.astar t₁).1 * ((D.astar t₂).2 * w.1 - (D.astar t₂).1 * w.2) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right d1 _) (dvd_mul_of_dvd_right d2 _)
    have e2 : (p : ℤ) ∣ w.2 *
        ((D.astar t₁).2 * (D.astar t₂).1 - (D.astar t₁).1 * (D.astar t₂).2) := by
      have : w.2 * ((D.astar t₁).2 * (D.astar t₂).1 - (D.astar t₁).1 * (D.astar t₂).2) =
          (D.astar t₂).2 * ((D.astar t₁).2 * w.1 - (D.astar t₁).1 * w.2) -
            (D.astar t₁).2 * ((D.astar t₂).2 * w.1 - (D.astar t₂).1 * w.2) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right d1 _) (dvd_mul_of_dvd_right d2 _)
    have a1 : (p : ℤ) ∣ w.1 := (hpz.dvd_or_dvd e1).resolve_right hX
    have a2 : (p : ℤ) ∣ w.2 := (hpz.dvd_or_dvd e2).resolve_right hX
    exact hpz.not_unit ((Int.isCoprime_iff_gcd_eq_one.2 hw).isUnit_of_dvd' a1 a2)
  have hX' : p ∣ ((D.astar t₁).2 * (D.astar t₂).1 -
      (D.astar t₁).1 * (D.astar t₂).2).natAbs := Int.natCast_dvd.1 hX
  have hmem : (if t₁ < t₂ then ((D.astar t₁).2 * (D.astar t₂).1 -
      (D.astar t₁).1 * (D.astar t₂).2).natAbs else 1) ∣ D.Ranc := by
    unfold AncestorData.Ranc
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ t₁))
    exact Finset.dvd_prod_of_mem (fun t₂ => if t₁ < t₂ then ((D.astar t₁).2 * (D.astar t₂).1 -
      (D.astar t₁).1 * (D.astar t₂).2).natAbs else 1) (Finset.mem_univ t₂)
  rw [if_pos hlt] at hmem
  exact hX'.trans hmem

/-- Pure number theory behind classes (a)–(c) of the `f♭ ≤ H₀` argument (`paper.txt:2217–2241`):
if `F ≠ 0`, every prime power dividing `F` and some `Δ'_t` is `≤ H₀`, (iii′) and (ii) hold for
every `Δ'_t`, and a prime dividing two of the `Δ'_t` divides `R`, then
`∏_t gcd(F, Δ'_t) ≤ F♭ K₀^r E_gcd^r`. -/
theorem prod_gcd_le_core {r : ℕ} (F : ℕ) (hF : F ≠ 0) (Δ : Fin r → ℕ) (hΔ : ∀ t, Δ t ≠ 0)
    (H0 K0 Egcd R : ℕ) (eH : ℕ → ℕ)
    (hpow : ∀ t p e, p.Prime → p ^ e ∣ F → p ^ e ∣ Δ t → p ^ e ≤ H0)
    (heH : ∀ p e, p.Prime → p ^ e ≤ H0 → e ≤ eH p)
    (hIII : ∀ t, ∏ p ∈ (Δ t).primeFactors.filter
        (fun p => p ^ 2 ≤ H0 ∧ 2 ≤ (Δ t).factorization p),
        p ^ min ((Δ t).factorization p) (eH p) ≤ K0)
    (hII : ∀ t, ∏ p ∈ (Nat.gcd (Δ t) R).primeFactors, p ≤ Egcd)
    (hR : ∀ t₁ t₂ p, t₁ ≠ t₂ → p.Prime → p ∣ Δ t₁ → p ∣ Δ t₂ → p ∣ R) :
    ∏ t, Nat.gcd F (Δ t) ≤
      (∏ p ∈ F.primeFactors, p ^ ((F.factorization p + (r + 1) - 1) / (r + 1))) *
        K0 ^ r * Egcd ^ r := by
  classical
  have hFpos : 0 < F := Nat.pos_of_ne_zero hF
  obtain ⟨g, hg⟩ : ∃ g : Fin r → ℕ, ∀ t, g t = Nat.gcd F (Δ t) := ⟨_, fun _ => rfl⟩
  have hprodg : ∏ t, Nat.gcd F (Δ t) = ∏ t, g t :=
    Finset.prod_congr rfl fun t _ => (hg t).symm
  rw [hprodg]
  have hg0 : ∀ t, g t ≠ 0 := fun t => by
    rw [hg]; exact (Nat.gcd_pos_of_pos_left _ hFpos).ne'
  have hgF : ∀ t, g t ∣ F := fun t => by rw [hg]; exact Nat.gcd_dvd_left _ _
  have hgΔ : ∀ t, g t ∣ Δ t := fun t => by rw [hg]; exact Nat.gcd_dvd_right _ _
  -- facts about a prime factor of `g t`
  have hpf : ∀ t p, p ∈ (g t).primeFactors →
      p.Prime ∧ p ∣ g t ∧ 1 ≤ (g t).factorization p ∧ p ^ (g t).factorization p ≤ H0 ∧
        (g t).factorization p ≤ (Δ t).factorization p := by
    intro t p hp
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.1 hp
    have h1 : 0 < (g t).factorization p := hpp.factorization_pos_of_dvd (hg0 t) hpd
    have hd : p ^ (g t).factorization p ∣ g t := Nat.ordProj_dvd _ _
    refine ⟨hpp, hpd, h1, hpow t p _ hpp (hd.trans (hgF t)) (hd.trans (hgΔ t)), ?_⟩
    exact (hpp.pow_dvd_iff_le_factorization (hΔ t)).1 (hd.trans (hgΔ t))
  obtain ⟨SA, hSA⟩ : ∃ SA : Fin r → Finset ℕ, ∀ t, SA t =
      (g t).primeFactors.filter (fun p => 2 ≤ (g t).factorization p) := ⟨_, fun _ => rfl⟩
  obtain ⟨SB, hSB⟩ : ∃ SB : Fin r → Finset ℕ, ∀ t, SB t =
      (g t).primeFactors.filter (fun p => (g t).factorization p = 1 ∧
        ∃ t', t' ≠ t ∧ p ∣ Δ t') := ⟨_, fun _ => rfl⟩
  obtain ⟨SC, hSC⟩ : ∃ SC : Fin r → Finset ℕ, ∀ t, SC t =
      (g t).primeFactors.filter (fun p => (g t).factorization p = 1 ∧
        ∀ t', t' ≠ t → ¬ p ∣ Δ t') := ⟨_, fun _ => rfl⟩
  -- the factorisation of `g t` into the three classes
  have hsplit : ∀ t, g t = (∏ p ∈ SA t, p ^ (g t).factorization p) *
      ((∏ p ∈ SB t, p ^ (g t).factorization p) * (∏ p ∈ SC t, p ^ (g t).factorization p)) := by
    intro t
    have h0 := Nat.prod_primeFactors_pow_factorization (hg0 t)
    have hpt : ∀ p ∈ (g t).primeFactors, p ^ (g t).factorization p =
        (if 2 ≤ (g t).factorization p then p ^ (g t).factorization p else 1) *
        ((if ((g t).factorization p = 1 ∧ ∃ t', t' ≠ t ∧ p ∣ Δ t') then
            p ^ (g t).factorization p else 1) *
          (if ((g t).factorization p = 1 ∧ ∀ t', t' ≠ t → ¬ p ∣ Δ t') then
            p ^ (g t).factorization p else 1)) := by
      intro p hp
      obtain ⟨-, -, h1, -, -⟩ := hpf t p hp
      by_cases h2 : 2 ≤ (g t).factorization p
      · have h3 : (g t).factorization p ≠ 1 := by omega
        have e1 : ¬ ((g t).factorization p = 1 ∧ ∃ t', t' ≠ t ∧ p ∣ Δ t') := fun h => h3 h.1
        have e2 : ¬ ((g t).factorization p = 1 ∧ ∀ t', t' ≠ t → ¬ p ∣ Δ t') :=
          fun h => h3 h.1
        rw [if_pos h2, if_neg e1, if_neg e2]; simp
      · have h3 : (g t).factorization p = 1 := by omega
        rw [if_neg h2]
        by_cases hex : ∃ t', t' ≠ t ∧ p ∣ Δ t'
        · have hnc : ¬ ((g t).factorization p = 1 ∧ ∀ t', t' ≠ t → ¬ p ∣ Δ t') := by
            intro h; obtain ⟨t', h4, h5⟩ := hex; exact h.2 t' h4 h5
          rw [if_pos ⟨h3, hex⟩, if_neg hnc]; simp
        · have hc : ∀ t', t' ≠ t → ¬ p ∣ Δ t' := by
            intro t' h4 h5; exact hex ⟨t', h4, h5⟩
          have hnb : ¬ ((g t).factorization p = 1 ∧ ∃ t', t' ≠ t ∧ p ∣ Δ t') :=
            fun h => hex h.2
          rw [if_neg hnb, if_pos ⟨h3, hc⟩]; simp
    calc g t = ∏ p ∈ (g t).primeFactors, p ^ (g t).factorization p := h0
      _ = ∏ p ∈ (g t).primeFactors,
          ((if 2 ≤ (g t).factorization p then p ^ (g t).factorization p else 1) *
          ((if ((g t).factorization p = 1 ∧ ∃ t', t' ≠ t ∧ p ∣ Δ t') then
              p ^ (g t).factorization p else 1) *
            (if ((g t).factorization p = 1 ∧ ∀ t', t' ≠ t → ¬ p ∣ Δ t') then
              p ^ (g t).factorization p else 1))) := Finset.prod_congr rfl hpt
      _ = (∏ p ∈ (g t).primeFactors,
            (if 2 ≤ (g t).factorization p then p ^ (g t).factorization p else 1)) *
          ((∏ p ∈ (g t).primeFactors,
            (if ((g t).factorization p = 1 ∧ ∃ t', t' ≠ t ∧ p ∣ Δ t') then
              p ^ (g t).factorization p else 1)) *
          (∏ p ∈ (g t).primeFactors,
            (if ((g t).factorization p = 1 ∧ ∀ t', t' ≠ t → ¬ p ∣ Δ t') then
              p ^ (g t).factorization p else 1))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = _ := by
        rw [hSA t, hSB t, hSC t, Finset.prod_filter, Finset.prod_filter, Finset.prod_filter]
  -- class (a): at most `K₀` per index
  have hAle : ∀ t, ∏ p ∈ SA t, p ^ (g t).factorization p ≤ K0 := by
    intro t
    refine le_trans (Nat.le_of_dvd ?_ ?_) (hIII t)
    · exact Finset.prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos _
    · have h1 : ∏ p ∈ SA t, p ^ (g t).factorization p ∣
          ∏ p ∈ SA t, p ^ min ((Δ t).factorization p) (eH p) := by
        apply Finset.prod_dvd_prod_of_dvd
        intro p hp
        rw [hSA] at hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
        obtain ⟨hpp, -, -, hle, hle2⟩ := hpf t p hp1
        exact pow_dvd_pow p (le_min hle2 (heH p _ hpp hle))
      have h2 : ∏ p ∈ SA t, p ^ min ((Δ t).factorization p) (eH p) ∣
          ∏ p ∈ (Δ t).primeFactors.filter
            (fun p => p ^ 2 ≤ H0 ∧ 2 ≤ (Δ t).factorization p),
            p ^ min ((Δ t).factorization p) (eH p) := by
        apply Finset.prod_dvd_prod_of_subset
        intro p hp
        rw [hSA] at hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
        obtain ⟨hpp, hpd, -, hle, hle2⟩ := hpf t p hp1
        refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hpp, hpd.trans (hgΔ t), hΔ t⟩, ?_,
          hp2.trans hle2⟩
        exact (pow_le_pow_right₀ hpp.one_lt.le hp2).trans hle
      exact h1.trans h2
  -- class (b): at most `E_gcd` per index
  have hBle : ∀ t, ∏ p ∈ SB t, p ^ (g t).factorization p ≤ Egcd := by
    intro t
    have e : ∏ p ∈ SB t, p ^ (g t).factorization p = ∏ p ∈ SB t, p := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [hSB] at hp
      rw [(Finset.mem_filter.1 hp).2.1, pow_one]
    rw [e]
    refine le_trans (Nat.le_of_dvd ?_ ?_) (hII t)
    · exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    · apply Finset.prod_dvd_prod_of_subset
      intro p hp
      rw [hSB] at hp
      obtain ⟨hp1, -, t', hne, hdv⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpp, hpd, -, -, -⟩ := hpf t p hp1
      have hpd' : p ∣ Δ t := hpd.trans (hgΔ t)
      have hpR : p ∣ R := hR t t' p (Ne.symm hne) hpp hpd' hdv
      have hgc : Nat.gcd (Δ t) R ≠ 0 :=
        (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (hΔ t))).ne'
      exact Nat.mem_primeFactors.2 ⟨hpp, Nat.dvd_gcd hpd' hpR, hgc⟩
  -- class (c): the product over all indices divides `F♭`
  have hCdvd : ∏ t, ∏ p ∈ SC t, p ^ (g t).factorization p ∣
      ∏ p ∈ F.primeFactors, p ^ ((F.factorization p + (r + 1) - 1) / (r + 1)) := by
    have e : ∀ t, ∏ p ∈ SC t, p ^ (g t).factorization p = ∏ p ∈ SC t, p := by
      intro t
      apply Finset.prod_congr rfl
      intro p hp
      rw [hSC] at hp
      rw [(Finset.mem_filter.1 hp).2.1, pow_one]
    have e2 : ∏ t, ∏ p ∈ SC t, p ^ (g t).factorization p = ∏ t, ∏ p ∈ SC t, p :=
      Finset.prod_congr rfl fun t _ => e t
    have hdisj : (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint SC := by
      intro t1 _ t2 _ hne
      show Disjoint (SC t1) (SC t2)
      refine Finset.disjoint_left.2 ?_
      intro p hp1 hp2
      rw [hSC] at hp1 hp2
      obtain ⟨hp1', -, hc⟩ := Finset.mem_filter.1 hp1
      obtain ⟨hp2', -, -⟩ := Finset.mem_filter.1 hp2
      obtain ⟨hpp, hpd, -, -, -⟩ := hpf t2 p hp2'
      exact hc t2 (Ne.symm hne) (hpd.trans (hgΔ t2))
    have hbu : ∏ t, ∏ p ∈ SC t, p = ∏ p ∈ Finset.univ.biUnion SC, p :=
      (Finset.prod_biUnion hdisj).symm
    rw [e2, hbu]
    have hsub : Finset.univ.biUnion SC ⊆ F.primeFactors := by
      intro p hp
      obtain ⟨t, -, hpt⟩ := Finset.mem_biUnion.1 hp
      rw [hSC] at hpt
      obtain ⟨hp1, -⟩ := Finset.mem_filter.1 hpt
      obtain ⟨hpp, hpd, -, -, -⟩ := hpf t p hp1
      exact Nat.mem_primeFactors.2 ⟨hpp, hpd.trans (hgF t), hF⟩
    have hdv : ∀ p ∈ Finset.univ.biUnion SC,
        p ∣ p ^ ((F.factorization p + (r + 1) - 1) / (r + 1)) := by
      intro p hp
      obtain ⟨hpp, hpdF, -⟩ := Nat.mem_primeFactors.1 (hsub hp)
      have h1 : 0 < F.factorization p := hpp.factorization_pos_of_dvd hF hpdF
      have h2 : 1 ≤ (F.factorization p + (r + 1) - 1) / (r + 1) :=
        (Nat.le_div_iff_mul_le (Nat.succ_pos r)).2 (by omega)
      exact dvd_pow_self p (Nat.one_le_iff_ne_zero.1 h2)
    have h3 : ∏ p ∈ Finset.univ.biUnion SC, p ∣
        ∏ p ∈ Finset.univ.biUnion SC, p ^ ((F.factorization p + (r + 1) - 1) / (r + 1)) :=
      Finset.prod_dvd_prod_of_dvd _ _ hdv
    exact h3.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hpos : 0 < ∏ p ∈ F.primeFactors, p ^ ((F.factorization p + (r + 1) - 1) / (r + 1)) :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hCle := Nat.le_of_dvd hpos hCdvd
  have hAprod : ∏ t, ∏ p ∈ SA t, p ^ (g t).factorization p ≤ K0 ^ r := by
    have := Finset.prod_le_pow_card (Finset.univ : Finset (Fin r))
      (fun t => ∏ p ∈ SA t, p ^ (g t).factorization p) K0 (fun t _ => hAle t)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hBprod : ∏ t, ∏ p ∈ SB t, p ^ (g t).factorization p ≤ Egcd ^ r := by
    have := Finset.prod_le_pow_card (Finset.univ : Finset (Fin r))
      (fun t => ∏ p ∈ SB t, p ^ (g t).factorization p) Egcd (fun t _ => hBle t)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hgprod : ∏ t, g t = (∏ t, ∏ p ∈ SA t, p ^ (g t).factorization p) *
      ((∏ t, ∏ p ∈ SB t, p ^ (g t).factorization p) *
        (∏ t, ∏ p ∈ SC t, p ^ (g t).factorization p)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun t _ => hsplit t
  rw [hgprod]
  calc _ ≤ K0 ^ r * (Egcd ^ r *
        ∏ p ∈ F.primeFactors, p ^ ((F.factorization p + (r + 1) - 1) / (r + 1))) :=
        Nat.mul_le_mul hAprod (Nat.mul_le_mul hBprod hCle)
    _ = _ := by ring

open Classical in
/-- Basic facts for a point `a₁ ∈ A⁰_clean`, `a₂ ∈ A⁰_clean \ {a₁}` and `f ∈ S_bad` with
`f ∣ m_AP(a₁, a₂)` (`paper.txt:2217–2221`): `Δ'_t(a₁) ≠ 0`, `Δ'_t ∣ Δ_t`, the quotient
`C = |b₂a₁ − a₂b₁|/q` is positive, `f ≠ 0`, `f'' ≠ 0`, `q ∤ f`, and
`f'' ∣ (∏_t Δ'_t(a₁)) · C`. -/
theorem fpp_basic (P : Params) (g₀ g₁ : ℕ) (D : AncestorData) (hD : P.AncestorHyp g₀ g₁ D)
    (w₁ : ℤ × ℤ) (hw₁ : w₁ ∈ P.A0clean g₀ g₁ D) (w₂ : ℤ × ℤ) (hw₂ : w₂ ∈ P.A0clean g₀ g₁ D)
    (hne : w₁ ≠ w₂) (f : ℕ) (hf : f ∈ P.Sbad) (hdvd : f ∣ Params.mAP D w₁ w₂) :
    (∀ t, D.Δ' t w₁ ≠ 0) ∧ (∀ t, D.Δ' t w₁ ∣ D.Δ t w₁) ∧
      0 < (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q ∧ f ≠ 0 ∧ Params.fpp f ≠ 0 ∧ ¬ D.q ∣ f ∧
      Params.fpp f ∣ (∏ t, D.Δ' t w₁) * ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q) := by
  obtain ⟨hbase, hqp, hBq, hqQ, hqexc, hrq, hns, hrJ, -, hast, -⟩ := hD
  have hq : 0 < D.q := hqp.pos
  obtain ⟨hw1A, hclean⟩ := Finset.mem_filter.1 hw₁
  obtain ⟨hlat₁, -, hall⟩ := Params.mem_Aalg.1 hw1A
  have hlat₂ := Params.A0clean_subset g₀ g₁ D hw₂
  have hE : 0 < P.Efun D.q := Params.Efun_pos_of_mem hlat₁
  -- `Δ_t(a₁) > 0`
  have hΔpos : ∀ t, D.Δ t w₁ ≠ 0 := by
    intro t h0
    have h1 := (hall t).1
    unfold Params.CondI at h1
    have h2 : (0 : ℤ) < (D.astar t).1 * (P.Efun D.q : ℤ) :=
      mul_pos (by linarith [(hast t).1]) (by exact_mod_cast hE)
    have h3 : (D.astar t).1 * (P.Efun D.q : ℤ) ≤ 0 := by simpa [h0] using h1
    linarith
  have hΔeq : ∀ t, D.Δ t w₁ = D.q ^ (D.Δ t w₁).factorization D.q * D.Δ' t w₁ := by
    intro t
    unfold AncestorData.Δ'
    exact (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hΔ'pos : ∀ t, D.Δ' t w₁ ≠ 0 := by
    intro t h0
    apply hΔpos t
    have := hΔeq t
    rw [h0, mul_zero] at this
    exact this
  have hΔ'dvd : ∀ t, D.Δ' t w₁ ∣ D.Δ t w₁ := fun t => Dvd.intro_left _ (hΔeq t).symm
  -- the quotient
  have hcross_ne : (w₂.2 * w₁.1 - w₁.2 * w₂.1) ≠ 0 := Params.cross_ne_zero hlat₁ hlat₂ hne
  have hqdvd : D.q ∣ (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs :=
    Int.natCast_dvd.1 (Params.q_dvd_cross hlat₁ hlat₂)
  have hCpos : 0 < (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q :=
    Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.2 hcross_ne) hqdvd) hq
  obtain ⟨C, hC⟩ : ∃ C, C = (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q := ⟨_, rfl⟩
  rw [← hC] at hCpos ⊢
  have hPpos : (∏ t, D.Δ t w₁) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hΔpos t
  have hmAP : Params.mAP D w₁ w₂ = 3 * (D.q * ((∏ t, D.Δ t w₁) * C)) := by
    unfold Params.mAP; rw [← hC]; ring
  have hMne : Params.mAP D w₁ w₂ ≠ 0 := by
    rw [hmAP]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hq.ne' (mul_ne_zero hPpos hCpos.ne'))
  have hf0 : f ≠ 0 := by
    intro h; rw [h] at hdvd; exact hMne (zero_dvd_iff.1 hdvd)
  have hdvd' : f ∣ 3 * (D.q * ((∏ t, D.Δ t w₁) * C)) := by rw [← hmAP]; exact hdvd
  have hqf : ¬ D.q ∣ f := by
    intro h
    apply hqexc
    unfold Params.Qexc
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hBq, hqQ⟩, hqp, Or.inr ⟨f, hf, h⟩⟩
  -- `f'' ∣ ∏ Δ'_t · C`
  have hFf : Params.fpp f ∣ f := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hF0 : Params.fpp f ≠ 0 := by
    unfold Params.fpp
    exact (Nat.div_pos (Nat.gcd_le_left _ (Nat.pos_of_ne_zero hf0))
      (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hf0))).ne'
  have hFM : Params.fpp f ∣ D.q * ((∏ t, D.Δ t w₁) * C) := by
    by_cases h3 : 3 ∣ f
    · have hg3 : Nat.gcd f 3 = 3 := Nat.gcd_eq_right h3
      obtain ⟨k, hk⟩ := h3
      have hF3 : Params.fpp f = k := by
        unfold Params.fpp
        rw [hg3, hk]
        exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [hF3]
      rw [hk] at hdvd'
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdvd'
    · have hcop3 : Nat.Coprime f 3 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3).symm
      have hg1 : Nat.gcd f 3 = 1 := hcop3
      have hF3 : Params.fpp f = f := by unfold Params.fpp; rw [hg1, Nat.div_one]
      rw [hF3]
      exact hcop3.dvd_of_dvd_mul_left hdvd'
  have hcopF : Nat.Coprime (Params.fpp f) D.q :=
    Nat.Coprime.coprime_dvd_left hFf ((Nat.Prime.coprime_iff_not_dvd hqp).2 hqf).symm
  have hFPC : Params.fpp f ∣ (∏ t, D.Δ t w₁) * C := hcopF.dvd_of_dvd_mul_left hFM
  have hΔprod : ∏ t, D.Δ t w₁ =
      (∏ t, D.q ^ (D.Δ t w₁).factorization D.q) * ∏ t, D.Δ' t w₁ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun t _ => hΔeq t
  have hcopQ : Nat.Coprime (Params.fpp f) (∏ t, D.q ^ (D.Δ t w₁).factorization D.q) :=
    Nat.Coprime.prod_right fun t _ => Nat.Coprime.pow_right _ hcopF
  have hFP'C : Params.fpp f ∣ (∏ t, D.Δ' t w₁) * C := by
    rw [hΔprod, mul_assoc] at hFPC
    exact hcopQ.dvd_of_dvd_mul_left hFPC
  exact ⟨hΔ'pos, hΔ'dvd, hCpos, hf0, hF0, hqf, hFP'C⟩

open Classical in
/-- **L3.6(4) step (upper bound on `f''`), core, for every parameter record**
(`paper.txt:2217–2241`). -/
theorem fpp_core_aux (P : Params) (g₀ g₁ : ℕ) (D : AncestorData) (hD : P.AncestorHyp g₀ g₁ D)
    (w₁ : ℤ × ℤ) (hw₁ : w₁ ∈ P.A0clean g₀ g₁ D) (w₂ : ℤ × ℤ) (hw₂ : w₂ ∈ P.A0clean g₀ g₁ D)
    (hne : w₁ ≠ w₂) (f : ℕ) (hf : f ∈ P.Sbad) (hdvd : f ∣ Params.mAP D w₁ w₂) :
    Params.fpp f ≤ Params.fflat (D.r + 1) f * P.K0 ^ D.r * P.Egcd ^ D.r *
      ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q) := by
  obtain ⟨hΔ'pos, hΔ'dvd, hCpos, hf0, hF0, hqf, hFP'C⟩ :=
    fpp_basic P g₀ g₁ D hD w₁ hw₁ w₂ hw₂ hne f hf hdvd
  obtain ⟨hbase, hqp, hBq, hqQ, hqexc, hrq, hns, hrJ, -, hast, -⟩ := hD
  obtain ⟨hw1A, hclean⟩ := Finset.mem_filter.1 hw₁
  obtain ⟨hlat₁, -, hall⟩ := Params.mem_Aalg.1 hw1A
  have hprim : Int.gcd w₁.1 w₁.2 = 1 := (Params.mem_latBoxPrim hlat₁).2.2
  have hFf : Params.fpp f ∣ f := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  obtain ⟨C, hC⟩ : ∃ C, C = (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q := ⟨_, rfl⟩
  rw [← hC] at hCpos hFP'C ⊢
  have hF_le : Params.fpp f ≤ (∏ t, Nat.gcd (Params.fpp f) (D.Δ' t w₁)) * C := by
    have h1 : Params.fpp f ∣ Nat.gcd (Params.fpp f) ((∏ t, D.Δ' t w₁) * C) :=
      Nat.dvd_gcd dvd_rfl hFP'C
    have h2 : Nat.gcd (Params.fpp f) ((∏ t, D.Δ' t w₁) * C) ∣
        Nat.gcd (Params.fpp f) (∏ t, D.Δ' t w₁) * Nat.gcd (Params.fpp f) C :=
      nat_gcd_mul_dvd _ _ _
    have h3 : Nat.gcd (Params.fpp f) (∏ t, D.Δ' t w₁) * Nat.gcd (Params.fpp f) C ∣
        (∏ t, Nat.gcd (Params.fpp f) (D.Δ' t w₁)) * C :=
      mul_dvd_mul (gcd_prod_dvd_prod_gcd _ _ _) (Nat.gcd_dvd_right _ _)
    refine Nat.le_of_dvd ?_ (h1.trans (h2.trans h3))
    exact Nat.mul_pos (Finset.prod_pos fun t _ =>
      Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hF0)) hCpos
  -- hypotheses of the pure number-theoretic core
  have hpow : ∀ t p e, p.Prime → p ^ e ∣ Params.fpp f → p ^ e ∣ D.Δ' t w₁ → p ^ e ≤ P.H0 := by
    intro t p e hp h1 h2
    by_contra hlt
    exact hclean t f hf p e hp (not_le.1 hlt) (h1.trans hFf) h2
  have heH : ∀ p e, p.Prime → p ^ e ≤ P.H0 → e ≤ P.eH0 p := by
    intro p e hp he
    have hlt : e < p ^ e := Nat.lt_pow_self hp.one_lt
    unfold Params.eH0
    exact Nat.le_findGreatest (le_of_lt (lt_of_lt_of_le hlt he)) he
  have hIII : ∀ t, ∏ p ∈ (D.Δ' t w₁).primeFactors.filter
        (fun p => p ^ 2 ≤ P.H0 ∧ 2 ≤ (D.Δ' t w₁).factorization p),
        p ^ min ((D.Δ' t w₁).factorization p) (P.eH0 p) ≤ P.K0 := by
    intro t
    have h := (hall t).2.2
    unfold Params.CondIII at h
    exact h
  have hII : ∀ t, ∏ p ∈ (Nat.gcd (D.Δ' t w₁) D.Ranc).primeFactors, p ≤ P.Egcd := by
    intro t
    have h := (hall t).2.1
    unfold Params.CondII at h
    exact h.2
  have hR : ∀ t₁ t₂ p, t₁ ≠ t₂ → p.Prime → p ∣ D.Δ' t₁ w₁ → p ∣ D.Δ' t₂ w₁ → p ∣ D.Ranc := by
    intro t₁ t₂ p hne' hp h1 h2
    have h1' := h1.trans (hΔ'dvd t₁)
    have h2' := h2.trans (hΔ'dvd t₂)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact D.dvd_Ranc_aux hprim hlt hp h1' h2'
    · exact D.dvd_Ranc_aux hprim hgt hp h2' h1'
  have hgp := prod_gcd_le_core (r := D.r) (Params.fpp f) hF0 (fun t => D.Δ' t w₁) hΔ'pos
    P.H0 P.K0 P.Egcd D.Ranc P.eH0 hpow heH hIII hII hR
  have hfl : Params.fflat (D.r + 1) f = ∏ p ∈ (Params.fpp f).primeFactors,
      p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1)) := rfl
  rw [hfl]
  exact hF_le.trans (Nat.mul_le_mul_right _ hgp)

/-- `log t ≤ 2 √t`. -/
theorem log_le_two_sqrt {t : ℝ} (ht : 0 < t) : log t ≤ 2 * Real.sqrt t := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 ht)
  rw [Real.log_sqrt ht.le] at h1
  linarith

/-- Pure real analysis for the number of maps `{p ∣ f♭₀} → V` (`paper.txt:2214–2216`): if
`(k+1)! ≤ e^{9Λ}`, `V ≤ 2ℓ` and `e^{ℓ/3} ≤ Λ` with `ℓ ≥ 10⁹`, then `V^k ≤ e^{Λ/100}`. -/
theorem pow_le_exp_aux {ℓ Λ : ℝ} (hℓ : (10 : ℝ) ^ 9 ≤ ℓ) (hΛ : exp (ℓ / 3) ≤ Λ) {V k : ℕ}
    (hV : (V : ℝ) ≤ 2 * ℓ) (hfact : (((k + 1).factorial : ℕ) : ℝ) ≤ exp (9 * Λ)) :
    (V : ℝ) ^ k ≤ exp (1 / 100 * Λ) := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (exp_pos _) hΛ
  have hℓ0 : 0 < ℓ := by linarith
  rcases Nat.lt_or_ge V 2 with hV2 | hV2
  · have hV1 : (V : ℝ) ≤ 1 := by
      have : V ≤ 1 := by omega
      exact_mod_cast this
    exact (pow_le_one₀ (Nat.cast_nonneg _) hV1).trans (one_le_exp (by positivity))
  · have hV0 : (0 : ℝ) < V := by exact_mod_cast (by omega : 0 < V)
    obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = log (2 * ℓ) := ⟨_, rfl⟩
    have hlam0 : 0 < lam := by rw [hlam]; exact log_pos (by linarith)
    have hlogV : log (V : ℝ) ≤ lam := by rw [hlam]; exact log_le_log hV0 hV
    have hclaim : (k : ℝ) * lam ≤ 1 / 100 * Λ := by
      by_contra hcon
      push_neg at hcon
      have hy0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hyk : Λ < 100 * (((k : ℝ) + 1) * lam) := by nlinarith [hlam0, hcon]
      -- Stirling-type bound `y log y ≤ y + 9Λ`
      have hstir : ((k : ℝ) + 1) * log ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) + 9 * Λ := by
        have h1 := Real.pow_div_factorial_le_exp _ hy0.le (k + 1)
        have hfpos : (0 : ℝ) < (((k + 1).factorial : ℕ) : ℝ) := by
          exact_mod_cast Nat.factorial_pos _
        rw [div_le_iff₀ hfpos] at h1
        have h2 : ((k : ℝ) + 1) ^ (k + 1) ≤ exp (((k : ℝ) + 1) + 9 * Λ) := by
          rw [exp_add]
          exact h1.trans (mul_le_mul_of_nonneg_left hfact (exp_pos _).le)
        have h3 := log_le_log (pow_pos hy0 _) h2
        rw [Real.log_pow, Real.log_exp] at h3
        push_cast at h3
        exact h3
      -- lower bound for `log y`
      have hk0 : 0 < Λ / (100 * lam) := by positivity
      have hk0lt : Λ / (100 * lam) < (k : ℝ) + 1 := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith [hyk]
      have hlogk0 : ℓ / 3 - 100 * lam ≤ log (Λ / (100 * lam)) := by
        rw [Real.log_div hΛ0.ne' (by positivity)]
        have h1 : ℓ / 3 ≤ log Λ := by
          have := log_le_log (exp_pos _) hΛ
          rwa [Real.log_exp] at this
        have h2 : log (100 * lam) ≤ 100 * lam - 1 := Real.log_le_sub_one_of_pos (by positivity)
        linarith
      have hlogy : log (Λ / (100 * lam)) ≤ log ((k : ℝ) + 1) := log_le_log hk0 hk0lt.le
      have hlamle : lam ≤ 1 + 2 * Real.sqrt ℓ := by
        rw [hlam, log_mul (by norm_num) hℓ0.ne']
        have h1 : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have h2 := log_le_two_sqrt hℓ0
        linarith
      have hsq := Real.sq_sqrt hℓ0.le
      have hs0 := Real.sqrt_nonneg ℓ
      have hs : (31622 : ℝ) ≤ Real.sqrt ℓ := by
        by_contra hlt
        push_neg at hlt
        nlinarith
      have hbig : 1000 * lam + 1 ≤ ℓ / 3 := by
        nlinarith [mul_le_mul_of_nonneg_right hs hs0]
      have hfin : 900 * lam ≤ log ((k : ℝ) + 1) - 1 := by linarith
      have h4 : 9 * Λ < ((k : ℝ) + 1) * (log ((k : ℝ) + 1) - 1) := by
        nlinarith [mul_le_mul_of_nonneg_left hfin hy0.le, hyk]
      nlinarith
    calc (V : ℝ) ^ k = exp ((k : ℝ) * log V) := by
          rw [← Real.log_pow, exp_log (pow_pos hV0 _)]
      _ ≤ exp (1 / 100 * Λ) := by
          apply exp_le_exp.2
          calc (k : ℝ) * log V ≤ k * lam := mul_le_mul_of_nonneg_left hlogV (Nat.cast_nonneg _)
            _ ≤ _ := hclaim

/-- A finite set of naturals `≥ 2` has product `≥ (card + 1)!`. -/
theorem factorial_le_prod_finset (U : Finset ℕ) (hU : ∀ p ∈ U, 2 ≤ p) :
    (U.card + 1).factorial ≤ ∏ p ∈ U, p := by
  induction U using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs2 : ∀ p ∈ s, 2 ≤ p := fun p hp => hU p (Finset.mem_insert_of_mem hp)
    have hcard : s.card + 1 + 1 ≤ a := by
      have hsub : s ⊆ Finset.Ico 2 a :=
        fun p hp => Finset.mem_Ico.2 ⟨hs2 p hp, hlt p hp⟩
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Ico] at h1
      have h2 : 2 ≤ a := hU a (Finset.mem_insert_self _ _)
      omega
    rw [Finset.card_insert_of_notMem has, Finset.prod_insert has]
    calc (s.card + 1 + 1).factorial = (s.card + 1 + 1) * (s.card + 1).factorial :=
          Nat.factorial_succ _
      _ ≤ a * ∏ p ∈ s, p := Nat.mul_le_mul hcard (ih hs2)

/-- Pigeonhole: if `p^α ∣ ∏_{i ∈ ι} T_i` with all `T_i ≠ 0`, some `T_i` is divisible by
`p^{⌈α/|ι|⌉}` (`paper.txt:2210–2211`). -/
theorem exists_pow_dvd_of_prod {ι : Type*} [Fintype ι] [Nonempty ι] (T : ι → ℕ)
    (hT : ∀ i, T i ≠ 0) {p : ℕ} (hp : p.Prime) {α : ℕ} (hα : p ^ α ∣ ∏ i, T i) :
    ∃ i, p ^ ((α + Fintype.card ι - 1) / Fintype.card ι) ∣ T i := by
  classical
  by_contra hcon
  push_neg at hcon
  have hn0 : 0 < Fintype.card ι := Fintype.card_pos
  obtain ⟨e, he⟩ : ∃ e, e = (α + Fintype.card ι - 1) / Fintype.card ι := ⟨_, rfl⟩
  rw [← he] at hcon
  have hlt : ∀ i, (T i).factorization p < e := by
    intro i
    by_contra h
    push_neg at h
    exact hcon i ((hp.pow_dvd_iff_le_factorization (hT i)).2 h)
  have hprod0 : (∏ i, T i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hT i
  have h1 : α ≤ (∏ i, T i).factorization p := (hp.pow_dvd_iff_le_factorization hprod0).1 hα
  have h2 : (∏ i, T i).factorization p = ∑ i, (T i).factorization p := by
    rw [Nat.factorization_prod (fun i _ => hT i), Finset.sum_apply']
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have he0 : e ≠ 0 := by
    intro h0
    have := hlt i₀
    omega
  obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have h3 : ∑ i, (T i).factorization p ≤ Fintype.card ι * e' := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset ι) (fun i => (T i).factorization p) e'
      (fun i _ => by have := hlt i; omega)
    simpa [Finset.card_univ] using this
  have h4 : e * Fintype.card ι ≤ α + Fintype.card ι - 1 := by
    rw [he]; exact Nat.div_mul_le_self _ _
  have h5 : e * Fintype.card ι = e' * Fintype.card ι + Fintype.card ι := by
    rw [he']; ring
  have h6 : e' * Fintype.card ι = Fintype.card ι * e' := Nat.mul_comm _ _
  omega

namespace Params

variable {P : Params}

/-- (3.2), second half, for a modulus dividing the cross product. -/
theorem eq_of_dvd_cross {q rq m : ℕ} {w w' : ℤ × ℤ} (hw : w ∈ P.latBoxPrim q rq)
    (hw' : w' ∈ P.latBoxPrim q rq) (hmq : Nat.Coprime m q)
    (hm : (m : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1)
    (hbig : 5 * (P.Efun q : ℤ) ^ 2 < 32 * (q * m : ℕ)) : w = w' := by
  obtain ⟨hB, -, hp⟩ := mem_latBoxPrim hw
  obtain ⟨hB', -, hp'⟩ := mem_latBoxPrim hw'
  have hdet := Bq_det_bound hB hB'
  have hq := q_dvd_cross hw hw'
  have hqm : ((q * m : ℕ) : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1 := by
    push_cast
    exact (Int.isCoprime_iff_gcd_eq_one.2 (by simpa using hmq.symm)).mul_dvd hq hm
  have hδ0 : w'.2 * w.1 - w.2 * w'.1 = 0 := by
    by_contra h0
    have := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hqm)
    linarith
  exact eq_of_cross_eq_zero (Bq_nonneg hB).1 (Bq_nonneg hB).2 (Bq_nonneg hB').1
    (Bq_nonneg hB').2 hp hp' hδ0

open Classical in
/-- One large prime power `p^β > H₀`: at most `|ι|` points (`paper.txt:2212`). -/
theorem flat_case_one {q rq : ℕ} {ι : Type*} [Fintype ι] (vec : ι → ℤ × ℤ)
    (hvec : ∀ i, IsCoprime (vec i).2 (vec i).1) (A : Finset (ℤ × ℤ))
    (hA : A ⊆ P.latBoxPrim q rq) (m : ℕ) (hmq : Nat.Coprime m q)
    (hbig : 5 * (P.Efun q : ℤ) ^ 2 < 32 * (q * m : ℕ))
    (hline : ∀ w ∈ A, ∃ i, (m : ℤ) ∣ (vec i).2 * w.1 - (vec i).1 * w.2) :
    A.card ≤ Fintype.card ι := by
  have hsub : A ⊆ Finset.univ.biUnion
      (fun i => A.filter fun w => (m : ℤ) ∣ (vec i).2 * w.1 - (vec i).1 * w.2) := by
    intro w hw
    obtain ⟨i, hi⟩ := hline w hw
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hw, hi⟩⟩
  have h1 : ∀ i, (A.filter fun w => (m : ℤ) ∣ (vec i).2 * w.1 - (vec i).1 * w.2).card ≤ 1 := by
    intro i
    apply Finset.card_le_one.2
    intro a ha b hb
    obtain ⟨haA, had⟩ := Finset.mem_filter.1 ha
    obtain ⟨hbA, hbd⟩ := Finset.mem_filter.1 hb
    exact latBoxPrim_eq_of_dvd' (hA haA) (hA hbA) hmq (hvec i) had hbd hbig
  have h2 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h4 : ∑ i : ι, (A.filter fun w => (m : ℤ) ∣ (vec i).2 * w.1 - (vec i).1 * w.2).card ≤
      ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ => h1 i
  simpa using h2.trans h4

open Classical in
/-- A prefix `f♭₀ = ∏_{p ∈ U} p^{E_p} > H₀`: the points are determined by the map
`U → ι` choosing the line for each prime (`paper.txt:2213–2216`). -/
theorem flat_case_two {q rq : ℕ} (hqp : q.Prime) {ι : Type*} [Fintype ι] [Nonempty ι]
    (vec : ι → ℤ × ℤ) (hvec : ∀ i, IsCoprime (vec i).2 (vec i).1) (A : Finset (ℤ × ℤ))
    (hA : A ⊆ P.latBoxPrim q rq) (U : Finset ℕ) (E : ℕ → ℕ) (hU : ∀ p ∈ U, p.Prime)
    (hUq : ∀ p ∈ U, p ≠ q)
    (hbig : 5 * (P.Efun q : ℤ) ^ 2 < 32 * (q * ∏ p ∈ U, p ^ E p : ℕ))
    (hline : ∀ w ∈ A, ∀ p ∈ U, ∃ i,
      ((p ^ E p : ℕ) : ℤ) ∣ (vec i).2 * w.1 - (vec i).1 * w.2) :
    A.card ≤ Fintype.card ι ^ U.card := by
  choose! φ hφ using hline
  have hmq : Nat.Coprime (∏ p ∈ U, p ^ E p) q :=
    Nat.Coprime.prod_left fun p hp =>
      Nat.Coprime.pow_left _ ((Nat.coprime_primes (hU p hp) hqp).2 (hUq p hp))
  have hinj : Set.InjOn (fun w : ℤ × ℤ => fun p : U => φ w p.1) (A : Set (ℤ × ℤ)) := by
    intro w hw w' hw' heq
    have hwA : w ∈ A := hw
    have hwA' : w' ∈ A := hw'
    have hdv : ∀ p ∈ U, ((p ^ E p : ℕ) : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1 := by
      intro p hp
      have e1 : φ w p = φ w' p := congrFun heq ⟨p, hp⟩
      have hd := hφ w hwA p hp
      have hd' := hφ w' hwA' p hp
      rw [← e1] at hd'
      exact cross_dvd_of_line (hvec _) hd hd'
    have hnat : ∏ p ∈ U, p ^ E p ∣ (w'.2 * w.1 - w.2 * w'.1).natAbs :=
      prod_primePow_dvd _ E U hU fun p hp => Int.natCast_dvd.1 (hdv p hp)
    have hm : ((∏ p ∈ U, p ^ E p : ℕ) : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1 :=
      Int.natCast_dvd.2 hnat
    exact eq_of_dvd_cross (hA hwA) (hA hwA') hmq hm hbig
  have hmaps : Set.MapsTo (fun w : ℤ × ℤ => fun p : U => φ w p.1) (A : Set (ℤ × ℤ))
      ((Finset.univ : Finset (U → ι)) : Set (U → ι)) := fun w _ => Finset.mem_coe.2 (Finset.mem_univ _)
  calc A.card ≤ (Finset.univ : Finset (U → ι)).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = Fintype.card ι ^ U.card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]

end Params

open Classical in
/-- **L3.6(4) `f♭ > H₀`, one `f`** (`paper.txt:2209–2216`): with `V = {a*_0, …, a*_{r−1}, a₂}`,
pigeonhole puts each `p^{⌈α/V⌉}` on some `|b_v a₁ − a_v b₁|`. Either some `p^β ∥ f♭` exceeds
`H₀ > E_q²/q` (at most `V` points by (3.2)), or a prefix `f♭₀ ∈ (H₀, H₀²]` with
`V^{ω(f♭₀)} = L_N(1/3, o(1))` maps `{p ∣ f♭₀} → V`, each a congruence modulo `f♭₀` hitting at
most one point. -/
theorem flat_large_per_f : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ w₂ ∈ P.A0clean g₀ g₁ D, ∀ f ∈ P.Sbad,
      ((((P.A0clean g₀ g₁ D).erase w₂).filter fun w₁ =>
          f ∣ Params.mAP D w₁ w₂ ∧ P.H0 < Params.fflat (D.r + 1) f).card : ℝ) ≤
        L13 P.N 0.01 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, eventually_loglog_ge ((10 : ℝ) ^ 9)]
    with N hL hℓ P hPN hP
  subst hPN
  intro g₀ g₁ D hD w₂ hw₂ f hf
  have hD' := hD
  obtain ⟨hbase, hqp, hBq, hqQ, hqexc, hrq, hns, hrJ, -, hast, -⟩ := hD
  have hΛh := abs_le.1 hP.Λ13h_near
  have hlam := hL.lam
  have hL1 : (1 : ℝ) ≤ P.Λ13h := by linarith
  have hqf : ∀ f ∈ P.Sbad, ¬ D.q ∣ f := by
    intro f hf hqf; apply hqexc
    simp only [Params.Qexc, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hBq, hqQ⟩, hqp, Or.inr ⟨f, hf, hqf⟩⟩
  -- `H₀ ≥ e^{4Λ̂}`
  have hH0 : exp (4 * (P.Λ13h : ℝ)) ≤ P.H0 := by
    have := (Params.expWin_bounds hP.H0_win).1
    have h1 : exp (21 / 5 * (P.Λ13h : ℝ)) =
        exp (4 * (P.Λ13h : ℝ)) * exp (1 / 5 * (P.Λ13h : ℝ)) := by
      rw [← exp_add]; ring_nf
    have h2 : 4 ≤ exp (1 / 5 * (P.Λ13h : ℝ)) := by
      have : (3 : ℝ) ≤ 1 / 5 * (P.Λ13h : ℝ) := by linarith
      linarith [add_one_le_exp (1 / 5 * (P.Λ13h : ℝ))]
    have h3 : 1 ≤ exp (4 * (P.Λ13h : ℝ)) := one_le_exp (by linarith)
    nlinarith
  have hH01 : 1 ≤ P.H0 := by
    have : (1 : ℝ) ≤ P.H0 := le_trans (one_le_exp (by linarith)) hH0
    exact_mod_cast this
  have hL13pos : 0 < L13 P.N 0.01 := exp_pos _
  obtain ⟨S, hS⟩ : ∃ S : Finset (ℤ × ℤ), S = ((P.A0clean g₀ g₁ D).erase w₂).filter
      (fun w₁ => f ∣ Params.mAP D w₁ w₂ ∧ P.H0 < Params.fflat (D.r + 1) f) := ⟨_, rfl⟩
  rw [← hS]
  by_cases hFb : P.H0 < Params.fflat (D.r + 1) f
  swap
  · have h0 : S.card = 0 := by
      rw [hS]
      exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun w _ h => hFb h.2)
    rw [h0, Nat.cast_zero]; exact hL13pos.le
  -- numerics
  have hr : (D.r : ℝ) ≤ log (log (P.N : ℝ)) := by
    have hJ := Params.J_le hP hL
    have hl := hL.loglog
    have h1 : 2 * D.r ≤ P.J + 1 := by omega
    have h1' : (2 * D.r : ℝ) ≤ P.J + 1 := by exact_mod_cast h1
    linarith
  have hexp1 : exp 1 ≤ log (P.N : ℝ) := by
    have := hL.logN
    linarith [exp_one_lt_d9]
  have hΛ3 : exp (log (log (P.N : ℝ)) / 3) ≤ Lambda13 (P.N : ℝ) := by
    have h1 := rpow_third_le_Lambda13 hexp1
    have h2 : log (P.N : ℝ) ^ ((1 : ℝ) / 3) = exp (log (log (P.N : ℝ)) / 3) := by
      rw [rpow_def_of_pos (by linarith [hL.logN])]; congr 1; ring
    rwa [h2] at h1
  have hsq : L13 P.N 2.1 ^ 2 = exp (21 / 5 * Lambda13 (P.N : ℝ)) := by
    unfold L13; rw [← exp_nat_mul]; congr 1; push_cast; linarith
  have hH0sq : (P.H0 : ℝ) * P.H0 ≤ exp (9 * Lambda13 (P.N : ℝ)) := by
    have hx := hL.lam
    have hH0le := Params.H0_le hP hL
    have h1 : (P.H0 : ℝ) ≤ 625 * exp (21 / 5 * Lambda13 (P.N : ℝ)) := by
      rw [← hsq]; exact hH0le
    have h2 : (390625 : ℝ) ≤ exp (3 / 5 * Lambda13 (P.N : ℝ)) := by
      have e : exp (3 / 5 * Lambda13 (P.N : ℝ)) =
          exp (3 / 10 * Lambda13 (P.N : ℝ)) * exp (3 / 10 * Lambda13 (P.N : ℝ)) := by
        rw [← exp_add]; congr 1; ring
      have h := add_one_le_exp (3 / 10 * Lambda13 (P.N : ℝ))
      have hX : (3001 : ℝ) ≤ exp (3 / 10 * Lambda13 (P.N : ℝ)) := by linarith
      rw [e]
      nlinarith [mul_le_mul hX hX (by norm_num) (by positivity)]
    have e2 : exp (9 * Lambda13 (P.N : ℝ)) = exp (21 / 5 * Lambda13 (P.N : ℝ)) *
        exp (21 / 5 * Lambda13 (P.N : ℝ)) * exp (3 / 5 * Lambda13 (P.N : ℝ)) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    rw [e2]
    have hp : 0 < exp (21 / 5 * Lambda13 (P.N : ℝ)) := exp_pos _
    have h3 : (P.H0 : ℝ) * P.H0 ≤
        (625 * exp (21 / 5 * Lambda13 (P.N : ℝ))) * (625 * exp (21 / 5 * Lambda13 (P.N : ℝ))) :=
      mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_pos hp hp).le]
  have hSsub : S ⊆ P.latBoxPrim D.q D.rq := by
    intro w hw
    rw [hS] at hw
    exact Params.A0clean_subset g₀ g₁ D
      (Finset.mem_of_mem_erase (Finset.mem_filter.1 hw).1)
  have hlat₂ := Params.A0clean_subset g₀ g₁ D hw₂
  -- the index type and lines
  obtain ⟨vec, hv0, hvs⟩ : ∃ vec : Option (Fin D.r) → ℤ × ℤ,
      vec none = w₂ ∧ ∀ t, vec (some t) = D.astar t :=
    ⟨fun o => o.elim w₂ D.astar, rfl, fun _ => rfl⟩
  have hvec : ∀ i, IsCoprime (vec i).2 (vec i).1 := by
    intro i
    cases i with
    | none =>
      rw [hv0]
      exact (Int.isCoprime_iff_gcd_eq_one.2 (Params.mem_latBoxPrim hlat₂).2.2).symm
    | some t =>
      rw [hvs]
      exact (Int.isCoprime_iff_gcd_eq_one.2 (hast t).2.2.2.2.1).symm
  have hcardι : Fintype.card (Option (Fin D.r)) = D.r + 1 := by simp
  -- `F = f''` and its exponents
  have hF0 : Params.fpp f ≠ 0 := by
    intro h0
    have h1 : Params.fflat (D.r + 1) f = 1 := by
      unfold Params.fflat; rw [h0]; simp
    rw [h1] at hFb
    omega
  have hFf : Params.fpp f ∣ f := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hpq : ∀ p ∈ (Params.fpp f).primeFactors, p ≠ D.q := by
    intro p hp hpq'
    obtain ⟨-, hpd, -⟩ := Nat.mem_primeFactors.1 hp
    exact hqf f hf (hpq' ▸ hpd.trans hFf)
  -- the pigeonhole step, for each point of `S`
  have hline : ∀ w₁ ∈ S, ∀ p ∈ (Params.fpp f).primeFactors, ∃ i : Option (Fin D.r),
      ((p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1)) : ℕ) : ℤ) ∣
        (vec i).2 * w₁.1 - (vec i).1 * w₁.2 := by
    intro w₁ hw₁ p hp
    rw [hS] at hw₁
    obtain ⟨hw₁e, hdvd, -⟩ := Finset.mem_filter.1 hw₁
    obtain ⟨hw₁ne, hw₁A⟩ := Finset.mem_erase.1 hw₁e
    obtain ⟨hΔ'pos, hΔ'dvd, hCpos, hf0, hF0', hqf', hFPC⟩ :=
      fpp_basic P g₀ g₁ D hD' w₁ hw₁A w₂ hw₂ hw₁ne f hf hdvd
    have hlat₁ := Params.A0clean_subset g₀ g₁ D hw₁A
    have hqdvd : D.q ∣ (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs :=
      Int.natCast_dvd.1 (Params.q_dvd_cross hlat₁ hlat₂)
    obtain ⟨T, hT0', hTs⟩ : ∃ T : Option (Fin D.r) → ℕ,
        T none = (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q ∧ ∀ t, T (some t) = D.Δ' t w₁ :=
      ⟨fun o => o.elim ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q) (fun t => D.Δ' t w₁),
        rfl, fun _ => rfl⟩
    have hT0 : ∀ i, T i ≠ 0 := by
      intro i
      cases i with
      | none => rw [hT0']; exact hCpos.ne'
      | some t => rw [hTs]; exact hΔ'pos t
    have hprod : ∏ i, T i =
        (∏ t, D.Δ' t w₁) * ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q) := by
      rw [Fintype.prod_option, hT0']
      simp only [hTs]
      exact mul_comm _ _
    have hpd : p ^ (Params.fpp f).factorization p ∣ ∏ i, T i := by
      rw [hprod]
      exact (Nat.ordProj_dvd _ _).trans hFPC
    obtain ⟨hpp, -, -⟩ := Nat.mem_primeFactors.1 hp
    obtain ⟨i, hi⟩ := exists_pow_dvd_of_prod T hT0 hpp hpd
    refine ⟨i, ?_⟩
    rw [hcardι] at hi
    apply Int.natCast_dvd.2
    cases i with
    | none =>
      rw [hT0'] at hi
      have h1 : p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1)) ∣
          (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs := hi.trans (Nat.div_dvd_of_dvd hqdvd)
      have h2 : (w₂.2 * w₁.1 - w₂.1 * w₁.2) = (w₂.2 * w₁.1 - w₁.2 * w₂.1) := by ring
      rw [hv0, h2]
      exact h1
    | some t =>
      rw [hTs] at hi
      rw [hvs]
      exact hi.trans (hΔ'dvd t)
  -- case split
  by_cases hbig1 : ∃ p ∈ (Params.fpp f).primeFactors,
      P.H0 < p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1))
  · -- one large prime power
    obtain ⟨p, hp, hpH⟩ := hbig1
    have hmq : Nat.Coprime (p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) /
        (D.r + 1))) D.q :=
      Nat.Coprime.pow_left _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) hqp).2
        (hpq p hp))
    have hbig : 5 * (P.Efun D.q : ℤ) ^ 2 < 32 * (D.q *
        (p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1))) : ℕ) :=
      Params.five_Efun_sq_lt hP hL1 hqp hBq hqQ
        (m := p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1)))
        (le_trans hH0 (by exact_mod_cast hpH.le))
    have hc := Params.flat_case_one vec hvec S hSsub _ hmq hbig
      (fun w hw => hline w hw p hp)
    rw [hcardι] at hc
    have hc' : (S.card : ℝ) ≤ (D.r : ℝ) + 1 := by exact_mod_cast hc
    have hlam2 := hL.lamloglog
    have hl := hL.loglog
    have h1 := add_one_le_exp (1 / 100 * Lambda13 (P.N : ℝ))
    have : L13 P.N 0.01 = exp (1 / 100 * Lambda13 (P.N : ℝ)) := by
      unfold L13; congr 1; norm_num
    rw [this]
    nlinarith [sq_nonneg (log (log (P.N : ℝ)))]
  · -- all prime powers are `≤ H₀`: a prefix `f♭₀ ∈ (H₀, H₀²]`
    push_neg at hbig1
    have hw : ∀ p ∈ (Params.fpp f).primeFactors,
        p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1)) ≤ P.H0 := hbig1
    have hFb' : P.H0 < ∏ p ∈ (Params.fpp f).primeFactors,
        p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1)) := hFb
    obtain ⟨U, hUT, hU1, hU2⟩ := exists_prefix_prod_gt _
      (fun p => p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1)))
      P.H0 P.H0 hH01 hw hFb'
    have hUp : ∀ p ∈ U, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hUT hp)
    have hUq : ∀ p ∈ U, p ≠ D.q := fun p hp => hpq p (hUT hp)
    have hbig : 5 * (P.Efun D.q : ℤ) ^ 2 < 32 * (D.q *
        (∏ p ∈ U, p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1))) : ℕ) :=
      Params.five_Efun_sq_lt hP hL1 hqp hBq hqQ
        (m := ∏ p ∈ U, p ^ (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1)))
        (le_trans hH0 (by exact_mod_cast hU1.le))
    have hc := Params.flat_case_two hqp vec hvec S hSsub U
      (fun p => (((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1))) hUp hUq hbig
      (fun w hw p hp => hline w hw p (hUT hp))
    rw [hcardι] at hc
    -- `ω ≤ 26 Υ`: `(|U|+1)! ≤ ∏ p ≤ f♭₀ ≤ H₀²`
    have hfac : (U.card + 1).factorial ≤ P.H0 * P.H0 := by
      refine (factorial_le_prod_finset U fun p hp => (hUp p hp).two_le).trans ?_
      refine le_trans ?_ hU2
      apply Nat.le_of_dvd
      · exact lt_of_le_of_lt (Nat.zero_le _) hU1
      · refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
        obtain ⟨hpp, hpdF, -⟩ := Nat.mem_primeFactors.1 (hUT hp)
        have h1 : 0 < (Params.fpp f).factorization p :=
          hpp.factorization_pos_of_dvd hF0 hpdF
        have h2 : 1 ≤ ((Params.fpp f).factorization p + (D.r + 1) - 1) / (D.r + 1) :=
          (Nat.le_div_iff_mul_le (Nat.succ_pos D.r)).2 (by omega)
        exact dvd_pow_self p (Nat.one_le_iff_ne_zero.1 h2)
    have hfacR : (((U.card + 1).factorial : ℕ) : ℝ) ≤ exp (9 * Lambda13 (P.N : ℝ)) := by
      have : (((U.card + 1).factorial : ℕ) : ℝ) ≤ ((P.H0 * P.H0 : ℕ) : ℝ) := by
        exact_mod_cast hfac
      push_cast at this
      exact this.trans hH0sq
    have hVle : ((D.r + 1 : ℕ) : ℝ) ≤ 2 * log (log (P.N : ℝ)) := by
      have hl := hL.loglog
      push_cast
      linarith
    have hnum := pow_le_exp_aux hℓ hΛ3 hVle hfacR
    have : L13 P.N 0.01 = exp (1 / 100 * Lambda13 (P.N : ℝ)) := by
      unfold L13; congr 1; norm_num
    rw [this]
    refine le_trans ?_ hnum
    exact_mod_cast hc

theorem Params.flatNum : EvParams fun P =>
    L13 P.N 1.48 * L13 P.N 0.01 ≤ L13 P.N 1.50 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_L13_mono (show (1.48 + 0.01 : ℝ) ≤ 1.50 by norm_num)]
    with N h P hPN hP
  subst hPN
  rw [L13_mul]; exact h

open Classical in
/-- **L3.6(4) `f♭ > H₀`** from the per-`f` count and `|S_bad| ≤ L_N(1/3,1.48)` (L3.6(1)). -/
theorem lemma_3_6_4_step_flat_large_proof (hC : ClassicalInputs) : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ w₂ ∈ P.A0clean g₀ g₁ D,
      ((((P.A0clean g₀ g₁ D).erase w₂).filter fun w₁ =>
          ∃ f ∈ P.Sbad, f ∣ Params.mAP D w₁ w₂ ∧ P.H0 < Params.fflat (D.r + 1) f).card : ℝ) ≤
        L13 P.N 1.50 := by
  have H := (lemma_3_6_1 hC.largeSieve hC.pnt).and (flat_large_per_f.and Params.flatNum)
  refine H.mono fun P hP ⟨h1, hper, hnum⟩ => ?_
  intro g₀ g₁ D hD w₂ hw₂
  obtain ⟨hSbad, -, -⟩ := h1 hD.1.1
  have hcnt := card_filter_exists_mem_le ((P.A0clean g₀ g₁ D).erase w₂) P.Sbad
    (fun f w₁ => f ∣ Params.mAP D w₁ w₂ ∧ P.H0 < Params.fflat (D.r + 1) f) (L13 P.N 0.01)
    (fun f hf => hper g₀ g₁ D hD w₂ hw₂ f hf)
  calc _ ≤ P.Sbad.card * L13 P.N 0.01 := hcnt
    _ ≤ L13 P.N 1.48 * L13 P.N 0.01 := mul_le_mul_of_nonneg_right hSbad (exp_pos _).le
    _ ≤ L13 P.N 1.50 := hnum

/-- `|b₂a₁ − a₂b₁|/q ≤ L_N(1/3, 4.01)` on `B_q`. -/
theorem Params.cross_div_q_le : EvParams fun P => ∀ q rq : ℕ, q.Prime → P.B < q → q ≤ P.Q0 →
    ∀ w ∈ P.latBoxPrim q rq, ∀ w' ∈ P.latBoxPrim q rq,
      (((w'.2 * w.1 - w.2 * w'.1).natAbs / q : ℕ) : ℝ) ≤ L13 P.N 4.01 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_Lambda13_ge 1,
    eventually_const_mul_L13_le (exp 4) (a := 4) (b := 4.01) (by norm_num)]
    with N hΛ hK P hPN hP
  subst hPN
  intro q rq hqp hBq hqQ w hw w' hw'
  have hΛh := abs_le.1 hP.Λ13h_near
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_lt.le
  have hdet := Params.Bq_det_bound (Params.mem_latBoxPrim hw).1 (Params.mem_latBoxPrim hw').1
  have hd' : (32 : ℝ) * |((w'.2 : ℝ) * w.1 - w.2 * w'.1)| ≤ 5 * (P.Efun q : ℝ) ^ 2 := by
    exact_mod_cast hdet
  have hc1 : (((w'.2 * w.1 - w.2 * w'.1).natAbs / q : ℕ) : ℝ) ≤
      ((w'.2 * w.1 - w.2 * w'.1).natAbs : ℝ) / q := Nat.cast_div_le
  rw [cast_natAbs_real] at hc1
  push_cast at hc1
  -- `E² ≤ q e^{4Λ̂}/8 + 2`
  set L := (P.Λ13h : ℝ) with hLdef
  have hE := (Params.expWin_bounds (hP.E_win q hBq hqQ)).2
  have hsq : exp (log (sqrt q / 8) + 2 * L) = sqrt q / 8 * exp (2 * L) := by
    rw [exp_add, exp_log (by positivity)]
  rw [hsq] at hE
  have hsq2 : sqrt (q : ℝ) ^ 2 = q := sq_sqrt hq0.le
  have hE0 : (0 : ℝ) ≤ P.Efun q := by positivity
  have he4 : exp (2 * L) ^ 2 = exp (4 * L) := by rw [← exp_nat_mul]; ring_nf
  have hEsq : ((P.Efun q : ℝ)) ^ 2 ≤ 2 * (q * exp (4 * L) / 16) + 2 := by
    have := pow_le_pow_left₀ hE0 hE 2
    nlinarith [sq_nonneg (sqrt q / 8 * exp (2 * L) * 2 - 1)]
  have hL4 : exp (4 * L) ≤ exp 4 * L13 P.N 4 := by
    unfold L13; rw [← exp_add, exp_le_exp]; linarith
  have hL1 : 1 ≤ L13 P.N 4 := one_le_exp (by linarith)
  have he1 : 1 ≤ exp (4 : ℝ) := one_le_exp (by norm_num)
  -- the quotient
  set X := |((w'.2 : ℝ) * w.1 - w.2 * w'.1)| with hX
  have hX0 : 0 ≤ X := abs_nonneg _
  have hXq : X / q ≤ 5 * (P.Efun q : ℝ) ^ 2 / 32 / q := by
    apply div_le_div_of_nonneg_right _ hq0.le; linarith
  have hEq : 5 * (P.Efun q : ℝ) ^ 2 / 32 / q ≤ exp 4 * L13 P.N 4 := by
    rw [div_div, div_le_iff₀ (mul_pos (by norm_num) hq0)]
    have h1 : (q : ℝ) * exp (4 * L) ≤ q * (exp 4 * L13 P.N 4) :=
      mul_le_mul_of_nonneg_left hL4 hq0.le
    have h2 : (1 : ℝ) ≤ exp 4 * L13 P.N 4 := one_le_mul_of_one_le_of_one_le he1 hL1
    nlinarith [mul_le_mul_of_nonneg_left h2 hq0.le]
  linarith

open Classical in
/-- **L3.6(4) step (upper bound on `f''`), core** (`paper.txt:2217–2241`): `f''` is prime to `q`
(`q ∉ Q_exc`) and divides `(∏_t Δ'_t(a₁)) · |b₂a₁ − a₂b₁|/q`. The prime-power factors of
`∏_t gcd(f'', Δ'_t(a₁))` split into (a) `γ_t(p) ≥ 2` (at most `K₀^r`, by (iii′) and
`A⁰_clean`), (b) `γ_t(p) = 1` at `≥ 2` indices (at most `E_gcd^r`, as `p ∣ R_anc`, by (ii)),
(c) `γ_t(p) = 1` at one index (dividing `f♭`). -/
theorem fpp_core : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ w₁ ∈ P.A0clean g₀ g₁ D, ∀ w₂ ∈ P.A0clean g₀ g₁ D,
      w₁ ≠ w₂ → ∀ f ∈ P.Sbad, f ∣ Params.mAP D w₁ w₂ →
        Params.fpp f ≤ Params.fflat (D.r + 1) f * P.K0 ^ D.r * P.Egcd ^ D.r *
          ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q) := by
  refine ⟨0, fun P _ _ => ?_⟩
  intro g₀ g₁ D hD w₁ hw₁ w₂ hw₂ hne f hf hdvd
  exact fpp_core_aux P g₀ g₁ D hD w₁ hw₁ w₂ hw₂ hne f hf hdvd

open Classical in
/-- **L3.6(4) step (upper bound on `f''`)** from `fpp_core` and `|b₂a₁ − a₂b₁|/q ≤ L_N(1/3,4.01)`. -/
theorem lemma_3_6_4_step_fpp_upper_proof : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ w₁ ∈ P.A0clean g₀ g₁ D, ∀ w₂ ∈ P.A0clean g₀ g₁ D,
      w₁ ≠ w₂ → ∀ f ∈ P.Sbad, f ∣ Params.mAP D w₁ w₂ →
        (Params.fpp f : ℝ) ≤
          Params.fflat (D.r + 1) f * (P.K0 : ℝ) ^ D.r * (P.Egcd : ℝ) ^ D.r * L13 P.N 4.01 := by
  have H := fpp_core.and Params.cross_div_q_le
  refine H.mono fun P hP ⟨hcore, hcross⟩ => ?_
  intro g₀ g₁ D hD w₁ hw₁ w₂ hw₂ hne f hf hdvd
  have h1 := hcore g₀ g₁ D hD w₁ hw₁ w₂ hw₂ hne f hf hdvd
  obtain ⟨hbase, hqp, hBq, hqQ, -⟩ := hD
  have h2 := hcross D.q D.rq hqp hBq hqQ w₁ (Params.A0clean_subset g₀ g₁ D hw₁) w₂
    (Params.A0clean_subset g₀ g₁ D hw₂)
  have h1' : (Params.fpp f : ℝ) ≤ (Params.fflat (D.r + 1) f : ℝ) * (P.K0 : ℝ) ^ D.r *
      (P.Egcd : ℝ) ^ D.r * (((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q : ℕ) : ℝ) := by
    exact_mod_cast h1
  exact h1'.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

open Classical in
/-- **L3.6(4) step (condition (i))** (`paper.txt:2147–2150`): if `a*_t/b*_t ≥ 9`, (i) holds on
all of `B_q`; otherwise failure confines `(a, b)` to a strip of area `≤ 3E_q²/M_wed`, deleting at
most `3rE_q²/(qM_wed) ≤ e^{−44(ln ln N)²}|A₀|` points. -/
theorem lemma_3_6_4_step_i : EvParams fun P => ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
    (((P.latBoxPrim D.q D.rq).filter fun w => ∃ t, ¬ P.CondI D t w).card : ℝ) ≤
      exp (-44 * P.llN ^ 2) * (P.latBoxPrim D.q D.rq).card := by
  have H := Params.latBoxPrim_card_ge_E.and (Params.stepI_num.and lemma_3_6_4_step_A0)
  refine H.mono fun P hP ⟨hE, ⟨hL, hnum⟩, hA0⟩ => ?_
  intro g₀ g₁ D hD
  have hA0' := hA0 g₀ g₁ D hD
  obtain ⟨hbase, hqp, hBq, hqQ, hqexc, hrq, hns, hrJ, -, hast, -⟩ := hD
  have hAE := hE D.q D.rq hqp hBq hqQ hrq hns
  have hq : 0 < D.q := hqp.pos
  have hq' : (0 : ℝ) < D.q := by exact_mod_cast hq
  have hMw := Params.Mwed_ge hP hL
  have hl := hL.loglog
  have hJ := Params.J_le hP hL
  have hr : (D.r : ℝ) ≤ log (log (P.N : ℝ)) := by
    have h1 : 2 * D.r ≤ P.J + 1 := by omega
    have h1' : (2 * D.r : ℝ) ≤ P.J + 1 := by exact_mod_cast h1
    linarith
  have hr0 : (0 : ℝ) ≤ D.r := Nat.cast_nonneg _
  have hx2 : (105 : ℝ) ^ 2 ≤ log (log (P.N : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hl 2
  have hMp : (0 : ℝ) < P.Mwed := lt_of_lt_of_le (by positivity) hMw
  have hM72 : 72 ≤ P.Mwed := by
    have h1 := add_one_le_exp ((89 / 2) * log (log (P.N : ℝ)) ^ 2)
    have : (72 : ℝ) ≤ P.Mwed := by nlinarith
    exact_mod_cast this
  have hu : (0 : ℝ) < exp (44 * log (log (P.N : ℝ)) ^ 2) := exp_pos _
  have h8 := eight_thousand_le_exp hl
  have hMu : 2000 * (D.r : ℝ) * exp (44 * log (log (P.N : ℝ)) ^ 2) ≤ P.Mwed := by
    have hexp : exp ((1 / 2) * log (log (P.N : ℝ)) ^ 2) * exp (44 * log (log (P.N : ℝ)) ^ 2) =
        exp ((89 / 2) * log (log (P.N : ℝ)) ^ 2) := by
      rw [← exp_add]; congr 1; ring
    calc 2000 * (D.r : ℝ) * exp (44 * log (log (P.N : ℝ)) ^ 2)
        ≤ 2000 * log (log (P.N : ℝ)) * exp (44 * log (log (P.N : ℝ)) ^ 2) := by gcongr
      _ = (8000 * log (log (P.N : ℝ))) * exp (44 * log (log (P.N : ℝ)) ^ 2) / 4 := by ring
      _ ≤ exp ((1 / 2) * log (log (P.N : ℝ)) ^ 2) * exp (44 * log (log (P.N : ℝ)) ^ 2) / 4 := by
        gcongr
      _ = exp ((89 / 2) * log (log (P.N : ℝ)) ^ 2) / 4 := by rw [hexp]
      _ ≤ P.Mwed := hMw
  have hA2 : 2 * (D.r : ℝ) * exp (44 * log (log (P.N : ℝ)) ^ 2) ≤
      ((P.latBoxPrim D.q D.rq).card : ℝ) :=
    calc 2 * (D.r : ℝ) * exp (44 * log (log (P.N : ℝ)) ^ 2)
        ≤ 2 * log (log (P.N : ℝ)) * exp (44 * log (log (P.N : ℝ)) ^ 2) := by gcongr
      _ ≤ L13 P.N 3.99 := hnum
      _ ≤ _ := hA0'
  have hE2 : (P.Efun D.q : ℝ) ^ 2 ≤ 110 * ((P.latBoxPrim D.q D.rq).card : ℝ) * D.q := by
    rw [div_le_iff₀ (mul_pos (by norm_num) hq')] at hAE
    nlinarith
  have hcnt : ((((P.latBoxPrim D.q D.rq).filter fun w => ∃ t, ¬ P.CondI D t w).card : ℕ) : ℝ) ≤
      D.r * (1 + 9 * (P.Efun D.q : ℝ) ^ 2 / (D.q * P.Mwed)) :=
    card_filter_exists_le (P.latBoxPrim D.q D.rq) D.r (fun t w => ¬ P.CondI D t w) _
      fun t => Params.condI_fail_card t hq hM72 (hast t).1 (hast t).2.2.1
  have hexpn : exp (-44 * P.llN ^ 2) = (exp (44 * log (log (P.N : ℝ)) ^ 2))⁻¹ := by
    rw [← exp_neg]; unfold Params.llN; congr 1; ring
  rw [hexpn]
  exact hcnt.trans (stepI_real hq' hMp hu hr0 hE2 hA2 hMu)

open Classical in
/-- **L3.6(4) step (condition (iii′))** (`paper.txt:2157–2165`): a failing product has a
powerful prefix `s ∈ (K₀, K₀H₀]` dividing `Δ'_t(a)`; counting powerful integers and (3.2) give
at most `r(120E_q²/(qK₀^{1/2}) + 3(K₀H₀)^{1/2}) ≤ e^{−78(ln ln N)²}|A₀|` points. -/
theorem lemma_3_6_4_step_iii : EvParams fun P => ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
    (((P.latBoxPrim D.q D.rq).filter fun w => ∃ t, ¬ P.CondIII D t w).card : ℝ) ≤
      exp (-78 * P.llN ^ 2) * (P.latBoxPrim D.q D.rq).card :=
  lemma_3_6_4_step_iii_proof

open Classical in
/-- **L3.6(4) step (condition (ii))** (`paper.txt:2166–2195`): for `Y ∈ {y*_t, R_anc}`, large
prime factors and high prime powers delete `≤ e^{−150(ln ln N)²}|A₀|` points each; on the
remaining points obeying (iii′), the `m`-th moment of `S(a) = ∑_{p ∈ P_Y, p ∣ Δ_t(a)} ln p` and
Markov's inequality delete `≤ e^{−39(ln ln N)²}|A₀|` more. Summed over the `2r` choices of
`(t, Y)`. -/
theorem lemma_3_6_4_step_ii : EvParams fun P => ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
    (((P.latBoxPrim D.q D.rq).filter fun w =>
        (∀ t, P.CondIII D t w) ∧ ∃ t, ¬ P.CondII D t w).card : ℝ) ≤
      exp (-38 * P.llN ^ 2) * (P.latBoxPrim D.q D.rq).card :=
  lemma_3_6_4_step_ii_proof

/-- **L3.6(4) step (`A_alg \ A⁰_clean`)** (`paper.txt:2152–2156`): each prime `p` dividing some
`f ∈ S_bad` has `p ≠ q` and `p^{e_{H₀}(p)+1} > H₀ > E_q²/q`, so by (3.2) it deletes at most one
point per `(t, p)`: at most `r (log₂ N) |S_bad| ≤ L_N(1/3,1.50)` points (L3.6(1)). -/
theorem lemma_3_6_4_step_clean (hC : ClassicalInputs) : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
      ((P.Aalg g₀ g₁ D \ P.A0clean g₀ g₁ D).card : ℝ) ≤ L13 P.N 1.50 := by
  classical
  have hl2 : (1 / 2 : ℝ) < log 2 := by have := log_two_gt_d9; linarith
  obtain ⟨N₁, h1⟩ := lemma_3_6_1 hC.largeSieve hC.pnt
  obtain ⟨N₂, h2⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N ∧
      (5 / log 2) * (log (P.N : ℝ) + 1) ^ 3 * L13 P.N 1.48 ≤ L13 P.N 1.50) (by
    filter_upwards [eventually_LargeN,
      eventually_polylog_mul_L13_le (5 / log 2) 3 (a := 1.48) (b := 1.50) (by norm_num)]
      with N hL hK P hPN _
    subst hPN; exact ⟨hL, hK⟩)
  refine ⟨max N₁ N₂, fun P hP hN g₀ g₁ D hD => ?_⟩
  obtain ⟨hL, hK⟩ := h2 P hP (le_trans (le_max_right _ _) hN)
  have hD' := hD
  obtain ⟨hbase, hqp, hBq, hqQ, hqexc, -, -, hrJ, -, hast, -⟩ := hD
  obtain ⟨hSbad, -, -⟩ := h1 P hP (le_trans (le_max_left _ _) hN) hbase.1
  have hΛh := abs_le.1 hP.Λ13h_near
  have hlam := hL.lam
  have hL1 : (1 : ℝ) ≤ P.Λ13h := by linarith
  -- `q` divides no element of `S_bad`
  have hqf : ∀ f ∈ P.Sbad, ¬ D.q ∣ f := by
    intro f hf hqf; apply hqexc
    simp only [Params.Qexc, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hBq, hqQ⟩, hqp, Or.inr ⟨f, hf, hqf⟩⟩
  -- `H₀ ≥ e^{4Λ̂}`
  have hH0 : exp (4 * (P.Λ13h : ℝ)) ≤ P.H0 := by
    have := (Params.expWin_bounds hP.H0_win).1
    have h1 : exp (21 / 5 * (P.Λ13h : ℝ)) = exp (4 * (P.Λ13h : ℝ)) * exp (1 / 5 * (P.Λ13h : ℝ)) := by
      rw [← exp_add]; ring_nf
    have h2 : 4 ≤ exp (1 / 5 * (P.Λ13h : ℝ)) := by
      have : (3 : ℝ) ≤ 1 / 5 * (P.Λ13h : ℝ) := by linarith
      linarith [add_one_le_exp (1 / 5 * (P.Λ13h : ℝ))]
    have h3 : 1 ≤ exp (4 * (P.Λ13h : ℝ)) := one_le_exp (by linarith)
    nlinarith
  set bad := P.Aalg g₀ g₁ D \ P.A0clean g₀ g₁ D
  set T : Finset (ℕ × ℕ × ℕ) := Finset.range D.r ×ˢ
    (P.Sbad.biUnion fun f => f.primeFactors.image fun p => (f, p))
  have hpick : ∀ w ∈ bad, ∃ x ∈ T, ∃ t : Fin D.r, (t : ℕ) = x.1 ∧ ∃ e : ℕ, x.2.2.Prime ∧
      P.H0 < x.2.2 ^ e ∧ x.2.2 ^ e ∣ x.2.1 ∧ x.2.2 ^ e ∣ D.Δ' t w := by
    intro w hw
    obtain ⟨hwa, hwc⟩ := Finset.mem_sdiff.1 hw
    simp only [Params.A0clean, Finset.mem_filter, not_and, not_forall, not_not] at hwc
    obtain ⟨t, f, hf, p, e, hp, hH, hpf, hpd⟩ := hwc hwa
    have hf0 : f ≠ 0 := by rintro rfl; exact hqf 0 hf (dvd_zero _)
    refine ⟨(t, f, p), ?_, t, rfl, e, hp, hH, hpf, hpd⟩
    simp only [T, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_image]
    have he : e ≠ 0 := by
      rintro rfl; rw [pow_zero] at hH
      have : (P.H0 : ℝ) < 1 := by exact_mod_cast hH
      linarith [one_le_exp (show (0 : ℝ) ≤ 4 * P.Λ13h by linarith)]
    exact ⟨t.2, f, hf, p, Nat.mem_primeFactors.2 ⟨hp, (dvd_pow_self p he).trans hpf, hf0⟩, rfl⟩
  choose! φ hφT hφ using hpick
  have hinj : Set.InjOn φ (bad : Set (ℤ × ℤ)) := by
    intro w hw w' hw' heq
    obtain ⟨t, ht, e, hp, hH, hpf, hpd⟩ := hφ w hw
    obtain ⟨t', ht', e', -, hH', hpf', hpd'⟩ := hφ w' hw'
    rw [heq] at hp hH hpf hpd ht
    have htt : t = t' := Fin.ext (ht.trans ht'.symm)
    subst htt
    set p := (φ w').2.2
    -- the common modulus `m = p^{min(e,e')}`
    obtain ⟨k, hmH, hm, hm', hk⟩ : ∃ k : ℕ, P.H0 < p ^ k ∧ p ^ k ∣ D.Δ' t w ∧
        p ^ k ∣ D.Δ' t w' ∧ p ^ k ∣ (φ w').2.1 := by
      rcases le_total e e' with h | h
      · exact ⟨e, hH, hpd, (pow_dvd_pow p h).trans hpd', hpf⟩
      · exact ⟨e', hH', (pow_dvd_pow p h).trans hpd, hpd', hpf'⟩
    set m := p ^ k
    have hk0 : k ≠ 0 := by
      rintro rfl
      have : (P.H0 : ℝ) < 1 := by simp only [m, pow_zero] at hmH; exact_mod_cast hmH
      linarith [one_le_exp (show (0 : ℝ) ≤ 4 * P.Λ13h by linarith)]
    have hfS : (φ w').2.1 ∈ P.Sbad := by
      have := hφT w' hw'
      simp only [T, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
        Finset.mem_image] at this
      obtain ⟨-, f, hf, p', -, hpe⟩ := this
      rw [← hpe]; exact hf
    have hmq : Nat.Coprime m D.q := by
      refine Nat.Coprime.pow_left k ((Nat.coprime_primes hp hqp).2 fun hpq => ?_)
      exact hqf _ hfS (hpq ▸ (dvd_pow_self p hk0).trans hk)
    have hΔ : ∀ v, m ∣ D.Δ' t v → (m : ℤ) ∣ (D.astar t).2 * v.1 - (D.astar t).1 * v.2 := by
      intro v hv
      apply Int.natCast_dvd.2
      exact hv.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ _))
    have huv : IsCoprime (D.astar t).2 (D.astar t).1 :=
      (Int.isCoprime_iff_gcd_eq_one.2 (hast t).2.2.2.2.1).symm
    have hwB := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hw).1).1
    have hwB' := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hw').1).1
    exact Params.latBoxPrim_eq_of_dvd' hwB hwB' hmq huv (hΔ w hm) (hΔ w' hm')
      (Params.five_Efun_sq_lt hP hL1 hqp hBq hqQ (le_trans hH0 (by exact_mod_cast hmH.le)))
  -- counting
  have hcard : bad.card ≤ T.card :=
    Finset.card_le_card_of_injOn φ (fun w hw => hφT w hw) hinj
  have hT : (T.card : ℝ) ≤ D.r * (P.Sbad.card * (5 * (log P.N + 1) ^ 2 / log 2)) := by
    have h1 : T.card ≤ D.r * ∑ f ∈ P.Sbad, f.primeFactors.card := by
      rw [Finset.card_product, Finset.card_range]
      refine Nat.mul_le_mul_left _ (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun f _ => Finset.card_image_le))
    have h2 : (∑ f ∈ P.Sbad, (f.primeFactors.card : ℝ)) ≤
        P.Sbad.card * (5 * (log P.N + 1) ^ 2 / log 2) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun f hf => Params.omega_Sbad_le hP hL f hf
    have h1' : (T.card : ℝ) ≤ D.r * ∑ f ∈ P.Sbad, (f.primeFactors.card : ℝ) := by
      exact_mod_cast h1
    exact h1'.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hJ := Params.J_le hP hL
  have hr : (D.r : ℝ) ≤ log P.N + 1 := by
    have h1 : 2 * D.r ≤ P.J + 1 := by omega
    have h1' : (2 * D.r : ℝ) ≤ P.J + 1 := by exact_mod_cast h1
    have h2 : log (log (P.N : ℝ)) ≤ log P.N - 1 := log_le_sub_one_of_pos (by linarith [hL.logN])
    linarith
  have hb : (bad.card : ℝ) ≤ T.card := by exact_mod_cast hcard
  have hS0 : (0 : ℝ) ≤ P.Sbad.card := by positivity
  have hl0 : (0 : ℝ) ≤ log P.N + 1 := by linarith [hL.logN]
  have hq : (0 : ℝ) ≤ 5 * (log P.N + 1) ^ 2 / log 2 := by positivity
  calc (bad.card : ℝ) ≤ D.r * (P.Sbad.card * (5 * (log P.N + 1) ^ 2 / log 2)) := hb.trans hT
    _ ≤ (log P.N + 1) * (L13 P.N 1.48 * (5 * (log P.N + 1) ^ 2 / log 2)) := by
        gcongr
    _ = (5 / log 2) * (log (P.N : ℝ) + 1) ^ 3 * L13 P.N 1.48 := by ring
    _ ≤ L13 P.N 1.50 := hK


open Classical in
/-- **L3.6(4) step (`f♭ > H₀`)** (`paper.txt:2209–2216`): with `V = {a*_0, …, a*_{r−1}, a₂}`,
pigeonhole puts each `p^{⌈α/V⌉}` on some `|b_v a₁ − a_v b₁|`. Either some `p^β ∥ f♭` exceeds
`H₀ > E_q²/q` (at most `V` points by (3.2)), or a prefix `f♭₀ ∈ (H₀, H₀²]` with
`V^{ω(f♭₀)} = L_N(1/3, o(1))` maps `{p ∣ f♭₀} → V`, each a congruence modulo `f♭₀` hitting at
most one point. Summing over `|S_bad| ≤ L_N(1/3,1.48)`. -/
theorem lemma_3_6_4_step_flat_large (hC : ClassicalInputs) : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ w₂ ∈ P.A0clean g₀ g₁ D,
      ((((P.A0clean g₀ g₁ D).erase w₂).filter fun w₁ =>
          ∃ f ∈ P.Sbad, f ∣ Params.mAP D w₁ w₂ ∧ P.H0 < Params.fflat (D.r + 1) f).card : ℝ) ≤
        L13 P.N 1.50 :=
  lemma_3_6_4_step_flat_large_proof hC

/-- **L3.6(4) step (lower bound on `f''`)** (`paper.txt:2204–2206`): `f ∈ F_bad(y, u₀)` has
`f > y^{3/5} ≥ (B^{0.99})^{3/5}`, so `f'' ≥ f/3 ≥ L_N(1/3,10.6)`. -/
theorem lemma_3_6_4_step_fpp_lower : EvParams fun P =>
    ∀ f ∈ P.Sbad, L13 P.N 10.6 ≤ Params.fpp f := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_Lambda13_ge 1000,
    eventually_const_mul_L13_le 4 (a := 10.6) (b := 10.62) (by norm_num),
    eventually_const_mul_L13_le 2 (a := 17.9) (b := 17.95) (by norm_num),
    eventually_const_mul_L13_le (2 * exp 18) (a := 17.95) (b := 18) (by norm_num)]
    with N hΛ h3 h2 h18 P hPN hP f hf
  subst hPN
  simp only [Params.Sbad, Finset.mem_biUnion, Finset.mem_filter, Fbad, Finset.mem_Ioc] at hf
  obtain ⟨k, -, ℓ, -, u₀, ⟨-, hadm⟩, ⟨hlo, -⟩, -⟩ := hf
  set y := P.ygrid k ℓ
  have hBy : (P.B : ℝ) ^ (0.99 : ℝ) ≤ y := hadm.1
  set Λ := Lambda13 (P.N : ℝ) with hΛdef
  have hΛh := abs_le.1 hP.Λ13h_near
  obtain ⟨hB1, -⟩ := Params.expWin_bounds hP.B_win
  have hL : ∀ c, L13 P.N c = exp (c * Λ) := fun c => rfl
  have hB : L13 P.N 17.9 ≤ P.B := by
    have e1 : exp 18 * (exp (18 * (P.Λ13h : ℝ))) ≥ L13 P.N 18 := by
      rw [hL, ← exp_add, ge_iff_le, exp_le_exp]; linarith
    have e2 : 1 ≤ L13 P.N 17.9 := one_le_exp (by positivity)
    have he : 0 < exp (18 : ℝ) := exp_pos _
    have e3 : 2 * L13 P.N 17.95 ≤ exp (18 * (P.Λ13h : ℝ)) := by
      have := h18.trans e1.le
      rw [mul_comm 2 (exp 18), mul_assoc] at this
      exact le_of_mul_le_mul_left this he
    linarith
  have hL0 : 0 ≤ L13 P.N 17.9 := (exp_pos _).le
  have hy : L13 P.N 10.62 ≤ (y : ℝ) ^ ((3 : ℝ) / 5) := by
    have h1 : L13 P.N 17.9 ^ (0.99 : ℝ) ≤ y :=
      (rpow_le_rpow hL0 hB (by norm_num)).trans hBy
    have h2' : (L13 P.N 17.9 ^ (0.99 : ℝ)) ^ ((3 : ℝ) / 5) ≤ (y : ℝ) ^ ((3 : ℝ) / 5) :=
      rpow_le_rpow (by positivity) h1 (by norm_num)
    refine le_trans ?_ h2'
    rw [hL, hL, ← exp_mul, ← exp_mul, exp_le_exp]
    nlinarith
  have hf1 : (y : ℝ) ^ ((3 : ℝ) / 5) < f := by
    have := Nat.lt_floor_add_one ((y : ℝ) ^ ((3 : ℝ) / 5))
    have h' : ((⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊ + 1 : ℕ) : ℝ) ≤ f := by exact_mod_cast hlo
    push_cast at h'; linarith
  have hfpp : (f : ℝ) ≤ 3 * Params.fpp f + 2 := by
    have hg : Nat.gcd f 3 ≤ 3 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right _ _)
    have h1 : f / 3 ≤ Params.fpp f := by
      unfold Params.fpp
      rcases Nat.eq_zero_or_pos (Nat.gcd f 3) with h0 | h0
      · rw [Nat.gcd_eq_zero_iff] at h0; omega
      exact Nat.div_le_div_left hg h0
    have h2 : f ≤ 3 * (f / 3) + 2 := by omega
    have : f ≤ 3 * Params.fpp f + 2 := by omega
    exact_mod_cast this
  have hL2 : 2 ≤ L13 P.N 10.6 := by
    rw [hL]; linarith [add_one_le_exp (10.6 * Λ)]
  linarith


/-- **L3.6(4) step (upper bound on `f''`)** (`paper.txt:2217–2241`): `f''` is prime to `q`
(`q ∉ Q_exc`) and divides `(∏_t Δ'_t(a₁)) · |b₂a₁ − a₂b₁|/q`. The prime-power factors of
`∏_t gcd(f'', Δ'_t(a₁))` split into (a) `γ_t(p) ≥ 2` (at most `K₀^r`, by (iii′) and
`A⁰_clean`), (b) `γ_t(p) = 1` at `≥ 2` indices (at most `E_gcd^r`, as `p ∣ R_anc`, by (ii)),
(c) `γ_t(p) = 1` at one index (dividing `f♭`); and `|b₂a₁ − a₂b₁|/q ≤ L_N(1/3,4.01)`. -/
theorem lemma_3_6_4_step_fpp_upper : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ w₁ ∈ P.A0clean g₀ g₁ D, ∀ w₂ ∈ P.A0clean g₀ g₁ D,
      w₁ ≠ w₂ → ∀ f ∈ P.Sbad, f ∣ Params.mAP D w₁ w₂ →
        (Params.fpp f : ℝ) ≤
          Params.fflat (D.r + 1) f * (P.K0 : ℝ) ^ D.r * (P.Egcd : ℝ) ^ D.r * L13 P.N 4.01 :=
  lemma_3_6_4_step_fpp_upper_proof

/-- Part of the L3.6(4) numerics: `H₀ K₀^r E_gcd^r L_N(1/3, 4.01) < L_N(1/3, 10.6)`. -/
theorem lemma_3_6_4_numeric_prod {P : Params} (hP : P.Spec) (hL : LargeN P.N)
    (hcube : 165 * (log (log (P.N : ℝ)) + 2) ^ 3 * ((log (P.N : ℝ) + 1) ^ ((1 : ℝ) / 4) + 1)
      ≤ Lambda13 P.N)
    (hK : 6 * exp 6.2 * L13 P.N 9.21 ≤ L13 P.N 10.6) :
    ∀ r ≤ (P.J + 1) / 2,
      (P.H0 : ℝ) * (P.K0 : ℝ) ^ r * (P.Egcd : ℝ) ^ r * L13 P.N 4.01 < L13 P.N 10.6 := by
  intro r hr
  have hJ := Params.J_le hP hL
  have hΛh := abs_le.1 hP.Λ13h_near
  have hL2 := abs_le.1 hP.L2h_near
  have hL1 := abs_le.1 hP.L1h_near
  have hLq := abs_le.1 hP.L1qh_err
  have hlogN := hL.logN
  have hloglog := hL.loglog
  have hlam := hL.lam
  have hη : (2 : ℝ)⁻¹ ^ 20 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hH := (Params.expWin_bounds hP.H0_win).2
  have hK0 := (Params.expWin_bounds hP.K0_win).2
  have hEg := (Params.expWin_bounds hP.Egcd_win).2
  set x := log (log (P.N : ℝ)) with hx
  set Λ := Lambda13 (P.N : ℝ) with hΛdef
  set E := (log (P.N : ℝ) + 1) ^ ((1 : ℝ) / 4) with hEdef
  have hx0 : 0 ≤ x := by linarith
  have hE0 : 0 ≤ E := by positivity
  have hr' : (r : ℝ) ≤ x + 2 := by
    have : 2 * r ≤ P.J + 1 := by omega
    have : (2 * r : ℝ) ≤ P.J + 1 := by exact_mod_cast this
    linarith
  have hL1h0 : (0 : ℝ) ≤ P.L1h := by linarith
  have hq : (P.L1h : ℝ) ^ ((1 : ℝ) / 4) ≤ E :=
    rpow_le_rpow hL1h0 (by linarith) (by norm_num)
  have hq0 : (1 : ℝ) ≤ (P.L1h : ℝ) ^ ((1 : ℝ) / 4) := one_le_rpow (by linarith) (by norm_num)
  have hH' : (P.H0 : ℝ) ≤ exp (21 / 5 * Λ + 6.2) := by
    refine hH.trans ((two_exp_add_one_le ?_).trans (exp_le_exp.2 ?_))
    · linarith
    · linarith
  have hK0' : (P.K0 : ℝ) ≤ exp (160 * (x + 1) ^ 2 + 2) := by
    refine hK0.trans ((two_exp_add_one_le (by positivity)).trans (exp_le_exp.2 ?_))
    have : (P.L2h : ℝ) ^ 2 ≤ (x + 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  have hEg' : (P.Egcd : ℝ) ≤ exp (E + 3) := by
    refine hEg.trans ((two_exp_add_one_le ?_).trans (exp_le_exp.2 ?_))
    · linarith
    · linarith
  have hb : 160 * (x + 1) ^ 2 + E + 5 ≤ 165 * (x + 2) ^ 2 * (E + 1) := by
    nlinarith [mul_nonneg (sq_nonneg (x + 2)) hE0]
  have hb0 : 0 ≤ 160 * (x + 1) ^ 2 + E + 5 := by positivity
  have hexp : (r : ℝ) * (160 * (x + 1) ^ 2 + E + 5) ≤ Λ :=
    calc (r : ℝ) * (160 * (x + 1) ^ 2 + E + 5)
        ≤ (x + 2) * (165 * (x + 2) ^ 2 * (E + 1)) := mul_le_mul hr' hb hb0 (by linarith)
      _ = 165 * (x + 2) ^ 3 * (E + 1) := by ring
      _ ≤ Λ := hcube
  have hprod : (P.K0 : ℝ) ^ r * (P.Egcd : ℝ) ^ r ≤ exp Λ := by
    rw [← mul_pow]
    calc ((P.K0 : ℝ) * P.Egcd) ^ r ≤ (exp (160 * (x + 1) ^ 2 + 2) * exp (E + 3)) ^ r :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul hK0' hEg' (by positivity)
            (by positivity)) r
      _ = exp (r * (160 * (x + 1) ^ 2 + E + 5)) := by
          rw [← exp_add, ← exp_nat_mul]; ring_nf
      _ ≤ exp Λ := exp_le_exp.2 hexp
  have hpos : 0 < exp (6.2 : ℝ) * L13 P.N 9.21 := by unfold L13; positivity
  have hL401 : 0 ≤ L13 P.N 4.01 := by unfold L13; positivity
  have hmain : (P.H0 : ℝ) * ((P.K0 : ℝ) ^ r * (P.Egcd : ℝ) ^ r) * L13 P.N 4.01 ≤
      exp (21 / 5 * Λ + 6.2) * exp Λ * L13 P.N 4.01 := by
    apply mul_le_mul_of_nonneg_right _ hL401
    exact mul_le_mul hH' hprod (by positivity) (by positivity)
  have heq : exp (21 / 5 * Λ + 6.2) * exp Λ * L13 P.N 4.01 = exp (6.2 : ℝ) * L13 P.N 9.21 := by
    unfold L13; rw [← exp_add, ← exp_add, ← exp_add, hΛdef]; ring_nf
  rw [show (P.H0 : ℝ) * (P.K0 : ℝ) ^ r * (P.Egcd : ℝ) ^ r * L13 P.N 4.01 =
    (P.H0 : ℝ) * ((P.K0 : ℝ) ^ r * (P.Egcd : ℝ) ^ r) * L13 P.N 4.01 by ring]
  linarith

/-- **L3.6(4) step (numerics)**. -/
theorem lemma_3_6_4_step_numeric : EvParams fun P =>
    (∀ r ≤ (P.J + 1) / 2,
      (P.H0 : ℝ) * (P.K0 : ℝ) ^ r * (P.Egcd : ℝ) ^ r * L13 P.N 4.01 < L13 P.N 10.6) ∧
    log P.N / log 2 + L13 P.N 1.50 ≤ exp (-36 * P.llN ^ 2) * L13 P.N 3.99 ∧
    exp (-44 * P.llN ^ 2) + exp (-78 * P.llN ^ 2) + exp (-38 * P.llN ^ 2) +
      exp (-36 * P.llN ^ 2) ≤ exp (-35 * P.llN ^ 2) ∧
    4 * L13 P.N 1.50 ≤ (exp (-34 * P.llN ^ 2) - exp (-35 * P.llN ^ 2)) * L13 P.N 3.99 ∧
    exp (-35 * P.llN ^ 2) ≤ 1 / 2 ∧ L13 P.N (-0.14) ≤ 1 / 2 ∧
    1 + 8 * L13 P.N 1.50 < L13 P.N 3.99 / 4 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, eventually_loglog_cube_mul_log_quarter_le 165 (by norm_num),
    eventually_const_mul_L13_le (6 * exp 6.2) (a := 9.21) (b := 10.6) (by norm_num),
    eventually_L13_le_exp_loglog_mul 36 (a := 3.5) (b := 3.99) (by norm_num),
    eventually_L13_le_exp_loglog_mul 34 (a := 3.5) (b := 3.99) (by norm_num),
    polylog_le_L13 (1 / log 2) 1 (δ := 1.50) (by norm_num),
    eventually_const_mul_L13_le 8 (a := 1.50) (b := 3.5) (by norm_num),
    eventually_const_mul_L13_le 40 (a := 1.50) (b := 3.99) (by norm_num),
    eventually_const_mul_exp_loglog_le 4 (a := 36) (b := 35) (by norm_num),
    eventually_const_mul_exp_loglog_le 2 (a := 35) (b := 34) (by norm_num),
    eventually_exp_loglog_le (a := 35) (η := 1 / 2) (by norm_num) (by norm_num),
    eventually_polylog_L13_le 1 0 (ε := 0.14) (η := 1 / 2) (by norm_num) (by norm_num)]
    with N hL hcube hK h36 h34 hlog h8 h40 h4e h2e h5 h6 P hPN hP
  subst hPN
  have hLam0 : 0 ≤ Lambda13 (P.N : ℝ) := by linarith [hL.lam]
  have hloglog := hL.loglog
  set x := log (log (P.N : ℝ)) with hx
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hL15 : 1 ≤ L13 P.N 1.50 := one_le_exp (mul_nonneg (by norm_num) hLam0)
  unfold Params.llN
  refine ⟨?_, ?_, ?_, ?_, h5, by simpa using h6, ?_⟩
  · exact lemma_3_6_4_numeric_prod hP hL hcube hK
  · have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
    have : log (P.N : ℝ) / log 2 ≤ L13 P.N 1.50 := by
      refine le_trans ?_ (hlog : _ ≤ L13 P.N 1.50)
      rw [div_eq_mul_inv, mul_comm, one_div]
      exact mul_le_mul_of_nonneg_left (by simp) (by positivity)
    linarith
  · have e1 : exp (-44 * x ^ 2) ≤ exp (-36 * x ^ 2) := exp_le_exp.2 (by nlinarith)
    have e2 : exp (-78 * x ^ 2) ≤ exp (-36 * x ^ 2) := exp_le_exp.2 (by nlinarith)
    have e3 : exp (-38 * x ^ 2) ≤ exp (-36 * x ^ 2) := exp_le_exp.2 (by nlinarith)
    linarith
  · have h0 : 0 ≤ L13 P.N 3.99 := (exp_pos _).le
    have : exp (-34 * x ^ 2) * L13 P.N 3.99 ≤
        2 * ((exp (-34 * x ^ 2) - exp (-35 * x ^ 2)) * L13 P.N 3.99) := by
      nlinarith [mul_le_mul_of_nonneg_right h2e h0]
    linarith
  · linarith

/-! ### Assembly -/

open Classical in
/-- **L3.6(4) pruning to `A⁰_clean`** (`paper.txt:2140–2196`): summing the five deletions,
`|A₀ \ A⁰_clean| ≤ e^{−35(ln ln N)²}|A₀|`. -/
theorem lemma_3_6_4_A0clean (hC : ClassicalInputs) : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
      L13 P.N 3.99 ≤ (P.latBoxPrim D.q D.rq).card ∧
      (1 - exp (-35 * P.llN ^ 2)) * (P.latBoxPrim D.q D.rq).card ≤ (P.A0clean g₀ g₁ D).card := by
  have H := ((lemma_3_6_4_step_A0.and lemma_3_6_4_step_N).and
    (lemma_3_6_4_step_i.and lemma_3_6_4_step_iii)).and
    ((lemma_3_6_4_step_ii.and (lemma_3_6_4_step_clean hC)).and lemma_3_6_4_step_numeric)
  refine H.mono fun P _ ⟨⟨⟨hA0, hN⟩, hi, hiii⟩, ⟨hii, hcl⟩, _, n2, n3, _⟩ => ?_
  intro g₀ g₁ D hD
  set A0 := P.latBoxPrim D.q D.rq with hA0def
  set C := P.A0clean g₀ g₁ D with hC
  have hx := hA0 g₀ g₁ D hD
  refine ⟨hx, ?_⟩
  set FN := A0.filter fun w => ¬ P.CondN g₀ g₁ w
  set FI := A0.filter fun w => ∃ t, ¬ P.CondI D t w
  set FIII := A0.filter fun w => ∃ t, ¬ P.CondIII D t w
  set FII := A0.filter fun w => (∀ t, P.CondIII D t w) ∧ ∃ t, ¬ P.CondII D t w
  have hsub : A0 \ C ⊆ ((FN ∪ FI) ∪ FIII) ∪ (FII ∪ (P.Aalg g₀ g₁ D \ C)) := by
    intro w hw
    obtain ⟨hwA, hwC⟩ := Finset.mem_sdiff.1 hw
    simp only [FN, FI, FIII, FII, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    by_cases hal : w ∈ P.Aalg g₀ g₁ D
    · exact Or.inr (Or.inr ⟨hal, hwC⟩)
    rw [Params.mem_Aalg] at hal
    by_cases hn : P.CondN g₀ g₁ w
    swap; · exact Or.inl (Or.inl (Or.inl ⟨hwA, hn⟩))
    by_cases hI : ∃ t, ¬ P.CondI D t w
    · exact Or.inl (Or.inl (Or.inr ⟨hwA, hI⟩))
    by_cases hIII : ∃ t, ¬ P.CondIII D t w
    · exact Or.inl (Or.inr ⟨hwA, hIII⟩)
    push Not at hI hIII
    refine Or.inr (Or.inl ⟨hwA, hIII, ?_⟩)
    by_contra hII
    push Not at hII
    exact hal ⟨hwA, hn, fun t => ⟨hI t, hII t, hIII t⟩⟩
  have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)) (Finset.card_union_le _ _)))
  have hsd := Finset.card_sdiff_add_card_eq_card (Params.A0clean_subset (P := P) g₀ g₁ D)
  have hcardR : (A0.card : ℝ) - C.card ≤ FN.card + FI.card + FIII.card +
      (FII.card + (P.Aalg g₀ g₁ D \ C).card) := by
    have : (A0 \ C).card + C.card = A0.card := hsd
    have h' : ((A0 \ C).card : ℝ) + C.card = A0.card := by exact_mod_cast this
    have h'' : ((A0 \ C).card : ℝ) ≤ FN.card + FI.card + FIII.card +
        (FII.card + (P.Aalg g₀ g₁ D \ C).card) := by exact_mod_cast hcard
    linarith
  have h1 := hN g₀ g₁ D hD
  have h2 := hi g₀ g₁ D hD
  have h3 := hiii g₀ g₁ D hD
  have h4 := hii g₀ g₁ D hD
  have h5 := hcl g₀ g₁ D hD
  have hx0 : (0 : ℝ) ≤ A0.card := Nat.cast_nonneg _
  have h6 : exp (-36 * P.llN ^ 2) * L13 P.N 3.99 ≤ exp (-36 * P.llN ^ 2) * A0.card :=
    mul_le_mul_of_nonneg_left hx (exp_pos _).le
  have h7 := mul_le_mul_of_nonneg_right n3 hx0
  linarith

/-- Pure real core of the wedge count. -/
theorem wedge_real {T L15 L' A C L399 : ℝ} (hL15 : 0 < L15) (hT0 : 0 ≤ T)
    (hTL : T * L15 ≤ 110 * A) (hA : L399 ≤ A) (h1 : 8 ≤ L' * L399) (h2 : 3200 ≤ L' * L15)
    (hL' : 0 < L') (hC : A / 2 ≤ C) (hA0 : 0 ≤ A) : 1 + 32 / 9 * T ≤ 1 / 2 * L' * C := by
  have hone : 1 ≤ L' * A / 8 := by
    have := mul_le_mul_of_nonneg_left hA hL'.le
    linarith
  have hTT : 32 / 9 * T ≤ L' * A / 8 := by
    refine le_of_mul_le_mul_right ?_ hL15
    nlinarith [mul_le_mul_of_nonneg_left h2 hA0]
  nlinarith [mul_le_mul_of_nonneg_left hC hL'.le]

theorem Params.stepW_num : EvParams fun P => exp (-35 * P.llN ^ 2) ≤ 1 / 2 ∧
    8 ≤ L13 P.N (-0.14) * L13 P.N 3.99 ∧ 3200 ≤ L13 P.N (-0.14) * L13 P.N (3 / 20) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_exp_loglog_le (a := 35) (η := 1 / 2) (by norm_num) (by norm_num),
    eventually_const_le_L13 8 (δ := -0.14 + 3.99) (by norm_num),
    eventually_const_le_L13 3200 (δ := -0.14 + 3 / 20) (by norm_num)]
    with N h1 h2 h3 P hPN hP
  subst hPN
  refine ⟨?_, ?_, ?_⟩
  · unfold Params.llN; exact h1
  · rw [L13_mul]; exact h2
  · rw [L13_mul]; exact h3

open Classical in
/-- **L3.6(4) step (wedge)** (`paper.txt:2199–2202`): `|b₂a₁ − a₂b₁| < E_q²/M_pair` confines
`(a₁, b₁) ∈ B_q` to a strip `|a₁ − (a₂/b₂)b₁| < 8E_q/M_pair`, hitting at most
`9E_q²/(qM_pair) ≤ ½L_N(1/3,−0.14)|A⁰_clean|` points. -/
theorem lemma_3_6_4_step_wedge (hC : ClassicalInputs) : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ w₂ ∈ P.A0clean g₀ g₁ D,
      ((((P.A0clean g₀ g₁ D).erase w₂).filter fun w₁ =>
          ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs : ℝ) < (P.Efun D.q : ℝ) ^ 2 / Mpair P.N).card :
          ℝ) ≤ 1 / 2 * L13 P.N (-0.14) * (P.A0clean g₀ g₁ D).card := by
  have H := (lemma_3_6_4_A0clean hC).and (Params.latBoxPrim_card_ge_E.and Params.stepW_num)
  refine H.mono fun P hP ⟨hA, hE, hn1, hn2, hn3⟩ => ?_
  intro g₀ g₁ D hD w₂ hw₂
  obtain ⟨hA0, hcl⟩ := hA g₀ g₁ D hD
  obtain ⟨hbase, hqp, hBq, hqQ, hqexc, hrq, hns, hrJ, -, hast, -⟩ := hD
  have hAE := hE D.q D.rq hqp hBq hqQ hrq hns
  have hq : 0 < D.q := hqp.pos
  have hq' : (0 : ℝ) < D.q := by exact_mod_cast hq
  have hCsub : P.A0clean g₀ g₁ D ⊆ P.latBoxPrim D.q D.rq := Params.A0clean_subset g₀ g₁ D
  have hCcard : ((P.latBoxPrim D.q D.rq).card : ℝ) / 2 ≤ (P.A0clean g₀ g₁ D).card := by
    have : 0 ≤ (1 / 2 - exp (-35 * P.llN ^ 2)) * ((P.latBoxPrim D.q D.rq).card : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  have hMp : L13 P.N (3 / 20) ≤ (Mpair P.N : ℝ) := Nat.le_ceil _
  have hL15 : 0 < L13 P.N (3 / 20) := exp_pos _
  have hMpos : 0 < (Mpair P.N : ℝ) := lt_of_lt_of_le hL15 hMp
  have hL' : 0 < L13 P.N (-0.14) := exp_pos _
  have hcount := Params.wedge_count (rq := D.rq) hq
    (((P.A0clean g₀ g₁ D).erase w₂).filter fun w₁ =>
      ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs : ℝ) < (P.Efun D.q : ℝ) ^ 2 / Mpair P.N)
    (fun w hw => hCsub (Finset.mem_erase.1 (Finset.mem_filter.1 hw).1).2)
    (hCsub hw₂) ((P.Efun D.q : ℝ) ^ 2 / Mpair P.N) (by positivity) (fun w hw => by
      have h := (Finset.mem_filter.1 hw).2
      rw [cast_natAbs_real] at h
      push_cast at h
      exact h)
  refine hcount.trans ?_
  have e : 32 * ((P.Efun D.q : ℝ) ^ 2 / Mpair P.N) / (9 * D.q) =
      32 / 9 * ((P.Efun D.q : ℝ) ^ 2 / (D.q * Mpair P.N)) := by ring
  rw [e]
  have hT0 : 0 ≤ (P.Efun D.q : ℝ) ^ 2 / (D.q * Mpair P.N) := by positivity
  have hEq : (P.Efun D.q : ℝ) ^ 2 / D.q ≤ 110 * ((P.latBoxPrim D.q D.rq).card : ℝ) := by
    rw [div_le_iff₀ hq']
    rw [div_le_iff₀ (mul_pos (by norm_num) hq')] at hAE
    nlinarith
  have hTL : (P.Efun D.q : ℝ) ^ 2 / (D.q * Mpair P.N) * L13 P.N (3 / 20) ≤
      110 * ((P.latBoxPrim D.q D.rq).card : ℝ) := by
    have hMne : (Mpair P.N : ℝ) ≠ 0 := hMpos.ne'
    have hqne : (D.q : ℝ) ≠ 0 := hq'.ne'
    have e2 : (P.Efun D.q : ℝ) ^ 2 / (D.q * Mpair P.N) * Mpair P.N =
        (P.Efun D.q : ℝ) ^ 2 / D.q := by field_simp
    calc (P.Efun D.q : ℝ) ^ 2 / (D.q * Mpair P.N) * L13 P.N (3 / 20)
        ≤ (P.Efun D.q : ℝ) ^ 2 / (D.q * Mpair P.N) * Mpair P.N :=
          mul_le_mul_of_nonneg_left hMp hT0
      _ = (P.Efun D.q : ℝ) ^ 2 / D.q := e2
      _ ≤ _ := hEq
  have hfin := wedge_real hL15 hT0 hTL hA0 hn2 hn3 hL' hCcard (Nat.cast_nonneg _)
  have : 1 + 32 / 9 * ((P.Efun D.q : ℝ) ^ 2 / (D.q * Mpair P.N)) ≤
      1 / 2 * L13 P.N (-0.14) * (P.A0clean g₀ g₁ D).card := hfin
  exact this

open Classical in
/-- **L3.6(4) `f♭ ≤ H₀` is impossible on `A⁰_clean`** (`paper.txt:2217–2241`). -/
theorem lemma_3_6_4_flat_small : EvParams fun P => ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
    ∀ w₁ ∈ P.A0clean g₀ g₁ D, ∀ w₂ ∈ P.A0clean g₀ g₁ D, w₁ ≠ w₂ →
      ∀ f ∈ P.Sbad, f ∣ Params.mAP D w₁ w₂ → P.H0 < Params.fflat (D.r + 1) f := by
  have H := (lemma_3_6_4_step_fpp_lower.and lemma_3_6_4_step_fpp_upper).and
    lemma_3_6_4_step_numeric
  refine H.mono fun P _ ⟨⟨hlo, hup⟩, n1, _⟩ => ?_
  intro g₀ g₁ D hD w₁ hw₁ w₂ hw₂ hne f hf hdvd
  by_contra hle
  push Not at hle
  have hr : D.r ≤ (P.J + 1) / 2 := hD.2.2.2.2.2.2.2.1
  have h1 := hup g₀ g₁ D hD w₁ hw₁ w₂ hw₂ hne f hf hdvd
  have h2 := hlo f hf
  have h3 := n1 D.r hr
  have hle' : (Params.fflat (D.r + 1) f : ℝ) ≤ P.H0 := by exact_mod_cast hle
  have h4 : (Params.fflat (D.r + 1) f : ℝ) * (P.K0 : ℝ) ^ D.r * (P.Egcd : ℝ) ^ D.r *
      L13 P.N 4.01 ≤ (P.H0 : ℝ) * (P.K0 : ℝ) ^ D.r * (P.Egcd : ℝ) ^ D.r * L13 P.N 4.01 := by
    have : 0 ≤ L13 P.N 4.01 := (exp_pos _).le
    gcongr
  linarith

open Classical in
/-- **L3.6(4)(a) on `A⁰_clean`**: for `a₂ ∈ A⁰_clean`, at most `L_N(1/3,1.50)` points
`a₁ ∈ A⁰_clean \ {a₂}` have `m_AP(a₁, a₂)` divisible by some `f ∈ S_bad`. -/
theorem lemma_3_6_4_sbad_pairs (hC : ClassicalInputs) : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ w₂ ∈ P.A0clean g₀ g₁ D,
      ((((P.A0clean g₀ g₁ D).erase w₂).filter fun w₁ =>
          ∃ f ∈ P.Sbad, f ∣ Params.mAP D w₁ w₂).card : ℝ) ≤ L13 P.N 1.50 := by
  have H := (lemma_3_6_4_step_flat_large hC).and lemma_3_6_4_flat_small
  refine H.mono fun P _ ⟨hl, hs⟩ => ?_
  intro g₀ g₁ D hD w₂ hw₂
  refine le_trans ?_ (hl g₀ g₁ D hD w₂ hw₂)
  exact_mod_cast Finset.card_le_card fun w₁ hw => by
    obtain ⟨hw1, f, hf, hd⟩ := Finset.mem_filter.1 hw
    obtain ⟨hne, hw1C⟩ := Finset.mem_erase.1 hw1
    exact Finset.mem_filter.2 ⟨hw1, f, hf, hd, hs g₀ g₁ D hD w₁ hw1C w₂ hw₂ hne f hf hd⟩

-- The final assembly (Markov by double counting, partner count) is one long proof.
set_option maxHeartbeats 400000 in
open Classical in
/-- **L3.6(4)** composite bad-conductor avoidance on `Λ_{q,r_q} ∩ B_q`. -/
theorem lemma_3_6_4_AcleanSet (hC : ClassicalInputs) : EvParams fun P =>
    ∀ (g₀ g₁ : ℕ) (D : AncestorData), P.AncestorHyp g₀ g₁ D →
      P.CleanSet g₀ g₁ D (P.AcleanSet g₀ g₁ D) := by
  have H := ((lemma_3_6_4_A0clean hC).and (lemma_3_6_4_step_clean hC)).and
    (((lemma_3_6_4_step_wedge hC).and (lemma_3_6_4_sbad_pairs hC)).and lemma_3_6_4_step_numeric)
  refine H.mono fun P _ ⟨⟨hA, hcl⟩, ⟨hwed, hpairs⟩, _, _, _, n4, n5, n6, n7⟩ => ?_
  intro g₀ g₁ D hD
  obtain ⟨hx, hc⟩ := hA g₀ g₁ D hD
  have hcl := hcl g₀ g₁ D hD
  set A0 := P.latBoxPrim D.q D.rq with hA0
  set C := P.A0clean g₀ g₁ D with hCdef
  set A := P.AcleanSet g₀ g₁ D with hAdef
  set L := L13 P.N 1.50 with hL
  set L' := L13 P.N (-0.14) with hL'
  set Q : ℤ × ℤ → ℤ × ℤ → Prop := fun w₁ w₂ => ∃ f ∈ P.Sbad, f ∣ Params.mAP D w₁ w₂ with hQ
  have hLpos : 0 < L := exp_pos _
  have hL'pos : 0 < L' := exp_pos _
  have hx0 : (0 : ℝ) ≤ A0.card := Nat.cast_nonneg _
  have he35 : 0 < exp (-35 * P.llN ^ 2) := exp_pos _
  -- `|C| ≥ |A₀|/2 ≥ L_N(1/3,3.99)/2`
  have hcx : (A0.card : ℝ) / 2 ≤ C.card := by
    have : 0 ≤ (1 / 2 - exp (-35 * P.llN ^ 2)) * (A0.card : ℝ) :=
      mul_nonneg (by linarith) hx0
    linarith
  have hcpos : (0 : ℝ) < C.card := by
    have : (0 : ℝ) < L13 P.N 3.99 := exp_pos _
    linarith
  -- Markov by double counting
  set S := C.filter fun w => ¬ 4 * P.badCount g₀ g₁ D w ≤ C.card with hS
  have hdc : ∑ w₁ ∈ C, P.badCount g₀ g₁ D w₁ =
      ∑ w₂ ∈ C, ((C.erase w₂).filter fun w₁ => Q w₁ w₂).card := by
    have e1 : ∀ w₁, P.badCount g₀ g₁ D w₁ =
        ∑ w₂ ∈ C, if w₂ ≠ w₁ ∧ Q w₁ w₂ then 1 else 0 := fun w₁ => by
      unfold Params.badCount; rw [Finset.card_filter]
    have e2 : ∀ w₂, ((C.erase w₂).filter fun w₁ => Q w₁ w₂).card =
        ∑ w₁ ∈ C, if w₁ ≠ w₂ ∧ Q w₁ w₂ then 1 else 0 := fun w₂ => by
      have : (C.erase w₂).filter (fun w₁ => Q w₁ w₂) = C.filter fun w₁ => w₁ ≠ w₂ ∧ Q w₁ w₂ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [this, Finset.card_filter]
    simp only [e1, e2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w₂ _ => Finset.sum_congr rfl fun w₁ _ =>
      if_congr (by rw [ne_comm]) rfl rfl
  have hsumR : ∑ w₁ ∈ C, (P.badCount g₀ g₁ D w₁ : ℝ) ≤ C.card * L := by
    have : (∑ w₁ ∈ C, (P.badCount g₀ g₁ D w₁ : ℝ)) =
        ∑ w₂ ∈ C, (((C.erase w₂).filter fun w₁ => Q w₁ w₂).card : ℝ) := by
      exact_mod_cast hdc
    rw [this]
    calc _ ≤ ∑ _w₂ ∈ C, L := Finset.sum_le_sum fun w₂ hw₂ => hpairs g₀ g₁ D hD w₂ hw₂
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hSle : (S.card : ℝ) ≤ 4 * L := by
    have hm := markov_count C (fun w => ¬ 4 * P.badCount g₀ g₁ D w ≤ C.card)
      (fun w => (P.badCount g₀ g₁ D w : ℝ)) (fun _ _ => Nat.cast_nonneg _) ((C.card : ℝ) / 4)
      (fun w _ hw => by
        have : C.card < 4 * P.badCount g₀ g₁ D w := not_le.1 hw
        have : (C.card : ℝ) < 4 * P.badCount g₀ g₁ D w := by exact_mod_cast this
        linarith)
    have h' := hm.trans hsumR
    have : (C.card : ℝ) * ((S.card : ℝ) - 4 * L) ≤ 0 := by linarith
    nlinarith [mul_nonpos_iff.1 this]
  have hsplit := Finset.card_filter_add_card_filter_not (s := C)
    (fun w => 4 * P.badCount g₀ g₁ D w ≤ C.card)
  have hAC : (A.card : ℝ) + S.card = C.card := by exact_mod_cast hsplit
  have hc2a : (C.card : ℝ) ≤ 2 * A.card := by linarith
  refine ⟨Params.AcleanSet_subset g₀ g₁ D, ?_, ?_, ?_, ?_⟩
  · -- `|A_clean| ≥ (1 − e^{−34(ln ln N)²})|A₀|`
    have hee : exp (-35 * P.llN ^ 2) ≤ exp (-34 * P.llN ^ 2) :=
      exp_le_exp.2 (by nlinarith [sq_nonneg P.llN])
    have := mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hee)
    nlinarith
  · -- `|A_alg \ A_clean| ≤ 5L_N(1/3,1.50)`
    have hsub : P.Aalg g₀ g₁ D \ A ⊆ (P.Aalg g₀ g₁ D \ C) ∪ S := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.1 hw
      by_cases hwC : w ∈ C
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hwC, fun h => hw2 ?_⟩)
        exact Finset.mem_filter.2 ⟨hwC, h⟩
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hw1, hwC⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have : ((P.Aalg g₀ g₁ D \ A).card : ℝ) ≤ (P.Aalg g₀ g₁ D \ C).card + S.card := by
      exact_mod_cast this
    linarith
  · -- AP-admissible partners
    intro w₁ hw₁
    by_contra hno
    push Not at hno
    have hsub : A ⊆ ({w₁} ∪ ((C.erase w₁).filter fun w₂ =>
        ((w₁.2 * w₂.1 - w₂.2 * w₁.1).natAbs : ℝ) < (P.Efun D.q : ℝ) ^ 2 / Mpair P.N)) ∪
        C.filter (fun w₂ => w₂ ≠ w₁ ∧ Q w₁ w₂) := by
      intro w₂ hw₂
      have hw₂C := Params.AcleanSet_subset g₀ g₁ D hw₂
      have hn := hno w₂ hw₂
      unfold Params.APAdmissible at hn
      by_cases he : w₂ = w₁
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.2 he))
      by_cases hsm : ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs : ℝ) <
          (P.Efun D.q : ℝ) ^ 2 / Mpair P.N
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2
          ⟨Finset.mem_erase.2 ⟨he, hw₂C⟩, ?_⟩))
        rwa [Params.natAbs_wedge_comm] at hsm
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hw₂C, he, ?_⟩)
        by_contra hq
        exact hn ⟨Ne.symm he, not_lt.1 hsm, fun f hf hd => hq ⟨f, hf, hd⟩⟩
    have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [Finset.card_singleton] at hcard
    have hw := hwed g₀ g₁ D hD w₁ (Params.AcleanSet_subset g₀ g₁ D hw₁)
    have hb : 4 * P.badCount g₀ g₁ D w₁ ≤ C.card := (Finset.mem_filter.1 hw₁).2
    have hb' : 4 * (P.badCount g₀ g₁ D w₁ : ℝ) ≤ C.card := by exact_mod_cast hb
    have hcardR : (A.card : ℝ) ≤ 1 + (((C.erase w₁).filter fun w₂ =>
        ((w₁.2 * w₂.1 - w₂.2 * w₁.1).natAbs : ℝ) < (P.Efun D.q : ℝ) ^ 2 / Mpair P.N).card : ℝ) +
        P.badCount g₀ g₁ D w₁ := by
      unfold Params.badCount; exact_mod_cast hcard
    have hL'c : 1 / 2 * L' * (C.card : ℝ) ≤ 1 / 4 * C.card := by
      have := mul_le_mul_of_nonneg_right n6 hcpos.le; linarith
    have : (0 : ℝ) < L13 P.N 3.99 := exp_pos _
    linarith
  · intro w₂ hw₂
    have hw₂C := Params.AcleanSet_subset g₀ g₁ D hw₂
    have hsubE : A.erase w₂ ⊆ C.erase w₂ :=
      Finset.erase_subset_erase _ (Params.AcleanSet_subset g₀ g₁ D)
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ (hpairs g₀ g₁ D hD w₂ hw₂C)
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsubE)
    · refine le_trans (le_trans ?_ (hwed g₀ g₁ D hD w₂ hw₂C)) ?_
      · exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsubE)
      · have := mul_le_mul_of_nonneg_left hc2a hL'pos.le
        have h' : 1 / 2 * L' * (C.card : ℝ) ≤ L' * A.card := by linarith
        convert h' using 2

/-- **L3.6(4)** (existential form). -/
theorem lemma_3_6_4 (hC : ClassicalInputs) : EvParams fun P =>
    ∀ (g₀ g₁ : ℕ) (D : AncestorData), P.AncestorHyp g₀ g₁ D →
      ∃ Aclean, P.CleanSet g₀ g₁ D Aclean :=
  (lemma_3_6_4_AcleanSet hC).mono fun _ _ h g₀ g₁ D hD => ⟨_, h g₀ g₁ D hD⟩

end IntegerFactorization
