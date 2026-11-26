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


open Classical in
/-- **L3.6(4) step (condition (i))** (`paper.txt:2147–2150`): if `a*_t/b*_t ≥ 9`, (i) holds on
all of `B_q`; otherwise failure confines `(a, b)` to a strip of area `≤ 3E_q²/M_wed`, deleting at
most `3rE_q²/(qM_wed) ≤ e^{−44(ln ln N)²}|A₀|` points. -/
theorem lemma_3_6_4_step_i : EvParams fun P => ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
    (((P.latBoxPrim D.q D.rq).filter fun w => ∃ t, ¬ P.CondI D t w).card : ℝ) ≤
      exp (-44 * P.llN ^ 2) * (P.latBoxPrim D.q D.rq).card := by
  sorry

open Classical in
/-- **L3.6(4) step (condition (iii′))** (`paper.txt:2157–2165`): a failing product has a
powerful prefix `s ∈ (K₀, K₀H₀]` dividing `Δ'_t(a)`; counting powerful integers and (3.2) give
at most `r(120E_q²/(qK₀^{1/2}) + 3(K₀H₀)^{1/2}) ≤ e^{−78(ln ln N)²}|A₀|` points. -/
theorem lemma_3_6_4_step_iii : EvParams fun P => ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
    (((P.latBoxPrim D.q D.rq).filter fun w => ∃ t, ¬ P.CondIII D t w).card : ℝ) ≤
      exp (-78 * P.llN ^ 2) * (P.latBoxPrim D.q D.rq).card := by
  sorry

open Classical in
/-- **L3.6(4) step (condition (ii))** (`paper.txt:2166–2195`): for `Y ∈ {y*_t, R_anc}`, large
prime factors and high prime powers delete `≤ e^{−150(ln ln N)²}|A₀|` points each; on the
remaining points obeying (iii′), the `m`-th moment of `S(a) = ∑_{p ∈ P_Y, p ∣ Δ_t(a)} ln p` and
Markov's inequality delete `≤ e^{−39(ln ln N)²}|A₀|` more. Summed over the `2r` choices of
`(t, Y)`. -/
theorem lemma_3_6_4_step_ii : EvParams fun P => ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
    (((P.latBoxPrim D.q D.rq).filter fun w =>
        (∀ t, P.CondIII D t w) ∧ ∃ t, ¬ P.CondII D t w).card : ℝ) ≤
      exp (-38 * P.llN ^ 2) * (P.latBoxPrim D.q D.rq).card := by
  sorry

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
/-- **L3.6(4) step (wedge)** (`paper.txt:2199–2202`): `|b₂a₁ − a₂b₁| < E_q²/M_pair` confines
`(a₁, b₁) ∈ B_q` to a strip `|a₁ − (a₂/b₂)b₁| < 8E_q/M_pair`, hitting at most
`9E_q²/(qM_pair) ≤ ½L_N(1/3,−0.14)|A⁰_clean|` points. -/
theorem lemma_3_6_4_step_wedge (hC : ClassicalInputs) : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ w₂ ∈ P.A0clean g₀ g₁ D,
      ((((P.A0clean g₀ g₁ D).erase w₂).filter fun w₁ =>
          ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs : ℝ) < (P.Efun D.q : ℝ) ^ 2 / Mpair P.N).card :
          ℝ) ≤ 1 / 2 * L13 P.N (-0.14) * (P.A0clean g₀ g₁ D).card := by
  sorry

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
        L13 P.N 1.50 := by
  sorry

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
          Params.fflat (D.r + 1) f * (P.K0 : ℝ) ^ D.r * (P.Egcd : ℝ) ^ D.r * L13 P.N 4.01 := by
  sorry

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
