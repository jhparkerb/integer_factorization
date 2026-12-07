module

public import IntegerFactorization.Sec3.Lemma362

@[expose] public section

/-!
# Lemma 3.6(4), part 1: objects, sublattice bound, skeleton steps.
-/

namespace IntegerFactorization

open Real


/-- Markov's inequality in counting form. -/
theorem markov_count {α : Type*} (I : Finset α) (p : α → Prop) [DecidablePred p] (f : α → ℝ)
    (hf : ∀ x ∈ I, 0 ≤ f x) (t : ℝ) (ht : ∀ x ∈ I, p x → t ≤ f x) :
    t * ((I.filter p).card : ℝ) ≤ ∑ x ∈ I, f x := by
  rw [mul_comm, ← nsmul_eq_mul]
  exact (Finset.card_nsmul_le_sum _ _ t fun x hx =>
    ht x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x hx _ => hf x hx)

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

/-- Core of (3.2): two primitive points of `Λ_{q,r_q} ∩ B_q` whose cross product is divisible
by `m` coincide when `32 · qm > 5E_q²`. -/
theorem latBoxPrim_eq_of_cross_dvd {q rq m : ℕ} {w w' : ℤ × ℤ}
    (hw : w ∈ P.latBoxPrim q rq) (hw' : w' ∈ P.latBoxPrim q rq)
    (hmq : Nat.Coprime m q) (hm : (m : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1)
    (hbig : 5 * (P.Efun q : ℤ) ^ 2 < 32 * (q * m : ℕ)) : w = w' := by
  simp only [latBoxPrim, latBox, Finset.mem_filter] at hw hw'
  obtain ⟨⟨hB, hL⟩, hp⟩ := hw
  obtain ⟨⟨hB', hL'⟩, hp'⟩ := hw'
  have hdet := Bq_det_bound hB hB'
  set δ := w'.2 * w.1 - w.2 * w'.1 with hδ
  have hq : (q : ℤ) ∣ δ := by
    obtain ⟨k, hk⟩ := hL; obtain ⟨k', hk'⟩ := hL'
    exact ⟨w'.2 * k - w.2 * k', by rw [hδ]; linear_combination w'.2 * hk - w.2 * hk'⟩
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

/-- Two primitive points of `Λ_{q,r_q} ∩ B_q` on the line `m ∣ a g₁ − b g₀` coincide when
`32 · qm > 5E_q²` (the second half of (3.2)). -/
theorem latBoxPrim_eq_of_dvd {q rq g₀ g₁ m : ℕ} {w w' : ℤ × ℤ}
    (hw : w ∈ P.latBoxPrim q rq) (hw' : w' ∈ P.latBoxPrim q rq)
    (hmq : Nat.Coprime m q) (hmg : Nat.Coprime m g₁)
    (hd : (m : ℤ) ∣ w.1 * g₁ - w.2 * g₀) (hd' : (m : ℤ) ∣ w'.1 * g₁ - w'.2 * g₀)
    (hbig : 5 * (P.Efun q : ℤ) ^ 2 < 32 * (q * m : ℕ)) : w = w' := by
  refine P.latBoxPrim_eq_of_cross_dvd hw hw' hmq ?_ hbig
  have h1 : (m : ℤ) ∣ g₁ * (w'.2 * w.1 - w.2 * w'.1) := by
    have : (g₁ : ℤ) * (w'.2 * w.1 - w.2 * w'.1) =
        w'.2 * (w.1 * g₁ - w.2 * g₀) - w.2 * (w'.1 * g₁ - w'.2 * g₀) := by ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hd' _)
  exact (Int.isCoprime_iff_gcd_eq_one.2 (by simpa using hmg)).dvd_of_dvd_mul_left h1

/-- (3.2) with a general line `m ∣ u a − v b`, `gcd(u, v) = 1`. -/
theorem latBoxPrim_eq_of_dvd_isCoprime {q rq m : ℕ} {u v : ℤ} {w w' : ℤ × ℤ}
    (hw : w ∈ P.latBoxPrim q rq) (hw' : w' ∈ P.latBoxPrim q rq)
    (hmq : Nat.Coprime m q) (huv : IsCoprime u v)
    (hd : (m : ℤ) ∣ u * w.1 - v * w.2) (hd' : (m : ℤ) ∣ u * w'.1 - v * w'.2)
    (hbig : 5 * (P.Efun q : ℤ) ^ 2 < 32 * (q * m : ℕ)) : w = w' := by
  refine P.latBoxPrim_eq_of_cross_dvd hw hw' hmq ?_ hbig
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
    linear_combination (-(w'.2 * w.1 - w.2 * w'.1)) * hxy
  rw [this]; exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)

/-- `5E_q² < 32 q m` once `m ≥ e^{4Λ̂}`. -/
theorem five_Efun_sq_lt (hP : P.Spec) (hL1 : 1 ≤ (P.Λ13h : ℝ)) {q m : ℕ} (hq : q.Prime)
    (hBq : P.B < q) (hqQ : q ≤ P.Q0) (hm : exp (4 * (P.Λ13h : ℝ)) ≤ m) :
    5 * (P.Efun q : ℤ) ^ 2 < 32 * (q * m : ℕ) := by
  set L := (P.Λ13h : ℝ) with hLdef
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hE := (Params.E_sqrt_bounds hP hL1 hBq hqQ).2
  have hsq2 : sqrt (q : ℝ) ^ 2 = q := sq_sqrt hq0.le
  have hE0 : (0 : ℝ) ≤ P.Efun q := by positivity
  have he4 : exp (2 * L) ^ 2 = exp (4 * L) := by rw [← exp_nat_mul]; ring_nf
  have hEsq : ((P.Efun q : ℝ)) ^ 2 ≤ 25 / 4 * (q * exp (4 * L)) := by
    have := pow_le_pow_left₀ hE0 hE 2
    calc _ ≤ (5 / 2 * (sqrt (q : ℝ) * exp (2 * L))) ^ 2 := this
      _ = 25 / 4 * (sqrt (q : ℝ) ^ 2 * exp (2 * L) ^ 2) := by ring
      _ = _ := by rw [hsq2, he4]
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

/-! ### Skeleton steps of Lemma 3.6(4) -/

/-- `|Λ_{q,r_q} ∩ B_q|_{prim} ≥ L_N(1/3, 3.99)` for non-skewed `(q, r_q)` (from L3.6(2)). -/
theorem Params.latBoxPrim_card_ge : EvParams fun P => ∀ q rq : ℕ, q.Prime → P.B < q →
    q ≤ P.Q0 → rq < q → P.NonSkewed q rq → L13 P.N 3.99 ≤ (P.latBoxPrim q rq).card := by
  obtain ⟨C, N₁, h1⟩ := lemma_3_6_2.1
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
  obtain ⟨-, -, h, -⟩ := h1 P hP (le_trans (le_max_left _ _) hN) q rq hqp hBq hqQ hrq hns
  have hΛh := abs_le.1 hP.Λ13h_near
  set L := (P.Λ13h : ℝ)
  set E := (P.Efun q : ℝ)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  -- `E ≥ √q e^{2L}/32`
  have hE' : sqrt q * exp (2 * L) / 32 ≤ E :=
    (Params.E_sqrt_bounds hP (by linarith) hBq hqQ).1
  have hsq1 : 1 ≤ sqrt (q : ℝ) := by
    rw [show (1 : ℝ) = sqrt 1 by simp]
    exact sqrt_le_sqrt (by exact_mod_cast hqp.one_lt.le)
  have he2 : 32 ≤ exp (2 * L) := by
    linarith [add_one_le_exp (2 * L)]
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


/-- **L3.6(4) step (size of `A₀`)** (PDF p. 26): by (2), `|A₀| ≥ E_q²/(60q) ≥
L_N(1/3,3.99)`. -/
theorem L13_le_card_latBoxPrim : EvParams fun P => ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
    L13 P.N 3.99 ≤ (P.latBoxPrim D.q D.rq).card :=
  Params.latBoxPrim_card_ge.mono fun _ _ h _ _ _ hD =>
    h _ _ hD.2.1 hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2.2.1 hD.2.2.2.2.2.2.1

open Classical in
/-- **L3.6(4) step (coprimality to `N`)** (PDF p. 26): each prime `p ∣ N` has
`p > B > H₀ > E_q²/q`, so by (3.2) it deletes at most one point; `ω(N) ≤ log₂ N`. -/
theorem card_not_CondN_le : EvParams fun P => ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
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
  have hE := (Params.E_sqrt_bounds hP hL1 hBq hqQ).2
  have hBw := (Params.expWin_bounds hP.B_win).1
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
    have hEsq : ((P.Efun D.q : ℝ)) ^ 2 ≤ 25 / 4 * (D.q * exp (4 * L)) := by
      have := pow_le_pow_left₀ hE0 hE 2
      calc _ ≤ (5 / 2 * (sqrt (D.q : ℝ) * exp (2 * L))) ^ 2 := this
        _ = 25 / 4 * (sqrt (D.q : ℝ) ^ 2 * exp (2 * L) ^ 2) := by ring
        _ = _ := by rw [hsq2, he4]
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



end IntegerFactorization
