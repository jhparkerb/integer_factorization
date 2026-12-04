module

public import IntegerFactorization.Sec4.Lemma43.Moment

@[expose] public section

/-!
# Lemma 4.3, part 3: second moment, set-up and the lattice progression bound `pair_AP`.
-/

namespace IntegerFactorization

open Real
open Classical

/-! ### Second moment: off-diagonal pairs (depth 2) -/

/-- `D_{w,w'} = |a b' − a' b| / q₀` for two points of the same lattice `Λ_{q₀, r}`. -/
noncomputable def pairD (q : ℕ) (w w' : ℤ × ℤ) : ℝ := |((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ)| / q

namespace Params

variable (P : Params)

/-- `D_min = (E_{q₀}²/q₀) e^{−35 (ln ln N)²}`. -/
noncomputable def Dmin (q : ℕ) : ℝ := (P.Efun q : ℝ) ^ 2 / q * exp (-35 * P.llN ^ 2)

/-- `L_G = ⌊(G+1)/M_G⌋`, the (minimal) length of a block `I^{(s)}` (PDF p. 32). -/
noncomputable def LG : ℕ := (P.G + 1) / P.nG

/-- `T_min = ⌈L_N(1/3, −0.19) L_G / E_{q₀}⌉` (PDF p. 33). -/
noncomputable def Tmin (q : ℕ) : ℕ := ⌈L13 P.N (-0.19) * (P.LG : ℝ) / P.Efun q⌉₊

open Classical in
/-- The vertical boundary strips `I_bdry`: `g₀` within `E_{q₀} T_min` of an endpoint of
`I^{(s₀)}` (the block `I^{(s)}` ends just before `blockStart (s+1)`). -/
noncomputable def Ibdry (q : ℕ) (s : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (P.subBlock s).filter fun g =>
    g.1 < P.blockStart s.1 + P.Efun q * P.Tmin q ∨
      P.blockStart (s.1 + 1) ≤ g.1 + P.Efun q * P.Tmin q

theorem Ibdry_subset (q : ℕ) (s : ℕ × ℕ) : P.Ibdry q s ⊆ P.subBlock s :=
  Finset.filter_subset _ _

end Params

namespace Params

variable (P : Params)

/-- `ν_{a,b} = ν(z̄_{a,b}; ȳ_{a,b}, ū_{a,b})`. -/
noncomputable def nuB (q : ℕ) (s : ℕ × ℕ) (w : ℤ × ℤ) : ℝ :=
  nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1

theorem nuB_nonneg (q : ℕ) (s : ℕ × ℕ) (w : ℤ × ℤ) : 0 ≤ P.nuB q s w := nu_nonneg _ _ _

end Params

/-- Facts about `z̄_{a,b}` for `(a, b) ∈ B_q` in a local setting: it is tuned-good (rational case),
lies in `[B⁴⁰, N]` and in `[E G/(4q), 2 E G/q]`, and has numerator and denominator `≤ N²`. -/
theorem zbar_facts {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) :
    P.TunedGood (P.zbar q s w) P.J 0.16 ∧
    (P.B : ℝ) ^ 40 ≤ ((P.zbar q s w : ℚ) : ℝ) ∧ ((P.zbar q s w : ℚ) : ℝ) ≤ P.N ∧
    (P.Efun q : ℝ) * P.G / (4 * q) ≤ ((P.zbar q s w : ℚ) : ℝ) ∧
    ((P.zbar q s w : ℚ) : ℝ) ≤ 2 * P.Efun q * P.G / q ∧
    ((P.zbar q s w).num ≤ (P.N : ℤ) ^ 2 ∧ (P.zbar q s w).den ≤ P.N ^ 2) := by
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  obtain ⟨hq', hqp, hq1, hq2, hqtop, hBq, -, -, -, -, hE0, hEq, -, -⟩ := Params.adm_ctx hP hL hadm
  obtain ⟨hg0, hg0'⟩ := Params.blockStart_range hP hL hq' hs1
  obtain ⟨hg1, hg1'⟩ := Params.blockStart_range hP hL hq' hs2
  have hT : P.TunedGood (P.zbar q s w) P.J 0.16 :=
    Params.rat_case hP hL hqtop hq2 hw hg0 hg0' hg1 hg1'
  obtain ⟨hlow, hup, -⟩ := Params.lnh_zrat hP hL hq' hw
    (g := (P.blockStart s.1, P.blockStart s.2)) hg0 hg0' hg1 hg1'
  have hnd := Params.zrat_numden hP hL hq' hw
    (g := (P.blockStart s.1, P.blockStart s.2)) hg0 hg0' hg1 hg1'
  have hlow' : (P.Efun q : ℝ) * P.G / (4 * q) ≤ ((P.zbar q s w : ℚ) : ℝ) := hlow
  have hup' : ((P.zbar q s w : ℚ) : ℝ) ≤ 2 * P.Efun q * P.G / q := hup
  have hnd' : (P.zbar q s w).num ≤ (P.N : ℤ) ^ 2 ∧ (P.zbar q s w).den ≤ P.N ^ 2 := hnd
  obtain ⟨-, -, hG0⟩ := Params.G_log hP hL
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have h2G : (2 * (P.G : ℝ) + 1) ≤ P.N := by
    have h := Params.two_G_le hP hL
    have hl := hL.logN
    have : log (2 * (P.G : ℝ) + 1) ≤ log (P.N : ℝ) := by linarith
    exact (Real.log_le_log_iff (by positivity) hL.N_pos).1 this
  have hXN : ((P.zbar q s w : ℚ) : ℝ) ≤ P.N := by
    refine hup'.trans ?_
    rw [div_le_iff₀ hq0]
    have h1 := mul_le_mul_of_nonneg_right hEq.le (show (0 : ℝ) ≤ 2 * P.G by linarith)
    have h2 := mul_le_mul_of_nonneg_left (show 2 * (P.G : ℝ) ≤ P.N by linarith) hq0.le
    linarith only [h1, h2]
  have hXpos : (0 : ℝ) < ((P.zbar q s w : ℚ) : ℝ) :=
    lt_of_lt_of_le (div_pos (mul_pos hEpos hG0) (mul_pos (by norm_num) hq0)) hlow'
  obtain ⟨hBl1, -, hB0⟩ := Params.B_log hP hL
  have hl := hL.lam
  have hU := hL.U
  have hT2 := hT
  obtain ⟨hu, -, -, -, hyB, -, -, hz, -⟩ := hT2
  have hlogB : (100000 : ℝ) ≤ log (P.B : ℝ) := by linarith
  have hys : 0.99 * log (P.B : ℝ) ≤ log (((P.tuned (P.zbar q s w) P.J).2 : ℕ) : ℝ) := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hB0 _) hyB
    rwa [Real.log_rpow hB0] at this
  have hκ := Params.κ0_bounds.2
  have hu11 : (11 : ℝ) ≤ ((P.tuned (P.zbar q s w) P.J).1 : ℝ) := by
    have := le_trans (le_max_right _ _) hu
    linarith
  have ht : 0.98 * log (P.B : ℝ) ≤
      log (((P.tuned (P.zbar q s w) P.J).2 : ℕ) : ℝ) - κ0 := by linarith
  have ht0 : (0 : ℝ) ≤ log (((P.tuned (P.zbar q s w) P.J).2 : ℕ) : ℝ) - κ0 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hu11 ht0
  have hz' := (abs_le.1 hz).2
  have hlogX : 40 * log (P.B : ℝ) ≤ log ((P.zbar q s w : ℚ) : ℝ) := by
    linarith
  have hBX : (P.B : ℝ) ^ 40 ≤ ((P.zbar q s w : ℚ) : ℝ) := by
    refine (Real.log_le_log_iff (pow_pos hB0 _) hXpos).1 ?_
    rw [Real.log_pow]
    push_cast
    exact hlogX
  exact ⟨hT, hBX, hXN, hlow', hup', hnd'⟩

/-- If `q ∣ a b' − b a'` and `q ∤ b` then `(a', b')` lies on the lattice `Λ_{q, a b⁻¹ mod q}`. -/
theorem inLam_of_cross {q : ℕ} (hq : q.Prime) {w w' : ℤ × ℤ} (hw2 : ¬ (q : ℤ) ∣ w.2)
    (h : (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1) :
    Params.InLam q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val w' := by
  have := Fact.mk hq
  show (q : ℤ) ∣ w'.1 - ((((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val : ℕ) : ℤ) * w'.2
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at h ⊢
  have hw2' : (w.2 : ZMod q) ≠ 0 := by
    intro h0; exact hw2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0)
  have hinv := mul_inv_cancel₀ hw2'
  linear_combination (-((w.2 : ZMod q)⁻¹)) * h - (w'.1 : ZMod q) * hinv

/-- The coordinates of a point of `B_q` are positive and less than `q`. -/
theorem Bq_coord_lt {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) :
    0 < w.1 ∧ w.1 < (q : ℤ) ∧ 0 < w.2 ∧ w.2 < (q : ℤ) := by
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < w.1 := by linarith
    exact_mod_cast this
  · have : (w.1 : ℝ) < q := by linarith
    exact_mod_cast this
  · have : (0 : ℝ) < w.2 := by linarith
    exact_mod_cast this
  · have : (w.2 : ℝ) < q := by linarith
    exact_mod_cast this

open Classical in
/-- For `w ∈ B*`, at most `E²/(31q)` points of `B*` lie on the lattice through `w`
(`q ∣ a b' − b a'`): they lie in `Λ_{q,r} ∩ B_q` with `r = a b⁻¹` non-skewed (L3.6(2)). -/
theorem partner_card_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bstar q s) :
    (((P.Bstar q s).filter fun w' : ℤ × ℤ => (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1).card : ℝ) ≤
      (P.Efun q : ℝ) ^ 2 / (31 * q) := by
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨-, -, hw2pos, hw2q⟩ := Bq_coord_lt hP hL hs hw'.1
  have hqb : ¬ (q : ℤ) ∣ w.2 := fun h => absurd (Int.le_of_dvd hw2pos h) (not_le.2 hw2q)
  have hns : P.NonSkewed q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val := hw'.2.2.2.1
  have hsub : ((P.Bstar q s).filter fun w' : ℤ × ℤ => (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1) ⊆
      P.latBox q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val := by
    intro w' hw''
    obtain ⟨hwB, hdvd⟩ := Finset.mem_filter.1 hw''
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hwB).1, inLam_of_cross hqp hqb hdvd⟩
  exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans
    (latBox_two_sided hP hL hqp hBq hq2 hns).2

/-- `∑_{(a,b) ∈ B*} ∑_{g ∈ I} Y_{a,b}(g) = |I| μ_rat`. -/
theorem sum_Yab_eq (P : Params) (q : ℕ) (s : ℕ × ℕ) (hc : 0 < (P.subBlock s).card) :
    ∑ w ∈ P.Bstar q s, ∑ g ∈ P.subBlock s, P.Yab q s w g =
      (P.subBlock s).card * P.μrat q s := by
  have hcne : ((P.subBlock s).card : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have h : ∑ g ∈ P.subBlock s, P.Wrat q s g = (P.subBlock s).card * P.μrat q s := by
    unfold Params.μrat; field_simp
  rw [← h]; unfold Params.Wrat; exact Finset.sum_comm

/-- Summing a bound `F(w,w') ≤ H(w) ρ(w')` over `w' ∈ S` with `c(w,w')`, then over `w ∈ S`. -/
theorem sum_filter_le {ι : Type*} (S : Finset ι) (c : ι → ι → Prop)
    (dec : ∀ w w', Decidable (c w w')) (F : ι → ι → ℝ) (H ρ : ι → ℝ) (K : ℝ)
    (hH : ∀ w ∈ S, 0 ≤ H w)
    (hF : ∀ w ∈ S, ∀ w' ∈ S, c w w' → F w w' ≤ H w * ρ w')
    (hK : ∀ w ∈ S, ∑ w' ∈ @Finset.filter ι (c w) (dec w) S, ρ w' ≤ K) :
    ∑ w ∈ S, ∑ w' ∈ @Finset.filter ι (c w) (dec w) S, F w w' ≤ K * ∑ w ∈ S, H w := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => ?_
  calc ∑ w' ∈ @Finset.filter ι (c w) (dec w) S, F w w'
      ≤ ∑ w' ∈ @Finset.filter ι (c w) (dec w) S, H w * ρ w' :=
        Finset.sum_le_sum fun w' hw' => by
          have := (@Finset.mem_filter ι (c w) (dec w) S w').1 hw'
          exact hF w hw w' this.1 this.2
    _ = H w * ∑ w' ∈ @Finset.filter ι (c w) (dec w) S, ρ w' := (Finset.mul_sum _ _ _).symm
    _ ≤ H w * K := mul_le_mul_of_nonneg_left (hK w hw) (hH w hw)
    _ = K * H w := mul_comm _ _


open Classical in
/-- `w ∈ B*`: at most `1 + 32 D_m/9` points `w'` of `B*` lie on the lattice through `w` with
`D_{w,w'} < D_m` (a wedge `|a b' − b a'| < q D_m` of `Λ_{q,r} ∩ B_q`, `wedge_count`). -/
theorem small_partner_card {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bstar q s) {Dm : ℝ} (hDm : 0 ≤ Dm) :
    (((P.Bstar q s).filter fun w' : ℤ × ℤ => (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧
        pairD q w w' < Dm).card : ℝ) ≤ 1 + 32 * Dm / 9 := by
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨-, -, hw2pos, hw2q⟩ := Bq_coord_lt hP hL hs hw'.1
  have hqb : ¬ (q : ℤ) ∣ w.2 := fun h => absurd (Int.le_of_dvd hw2pos h) (not_le.2 hw2q)
  have hmem : ∀ w' ∈ P.Bstar q s, (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 →
      w' ∈ P.latBoxPrim q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val := by
    intro w' hw'' hdvd
    have h := Finset.mem_filter.1 hw''
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h.1, inLam_of_cross hqp hqb hdvd⟩, h.2.1⟩
  have hself : (q : ℤ) ∣ w.1 * w.2 - w.2 * w.1 := by
    have : w.1 * w.2 - w.2 * w.1 = 0 := by ring
    rw [this]; exact dvd_zero _
  have hwmem := hmem w hw hself
  have hsub : ((P.Bstar q s).filter fun w' : ℤ × ℤ => (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧
        pairD q w w' < Dm) ⊆ P.latBoxPrim q ((w.1 : ZMod q) * (w.2 : ZMod q)⁻¹).val := by
    intro w' hw''
    obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hw''
    exact hmem w' h1 h2
  have hsm : ∀ w' ∈ ((P.Bstar q s).filter fun w' : ℤ × ℤ =>
      (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 ∧ pairD q w w' < Dm),
      |(w.2 : ℝ) * w'.1 - w'.2 * w.1| < q * Dm := by
    intro w' hw''
    obtain ⟨-, -, hD⟩ := Finset.mem_filter.1 hw''
    unfold pairD at hD
    rw [div_lt_iff₀ hq0] at hD
    have e : (w.2 : ℝ) * w'.1 - w'.2 * w.1 = -(((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ)) := by
      push_cast; ring
    rw [e, abs_neg]
    linarith
  have hc := Params.wedge_count hqp.pos _ hsub hwmem (q * Dm) (mul_nonneg hq0.le hDm) hsm
  have e : 32 * ((q : ℝ) * Dm) / (9 * q) = 32 * Dm / 9 := by field_simp
  rw [e] at hc
  exact hc

/-! ### Depth-3 leaves for the second moment -/

/-! ### Shift averaging along a direction (for the pair bounds) -/

/-- **Shift averaging.** If `ρ` is invariant under the translations `h ↦ h − t v` (`t < T`) and
`S + {0, …, T−1}·v ⊆ E`, then `∑_{g ∈ S} ρ f ≤ T⁻¹ ∑_{h ∈ E} ρ(h) ∑_{t<T} f(h − t v)`: each of the
`T` shifts of `S` is a subset of `E`, and `ρ` is unchanged along the shifts. -/
theorem shift_avg (S E : Finset (ℤ × ℤ)) (v : ℤ × ℤ) (T : ℕ) (hT : 0 < T)
    (ρ f : ℤ × ℤ → ℝ) (hρ : ∀ h, ∀ t : ℕ, t < T → ρ (h - t • v) = ρ h)
    (hρ0 : ∀ h, 0 ≤ ρ h) (hf0 : ∀ h, 0 ≤ f h)
    (hSE : ∀ g ∈ S, ∀ t : ℕ, t < T → g + t • v ∈ E) :
    ∑ g ∈ S, ρ g * f g ≤ (1 / (T : ℝ)) * ∑ h ∈ E, ρ h * ∑ t ∈ Finset.range T, f (h - t • v) := by
  classical
  have key : ∀ t : ℕ, t < T →
      ∑ g ∈ S, ρ g * f g ≤ ∑ h ∈ E, ρ h * f (h - t • v) := by
    intro t ht
    have hinj : Function.Injective (fun g : ℤ × ℤ => g + t • v) := fun x y h => by
      simpa using h
    have h1 : ∑ g ∈ S, ρ g * f g = ∑ h ∈ S.image (fun g => g + t • v), ρ h * f (h - t • v) := by
      rw [Finset.sum_image (fun x _ y _ h => hinj h)]
      refine Finset.sum_congr rfl fun g _ => ?_
      have e : g + t • v - t • v = g := by simp
      rw [e, ← hρ (g + t • v) t ht, e]
    rw [h1]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun h _ _ => mul_nonneg (hρ0 h) (hf0 _))
    intro h hh
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hh
    exact hSE g hg t ht
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hsum : (T : ℝ) * ∑ g ∈ S, ρ g * f g ≤
      ∑ t ∈ Finset.range T, ∑ h ∈ E, ρ h * f (h - t • v) := by
    calc (T : ℝ) * ∑ g ∈ S, ρ g * f g = ∑ _t ∈ Finset.range T, ∑ g ∈ S, ρ g * f g := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun t ht => key t (Finset.mem_range.1 ht)
  have hswap : ∑ t ∈ Finset.range T, ∑ h ∈ E, ρ h * f (h - t • v) =
      ∑ h ∈ E, ρ h * ∑ t ∈ Finset.range T, f (h - t • v) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
  rw [hswap] at hsum
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hTpos]
  linarith

/-- **Lemma 3.5(4)(a) + continuity along an arithmetic progression with an arbitrary modulus `m`**
(the common core of `fibre_window_sharp` and of the interior-fibre bounds `far_pair`): if
`z₀ ± m R` is a window with `z₀ − mR` in the admissible range and `ẑ` is within `e^{−29(ln ln N)²}`
of `z₀`, then `∑_{|t| ≤ R} w̃(z₀ + m t) = (1 ± 4e^{−27(ln ln N)²})(2R+1) ν(ẑ)`. -/
theorem ap_window_sharp (hC : ClassicalInputs) : EvParams fun P =>
    ∀ y u z0 R m : ℕ, ∀ zb : ℝ, P.Admissible y u → (0 : ℝ) < z0 →
      |4 * (u : ℝ) * (Real.log y - κ0) - Real.log z0| ≤ 1 →
      (omega m : ℝ) ≤ 2 * Real.log P.N → (Nat.gcd z0 m : ℝ) ≤ (y : ℝ) ^ ((3 : ℝ) / 10) →
      m ≤ QAP y u → (∀ f ∈ Fbad P.N y u, ¬ f ∣ m) →
      ((z0 : ℝ) - (m : ℝ) * (R : ℝ)) * L13 P.N (-1 / 5) ≤ 2 * (m : ℝ) * R →
      2 * (m : ℝ) * R ≤ ((z0 : ℝ) - (m : ℝ) * (R : ℝ)) * exp (-29 * P.llN ^ 2) →
      |zb - z0| ≤ exp (-29 * P.llN ^ 2) * z0 →
      |∑ t ∈ Finset.Icc (-(R : ℤ)) R, (wt y u ((z0 : ℤ) + m * t) : ℝ) -
          (2 * (R : ℝ) + 1) * nu zb y u| ≤
        4 * exp (-27 * P.llN ^ 2) * ((2 * (R : ℝ) + 1) * nu zb y u) := by
  classical
  obtain ⟨N₁, h1⟩ := lemma_3_5_4a hC
  obtain ⟨N₂, h2⟩ := abs_nu_sub_nu_le hC.pnt hC.brunTitchmarsh
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ (max N₂ N₃), fun P hP hN y u z0 R m zb hAdm hz0pos hlog' hω hgcd hQAP hF hHlow
    hHup hdist => ?_⟩
  have hN1 : N₁ ≤ P.N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ P.N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN3 : N₃ ≤ P.N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hL := h3 P hP hN3
  have h4a := h1 P hP hN1
  have hcont := h2 P hP hN2
  have hAP : APHyp P y u z0 m := ⟨hAdm, hω, hgcd, le_trans hlog' (by norm_num)⟩
  have key : ((z0 : ℝ) - (m : ℝ) * (R : ℝ)) * L13 P.N (-1 / 5) ≤ 2 * (m : ℝ) * R →
      2 * (m : ℝ) * R ≤ ((z0 : ℝ) - (m : ℝ) * (R : ℝ)) * exp (-29 * P.llN ^ 2) →
      |avgW y u z0 m R - nu (z0 : ℝ) y u| ≤ exp (-27 * P.llN ^ 2) * nu (z0 : ℝ) y u :=
    h4a y u z0 R m hAP hQAP hF
  have hkey := key hHlow hHup
  have hcn := hcont y u hAdm (z0 : ℝ) hz0pos (le_trans hlog' (by norm_num)) zb hdist
  have ht105 : (105 : ℝ) ≤ P.llN := hL.loglog
  have ht2 : (11025 : ℝ) ≤ P.llN ^ 2 := hL.llN_sq
  have e27 : exp (-27 * P.llN ^ 2) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [hL.llN_sq])
  have e28 : exp (-28 * P.llN ^ 2) ≤ 1 / 200 := exp_le_inv_200 (by linarith only [hL.llN_sq])
  have he28le : exp (-28 * P.llN ^ 2) ≤ exp (-27 * P.llN ^ 2) :=
    exp_le_exp.2 (by linarith only [hL.llN_sq])
  have he27nn : 0 ≤ exp (-27 * P.llN ^ 2) := (exp_pos _).le
  have hν0 : 0 ≤ nu (z0 : ℝ) y u := nu_nonneg _ _ _
  have hνb : 0 ≤ nu zb y u := nu_nonneg _ _ _
  obtain ⟨hk1, hk2⟩ := abs_le.1 hkey
  obtain ⟨hc1, hc2⟩ := abs_le.1 hcn
  have f2 := mul_le_mul_of_nonneg_right e28 hν0
  have hν0le : nu (z0 : ℝ) y u ≤ 2 * nu zb y u := by linarith
  have g1 := mul_le_mul_of_nonneg_left hν0le he27nn
  have g2 := mul_le_mul_of_nonneg_right he28le hν0
  have hfin : |avgW y u z0 m R - nu zb y u| ≤ 4 * exp (-27 * P.llN ^ 2) * nu zb y u := by
    rw [abs_le]
    constructor <;> linarith only [hk1, hk2, hc1, hc2, g1, g2]
  have hS : ∑ t ∈ Finset.Icc (-(R : ℤ)) R, (wt y u ((z0 : ℤ) + m * t) : ℝ) =
      (2 * (R : ℝ) + 1) * avgW y u z0 m R := by
    unfold avgW
    have hne : (2 * (R : ℝ) + 1) ≠ 0 := by positivity
    rw [← mul_assoc, mul_one_div_cancel hne, one_mul]
  have hR1 : (0 : ℝ) < 2 * R + 1 := by positivity
  rw [hS]
  have e : (2 * (R : ℝ) + 1) * avgW y u z0 m R - (2 * (R : ℝ) + 1) * nu zb y u =
      (2 * (R : ℝ) + 1) * (avgW y u z0 m R - nu zb y u) := by ring
  rw [e, abs_mul, abs_of_pos hR1]
  calc (2 * (R : ℝ) + 1) * |avgW y u z0 m R - nu zb y u|
      ≤ (2 * (R : ℝ) + 1) * (4 * exp (-27 * P.llN ^ 2) * nu zb y u) :=
        mul_le_mul_of_nonneg_left hfin hR1.le
    _ = 4 * exp (-27 * P.llN ^ 2) * ((2 * (R : ℝ) + 1) * nu zb y u) := by ring

/-- **Two-sided shift averaging.** `S ⊆ Slow ∪ Shigh`; points of `Slow` are shifted forward along
`v`, points of `Shigh` backward; `ρ` is invariant under both. If along every shifted line the
`f`-sums are `≤ C T ν̄` then `∑_S ρ f ≤ C ν̄ (∑_{Elow} ρ + ∑_{Ehigh} ρ)`. -/
theorem pair_shift (S Slow Shigh Elow Ehigh : Finset (ℤ × ℤ)) (v : ℤ × ℤ) (T : ℕ) (hT : 0 < T)
    (ρ f : ℤ × ℤ → ℝ) (hρm : ∀ h, ∀ t : ℕ, t < T → ρ (h - t • v) = ρ h)
    (hρp : ∀ h, ∀ t : ℕ, t < T → ρ (h + t • v) = ρ h)
    (hρ0 : ∀ h, 0 ≤ ρ h) (hf0 : ∀ h, 0 ≤ f h)
    (hS : S ⊆ Slow ∪ Shigh)
    (hlow : ∀ g ∈ Slow, ∀ t : ℕ, t < T → g + t • v ∈ Elow)
    (hhigh : ∀ g ∈ Shigh, ∀ t : ℕ, t < T → g - t • v ∈ Ehigh)
    (C ν : ℝ) (_hC : 0 ≤ C) (_hν : 0 ≤ ν)
    (hAPlow : ∀ h ∈ Elow, ρ h ≠ 0 → ∑ t ∈ Finset.range T, f (h - t • v) ≤ C * T * ν)
    (hAPhigh : ∀ h ∈ Ehigh, ρ h ≠ 0 → ∑ t ∈ Finset.range T, f (h + t • v) ≤ C * T * ν) :
    ∑ g ∈ S, ρ g * f g ≤ C * ν * (∑ h ∈ Elow, ρ h + ∑ h ∈ Ehigh, ρ h) := by
  classical
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have h1 : ∑ g ∈ S, ρ g * f g ≤ ∑ g ∈ Slow ∪ Shigh, ρ g * f g :=
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun g _ _ => mul_nonneg (hρ0 g) (hf0 g))
  have h2 : ∑ g ∈ Slow ∪ Shigh, ρ g * f g ≤ ∑ g ∈ Slow, ρ g * f g + ∑ g ∈ Shigh, ρ g * f g :=
    by
    have h := Finset.sum_union_inter (s₁ := Slow) (s₂ := Shigh) (f := fun g => ρ g * f g)
    have h0 : 0 ≤ ∑ g ∈ Slow ∩ Shigh, ρ g * f g :=
      Finset.sum_nonneg fun g _ => mul_nonneg (hρ0 g) (hf0 g)
    linarith
  have hsl := shift_avg Slow Elow v T hT ρ f hρm hρ0 hf0 hlow
  have hsh := shift_avg Shigh Ehigh (-v) T hT ρ f
    (fun h t ht => by simpa [sub_neg_eq_add] using hρp h t ht) hρ0 hf0
    (fun g hg t ht => by simpa [sub_eq_add_neg] using hhigh g hg t ht)
  have e1 : (1 / (T : ℝ)) * ∑ h ∈ Elow, ρ h * ∑ t ∈ Finset.range T, f (h - t • v) ≤
      C * ν * ∑ h ∈ Elow, ρ h := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    by_cases hz : ρ h = 0
    · rw [hz]; simp
    have := mul_le_mul_of_nonneg_left (hAPlow h hh hz) (hρ0 h)
    have e : (1 / (T : ℝ)) * (ρ h * ∑ t ∈ Finset.range T, f (h - t • v)) =
        (ρ h * ∑ t ∈ Finset.range T, f (h - t • v)) / T := by ring
    rw [e, div_le_iff₀ hTpos]
    nlinarith
  have e2 : (1 / (T : ℝ)) * ∑ h ∈ Ehigh, ρ h * ∑ t ∈ Finset.range T, f (h - t • (-v)) ≤
      C * ν * ∑ h ∈ Ehigh, ρ h := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    have hh' : ∑ t ∈ Finset.range T, f (h - t • (-v)) = ∑ t ∈ Finset.range T, f (h + t • v) :=
      Finset.sum_congr rfl fun t _ => by simp [sub_neg_eq_add]
    rw [hh']
    by_cases hz : ρ h = 0
    · rw [hz]; simp
    have := mul_le_mul_of_nonneg_left (hAPhigh h hh hz) (hρ0 h)
    have e : (1 / (T : ℝ)) * (ρ h * ∑ t ∈ Finset.range T, f (h + t • v)) =
        (ρ h * ∑ t ∈ Finset.range T, f (h + t • v)) / T := by ring
    rw [e, div_le_iff₀ hTpos]
    nlinarith
  linarith

namespace Params

variable (P : Params)

open Classical in
/-- `ρ_{a,b}(g) = w̃(z_{a,b}(g)) · 1[q₀ ∣ a g₁ − b g₀]`: `Y_{a,b}` without the indicator `q₀ ∤ g₀g₁`
(it is invariant under translations of `g` by `(a', b')` with `q₀ ∣ a b' − a' b`). -/
noncomputable def Rho (q : ℕ) (s : ℕ × ℕ) (w : ℤ × ℤ) (g : ℕ × ℕ) : ℝ :=
  if (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 then
    (wt (P.tbar q s w).2 (P.tbar q s w).1 (zab g.1 g.2 q w) : ℝ) else 0

theorem Rho_nonneg (q : ℕ) (s : ℕ × ℕ) (w : ℤ × ℤ) (g : ℕ × ℕ) : 0 ≤ P.Rho q s w g := by
  unfold Rho
  split_ifs
  · exact (Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _)
  · exact le_rfl

theorem Yab_le_Rho (q : ℕ) (s : ℕ × ℕ) (w : ℤ × ℤ) (g : ℕ × ℕ) : P.Yab q s w g ≤ P.Rho q s w g := by
  unfold Yab Rho
  by_cases h : ¬ q ∣ g.1 * g.2 ∧ (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1
  · rw [ite_eq_left h, ite_eq_left h.2]
  · rw [ite_eq_right h]
    exact P.Rho_nonneg q s w g |> fun h0 => by unfold Rho at h0; exact h0

end Params

/-- The tuned pair of a point of `B*` is in the range of `wt_le_one`. -/
theorem tbar_bounds {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bstar q s) :
    2 ^ 100 ≤ (P.tbar q s w).2 ∧ 10 ≤ (P.tbar q s w).1 := by
  obtain ⟨g', hgs, hg0, hg0', hg1, hg1'⟩ := Params.exists_mem_subBlock hP hL hs
  obtain ⟨-, hadm, -, -⟩ := hs
  simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
  obtain ⟨⟨⟨hq1, hq2⟩, hqp⟩, -, -⟩ := hadm
  have hqtop : P.Q0 < 2 * q := by omega
  have hw' := Finset.mem_filter.1 hw
  have e := (hw'.2.2.2.2 g' hgs).symm
  have hT := Params.rat_case hP hL hqtop hq2 hw'.1 hg0 hg0' hg1 hg1'
  have hb := hT.bounds hP hL
  rw [e]; exact hb

theorem Params.Rho_le_one {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bstar q s) (g : ℕ × ℕ) :
    P.Rho q s w g ≤ 1 := by
  obtain ⟨hy, hu⟩ := tbar_bounds hP hL hs hw
  unfold Params.Rho
  split_ifs
  · exact ((Rat.cast_le (K := ℝ)).2 (wt_le_one hy hu _)).trans_eq Rat.cast_one
  · exact zero_le_one

/-- For `q ∤ g₀` and `q ∤ b`, `ρ = Y`. -/
theorem Params.Rho_eq_Yab {P : Params} {q : ℕ} (hqp : q.Prime) (s : ℕ × ℕ) {w : ℤ × ℤ}
    (hb : ¬ (q : ℤ) ∣ w.2) (g : ℕ × ℕ) (hg0 : ¬ q ∣ g.1) : P.Rho q s w g = P.Yab q s w g := by
  unfold Params.Rho Params.Yab
  by_cases h : (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1
  · have hc : ¬ q ∣ g.1 * g.2 := by
      intro hd
      rcases (Nat.Prime.dvd_mul hqp).1 hd with h1 | h1
      · exact hg0 h1
      · have h2 : (q : ℤ) ∣ w.2 * g.1 := by
          have h3 : (q : ℤ) ∣ w.1 * g.2 := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.2 h1) _
          have := dvd_sub h3 h
          have e : w.1 * (g.2 : ℤ) - (w.1 * g.2 - w.2 * g.1) = w.2 * g.1 := by ring
          rwa [e] at this
        have hqz := Nat.prime_iff_prime_int.1 hqp
        rcases hqz.dvd_or_dvd h2 with h4 | h4
        · exact hb h4
        · exact hg0 (Int.natCast_dvd_natCast.1 h4)
    rw [ite_eq_left h, ite_eq_left ⟨hc, h⟩]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.2)]

open Classical in
/-- Generic trivial column bound: a function `≤ 1` supported on the valid
`g₁` (`q₀ ∣ a g₁ − b g₀`) sums to at most `2|I^{(s₁)}|/q₀` over `I^{(s₁)}`
(for `w ∈ B_{q₀}`; `col_trivial_gen` is the case `w ∈ B*`). -/
theorem col_trivial_Bq {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) (g0 : ℕ) (F : ℕ → ℝ)
    (hF1 : ∀ g1, F g1 ≤ 1)
    (hFV : ∀ g1 : ℕ, ¬ (q : ℤ) ∣ w.1 * (g1 : ℤ) - w.2 * (g0 : ℤ) → F g1 = 0) :
    ∑ g1 ∈ P.block s.2, F g1 ≤ 2 * ((P.block s.2).card : ℝ) / q := by
  classical
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hQ3 := Params.Q0_cube_le hP hL
  have hq3 : q * q * q ≤ (P.G + 1) / P.nG :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2) (le_trans (le_of_eq (by ring)) hQ3)
  have hcardD : (P.G + 1) / P.nG ≤ (P.block s.2).card := Params.block_card_ge hs2
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hw1pos : 0 < w.1 := by
    have : (0 : ℝ) < (w.1 : ℝ) := by linarith
    exact_mod_cast this
  have hwq1 : w.1 < (q : ℤ) := by
    have : (w.1 : ℝ) < q := by linarith
    exact_mod_cast this
  have ha : ¬ (q : ℤ) ∣ w.1 := fun h => absurd (Int.le_of_dvd hw1pos h) (not_le.2 hwq1)
  set V := (P.block s.2).filter (fun g1 : ℕ => (q : ℤ) ∣ w.1 * (g1 : ℤ) - w.2 * (g0 : ℤ)) with hV
  have hsumV : ∑ g1 ∈ P.block s.2, F g1 = ∑ g1 ∈ V, F g1 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro g1 hg1 hn
    exact hFV g1 (fun h => hn (Finset.mem_filter.2 ⟨hg1, h⟩))
  have hKq : (q : ℝ) ≤ ((P.block s.2).card : ℝ) := by
    have : q ≤ (P.block s.2).card := by
      have h1 : q ≤ q * q * q := by
        have : 1 ≤ q * q := Nat.one_le_iff_ne_zero.2 (by have := hqp.pos; positivity)
        calc q = q * 1 := by ring
          _ ≤ q * (q * q) := Nat.mul_le_mul_left q this
          _ = q * q * q := by ring
      exact h1.trans (hq3.trans hcardD)
    exact_mod_cast this
  rcases V.eq_empty_or_nonempty with hVe | ⟨x, hx⟩
  · rw [hsumV, hVe, Finset.sum_empty]
    positivity
  · have hVcls : V ⊆ (P.block s.2).filter (fun y => (y : ZMod q) = (x : ZMod q)) := by
      intro y hy
      obtain ⟨hyb, hyd⟩ := Finset.mem_filter.1 hy
      refine Finset.mem_filter.2 ⟨hyb, ?_⟩
      obtain ⟨hxb, hxd⟩ := Finset.mem_filter.1 hx
      haveI := Fact.mk hqp
      have h1 : (q : ℤ) ∣ w.1 * ((y : ℤ) - x) := by
        have e : w.1 * ((y : ℤ) - x) = (w.1 * y - w.2 * g0) - (w.1 * x - w.2 * g0) := by ring
        rw [e]; exact dvd_sub hyd hxd
      have hqz := Nat.prime_iff_prime_int.1 hqp
      rcases hqz.dvd_or_dvd h1 with h | h
      · exact absurd h ha
      · have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 h
        push_cast at h2
        exact sub_eq_zero.1 h2
    have hdiam : ∀ x ∈ P.block s.2, ∀ y ∈ P.block s.2, y ≤ x → x - y ≤ (P.G + 1) / P.nG :=
      fun x hx y hy hxy => Params.block_diam hx hy hxy
    have hVc : V.card ≤ (P.G + 1) / P.nG / q + 1 :=
      (Finset.card_le_card hVcls).trans (Params.card_class_le hqp.pos hdiam _)
    have h1 : ∑ g1 ∈ V, F g1 ≤ (V.card : ℝ) := by
      have := Finset.sum_le_card_nsmul V F 1 (fun g1 _ => hF1 g1)
      simpa using this
    have h2 : (V.card : ℝ) ≤ (((P.G + 1) / P.nG / q : ℕ) : ℝ) + 1 := by exact_mod_cast hVc
    have h3 : (((P.G + 1) / P.nG / q : ℕ) : ℝ) ≤ (((P.G + 1) / P.nG : ℕ) : ℝ) / q :=
      Nat.cast_div_le
    have h4 : (((P.G + 1) / P.nG : ℕ) : ℝ) ≤ ((P.block s.2).card : ℝ) := by exact_mod_cast hcardD
    have h6 : (1 : ℝ) ≤ ((P.block s.2).card : ℝ) / q := by
      rw [le_div_iff₀ hq0]; linarith
    have h7 : (((P.G + 1) / P.nG : ℕ) : ℝ) / q ≤ ((P.block s.2).card : ℝ) / q :=
      div_le_div_of_nonneg_right h4 hq0.le
    rw [hsumV]
    have e : 2 * ((P.block s.2).card : ℝ) / q = 2 * (((P.block s.2).card : ℝ) / q) := by ring
    rw [e]
    linarith

open Classical in
/-- Generic trivial column bound: a `[0,1]`-valued function supported on the valid
`g₁` (`q₀ ∣ a g₁ − b g₀`) sums to at most `2|I^{(s₁)}|/q₀` over `I^{(s₁)}`. -/
theorem col_trivial_gen {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) {w : ℤ × ℤ} (hw : w ∈ P.Bstar q s) (g0 : ℕ) (F : ℕ → ℝ)
    (hF1 : ∀ g1, F g1 ≤ 1) (_hF0 : ∀ g1, 0 ≤ F g1)
    (hFV : ∀ g1 : ℕ, ¬ (q : ℤ) ∣ w.1 * (g1 : ℤ) - w.2 * (g0 : ℤ) → F g1 = 0) :
    ∑ g1 ∈ P.block s.2, F g1 ≤ 2 * ((P.block s.2).card : ℝ) / q :=
  col_trivial_Bq hP hL hs (Finset.mem_filter.1 hw).1 g0 F hF1 hFV

open Classical in
/-- **L4.3 depth-3 leaf (`ν` comparability on `B*`)** (PDF p. 33, Lemma 3.5(3)): for
`(a, b), (a', b') ∈ B*`, `ν_{a',b'} ≤ (ln N)^5 ν_{a,b}`: `nu_tuned_le_log_pow_mul` with
`k = J`, `X = z̄_{a,b}`, `X' = z̄_{a',b'}` (`zbar_facts`), and `|ln z̄' − ln z̄| ≤ ln 8 ≤ Υ`, since
`E G/(4q) ≤ z̄ ≤ 2 E G/q`. -/
theorem nu_comp (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∀ w' ∈ P.Bstar q s,
      P.nuB q s w' ≤ (log (P.N : ℝ)) ^ 5 * P.nuB q s w := by
  have H := (nu_tuned_le_log_pow_mul hC.pnt hC.brunTitchmarsh).and Params.evLargeN
  refine H.mono fun P hP ⟨hcomp, hL⟩ => ?_
  intro q s hs w hw w' hw'
  obtain ⟨hT, hBX, hXN, hlow, hup, hnd⟩ := zbar_facts hP hL hs (Finset.mem_filter.1 hw).1
  obtain ⟨hT', hBX', hXN', hlow', hup', hnd'⟩ := zbar_facts hP hL hs (Finset.mem_filter.1 hw').1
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


/-- Re-indexing of an arithmetic progression of length `2R+1` as a symmetric window:
`∑_{t<2R+1} F(z − tδ) = ∑_{|t'| ≤ R} F(z_c + t'·|δ|)` with `z_c = z − Rδ`. -/
theorem sum_range_AP (F : ℤ → ℝ) (z δ : ℤ) (R : ℕ) :
    ∑ t ∈ Finset.range (2 * R + 1), F (z - t * δ) =
      ∑ t ∈ Finset.Icc (-(R : ℤ)) R, F ((z - R * δ) + (δ.natAbs : ℤ) * t) := by
  rcases le_or_gt 0 δ with hδ | hδ
  · have habs : (δ.natAbs : ℤ) = δ := Int.natAbs_of_nonneg hδ
    rw [habs]
    refine Finset.sum_bij (fun t _ => (R : ℤ) - t) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_range] at ht
      simp only [Finset.mem_Icc]; omega
    · intro a _ b _ h; (try simp only at h); omega
    · intro t' ht'
      simp only [Finset.mem_Icc] at ht'
      refine ⟨(R - t').toNat, ?_, ?_⟩
      · simp only [Finset.mem_range]; omega
      · (try simp only); omega
    · intro t _; congr 1; ring
  · have habs : (δ.natAbs : ℤ) = -δ := Int.ofNat_natAbs_of_nonpos hδ.le
    rw [habs]
    refine Finset.sum_bij (fun t _ => (t : ℤ) - R) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_range] at ht
      simp only [Finset.mem_Icc]; omega
    · intro a _ b _ h; (try simp only at h); omega
    · intro t' ht'
      simp only [Finset.mem_Icc] at ht'
      refine ⟨(t' + R).toNat, ?_, ?_⟩
      · simp only [Finset.mem_range]; omega
      · (try simp only); omega
    · intro t _; congr 1; ring

open Classical in
/-- **Interior fibre, one line** (the per-point input of `far_pair`): for `(a,b), (a',b') ∈ B*` on
one lattice with `D = |ab' − a'b|/q₀ ≥ D_min`, and a valid `g ∈ I`, the `w̃`-sum of `z_{a,b}` along
`T = 2⌊T_min/2⌋+1` points `g − t σ (a', b')` is `≤ (1 + 4e^{−27(ln ln N)²}) T ν_{a,b}`
(`ap_window_sharp` with modulus `D`; here `H = 2D⌊T_min/2⌋ ∈ [X₀ L_N(1/3,−1/5), X₀ e^{−29(ln ln
N)²}]`
since `D_min T_min ≫ X₀ L_N(1/3,−0.2)` and `D T_min ≪ X₀ e^{−29(ln ln N)²}`). -/
theorem pair_AP (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∀ w' ∈ P.Bstar q s, (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 →
      P.Dmin q ≤ pairD q w w' → ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      ∀ g ∈ P.subBlock s, (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 →
      ∑ t ∈ Finset.range (2 * (P.Tmin q / 2) + 1),
          (wt (P.tbar q s w).2 (P.tbar q s w).1
            ((w.1 * ((g.2 : ℤ) - t * (σ * w'.2)) - w.2 * ((g.1 : ℤ) - t * (σ * w'.1))) / q) : ℝ) ≤
        (1 + 4 * exp (-27 * P.llN ^ 2)) * ((2 * (P.Tmin q / 2) + 1 : ℕ) : ℝ) * P.nuB q s w := by
  classical
  obtain ⟨N₁, h1⟩ := ap_window_sharp hC
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ N₃, fun P hP hN q s hs w hw w' hw' hcr hDm σ hσ g hg hv => ?_⟩
  have hL := h3 P hP (le_trans (le_max_right _ _) hN)
  have hap := h1 P hP (le_trans (le_max_left _ _) hN)
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith only [hE0]
  have hwB := (Finset.mem_filter.1 hw).1
  have hwB' := (Finset.mem_filter.1 hw').1
  obtain ⟨ha1, ha2, hb1, hb2⟩ := Params.box_facts hwB
  obtain ⟨ha1', ha2', hb1', hb2'⟩ := Params.box_facts hwB'
  obtain ⟨hT, hBX, hXN, hzlow, hzup, hnd⟩ := zbar_facts hP hL hs hwB
  -- constants
  obtain ⟨hGlo, hGhi, hG0⟩ := Params.G_log hP hL
  obtain ⟨hBl1, hBl2, hB0⟩ := Params.B_log hP hL
  obtain ⟨hE1', hE2', -⟩ := Params.E_log hP hL hBq hq2
  have hqtop : P.Q0 < 2 * q := by
    obtain ⟨-, hadm, -, -⟩ := hs
    simp only [Params.admPrimes, Params.halfPrimes, Finset.mem_filter, Finset.mem_Ioc] at hadm
    omega
  obtain ⟨-, hlq1, hlq2⟩ := Params.top_range hP hL hqtop hq2
  obtain ⟨-, hQ1, hQ2⟩ := Params.Q0_facts hP hL
  have hlam2 : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  have ht105 : (105 : ℝ) ≤ P.llN := hL.loglog
  have hΛ1 : (10 : ℝ) ^ 4 ≤ Lambda13 (P.N : ℝ) := hL.lam
  -- the cross determinant
  obtain ⟨δ, hδ⟩ := hcr
  have hqne : (q : ℤ) ≠ 0 := by exact_mod_cast hqp.ne_zero
  have hpD : pairD q w w' = |(δ : ℝ)| := by
    unfold pairD
    rw [hδ]; push_cast
    rw [abs_mul, abs_of_pos hq0]
    field_simp
  have hDne : δ ≠ 0 := by
    intro h0
    have : (0 : ℝ) < P.Dmin q := by
      unfold Params.Dmin
      have : 0 < (P.Efun q : ℝ) ^ 2 / q := by positivity
      exact mul_pos this (exp_pos _)
    rw [hpD, h0] at hDm
    simp at hDm
    linarith only [this, hDm]
  set D : ℕ := δ.natAbs with hDdef
  have hDr : (D : ℝ) = |(δ : ℝ)| := by
    rw [hDdef, Nat.cast_natAbs, Int.cast_abs]
  have hDpos : 0 < D := Int.natAbs_pos.2 hDne
  have hDposr : (0 : ℝ) < D := by exact_mod_cast hDpos
  have hDlow : P.Dmin q ≤ D := by rw [hDr, ← hpD]; exact hDm
  -- `D ≤ E²/(4q)`
  have hDup : (D : ℝ) * q ≤ (P.Efun q : ℝ) ^ 2 / 4 := by
    have e1 : ((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ) = q * δ := by rw [hδ]; push_cast; ring
    push_cast at e1
    have p1 : (w.1 : ℝ) * w'.2 ≤ (P.Efun q : ℝ) * (P.Efun q / 4) :=
      mul_le_mul ha2 hb2' (by linarith only [hb1', hEpos]) (by linarith only [hEpos])
    have p2 : (w.2 : ℝ) * w'.1 ≤ (P.Efun q / 4 : ℝ) * (P.Efun q) :=
      mul_le_mul hb2 ha2' (by linarith only [ha1', hEpos]) (by linarith only [hEpos])
    have p3 : 0 ≤ (w.1 : ℝ) * w'.2 := mul_nonneg (by linarith only [ha1, hEpos])
        (by linarith only [hb1', hEpos])
    have p4 : 0 ≤ (w.2 : ℝ) * w'.1 := mul_nonneg (by linarith only [hb1, hEpos])
        (by linarith only [ha1', hEpos])
    have : |(q : ℝ) * δ| ≤ (P.Efun q : ℝ) ^ 2 / 4 := by
      rw [← e1, abs_le]; constructor <;> nlinarith only [p1, p2, p3, p4]
    rw [abs_mul, abs_of_pos hq0] at this
    rw [hDr]; linarith only [this]
  -- sizes of the block and of `q`
  have hs0 := hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  obtain ⟨hqB, hq2e⟩ := Params.q_ge_exp hP hL hBq
  set d := (P.G + 1) / P.nG with hd
  have hQ3 : P.Q0 ^ 3 ≤ d := Params.Q0_cube_le hP hL
  have hqd3 : q * q * q ≤ d :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2) (le_trans (le_of_eq (by ring)) hQ3)
  have hdn : d * P.nG ≤ P.G + 1 := Nat.div_mul_le_self _ _
  have hdr : (d : ℝ) * P.nG ≤ P.G + 1 := by exact_mod_cast hdn
  have hG1 : (1 : ℝ) ≤ P.G := by
    have : 1 ≤ P.G := by
      have h1 : 2 ≤ q * q * q :=
        le_trans hqp.two_le (Nat.le_mul_of_pos_left _ (Nat.mul_pos hqp.pos hqp.pos))
      have h2 : d ≤ P.G + 1 := le_trans (Nat.le_mul_of_pos_right _ P.nG_pos) hdn
      omega
    exact_mod_cast this
  have hnGa : exp (30 * P.llN ^ 2) ≤ (P.nG : ℝ) := Params.nG_ge
  set e29 := exp (-29 * P.llN ^ 2) with he29
  have he29p : 0 < e29 := exp_pos _
  have hdup : (d : ℝ) ≤ 2 * P.G * exp (-30 * P.llN ^ 2) := by
    have h1 : (d : ℝ) * exp (30 * P.llN ^ 2) ≤ P.G + 1 :=
      le_trans (mul_le_mul_of_nonneg_left hnGa (Nat.cast_nonneg _)) hdr
    have e : exp (-30 * P.llN ^ 2) * exp (30 * P.llN ^ 2) = 1 := by rw [← exp_add]; norm_num
    have h2 : (d : ℝ) ≤ (P.G + 1) * exp (-30 * P.llN ^ 2) := by
      have e2 : exp (-30 * P.llN ^ 2) * ((d : ℝ) * exp (30 * P.llN ^ 2)) = d := by
        rw [mul_left_comm, e, mul_one]
      have := mul_le_mul_of_nonneg_left h1 (exp_pos (-30 * P.llN ^ 2)).le
      rw [e2] at this
      linarith only [this]
    linarith only [h2, mul_le_mul_of_nonneg_right (show (P.G : ℝ) + 1 ≤ 2 * P.G by linarith)
      (exp_pos (-30 * P.llN ^ 2)).le]
  -- numerics with large exponents
  have ht2 : (11025 : ℝ) ≤ P.llN ^ 2 := hL.llN_sq
  have hexp1 : ∀ x : ℝ, 1000 ≤ x → 1000 ≤ exp x := fun x hx => by
    linarith only [add_one_le_exp x, hx]
  have he30 : exp (-30 * P.llN ^ 2) ≤ e29 / 512 := by
    have h : exp (-30 * P.llN ^ 2) * 512 ≤ e29 := by
      have h2 : (512 : ℝ) ≤ exp (P.llN ^ 2) := by
        have := add_one_le_exp (P.llN ^ 2); linarith only [this, ht2]
      have e : exp (-30 * P.llN ^ 2) * exp (P.llN ^ 2) = e29 := by
        rw [he29, ← exp_add]; congr 1; ring
      have := mul_le_mul_of_nonneg_left h2 (exp_pos (-30 * P.llN ^ 2)).le
      linarith only [this, e]
    linarith only [h]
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
  have hnGb : (P.nG : ℝ) ≤ exp (30 * P.llN ^ 2 + 1) := Params.nG_le
  have hL2 : 12 * (P.nG : ℝ) * L13 P.N (-1 / 5) ≤ exp (-35 * P.llN ^ 2) * L13 P.N (-0.19) := by
    unfold L13
    have h1 : exp 11 * exp (30 * P.llN ^ 2 + 1) * exp (-1 / 5 * Lambda13 (P.N : ℝ)) ≤
        exp (-35 * P.llN ^ 2) * exp (-0.19 * Lambda13 (P.N : ℝ)) := by
      rw [← exp_add, ← exp_add, ← exp_add]
      exact exp_le_exp.2 (by nlinarith only [sq_nonneg P.llN, hL.lamll, hL.llN_ge,
                               hL.lam])
    have h2 : (12 : ℝ) ≤ exp 11 := by have := add_one_le_exp (11 : ℝ); linarith only [this]
    have h3 := mul_le_mul h2 hnGb (Nat.cast_nonneg _) (exp_pos _).le
    have h4 := mul_le_mul_of_nonneg_right h3 (exp_pos (-1 / 5 * Lambda13 (P.N : ℝ))).le
    linarith only [h1, h3, h4]
  -- `X = E G / q`
  set X : ℝ := (P.Efun q : ℝ) * P.G / q with hX
  have hXpos : 0 < X := by positivity
  have hzlow' : X / 4 ≤ ((P.zbar q s w : ℚ) : ℝ) := by
    have : (P.Efun q : ℝ) * P.G / (4 * q) = X / 4 := by rw [hX]; field_simp
    linarith only [this, hzlow]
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
  set Xd : ℝ := (P.Efun q : ℝ) * d / q with hXd
  have hXXd : X ≤ 2 * P.nG * Xd := by
    have : X = (P.Efun q : ℝ) * P.G / q := rfl
    rw [this, hXd]
    have h := mul_le_mul_of_nonneg_left hGnd hEpos.le
    rw [div_le_iff₀ hq0]
    have e : 2 * (P.nG : ℝ) * ((P.Efun q : ℝ) * d / q) * q = 2 * P.nG * ((P.Efun q : ℝ) * d) := by
      field_simp
    rw [e]; linarith only [h]
  have hzup' : ((P.zbar q s w : ℚ) : ℝ) ≤ 2 * X := by
    have : 2 * (P.Efun q : ℝ) * P.G / q = 2 * X := by rw [hX]; ring
    linarith only [this, hzup]
  -- `E ≤ e29 G / 1000`
  have hEG : 1000 * (P.Efun q : ℝ) ≤ e29 * P.G := by
    have h1 : exp 2001 ≤ exp (-29 * P.llN ^ 2 + (36 * Lambda13 (P.N : ℝ) - 40)) :=
      exp_le_exp.2 (by linarith only [hlam2, ht105, sq_nonneg P.llN])
    have h2 : (2001 : ℝ) ≤ exp 2001 := by
      have := add_one_le_exp (2001 : ℝ); linarith only [this]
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
  -- the point `g` and the value `z`
  obtain ⟨hg1, hg2⟩ := Finset.mem_product.1 hg
  have hg1b : P.blockStart s.1 ≤ g.1 ∧ g.1 ≤ P.blockStart s.1 + d := P.blockStart_le_of_mem hg1
  have hg2b : P.blockStart s.2 ≤ g.2 ∧ g.2 ≤ P.blockStart s.2 + d := P.blockStart_le_of_mem hg2
  obtain ⟨z, hz⟩ := hv
  have hzr : (q : ℝ) * z = (w.1 : ℝ) * g.2 - (w.2 : ℝ) * g.1 := by
    have := congrArg (fun x : ℤ => (x : ℝ)) hz
    push_cast at this; linarith only [this]
  have ezb : ((P.zbar q s w : ℚ) : ℝ) =
      ((w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1) / q := by
    unfold Params.zbar zrat
    first | (push_cast; done) | (push_cast; ring)
  set zb : ℝ := ((P.zbar q s w : ℚ) : ℝ) with hzb
  have hqzb : (q : ℝ) * zb = (w.1 : ℝ) * P.blockStart s.2 - (w.2 : ℝ) * P.blockStart s.1 := by
    rw [ezb]; field_simp
  have hg1r : (P.blockStart s.1 : ℝ) ≤ g.1 ∧ (g.1 : ℝ) ≤ P.blockStart s.1 + d := by
    exact ⟨by exact_mod_cast hg1b.1, by exact_mod_cast hg1b.2⟩
  have hg2r : (P.blockStart s.2 : ℝ) ≤ g.2 ∧ (g.2 : ℝ) ≤ P.blockStart s.2 + d := by
    exact ⟨by exact_mod_cast hg2b.1, by exact_mod_cast hg2b.2⟩
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hzz : |(z : ℝ) - zb| ≤ 2 * X * exp (-30 * P.llN ^ 2) := by
    have hq' : (q : ℝ) * ((z : ℝ) - zb) =
        (w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) - (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1) :=
            by
      linarith only [hzr, hqzb]
    have h1 : (w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) ≤ P.Efun q * d :=
      mul_le_mul ha2 (by linarith only [hg2r.2]) (by linarith only [hg2r.1])
        (by linarith only [hEpos])
    have h2 : (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1) ≤ P.Efun q * d :=
      mul_le_mul (by linarith only [hb2, hEpos]) (by linarith only [hg1r.2])
        (by linarith only [hg1r.1]) (by linarith only [hEpos])
    have h3 : 0 ≤ (w.1 : ℝ) * ((g.2 : ℝ) - P.blockStart s.2) :=
      mul_nonneg (by linarith only [ha1, hEpos]) (by linarith only [hg2r.1])
    have h4 : 0 ≤ (w.2 : ℝ) * ((g.1 : ℝ) - P.blockStart s.1) :=
      mul_nonneg (by linarith only [hb1, hEpos]) (by linarith only [hg1r.1])
    have h5 : |(q : ℝ) * ((z : ℝ) - zb)| ≤ P.Efun q * d := by
      rw [hq', abs_le]; constructor <;> linarith only [h1, h2, h3, h4]
    rw [abs_mul, abs_of_pos hq0] at h5
    have h6 : (P.Efun q : ℝ) * d ≤ (P.Efun q : ℝ) * (2 * P.G * exp (-30 * P.llN ^ 2)) :=
      mul_le_mul_of_nonneg_left hdup hEpos.le
    have h7 : (q : ℝ) * (2 * X * exp (-30 * P.llN ^ 2)) =
        (P.Efun q : ℝ) * (2 * P.G * exp (-30 * P.llN ^ 2)) := by
      rw [hX]; field_simp
    have : (q : ℝ) * |(z : ℝ) - zb| ≤ (q : ℝ) * (2 * X * exp (-30 * P.llN ^ 2)) := by
      rw [h7]; linarith only [h5, h6]
    exact le_of_mul_le_mul_left this hq0
  -- the progression
  set R := P.Tmin q / 2 with hR
  set δ' : ℤ := σ * δ with hδ'
  have hδ'abs : δ'.natAbs = D := by
    rw [hδ', Int.natAbs_mul]
    rcases hσ with h | h <;> simp [h, hDdef]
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
    linarith only [this, hG1]
  have hRle : (R : ℝ) ≤ (P.Tmin q : ℝ) / 2 := by
    have := Nat.cast_div_le (α := ℝ) (m := P.Tmin q) (n := 2)
    simpa [hR] using this
  have hRge : (P.Tmin q : ℝ) - 1 ≤ 2 * R := by
    have : P.Tmin q ≤ 2 * (P.Tmin q / 2) + 1 := by omega
    have h' : (P.Tmin q : ℝ) ≤ 2 * R + 1 := by exact_mod_cast this
    linarith only [h']
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hEq' : (P.Efun q : ℝ) * P.G = X * q := by rw [hX]; field_simp
  -- `R D ≤ e29 X / 256`
  have hRD : (R : ℝ) * D ≤ e29 * X / 128 := by
    have h1 : (R : ℝ) * D * q ≤ (P.Tmin q / 2 : ℝ) * ((P.Efun q : ℝ) ^ 2 / 4) := by
      have := mul_le_mul hRle hDup (by positivity) (by positivity)
      calc (R : ℝ) * D * q = R * (D * q) := by ring
        _ ≤ _ := this
    have h2 : (P.Tmin q / 2 : ℝ) * ((P.Efun q : ℝ) ^ 2 / 4) ≤
        (L13 P.N (-0.19) * d / P.Efun q + 1) * ((P.Efun q : ℝ) ^ 2 / 8) := by
      have := mul_le_mul_of_nonneg_right hTr1 (show (0 : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / 8 by positivity)
      linarith only [this]
    have h3 : (L13 P.N (-0.19) * d / P.Efun q + 1) * ((P.Efun q : ℝ) ^ 2 / 8) =
        L13 P.N (-0.19) * d * P.Efun q / 8 + (P.Efun q : ℝ) ^ 2 / 8 := by
      field_simp
    have h4 : L13 P.N (-0.19) * d * P.Efun q / 8 ≤ e29 / 64 * (2 * P.G) * P.Efun q / 8 := by
      have h0 : L13 P.N (-0.19) * d ≤ e29 / 64 * (2 * P.G) :=
        mul_le_mul hL190 hd2G (Nat.cast_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_right h0 hEpos.le
      linarith only [this]
    have h5 : (P.Efun q : ℝ) ^ 2 / 8 ≤ (P.Efun q : ℝ) * (e29 * P.G) / 8000 := by
      have := mul_le_mul_of_nonneg_left hEG hEpos.le
      nlinarith only [this]
    have h6 : (R : ℝ) * D * q ≤ e29 * X / 128 * q := by
      have hEGX : e29 * ((P.Efun q : ℝ) * P.G) = e29 * (X * q) := by rw [hEq']
      have hpos : 0 < e29 * ((P.Efun q : ℝ) * P.G) :=
        mul_pos he29p (by rw [hEq']; exact mul_pos hXpos hq0)
      nlinarith only [h1, h2, h3, h4, h5, hEGX, hpos]
    exact le_of_mul_le_mul_right h6 hq0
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
  have he1 : e29 ≤ 1 := by rw [he29]; exact exp_le_one_iff.2 (by nlinarith only [sq_nonneg P.llN])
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
  have htb : P.tbar q s w = P.tuned (P.zbar q s w) P.J := rfl
  obtain ⟨hu1, hu2, -, -, hy3, hy4, hu4, hlog, hpow⟩ := hT
  rw [← htb] at hu1 hu2 hy3 hy4 hu4 hlog hpow
  obtain ⟨hybd, hubd⟩ := tbar_bounds hP hL hs0 hw
  set y := (P.tbar q s w).2 with hy
  set u := (P.tbar q s w).1 with hu
  have hU := hL.U
  have hAdm : P.Admissible y u := ⟨hy3, hy4, hu1, hu2, by linarith only [hu4], hpow⟩
  have hy1 : (1 : ℝ) ≤ y := by
    have : 1 ≤ y := le_trans (Nat.one_le_two_pow) hybd
    exact_mod_cast this
  have hu10 : (10 : ℝ) ≤ u := by exact_mod_cast hubd
  -- logarithmic condition at the centre
  have hlogc : |4 * (u : ℝ) * (Real.log y - κ0) - Real.log z0| ≤ 1 := by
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
  have hDN : D ≤ P.N := by
    have h1 : (D : ℝ) ≤ q := by
      have h7 : (P.Efun q : ℝ) ≤ q := hEq.le
      have h8 := pow_le_pow_left₀ hEpos.le h7 2
      refine le_of_mul_le_mul_right ?_ hq0
      linarith only [hDup, h8, sq_nonneg (q : ℝ)]
    have h2 : D ≤ q := by exact_mod_cast h1
    exact h2.trans (hq2.trans Params.Q0_le_N)
  have hωD : (omega D : ℝ) ≤ 2 * Real.log P.N := omega_le_two_log hDpos hDN
  have hDexp : (D : ℝ) ≤ exp (4 * Lambda13 (P.N : ℝ) + 4) := by
    have hEle : (P.Efun q : ℝ) ≤ exp (Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2) :=
      calc (P.Efun q : ℝ) = exp (Real.log (P.Efun q : ℝ)) := (exp_log hEpos).symm
        _ ≤ _ := exp_le_exp.2 hE2'
    have hE2 : (P.Efun q : ℝ) ^ 2 ≤ q * exp (4 * Lambda13 (P.N : ℝ) + 4) := by
      have h1 := pow_le_pow_left₀ hEpos.le hEle 2
      have h2 : exp (Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2) ^ 2 =
          q * exp (4 * Lambda13 (P.N : ℝ) + 4) := by
        rw [sq, ← exp_add]
        have : Real.log q / 2 + 2 * Lambda13 (P.N : ℝ) + 2 + (Real.log q / 2 + 2 *
            Lambda13 (P.N : ℝ) + 2)
            = Real.log q + (4 * Lambda13 (P.N : ℝ) + 4) := by ring
        rw [this, exp_add, exp_log hq0]
      linarith only [h1, h2]
    have h3 : (D : ℝ) * q ≤ q * exp (4 * Lambda13 (P.N : ℝ) + 4) := by
      linarith only [hDup, hE2, mul_pos hq0 (exp_pos (4 * Lambda13 (P.N : ℝ) + 4))]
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
          rw [← Real.rpow_mul hB0.le] <;> norm_num
      _ ≤ (y : ℝ) ^ ((3 : ℝ) / 10) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hy3 (by norm_num)
  have hgcd : (Nat.gcd z0 D : ℝ) ≤ (y : ℝ) ^ ((3 : ℝ) / 10) :=
    le_trans (by exact_mod_cast Nat.le_of_dvd hDpos (Nat.gcd_dvd_right z0 D)) hDy
  have hyy0 : (0 : ℝ) < y := by linarith only [hy1]
  have hQAP : D ≤ QAP y u := by
    unfold QAP x1
    apply Nat.le_floor
    refine hDy.trans ?_
    have e : ((y ^ u : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * (y : ℝ) ^ (-(1 : ℝ) / 16) =
        (y : ℝ) ^ ((u : ℝ) / 2 - 1 / 16) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hyy0.le,
        ← Real.rpow_add hyy0]
      congr 1; ring
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hy1 (by linarith only [hu10])
  have hFb : ∀ f ∈ Fbad P.N y u, ¬ f ∣ D := by
    intro f hf hfd
    have hf1 := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hf).1).1
    have hfD : f ≤ D := Nat.le_of_dvd hDpos hfd
    have hDfl : D ≤ ⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊ := by
      apply Nat.le_floor
      refine hDy.trans (Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num))
    omega
  -- the window
  have hLq : 8 ≤ L13 P.N (-0.19) * exp (36 * Lambda13 (P.N : ℝ) - 40) := by
    unfold L13; rw [← exp_add]
    have := add_one_le_exp (-0.19 * Lambda13 (P.N : ℝ) + (36 * Lambda13 (P.N : ℝ) - 40))
    linarith only [this, hL.lam]
  have hGq : (q : ℝ) * q * q ≤ P.G + 1 := by
    have : q * q * q ≤ P.G + 1 := hqd3.trans (le_trans (Nat.le_mul_of_pos_right _ P.nG_pos) hdn)
    exact_mod_cast this
  have hq1r : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
  have hqqq : (8 : ℝ) ≤ (q : ℝ) * q * q := by
    have h2 : (4 : ℝ) ≤ q * q := by nlinarith only [hq1r]
    have := mul_le_mul h2 hq1r (by norm_num) (by positivity)
    linarith only [this]
  have hG2 : (q : ℝ) * q * q / 2 ≤ P.G := by linarith only [hGq, hG1]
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
  have hX_Dmin : P.Dmin q * (L13 P.N (-0.19) * d / P.Efun q) =
      exp (-35 * P.llN ^ 2) * L13 P.N (-0.19) * Xd := by
    unfold Params.Dmin; rw [hXd]; field_simp
  have h2R : (P.Tmin q : ℝ) / 2 ≤ 2 * R := by linarith only [hRge, hTmin4]
  have hDR : exp (-35 * P.llN ^ 2) * L13 P.N (-0.19) * Xd / 2 ≤ 2 * D * R := by
    have h1 : P.Dmin q * (L13 P.N (-0.19) * d / P.Efun q) ≤ D * P.Tmin q :=
      mul_le_mul hDlow hTr0 (by positivity) hDposr.le
    have h2 : (D : ℝ) * (P.Tmin q / 2) ≤ D * (2 * R) := mul_le_mul_of_nonneg_left h2R hDposr.le
    linarith only [h1, h2, hX_Dmin]
  have hXd0 : 0 ≤ Xd := by rw [hXd]; positivity
  have hzcDR : ((z0 : ℝ) - D * R) * L13 P.N (-1 / 5) ≤ 2 * (D : ℝ) * R := by
    have hL15 : 0 ≤ L13 P.N (-1 / 5) := by unfold L13; positivity
    have h1 : ((z0 : ℝ) - D * R) * L13 P.N (-1 / 5) ≤ (3 * X) * L13 P.N (-1 / 5) := by
      refine mul_le_mul_of_nonneg_right ?_ hL15
      have : 0 ≤ (D : ℝ) * R := by positivity
      rw [hz0R]; linarith only [hzcup, this]
    have h2 : (3 * X) * L13 P.N (-1 / 5) ≤ exp (-35 * P.llN ^ 2) * L13 P.N (-0.19) * Xd / 2 := by
      have h3 := mul_le_mul_of_nonneg_right hXXd hL15
      have h4 := mul_le_mul_of_nonneg_left hL2 hXd0
      linarith only [h3, h4]
    linarith only [h1, h2, hDR]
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
      have hEGX : (P.Efun q : ℝ) * P.G = X * q := hEq'
      have h7 : e29 * ((P.Efun q : ℝ) * P.G) = e29 * (X * q) := by rw [hEGX]
      linarith only [h1, h3, h4, h5, h7, mul_nonneg he29p.le (mul_nonneg hEpos.le hG0.le)]
    exact le_of_mul_le_mul_right h6 hq0
  have hzcUp : 2 * (D : ℝ) * R ≤ ((z0 : ℝ) - D * R) * e29 := by
    have h1 : 2 * (D : ℝ) * R ≤ D * P.Tmin q := by
      have := mul_le_mul_of_nonneg_left hRle hDposr.le
      linarith only [this]
    have h2 : (D : ℝ) * R ≤ e29 * X / 128 := by linarith only [hRD]
    have h3 : X / 16 ≤ (z0 : ℝ) - D * R := by
      rw [hz0R]
      linarith only [hzcpos, h2, mul_le_mul_of_nonneg_right he1 hXpos.le, hXpos]
    have h4 := mul_le_mul_of_nonneg_right h3 he29p.le
    linarith only [h2, h4, mul_pos he29p hXpos]
  -- apply the progression lemma
  have key := hap y u z0 R D zb hAdm hz0pos hlogc hωD hgcd hQAP hFb hzcDR hzcUp hdist
  -- re-index the sum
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
  have hnu : P.nuB q s w = nu zb y u := rfl
  obtain ⟨-, hk2⟩ := abs_le.1 key
  have hcast : ((2 * (P.Tmin q / 2) + 1 : ℕ) : ℝ) = 2 * (R : ℝ) + 1 := by push_cast; ring
  show ∑ t ∈ Finset.range (2 * R + 1), _ ≤ _
  rw [hsum, hcast, hnu]
  linarith only [hk2]


namespace Params

variable {P : Params}

/-- The blocks are at least `D = ⌊(G+1)/M_G⌋` apart: `start s + D ≤ start (s+1)`. -/
theorem blockStart_succ_ge (s : ℕ) :
    P.blockStart s + (P.G + 1) / P.nG ≤ P.blockStart (s + 1) := by
  have hn := P.nG_pos
  unfold blockStart
  have e : (s + 1) * (P.G + 1) + P.nG - 1 = (s * (P.G + 1) + P.nG - 1) + (P.G + 1) := by
    have : (s + 1) * (P.G + 1) = s * (P.G + 1) + (P.G + 1) := by ring
    rw [this]
    generalize s * (P.G + 1) = X
    omega
  rw [e]
  have h : (s * (P.G + 1) + P.nG - 1) / P.nG + (P.G + 1) / P.nG ≤
      ((s * (P.G + 1) + P.nG - 1) + (P.G + 1)) / P.nG := by
    rw [Nat.le_div_iff_mul_le hn, add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  omega

end Params

open Classical in
/-- `2 E T_min + 1 ≤ 2.01 L_N(1/3,−0.19) L_G` (`L_G = ⌊(G+1)/M_G⌋`): the boundary shifts are tiny
compared with a block. -/
theorem ET_le_d {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) :
    2 * ((P.Efun q * P.Tmin q : ℕ) : ℝ) + 1 ≤
      (201 / 100) * L13 P.N (-0.19) * (P.LG : ℝ) := by
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hQ3 : P.Q0 ^ 3 ≤ P.LG := Params.Q0_cube_le hP hL
  have hqd3 : q * q * q ≤ P.LG :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul hq2 hq2) hq2) (le_trans (le_of_eq (by ring)) hQ3)
  set ET := P.Efun q * P.Tmin q with hET
  have hTmin : (P.Tmin q : ℝ) ≤ L13 P.N (-0.19) * (P.LG : ℝ) / P.Efun q + 1 := by
    unfold Params.Tmin
    exact (Nat.ceil_lt_add_one (by unfold L13; positivity)).le
  have hETR : (ET : ℝ) ≤ L13 P.N (-0.19) * P.LG + P.Efun q := by
    have h1 := mul_le_mul_of_nonneg_left hTmin hEpos.le
    have e : (P.Efun q : ℝ) * (L13 P.N (-0.19) * P.LG / P.Efun q + 1) =
        L13 P.N (-0.19) * P.LG + P.Efun q := by field_simp
    rw [hET]; push_cast
    linarith
  obtain ⟨hBl1, -, hB0'⟩ := Params.B_log hP hL
  obtain ⟨hqB, hq2e⟩ := Params.q_ge_exp hP hL hBq
  have hL190 : 0 < L13 P.N (-0.19) := by unfold L13; positivity
  have hLq : 1000 ≤ L13 P.N (-0.19) * exp (36 * Lambda13 (P.N : ℝ) - 40) := by
    unfold L13; rw [← exp_add]
    have := add_one_le_exp (-0.19 * Lambda13 (P.N : ℝ) + (36 * Lambda13 (P.N : ℝ) - 40))
    linarith only [this, hL.lam]
  have hLd : 1000 * (P.Efun q : ℝ) ≤ L13 P.N (-0.19) * P.LG := by
    have hqdr : (q : ℝ) * q * q ≤ P.LG := by exact_mod_cast hqd3
    have h1 := mul_le_mul_of_nonneg_left hqdr hL190.le
    have h3 : 1000 ≤ L13 P.N (-0.19) * ((q : ℝ) * q) :=
      hLq.trans (mul_le_mul_of_nonneg_left hq2e hL190.le)
    have h4 := mul_le_mul_of_nonneg_right h3 hq0.le
    have h7 : (P.Efun q : ℝ) ≤ q := hEq.le
    nlinarith
  have hE1000 : (1000 : ℝ) ≤ P.Efun q := hE0
  nlinarith

open Classical in
/-- The vertical boundary strip: `g₀ ∈ I^{(s₀)}` within `E T_min` of an endpoint. -/
theorem strip_card_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} {s : ℕ × ℕ}
    (hs : P.LocalSetting q s) :
    (((P.block s.1).filter fun g0 : ℕ =>
        g0 < P.blockStart s.1 + P.Efun q * P.Tmin q ∨
          P.blockStart (s.1 + 1) ≤ g0 + P.Efun q * P.Tmin q).card : ℝ) ≤
      (201 / 100) * L13 P.N (-0.19) * ((P.block s.1).card : ℝ) := by
  have hs1 : s.1 < P.nG := hs.2.2.1
  have hDA : P.LG ≤ (P.block s.1).card := P.block_card_ge hs1
  set ET := P.Efun q * P.Tmin q with hET
  have hcnt : (((P.block s.1).filter fun g0 : ℕ =>
        g0 < P.blockStart s.1 + ET ∨ P.blockStart (s.1 + 1) ≤ g0 + ET).card) ≤ 2 * ET + 1 := by
    rw [Finset.filter_or]
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : ((P.block s.1).filter fun g0 : ℕ => g0 < P.blockStart s.1 + ET).card ≤ ET := by
      have hsub : ((P.block s.1).filter fun g0 : ℕ => g0 < P.blockStart s.1 + ET) ⊆
          Finset.Ico (P.blockStart s.1) (P.blockStart s.1 + ET) := by
        intro g hg
        obtain ⟨hgb, hgl⟩ := Finset.mem_filter.1 hg
        exact Finset.mem_Ico.2 ⟨(P.blockStart_le_of_mem hgb).1, hgl⟩
      simpa using Finset.card_le_card hsub
    have h2 : ((P.block s.1).filter fun g0 : ℕ => P.blockStart (s.1 + 1) ≤ g0 + ET).card ≤
        ET + 1 := by
      have hsucc := Params.blockStart_succ_ge (P := P) s.1
      have hsub : ((P.block s.1).filter fun g0 : ℕ => P.blockStart (s.1 + 1) ≤ g0 + ET) ⊆
          Finset.Icc (P.blockStart (s.1 + 1) - ET) (P.blockStart (s.1 + 1)) := by
        intro g hg
        obtain ⟨hgb, hgl⟩ := Finset.mem_filter.1 hg
        have := (P.blockStart_le_of_mem hgb).2
        exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      omega
    omega
  have hcntR : ((((P.block s.1).filter fun g0 : ℕ =>
        g0 < P.blockStart s.1 + ET ∨ P.blockStart (s.1 + 1) ≤ g0 + ET).card : ℕ) : ℝ) ≤
      2 * (ET : ℝ) + 1 := by exact_mod_cast hcnt
  have hfin := ET_le_d hP hL hs
  have hDr : (P.LG : ℝ) ≤ (P.block s.1).card := by exact_mod_cast hDA
  have hL190 : 0 < L13 P.N (-0.19) := by unfold L13; positivity
  calc _ ≤ 2 * (ET : ℝ) + 1 := hcntR
    _ ≤ (201 / 100) * L13 P.N (-0.19) * (P.LG : ℝ) := hfin
    _ ≤ (201 / 100) * L13 P.N (-0.19) * ((P.block s.1).card : ℝ) :=
        mul_le_mul_of_nonneg_left hDr (by positivity)

namespace Params

variable {P : Params}

/-- `I^{(s)} = [blockStart s, blockStart (s+1))`: membership from the two inequalities. -/
theorem block_mem_of_between {s x : ℕ} (hs : s < P.nG) (h1 : P.blockStart s ≤ x)
    (h2 : x < P.blockStart (s + 1)) : x ∈ P.block s := by
  have hn := P.nG_pos
  unfold blockStart at h1 h2
  have hdm0 := Nat.div_add_mod (s * (P.G + 1) + P.nG - 1) P.nG
  have hml0 := Nat.mod_lt (s * (P.G + 1) + P.nG - 1) hn
  have hdm1 := Nat.div_mul_le_self ((s + 1) * (P.G + 1) + P.nG - 1) P.nG
  generalize (s * (P.G + 1) + P.nG - 1) / P.nG = k0 at h1 hdm0
  generalize ((s + 1) * (P.G + 1) + P.nG - 1) / P.nG = k1 at h2 hdm1
  have hA : s * (P.G + 1) ≤ k0 * P.nG := by rw [mul_comm k0]; omega
  have hk0x : k0 ≤ x - P.G := by omega
  have hk1x : (x - P.G) + 1 ≤ k1 := by omega
  have hx1 : s * (P.G + 1) ≤ (x - P.G) * P.nG :=
    hA.trans (Nat.mul_le_mul_right _ hk0x)
  have hx2 : ((x - P.G) + 1) * P.nG ≤ k1 * P.nG := Nat.mul_le_mul_right _ hk1x
  have hx3 : (x - P.G) * P.nG < (s + 1) * (P.G + 1) := by
    have e : ((x - P.G) + 1) * P.nG = (x - P.G) * P.nG + P.nG := by ring
    omega
  have hs1 : (s + 1) * (P.G + 1) ≤ P.nG * (P.G + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hx4 : x - P.G < P.G + 1 := by
    refine Nat.lt_of_mul_lt_mul_right (a := P.nG) ?_
    calc (x - P.G) * P.nG < (s + 1) * (P.G + 1) := hx3
      _ ≤ P.nG * (P.G + 1) := hs1
      _ = (P.G + 1) * P.nG := by ring
  unfold block
  refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  unfold blockIdx
  exact Nat.div_eq_of_lt_le hx1 hx3

end Params


/-- **Trivial column bound**: `∑_{g₁} Y_{a,b}(g₀, g₁) ≤ 2|I^{(s₁)}|/q₀` (`Y ≤ 1` and the valid `g₁`
form one residue class mod `q₀`); the instance of `col_trivial_gen` with the `Y_{a,b}` weight. -/
theorem col_trivial : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∀ g0 ∈ P.block s.1,
      ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) ≤ 2 * ((P.block s.2).card : ℝ) / q := by
  classical
  refine Params.evLargeN.mono fun P hP hL => ?_
  intro q s hs w hw g0 _
  refine col_trivial_gen hP hL hs hw g0 (fun g1 => P.Yab q s w (g0, g1))
    (fun g1 => (Params.Yab_mem hP hL hs hw (g0, g1)).2)
    (fun g1 => (Params.Yab_mem hP hL hs hw (g0, g1)).1) ?_
  intro g1 hn
  unfold Params.Yab
  rw [ite_eq_right]
  intro h
  exact hn h.2

open Classical in
/-- **Column upper bound** with the constant `1 + 7 e^{−27(ln ln N)²}`
(the three leftover valid points and the `q`-rounding are negligible against `K ν/q`). -/
theorem col_upper_sharp (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∀ g0 ∈ P.block s.1, ¬ q ∣ g0 →
      ((Int.gcd (g0 : ℤ) w.1 : ℕ) : ℝ) ≤ (P.B : ℝ) ^ ((1 : ℝ) / 4) →
      ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) ≤
        (1 + 7 * exp (-27 * P.llN ^ 2)) * ((P.block s.2).card : ℝ) *
          (nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 / q) := by
  classical
  obtain ⟨N₂, h2⟩ := fibre_window_sharp hC
  obtain ⟨N₄, h4⟩ := mu_step_nu hC
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₂ (max N₄ N₃), fun P hP hN q s hs w hw g0 hg0m hg0q hg0gcd => ?_⟩
  have hL := h3 P hP (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hs0 := hs
  obtain ⟨-, hadm, hs1, hs2⟩ := hs
  obtain ⟨hq', hqp, hq1, hq2, hqtop, hBq, -, -, -, -, hE0, hEq, hEpos,
      hq0⟩ := Params.adm_ctx hP hL hadm
  obtain ⟨hq3, hcardD, ha, hb, c, R, m, hm, hc, hmem, hcardle, hz⟩ :=
      Params.fibre_prog hP hL hs0 hw hg0m
  have hcb : c ∈ P.block s.2 := by simpa using hmem 0 (Nat.zero_le _)
  have hwin := h2 P hP (le_trans (le_max_left _ _) hN) q s hs0 w hw
    g0 hg0m hg0q hg0gcd c R m _ hm hc hmem hz hcardle
  have hweq := Params.Yab_window_eq (P := P) (s := s) hqp hg0q hb hm hc hz
  have hνlow := h4 P hP (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)) q s hs0 w hw
  set ν := nu ((P.zbar q s w : ℚ) : ℝ) (P.tbar q s w).2 (P.tbar q s w).1 with hν
  have hν0 : 0 ≤ ν := nu_nonneg _ _ _
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have hε1 : ε ≤ 1 / 100000 := by
    have ht : (11025 : ℝ) ≤ P.llN ^ 2 := hL.llN_sq
    exact exp_le_inv_1e5 (by linarith only [hL.llN_sq])
  set K : ℝ := ((P.block s.2).card : ℝ) with hK
  have hKq3 : (q : ℝ) * q * q ≤ K := by rw [hK]; exact_mod_cast (hq3.trans hcardD)
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  -- the valid second coordinates
  set V := (P.block s.2).filter (fun g1 : ℕ => (q : ℤ) ∣ w.1 * (g1 : ℤ) - w.2 * (g0 : ℤ)) with hV
  have hsumV : ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) = ∑ g1 ∈ V, P.Yab q s w (g0, g1) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro g1 hg1 hn
    unfold Params.Yab
    rw [ite_eq_right]
    intro h
    exact hn (Finset.mem_filter.2 ⟨hg1, h.2⟩)
  set W := (Finset.range (2 * R + 1)).image (fun k => c + q * k) with hW
  have hinj : Set.InjOn (fun k => c + q * k) (Finset.range (2 * R + 1) : Set ℕ) := by
    intro x _ y _ h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_left hqp.pos (by omega)
  have hWcard : W.card = 2 * R + 1 := by
    rw [hW, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hWV : W ⊆ V := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_filter.2 ⟨hmem k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), ?_⟩
    have e : w.1 * ((c + q * k : ℕ) : ℤ) - w.2 * g0 =
        (w.1 * c - w.2 * g0) + (q : ℤ) * (w.1 * k) := by push_cast; ring
    rw [e]
    exact dvd_add hc (dvd_mul_right _ _)
  have hSigW : ∑ g1 ∈ W, P.Yab q s w (g0, g1) =
      ∑ k ∈ Finset.range (2 * R + 1), P.Yab q s w (g0, c + q * k) :=
    Finset.sum_image hinj
  have hVcls : V ⊆ (P.block s.2).filter (fun x => (x : ZMod q) = (c : ZMod q)) := by
    intro x hx
    obtain ⟨hxb, hxd⟩ := Finset.mem_filter.1 hx
    refine Finset.mem_filter.2 ⟨hxb, ?_⟩
    haveI := Fact.mk hqp
    have h1 : (q : ℤ) ∣ w.1 * ((x : ℤ) - c) := by
      have e : w.1 * ((x : ℤ) - c) = (w.1 * x - w.2 * g0) - (w.1 * c - w.2 * g0) := by ring
      rw [e]; exact dvd_sub hxd hc
    have hqz := Nat.prime_iff_prime_int.1 hqp
    rcases hqz.dvd_or_dvd h1 with h | h
    · exact absurd h ha
    · have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 h
      push_cast at h2
      exact sub_eq_zero.1 h2
  have hdiam : ∀ x ∈ P.block s.2, ∀ y ∈ P.block s.2, y ≤ x → x - y ≤ (P.G + 1) / P.nG :=
    fun x hx y hy hxy => Params.block_diam hx hy hxy
  have hVc : V.card ≤ (P.G + 1) / P.nG / q + 1 :=
    (Finset.card_le_card hVcls).trans (Params.card_class_le hqp.pos hdiam _)
  have hDq : (P.G + 1) / P.nG / q ≤ 2 * R + 3 := by
    refine Nat.div_le_of_le_mul ?_
    have := hcardD.trans hcardle
    nlinarith only [this]
  have hsd : (V \ W).card ≤ 3 := by
    have := Finset.card_sdiff_add_card_eq_card hWV
    omega
  have hYle : ∀ g1, P.Yab q s w (g0, g1) ≤ 1 := fun g1 =>
    (Params.Yab_mem hP hL hs0 hw (g0, g1)).2
  have hsdY : ∑ g1 ∈ V \ W, P.Yab q s w (g0, g1) ≤ 3 := by
    calc ∑ g1 ∈ V \ W, P.Yab q s w (g0, g1) ≤ ((V \ W).card : ℝ) := by
          have := Finset.sum_le_card_nsmul (V \ W) (fun g1 => P.Yab q s w (g0, g1)) 1
            (fun g1 _ => hYle g1)
          simpa using this
      _ ≤ 3 := by exact_mod_cast hsd
  have hsplit : ∑ g1 ∈ V, P.Yab q s w (g0, g1) =
      ∑ g1 ∈ V \ W, P.Yab q s w (g0, g1) + ∑ g1 ∈ W, P.Yab q s w (g0, g1) :=
    (Finset.sum_sdiff hWV).symm
  -- window size
  have hq2R : q * (2 * R) ≤ (P.G + 1) / P.nG := by
    have := Params.block_diam (hmem (2 * R) le_rfl) hcb (by omega)
    simpa using this
  have hqRr : (q : ℝ) * (2 * R + 1) ≤ K + q := by
    have h1 : q * (2 * R) ≤ (P.block s.2).card := hq2R.trans hcardD
    have h2 : (q : ℝ) * (2 * R) ≤ K := by rw [hK]; exact_mod_cast h1
    linarith only [h2]
  -- `q` is huge
  obtain ⟨hBl1, -, hB0'⟩ := Params.B_log hP hL
  have hlam2' : 10 ^ 5 * (P.llN + 1) ^ 2 ≤ Lambda13 (P.N : ℝ) := hL.lamloglog
  obtain ⟨hqB, hq2e⟩ := Params.q_ge_exp hP hL hBq
  have hεq2 : 2 ≤ ε * ((q : ℝ) * q) := by
    have h1 : ε * exp (36 * Lambda13 (P.N : ℝ) - 40) ≤ ε * ((q : ℝ) * q) :=
      mul_le_mul_of_nonneg_left hq2e hε0.le
    have h2 : exp 1 ≤ exp (-27 * P.llN ^ 2 + (36 * Lambda13 (P.N : ℝ) - 40)) :=
      exp_le_exp.2 (by nlinarith only [sq_nonneg P.llN, hlam2', hL.llN_ge, sq_nonneg P.llN,
                         hL.llN_ge, hL.lam, hL.lamloglog])
    rw [exp_add] at h2
    have h3 := add_one_le_exp (1 : ℝ)
    rw [← hε] at h2
    linarith only [h1, h2, h3]
  have hqε : 2 * (q : ℝ) ≤ ε * K := by
    have h1 := mul_le_mul_of_nonneg_left hKq3 hε0.le
    have h2 := mul_le_mul_of_nonneg_right hεq2 hq0.le
    linarith only [h1, h2]
  have hνq2 : 3 ≤ ε * ((q : ℝ) * q * ν) := by
    have h8 := mul_le_mul hq2e hνlow (by unfold L13; positivity) (by positivity)
    have h9 : 3 ≤ ε * (exp (36 * Lambda13 (P.N : ℝ) - 40) * L13 P.N (-0.17)) := by
      unfold L13
      rw [← exp_add]
      have h1 : exp 2 ≤ exp (-27 * P.llN ^ 2 + (36 * Lambda13 (P.N : ℝ) - 40 +
          -0.17 * Lambda13 (P.N : ℝ))) :=
        exp_le_exp.2 (by nlinarith only [sq_nonneg P.llN, hlam2', hL.llN_ge, hL.lam,
                           sq_nonneg P.llN, hL.llN_ge, hL.lam, hL.lamloglog])
      rw [exp_add, ← hε] at h1
      have h2 := add_one_le_exp (2 : ℝ)
      linarith only [h1, h2]
    have := mul_le_mul_of_nonneg_left h8 hε0.le
    linarith only [this, h9]
  have h3q : 3 * (q : ℝ) ≤ ε * (K * ν) := by
    have h1 := mul_le_mul_of_nonneg_right hνq2 hq0.le
    have h2 := mul_le_mul_of_nonneg_left hKq3 (mul_nonneg hε0.le hν0)
    nlinarith only [h1, h2]
  -- assembling
  obtain ⟨hw1, hw2⟩ := abs_le.1 hwin
  set T := ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
    (wt (P.tbar q s w).2 (P.tbar q s w).1
      ((((Params.zab g0 c q w + (m : ℤ) * R).toNat : ℕ) : ℤ) + m * t) : ℝ) with hT
  have hTle : T ≤ (1 + 4 * ε) * ((2 * (R : ℝ) + 1) * ν) := by nlinarith only [hw1, hw2]
  have hSV : ∑ g1 ∈ P.block s.2, P.Yab q s w (g0, g1) ≤ T + 3 := by
    rw [hsumV, hsplit, hSigW, ← hweq]
    linarith only [hsdY]
  have hqT : (q : ℝ) * T ≤ (1 + 4 * ε) * ν * (K + q) := by
    have h1 := mul_le_mul_of_nonneg_left hTle hq0.le
    have h2 : (q : ℝ) * ((1 + 4 * ε) * ((2 * (R : ℝ) + 1) * ν)) =
        (1 + 4 * ε) * ν * ((q : ℝ) * (2 * R + 1)) := by ring
    have h3 : (1 + 4 * ε) * ν * ((q : ℝ) * (2 * R + 1)) ≤ (1 + 4 * ε) * ν * (K + q) :=
      mul_le_mul_of_nonneg_left hqRr (by positivity)
    linarith only [h1, h2, h3]
  rw [mul_div_assoc', le_div_iff₀ hq0]
  have hε2 : 1 + 4 * ε ≤ 2 := by linarith only [hε1]
  have hA : (1 + 4 * ε) * ν ≤ 2 * ν := mul_le_mul_of_nonneg_right hε2 hν0
  have hA' := mul_le_mul_of_nonneg_right hA hq0.le
  have hB := mul_le_mul_of_nonneg_left hqε hν0
  nlinarith only [mul_le_mul_of_nonneg_right hSV hq0.le, hqT, hA', hB, h3q]

open Classical in
/-- **L4.3 depth-3 leaf (boundary strip, one pair)** (PDF p. 33): for `(a, b) ∈ B*`,
`E_I[1_{I_bdry} Y_{a,b}] ≤ 3 L_N(1/3,−0.19) ν_{a,b}/q₀`. The strip has `≤ 2 E_{q₀}T_min + 1`
values of `g₀`, a proportion `≤ 2.01 L_N(1/3,−0.19)` (`strip_card_le`, with `L_G = ⌊(G+1)/M_G⌋`);
on a good `g₀` the column sum is `≤ (1+7e^{−27(ln ln N)²})|I^{(s₁)}| ν/q₀` (`col_upper_sharp`),
the bad `g₀` (`fibre_good_g0_tiny`, a proportion `≤ e^{−Λ}`) contribute at most
`2|I^{(s₁)}|/q₀` each (`col_trivial`), and `ν ≥ L_N(1/3,−0.17)`. -/
theorem bdry_fibre (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s, ∑ g ∈ P.Ibdry q s, P.Yab q s w g ≤
      3 * L13 P.N (-0.19) * (P.subBlock s).card * (P.nuB q s w / q) := by
  classical
  have H := (((fibre_good_g0_tiny.and (col_upper_sharp hC)).and col_trivial).and
    (mu_step_nu hC)).and Params.evLargeN
  refine H.mono fun P hP hH => ?_
  obtain ⟨⟨⟨⟨hgood, hcol⟩, htriv⟩, hnu⟩, hL⟩ := hH
  intro q s hs w hw
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  obtain ⟨A', hA'sub, hA'card, hA'good⟩ := hgood q s hs w hw
  have hstripR := strip_card_le hP hL hs
  set A := P.block s.1 with hA
  set B1 := P.block s.2 with hB1
  set ν := P.nuB q s w with hν
  have hν0 : 0 ≤ ν := P.nuB_nonneg q s w
  have hνlow : L13 P.N (-0.17) ≤ ν := hnu q s hs w hw
  set K : ℝ := (B1.card : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  have hε1 : ε ≤ 1 / 100000 := by
    have ht : (11025 : ℝ) ≤ P.llN ^ 2 := hL.llN_sq
    exact exp_le_inv_1e5 (by linarith only [hL.llN_sq])
  set strip := A.filter (fun g0 : ℕ =>
    g0 < P.blockStart s.1 + P.Efun q * P.Tmin q ∨
      P.blockStart (s.1 + 1) ≤ g0 + P.Efun q * P.Tmin q) with hstrip
  have hIb : P.Ibdry q s = strip ×ˢ B1 := by
    ext g
    simp only [Params.Ibdry, Params.subBlock, Finset.mem_filter, Finset.mem_product, hstrip, hA,
        hB1]
    tauto
  have hsum : ∑ g ∈ P.Ibdry q s, P.Yab q s w g =
      ∑ g0 ∈ strip, ∑ g1 ∈ B1, P.Yab q s w (g0, g1) := by
    rw [hIb, Finset.sum_product]
  have hper : ∀ g0 ∈ strip, ∑ g1 ∈ B1, P.Yab q s w (g0, g1) ≤
      (1 + 7 * ε) * K * (ν / q) + (if g0 ∈ A' then 0 else 2 * K / q) := by
    intro g0 hg0
    have hg0A : g0 ∈ A := (Finset.mem_filter.1 hg0).1
    by_cases h : g0 ∈ A'
    · rw [ite_eq_left h, add_zero]
      obtain ⟨hq', hgcd⟩ := hA'good g0 h
      exact hcol q s hs w hw g0 hg0A hq' hgcd
    · rw [ite_eq_right h]
      have h1 := htriv q s hs w hw g0 hg0A
      have h2 : 0 ≤ (1 + 7 * ε) * K * (ν / q) := by positivity
      linarith
  have hs1 := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs1
  have hite : ∑ g0 ∈ strip, (if g0 ∈ A' then 0 else 2 * K / q) ≤
      ((A \ A').card : ℝ) * (2 * K / q) := by
    have h0 : 0 ≤ 2 * K / q := by positivity
    calc ∑ g0 ∈ strip, (if g0 ∈ A' then 0 else 2 * K / q)
        ≤ ∑ g0 ∈ A, (if g0 ∈ A' then 0 else 2 * K / q) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun g0 _ _ => by split_ifs <;> simp [h0])
      _ = ∑ g0 ∈ A \ A', (if g0 ∈ A' then 0 else 2 * K / q) +
          ∑ g0 ∈ A', (if g0 ∈ A' then 0 else 2 * K / q) := (Finset.sum_sdiff hA'sub).symm
      _ = ((A \ A').card : ℝ) * (2 * K / q) := by
          rw [Finset.sum_eq_zero (fun x hx => ite_eq_left hx), add_zero,
            Finset.sum_congr rfl (fun x hx => ite_eq_right (Finset.mem_sdiff.1 hx).2),
            Finset.sum_const, nsmul_eq_mul]
  -- the bad `g₀`
  have hBd : ((A \ A').card : ℝ) ≤ exp (-Lambda13 (P.N : ℝ)) * (A.card : ℝ) := by
    have h1 := Finset.card_sdiff_add_card_eq_card hA'sub
    have h2 : ((A \ A').card : ℝ) + A'.card = A.card := by exact_mod_cast h1
    nlinarith
  have hΛ : 10000 ≤ Lambda13 (P.N : ℝ) := by
    have := hL.lam; linarith
  have hexp : 4 * exp (-Lambda13 (P.N : ℝ)) ≤ L13 P.N (-0.19) * L13 P.N (-0.17) := by
    unfold L13
    rw [← exp_add]
    have h1 : (4 : ℝ) ≤ exp 3 := by linarith [add_one_le_exp (3 : ℝ)]
    have h2 : exp 3 * exp (-Lambda13 (P.N : ℝ)) ≤ exp (-0.19 * Lambda13 (P.N : ℝ) +
        -0.17 * Lambda13 (P.N : ℝ)) := by
      rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
    have := mul_le_mul_of_nonneg_right h1 (exp_pos (-Lambda13 (P.N : ℝ))).le
    linarith
  have hL190 : 0 < L13 P.N (-0.19) := by unfold L13; positivity
  have h2e : 4 * exp (-Lambda13 (P.N : ℝ)) ≤ L13 P.N (-0.19) * ν :=
    hexp.trans (mul_le_mul_of_nonneg_left hνlow hL190.le)
  -- assemble
  have hI : ((P.subBlock s).card : ℝ) = A.card * K := by
    unfold Params.subBlock; rw [Finset.card_product, Nat.cast_mul]
  rw [hsum, hI]
  have hAK : 0 ≤ (A.card : ℝ) * K := mul_nonneg (Nat.cast_nonneg _) hK0
  have hqν : 0 ≤ ν / q := div_nonneg hν0 hq0.le
  have t1 : (strip.card : ℝ) * ((1 + 7 * ε) * K * (ν / q)) ≤
      (201 / 100) * L13 P.N (-0.19) * A.card * ((1 + 7 * ε) * K * (ν / q)) :=
    mul_le_mul_of_nonneg_right hstripR (by positivity)
  have t2 : ((A \ A').card : ℝ) * (2 * K / q) ≤
      exp (-Lambda13 (P.N : ℝ)) * A.card * (2 * K / q) :=
    mul_le_mul_of_nonneg_right hBd (by positivity)
  have hAq : 0 ≤ (A.card : ℝ) * (K / q) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hK0 hq0.le)
  have t3 : exp (-Lambda13 (P.N : ℝ)) * A.card * (2 * K / q) ≤
      (1 / 2) * (L13 P.N (-0.19) * A.card * (K * (ν / q))) := by
    have e : exp (-Lambda13 (P.N : ℝ)) * A.card * (2 * K / q) =
        (2 * exp (-Lambda13 (P.N : ℝ))) * ((A.card : ℝ) * (K / q)) := by ring
    have e2 : (1 / 2 : ℝ) * (L13 P.N (-0.19) * A.card * (K * (ν / q))) =
        ((1 / 2) * (L13 P.N (-0.19) * ν)) * ((A.card : ℝ) * (K / q)) := by ring
    rw [e, e2]
    exact mul_le_mul_of_nonneg_right (by linarith) hAq
  have hM : 0 ≤ L13 P.N (-0.19) * A.card * (K * (ν / q)) := by positivity
  have e3 : (201 / 100) * L13 P.N (-0.19) * A.card * ((1 + 7 * ε) * K * (ν / q)) =
      (201 / 100) * (1 + 7 * ε) * (L13 P.N (-0.19) * A.card * (K * (ν / q))) := by ring
  have e4 : 3 * L13 P.N (-0.19) * ((A.card : ℝ) * K) * (ν / q) =
      3 * (L13 P.N (-0.19) * A.card * (K * (ν / q))) := by ring
  rw [e4]
  rw [e3] at t1
  have h6 := mul_le_mul_of_nonneg_right hε1 hM
  linarith [hs1, hite, t1, t2, t3, h6]

open Classical in
/-- **Total mass of `ρ_{w'}`** over `I`: `∑_{g ∈ I} ρ_{a',b'}(g) ≤ (1 + 8e^{−27(ln ln N)²}) |I|
ν'/q₀`
(sharp column bound on the good `g₀`, `col_trivial_gen` on the `≤ e^{−Λ}|I^{(s₀)}|` bad ones). -/
theorem rho_total (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bstar q s,
      ∑ g ∈ P.subBlock s, P.Rho q s w g ≤
        (1 + 8 * exp (-27 * P.llN ^ 2)) * (P.subBlock s).card * (P.nuB q s w / q) := by
  classical
  have H := (((fibre_good_g0_tiny.and (col_upper_sharp hC)).and (mu_step_nu hC)).and
    Params.evLargeN)
  refine H.mono fun P hP hH => ?_
  obtain ⟨⟨⟨hgood, hcol⟩, hnu⟩, hL⟩ := hH
  intro q s hs w hw
  obtain ⟨hqp, hq2, hBq, hEq, hE0⟩ := localSetting_facts hP hL hs
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  obtain ⟨A', hA'sub, hA'card, hA'good⟩ := hgood q s hs w hw
  set A := P.block s.1 with hA
  set B1 := P.block s.2 with hB1
  set ν := P.nuB q s w with hν
  have hν0 : 0 ≤ ν := P.nuB_nonneg q s w
  have hνlow : L13 P.N (-0.17) ≤ ν := hnu q s hs w hw
  set K : ℝ := (B1.card : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  set ε := exp (-27 * P.llN ^ 2) with hε
  have hε0 : 0 < ε := exp_pos _
  -- `b ≠ 0 mod q`
  have hw' := Finset.mem_filter.1 hw
  obtain ⟨hb1, hb2, hb3, hb4⟩ := Params.box_facts hw'.1
  have hEpos : (0 : ℝ) < P.Efun q := by linarith
  have hw2pos : 0 < w.2 := by
    have : (0 : ℝ) < (w.2 : ℝ) := by linarith
    exact_mod_cast this
  have hwq2 : w.2 < (q : ℤ) := by
    have : (w.2 : ℝ) < q := by linarith
    exact_mod_cast this
  have hb : ¬ (q : ℤ) ∣ w.2 := fun h => absurd (Int.le_of_dvd hw2pos h) (not_le.2 hwq2)
  have hsum : ∑ g ∈ P.subBlock s, P.Rho q s w g =
      ∑ g0 ∈ A, ∑ g1 ∈ B1, P.Rho q s w (g0, g1) := by
    unfold Params.subBlock; rw [Finset.sum_product]
  have hper : ∀ g0 ∈ A, ∑ g1 ∈ B1, P.Rho q s w (g0, g1) ≤
      (1 + 7 * ε) * K * (ν / q) + (if g0 ∈ A' then 0 else 2 * K / q) := by
    intro g0 hg0A
    by_cases h : g0 ∈ A'
    · rw [ite_eq_left h, add_zero]
      obtain ⟨hq', hgcd⟩ := hA'good g0 h
      calc ∑ g1 ∈ B1, P.Rho q s w (g0, g1) = ∑ g1 ∈ B1, P.Yab q s w (g0, g1) :=
            Finset.sum_congr rfl fun g1 _ => Params.Rho_eq_Yab hqp s hb (g0, g1) hq'
        _ ≤ _ := hcol q s hs w hw g0 hg0A hq' hgcd
    · rw [ite_eq_right h]
      have h1 := col_trivial_gen hP hL hs hw g0 (fun g1 => P.Rho q s w (g0, g1))
        (fun g1 => Params.Rho_le_one hP hL hs hw _) (fun g1 => P.Rho_nonneg q s w _)
        (fun g1 hn => by unfold Params.Rho; rw [ite_eq_right hn])
      have h2 : 0 ≤ (1 + 7 * ε) * K * (ν / q) := by positivity
      linarith
  rw [hsum]
  refine (Finset.sum_le_sum hper).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hite : ∑ g0 ∈ A, (if g0 ∈ A' then 0 else 2 * K / q) =
      ((A \ A').card : ℝ) * (2 * K / q) := by
    rw [← Finset.sum_sdiff hA'sub,
      Finset.sum_eq_zero (s := A') (fun x hx => ite_eq_left hx), add_zero,
      Finset.sum_congr rfl (fun x hx => ite_eq_right (Finset.mem_sdiff.1 hx).2),
      Finset.sum_const, nsmul_eq_mul]
  rw [hite]
  have hBd : ((A \ A').card : ℝ) ≤ exp (-Lambda13 (P.N : ℝ)) * (A.card : ℝ) := by
    have h1 := Finset.card_sdiff_add_card_eq_card hA'sub
    have h2 : ((A \ A').card : ℝ) + A'.card = A.card := by exact_mod_cast h1
    nlinarith
  have hL170 : 0 ≤ L13 P.N (-0.17) := by unfold L13; positivity
  have h2e : 2 * exp (-Lambda13 (P.N : ℝ)) ≤ ε * ν := by
    have h1 := e_ge_2
    have h2 : exp 1 * exp (-Lambda13 (P.N : ℝ)) ≤ ε * L13 P.N (-0.17) := by
      unfold L13
      rw [hε, ← exp_add, ← exp_add]
      exact exp_le_exp.2 (by nlinarith only [hL.lamll, hL.llN_ge, sq_nonneg P.llN,
                               hL.llN_ge, hL.lam, hL.lamloglog])
    have h3 := mul_le_mul_of_nonneg_right h1 (exp_pos (-Lambda13 (P.N : ℝ))).le
    have h4 := mul_le_mul_of_nonneg_left hνlow hε0.le
    linarith
  have hI : ((P.subBlock s).card : ℝ) = A.card * K := by
    unfold Params.subBlock; rw [Finset.card_product, Nat.cast_mul]
  rw [hI]
  have hAq : 0 ≤ (A.card : ℝ) * (K / q) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hK0 hq0.le)
  have t2 : ((A \ A').card : ℝ) * (2 * K / q) ≤ (ε * ν) * ((A.card : ℝ) * (K / q)) := by
    calc ((A \ A').card : ℝ) * (2 * K / q) ≤
          (exp (-Lambda13 (P.N : ℝ)) * (A.card : ℝ)) * (2 * K / q) :=
          mul_le_mul_of_nonneg_right hBd (by positivity)
      _ = (2 * exp (-Lambda13 (P.N : ℝ))) * ((A.card : ℝ) * (K / q)) := by ring
      _ ≤ (ε * ν) * ((A.card : ℝ) * (K / q)) := mul_le_mul_of_nonneg_right h2e hAq
  have e3 : (1 + 8 * ε) * ((A.card : ℝ) * K) * (ν / q) =
      (A.card : ℝ) * ((1 + 7 * ε) * K * (ν / q)) + (ε * ν) * ((A.card : ℝ) * (K / q)) := by ring
  rw [e3]
  linarith
namespace Params

variable {P : Params}

/-- Every element of `I^{(s)}` is below `blockStart (s+1)`. -/
theorem block_lt_of_mem {s x : ℕ} (hx : x ∈ P.block s) : x < P.blockStart (s + 1) := by
  have hn := P.nG_pos
  unfold block at hx
  rw [Finset.mem_filter] at hx
  obtain ⟨h1, h2⟩ := blockIdx_eq hx.1 hx.2
  have hG := (Finset.mem_Icc.1 hx.1).1
  unfold blockStart
  set k1 := ((s + 1) * (P.G + 1) + P.nG - 1) / P.nG with hk1
  have hdm := Nat.div_add_mod ((s + 1) * (P.G + 1) + P.nG - 1) P.nG
  have hml := Nat.mod_lt ((s + 1) * (P.G + 1) + P.nG - 1) hn
  rw [← hk1] at hdm
  have hge : (s + 1) * (P.G + 1) ≤ k1 * P.nG := by rw [mul_comm k1]; omega
  have hxk : x - P.G < k1 := by
    by_contra hc
    push Not at hc
    have := Nat.mul_le_mul_right P.nG hc
    omega
  omega

end Params

end IntegerFactorization
