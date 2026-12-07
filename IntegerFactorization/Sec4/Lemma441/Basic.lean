module

public import IntegerFactorization.Sec4.E0Calculus
public import IntegerFactorization.Sec4.BoxWindow
public import IntegerFactorization.Sec3.Lemma364
public import IntegerFactorization.Prop24
public import IntegerFactorization.Sec4.Lemma43
public import IntegerFactorization.Sec4.Lemma421

@[expose] public section

/-!
# Lemma 4.4(1), part 1: E2 algebra, assembly, skeleton steps, and depth-2 weights.
-/

namespace IntegerFactorization

open Real

/-! ### More algebra of `E2`: constants, Chebyshev -/

namespace PolyCtx

variable (C : PolyCtx)

theorem E2_zero_fun (U U' : Finset C.Vec) : C.E2 U U' (fun _ _ => 0) = 0 := by
  unfold E2; simp

theorem E2_nonneg {U U' : Finset C.Vec} {Φ : C.Vec → C.Vec → ℝ}
    (h : ∀ c ∈ U, ∀ c' ∈ U', 0 ≤ Φ c c') : 0 ≤ C.E2 U U' Φ := by
  rw [← C.E2_zero_fun U U']; exact C.E2_mono h

theorem E2_of_Z0_eq_zero {U U' : Finset C.Vec} (h : C.Z0 U = 0 ∨ C.Z0 U' = 0)
    (Φ : C.Vec → C.Vec → ℝ) : C.E2 U U' Φ = 0 := by
  unfold E2; rcases h with h | h <;> simp [h]

theorem E2_one {U U' : Finset C.Vec} (hU : C.Z0 U ≠ 0) (hU' : C.Z0 U' ≠ 0) :
    C.E2 U U' (fun _ _ => 1) = 1 := by
  rw [C.E2_left hU' (fun _ => 1)]
  unfold E0; simp only [mul_one]; exact div_self hU

/-- Chebyshev's inequality under `E2`. -/
theorem E2_cheb {U U' : Finset C.Vec} (hU : C.Z0 U ≠ 0) (hU' : C.Z0 U' ≠ 0)
    (Z : C.Vec → C.Vec → ℝ) {t : ℝ} (ht : 0 < t) :
    C.E2 U U' (fun c c' => if Z c c' < C.E2 U U' Z - t then 1 else 0) ≤
      (C.E2 U U' (fun c c' => Z c c' ^ 2) - C.E2 U U' Z ^ 2) / t ^ 2 := by
  set m := C.E2 U U' Z
  have hpt : ∀ c ∈ U, ∀ c' ∈ U', (if Z c c' < m - t then (1 : ℝ) else 0) ≤
      (1 / t ^ 2) * (Z c c' ^ 2 + ((-2 * m) * Z c c' + m ^ 2 * 1)) := by
    intro c _ c' _
    have hsq : (1 / t ^ 2) * (Z c c' ^ 2 + ((-2 * m) * Z c c' + m ^ 2 * 1)) =
        ((Z c c' - m) / t) ^ 2 := by field_simp; ring
    rw [hsq]
    split_ifs with h
    · rw [one_le_sq_iff_one_le_abs, abs_div, abs_of_pos ht, le_div_iff₀ ht, one_mul]
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    · positivity
  refine (C.E2_mono hpt).trans (le_of_eq ?_)
  rw [C.E2_const_mul, C.E2_add, C.E2_add, C.E2_const_mul, C.E2_const_mul, C.E2_one hU hU']
  ring

/-- The product law of two one-sided functions factorizes. -/
theorem E2_mul (U U' : Finset C.Vec) (φ ψ : C.Vec → ℝ) :
    C.E2 U U' (fun c c' => φ c * ψ c') = C.E0 U φ * C.E0 U' ψ := by
  unfold E2 E0
  rw [div_mul_div_comm]
  congr 1
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  ring

/-! ### Objects of the proof -/

/-- The two conditioning sets: `U_S ∩ L̃_N`, `U_O ∩ L̃_N` under `P_Lap` (`lap = true`), `U_S`,
`U_O` under `P₀` (`lap = false`). -/
noncomputable def US (D : NodeData) (lap : Bool) : Finset C.Vec :=
  if lap then C.sliceS D ∩ C.LNBt else C.sliceS D
noncomputable def UO (D : NodeData) (lap : Bool) : Finset C.Vec :=
  if lap then C.sliceO D ∩ C.LNBt else C.sliceO D

/-- `Z̃_clean = ∑_{a ∈ A_clean} X_a`. -/
noncomputable def Zclean (D : NodeData) (A : Finset (ℤ × ℤ)) (cS cO : C.Vec) : ℝ :=
  ∑ w ∈ A, C.Xa D w cS cO

/-- The standing hypotheses of Lemma 4.4(1) at a node, for a set `A_clean` as in Lemma 3.6(4). -/
def NodeSetting (D : NodeData) (A : Finset (ℤ × ℤ)) : Prop :=
  C.Hyp ∧ (C.g₀, C.g₁) ∈ C.P.Gbox ∧ C.NodeHyp D ∧ (C.sliceS D ∩ C.Bcore).Nonempty ∧
    (C.sliceO D ∩ C.Bcore).Nonempty ∧ C.P.CleanSet C.g₀ C.g₁ D.anc A

/-- `ν₁(a)ν₂(a)`. -/
noncomputable def νν (D : NodeData) (w : ℤ × ℤ) : ℝ := C.ν1 D w * C.ν2 D w

end PolyCtx

/-- Class (ii) of non-admissible partners of `a₂`: `a₁ ≠ a₂` with `f ∣ m_AP(a₁,a₂)` for some
`f ∈ S_bad` (the set counted by Lemma 3.6(4)(a)). -/
noncomputable def Params.classA (P : Params) (D : AncestorData) (A : Finset (ℤ × ℤ))
    (w₂ : ℤ × ℤ) : Finset (ℤ × ℤ) := by
  classical exact (A.erase w₂).filter fun w₁ => ∃ f ∈ P.Sbad, f ∣ Params.mAP D w₁ w₂

/-- Class (iii): `0 < |b₂a₁ − a₂b₁| < E_q²/M_pair` (the set counted by Lemma 3.6(4)(b)). -/
noncomputable def Params.classB (P : Params) (D : AncestorData) (A : Finset (ℤ × ℤ))
    (w₂ : ℤ × ℤ) : Finset (ℤ × ℤ) := by
  classical exact (A.erase w₂).filter fun w₁ =>
    ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs : ℝ) < (P.Efun D.q : ℝ) ^ 2 / Mpair P.N

theorem Params.TunedGood.admissible {P : Params} {X : ℚ} {k : ℕ} {b : ℝ} (hb : b ≤ 0.96)
    (hU : 0 ≤ Ups (P.N : ℝ)) (h : P.TunedGood X k b) :
    P.Admissible (P.tuned X k).2 (P.tuned X k).1 := by
  obtain ⟨h1, h2, -, -, h5, h6, h7, -, h9⟩ := h
  exact ⟨h5, h6, h1, h2, by nlinarith, h9⟩

/-- Logarithmic range of `X* = M a^d` at an algebraic node. -/
theorem Params.alg_X_range {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ}
    (hBq : P.B < q) (hq2 : q ≤ P.Q0) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) :
    0 < ((P.M : ℚ) * (w.1 : ℚ) ^ P.d : ℚ) ∧
    40 * log (P.B : ℝ) + log q ≤ log (((P.M : ℚ) * (w.1 : ℚ) ^ P.d : ℚ) : ℝ) ∧
    log (((P.M : ℚ) * (w.1 : ℚ) ^ P.d : ℚ) : ℝ) ≤ log (P.N : ℝ) := by
  obtain ⟨ha0, -, hla1, hla2⟩ := Params.a_log hP hL hBq hq2 hw
  obtain ⟨hLM1, hLM2, hM1⟩ := Params.M_log hP hL
  obtain ⟨hm, e2, e1, hmU⟩ := Params.m_facts hP hL
  obtain ⟨hd1, hd2⟩ := Params.d_near hP hL
  obtain ⟨-, hq1', hq2'⟩ := Params.Q0_facts hP hL
  obtain ⟨hB1, hB2, hB0⟩ := Params.B_log hP hL
  have hU := hL.U
  have hl := hL.lam
  have hq0 : (0 : ℝ) < q := lt_trans hB0 (by exact_mod_cast hBq)
  have hlq : log (q : ℝ) ≤ log P.Q0 := log_le_log hq0 (by exact_mod_cast hq2)
  have hlqB : log (P.B : ℝ) ≤ log q := log_le_log hB0 (by exact_mod_cast hBq.le)
  have hpos : (0 : ℝ) < (P.M : ℝ) * (w.1 : ℝ) ^ P.d := by positivity
  have hlog : log (((P.M : ℚ) * (w.1 : ℚ) ^ P.d : ℚ) : ℝ) = log P.M + P.d * log (w.1 : ℝ) := by
    push_cast
    rw [log_mul (by linarith) (by positivity), log_pow]
  refine ⟨by exact_mod_cast hpos, ?_, ?_⟩
  · rw [hlog]
    have hd : (10 ^ 6 : ℝ) / 2 - 2 ≤ P.d := by linarith
    have hlM : 0 ≤ log (P.M : ℝ) := log_nonneg hM1
    have hla : log (q : ℝ) / 2 - 7 ≤ log (w.1 : ℝ) := by linarith
    have hlq0 : 0 ≤ log (q : ℝ) := by linarith
    nlinarith
  · rw [hlog, e1, e2]
    have hla : log (w.1 : ℝ) ≤ (1 / 6 + 1 / 1000) * (Ups (P.N : ℝ) * Lambda13 P.N) +
        2 * Lambda13 P.N + 2 := by rw [← e2]; linarith
    have hdla : (P.d : ℝ) * log (w.1 : ℝ) ≤ (Ups (P.N : ℝ) / 2 + 2) *
        ((1 / 6 + 1 / 1000) * (Ups (P.N : ℝ) * Lambda13 P.N) + 2 * Lambda13 P.N + 2) := by
      have hlw : 0 ≤ log (w.1 : ℝ) := by linarith
      exact mul_le_mul hd2 hla hlw (by linarith)
    nlinarith

/-! ### Assembly -/

namespace PolyCtx

variable (C : PolyCtx)

/-- `iv p v = v` if `p`, else `0`. -/
noncomputable def iv (p : Prop) (v : ℝ) : ℝ := by classical exact if p then v else 0

theorem iv_of {p : Prop} (h : p) (v : ℝ) : iv p v = v := by unfold iv; simp [h]

theorem iv_nonneg (p : Prop) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ iv p v := by
  unfold iv; split_ifs <;> simp [hv]

theorem sum_iv_mem {α : Type*} [DecidableEq α] (A S : Finset α) (v : ℝ) :
    ∑ a ∈ A, iv (a ∈ S) v = (A ∩ S).card * v := by
  unfold iv
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_ite_mem]
  exact Finset.sum_congr rfl fun a _ => by congr 1

theorem cancel_aux {a L K μ e c : ℝ} (hc : c ≠ 0) :
    (a * c) * (L * (K * μ / c) * e) = a * L * K * μ * e := by
  field_simp

theorem Xa_nonneg (D : NodeData) (w : ℤ × ℤ) (cS cO : C.Vec) : 0 ≤ C.Xa D w cS cO := by
  have h : ∀ y u n, (0 : ℝ) ≤ (wt y u n : ℝ) := fun y u n => by
    unfold wt; split_ifs <;> positivity
  unfold Xa; exact mul_nonneg (h _ _ _) (h _ _ _)

theorem νν_nonneg (D : NodeData) (w : ℤ × ℤ) : 0 ≤ C.νν D w :=
  mul_nonneg (nu_nonneg _ _ _) (nu_nonneg _ _ _)

theorem A_subset_latBoxPrim {D : NodeData} {A : Finset (ℤ × ℤ)}
    (h : C.P.CleanSet C.g₀ C.g₁ D.anc A) : A ⊆ C.P.latBoxPrim D.q D.rq := by
  classical
  intro w hw
  have h1 := h.1 hw
  unfold Params.A0clean at h1
  have h2 := (Finset.mem_filter.1 h1).1
  unfold Params.Aalg at h2
  exact (Finset.mem_filter.1 h2).1

theorem sum_νν_le {D : NodeData} {A : Finset (ℤ × ℤ)} (h : C.P.CleanSet C.g₀ C.g₁ D.anc A) :
    ∑ w ∈ A, C.νν D w ≤ C.μnode D :=
  Finset.sum_le_sum_of_subset_of_nonneg (C.A_subset_latBoxPrim h)
    fun w _ _ => C.νν_nonneg D w

end PolyCtx

/-! ### Skeleton steps of Lemma 4.4(1) -/

/-- **L4.4(1) step (`X_a ∈ [0,1]`)** (PDF p. 35, statement): `X_a ≤ 1`, from Lemma 3.5(1)
(`w̃ ≤ 1` for admissible tuned parameters; the sentinel `(10, 0)` gives `w̃ = 0`). -/
theorem Xa_le_one : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w ∈ A, ∀ cS cO, C.Xa D w cS cO ≤ 1 := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP C hCP D A hS w hw cS cO
  subst hPN; subst hCP
  obtain ⟨-, -, hNH, -, -, hcl⟩ := hS
  have hwB : w ∈ C.P.Bq D.q := by
    have h1 := hcl.1 hw
    have h2 := (Finset.mem_filter.1 h1).1
    have h3 := (Finset.mem_filter.1 h2).1
    exact (Finset.mem_filter.1 (Finset.mem_filter.1 h3).1).1
  obtain ⟨hT1, hT2⟩ := Params.alg_case hP hL hNH.1 hNH.2.2.1 hwB
  obtain ⟨hy1, hu1⟩ := hT1.bounds hP hL
  obtain ⟨hy2, hu2⟩ := hT2.bounds hP hL
  unfold PolyCtx.Xa
  have a1 : wt (C.tuned1 D w).2 (C.tuned1 D w).1 (C.f cS w.1 w.2 / D.q) ≤ 1 := wt_le_one hy1 hu1 _
  have a2 : wt (C.tuned2 D w).2 (C.tuned2 D w).1 (C.f cO w.1 w.2) ≤ 1 := wt_le_one hy2 hu2 _
  have b1 := wt_nonneg (C.tuned1 D w).2 (C.tuned1 D w).1 (C.f cS w.1 w.2 / D.q)
  have b2 := wt_nonneg (C.tuned2 D w).2 (C.tuned2 D w).1 (C.f cO w.1 w.2)
  have a1' := ((Rat.cast_le (K := ℝ)).2 a1).trans_eq Rat.cast_one
  have a2' := ((Rat.cast_le (K := ℝ)).2 a2).trans_eq Rat.cast_one
  have b1' := (Rat.cast_nonneg (K := ℝ)).2 b1
  nlinarith


/-- Numerator/denominator bounds (`≤ N²`) for a positive integer `n ≤ N` viewed in `ℚ`: the
hypothesis of `nu_tuned_le_log_pow_mul` for `X = M w^d`. -/
theorem int_numden_le {N : ℕ} {n : ℤ} (hn : 0 < n) (hnN : (n : ℝ) ≤ N) :
    ((n : ℚ).num ≤ (N : ℤ) ^ 2 ∧ (n : ℚ).den ≤ N ^ 2) := by
  have h1 : n ≤ (N : ℤ) := by exact_mod_cast hnN
  have hN1 : (1 : ℤ) ≤ N := hn.trans_le h1
  refine ⟨by rw [Rat.num_intCast]; nlinarith, ?_⟩
  rw [Rat.den_intCast]
  exact Nat.one_le_pow _ _ (by omega)

/-- Numerator/denominator bounds (`≤ N²`) for `n / q`, `0 < n ≤ N`, `0 < q ≤ N²`: the hypothesis
of `nu_tuned_le_log_pow_mul` for `X = M w^d / q`. -/
theorem int_div_numden_le {N : ℕ} {n : ℤ} {q : ℕ} (hn : 0 < n) (hnN : (n : ℝ) ≤ N) (hq : 0 < q)
    (hqN : q ≤ N ^ 2) : (((n : ℚ) / q).num ≤ (N : ℤ) ^ 2 ∧ ((n : ℚ) / q).den ≤ N ^ 2) := by
  obtain ⟨h1, h2⟩ := rat_div_num_den_le n q hn hq
  have h3 := (int_numden_le hn hnN).1
  rw [Rat.num_intCast] at h3
  exact ⟨h1.trans h3, h2.trans hqN⟩

/-- **L4.4(1) step (`μ_node`)** (PDF p. 35): "`d ln(4/3) < Υ(N)` across `B_q`, so
Lemma 3.5(3) shows `ν₁(a)ν₂(a) ≥ L_N(1/3,−1.94)` and all values of `ν₁(a)ν₂(a)` agree within
`(ln N)^{10}`; Lemma 3.6(2) then gives `μ_node(q) ≥ L_N(1/3,2.04)`." -/
theorem L13_le_μnode_and_νν_comparable (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P →
    ∀ D A, C.NodeSetting D A →
      L13 P.N 2.04 ≤ C.μnode D ∧
      ∀ w ∈ P.latBoxPrim D.q D.rq, ∀ w' ∈ P.latBoxPrim D.q D.rq,
        C.νν D w ≤ (log P.N) ^ 10 * C.νν D w' := by
  classical
  obtain ⟨N₁, h1⟩ := nu_bounds_ZP_pow_and_lower hC.pnt hC.brunTitchmarsh
  obtain ⟨N₂, h2⟩ := nu_tuned_le_log_pow_mul hC.pnt hC.brunTitchmarsh
  obtain ⟨N₄, h4⟩ := Params.latBoxPrim_card_ge
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max (max N₁ N₄) (max N₂ N₃), fun P hP hN C hCP D A hS => ?_⟩
  have hL := h3 P hP (by omega)
  have hb := h1 P hP (by omega)
  have hc := h2 P hP (by omega)
  have hcnt := h4 P hP (by omega)
  subst hCP
  have hU := hL.U
  obtain ⟨-, -, hNH, -, -, -⟩ := hS
  obtain ⟨hj, hqp, hqb, -, hrq, hns, -⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hB0r, -, hB0⟩ := Params.B_log hP hL
  have hJ := Params.four_le_J hP hL
  have hq0 : (0 : ℝ) < D.q := lt_trans hB0 (by exact_mod_cast hBq)
  have hlq0 : 0 ≤ log (D.q : ℝ) := log_nonneg (by exact_mod_cast hqp.one_lt.le)
  set k := min (D.j + 2) C.P.J with hk
  have hk2 : 2 ≤ k := by omega
  have hkJ : k ≤ C.P.J := min_le_right _ _
  -- per-point facts
  have hpt : ∀ w ∈ C.P.latBoxPrim D.q D.rq, w ∈ C.P.Bq D.q := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).1
  have hXr : ∀ X : ℚ, 0 < X → 40 * log (C.P.B : ℝ) ≤ log (X : ℝ) → (C.P.B : ℝ) ^ 40 ≤ X := by
    intro X hX h
    have hX' : (0 : ℝ) < X := by exact_mod_cast hX
    rw [← exp_log hX', ← exp_log (pow_pos hB0 40), log_pow]
    exact exp_le_exp.2 (by push_cast; linarith)
  have hXN2 : ∀ X : ℚ, 0 < X → log (X : ℝ) ≤ log (C.P.N : ℝ) → (X : ℝ) ≤ C.P.N := by
    intro X hX h
    exact (log_le_log_iff (by exact_mod_cast hX) hL.N_pos).1 h
  -- the two scales
  set X2 : ℤ × ℤ → ℚ := fun w => (C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d
  set X1 : ℤ × ℤ → ℚ := fun w => X2 w / D.q
  have hlogX1 : ∀ w, 0 < X2 w → log ((X1 w : ℚ) : ℝ) = log ((X2 w : ℚ) : ℝ) - log D.q := by
    intro w hw
    simp only [X1]; push_cast
    rw [log_div (by exact_mod_cast hw.ne') hq0.ne']
  have hrange : ∀ w ∈ C.P.latBoxPrim D.q D.rq, 0 < X2 w ∧ 0 < X1 w ∧
      (C.P.B : ℝ) ^ 40 ≤ X2 w ∧ (X2 w : ℝ) ≤ C.P.N ∧ (C.P.B : ℝ) ^ 40 ≤ X1 w ∧
      (X1 w : ℝ) ≤ C.P.N := by
    intro w hw
    obtain ⟨x0, x1, x2⟩ := Params.alg_X_range hP hL hBq hqQ (hpt w hw)
    have hq0' : (0 : ℚ) < D.q := by exact_mod_cast hqp.pos
    have hX1 : 0 < X1 w := div_pos x0 hq0'
    refine ⟨x0, hX1, hXr _ x0 (by linarith), hXN2 _ x0 x2, hXr _ hX1 ?_, hXN2 _ hX1 ?_⟩
    · rw [hlogX1 w x0]; linarith
    · rw [hlogX1 w x0]; linarith
  -- numerator/denominator bounds (hypotheses of `nu_tuned_le_log_pow_mul`)
  have hn2 : ∀ w ∈ C.P.latBoxPrim D.q D.rq, ∃ n : ℤ, 0 < n ∧ (n : ℝ) ≤ C.P.N ∧
      X2 w = (n : ℚ) := by
    intro w hw
    obtain ⟨x0, -, -, x2, -, -⟩ := hrange w hw
    refine ⟨(C.P.M : ℤ) * w.1 ^ C.P.d, ?_, ?_, ?_⟩
    · have : (0 : ℚ) < ((C.P.M : ℤ) * w.1 ^ C.P.d : ℤ) := by simpa [X2] using x0
      exact_mod_cast this
    · have : (X2 w : ℝ) = (((C.P.M : ℤ) * w.1 ^ C.P.d : ℤ) : ℝ) := by simp [X2]
      rw [← this]; exact x2
    · simp [X2]
  have hnd2 : ∀ w ∈ C.P.latBoxPrim D.q D.rq,
      (X2 w).num ≤ (C.P.N : ℤ) ^ 2 ∧ (X2 w).den ≤ C.P.N ^ 2 := by
    intro w hw
    obtain ⟨n, h0, h1, h2⟩ := hn2 w hw
    rw [h2]; exact int_numden_le h0 h1
  have hnd1 : ∀ w ∈ C.P.latBoxPrim D.q D.rq,
      (X1 w).num ≤ (C.P.N : ℤ) ^ 2 ∧ (X1 w).den ≤ C.P.N ^ 2 := by
    intro w hw
    obtain ⟨n, h0, h1, h2⟩ := hn2 w hw
    have : X1 w = (n : ℚ) / D.q := by simp only [X1]; rw [h2]
    rw [this]
    exact int_div_numden_le h0 h1 hqp.pos (hqQ.trans Params.Q0_le_N |>.trans
      (Nat.le_self_pow (by norm_num) _))
  -- `|ln X(a) − ln X(a')| ≤ Υ`
  have hdiff : ∀ w ∈ C.P.latBoxPrim D.q D.rq, ∀ w' ∈ C.P.latBoxPrim D.q D.rq,
      |log ((X2 w : ℚ) : ℝ) - log ((X2 w' : ℚ) : ℝ)| ≤ Ups C.P.N := by
    intro w hw w' hw'
    have hB := hpt w hw
    have hB' := hpt w' hw'
    obtain ⟨a1, a2, -, -⟩ := Params.box_facts hB
    obtain ⟨a1', a2', -, -⟩ := Params.box_facts hB'
    obtain ⟨-, hd2⟩ := Params.d_near hP hL
    obtain ⟨-, -, hM1⟩ := Params.M_log hP hL
    obtain ⟨ha0, -, -, -⟩ := Params.a_log hP hL hBq hqQ hB
    obtain ⟨ha0', -, -, -⟩ := Params.a_log hP hL hBq hqQ hB'
    have hlog : ∀ v : ℤ × ℤ, 0 < (v.1 : ℝ) → log ((X2 v : ℚ) : ℝ) =
        log C.P.M + C.P.d * log (v.1 : ℝ) := by
      intro v hv; simp only [X2]; push_cast; rw [log_mul (by linarith) (by positivity), log_pow]
    rw [hlog w ha0, hlog w' ha0']
    have hr1 : log (w.1 : ℝ) - log (w'.1 : ℝ) ≤ log (4 / 3) := by
      rw [← log_div ha0.ne' ha0'.ne']
      exact log_le_log (div_pos ha0 ha0') (by rw [div_le_iff₀ ha0']; linarith)
    have hr2 : log (w'.1 : ℝ) - log (w.1 : ℝ) ≤ log (4 / 3) := by
      rw [← log_div ha0'.ne' ha0.ne']
      exact log_le_log (div_pos ha0' ha0) (by rw [div_le_iff₀ ha0]; linarith)
    have h43 : log (4 / 3 : ℝ) ≤ 1 / 3 := by
      have := log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num); linarith
    have hd0 : (0 : ℝ) ≤ C.P.d := by positivity
    rw [abs_le]; constructor <;> nlinarith
  have hdiff1 : ∀ w ∈ C.P.latBoxPrim D.q D.rq, ∀ w' ∈ C.P.latBoxPrim D.q D.rq,
      |log ((X1 w : ℚ) : ℝ) - log ((X1 w' : ℚ) : ℝ)| ≤ Ups C.P.N := by
    intro w hw w' hw'
    rw [hlogX1 w (hrange w hw).1, hlogX1 w' (hrange w' hw').1]
    have := hdiff w hw w' hw'
    rwa [show log ((X2 w : ℚ) : ℝ) - log (D.q : ℝ) - (log ((X2 w' : ℚ) : ℝ) - log (D.q : ℝ)) =
      log ((X2 w : ℚ) : ℝ) - log ((X2 w' : ℚ) : ℝ) by ring]
  -- lower bounds `ν ≥ L_N(1/3, −0.97)`
  have hlow : ∀ (X : ℚ), C.P.TunedGood X k 0.96 → 0 < X →
      L13 C.P.N (-0.97) ≤ nu (X : ℝ) (C.P.tuned X k).2 (C.P.tuned X k).1 := by
    intro X hT hX
    have hadm := hT.admissible (by norm_num) (by linarith)
    have hX' : (0 : ℝ) < X := by exact_mod_cast hX
    have hz : |4 * ((C.P.tuned X k).1 : ℝ) * (log ((C.P.tuned X k).2 : ℝ) - κ0) -
        log (X : ℝ)| ≤ 2 := by
      have := hT.2.2.2.2.2.2.2.1; linarith
    obtain ⟨-, -, b3, b4⟩ := hb _ _ hadm _ hX' hz
    exact b3.trans b4
  have hν1 : ∀ w ∈ C.P.latBoxPrim D.q D.rq, L13 C.P.N (-0.97) ≤ C.ν1 D w := by
    intro w hw
    have := hlow (X1 w) (Params.alg_case hP hL hj hqb (hpt w hw)).1 (hrange w hw).2.1
    unfold PolyCtx.ν1 PolyCtx.tuned1
    simp only [X1, X2] at this; push_cast at this ⊢; exact this
  have hν2 : ∀ w ∈ C.P.latBoxPrim D.q D.rq, L13 C.P.N (-0.97) ≤ C.ν2 D w := by
    intro w hw
    have := hlow (X2 w) (Params.alg_case hP hL hj hqb (hpt w hw)).2 (hrange w hw).1
    unfold PolyCtx.ν2 PolyCtx.tuned2
    simp only [X2] at this; push_cast at this ⊢; exact this
  have hlam0 : 0 ≤ Lambda13 (C.P.N : ℝ) := by linarith [hL.lam]
  have hL97 : 0 < L13 C.P.N (-0.97) := exp_pos _
  refine ⟨?_, ?_⟩
  · have hcard := hcnt D.q D.rq hqp hBq hqQ hrq hns
    unfold PolyCtx.μnode
    calc L13 C.P.N 2.04 ≤ L13 C.P.N 3.99 * (L13 C.P.N (-0.97) * L13 C.P.N (-0.97)) := by
          rw [L13_mul, L13_mul]; exact L13_mono_of_nonneg hlam0 (by norm_num)
      _ ≤ (C.P.latBoxPrim D.q D.rq).card * (L13 C.P.N (-0.97) * L13 C.P.N (-0.97)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ _w ∈ C.P.latBoxPrim D.q D.rq, L13 C.P.N (-0.97) * L13 C.P.N (-0.97) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun w hw =>
          mul_le_mul (hν1 w hw) (hν2 w hw) hL97.le (hL97.le.trans (hν1 w hw))
  · intro w hw w' hw'
    obtain ⟨x2, x1, b2, n2, b1, n1⟩ := hrange w hw
    obtain ⟨x2', x1', b2', n2', b1', n1'⟩ := hrange w' hw'
    have c1 := hc k (X1 w') (X1 w) 0.96 0.96 hk2 hkJ le_rfl le_rfl
      (Params.alg_case hP hL hj hqb (hpt w' hw')).1 (Params.alg_case hP hL hj hqb (hpt w hw)).1
      b1' n1' b1 n1 (hdiff1 w hw w' hw') (hnd1 w' hw') (hnd1 w hw)
    have c2 := hc k (X2 w') (X2 w) 0.96 0.96 hk2 hkJ le_rfl le_rfl
      (Params.alg_case hP hL hj hqb (hpt w' hw')).2 (Params.alg_case hP hL hj hqb (hpt w hw)).2
      b2' n2' b2 n2 (hdiff w hw w' hw') (hnd2 w' hw') (hnd2 w hw)
    have e1 : C.ν1 D w ≤ (log C.P.N) ^ 5 * C.ν1 D w' := by
      unfold PolyCtx.ν1 PolyCtx.tuned1
      simp only [X1, X2] at c1; push_cast at c1 ⊢; exact c1
    have e2 : C.ν2 D w ≤ (log C.P.N) ^ 5 * C.ν2 D w' := by
      unfold PolyCtx.ν2 PolyCtx.tuned2
      simp only [X2] at c2; push_cast at c2 ⊢; exact c2
    have p1 := hL97.le.trans (hν1 w hw)
    have p2 := hL97.le.trans (hν2 w hw)
    have hl5 : 0 ≤ (log (C.P.N : ℝ)) ^ 5 := pow_nonneg (by linarith [hL.logN]) 5
    unfold PolyCtx.νν
    calc C.ν1 D w * C.ν2 D w ≤ ((log C.P.N) ^ 5 * C.ν1 D w') * ((log C.P.N) ^ 5 * C.ν2 D w') :=
          mul_le_mul e1 e2 p2 (by nlinarith [hL97.le.trans (hν1 w' hw')])
      _ = (log C.P.N) ^ 10 * (C.ν1 D w' * C.ν2 D w') := by ring


/-! ### Depth 2: one-sided weights, the transfer, and the `P₀` sub-lemmas

Each of `E2_Xa_le`, `E2_Zclean_ge`, `exists_E2_Xa_mul_le_of_APAdmissible`, `E2_Xa_mul_le_of_classB`,
`E2_Esk_Xa_le` is split as
in the paper into its `P₀` part (a moment bound under `P₀(·|U_S) ⊗ P₀(·|U_O)`, proved one side at a
time where the paper does so; `lemma_4_4_1_P0_*`) and the transfer to `P_Lap`
(PDF p. 38). For `[0,1]`-valued functions of the four values `f_{c̃}(a₁), f_{c̃}(a₂)`
(both sides) the transfer is the single `abs_E2_lap_sub_P0_le` (Lemma 4.2(3)(c) applied
side by side), with error `6ε μ + 15ε`, `ε = L_N(1/3,−5)`; the steps `E2_Xa_le`,
`E2_Zclean_ge`, `adm` are then assembled by real-number algebra. For `close` and `esk` the transfer
is the same single additive application of Lemma 4.2(3)(c) (`abs_E2_lap_sub_P0_le`); its `O(ε)`
tail is carried into the step and absorbed in the aggregate sum of `lemma_4_4_1`
(`node_concentration_add_numeric`).
-/

namespace PolyCtx

variable (C : PolyCtx)

/-- `m ↦ w̃_{y_{1,a},u_{1,a}}(m/q)`, so that `U_a(c̃) = gU a (f_{c̃}(a))`. -/
noncomputable def gU (D : NodeData) (w : ℤ × ℤ) (m : ℤ) : ℝ :=
  (wt (C.tuned1 D w).2 (C.tuned1 D w).1 (m / D.q) : ℝ)

/-- `n ↦ w̃_{y_{2,a},u_{2,a}}(n)`, so that `V_a(c̃) = gV a (f_{c̃}(a))`. -/
noncomputable def gV (D : NodeData) (w : ℤ × ℤ) (n : ℤ) : ℝ :=
  (wt (C.tuned2 D w).2 (C.tuned2 D w).1 n : ℝ)

theorem Xa_eq_gUV (D : NodeData) (w : ℤ × ℤ) (cS cO : C.Vec) :
    C.Xa D w cS cO = C.gU D w (C.f cS w.1 w.2) * C.gV D w (C.f cO w.1 w.2) := rfl

/-- A function of the values `f(w₁), f(w₂)` on both sides. -/
def evalFn (w₁ w₂ : ℤ × ℤ) (G : ℤ → ℤ → ℤ → ℤ → ℝ) : C.Vec → C.Vec → ℝ :=
  fun cS cO => G (C.f cS w₁.1 w₁.2) (C.f cS w₂.1 w₂.2) (C.f cO w₁.1 w₁.2) (C.f cO w₂.1 w₂.2)

/-- Side data: `s = true` is the special side `S` (`U_S`, `(y_{1,a},u_{1,a})`, `X = M a^d/q`),
`s = false` the other side `O`. -/
noncomputable def sl (D : NodeData) (s : Bool) : Finset C.Vec :=
  if s then C.sliceS D else C.sliceO D

noncomputable def tn (D : NodeData) (w : ℤ × ℤ) (s : Bool) : ℕ × ℕ :=
  if s then C.tuned1 D w else C.tuned2 D w

noncomputable def Xs (D : NodeData) (w : ℤ × ℤ) (s : Bool) : ℝ :=
  if s then (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d / D.q else (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d

noncomputable def νs (D : NodeData) (w : ℤ × ℤ) (s : Bool) : ℝ :=
  if s then C.ν1 D w else C.ν2 D w

noncomputable def gs (D : NodeData) (w : ℤ × ℤ) (s : Bool) (m : ℤ) : ℝ :=
  if s then C.gU D w m else C.gV D w m

theorem νs_eq (D : NodeData) (w : ℤ × ℤ) (s : Bool) :
    C.νs D w s = nu (C.Xs D w s) (C.tn D w s).2 (C.tn D w s).1 := by
  cases s <;> rfl

theorem νs_nonneg (D : NodeData) (w : ℤ × ℤ) (s : Bool) : 0 ≤ C.νs D w s := by
  rw [C.νs_eq]; exact nu_nonneg _ _ _

theorem US_false (D : NodeData) : C.US D false = C.sliceS D := by simp [US]
theorem UO_false (D : NodeData) : C.UO D false = C.sliceO D := by simp [UO]

theorem ν1_nonneg (D : NodeData) (w : ℤ × ℤ) : 0 ≤ C.ν1 D w := by
  unfold PolyCtx.ν1; exact nu_nonneg _ _ _

theorem ν2_nonneg (D : NodeData) (w : ℤ × ℤ) : 0 ≤ C.ν2 D w := by
  unfold PolyCtx.ν2; exact nu_nonneg _ _ _

/-- Product law: `E[X_a] = E_{U_S}[U_a] · E_{U_O}[V_a]`. -/
theorem E2_Xa (U U' : Finset C.Vec) (D : NodeData) (w : ℤ × ℤ) :
    C.E2 U U' (C.Xa D w) = C.E0 U (fun c => C.gU D w (C.f c w.1 w.2)) *
      C.E0 U' (fun c => C.gV D w (C.f c w.1 w.2)) :=
  C.E2_mul U U' (fun c => C.gU D w (C.f c w.1 w.2)) (fun c => C.gV D w (C.f c w.1 w.2))

/-- Product law for a pair: `E[X_{a₁}X_{a₂}] = E_{U_S}[U_{a₁}U_{a₂}] · E_{U_O}[V_{a₁}V_{a₂}]`. -/
theorem E2_Xa_mul (U U' : Finset C.Vec) (D : NodeData) (w₁ w₂ : ℤ × ℤ) :
    C.E2 U U' (fun cS cO => C.Xa D w₁ cS cO * C.Xa D w₂ cS cO) =
      C.E0 U (fun c => C.gU D w₁ (C.f c w₁.1 w₁.2) * C.gU D w₂ (C.f c w₂.1 w₂.2)) *
      C.E0 U' (fun c => C.gV D w₁ (C.f c w₁.1 w₁.2) * C.gV D w₂ (C.f c w₂.1 w₂.2)) := by
  rw [← C.E2_mul U U'
    (fun c => C.gU D w₁ (C.f c w₁.1 w₁.2) * C.gU D w₂ (C.f c w₂.1 w₂.2))
    (fun c => C.gV D w₁ (C.f c w₁.1 w₁.2) * C.gV D w₂ (C.f c w₂.1 w₂.2))]
  congr 1
  funext cS cO
  simp only [C.Xa_eq_gUV]
  ring

/-- The transfer `P₀ → P_Lap` for a function in `[0,1]`, in either direction, from the
`|E_Lap − E_0| ≤ 6εE_0 + 15ε` form of Lemma 4.2(3)(c). For `lap = false` it is trivial. -/
theorem E2_lap_bounds {D : NodeData} (lap : Bool) (Φ : C.Vec → C.Vec → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h0 : ∀ cS cO, 0 ≤ Φ cS cO)
    (ht : |C.E2 (C.US D true) (C.UO D true) Φ - C.E2 (C.US D false) (C.UO D false) Φ| ≤
      6 * ε * C.E2 (C.US D false) (C.UO D false) Φ + 15 * ε) :
    C.E2 (C.US D lap) (C.UO D lap) Φ ≤
        (1 + 6 * ε) * C.E2 (C.US D false) (C.UO D false) Φ + 15 * ε ∧
      (1 - 6 * ε) * C.E2 (C.US D false) (C.UO D false) Φ - 15 * ε ≤
        C.E2 (C.US D lap) (C.UO D lap) Φ := by
  have hp : 0 ≤ C.E2 (C.US D false) (C.UO D false) Φ := C.E2_nonneg fun _ _ _ _ => h0 _ _
  cases lap
  · constructor <;> nlinarith [mul_nonneg hε hp]
  · obtain ⟨h1, h2⟩ := abs_le.1 ht
    constructor <;> nlinarith [mul_nonneg hε hp]

end PolyCtx

theorem Icc01_mul {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    a * b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, by nlinarith [mul_nonneg (sub_nonneg.2 ha.2) hb.1, hb.2]⟩

/-- **L4.4(1) (depth 2, one-sided weights in `[0,1]`)**: `w̃ ≤ 1` for the tuned parameters at an
algebraic node (as in `Xa_le_one`; `U_a, V_a ∈ [0,1]`). -/
theorem gU_gV_mem_Icc : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w ∈ A,
      (∀ m, C.gU D w m ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ n, C.gV D w n ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP C hCP D A hS w hw
  subst hPN; subst hCP
  obtain ⟨-, -, hNH, -, -, hcl⟩ := hS
  have hwB : w ∈ C.P.Bq D.q := by
    have h1 := hcl.1 hw
    have h2 := (Finset.mem_filter.1 h1).1
    have h3 := (Finset.mem_filter.1 h2).1
    exact (Finset.mem_filter.1 (Finset.mem_filter.1 h3).1).1
  obtain ⟨hT1, hT2⟩ := Params.alg_case hP hL hNH.1 hNH.2.2.1 hwB
  obtain ⟨hy1, hu1⟩ := hT1.bounds hP hL
  obtain ⟨hy2, hu2⟩ := hT2.bounds hP hL
  refine ⟨fun m => ⟨?_, ?_⟩, fun n => ⟨?_, ?_⟩⟩
  · exact (Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _)
  · exact ((Rat.cast_le (K := ℝ)).2 (wt_le_one hy1 hu1 _)).trans_eq Rat.cast_one
  · exact (Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _)
  · exact ((Rat.cast_le (K := ℝ)).2 (wt_le_one hy2 hu2 _)).trans_eq Rat.cast_one

/-- **L4.4(1) (depth 2)**: at an algebraic node,
`|Λ_{q,r_q} ∩ B_q ∩ primitive| ≥ L_N(1/3, 3.99)` (Lemma 4.3); `ν₁(a), ν₂(a) ≥ L_N(1/3, −0.97)`
(Lemma 3.5(3)) for every `a` there; and on both sides the tuned pair `(u, y)` of `tn` is admissible,
`X_s > 0`, `|4u(ln y − κ₀) − ln X_s| ≤ 1/2` and `2^100 ≤ y ≤ y_cap(j)`. -/
theorem latBoxPrim_card_ν_tn_bounds (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P →
    ∀ D A, C.NodeSetting D A →
      L13 P.N 3.99 ≤ ((P.latBoxPrim D.q D.rq).card : ℝ) ∧
      (∀ w ∈ P.latBoxPrim D.q D.rq,
        L13 P.N (-0.97) ≤ C.ν1 D w ∧ L13 P.N (-0.97) ≤ C.ν2 D w) ∧
      ∀ w ∈ P.latBoxPrim D.q D.rq, ∀ s : Bool,
        P.Admissible (C.tn D w s).2 (C.tn D w s).1 ∧ 0 < C.Xs D w s ∧
        |4 * ((C.tn D w s).1 : ℝ) * (log ((C.tn D w s).2 : ℝ) - κ0) - log (C.Xs D w s)| ≤ 1 / 2 ∧
        ((C.tn D w s).2 ≤ P.ycap D.j ∧ 2 ^ 100 ≤ (C.tn D w s).2) := by
  classical
  obtain ⟨N₁, h1⟩ := nu_bounds_ZP_pow_and_lower hC.pnt hC.brunTitchmarsh
  obtain ⟨N₄, h4⟩ := Params.latBoxPrim_card_ge
  obtain ⟨N₃, h3⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max (max N₁ N₄) N₃, fun P hP hN C hCP D A hS => ?_⟩
  have hL := h3 P hP (by omega)
  have hb := h1 P hP (by omega)
  have hcnt := h4 P hP (by omega)
  subst hCP
  have hU := hL.U
  obtain ⟨-, -, hNH, -, -, -⟩ := hS
  obtain ⟨hj, hqp, hqb, -, hrq, hns, -⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hB0r, -, hB0⟩ := Params.B_log hP hL
  have hJ := Params.four_le_J hP hL
  have hq0 : (0 : ℝ) < D.q := lt_trans hB0 (by exact_mod_cast hBq)
  have hlq0 : 0 ≤ log (D.q : ℝ) := log_nonneg (by exact_mod_cast hqp.one_lt.le)
  set k := min (D.j + 2) C.P.J with hk
  have hk2 : 2 ≤ k := by omega
  have hkJ : k ≤ C.P.J := min_le_right _ _
  -- per-point facts
  have hpt : ∀ w ∈ C.P.latBoxPrim D.q D.rq, w ∈ C.P.Bq D.q := fun w hw =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).1
  have hXr : ∀ X : ℚ, 0 < X → 40 * log (C.P.B : ℝ) ≤ log (X : ℝ) → (C.P.B : ℝ) ^ 40 ≤ X := by
    intro X hX h
    have hX' : (0 : ℝ) < X := by exact_mod_cast hX
    rw [← exp_log hX', ← exp_log (pow_pos hB0 40), log_pow]
    exact exp_le_exp.2 (by push_cast; linarith)
  have hXN2 : ∀ X : ℚ, 0 < X → log (X : ℝ) ≤ log (C.P.N : ℝ) → (X : ℝ) ≤ C.P.N := by
    intro X hX h
    exact (log_le_log_iff (by exact_mod_cast hX) hL.N_pos).1 h
  -- the two scales
  set X2 : ℤ × ℤ → ℚ := fun w => (C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d
  set X1 : ℤ × ℤ → ℚ := fun w => X2 w / D.q
  have hlogX1 : ∀ w, 0 < X2 w → log ((X1 w : ℚ) : ℝ) = log ((X2 w : ℚ) : ℝ) - log D.q := by
    intro w hw
    simp only [X1]; push_cast
    rw [log_div (by exact_mod_cast hw.ne') hq0.ne']
  have hrange : ∀ w ∈ C.P.latBoxPrim D.q D.rq, 0 < X2 w ∧ 0 < X1 w ∧
      (C.P.B : ℝ) ^ 40 ≤ X2 w ∧ (X2 w : ℝ) ≤ C.P.N ∧ (C.P.B : ℝ) ^ 40 ≤ X1 w ∧
      (X1 w : ℝ) ≤ C.P.N := by
    intro w hw
    obtain ⟨x0, x1, x2⟩ := Params.alg_X_range hP hL hBq hqQ (hpt w hw)
    have hq0' : (0 : ℚ) < D.q := by exact_mod_cast hqp.pos
    have hX1 : 0 < X1 w := div_pos x0 hq0'
    refine ⟨x0, hX1, hXr _ x0 (by linarith), hXN2 _ x0 x2, hXr _ hX1 ?_, hXN2 _ hX1 ?_⟩
    · rw [hlogX1 w x0]; linarith
    · rw [hlogX1 w x0]; linarith
  -- `|ln X(a) − ln X(a')| ≤ Υ`
  have hdiff : ∀ w ∈ C.P.latBoxPrim D.q D.rq, ∀ w' ∈ C.P.latBoxPrim D.q D.rq,
      |log ((X2 w : ℚ) : ℝ) - log ((X2 w' : ℚ) : ℝ)| ≤ Ups C.P.N := by
    intro w hw w' hw'
    have hB := hpt w hw
    have hB' := hpt w' hw'
    obtain ⟨a1, a2, -, -⟩ := Params.box_facts hB
    obtain ⟨a1', a2', -, -⟩ := Params.box_facts hB'
    obtain ⟨-, hd2⟩ := Params.d_near hP hL
    obtain ⟨-, -, hM1⟩ := Params.M_log hP hL
    obtain ⟨ha0, -, -, -⟩ := Params.a_log hP hL hBq hqQ hB
    obtain ⟨ha0', -, -, -⟩ := Params.a_log hP hL hBq hqQ hB'
    have hlog : ∀ v : ℤ × ℤ, 0 < (v.1 : ℝ) → log ((X2 v : ℚ) : ℝ) =
        log C.P.M + C.P.d * log (v.1 : ℝ) := by
      intro v hv; simp only [X2]; push_cast; rw [log_mul (by linarith) (by positivity), log_pow]
    rw [hlog w ha0, hlog w' ha0']
    have hr1 : log (w.1 : ℝ) - log (w'.1 : ℝ) ≤ log (4 / 3) := by
      rw [← log_div ha0.ne' ha0'.ne']
      exact log_le_log (div_pos ha0 ha0') (by rw [div_le_iff₀ ha0']; linarith)
    have hr2 : log (w'.1 : ℝ) - log (w.1 : ℝ) ≤ log (4 / 3) := by
      rw [← log_div ha0'.ne' ha0.ne']
      exact log_le_log (div_pos ha0' ha0) (by rw [div_le_iff₀ ha0]; linarith)
    have h43 : log (4 / 3 : ℝ) ≤ 1 / 3 := by
      have := log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num); linarith
    have hd0 : (0 : ℝ) ≤ C.P.d := by positivity
    rw [abs_le]; constructor <;> nlinarith
  have hdiff1 : ∀ w ∈ C.P.latBoxPrim D.q D.rq, ∀ w' ∈ C.P.latBoxPrim D.q D.rq,
      |log ((X1 w : ℚ) : ℝ) - log ((X1 w' : ℚ) : ℝ)| ≤ Ups C.P.N := by
    intro w hw w' hw'
    rw [hlogX1 w (hrange w hw).1, hlogX1 w' (hrange w' hw').1]
    have := hdiff w hw w' hw'
    rwa [show log ((X2 w : ℚ) : ℝ) - log (D.q : ℝ) - (log ((X2 w' : ℚ) : ℝ) - log (D.q : ℝ)) =
      log ((X2 w : ℚ) : ℝ) - log ((X2 w' : ℚ) : ℝ) by ring]
  -- lower bounds `ν ≥ L_N(1/3, −0.97)`
  have hlow : ∀ (X : ℚ), C.P.TunedGood X k 0.96 → 0 < X →
      L13 C.P.N (-0.97) ≤ nu (X : ℝ) (C.P.tuned X k).2 (C.P.tuned X k).1 := by
    intro X hT hX
    have hadm := hT.admissible (by norm_num) (by linarith)
    have hX' : (0 : ℝ) < X := by exact_mod_cast hX
    have hz : |4 * ((C.P.tuned X k).1 : ℝ) * (log ((C.P.tuned X k).2 : ℝ) - κ0) -
        log (X : ℝ)| ≤ 2 := by
      have := hT.2.2.2.2.2.2.2.1; linarith
    obtain ⟨-, -, b3, b4⟩ := hb _ _ hadm _ hX' hz
    exact b3.trans b4
  have hν1 : ∀ w ∈ C.P.latBoxPrim D.q D.rq, L13 C.P.N (-0.97) ≤ C.ν1 D w := by
    intro w hw
    have := hlow (X1 w) (Params.alg_case hP hL hj hqb (hpt w hw)).1 (hrange w hw).2.1
    unfold PolyCtx.ν1 PolyCtx.tuned1
    simp only [X1, X2] at this; push_cast at this ⊢; exact this
  have hν2 : ∀ w ∈ C.P.latBoxPrim D.q D.rq, L13 C.P.N (-0.97) ≤ C.ν2 D w := by
    intro w hw
    have := hlow (X2 w) (Params.alg_case hP hL hj hqb (hpt w hw)).2 (hrange w hw).1
    unfold PolyCtx.ν2 PolyCtx.tuned2
    simp only [X2] at this; push_cast at this ⊢; exact this
  have hpoint : ∀ (X : ℚ), C.P.TunedGood X k 0.96 → 0 < X →
      C.P.Admissible (C.P.tuned X k).2 (C.P.tuned X k).1 ∧
      |4 * ((C.P.tuned X k).1 : ℝ) * (log ((C.P.tuned X k).2 : ℝ) - κ0) - log (X : ℝ)| ≤ 1 / 2 ∧
      ((C.P.tuned X k).2 ≤ C.P.ycap D.j ∧ 2 ^ 100 ≤ (C.P.tuned X k).2) := by
    intro X hT hX
    have hadm := hT.admissible (by norm_num) (by linarith)
    have hz : |4 * ((C.P.tuned X k).1 : ℝ) * (log ((C.P.tuned X k).2 : ℝ) - κ0) -
        log (X : ℝ)| ≤ 1 / 2 := by
      have := hT.2.2.2.2.2.2.2.1; linarith
    have hyc : (C.P.tuned X k).2 ≤ C.P.ycap D.j := by
      unfold Params.ycap; exact hT.2.2.2.1
    exact ⟨hadm, hz, hyc, (hT.bounds hP hL).1⟩
  have hp1 : ∀ w ∈ C.P.latBoxPrim D.q D.rq,
      C.P.Admissible (C.tuned1 D w).2 (C.tuned1 D w).1 ∧
      0 < (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d / D.q ∧
      |4 * ((C.tuned1 D w).1 : ℝ) * (log ((C.tuned1 D w).2 : ℝ) - κ0) -
        log ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d / D.q)| ≤ 1 / 2 ∧
      ((C.tuned1 D w).2 ≤ C.P.ycap D.j ∧ 2 ^ 100 ≤ (C.tuned1 D w).2) := by
    intro w hw
    have h := hpoint (X1 w) (Params.alg_case hP hL hj hqb (hpt w hw)).1 (hrange w hw).2.1
    have hpos : (0 : ℝ) < ((X1 w : ℚ) : ℝ) := by exact_mod_cast (hrange w hw).2.1
    unfold PolyCtx.tuned1
    simp only [X1, X2] at h hpos ⊢
    push_cast at h hpos ⊢
    exact ⟨h.1, hpos, h.2.1, h.2.2⟩
  have hp2 : ∀ w ∈ C.P.latBoxPrim D.q D.rq,
      C.P.Admissible (C.tuned2 D w).2 (C.tuned2 D w).1 ∧
      0 < (C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d ∧
      |4 * ((C.tuned2 D w).1 : ℝ) * (log ((C.tuned2 D w).2 : ℝ) - κ0) -
        log ((C.P.M : ℝ) * (w.1 : ℝ) ^ C.P.d)| ≤ 1 / 2 ∧
      ((C.tuned2 D w).2 ≤ C.P.ycap D.j ∧ 2 ^ 100 ≤ (C.tuned2 D w).2) := by
    intro w hw
    have h := hpoint (X2 w) (Params.alg_case hP hL hj hqb (hpt w hw)).2 (hrange w hw).1
    have hpos : (0 : ℝ) < ((X2 w : ℚ) : ℝ) := by exact_mod_cast (hrange w hw).1
    unfold PolyCtx.tuned2
    simp only [X2] at h hpos ⊢
    push_cast at h hpos ⊢
    exact ⟨h.1, hpos, h.2.1, h.2.2⟩
  refine ⟨hcnt D.q D.rq hqp hBq hqQ hrq hns, fun w hw => ⟨hν1 w hw, hν2 w hw⟩, ?_⟩
  intro w hw s
  cases s
  · exact hp2 w hw
  · exact hp1 w hw

namespace PolyCtx

variable (C : PolyCtx)

theorem E0_mem_Icc {U : Finset C.Vec} {φ : C.Vec → ℝ} (h : ∀ c, φ c ∈ Set.Icc (0 : ℝ) 1) :
    C.E0 U φ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨C.E0_nonneg fun c _ => (h c).1, ?_⟩
  unfold E0
  rcases (C.Z0_nonneg U).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; norm_num
  · rw [div_le_one h0]
    unfold Z0
    exact Finset.sum_le_sum fun c _ => mul_le_of_le_one_right (C.GLap_nonneg c) (h c).2

theorem E0_le_aff (U : Finset C.Vec) {φ ψ : C.Vec → ℝ} {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ c ∈ U, φ c ≤ a * ψ c + b) : C.E0 U φ ≤ a * C.E0 U ψ + b := by
  unfold E0
  rcases (C.Z0_nonneg U).eq_or_lt with h0 | h0
  · rw [← h0]; simp [hb]
  · have hz := h0.ne'
    have key : ∑ c ∈ U, C.GLap c * φ c ≤ a * ∑ c ∈ U, C.GLap c * ψ c + b * C.Z0 U := by
      calc ∑ c ∈ U, C.GLap c * φ c ≤ ∑ c ∈ U, C.GLap c * (a * ψ c + b) :=
            Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (h c hc) (C.GLap_nonneg c)
        _ = a * ∑ c ∈ U, C.GLap c * ψ c + b * C.Z0 U := by
            unfold Z0
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun c _ => by ring
    rw [div_le_iff₀ h0]
    have : (a * ((∑ c ∈ U, C.GLap c * ψ c) / C.Z0 U) + b) * C.Z0 U =
        a * ∑ c ∈ U, C.GLap c * ψ c + b * C.Z0 U := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hz]
    linarith

theorem E0_ge_aff (U : Finset C.Vec) {φ ψ : C.Vec → ℝ} {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ c ∈ U, a * ψ c - b ≤ φ c) : a * C.E0 U ψ - b ≤ C.E0 U φ := by
  unfold E0
  rcases (C.Z0_nonneg U).eq_or_lt with h0 | h0
  · rw [← h0]; simp [hb]
  · have hz := h0.ne'
    have key : a * ∑ c ∈ U, C.GLap c * ψ c - b * C.Z0 U ≤ ∑ c ∈ U, C.GLap c * φ c := by
      calc a * ∑ c ∈ U, C.GLap c * ψ c - b * C.Z0 U
          = ∑ c ∈ U, C.GLap c * (a * ψ c - b) := by
            unfold Z0
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun c _ => by ring
        _ ≤ ∑ c ∈ U, C.GLap c * φ c :=
            Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (h c hc) (C.GLap_nonneg c)
    rw [le_div_iff₀ h0]
    have : (a * ((∑ c ∈ U, C.GLap c * ψ c) / C.Z0 U) - b) * C.Z0 U =
        a * ∑ c ∈ U, C.GLap c * ψ c - b * C.Z0 U := by
      rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hz]
    linarith

/-- Fubini for the product law: `E[Φ] = E_U[E_{U'}[Φ(c,·)]]`. -/
theorem E2_eq_E0 (U U' : Finset C.Vec) (Φ : C.Vec → C.Vec → ℝ) :
    C.E2 U U' Φ = C.E0 U (fun c => C.E0 U' (Φ c)) := by
  unfold E2 E0
  have : ∑ c ∈ U, C.GLap c * ((∑ c' ∈ U', C.GLap c' * Φ c c') / C.Z0 U') =
      (∑ c ∈ U, ∑ c' ∈ U', C.GLap c * C.GLap c' * Φ c c') / C.Z0 U' := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun c' _ => by ring
  rw [this, div_div, mul_comm (C.Z0 U')]

/-- The two-step transfer: `P₀ → P_Lap` on one side at a time (`(1 ± 2ε)² ≥ 1 ± 6ε`). -/
theorem E2_transfer_gen {S0 S1 O0 O1 : Finset C.Vec} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (w₁ w₂ : ℤ × ℤ) (G : ℤ → ℤ → ℤ → ℤ → ℝ)
    (hG : ∀ m₁ m₂ n₁ n₂, G m₁ m₂ n₁ n₂ ∈ Set.Icc (0 : ℝ) 1)
    (hS : ∀ g : ℤ → ℤ → ℝ, (∀ m n, g m n ∈ Set.Icc (0 : ℝ) 1) →
      |C.E0 S1 (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)) -
          C.E0 S0 (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2))| ≤
        2 * ε * C.E0 S0 (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)) + 5 * ε)
    (hO : ∀ g : ℤ → ℤ → ℝ, (∀ m n, g m n ∈ Set.Icc (0 : ℝ) 1) →
      |C.E0 O1 (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)) -
          C.E0 O0 (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2))| ≤
        2 * ε * C.E0 O0 (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)) + 5 * ε) :
    |C.E2 S1 O1 (C.evalFn w₁ w₂ G) - C.E2 S0 O0 (C.evalFn w₁ w₂ G)| ≤
      6 * ε * C.E2 S0 O0 (C.evalFn w₁ w₂ G) + 15 * ε := by
  have e1 : C.E2 S1 O1 (C.evalFn w₁ w₂ G) =
      C.E0 S1 (fun c => C.E0 O1 (C.evalFn w₁ w₂ G c)) := C.E2_eq_E0 _ _ _
  have e0 : C.E2 S0 O0 (C.evalFn w₁ w₂ G) =
      C.E0 S0 (fun c => C.E0 O0 (C.evalFn w₁ w₂ G c)) := C.E2_eq_E0 _ _ _
  have hpt : ∀ c, |C.E0 O1 (C.evalFn w₁ w₂ G c) - C.E0 O0 (C.evalFn w₁ w₂ G c)| ≤
      2 * ε * C.E0 O0 (C.evalFn w₁ w₂ G c) + 5 * ε := fun c =>
    hO (fun m n => G (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2) m n) (fun m n => hG _ _ _ _)
  have hS' := hS (fun m₁ m₂ => C.E0 O0 (fun c' =>
      G m₁ m₂ (C.f c' w₁.1 w₁.2) (C.f c' w₂.1 w₂.2)))
    (fun m n => C.E0_mem_Icc fun c' => hG _ _ _ _)
  have hS'' : |C.E0 S1 (fun c => C.E0 O0 (C.evalFn w₁ w₂ G c)) -
      C.E0 S0 (fun c => C.E0 O0 (C.evalFn w₁ w₂ G c))| ≤
      2 * ε * C.E0 S0 (fun c => C.E0 O0 (C.evalFn w₁ w₂ G c)) + 5 * ε := hS'
  have hp0 : 0 ≤ C.E0 S0 (fun c => C.E0 O0 (C.evalFn w₁ w₂ G c)) :=
    C.E0_nonneg fun c _ =>
      (C.E0_mem_Icc (U := O0) (φ := C.evalFn w₁ w₂ G c) fun c' => hG _ _ _ _).1
  have u1 : C.E0 S1 (fun c => C.E0 O1 (C.evalFn w₁ w₂ G c)) ≤
      (1 + 2 * ε) * C.E0 S1 (fun c => C.E0 O0 (C.evalFn w₁ w₂ G c)) + 5 * ε :=
    C.E0_le_aff S1 (by linarith) fun c _ => by
      beta_reduce
      have := (abs_le.1 (hpt c)).2
      linarith
  have l1 : (1 - 2 * ε) * C.E0 S1 (fun c => C.E0 O0 (C.evalFn w₁ w₂ G c)) - 5 * ε ≤
      C.E0 S1 (fun c => C.E0 O1 (C.evalFn w₁ w₂ G c)) :=
    C.E0_ge_aff S1 (by linarith) fun c _ => by
      beta_reduce
      have := (abs_le.1 (hpt c)).1
      linarith
  rw [e1, e0]
  obtain ⟨hS1, hS2⟩ := abs_le.1 hS''
  set p := C.E0 S0 (fun c => C.E0 O0 (C.evalFn w₁ w₂ G c)) with hpdef
  set q := C.E0 S1 (fun c => C.E0 O0 (C.evalFn w₁ w₂ G c)) with hqdef
  set r := C.E0 S1 (fun c => C.E0 O1 (C.evalFn w₁ w₂ G c)) with hrdef
  have a1 : 0 ≤ ε * (1 / 2 - ε) := mul_nonneg hε0 (by linarith)
  have a2 : 0 ≤ ε * p * (1 / 2 - ε) := mul_nonneg (mul_nonneg hε0 hp0) (by linarith)
  have a3 : 0 ≤ ε * p := mul_nonneg hε0 hp0
  have a4 : 0 ≤ ε * (ε * p) := mul_nonneg hε0 a3
  have a5 : 0 ≤ ε * ε := mul_nonneg hε0 hε0
  have hq1 : q ≤ (1 + 2 * ε) * p + 5 * ε := by linarith
  have hq2 : (1 - 2 * ε) * p - 5 * ε ≤ q := by linarith
  have m1 := mul_le_mul_of_nonneg_left hq1 (by linarith : (0 : ℝ) ≤ 1 + 2 * ε)
  have m2 := mul_le_mul_of_nonneg_left hq2 (by linarith : (0 : ℝ) ≤ 1 - 2 * ε)
  rw [abs_le]
  constructor <;> nlinarith [a1, a2, a3, a4, a5, m1, m2, u1, l1]

end PolyCtx


end IntegerFactorization
